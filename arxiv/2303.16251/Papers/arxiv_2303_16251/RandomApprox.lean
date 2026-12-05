module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2303_16251.RandomSampling

/-!
# High-Probability Random Neural Network Approximation Bounds

Formalizes overall high-probability approximation bounds in
$L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ between affine-shifted target functions and randomly
initialized single-hidden-layer neural networks, together with genuine-carrier counterexamples
demonstrating sharpness of the expanded feasible-input hypotheses in `arXiv:2303.16251v1`.

## Main declarations

* Concentration constants and target integrability: `mracKD`, `mracKL`,
  `memLp_affineShift_uniformProb`.
* Constructive and existential high-probability approximation bounds:
  `one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isBoundedOscOn`,
  `one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isLipschitzActOn`,
  `exists_randomApprox_highProb_l2UnifNorm_le_of_isBoundedOscOn`,
  `exists_randomApprox_highProb_l2UnifNorm_le_of_isLipschitzActOn`,
  `exists_randomApprox_highProb_l2UnifNorm_le`,
  `exists_randomApprox_highProb_l2UnifNorm_le_of_zero_mem`.
* Genuine-carrier counterexamples:
  `exists_counterexample_randomApprox_unexpanded_feasibleInputSet`,
  `exists_counterexample_hB_concentration_without_zero_mem`.

## Source correspondence

* `\label{sec:apx:main}` (`random.tex:109–206`) and `\label{app:apx:mainProof}`
  (`appendix.tex:934–971`): `mracKD`, `mracKL`, and `\label{thm:apx:main}`.

## Formalization notes

* In `\label{thm:apx:main}` (`random.tex:109–156`) and `\label{app:apx:mainProof}`
  (`appendix.tex:770–794, 854–871, 925–930`), bounding $|\check{\sigma}(u) - \check{\sigma}(v)|$
  over draws in $\Upsilon_\lambda$ and
  $|\check{\sigma}(u) - \check{\sigma}(0)| = |\check{\sigma}(u)|$ requires activation growth on
  `insert 0 (feasibleInputSet Υlam B)` rather than `feasibleInputSet Υ B` or
  `feasibleInputSet Υlam B` without `0`. Repaired theorems assume growth on
  `insert 0 (feasibleInputSet Υlam B)`
  (`exists_randomApprox_highProb_l2UnifNorm_le_of_zero_mem` specializes to
  `0 ∈ feasibleInputSet Υlam B`), and the two counterexamples in Section 2 refute the unamended
  claims on genuine Euclidean carriers.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2303_16251

/-! ### 1. Overall High-Probability Random Approximation Bounds -/

/-- Bounded-oscillation concentration factor `K_{D_σ}(ν)`. -/
def mracKD (n : ℕ) (pmin σ0 Dσ ν : ℝ) : ℝ :=
  (bumpNormConst ^ (n + 1) / (Real.exp 1 ^ (n + 1) * pmin)) *
    (1 + |σ0| / Dσ + (3 + 2 * (|σ0| / Dσ)) * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))
theorem mracKD_def (n : ℕ) (pmin σ0 Dσ ν : ℝ) :
    mracKD n pmin σ0 Dσ ν = (bumpNormConst ^ (n + 1) / (Real.exp 1 ^ (n + 1) * pmin)) *
      (1 + |σ0| / Dσ + (3 + 2 * (|σ0| / Dσ)) * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν))) := by
  rfl

/-- Lipschitz-activation concentration factor `K_{L_σ}(ν)`. -/
def mracKL (n : ℕ) (pmin Dtilde γmax EB σ0 Lσ ν : ℝ) : ℝ :=
  (bumpNormConst ^ (n + 1) / (Real.exp 1 ^ (n + 1) * pmin)) * (γmax * EB + |σ0| / Lσ +
    ((Dtilde + 2 * γmax) * EB + 2 * (|σ0| / Lσ)) * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))
theorem mracKL_def (n : ℕ) (pmin Dtilde γmax EB σ0 Lσ ν : ℝ) :
    mracKL n pmin Dtilde γmax EB σ0 Lσ ν =
      (bumpNormConst ^ (n + 1) / (Real.exp 1 ^ (n + 1) * pmin)) * (γmax * EB + |σ0| / Lσ +
        ((Dtilde + 2 * γmax) * EB + 2 * (|σ0| / Lσ)) *
          Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν))) := by rfl

section MainBounds
variable {n N R : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
  {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {a : EuclideanSpace ℝ (Fin n)} {b εN SN lam ν : ℝ}
  {Plam : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ : ℝ → ℝ}
  {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}

/-- For compact `B` and `f` continuous on `B`, `affineShift f a b` is in `L²(uniformProb B)`. -/
theorem memLp_affineShift_uniformProb (hB_compact : IsCompact B) (hf : ContinuousOn f B)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) : MemLp (affineShift f a b) 2 (uniformProb B) := by
  have hB : MeasurableSet B := hB_compact.isClosed.measurableSet
  have hcont : ContinuousOn (affineShift f a b) B := by
    rw [affineShift_def]
    exact (hf.sub (continuous_const.inner continuous_id).continuousOn).sub continuousOn_const
  obtain ⟨C, hC⟩ := hB_compact.exists_bound_of_continuousOn hcont
  have hae : AEStronglyMeasurable (affineShift f a b) (uniformProb B) := by
    rw [uniformProb_def, ProbabilityTheory.cond]
    exact (hcont.aestronglyMeasurable hB).smul_measure _
  exact memLp_uniformProb_of_abs_le hB hae fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using hC x hx

/-- Constructive high-probability `L²(uniformProb B)` approximation bound under bounded
oscillation on `insert 0 (feasibleInputSet Υlam B)`. -/
theorem one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isBoundedOscOn {Dσ : ℝ}
    (hB_compact : IsCompact B) (hf : ContinuousOn f B) (hlam : 0 < lam) (hR : 0 < R)
    (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam) (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hθ : ∑ i : Fin N, |θ i| ≤ SN)
    (hbase : l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ θ γ x) ≤ εN)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hOsc : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υlam B)) Dσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ j : Fin R, |optRandomCoeff lam Plam θ γ ω j| ≤
          mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        l2UnifNorm B
            (fun x ↦ affineShift f a b x - baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) ≤
          εN + SN * Dσ * (1 + (lam ^ (n + 1) / Real.sqrt R) *
            mracKD n (densityMin Υlam Plam) (σ 0) Dσ ν)} := by
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  have hB := hB_compact.isClosed.measurableSet; have hB_bd := hB_compact.isBounded
  have hDσ := (isBoundedOscOn_iff.mp hOsc).1
  have hOsc_sub := hOsc.mono_set (Set.subset_insert 0 _)
  have hf_lp := memLp_affineShift_uniformProb hB_compact hf a b
  have hbase_lp := memLp_baseApprox_uniformProb (Lσ := 1) hB hB_bd hσ θ
    (fun i ↦ hExp.subset hlam (hγ i)) (Or.inl hOsc_sub)
  have hmoll_lp := memLp_mollifiedApprox_uniformProb (Lσ := 1) hB hB_bd hlam hσ hExp θ hγ
    (Or.inl hOsc_sub)
  have hmoll_err := l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn hB hlam hσ
    hExp hγ hθ hOsc_sub
  have hprob := one_sub_lt_prob_randomMollifiedDev_le_of_isBoundedOscOn (θ := θ) (γ := γ) hB hlam
    hR hσ hP hpmin hOsc hν
  rw [← hP.measureReal_inter_forall_mem] at hprob
  refine hprob.trans_le (measureReal_mono fun ω ⟨⟨hbd, hdev⟩, hω_in⟩ ↦ ⟨hbd, ?_⟩)
  have hrnd_lp := memLp_baseApprox_uniformProb (Lσ := 1) hB hB_bd hσ
    (optRandomCoeff lam Plam θ γ ω) hω_in (Or.inl hOsc_sub)
  have htri1 := l2UnifNorm_sub_le_sub_add_sub (hf_lp.sub hbase_lp) (hbase_lp.sub hmoll_lp)
  have htri2 := l2UnifNorm_sub_le_sub_add_sub (hf_lp.sub hmoll_lp) (hmoll_lp.sub hrnd_lp)
  have hCgl_le := mollifiedCoeffMax_le_of_sum_abs_le n hlam hθ
  have hdev2 : randomMollifiedDev B Υlam lam Plam σ θ γ ω ≤ SN * Dσ *
      ((lam ^ (n + 1) / Real.sqrt R) * mracKD n (densityMin Υlam Plam) (σ 0) Dσ ν) := by
    refine hdev.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCgl_le hDσ.le) (by positivity)) (by positivity)).trans_eq ?_)
    rw [mracKD_def, div_pow, mul_pow]
    field_simp [hDσ.ne', hpmin.ne', (pow_pos (Real.exp_pos 1) (n + 1)).ne',
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR)).ne']
  rw [randomMollifiedDev_apply] at hdev2; linarith

/-- Constructive high-probability `L²(uniformProb B)` approximation bound under Lipschitz
activation growth on `insert 0 (feasibleInputSet Υlam B)`. -/
theorem one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isLipschitzActOn {Lσ : ℝ}
    (hB_compact : IsCompact B) (hf : ContinuousOn f B) (hΥlam_bd : Bornology.IsBounded Υlam)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin N, γ i ∈ Υ) (hθ : ∑ i : Fin N, |θ i| ≤ SN)
    (hbase : l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ θ γ x) ≤ εN)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hLip : IsLipschitzActOn σ (insert 0 (feasibleInputSet Υlam B)) Lσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ j : Fin R, |optRandomCoeff lam Plam θ γ ω j| ≤
          mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        l2UnifNorm B
            (fun x ↦ affineShift f a b x - baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) ≤
          εN + SN * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B +
            (lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam)
              (Metric.diam Υlam) (paramNormMax Υlam) (augInputL2Norm B) (σ 0) Lσ ν)} := by
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  have hB := hB_compact.isClosed.measurableSet; have hB_bd := hB_compact.isBounded
  have hLσ := (isLipschitzActOn_iff.mp hLip).1
  have hLip_sub := hLip.mono_set (Set.subset_insert 0 _)
  have hf_lp := memLp_affineShift_uniformProb hB_compact hf a b
  have hbase_lp := memLp_baseApprox_uniformProb (Dσ := 1) hB hB_bd hσ θ
    (fun i ↦ hExp.subset hlam (hγ i)) (Or.inr hLip_sub)
  have hmoll_lp := memLp_mollifiedApprox_uniformProb (Dσ := 1) hB hB_bd hlam hσ hExp θ hγ
    (Or.inr hLip_sub)
  have hmoll_err := l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn hB hB_bd
    hlam hσ hExp hγ hθ hLip_sub
  have hprob := one_sub_lt_prob_randomMollifiedDev_le_of_isLipschitzActOn (θ := θ) (γ := γ) hB
    hB_bd hΥlam_bd hlam hR hσ hP hpmin hLip hν
  rw [← hP.measureReal_inter_forall_mem] at hprob
  refine hprob.trans_le (measureReal_mono fun ω ⟨⟨hbd, hdev⟩, hω_in⟩ ↦ ⟨hbd, ?_⟩)
  have hrnd_lp := memLp_baseApprox_uniformProb (Dσ := 1) hB hB_bd hσ
    (optRandomCoeff lam Plam θ γ ω) hω_in (Or.inr hLip_sub)
  have htri1 := l2UnifNorm_sub_le_sub_add_sub (hf_lp.sub hbase_lp) (hbase_lp.sub hmoll_lp)
  have htri2 := l2UnifNorm_sub_le_sub_add_sub (hf_lp.sub hmoll_lp) (hmoll_lp.sub hrnd_lp)
  have hCgl_le := mollifiedCoeffMax_le_of_sum_abs_le n hlam hθ
  have hEB0 := augInputL2Norm_nonneg B; have hγmax0 := paramNormMax_nonneg Υlam
  have hdiam0 : 0 ≤ Metric.diam Υlam := Metric.diam_nonneg
  have hdev2 : randomMollifiedDev B Υlam lam Plam σ θ γ ω ≤ SN * Lσ *
      ((lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam) (Metric.diam Υlam)
        (paramNormMax Υlam) (augInputL2Norm B) (σ 0) Lσ ν) := by
    refine hdev.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCgl_le hLσ.le) (by positivity)) (by positivity)).trans_eq ?_)
    rw [mracKL_def, div_pow, mul_pow]
    field_simp [hLσ.ne', hpmin.ne', (pow_pos (Real.exp_pos 1) (n + 1)).ne',
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hR)).ne']
  have hmoll_eq : SN * (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B =
      SN * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B) := by ring
  rw [randomMollifiedDev_apply] at hdev2; linarith

private lemma exists_clamped_coeff_of_highProb {K : ℝ} (hP : IsValidParamDensity Υlam Plam)
    (hlam : 0 < lam) (hR : 0 < R) (hpmin : 0 < densityMin Υlam Plam)
    (hprob : 1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
      {ω | (∀ j : Fin R, |optRandomCoeff lam Plam θ γ ω j| ≤
          mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        l2UnifNorm B
          (fun x ↦ affineShift f a b x - baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) ≤ K}) :
    ∃ ϑ : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → Fin R → ℝ,
      (∀ ω j, |ϑ ω j| ≤ mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
          {ω | l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ (ϑ ω) ω x) ≤ K} := by
  classical
  have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP.isProbabilityMeasure
  set C_max := mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)
  have hC0 : 0 ≤ C_max := div_nonneg (mollifiedCoeffMax_nonneg n hlam θ)
    (mul_pos hpmin (Nat.cast_pos.mpr hR)).le
  let ϑ : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → Fin R → ℝ := fun ω j ↦
    if |optRandomCoeff lam Plam θ γ ω j| ≤ C_max then optRandomCoeff lam Plam θ γ ω j else 0
  refine ⟨ϑ, fun ω j ↦ ?_, hprob.trans_le (measureReal_mono fun ω ⟨hbd, herr⟩ ↦ ?_)⟩
  · dsimp only [ϑ]; split_ifs with h; exacts [h, by rwa [abs_zero]]
  · have hϑ_eq : ϑ ω = optRandomCoeff lam Plam θ γ ω :=
      funext fun j ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (hbd j) hnot
    rwa [Set.mem_ofPred_eq, hϑ_eq]

/-- Existential high-probability random approximation bound under bounded oscillation of `σ` on
`insert 0 (feasibleInputSet Υlam B)`. -/
theorem exists_randomApprox_highProb_l2UnifNorm_le_of_isBoundedOscOn {Dσ : ℝ}
    (hB_compact : IsCompact B) (hf : ContinuousOn f B) (hlam : 0 < lam) (hR : 0 < R)
    (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam) (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hθ : ∑ i : Fin N, |θ i| ≤ SN)
    (hbase : l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ θ γ x) ≤ εN)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hOsc : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υlam B)) Dσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ϑ : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → Fin R → ℝ,
      (∀ ω j, |ϑ ω j| ≤ mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
          {ω | l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ (ϑ ω) ω x) ≤
            εN + SN * Dσ * (1 + (lam ^ (n + 1) / Real.sqrt R) *
              mracKD n (densityMin Υlam Plam) (σ 0) Dσ ν)} :=
  exists_clamped_coeff_of_highProb hP hlam hR hpmin
    (one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isBoundedOscOn hB_compact hf
      hlam hR hσ hExp hγ hθ hbase hP hpmin hOsc hν)

/-- Existential high-probability random approximation bound under Lipschitz activation growth of
`σ` on `insert 0 (feasibleInputSet Υlam B)`. -/
theorem exists_randomApprox_highProb_l2UnifNorm_le_of_isLipschitzActOn {Lσ : ℝ}
    (hB_compact : IsCompact B) (hf : ContinuousOn f B) (hΥlam_bd : Bornology.IsBounded Υlam)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin N, γ i ∈ Υ) (hθ : ∑ i : Fin N, |θ i| ≤ SN)
    (hbase : l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ θ γ x) ≤ εN)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hLip : IsLipschitzActOn σ (insert 0 (feasibleInputSet Υlam B)) Lσ)
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ϑ : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → Fin R → ℝ,
      (∀ ω j, |ϑ ω j| ≤ mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
          {ω | l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ (ϑ ω) ω x) ≤
            εN + SN * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B +
              (lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam)
                (Metric.diam Υlam) (paramNormMax Υlam) (augInputL2Norm B) (σ 0) Lσ ν)} :=
  exists_clamped_coeff_of_highProb hP hlam hR hpmin
    (one_sub_lt_prob_l2UnifNorm_affineShift_sub_optRandomCoeff_le_of_isLipschitzActOn hB_compact
      hf hΥlam_bd hlam hR hσ hExp hγ hθ hbase hP hpmin hLip hν)

/-- Combined disjunctive high-probability random approximation bound under bounded oscillation or
Lipschitz activation growth on `insert 0 (feasibleInputSet Υlam B)`. -/
theorem exists_randomApprox_highProb_l2UnifNorm_le {Dσ Lσ : ℝ}
    (hB_compact : IsCompact B) (hf : ContinuousOn f B) (hΥlam_bd : Bornology.IsBounded Υlam)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin N, γ i ∈ Υ) (hθ : ∑ i : Fin N, |θ i| ≤ SN)
    (hbase : l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ θ γ x) ≤ εN)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (hσ_growth : IsBoundedOscOn σ (insert 0 (feasibleInputSet Υlam B)) Dσ ∨
      IsLipschitzActOn σ (insert 0 (feasibleInputSet Υlam B)) Lσ) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ϑ : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → Fin R → ℝ,
      (∀ ω j, |ϑ ω j| ≤ mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        (1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
            {ω | l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ (ϑ ω) ω x) ≤
              εN + SN * Dσ * (1 + (lam ^ (n + 1) / Real.sqrt R) *
                mracKD n (densityMin Υlam Plam) (σ 0) Dσ ν)} ∨
          1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
            {ω | l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ (ϑ ω) ω x) ≤
              εN + SN * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B +
                (lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam)
                  (Metric.diam Υlam) (paramNormMax Υlam) (augInputL2Norm B) (σ 0) Lσ ν)}) := by
  rcases hσ_growth with hOsc | hLip
  · obtain ⟨ϑ, hϑ, hp⟩ := exists_randomApprox_highProb_l2UnifNorm_le_of_isBoundedOscOn hB_compact
      hf hlam hR hσ hExp hγ hθ hbase hP hpmin hOsc hν
    exact ⟨ϑ, hϑ, Or.inl hp⟩
  · obtain ⟨ϑ, hϑ, hp⟩ := exists_randomApprox_highProb_l2UnifNorm_le_of_isLipschitzActOn
      hB_compact hf hΥlam_bd hlam hR hσ hExp hγ hθ hbase hP hpmin hLip hν
    exact ⟨ϑ, hϑ, Or.inr hp⟩

/-- Specialization of `exists_randomApprox_highProb_l2UnifNorm_le` when `0 ∈ feasibleInputSet
Υlam B` so activation growth on `feasibleInputSet Υlam B` suffices directly. -/
theorem exists_randomApprox_highProb_l2UnifNorm_le_of_zero_mem {Dσ Lσ : ℝ}
    (hB_compact : IsCompact B) (hf : ContinuousOn f B) (hΥlam_bd : Bornology.IsBounded Υlam)
    (hlam : 0 < lam) (hR : 0 < R) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin N, γ i ∈ Υ) (hθ : ∑ i : Fin N, |θ i| ≤ SN)
    (hbase : l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ θ γ x) ≤ εN)
    (hP : IsValidParamDensity Υlam Plam) (hpmin : 0 < densityMin Υlam Plam)
    (h0_mem : 0 ∈ feasibleInputSet Υlam B)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ϑ : (Fin R → EuclideanSpace ℝ (Fin (n + 1))) → Fin R → ℝ,
      (∀ ω j, |ϑ ω j| ≤ mollifiedCoeffMax n lam θ / (densityMin Υlam Plam * R)) ∧
        (1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
            {ω | l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ (ϑ ω) ω x) ≤
              εN + SN * Dσ * (1 + (lam ^ (n + 1) / Real.sqrt R) *
                mracKD n (densityMin Υlam Plam) (σ 0) Dσ ν)} ∨
          1 - ν < (Measure.pi (fun _ : Fin R ↦ paramDensityMeasure Υlam Plam)).real
            {ω | l2UnifNorm B (fun x ↦ affineShift f a b x - baseApprox σ (ϑ ω) ω x) ≤
              εN + SN * Lσ * ((Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B +
                (lam ^ (n + 1) / Real.sqrt R) * mracKL n (densityMin Υlam Plam)
                  (Metric.diam Υlam) (paramNormMax Υlam) (augInputL2Norm B) (σ 0) Lσ ν)}) := by
  rw [← Set.insert_eq_of_mem h0_mem] at hσ_growth
  exact exists_randomApprox_highProb_l2UnifNorm_le hB_compact hf hΥlam_bd hlam hR hσ hExp hγ hθ
    hbase hP hpmin hσ_growth hν

end MainBounds

/-! ### 2. Genuine-Carrier Counterexamples -/

private lemma pvec1_zero (w b : ℝ) : (paramVec (WithLp.toLp 2 ![w]) b) 0 = w := by
  simpa using paramVec_castSucc (WithLp.toLp 2 ![w]) b 0
private lemma pvec1_one (w b : ℝ) : (paramVec (WithLp.toLp 2 ![w]) b) 1 = b :=
  paramVec_last (WithLp.toLp 2 ![w]) b
private lemma inner_augInput_one (φ : EuclideanSpace ℝ (Fin (1 + 1)))
    (x : EuclideanSpace ℝ (Fin 1)) : ⟪φ, augInput x⟫_ℝ = x 0 * φ 0 + φ 1 := by
  rw [inner_augInput_eq, PiLp.inner_apply, Fin.sum_univ_one, paramWeight_apply, paramBias_def]
  rfl
private lemma abs_sub_le_iff_mem_Icc (a b r : ℝ) : |a - b| ≤ r ↔ a ∈ Set.Icc (b - r) (b + r) := by
  rw [Set.mem_Icc, abs_sub_le_iff]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma volume_boxSet_eq {n : ℕ} (α β : Fin (n + 1) → ℝ) :
    volume (boxSet α β) = ∏ k : Fin (n + 1), ENNReal.ofReal (β k - α k) := by
  have hmp := PiLp.volume_preserving_toLp (Fin (n + 1))
  rw [← hmp.measure_preimage (isClosed_boxSet α β).measurableSet.nullMeasurableSet,
    show (WithLp.toLp 2) ⁻¹' boxSet α β = Set.univ.pi fun k : Fin (n + 1) ↦ Set.Icc (α k) (β k) by
      ext x; simp [mem_boxSet_iff, Pi.le_def, forall_and],
    show (volume : Measure (Fin (n + 1) → ℝ)) = Measure.pi fun _ ↦ volume from rfl, Measure.pi_pi]
  simp [Real.volume_Icc]

private lemma volume_mollifiedSupportCube_eq {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (c : EuclideanSpace ℝ (Fin (n + 1))) :
    volume (mollifiedSupportCube lam c) = ENNReal.ofReal ((2 / lam) ^ (n + 1)) := by
  have hmp := PiLp.volume_preserving_toLp (Fin (n + 1))
  rw [← hmp.measure_preimage (isOpen_mollifiedSupportCube lam c).measurableSet.nullMeasurableSet,
    show (WithLp.toLp 2) ⁻¹' mollifiedSupportCube lam c =
        Set.univ.pi fun k : Fin (n + 1) ↦ Set.Ioo (c k - 1 / lam) (c k + 1 / lam) by
      ext x; simp [mem_mollifiedSupportCube_iff],
    show (volume : Measure (Fin (n + 1) → ℝ)) = Measure.pi fun _ ↦ volume from rfl, Measure.pi_pi]
  have hdiff : ∀ k : Fin (n + 1), (c k + 1 / lam) - (c k - 1 / lam) = 2 / lam := fun _ ↦ by ring
  simp_rw [Real.volume_Ioo, hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (div_nonneg zero_le_two hlam.le)]

private lemma uniform_density_valid_and_min {n : ℕ}
    {Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {V : ℝ} (hΥ : MeasurableSet Υlam)
    (hV : 0 < V) (hvol : volume Υlam = ENNReal.ofReal V) :
    volume.real Υlam = V ∧ IsValidParamDensity Υlam (fun _ ↦ (volume.real Υlam)⁻¹) ∧
      densityMin Υlam (fun _ ↦ (volume.real Υlam)⁻¹) = V⁻¹ := by
  have hv_pos : 0 < volume Υlam := by rw [hvol]; exact ENNReal.ofReal_pos.mpr hV
  have hv_top : volume Υlam ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hreal : volume.real Υlam = V := by rw [Measure.real, hvol, ENNReal.toReal_ofReal hV.le]
  have hvalid := isValidParamDensity_const_inv_volumeReal hΥ hv_pos hv_top
  obtain ⟨φ₀, hφ₀⟩ := hvalid.nonempty
  have himg :
      (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (volume.real Υlam)⁻¹) '' Υlam = {V⁻¹} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff, hreal]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨φ₀, hφ₀, hy.symm⟩⟩
  exact ⟨hreal, hvalid, by rw [densityMin_def, himg, csInf_singleton]⟩

private lemma probReal_eval_zero_uniform {n : ℕ}
    {Υlam Q : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hP : IsValidParamDensity Υlam (fun _ ↦ (volume.real Υlam)⁻¹))
    (hQ : MeasurableSet Q) (hsub : Q ⊆ Υlam) :
    (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam (fun _ ↦ (volume.real Υlam)⁻¹))).real
      {ω | ω 0 ∈ Q} = volume.real Q * (volume.real Υlam)⁻¹ := by
  set νP := paramDensityMeasure Υlam (fun _ ↦ (volume.real Υlam)⁻¹)
  have : IsProbabilityMeasure νP := hP.isProbabilityMeasure
  have hνP_Q : νP.real Q = volume.real Q * (volume.real Υlam)⁻¹ := by
    dsimp only [νP]; rw [Measure.real, paramDensityMeasure_def, withDensity_apply _ hQ,
      Measure.restrict_restrict hQ, Set.inter_eq_left.mpr hsub, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (volume.real Υlam)⁻¹), mul_comm]; rfl
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ νP) 0
  rw [Measure.real, show {ω : Fin 1 → _ | ω 0 ∈ Q} = (fun ω ↦ ω 0) ⁻¹' Q from rfl,
    hmp.measure_preimage hQ.nullMeasurableSet, ← Measure.real, hνP_Q]

/-- Genuine-carrier counterexample refuting high-probability random approximation bounds (across
all coefficient assignments `ϑ` and both bounded-oscillation and Lipschitz branches) when
activation growth holds only on the unexpanded `feasibleInputSet Υ B`. -/
theorem exists_counterexample_randomApprox_unexpanded_feasibleInputSet :
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4)
    let γ₀ : EuclideanSpace ℝ (Fin (1 + 1)) := paramVec (WithLp.toLp 2 ![1]) 1
    let Υ : Set (EuclideanSpace ℝ (Fin (1 + 1))) := {γ₀}
    let lam : ℝ := 1 / 4; let Υlam := lambdaExpandedSet lam Υ
    let Plam : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := fun _ ↦ (volume.real Υlam)⁻¹
    let θ : Fin 1 → ℝ := ![1]; let γ := fun _ : Fin 1 ↦ γ₀; let ν : ℝ := 1 / 100
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ B ∧ Convex ℝ B ∧ IsCompact B ∧ 0 < volume B ∧
      volume B ≠ ⊤ ∧ IsAdmissibleParamSet Υ ∧ IsLambdaExpansion lam Υ Υlam ∧
      Bornology.IsBounded Υlam ∧ IsValidParamDensity Υlam Plam ∧ 0 < densityMin Υlam Plam ∧
      ν ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (σ : ℝ → ℝ),
        ContinuousOn f B ∧ Continuous σ ∧ IsNonlinearAct σ ∧ σ 0 = 0 ∧
        IsBoundedOscOn σ (feasibleInputSet Υ B) 1 ∧ IsLipschitzActOn σ (feasibleInputSet Υ B) 1 ∧
        l2UnifNorm B (fun x ↦ affineShift f 0 0 x - baseApprox σ θ γ x) ≤ 1 ∧
        ∀ ϑ : (Fin 1 → EuclideanSpace ℝ (Fin (1 + 1))) → Fin 1 → ℝ,
          (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real
            {ω | l2UnifNorm B (fun x ↦ affineShift f 0 0 x - baseApprox σ (ϑ ω) ω x) ≤
                1 + 1 * 1 * (1 + (lam ^ (1 + 1) / Real.sqrt (1 : ℕ)) *
                  mracKD 1 (densityMin Υlam Plam) (σ 0) 1 ν) ∨
              l2UnifNorm B (fun x ↦ affineShift f 0 0 x - baseApprox σ (ϑ ω) ω x) ≤
                1 + 1 * 1 * ((Real.sqrt (1 + 1 : ℝ) / lam) * augInputL2Norm B +
                  (lam ^ (1 + 1) / Real.sqrt (1 : ℕ)) * mracKL 1 (densityMin Υlam Plam)
                    (Metric.diam Υlam) (paramNormMax Υlam) (augInputL2Norm B) (σ 0) 1 ν)} <
            1 - ν := by
  intro B γ₀ Υ lam Υlam Plam θ γ ν
  have hB_meas : MeasurableSet B := (isCompact_closedBall _ _).isClosed.measurableSet
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume _ (by norm_num)
  have hB_top : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hΥ_adm : IsAdmissibleParamSet Υ := isAdmissibleParamSet_iff.mpr
    ⟨(Set.finite_singleton γ₀).isBounded, fun φ hφ hzero ↦ by
      rw [Set.mem_singleton_iff] at hφ; subst hφ; rw [paramWeight_paramVec] at hzero
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero; norm_num at h1⟩
  have hΥ_box : Υ = boxSet (fun k ↦ γ₀ k) (fun k ↦ γ₀ k) := by
    ext φ; rw [Set.mem_singleton_iff, mem_boxSet_iff]
    exact ⟨fun h k ↦ by subst h; exact ⟨le_rfl, le_rfl⟩, fun h ↦ by
      ext k; exact le_antisymm (h k).2 (h k).1⟩
  have hΥlam_box : Υlam = boxSet (fun k ↦ γ₀ k - 1 / lam) (fun k ↦ γ₀ k + 1 / lam) := by
    change lambdaExpandedSet lam Υ = _; rw [hΥ_box]
    exact lambdaExpandedSet_boxSet (by norm_num) fun _ ↦ le_rfl
  have hΥlam_meas : MeasurableSet Υlam := by
    rw [hΥlam_box]; exact (isClosed_boxSet _ _).measurableSet
  have hΥlam_bd : Bornology.IsBounded Υlam :=
    isBounded_lambdaExpandedSet (by norm_num) (Set.finite_singleton γ₀).isBounded
  have hvol_Υlam : volume Υlam = ENNReal.ofReal 64 := by
    rw [hΥlam_box, volume_boxSet_eq, Fin.prod_univ_two]; dsimp only [lam]; ring_nf; norm_num
  obtain ⟨hvol_real_Υlam, hP_valid, hpmin_eq⟩ :=
    uniform_density_valid_and_min hΥlam_meas (by norm_num) hvol_Υlam
  have hfeas_sub : feasibleInputSet Υ B ⊆ Set.Icc (3 / 4 : ℝ) (5 / 4) := by
    intro u hu; rcases mem_feasibleInputSet_iff.mp hu with ⟨φ, hφ, x, hx, rfl⟩
    rw [Set.mem_singleton_iff] at hφ; subst hφ
    have hx_norm : ‖x‖ ≤ 1 / 4 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 := abs_le.mp ((Real.norm_eq_abs (x 0)).symm.trans_le
      ((PiLp.norm_apply_le x 0).trans hx_norm))
    rw [inner_augInput_one, pvec1_zero, pvec1_one, mul_one]; exact ⟨by linarith, by linarith⟩
  let tent : ℝ → ℝ := fun u ↦ max 0 (min 1 (min (4 * u - 2) (7 - 4 * u)))
  set bnd1 : ℝ := 1 + 1 * 1 * (1 + (lam ^ (1 + 1) / Real.sqrt (1 : ℕ)) *
    mracKD 1 (densityMin Υlam Plam) 0 1 ν)
  set bnd2 : ℝ := 1 + 1 * 1 * ((Real.sqrt (1 + 1 : ℝ) / lam) * augInputL2Norm B +
    (lam ^ (1 + 1) / Real.sqrt (1 : ℕ)) * mracKL 1 (densityMin Υlam Plam)
      (Metric.diam Υlam) (paramNormMax Υlam) (augInputL2Norm B) 0 1 ν)
  set M : ℝ := max 1 (max bnd1 bnd2 + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gt1 : bnd1 < M :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left bnd1 bnd2) (lt_add_one _)) (le_max_right 1 _)
  have hM_gt2 : bnd2 < M :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right bnd1 bnd2) (lt_add_one _)) (le_max_right 1 _)
  let σ : ℝ → ℝ := fun u ↦ M * tent u; let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ M
  have hσ0 : σ 0 = 0 := by simp [σ, tent]
  have hσ_const : ∀ u ∈ feasibleInputSet Υ B, σ u = M := fun u hu ↦ by
    obtain ⟨h1, h2⟩ := hfeas_sub hu
    have ht : tent u = 1 := by
      dsimp only [tent]
      rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
    simp [σ, ht]
  refine ⟨Metric.mem_closedBall_self (by norm_num), convex_closedBall _ _,
    isCompact_closedBall _ _, hB_pos, hB_top, hΥ_adm, isLambdaExpansion_lambdaExpandedSet,
    hΥlam_bd, hP_valid, by rw [hpmin_eq]; norm_num, by dsimp only [ν]; norm_num, f, σ,
    continuousOn_const, by dsimp only [σ, tent]; fun_prop, ?_, hσ0,
    isBoundedOscOn_iff.mpr ⟨zero_lt_one, fun u hu v hv ↦ by
      rw [hσ_const u hu, hσ_const v hv]; norm_num⟩,
    isLipschitzActOn_iff.mpr ⟨zero_lt_one, fun u hu v hv ↦ by
      rw [hσ_const u hu, hσ_const v hv, sub_self, abs_zero, one_mul]; exact abs_nonneg _⟩, ?_, ?_⟩
  · rw [isNonlinearAct_iff]; rintro ⟨m, c, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; rw [hσ0] at h0
    have hs1 : σ 1 = M := by dsimp only [σ, tent]; norm_num
    have hs2 : σ 2 = 0 := by
      have ht2 : tent 2 = 0 := by
        dsimp only [tent]; rw [min_eq_right ((min_le_right _ _).trans (by norm_num)),
          max_eq_left ((min_le_right _ _).trans (by norm_num))]
      simp [σ, ht2]
    rw [hs1] at h1; rw [hs2] at h2; linarith
  · have hzero_on : Set.EqOn (fun x ↦ affineShift f 0 0 x - baseApprox σ θ γ x) (fun _ ↦ 0) B :=
      fun x hx ↦ by
        dsimp only [f]; rw [affineShift_apply, inner_zero_left, sub_zero, sub_zero,
          baseApprox_apply, Fin.sum_univ_one, show θ 0 = 1 from rfl, one_mul,
          hσ_const _ (inner_augInput_mem_feasibleInputSet (Set.mem_singleton γ₀) hx), sub_self]
    rw [l2UnifNorm_congr_on hB_meas hzero_on, l2UnifNorm_zero_fun]; exact zero_le_one
  · intro ϑ
    have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP_valid.isProbabilityMeasure
    set π := Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)
    let q_dead : EuclideanSpace ℝ (Fin (1 + 1)) := paramVec (WithLp.toLp 2 ![0]) 4
    let Q_dead := mollifiedSupportCube 1 q_dead
    have hQ_coord : ∀ φ ∈ Q_dead, |φ 0| < 1 ∧ 3 < φ 1 ∧ φ 1 < 5 := fun φ hφ ↦ by
      have h0 := (mem_mollifiedSupportCube_iff.mp hφ) 0
      have h1 := (mem_mollifiedSupportCube_iff.mp hφ) 1
      rw [pvec1_zero, Set.mem_Ioo] at h0; rw [pvec1_one, Set.mem_Ioo] at h1
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hQ_sub : Q_dead ⊆ Υlam := fun φ hφ ↦ by
      obtain ⟨h0, h1a, h1b⟩ := hQ_coord φ hφ; have h0' := abs_lt.mp h0
      rw [hΥlam_box, mem_boxSet_iff, Fin.forall_fin_two]; dsimp only [γ₀, lam]
      rw [pvec1_zero, pvec1_one]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hQ_meas := (isOpen_mollifiedSupportCube 1 q_dead).measurableSet
    set E_dead : Set (Fin 1 → EuclideanSpace ℝ (Fin (1 + 1))) := {ω | ω 0 ∈ Q_dead}
    have hE_meas : MeasurableSet E_dead := hQ_meas.preimage (measurable_pi_apply 0)
    have hπ_dead : π.real E_dead = 1 / 16 := by
      rw [probReal_eval_zero_uniform hP_valid hQ_meas hQ_sub, Measure.real,
        volume_mollifiedSupportCube_eq zero_lt_one q_dead, hvol_real_Υlam]; norm_num
    refine lt_of_le_of_lt (measureReal_mono (s₂ := E_deadᶜ) fun ω hG hω_dead ↦ ?_) ?_
    · obtain ⟨h0, h1a, _⟩ := hQ_coord (ω 0) hω_dead
      have heq_M : Set.EqOn (fun x ↦ affineShift f 0 0 x - baseApprox σ (ϑ ω) ω x)
          (fun _ ↦ M) B := fun x hx ↦ by
        have hx0 : |x 0| ≤ 1 / 4 := (Real.norm_eq_abs (x 0)).symm.trans_le
          ((PiLp.norm_apply_le x 0).trans
            (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx))
        have hprod : |x 0 * (ω 0) 0| ≤ 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg (x 0)]
        have hinner : 2 < ⟪ω 0, augInput x⟫_ℝ := by
          rw [inner_augInput_one]; linarith [(abs_le.mp hprod).1]
        have htent0 : tent ⟪ω 0, augInput x⟫_ℝ = 0 := by
          dsimp only [tent]
          exact max_eq_left ((min_le_right 1 _).trans ((min_le_right _ _).trans (by linarith)))
        dsimp only [f]; rw [affineShift_apply, inner_zero_left, sub_zero, sub_zero,
          baseApprox_apply, Fin.sum_univ_one]; simp [σ, htent0]
      have hnorm_M : l2UnifNorm B (fun x ↦ affineShift f 0 0 x - baseApprox σ (ϑ ω) ω x) = M := by
        rw [l2UnifNorm_congr_on hB_meas heq_M, l2UnifNorm_const hB_pos.ne' hB_top M,
          abs_of_pos hM_pos]
      rw [Set.mem_ofPred_eq, hnorm_M, hσ0] at hG; exact hG.elim hM_gt1.not_ge hM_gt2.not_ge
    · rw [probReal_compl_eq_one_sub hE_meas, hπ_dead]; dsimp only [ν]; norm_num

/-- Genuine-carrier counterexample refuting the intermediate `randomMollifiedDev` concentration
bounds (for both bounded-oscillation and Lipschitz cases) when activation growth holds on
`feasibleInputSet Υlam B` without including `0`. -/
theorem exists_counterexample_hB_concentration_without_zero_mem :
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 10)
    let γ₁ : EuclideanSpace ℝ (Fin (1 + 1)) := paramVec (WithLp.toLp 2 ![1]) 10
    let γ₂ : EuclideanSpace ℝ (Fin (1 + 1)) := paramVec (WithLp.toLp 2 ![-3]) 10
    let Υ : Set (EuclideanSpace ℝ (Fin (1 + 1))) := {γ₁, γ₂}
    let lam : ℝ := 1; let Υlam := lambdaExpandedSet lam Υ
    let Plam : EuclideanSpace ℝ (Fin (1 + 1)) → ℝ := fun _ ↦ (volume.real Υlam)⁻¹
    let θ : Fin 1 → ℝ := ![1]; let γ : Fin 1 → _ := ![γ₁]; let ν : ℝ := 1 / 16
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ B ∧ Convex ℝ B ∧ IsCompact B ∧ 0 < volume B ∧
      volume B ≠ ⊤ ∧ IsAdmissibleParamSet Υ ∧ IsLambdaExpansion lam Υ Υlam ∧
      Bornology.IsBounded Υlam ∧ IsValidParamDensity Υlam Plam ∧ 0 < densityMin Υlam Plam ∧
      (∀ i : Fin 1, γ i ∈ Υ) ∧ ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ σ : ℝ → ℝ, Continuous σ ∧ IsNonlinearAct σ ∧ σ 0 = 0 ∧
        IsBoundedOscOn σ (feasibleInputSet Υlam B) 1 ∧
        IsLipschitzActOn σ (feasibleInputSet Υlam B) 1 ∧
        (Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)).real
          {ω | randomMollifiedDev B Υlam lam Plam σ θ γ ω ≤
              (1 * mollifiedCoeffMax 1 lam θ / (densityMin Υlam Plam * Real.sqrt (1 : ℕ))) *
                (1 + |σ 0| / 1 + (3 + 2 * (|σ 0| / 1)) *
                  Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν))) ∨
            randomMollifiedDev B Υlam lam Plam σ θ γ ω ≤
              (1 * mollifiedCoeffMax 1 lam θ / (densityMin Υlam Plam * Real.sqrt (1 : ℕ))) *
                (paramNormMax Υlam * augInputL2Norm B + |σ 0| / 1 +
                  ((Metric.diam Υlam + 2 * paramNormMax Υlam) * augInputL2Norm B +
                    2 * (|σ 0| / 1)) * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))} <
          1 - ν := by
  intro B γ₁ γ₂ Υ lam Υlam Plam θ γ ν
  have hB_meas : MeasurableSet B := (isCompact_closedBall _ _).isClosed.measurableSet
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume _ (by norm_num)
  have hB_top : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hΥ_bd : Bornology.IsBounded Υ := ((Set.finite_singleton γ₂).insert γ₁).isBounded
  have hΥ_adm : IsAdmissibleParamSet Υ := isAdmissibleParamSet_iff.mpr
    ⟨hΥ_bd, fun φ hφ hzero ↦ by
      rcases hφ with rfl | hφ₂
      · rw [paramWeight_paramVec] at hzero
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero; norm_num at h1
      · rw [Set.mem_singleton_iff] at hφ₂; subst hφ₂; rw [paramWeight_paramVec] at hzero
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero; norm_num at h1⟩
  let C₁ := boxSet (fun k ↦ γ₁ k - 1 / lam) (fun k ↦ γ₁ k + 1 / lam)
  let C₂ := boxSet (fun k ↦ γ₂ k - 1 / lam) (fun k ↦ γ₂ k + 1 / lam)
  have hΥlam_union : Υlam = C₁ ∪ C₂ := by
    ext φ; simp only [Υlam, Υ, C₁, C₂, mem_lambdaExpandedSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, Set.mem_union, mem_boxSet_iff,
      abs_sub_le_iff_mem_Icc]
  have hC₂_meas :=
    (isClosed_boxSet (fun k ↦ γ₂ k - 1 / lam) (fun k ↦ γ₂ k + 1 / lam)).measurableSet
  have hΥlam_meas : MeasurableSet Υlam := by
    rw [hΥlam_union]; exact (isClosed_boxSet _ _).measurableSet.union hC₂_meas
  have hΥlam_bd : Bornology.IsBounded Υlam := isBounded_lambdaExpandedSet (by norm_num) hΥ_bd
  have hdisj : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun φ h1 h2 ↦ by
    have hc1 := (mem_boxSet_iff.mp h1) 0; have hc2 := (mem_boxSet_iff.mp h2) 0
    dsimp only [γ₁, γ₂, lam] at hc1 hc2; rw [pvec1_zero] at hc1 hc2; linarith [hc1.1, hc2.2]
  have hvol_Υlam : volume Υlam = ENNReal.ofReal 8 := by
    rw [hΥlam_union, measure_union hdisj hC₂_meas, volume_boxSet_eq, volume_boxSet_eq,
      Fin.prod_univ_two, Fin.prod_univ_two]; dsimp only [lam]; ring_nf; norm_num
  obtain ⟨hvol_real_Υlam, hP_valid, hpmin_eq⟩ :=
    uniform_density_valid_and_min hΥlam_meas (by norm_num) hvol_Υlam
  have hfeas_ge : ∀ u ∈ feasibleInputSet Υlam B, 1 ≤ u := by
    intro u hu; rcases mem_feasibleInputSet_iff.mp hu with ⟨φ, hφ, x, hx, rfl⟩
    have hx0 : |x 0| ≤ 1 / 10 := (Real.norm_eq_abs (x 0)).symm.trans_le
      ((PiLp.norm_apply_le x 0).trans
        (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx))
    have hφ_bd : |φ 0| ≤ 4 ∧ 9 ≤ φ 1 := by
      rw [hΥlam_union] at hφ; rcases hφ with h1 | h2
      · have a0 := (mem_boxSet_iff.mp h1) 0; have a1 := (mem_boxSet_iff.mp h1) 1
        dsimp only [γ₁, lam] at a0 a1; rw [pvec1_zero] at a0; rw [pvec1_one] at a1
        exact ⟨abs_le.mpr ⟨by linarith [a0.1], by linarith [a0.2]⟩, by linarith [a1.1]⟩
      · have a0 := (mem_boxSet_iff.mp h2) 0; have a1 := (mem_boxSet_iff.mp h2) 1
        dsimp only [γ₂, lam] at a0 a1; rw [pvec1_zero] at a0; rw [pvec1_one] at a1
        exact ⟨abs_le.mpr ⟨by linarith [a0.1], by linarith [a0.2]⟩, by linarith [a1.1]⟩
    have hprod : |x 0 * φ 0| ≤ 2 / 5 := by rw [abs_mul]; nlinarith [abs_nonneg (x 0)]
    rw [inner_augInput_one]; linarith [(abs_le.mp hprod).1, hφ_bd.2]
  have hγ_mem : ∀ i : Fin 1, γ i ∈ Υ := fun i ↦ by fin_cases i; simp [γ, Υ]
  set bnd1 := (1 * mollifiedCoeffMax 1 lam θ / (densityMin Υlam Plam * Real.sqrt (1 : ℕ))) *
    (1 + |(0 : ℝ)| / 1 + (3 + 2 * (|(0 : ℝ)| / 1)) * Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))
  set bnd2 := (1 * mollifiedCoeffMax 1 lam θ / (densityMin Υlam Plam * Real.sqrt (1 : ℕ))) *
    (paramNormMax Υlam * augInputL2Norm B + |(0 : ℝ)| / 1 +
      ((Metric.diam Υlam + 2 * paramNormMax Υlam) * augInputL2Norm B + 2 * (|(0 : ℝ)| / 1)) *
        Real.sqrt ((1 / 2 : ℝ) * Real.log (1 / ν)))
  set M := max 1 (max bnd1 bnd2 + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gt1 : bnd1 < M :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left bnd1 bnd2) (lt_add_one _)) (le_max_right 1 _)
  have hM_gt2 : bnd2 < M :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right bnd1 bnd2) (lt_add_one _)) (le_max_right 1 _)
  let σ : ℝ → ℝ := fun u ↦ M * min 1 |u|
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ_const : ∀ u ∈ feasibleInputSet Υlam B, σ u = M := fun u hu ↦ by
    simp [σ, min_eq_left ((hfeas_ge u hu).trans (le_abs_self u))]
  refine ⟨Metric.mem_closedBall_self (by norm_num), convex_closedBall _ _,
    isCompact_closedBall _ _, hB_pos, hB_top, hΥ_adm, isLambdaExpansion_lambdaExpandedSet,
    hΥlam_bd, hP_valid, by rw [hpmin_eq]; norm_num, hγ_mem, by dsimp only [ν]; norm_num, σ,
    by dsimp only [σ]; fun_prop, ?_, hσ0,
    isBoundedOscOn_iff.mpr ⟨zero_lt_one, fun u hu v hv ↦ by
      rw [hσ_const u hu, hσ_const v hv]; norm_num⟩,
    isLipschitzActOn_iff.mpr ⟨zero_lt_one, fun u hu v hv ↦ by
      rw [hσ_const u hu, hσ_const v hv, sub_self, abs_zero, one_mul]; exact abs_nonneg _⟩, ?_⟩
  · rw [isNonlinearAct_iff]; rintro ⟨m, c, h⟩
    have hm1 := h (-1); have h0 := h 0; have h1 := h 1
    rw [hσ0] at h0; simp only [σ, abs_neg, abs_one, min_self, mul_one] at hm1 h1; linarith
  · have : IsProbabilityMeasure (paramDensityMeasure Υlam Plam) := hP_valid.isProbabilityMeasure
    set π := Measure.pi (fun _ : Fin 1 ↦ paramDensityMeasure Υlam Plam)
    let Q₂ := mollifiedSupportCube lam γ₂
    have hQ₂_sub : Q₂ ⊆ Υlam := (isLambdaExpansion_iff.mp isLambdaExpansion_lambdaExpandedSet) γ₂
      (Set.mem_insert_of_mem γ₁ (Set.mem_singleton γ₂))
    have hQ₂_meas : MeasurableSet Q₂ := (isOpen_mollifiedSupportCube lam γ₂).measurableSet
    set E₂ : Set (Fin 1 → EuclideanSpace ℝ (Fin (1 + 1))) := {ω | ω 0 ∈ Q₂}
    have hE₂_meas : MeasurableSet E₂ := hQ₂_meas.preimage (measurable_pi_apply 0)
    have hπ_E₂ : π.real E₂ = 1 / 2 := by
      rw [probReal_eval_zero_uniform hP_valid hQ₂_meas hQ₂_sub, Measure.real,
        volume_mollifiedSupportCube_eq zero_lt_one γ₂, hvol_real_Υlam]; norm_num
    have hmoll_M : ∀ x ∈ B, mollifiedApprox Υlam lam σ θ γ x = M := fun x hx ↦ by
      rw [mollifiedApprox_apply]
      have hcongr : Set.EqOn (fun φ ↦ mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ)
          (fun φ ↦ mollifiedCoeff lam θ γ φ * M) Υlam := fun φ hφ ↦ by
        dsimp only; rw [hσ_const _ (inner_augInput_mem_feasibleInputSet hφ hx)]
      rw [MeasureTheory.setIntegral_congr_fun hΥlam_meas hcongr, MeasureTheory.integral_mul_const,
        setIntegral_mollifiedCoeff isLambdaExpansion_lambdaExpandedSet zero_lt_one θ hγ_mem,
        Fin.sum_univ_one]; simp [θ]
    refine lt_of_le_of_lt (measureReal_mono (s₂ := E₂ᶜ) fun ω hG hω_Q₂ ↦ ?_) ?_
    · have hnot_Q₁ : ω 0 ∉ mollifiedSupportCube lam γ₁ := fun h1 ↦ by
        have hk1 := (mem_mollifiedSupportCube_iff.mp h1) 0
        have hk2 := (mem_mollifiedSupportCube_iff.mp hω_Q₂) 0
        dsimp only [γ₁, γ₂, lam] at hk1 hk2; rw [pvec1_zero] at hk1 hk2; linarith [hk1.1, hk2.2]
      have hcoeff0 : optRandomCoeff lam Plam θ γ ω 0 = 0 := by
        rw [optRandomCoeff_apply, mollifiedCoeff_apply, Fin.sum_univ_one, show γ 0 = γ₁ from rfl,
          mollifiedDelta_sub_eq_zero_of_not_mem zero_lt_one hnot_Q₁, mul_zero, zero_div]
      have heq_M : Set.EqOn (fun x ↦ mollifiedApprox Υlam lam σ θ γ x -
          baseApprox σ (optRandomCoeff lam Plam θ γ ω) ω x) (fun _ ↦ M) B := fun x hx ↦ by
        dsimp only
        rw [hmoll_M x hx, baseApprox_apply, Fin.sum_univ_one, hcoeff0, zero_mul, sub_zero]
      have hdev_M : randomMollifiedDev B Υlam lam Plam σ θ γ ω = M := by
        rw [randomMollifiedDev_apply, l2UnifNorm_congr_on hB_meas heq_M,
          l2UnifNorm_const hB_pos.ne' hB_top M, abs_of_pos hM_pos]
      rw [Set.mem_ofPred_eq, hdev_M, hσ0] at hG; exact hG.elim hM_gt1.not_ge hM_gt2.not_ge
    · rw [probReal_compl_eq_one_sub hE₂_meas, hπ_E₂]; dsimp only [ν]; norm_num

end Papers.arxiv_2303_16251

end
