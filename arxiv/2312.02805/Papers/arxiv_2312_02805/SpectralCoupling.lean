module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.HoffmanWielandt
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Wasserstein
public import TauCeti.Probability.Quantile
public import PaperLib.Probability.Cdf.LevyDistance
public import PaperLib.Probability.RandomMatrix.SpectralPerturbation
public import Papers.arxiv_2312_02805.ModelDefs

/-!
# Spectral Lévy Perturbation, Quantile Weights, Bernoulli Coupling, and Ensemble Reductions

Spectral perturbation, coupling, and ensemble reduction machinery for inhomogeneous Erdős–Rényi
random graphs (`arXiv:2312.02805v1`):

1. **Hoffman–Wielandt cubic Lévy bound and weak convergence equivalence**:
   `levyDist_spectralMeasure_pow_three_le_trace_sq`, `levyDist_le_levyProkhorovDist`,
   `continuous_levyDist_probabilityMeasure`, `tendsto_probabilityMeasure_iff_tendsto_levyDist_zero`,
   `tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb`, and
   `tendstoSpectralDistributionInProb_congr_of_levyDist_inProb`.
2. **Canonical quantile weight realization**: `quantileWeightArray` and
   `hasLimitingWeightLaw_quantileWeightArray` with quantitative `(2 * (N + 1))⁻¹` Lévy bound.
3. **Optimal Bernoulli matrix coupling**: `bernoulliCouplingMeasure`,
   `exists_coupled_symmetricBernoulliMatrix`, and expected cubic Lévy bounds
   `integral_levyDist_pow_three_bernoulliCoupling_le` and
   `integral_levyDist_pow_three_zeroDiag_bernoulliCoupling_le`.
4. **Sparse diagonal removal and dense diagonal/mean-centering reductions**:
   `tendstoSpectralDistributionInProb_zeroDiag_sparseScaledAdj_iff` and
   `tendstoSpectralDistributionInProb_zeroDiag_centered_denseScaledAdj_iff`.

## Main declarations

* `Papers.«arxiv-2312.02805».levyDist_spectralMeasure_pow_three_le_trace_sq`,
  `tendsto_probabilityMeasure_iff_tendsto_levyDist_zero`,
  `tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb`,
  `tendstoSpectralDistributionInProb_congr_of_levyDist_inProb`.
* `Papers.«arxiv-2312.02805».quantileWeightArray`, `hasLimitingWeightLaw_quantileWeightArray`.
* `Papers.«arxiv-2312.02805».exists_coupled_symmetricBernoulliMatrix`,
  `integral_levyDist_pow_three_bernoulliCoupling_le`.
* `Papers.«arxiv-2312.02805».tendstoSpectralDistributionInProb_zeroDiag_sparseScaledAdj_iff`,
  `tendstoSpectralDistributionInProb_zeroDiag_centered_denseScaledAdj_iff`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.1 (`\label{theorem:dense}`) and Section 2.2 (`\label{item:A3}`): limiting weight law
  realization and dense-regime diagonal/centering reductions.
* Section 2.3 (`\label{fact:HW}`, `\label{fact:coupling}`): Hoffman–Wielandt cubic Lévy inequality
  and optimal Bernoulli edge coupling.
* Section 3 (`\label{pap1-zerodiagonal}`): self-loop diagonal removal for scaled adjacency matrices.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Hoffman–Wielandt cubic Lévy bound and weak convergence equivalence -/

/-- For any real Hermitian `N × N` matrix `D`, `(D ^ 2).trace` equals the sum of squared entries. -/
theorem trace_sq_eq_sum_sq_of_isHermitian {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.IsHermitian) :
    (D ^ 2).trace = ∑ i : Fin N, ∑ j : Fin N, (D i j) ^ 2 := by
  simp only [sq, Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : D j i = D i j := by simpa [conjTranspose_apply] using congrFun (congrFun hD i) j
  rw [hsym]

private lemma frobenius_norm_sq_eq_trace_sq {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.IsHermitian) :
    (open scoped Matrix.Norms.Frobenius in ‖D‖ ^ 2) = (D ^ 2).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
    trace_sq_eq_sum_sq_of_isHermitian hD]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Hoffman–Wielandt cubic Lévy distance bound between empirical spectral distributions of real
symmetric `N × N` matrices. -/
theorem levyDist_spectralMeasure_pow_three_le_trace_sq {N : ℕ} [NeZero N]
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (levyDist (A.spectralMeasure hA : Measure ℝ) (B.spectralMeasure hB : Measure ℝ)) ^ 3 ≤
      ((N : ℝ))⁻¹ * ((A - B) ^ 2).trace := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hHW : ∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 ≤ ((A - B) ^ 2).trace := by
    open scoped Matrix.Norms.Frobenius in
    rw [← frobenius_norm_sq_eq_trace_sq (hA.sub hB)]
    exact hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hB
  set S : ℝ := ((N : ℝ))⁻¹ * ((A - B) ^ 2).trace
  have hsum_nn : 0 ≤ ∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S := mul_nonneg (inv_nonneg.mpr hN_pos.le) (hsum_nn.trans hHW)
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have htr0 : ((A - B) ^ 2).trace ≤ 0 :=
      (mul_eq_zero.mp hS0.symm).resolve_left (inv_ne_zero hN_pos.ne') |>.le
    have heig_eq : hA.eigenvalues₀ = hB.eigenvalues₀ := funext fun i ↦ sub_eq_zero.mp <|
      sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (le_antisymm (hHW.trans htr0) hsum_nn) i (Finset.mem_univ i)
    have hmeas_eq : A.spectralMeasure hA = B.spectralMeasure hB := by
      rw [spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
        spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀, heig_eq]
    rw [hmeas_eq, levyDist_self]; norm_num [← hS0]
  · let η : ℝ := S ^ ((1 : ℝ) / 3)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hS_pos _
    have hη_cube : η ^ 3 = S := by
      rw [← Real.rpow_natCast η 3, ← Real.rpow_mul hS_pos.le]; norm_num
    let π := (spectralCoupling A B hA hB : Measure (ℝ × ℝ))
    have hfst : π.map Prod.fst = (A.spectralMeasure hA : Measure ℝ) :=
      (Measure.ext fun s hs ↦ by
        rw [Measure.map_apply measurable_fst hs, Measure.fst_apply hs]).trans
        (fst_spectralCoupling A B hA hB)
    have hsnd : π.map Prod.snd = (B.spectralMeasure hB : Measure ℝ) :=
      (Measure.ext fun s hs ↦ by
        rw [Measure.map_apply measurable_snd hs, Measure.snd_apply hs]).trans
        (snd_spectralCoupling A B hA hB)
    have htail : π.real {p : ℝ × ℝ | η < |p.1 - p.2|} ≤ η := by
      have hm : MeasurableSet {p : ℝ × ℝ | η < |p.1 - p.2|} :=
        measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).abs.measurable
      have hπ_def : π = (empiricalMeasureOfFintype
          (fun i ↦ (hA.eigenvalues₀ i, hB.eigenvalues₀ i)) : Measure (ℝ × ℝ)) :=
        congrArg ProbabilityMeasure.toMeasure (spectralCoupling_def A B hA hB)
      have hcard : ((Fintype.card (Fin (Fintype.card (Fin N))) : ℕ) : ℝ)⁻¹ = ((N : ℝ))⁻¹ := by simp
      rw [← integral_indicator_one hm, hπ_def,
        ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        toFiniteMeasure_empiricalMeasureOfFintype,
        integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul, hcard]
      have hpt (i : Fin (Fintype.card (Fin N))) :
          ({p : ℝ × ℝ | η < |p.1 - p.2|}).indicator (1 : ℝ × ℝ → ℝ)
              (hA.eigenvalues₀ i, hB.eigenvalues₀ i) ≤
            (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 / η ^ 2 := by
        by_cases hi : η < |hA.eigenvalues₀ i - hB.eigenvalues₀ i|
        · rw [indicator_of_mem hi, Pi.one_apply, le_div_iff₀ (sq_pos_of_pos hη_pos), one_mul,
            ← sq_abs (hA.eigenvalues₀ i - hB.eigenvalues₀ i)]
          exact pow_le_pow_left₀ hη_pos.le hi.le 2
        · rw [indicator_of_notMem hi]; positivity
      calc ((N : ℝ))⁻¹ * ∑ i, _
          ≤ ((N : ℝ))⁻¹ * ∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 / η ^ 2 := by
            gcongr with i; exact hpt i
        _ = (((N : ℝ))⁻¹ * ∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2) / η ^ 2 := by
            rw [← Finset.sum_div, mul_div_assoc]
        _ ≤ S / η ^ 2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hHW (inv_nonneg.mpr hN_pos.le)) (sq_nonneg η)
        _ = η := by rw [← hη_cube]; field_simp [hη_pos.ne']
    have hL : levyDist (A.spectralMeasure hA : Measure ℝ)
        (B.spectralMeasure hB : Measure ℝ) ≤ η := by
      simpa only [max_self] using levyDist_le_of_coupling hfst hsnd hη_pos.le htail
    exact (pow_le_pow_left₀ (levyDist_nonneg _ _) hL 3).trans_eq hη_cube

/-- On real probability measures, `levyDist` is bounded above by `levyProkhorovDist`. -/
theorem levyDist_le_levyProkhorovDist (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    levyDist μ ν ≤ levyProkhorovDist μ ν := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := levyProkhorovDist μ ν + δ
  have hLP_nn : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
  have hε : 0 < ε := by positivity
  have hlt : levyProkhorovEDist μ ν < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top μ ν)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (lt_add_of_pos_right _ hδ)
  have hthick (a : ℝ) : Metric.thickening ε (Iic a) ⊆ Iic (a + ε) := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy
    rw [Real.dist_eq] at hyz
    exact mem_Iic.mpr (by linarith [mem_Iic.mp hz, (abs_lt.mp hyz).1, (abs_lt.mp hyz).2])
  refine levyDist_le_of_forall_cdf hε fun x ↦ ⟨?_, ?_⟩
  · have h1 : μ (Iic (x - ε)) ≤ ν (Iic x) + ENNReal.ofReal ε :=
      (left_measure_le_of_levyProkhorovEDist_lt hlt measurableSet_Iic).trans <| by
        rw [ENNReal.toReal_ofReal hε.le]; gcongr
        exact (hthick (x - ε)).trans_eq (by rw [sub_add_cancel])
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top ν _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le,
      ← measureReal_def, ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real] at h2
    linarith
  · have h1 : ν (Iic x) ≤ μ (Iic (x + ε)) + ENNReal.ofReal ε :=
      (right_measure_le_of_levyProkhorovEDist_lt hlt measurableSet_Iic).trans <| by
        rw [ENNReal.toReal_ofReal hε.le]; gcongr; exact hthick x
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le,
      ← measureReal_def, ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real] at h2
    exact h2

/-- Continuity of `levyDist` on `ProbabilityMeasure ℝ × ProbabilityMeasure ℝ`. -/
theorem continuous_levyDist_probabilityMeasure :
    Continuous (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      levyDist (p.1 : Measure ℝ) (p.2 : Measure ℝ)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨μ₀, ν₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let U₁ := LevyProkhorov.ofMeasure ⁻¹' Metric.ball (LevyProkhorov.ofMeasure μ₀) (ε / 2)
  let U₂ := LevyProkhorov.ofMeasure ⁻¹' Metric.ball (LevyProkhorov.ofMeasure ν₀) (ε / 2)
  have hU₁ : U₁ ∈ 𝓝 μ₀ := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure
    (Ω := ℝ)).continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
  have hU₂ : U₂ ∈ 𝓝 ν₀ := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure
    (Ω := ℝ)).continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
  refine mem_of_superset (prod_mem_nhds hU₁ hU₂) ?_
  rintro ⟨μ, ν⟩ ⟨hμ, hν⟩
  have hd₁ : levyDist (μ : Measure ℝ) (μ₀ : Measure ℝ) < ε / 2 :=
    (levyDist_le_levyProkhorovDist _ _).trans_lt
      (by simpa [U₁, LevyProkhorov.dist_probabilityMeasure_def] using hμ)
  have hd₂ : levyDist (ν : Measure ℝ) (ν₀ : Measure ℝ) < ε / 2 :=
    (levyDist_le_levyProkhorovDist _ _).trans_lt
      (by simpa [U₂, LevyProkhorov.dist_probabilityMeasure_def] using hν)
  change dist (levyDist (μ : Measure ℝ) (ν : Measure ℝ))
    (levyDist (μ₀ : Measure ℝ) (ν₀ : Measure ℝ)) < ε
  rw [Real.dist_eq, abs_lt]
  have ht1 := levyDist_triangle (μ : Measure ℝ) (μ₀ : Measure ℝ) (ν : Measure ℝ)
  have ht2 := levyDist_triangle (μ₀ : Measure ℝ) (ν₀ : Measure ℝ) (ν : Measure ℝ)
  have ht3 := levyDist_triangle (μ₀ : Measure ℝ) (μ : Measure ℝ) (ν₀ : Measure ℝ)
  have ht4 := levyDist_triangle (μ : Measure ℝ) (ν : Measure ℝ) (ν₀ : Measure ℝ)
  have hs1 := levyDist_symm (μ₀ : Measure ℝ) (μ : Measure ℝ)
  have hs2 := levyDist_symm (ν₀ : Measure ℝ) (ν : Measure ℝ)
  exact ⟨by linarith, by linarith⟩

private lemma exists_continuousAt_cdf_mem_Ioo (μ : Measure ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ContinuousAt (cdf μ) c := by
  by_contra hno; push Not at hno
  have hzero : volume (Ioo a b) = 0 := measure_mono_null (fun x hx ↦ hno x hx)
    ((monotone_cdf μ).countable_not_continuousAt.measure_zero volume)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero; linarith

private lemma tendsto_of_tendsto_levyDist_nat {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ}
    (hL : Tendsto (fun n ↦ levyDist (μs n : Measure ℝ) (μ : Measure ℝ)) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, a ≤ b ∧ ContinuousAt (cdf (μ : Measure ℝ)) a ∧
    ContinuousAt (cdf (μ : Measure ℝ)) b ∧ s = Ioc a b}
  have hpi : IsPiSystem S := by
    rintro _ ⟨a₁, b₁, -, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, -, ha₂, hb₂, rfl⟩ hne
    rw [Ioc_inter_Ioc] at hne ⊢
    obtain ⟨x, hx₁, hx₂⟩ := hne
    refine ⟨max a₁ a₂, min b₁ b₂, hx₁.le.trans hx₂, ?_, ?_, rfl⟩
    · rcases max_choice a₁ a₂ with h | h <;> rwa [h]
    · rcases min_choice b₁ b₂ with h | h <;> rwa [h]
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
    (by rintro _ ⟨a, b, -, -, -, rfl⟩; exact measurableSet_Ioc) (fun u hu x hxu ↦ ?_) ?_
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu x hxu
    obtain ⟨a, ha, hca⟩ := exists_continuousAt_cdf_mem_Ioo (μ : Measure ℝ) (sub_lt_self x hr)
    obtain ⟨b, hb, hcb⟩ := exists_continuousAt_cdf_mem_Ioo (μ : Measure ℝ)
      (lt_add_of_pos_right x hr)
    refine ⟨Ioc a b, ⟨a, b, (ha.2.trans hb.1).le, hca, hcb, rfl⟩,
      mem_of_superset (Ioo_mem_nhds ha.2 hb.1) Ioo_subset_Ioc_self, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ha.1, hy.1], by linarith [hb.2, hy.2]⟩
  · rintro _ ⟨a, b, hab, hca, hcb, rfl⟩
    have hcdf_pt {c : ℝ} (hc : ContinuousAt (cdf (μ : Measure ℝ)) c) :
        Tendsto (fun n ↦ cdf (μs n : Measure ℝ) c) atTop (𝓝 (cdf (μ : Measure ℝ) c)) := by
      set d : ℕ → ℝ := fun n ↦ levyDist (μ : Measure ℝ) (μs n : Measure ℝ)
      have hd : Tendsto d atTop (𝓝 0) := by simpa [d, levyDist_symm] using hL
      have hlow : Tendsto (fun n ↦ cdf (μ : Measure ℝ) (c - d n) - d n) atTop
          (𝓝 (cdf (μ : Measure ℝ) c)) := by
        simpa using (hc.tendsto.comp (by simpa using (tendsto_const_nhds (x := c)).sub hd)).sub hd
      have hhigh : Tendsto (fun n ↦ cdf (μ : Measure ℝ) (c + d n) + d n) atTop
          (𝓝 (cdf (μ : Measure ℝ) c)) := by
        simpa using (hc.tendsto.comp (by simpa using (tendsto_const_nhds (x := c)).add hd)).add hd
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
        (fun n ↦ (forall_cdf_levyDist (μ : Measure ℝ) (μs n : Measure ℝ) c).1)
        (fun n ↦ (forall_cdf_levyDist (μ : Measure ℝ) (μs n : Measure ℝ) c).2)
    have hreal : Tendsto (fun n ↦ (μs n : Measure ℝ).real (Ioc a b)) atTop
        (𝓝 ((μ : Measure ℝ).real (Ioc a b))) := by
      simp_rw [Measure.measureReal_Ioc_eq_cdf_sub _ hab]; exact (hcdf_pt hcb).sub (hcdf_pt hca)
    have hnn : ∀ ρ : ProbabilityMeasure ℝ,
        ρ (Ioc a b) = Real.toNNReal ((ρ : Measure ℝ).real (Ioc a b)) := fun ρ ↦ by
      ext; simp [ProbabilityMeasure.coeFn_def, Measure.real]
    simp_rw [hnn]; exact (continuous_real_toNNReal.tendsto _).comp hreal

private lemma exists_levyDist_lt_imp_mem_nhds {μ : ProbabilityMeasure ℝ}
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : ProbabilityMeasure ℝ,
      levyDist (ν : Measure ℝ) (μ : Measure ℝ) < δ → ν ∈ U := by
  by_contra hno; push Not at hno
  choose ν hν_lt hνU using fun m : ℕ ↦ hno (((m : ℝ) + 1)⁻¹) (by positivity)
  have hd : Tendsto (fun m ↦ levyDist (ν m : Measure ℝ) (μ : Measure ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ levyDist_nonneg _ _) (fun m ↦ (hν_lt m).le)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨m, hm⟩ := ((tendsto_of_tendsto_levyDist_nat hd).eventually hU).exists
  exact hνU m hm

/-- Weak convergence of real probability measures is equivalent to `levyDist → 0`. -/
theorem tendsto_probabilityMeasure_iff_tendsto_levyDist_zero {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ levyDist (μs i : Measure ℝ) (μ : Measure ℝ)) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcont : Continuous (fun ν : ProbabilityMeasure ℝ ↦
        levyDist (ν : Measure ℝ) (μ : Measure ℝ)) :=
      continuous_levyDist_probabilityMeasure.comp (continuous_id.prodMk continuous_const)
    simpa only [Function.comp_def, levyDist_self] using (hcont.tendsto μ).comp h
  · rw [tendsto_def]; intro U hU
    obtain ⟨δ, hδ, himp⟩ := exists_levyDist_lt_imp_mem_nhds hU
    filter_upwards [h.eventually (gt_mem_nhds hδ)] with i hi using himp (μs i) hi

/-- Equivalence between `TendstoSpectralDistributionInProb` and convergence in probability of
`levyDist` to `0`. -/
theorem tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TendstoSpectralDistributionInProb P M hM μ ↔
      ∀ {δ : ℝ}, 0 < δ → Tendsto (fun n ↦ (P n).real {ω : Ω n |
        δ ≤ levyDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ}) atTop (𝓝 0) := by
  rw [tendstoSpectralDistributionInProb_iff_levyProkhorov]
  refine ⟨fun hLP {δ} hδ ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono fun ω hω ↦ hω.trans (levyDist_le_levyProkhorovDist _ _)) (hLP hδ),
    fun hL {ε} hε ↦ ?_⟩
  let μP : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hU : {ν : ProbabilityMeasure ℝ | levyProkhorovDist (ν : Measure ℝ) μ < ε} ∈ 𝓝 μP := by
    refine (((LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := ℝ)).tendsto
      μP).eventually (Metric.ball_mem_nhds _ hε)).mono fun ν hν ↦ ?_
    simpa [LevyProkhorov.dist_probabilityMeasure_def, μP] using hν
  obtain ⟨δ, hδ, himp⟩ := exists_levyDist_lt_imp_mem_nhds hU
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) (hL hδ)
  by_contra hlt
  have hmem : levyProkhorovDist ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) μ < ε :=
    himp ((M n ω).spectralMeasure (hM n ω)) (not_le.mp hlt)
  exact not_lt_of_ge hω hmem

/-- Transfer of `TendstoSpectralDistributionInProb` across two random matrix sequences whose
empirical spectral distributions satisfy `levyDist → 0` in probability. -/
theorem tendstoSpectralDistributionInProb_congr_of_levyDist_inProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] {𝕜 : Type*} [RCLike 𝕜] {M₁ M₂ : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
    (hM₁ : ∀ n ω, (M₁ n ω).IsHermitian) (hM₂ : ∀ n ω, (M₂ n ω).IsHermitian)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hdist : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun n ↦ (P n).real {ω : Ω n |
      δ ≤ levyDist ((M₁ n ω).spectralMeasure (hM₁ n ω) : Measure ℝ)
        ((M₂ n ω).spectralMeasure (hM₂ n ω) : Measure ℝ)}) atTop (𝓝 0)) :
    TendstoSpectralDistributionInProb P M₁ hM₁ μ ↔
      TendstoSpectralDistributionInProb P M₂ hM₂ μ := by
  rw [tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb,
    tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb]
  have hstep : ∀ {A B : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
      (hA : ∀ n ω, (A n ω).IsHermitian) (hB : ∀ n ω, (B n ω).IsHermitian),
      (∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω |
        δ ≤ levyDist ((A n ω).spectralMeasure (hA n ω) : Measure ℝ)
          ((B n ω).spectralMeasure (hB n ω) : Measure ℝ)}) atTop (𝓝 0)) →
      (∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω |
        δ ≤ levyDist ((A n ω).spectralMeasure (hA n ω) : Measure ℝ) μ}) atTop (𝓝 0)) →
      ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω |
        δ ≤ levyDist ((B n ω).spectralMeasure (hB n ω) : Measure ℝ) μ}) atTop (𝓝 0) := by
    intro A B hA hB hAB hAμ δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using (hAB _ (half_pos hδ)).add (hAμ _ (half_pos hδ)))
    let E₁ : Set (Ω n) := {ω | δ / 2 ≤
      levyDist ((A n ω).spectralMeasure (hA n ω) : Measure ℝ)
        ((B n ω).spectralMeasure (hB n ω) : Measure ℝ)}
    let E₂ : Set (Ω n) := {ω | δ / 2 ≤ levyDist ((A n ω).spectralMeasure (hA n ω) : Measure ℝ) μ}
    refine (measureReal_mono (s₂ := E₁ ∪ E₂) (fun ω hω ↦ ?_) (measure_ne_top (P n) _)).trans
      (measureReal_union_le E₁ E₂)
    by_contra hno
    have h1 : levyDist ((A n ω).spectralMeasure (hA n ω) : Measure ℝ)
        ((B n ω).spectralMeasure (hB n ω) : Measure ℝ) < δ / 2 :=
      not_le.mp fun h ↦ hno (Or.inl h)
    have h2 : levyDist ((A n ω).spectralMeasure (hA n ω) : Measure ℝ) μ < δ / 2 :=
      not_le.mp fun h ↦ hno (Or.inr h)
    have htri := levyDist_triangle ((B n ω).spectralMeasure (hB n ω) : Measure ℝ)
      ((A n ω).spectralMeasure (hA n ω) : Measure ℝ) μ
    rw [levyDist_symm ((B n ω).spectralMeasure (hB n ω) : Measure ℝ)
      ((A n ω).spectralMeasure (hA n ω) : Measure ℝ)] at htri
    change δ ≤ _ at hω; linarith
  refine ⟨fun h {δ} hδ ↦ hstep hM₁ hM₂ (fun _ ↦ hdist) (fun _ ↦ h) δ hδ,
    fun h {δ} hδ ↦ hstep hM₂ hM₁ (fun _ hη ↦ ?_) (fun _ ↦ h) δ hδ⟩
  simpa only [levyDist_symm ((M₂ _ _).spectralMeasure _ : Measure ℝ)] using hdist hη

/-! ### 2. Canonical quantile weight array realizing `HasLimitingWeightLaw` -/

/-- Canonical deterministic triangular weight array associated to `μ_w : ProbabilityMeasure ℝ` via
midpoint quantiles `((i + 1 / 2) / N)`. -/
def quantileWeightArray (μ_w : ProbabilityMeasure ℝ) : ℕ → ℕ → ℝ :=
  fun N i ↦ if i < N then max ((μ_w : Measure ℝ).quantile (((i : ℝ) + 1 / 2) / (N : ℝ))) 0 else 0

theorem quantileWeightArray_def (μ_w : ProbabilityMeasure ℝ) :
    quantileWeightArray μ_w = fun (N i : ℕ) ↦
      if i < N then max ((μ_w : Measure ℝ).quantile (((i : ℝ) + 1 / 2) / (N : ℝ))) 0 else 0 := by
  rfl

/-- All entries of `quantileWeightArray μ_w` are non-negative. -/
theorem quantileWeightArray_nonneg (μ_w : ProbabilityMeasure ℝ) (N i : ℕ) :
    0 ≤ quantileWeightArray μ_w N i := by
  rw [quantileWeightArray_def]; dsimp only; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Quantitative Lévy distance bound `(2 * (N + 1))⁻¹` for `quantileWeightArray μ_w`. -/
theorem levyDist_empiricalWeightMeasure_quantileWeightArray_le
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Iio 0) = 0) (N : ℕ) :
    levyDist (empiricalWeightMeasure (quantileWeightArray μ_w) (N + 1) : Measure ℝ)
      (μ_w : Measure ℝ) ≤ (2 * ((N + 1 : ℕ) : ℝ))⁻¹ := by
  classical
  set nR : ℝ := ((N + 1 : ℕ) : ℝ)
  have hn_pos : 0 < nR := by positivity
  set ε : ℝ := (2 * nR)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), y ∈ Ici (0 : ℝ) := by
    rw [ae_iff, show {y : ℝ | y ∉ Ici (0 : ℝ)} = Iio 0 by ext; simp]; exact hμ
  have hks (x : ℝ) : |cdf (empiricalWeightMeasure (quantileWeightArray μ_w) (N + 1) : Measure ℝ) x -
      cdf (μ_w : Measure ℝ) x| ≤ ε := by
    set p : ℝ := cdf (μ_w : Measure ℝ) x
    have hp0 : 0 ≤ p := cdf_nonneg (μ_w : Measure ℝ) x
    have hp1 : p ≤ 1 := cdf_le_one (μ_w : Measure ℝ) x
    set S : Finset (Fin (N + 1)) :=
      Finset.univ.filter fun i : Fin (N + 1) ↦ (i.val : ℝ) + 1 / 2 ≤ p * nR
    have hcdf_emp :
        cdf (empiricalWeightMeasure (quantileWeightArray μ_w) (N + 1) : Measure ℝ) x =
          nR⁻¹ * (S.card : ℝ) := by
      rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, integral_empiricalWeightMeasure]
      congr 1; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have ht0 : 0 < (((i.val : ℝ) + 1 / 2) / nR) := div_pos (by positivity) hn_pos
      have ht1 : (((i.val : ℝ) + 1 / 2) / nR) < 1 := by
        rw [div_lt_one hn_pos]
        have hi1 : (i.val : ℝ) + 1 ≤ nR := by dsimp [nR]; exact_mod_cast i.isLt
        linarith
      have hq_eq : quantileWeightArray μ_w (N + 1) i.val =
          (μ_w : Measure ℝ).quantile (((i.val : ℝ) + 1 / 2) / nR) := by
        rw [quantileWeightArray_def]; dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
        exact max_eq_left (ordConnected_Ici.quantile_mem hae ht0 ht1)
      have hiff : quantileWeightArray μ_w (N + 1) i.val ≤ x ↔ (i.val : ℝ) + 1 / 2 ≤ p * nR := by
        rw [hq_eq, Measure.quantile_le_iff (μ_w : Measure ℝ) ht0 ht1, div_le_iff₀ hn_pos]
      by_cases hi : (i.val : ℝ) + 1 / 2 ≤ p * nR
      · rw [indicator_of_mem (mem_Iic.mpr (hiff.mpr hi)), Pi.one_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      · rw [indicator_of_notMem (mt mem_Iic.mp (mt hiff.mp hi)),
          ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    rw [hcdf_emp]
    have hlow : (S.card : ℝ) - 1 / 2 ≤ p * nR := by
      rcases Nat.eq_zero_or_pos S.card with hc0 | hc_pos
      · rw [hc0, Nat.cast_zero]; nlinarith
      · have hlt : S.card - 1 < N + 1 := by
          have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin (N + 1)); omega
        let j : Fin (N + 1) := ⟨S.card - 1, hlt⟩
        by_cases hj : j ∈ S
        · have hj' : ((S.card - 1 : ℕ) : ℝ) + 1 / 2 ≤ p * nR := (Finset.mem_filter.mp hj).2
          rw [Nat.cast_sub hc_pos, Nat.cast_one] at hj'; linarith
        · exfalso
          have hj_gt : p * nR < (j.val : ℝ) + 1 / 2 :=
            not_le.mp fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
          let toInit : {i : Fin (N + 1) // i ∈ S} → Fin (S.card - 1) := fun i ↦
            ⟨i.1.val, by
              have hiS : (i.1.val : ℝ) + 1 / 2 ≤ p * nR := (Finset.mem_filter.mp i.2).2
              exact_mod_cast (by linarith : (i.1.val : ℝ) < ((S.card - 1 : ℕ) : ℝ))⟩
          have hinj : Function.Injective toInit := fun a b hab ↦
            Subtype.ext (Fin.ext (by simpa [toInit] using congrArg Fin.val hab))
          have hle := Fintype.card_le_of_injective toInit hinj
          rw [Fintype.card_coe, Fintype.card_fin] at hle; omega
    have hhigh : p * nR ≤ (S.card : ℝ) + 1 / 2 := by
      by_cases hlt : S.card < N + 1
      · let j : Fin (N + 1) := ⟨S.card, hlt⟩
        by_cases hj : j ∈ S
        · exfalso
          have hjS : (S.card : ℝ) + 1 / 2 ≤ p * nR := (Finset.mem_filter.mp hj).2
          let fromInit : Fin (S.card + 1) → {i : Fin (N + 1) // i ∈ S} := fun k ↦
            ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hk_le : (k.val : ℝ) ≤ (S.card : ℝ) :=
                by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
              linarith⟩⟩
          have hinj : Function.Injective fromInit := fun a b hab ↦
            Fin.ext (by simpa [fromInit] using congrArg (fun u ↦ u.1.val) hab)
          have hle := Fintype.card_le_of_injective fromInit hinj
          rw [Fintype.card_fin, Fintype.card_coe] at hle; omega
        · exact (not_le.mp fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)).le
      · have hcard_eq : S.card = N + 1 := le_antisymm
          ((Finset.card_le_univ S).trans_eq (Fintype.card_fin (N + 1))) (not_lt.mp hlt)
        have hcast : (S.card : ℝ) = nR := by simp [hcard_eq, nR]
        nlinarith
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have h1 : p - ε = nR⁻¹ * (p * nR - 1 / 2) := by dsimp [ε]; field_simp [hn_pos.ne']
      linarith [mul_le_mul_of_nonneg_left (by linarith : p * nR - 1 / 2 ≤ (S.card : ℝ))
        (inv_nonneg.mpr hn_pos.le)]
    · have h2 : nR⁻¹ * (p * nR + 1 / 2) = p + ε := by dsimp [ε]; field_simp [hn_pos.ne']
      linarith [mul_le_mul_of_nonneg_left (by linarith : (S.card : ℝ) ≤ p * nR + 1 / 2)
        (inv_nonneg.mpr hn_pos.le)]
  refine levyDist_le_of_forall_cdf hε_pos fun x ↦ ⟨?_, ?_⟩
  · have hm := monotone_cdf (μ_w : Measure ℝ) (by linarith : x - ε ≤ x)
    linarith [(abs_le.mp (hks (x - ε))).2]
  · have hm := monotone_cdf
      (empiricalWeightMeasure (quantileWeightArray μ_w) (N + 1) : Measure ℝ)
      (by linarith : x ≤ x + ε)
    linarith [(abs_le.mp (hks x)).1]

/-- Every probability distribution `μ_w` supported on `[0, ∞)` admits the deterministic triangular
weight array `quantileWeightArray μ_w` satisfying `HasLimitingWeightLaw`. -/
theorem hasLimitingWeightLaw_quantileWeightArray {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Iio 0) = 0) :
    HasLimitingWeightLaw (quantileWeightArray μ_w) μ_w := by
  rw [hasLimitingWeightLaw_iff_tendsto_empiricalWeightMeasure
    (fun N i ↦ quantileWeightArray_nonneg μ_w N i.val) hμ,
    tendsto_probabilityMeasure_iff_tendsto_levyDist_zero]
  have hinv : Tendsto (fun N : ℕ ↦ (2 * ((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [mul_comm] using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)⁻¹
  exact squeeze_zero (fun _ ↦ levyDist_nonneg _ _)
    (levyDist_empiricalWeightMeasure_quantileWeightArray_le hμ) hinv

/-! ### 3. Optimal Bernoulli coupling and expected cubic Lévy bound -/

/-- Atomic optimal Bernoulli coupling on `Bool × Bool` with disagreement `|a' - b'|`. -/
def coupledBernoulliAtom (a b : ℝ) : Measure (Bool × Bool) :=
  let a' := min (max a 0) 1
  let b' := min (max b 0) 1
  ENNReal.ofReal (min a' b') • Measure.dirac (true, true) +
    ENNReal.ofReal (a' - min a' b') • Measure.dirac (true, false) +
    ENNReal.ofReal (b' - min a' b') • Measure.dirac (false, true) +
    ENNReal.ofReal (1 - max a' b') • Measure.dirac (false, false)

theorem coupledBernoulliAtom_def (a b : ℝ) :
    coupledBernoulliAtom a b = (let a' := min (max a 0) 1; let b' := min (max b 0) 1
      ENNReal.ofReal (min a' b') • Measure.dirac (true, true) +
        ENNReal.ofReal (a' - min a' b') • Measure.dirac (true, false) +
        ENNReal.ofReal (b' - min a' b') • Measure.dirac (false, true) +
        ENNReal.ofReal (1 - max a' b') • Measure.dirac (false, false)) := by rfl

/-- `coupledBernoulliAtom a b` is a probability measure. -/
instance instIsProbabilityMeasureCoupledBernoulliAtom (a b : ℝ) :
    IsProbabilityMeasure (coupledBernoulliAtom a b) := by
  refine ⟨?_⟩; rw [coupledBernoulliAtom_def]
  set a' := min (max a 0) 1; set b' := min (max b 0) 1
  have ha0 : 0 ≤ a' := le_min (le_max_right a 0) zero_le_one
  have hb0 : 0 ≤ b' := le_min (le_max_right b 0) zero_le_one
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (le_min ha0 hb0) (sub_nonneg.mpr (min_le_left a' b')),
    ← ENNReal.ofReal_add (by linarith [le_min ha0 hb0, min_le_left a' b'])
      (sub_nonneg.mpr (min_le_right a' b')),
    ← ENNReal.ofReal_add (by linarith [hb0, min_le_left a' b', min_le_right a' b'])
      (sub_nonneg.mpr (max_le (min_le_right _ _) (min_le_right _ _))),
    show min a' b' + (a' - min a' b') + (b' - min a' b') + (1 - max a' b') = 1 by
      linarith [min_add_max a' b'], ENNReal.ofReal_one]

/-- Sample space `UpperTriIndex N → Bool × Bool` for optimal edgewise Bernoulli coupling. -/
abbrev bernoulliCouplingSpace (N : ℕ) : Type := UpperTriIndex N → Bool × Bool

theorem bernoulliCouplingSpace_def (N : ℕ) :
    bernoulliCouplingSpace N = (UpperTriIndex N → Bool × Bool) := by rfl

/-- Product coupling measure on `bernoulliCouplingSpace N` with minimal disagreement. -/
def bernoulliCouplingMeasure {N : ℕ} (p q : Fin N → Fin N → ℝ) :
    Measure (bernoulliCouplingSpace N) :=
  Measure.pi fun e : UpperTriIndex N ↦ coupledBernoulliAtom (p e.1.1 e.1.2) (q e.1.1 e.1.2)

theorem bernoulliCouplingMeasure_def {N : ℕ} (p q : Fin N → Fin N → ℝ) :
    bernoulliCouplingMeasure p q =
      Measure.pi fun e : UpperTriIndex N ↦ coupledBernoulliAtom (p e.1.1 e.1.2) (q e.1.1 e.1.2) :=
  by rfl

/-- `bernoulliCouplingMeasure p q` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliCouplingMeasure {N : ℕ} (p q : Fin N → Fin N → ℝ) :
    IsProbabilityMeasure (bernoulliCouplingMeasure p q) := by
  rw [bernoulliCouplingMeasure_def]; infer_instance

/-- First coupled symmetric Bernoulli adjacency matrix on `bernoulliCouplingSpace N`. -/
def bernoulliCouplingMatrixLeft (N : ℕ) (ω : bernoulliCouplingSpace N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if (ω (upperTriOfPair i j)).1 then 1 else 0

theorem bernoulliCouplingMatrixLeft_def (N : ℕ) (ω : bernoulliCouplingSpace N) :
    bernoulliCouplingMatrixLeft N ω =
      Matrix.of fun i j ↦ if (ω (upperTriOfPair i j)).1 then 1 else 0 := by rfl

/-- Second coupled symmetric Bernoulli adjacency matrix on `bernoulliCouplingSpace N`. -/
def bernoulliCouplingMatrixRight (N : ℕ) (ω : bernoulliCouplingSpace N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if (ω (upperTriOfPair i j)).2 then 1 else 0

theorem bernoulliCouplingMatrixRight_def (N : ℕ) (ω : bernoulliCouplingSpace N) :
    bernoulliCouplingMatrixRight N ω =
      Matrix.of fun i j ↦ if (ω (upperTriOfPair i j)).2 then 1 else 0 := by rfl

/-- Hermiticity of `s • bernoulliCouplingMatrixLeft N ω`. -/
theorem isHermitian_smul_bernoulliCouplingMatrixLeft (s : ℝ) (N : ℕ)
    (ω : bernoulliCouplingSpace N) : (s • bernoulliCouplingMatrixLeft N ω).IsHermitian := by
  ext i j; simp [bernoulliCouplingMatrixLeft_def, upperTriOfPair_symm j i]

/-- Hermiticity of `s • bernoulliCouplingMatrixRight N ω`. -/
theorem isHermitian_smul_bernoulliCouplingMatrixRight (s : ℝ) (N : ℕ)
    (ω : bernoulliCouplingSpace N) : (s • bernoulliCouplingMatrixRight N ω).IsHermitian := by
  ext i j; simp [bernoulliCouplingMatrixRight_def, upperTriOfPair_symm j i]

private lemma coupledBernoulliAtom_real_fst {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (coupledBernoulliAtom a b).real {z : Bool × Bool | z.1 = true} = a := by
  have hm : MeasurableSet {z : Bool × Bool | z.1 = true} := .of_discrete
  rw [measureReal_def, coupledBernoulliAtom_def]
  simp only [max_eq_left ha0, min_eq_left ha1, max_eq_left hb0, min_eq_left hb1, add_apply,
    smul_apply, Measure.dirac_apply' _ hm, indicator_apply, mem_ofPred_eq, Pi.one_apply,
    smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  rw [← ENNReal.ofReal_add (le_min ha0 hb0) (sub_nonneg.mpr (min_le_left a b)),
    add_sub_cancel, ENNReal.toReal_ofReal ha0]

private lemma coupledBernoulliAtom_real_snd {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (coupledBernoulliAtom a b).real {z : Bool × Bool | z.2 = true} = b := by
  have hm : MeasurableSet {z : Bool × Bool | z.2 = true} := .of_discrete
  rw [measureReal_def, coupledBernoulliAtom_def]
  simp only [max_eq_left ha0, min_eq_left ha1, max_eq_left hb0, min_eq_left hb1, add_apply,
    smul_apply, Measure.dirac_apply' _ hm, indicator_apply, mem_ofPred_eq, Pi.one_apply,
    smul_eq_mul, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  rw [← ENNReal.ofReal_add (le_min ha0 hb0) (sub_nonneg.mpr (min_le_right a b)),
    add_sub_cancel, ENNReal.toReal_ofReal hb0]

private lemma coupledBernoulliAtom_real_ne {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (coupledBernoulliAtom a b).real {z : Bool × Bool | z.1 ≠ z.2} = |a - b| := by
  have hm : MeasurableSet {z : Bool × Bool | z.1 ≠ z.2} := .of_discrete
  rw [measureReal_def, coupledBernoulliAtom_def]
  simp only [max_eq_left ha0, min_eq_left ha1, max_eq_left hb0, min_eq_left hb1, add_apply,
    smul_apply, Measure.dirac_apply' _ hm, indicator_apply, mem_ofPred_eq, ne_eq, Pi.one_apply,
    smul_eq_mul, not_true_eq_false, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
    ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (min_le_left a b)) (sub_nonneg.mpr (min_le_right a b)),
    ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr (min_le_left a b))
      (sub_nonneg.mpr (min_le_right a b)))]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring

/-- Left marginal of `bernoulliCouplingMeasure p q` satisfies `IsSymmetricBernoulliMatrix` with
parameters `p`. -/
theorem isSymmetricBernoulliMatrix_bernoulliCoupling_left {N : ℕ} {p q : Fin N → Fin N → ℝ}
    (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    (hq : ∀ i j, q i j = q j i ∧ 0 ≤ q i j ∧ q i j ≤ 1) :
    IsSymmetricBernoulliMatrix (bernoulliCouplingMeasure p q)
      (bernoulliCouplingMatrixLeft N) p := by
  rw [isSymmetricBernoulliMatrix_def]
  refine ⟨inferInstance, hp, fun ω ↦ ⟨?_, fun i j ↦ ?_⟩, fun _ _ ↦ measurable_of_countable _,
    ?_, fun e ↦ ?_⟩
  · ext i j
    simp only [bernoulliCouplingMatrixLeft_def, transpose_apply, of_apply, upperTriOfPair_symm j i]
  · simp only [bernoulliCouplingMatrixLeft_def, of_apply]; split_ifs <;> simp
  · simp_rw [bernoulliCouplingMatrixLeft_def, of_apply, upperTriOfPair_coe,
      bernoulliCouplingMeasure_def]
    exact iIndepFun_pi (X := fun _ (z : Bool × Bool) ↦ if z.1 then (1 : ℝ) else 0)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
  · simp_rw [bernoulliCouplingMatrixLeft_def, of_apply, upperTriOfPair_coe]
    have hset : {ω : bernoulliCouplingSpace N | (if (ω e).1 then (1 : ℝ) else 0) = 1} =
        Function.eval e ⁻¹' {z : Bool × Bool | z.1 = true} := by ext ω; cases (ω e).1 <;> simp
    have hmp := measurePreserving_eval (fun e' : UpperTriIndex N ↦
      coupledBernoulliAtom (p e'.1.1 e'.1.2) (q e'.1.1 e'.1.2)) e
    rw [hset, bernoulliCouplingMeasure_def, measureReal_def,
      ← Measure.map_apply hmp.measurable .of_discrete, hmp.map_eq, ← measureReal_def]
    exact coupledBernoulliAtom_real_fst (hp _ _).2.1 (hp _ _).2.2 (hq _ _).2.1 (hq _ _).2.2

/-- Right marginal of `bernoulliCouplingMeasure p q` satisfies `IsSymmetricBernoulliMatrix` with
parameters `q`. -/
theorem isSymmetricBernoulliMatrix_bernoulliCoupling_right {N : ℕ} {p q : Fin N → Fin N → ℝ}
    (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    (hq : ∀ i j, q i j = q j i ∧ 0 ≤ q i j ∧ q i j ≤ 1) :
    IsSymmetricBernoulliMatrix (bernoulliCouplingMeasure p q)
      (bernoulliCouplingMatrixRight N) q := by
  rw [isSymmetricBernoulliMatrix_def]
  refine ⟨inferInstance, hq, fun ω ↦ ⟨?_, fun i j ↦ ?_⟩, fun _ _ ↦ measurable_of_countable _,
    ?_, fun e ↦ ?_⟩
  · ext i j
    simp only [bernoulliCouplingMatrixRight_def, transpose_apply, of_apply, upperTriOfPair_symm j i]
  · simp only [bernoulliCouplingMatrixRight_def, of_apply]; split_ifs <;> simp
  · simp_rw [bernoulliCouplingMatrixRight_def, of_apply, upperTriOfPair_coe,
      bernoulliCouplingMeasure_def]
    exact iIndepFun_pi (X := fun _ (z : Bool × Bool) ↦ if z.2 then (1 : ℝ) else 0)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)
  · simp_rw [bernoulliCouplingMatrixRight_def, of_apply, upperTriOfPair_coe]
    have hset : {ω : bernoulliCouplingSpace N | (if (ω e).2 then (1 : ℝ) else 0) = 1} =
        Function.eval e ⁻¹' {z : Bool × Bool | z.2 = true} := by ext ω; cases (ω e).2 <;> simp
    have hmp := measurePreserving_eval (fun e' : UpperTriIndex N ↦
      coupledBernoulliAtom (p e'.1.1 e'.1.2) (q e'.1.1 e'.1.2)) e
    rw [hset, bernoulliCouplingMeasure_def, measureReal_def,
      ← Measure.map_apply hmp.measurable .of_discrete, hmp.map_eq, ← measureReal_def]
    exact coupledBernoulliAtom_real_snd (hp _ _).2.1 (hp _ _).2.2 (hq _ _).2.1 (hq _ _).2.2

/-- Exact entrywise disagreement probability `|p i j - q i j|` under `bernoulliCouplingMeasure`. -/
theorem measureReal_bernoulliCoupling_ne {N : ℕ} {p q : Fin N → Fin N → ℝ}
    (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    (hq : ∀ i j, q i j = q j i ∧ 0 ≤ q i j ∧ q i j ≤ 1) (i j : Fin N) :
    (bernoulliCouplingMeasure p q).real
        {ω | bernoulliCouplingMatrixLeft N ω i j ≠ bernoulliCouplingMatrixRight N ω i j} =
      |p i j - q i j| := by
  let e := upperTriOfPair i j
  have hset : {ω : bernoulliCouplingSpace N |
      bernoulliCouplingMatrixLeft N ω i j ≠ bernoulliCouplingMatrixRight N ω i j} =
      Function.eval e ⁻¹' {z : Bool × Bool | z.1 ≠ z.2} := by
    ext ω
    simp only [bernoulliCouplingMatrixLeft_def, bernoulliCouplingMatrixRight_def, of_apply,
      mem_ofPred_eq, mem_preimage, Function.eval]
    change (if (ω e).1 then (1 : ℝ) else 0) ≠ (if (ω e).2 then 1 else 0) ↔ (ω e).1 ≠ (ω e).2
    cases (ω e).1 <;> cases (ω e).2 <;> simp
  have hmp := measurePreserving_eval (fun e' : UpperTriIndex N ↦
    coupledBernoulliAtom (p e'.1.1 e'.1.2) (q e'.1.1 e'.1.2)) e
  rw [hset, bernoulliCouplingMeasure_def, measureReal_def,
    ← Measure.map_apply hmp.measurable .of_discrete, hmp.map_eq, ← measureReal_def,
    coupledBernoulliAtom_real_ne (hp _ _).2.1 (hp _ _).2.2 (hq _ _).2.1 (hq _ _).2.2]
  dsimp [e]; rw [upperTriOfPair_def]; split_ifs
  · rfl
  · rw [(hp j i).1, (hq j i).1]

/-- Existence of a common probability space coupling any two symmetric `[0, 1]`-valued Bernoulli
matrix ensembles `p` and `q` with exact entrywise disagreement probability `|p i j - q i j|`. -/
theorem exists_coupled_symmetricBernoulliMatrix {N : ℕ} {p q : Fin N → Fin N → ℝ}
    (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    (hq : ∀ i j, q i j = q j i ∧ 0 ≤ q i j ∧ q i j ≤ 1) :
    ∃ (Ω_c : Type) (_ : MeasurableSpace Ω_c) (P_c : Measure Ω_c)
      (M₁ M₂ : Ω_c → Matrix (Fin N) (Fin N) ℝ),
      IsSymmetricBernoulliMatrix P_c M₁ p ∧ IsSymmetricBernoulliMatrix P_c M₂ q ∧
        ∀ i j : Fin N, P_c.real {ω | M₁ ω i j ≠ M₂ ω i j} = |p i j - q i j| :=
  ⟨bernoulliCouplingSpace N, inferInstance, bernoulliCouplingMeasure p q,
    bernoulliCouplingMatrixLeft N, bernoulliCouplingMatrixRight N,
    isSymmetricBernoulliMatrix_bernoulliCoupling_left hp hq,
    isSymmetricBernoulliMatrix_bernoulliCoupling_right hp hq,
    measureReal_bernoulliCoupling_ne hp hq⟩

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma measurable_levyDist_spectralMeasure {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {A B : Ω → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ω, (A ω).IsHermitian)
    (hB : ∀ ω, (B ω).IsHermitian) (hmA : ∀ i j, Measurable fun ω ↦ A ω i j)
    (hmB : ∀ i j, Measurable fun ω ↦ B ω i j) :
    Measurable fun ω ↦ levyDist ((A ω).spectralMeasure (hA ω) : Measure ℝ)
      ((B ω).spectralMeasure (hB ω) : Measure ℝ) := by
  have hmX : Measurable fun ω ↦ (⟨A ω, hA ω⟩ : {X : Matrix (Fin N) (Fin N) ℝ // X.IsHermitian}) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hmA i j).subtype_mk
  have hmY : Measurable fun ω ↦ (⟨B ω, hB ω⟩ : {X : Matrix (Fin N) (Fin N) ℝ // X.IsHermitian}) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hmB i j).subtype_mk
  have hcont : Continuous (fun q : (Fin N → ℝ) × (Fin N → ℝ) ↦
      levyDist (empiricalMeasureOfFintype q.1 : Measure ℝ)
        (empiricalMeasureOfFintype q.2 : Measure ℝ)) :=
    continuous_levyDist_probabilityMeasure.comp
      ((continuous_empiricalMeasureOfFintype.comp continuous_fst).prodMk
        (continuous_empiricalMeasureOfFintype.comp continuous_snd))
  simp_rw [spectralMeasure_def]
  exact hcont.measurable.comp
    ((Matrix.measurable_eigenvalues.comp hmX).prodMk (Matrix.measurable_eigenvalues.comp hmY))

/-- Expected cubic Lévy distance bound under `bernoulliCouplingMeasure p q` for `s`-scaled coupled
symmetric Bernoulli matrices. -/
theorem integral_levyDist_pow_three_bernoulliCoupling_le {N : ℕ} [NeZero N]
    {p q : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    (hq : ∀ i j, q i j = q j i ∧ 0 ≤ q i j ∧ q i j ≤ 1) (s : ℝ) :
    ∫ ω, (levyDist (((s • bernoulliCouplingMatrixLeft N ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω)) : Measure ℝ)
        (((s • bernoulliCouplingMatrixRight N ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixRight s N ω)) : Measure ℝ)) ^ 3
      ∂(bernoulliCouplingMeasure p q) ≤
      ((N : ℝ))⁻¹ * s ^ 2 * ∑ i : Fin N, ∑ j : Fin N, |p i j - q i j| := by
  let M₁ := bernoulliCouplingMatrixLeft N; let M₂ := bernoulliCouplingMatrixRight N
  have hpt (ω : bernoulliCouplingSpace N) :
      (levyDist (((s • M₁ ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω)) : Measure ℝ)
        (((s • M₂ ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixRight s N ω)) : Measure ℝ)) ^ 3 ≤
      ((N : ℝ))⁻¹ * s ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        ({ω' | M₁ ω' i j ≠ M₂ ω' i j} : Set (bernoulliCouplingSpace N)).indicator
          (1 : bernoulliCouplingSpace N → ℝ) ω := by
    refine (levyDist_spectralMeasure_pow_three_le_trace_sq
      (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω)
      (isHermitian_smul_bernoulliCouplingMatrixRight s N ω)).trans_eq ?_
    rw [trace_sq_eq_sum_sq_of_isHermitian ((isHermitian_smul_bernoulliCouplingMatrixLeft s N ω).sub
      (isHermitian_smul_bernoulliCouplingMatrixRight s N ω)), mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [M₁, M₂, bernoulliCouplingMatrixLeft_def, bernoulliCouplingMatrixRight_def,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, indicator_apply,
      mem_ofPred_eq, Pi.one_apply]
    cases (ω (upperTriOfPair i j)).1 <;> cases (ω (upperTriOfPair i j)).2 <;> simp
  refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
  rw [integral_const_mul, integral_sum_finset _ fun _ _ ↦ Integrable.of_finite]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_finset _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator_one .of_discrete, measureReal_bernoulliCoupling_ne hp hq i j]

/-- Expected cubic Lévy distance bound under `bernoulliCouplingMeasure p q` for zero-diagonal
`s`-scaled coupled symmetric Bernoulli matrices. -/
theorem integral_levyDist_pow_three_zeroDiag_bernoulliCoupling_le {N : ℕ} [NeZero N]
    {p q : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = p j i ∧ 0 ≤ p i j ∧ p i j ≤ 1)
    (hq : ∀ i j, q i j = q j i ∧ 0 ≤ q i j ∧ q i j ≤ 1) (s : ℝ) :
    ∫ ω, (levyDist (((zeroDiag (s • bernoulliCouplingMatrixLeft N ω)).spectralMeasure
          (isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω))) : Measure ℝ)
        (((zeroDiag (s • bernoulliCouplingMatrixRight N ω)).spectralMeasure
          (isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixRight s N ω))) :
            Measure ℝ)) ^ 3
      ∂(bernoulliCouplingMeasure p q) ≤
      ((N : ℝ))⁻¹ * s ^ 2 * ∑ i : Fin N, ∑ j : Fin N, |p i j - q i j| := by
  let M₁ := bernoulliCouplingMatrixLeft N; let M₂ := bernoulliCouplingMatrixRight N
  have hpt (ω : bernoulliCouplingSpace N) :
      (levyDist (((zeroDiag (s • M₁ ω)).spectralMeasure
          (isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω))) : Measure ℝ)
        (((zeroDiag (s • M₂ ω)).spectralMeasure
          (isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixRight s N ω))) :
            Measure ℝ)) ^ 3 ≤
      ((N : ℝ))⁻¹ * s ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        ({ω' | M₁ ω' i j ≠ M₂ ω' i j} : Set (bernoulliCouplingSpace N)).indicator
          (1 : bernoulliCouplingSpace N → ℝ) ω := by
    refine (levyDist_spectralMeasure_pow_three_le_trace_sq
      (isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω))
      (isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixRight s N ω))).trans ?_
    rw [trace_sq_eq_sum_sq_of_isHermitian
      ((isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω)).sub
        (isHermitian_zeroDiag (isHermitian_smul_bernoulliCouplingMatrixRight s N ω))), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, zeroDiag_apply_diag, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg s) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · simp only [Matrix.sub_apply, zeroDiag_apply_of_ne _ hij, M₁, M₂,
        bernoulliCouplingMatrixLeft_def, bernoulliCouplingMatrixRight_def, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, indicator_apply, mem_ofPred_eq, Pi.one_apply]
      cases (ω (upperTriOfPair i j)).1 <;> cases (ω (upperTriOfPair i j)).2 <;> simp
  refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
  rw [integral_const_mul, integral_sum_finset _ fun _ _ ↦ Integrable.of_finite]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_finset _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator_one .of_discrete, measureReal_bernoulliCoupling_ne hp hq i j]

/-! ### 4. Sparse diagonal removal and dense diagonal/mean-centering reductions -/

private lemma isProb_of_symmBernoulli {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) : IsProbabilityMeasure P := by
  rw [isSymmetricBernoulliMatrix_def] at h; exact h.1

private lemma measurable_entry_of_symmBernoulli {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (i j : Fin N) : Measurable fun ω ↦ M ω i j := by
  rw [isSymmetricBernoulliMatrix_def] at h; exact h.2.2.2.1 i j

private lemma integrable_levyDist_spectralMeasure_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} [NeZero N]
    {A B : Ω → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ ω, (A ω).IsHermitian)
    (hB : ∀ ω, (B ω).IsHermitian) (hmA : ∀ i j, Measurable fun ω ↦ A ω i j)
    (hmB : ∀ i j, Measurable fun ω ↦ B ω i j) :
    Integrable (fun ω ↦ (levyDist ((A ω).spectralMeasure (hA ω) : Measure ℝ)
      ((B ω).spectralMeasure (hB ω) : Measure ℝ)) ^ 3) P :=
  Integrable.of_bound
    ((measurable_levyDist_spectralMeasure hA hB hmA hmB).pow_const 3).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (levyDist_nonneg _ _) 3)]
      exact pow_le_one₀ (levyDist_nonneg _ _) (levyDist_le_one _ _))

private lemma tendsto_levyDist_inProb_of_eventually_integral_pow_three_le
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P (N + 1))]
    {A B : ∀ N, Ω (N + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hA : ∀ N ω, (A N ω).IsHermitian) (hB : ∀ N ω, (B N ω).IsHermitian)
    (hmA : ∀ N i j, Measurable fun ω ↦ A N ω i j) (hmB : ∀ N i j, Measurable fun ω ↦ B N ω i j)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hbound : ∀ᶠ N in atTop, ∫ ω, (levyDist ((A N ω).spectralMeasure (hA N ω) : Measure ℝ)
      ((B N ω).spectralMeasure (hB N ω) : Measure ℝ)) ^ 3 ∂(P (N + 1)) ≤ u N)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ levyDist ((A N ω).spectralMeasure (hA N ω) : Measure ℝ)
        ((B N ω).spectralMeasure (hB N ω) : Measure ℝ)}) atTop (𝓝 0) := by
  have hup0 : Tendsto (fun N ↦ (δ ^ 3)⁻¹ * max (u N) 0) atTop (𝓝 0) := by
    simpa [max_self, mul_zero] using
      ((hu.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (δ ^ 3)⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hup0
  filter_upwards [hbound] with N hN
  let L := fun ω : Ω (N + 1) ↦ levyDist ((A N ω).spectralMeasure (hA N ω) : Measure ℝ)
    ((B N ω).spectralMeasure (hB N ω) : Measure ℝ)
  have hintL :=
    integrable_levyDist_spectralMeasure_pow_three (P := P (N + 1)) (hA N) (hB N) (hmA N) (hmB N)
  have hset : {ω : Ω (N + 1) | δ ≤ L ω} = {ω : Ω (N + 1) | δ ^ 3 ≤ (L ω) ^ 3} := by
    ext ω; simp only [mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hδ.le h 3,
      fun h ↦ le_of_pow_le_pow_left₀ (by decide) (levyDist_nonneg _ _) h⟩
  rw [hset]
  have hmarkov : δ ^ 3 * (P (N + 1)).real {ω | δ ^ 3 ≤ (L ω) ^ 3} ≤ ∫ ω, (L ω) ^ 3 ∂(P (N + 1)) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ pow_nonneg (levyDist_nonneg _ _) 3)
      hintL (δ ^ 3)
  rw [← le_div_iff₀' (pow_pos hδ 3), div_eq_inv_mul] at hmarkov
  exact hmarkov.trans (mul_le_mul_of_nonneg_left (hN.trans (le_max_left _ _)) (by positivity))

/-- Expected cubic Lévy distance bound between `sparseScaledAdj lam (M (N + 1) ω)` and its
zero-diagonal version `zeroDiag (sparseScaledAdj lam (M (N + 1) ω))`. -/
theorem integral_levyDist_pow_three_zeroDiag_sparseScaledAdj_le
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hε : IsSparseScaling ε lam) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) (N : ℕ) :
    ∫ ω, (levyDist ((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ)
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ)) ^ 3
      ∂(P (N + 1)) ≤
      (ε (N + 1) / (((N + 1 : ℕ) : ℝ) * lam)) *
        ∑ i : Fin (N + 1), f (w (N + 1) i.val) (w (N + 1) i.val) := by
  have hSM := hM.symmBernoulli (N + 1)
  rw [isSparseScaling_def] at hε; rw [hasLimitingWeightLaw_def] at hw
  have := isProb_of_symmBernoulli hSM
  have hmE := measurable_entry_of_symmBernoulli hSM
  have hlam : 0 < lam := hε.1
  let A := fun ω ↦ sparseScaledAdj lam (M (N + 1) ω); let B := fun ω ↦ zeroDiag (A ω)
  have hA (ω) : (A ω).IsHermitian := hM.isHermitian_sparseScaledAdj lam (N + 1) ω
  have hB (ω) : (B ω).IsHermitian := isHermitian_zeroDiag (hA ω)
  have hmA (i j : Fin (N + 1)) : Measurable fun ω ↦ A ω i j := by
    simp only [A, sparseScaledAdj_apply]; exact (hmE i j).const_mul _
  have hmB (i j : Fin (N + 1)) : Measurable fun ω ↦ B ω i j := by
    by_cases hij : i = j
    · subst hij; simp [B]
    · simpa [B, hij] using hmA i j
  have hpt (ω : Ω (N + 1)) : (levyDist ((B ω).spectralMeasure (hB ω) : Measure ℝ)
        ((A ω).spectralMeasure (hA ω) : Measure ℝ)) ^ 3 ≤
      (((N + 1 : ℕ) : ℝ) * lam)⁻¹ * ∑ i : Fin (N + 1), M (N + 1) ω i i := by
    refine (levyDist_spectralMeasure_pow_three_le_trace_sq (hB ω) (hA ω)).trans_eq ?_
    rw [trace_sq_eq_sum_sq_of_isHermitian ((hB ω).sub (hA ω)), mul_inv, mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [B, A, Matrix.sub_apply, zeroDiag_apply_diag, sparseScaledAdj_apply, zero_sub,
        neg_sq, mul_pow, inv_pow, Real.sq_sqrt hlam.le, hSM.entry_sq ω i i]
    · intro j _ hji; simp [B, zeroDiag_apply_of_ne _ (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hintR : Integrable (fun ω ↦ (((N + 1 : ℕ) : ℝ) * lam)⁻¹ *
      ∑ i : Fin (N + 1), M (N + 1) ω i i) (P (N + 1)) :=
    (integrable_sum_finset Finset.univ fun i _ ↦ hSM.integrable_entry i i).const_mul _
  refine (integral_mono
    (integrable_levyDist_spectralMeasure_pow_three (P := P (N + 1)) hB hA hmB hmA)
    hintR hpt).trans ?_
  calc ∫ ω, (((N + 1 : ℕ) : ℝ) * lam)⁻¹ * ∑ i : Fin (N + 1), M (N + 1) ω i i ∂(P (N + 1))
      = (((N + 1 : ℕ) : ℝ) * lam)⁻¹ *
          ∑ i : Fin (N + 1), ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val i.val := by
        rw [integral_const_mul, integral_sum_finset _ fun i _ ↦ hSM.integrable_entry i i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hSM.integral_entry i i)
    _ ≤ (((N + 1 : ℕ) : ℝ) * lam)⁻¹ *
          ∑ i : Fin (N + 1), ε (N + 1) * f (w (N + 1) i.val) (w (N + 1) i.val) := by
        gcongr with i
        exact ierEdgeProb_le_mul (hε.2.1 (N + 1)) hf (hw.1 (N + 1) i) (hw.1 (N + 1) i)
    _ = (ε (N + 1) / (((N + 1 : ℕ) : ℝ) * lam)) *
          ∑ i : Fin (N + 1), f (w (N + 1) i.val) (w (N + 1) i.val) := by
        rw [← Finset.mul_sum, div_eq_inv_mul]; ring

/-- Convergence in probability to `0` of the Lévy distance between `sparseScaledAdj` and its
zero-diagonal version. -/
theorem tendsto_levyDist_zeroDiag_sparseScaledAdj_inProb
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hε : IsSparseScaling ε lam) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ levyDist ((zeroDiag (sparseScaledAdj lam (M (N + 1) ω))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) : Measure ℝ)
        ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ)}) atTop (𝓝 0) := by
  obtain ⟨C_f, _, hC⟩ := hf.exists_pos_bound
  have hε0 : Tendsto (fun N : ℕ ↦ ε (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hε.tendsto_zero
  rw [isSparseScaling_def] at hε; rw [hasLimitingWeightLaw_def] at hw
  have : ∀ N, IsProbabilityMeasure (P (N + 1)) := fun N ↦
    isProb_of_symmBernoulli (hM.symmBernoulli (N + 1))
  have hmE : ∀ N i j, Measurable fun ω ↦ M (N + 1) ω i j := fun N ↦
    measurable_entry_of_symmBernoulli (hM.symmBernoulli (N + 1))
  refine tendsto_levyDist_inProb_of_eventually_integral_pow_three_le
    (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω))
    (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)
    (fun N i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp only [zeroDiag_apply_of_ne _ hij, sparseScaledAdj_apply]
        exact (hmE N i j).const_mul _)
    (fun N i j ↦ by simp only [sparseScaledAdj_apply]; exact (hmE N i j).const_mul _)
    (u := fun N ↦ (C_f / lam) * ε (N + 1)) (by simpa using hε0.const_mul (C_f / lam))
    (Eventually.of_forall fun N ↦ ?_) hδ
  refine (integral_levyDist_pow_three_zeroDiag_sparseScaledAdj_le hf
    (by rwa [isSparseScaling_def]) (by rwa [hasLimitingWeightLaw_def]) hM N).trans ?_
  have hsum : ∑ i : Fin (N + 1), f (w (N + 1) i.val) (w (N + 1) i.val) ≤
      ((N + 1 : ℕ) : ℝ) * C_f :=
    (Finset.sum_le_sum fun i _ ↦ hC (hw.1 (N + 1) i) (hw.1 (N + 1) i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hlam : 0 < lam := hε.1
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg (hε.2.1 (N + 1)) (by positivity))).trans_eq
    (by field_simp [hN0, hlam.ne'])

/-- Diagonal self-loops do not affect the limiting empirical spectral distribution in the sparse
regime. -/
theorem tendstoSpectralDistributionInProb_zeroDiag_sparseScaledAdj_iff
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hε : IsSparseScaling ε lam) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
        (fun N ω ↦ zeroDiag (sparseScaledAdj lam (M (N + 1) ω)))
        (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_sparseScaledAdj lam (N + 1) ω)) μ ↔
      TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
        (fun N ω ↦ sparseScaledAdj lam (M (N + 1) ω))
        (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω) μ := by
  have : ∀ N, IsFiniteMeasure (P (N + 1)) := fun N ↦ by
    have := isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)); infer_instance
  exact tendstoSpectralDistributionInProb_congr_of_levyDist_inProb _ _
    fun {_} hδ ↦ tendsto_levyDist_zeroDiag_sparseScaledAdj_inProb hf hε hw hM hδ

/-- Convergence in probability to `0` of the Lévy distance between `denseScaledAdj` and its
zero-diagonal version in the dense scaling regime. -/
theorem tendsto_levyDist_zeroDiag_denseScaledAdj_inProb
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hε : IsDenseScaling ε) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ levyDist ((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_denseScaledAdj (N + 1) ω)) : Measure ℝ)
        ((denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_denseScaledAdj (N + 1) ω) : Measure ℝ)}) atTop (𝓝 0) := by
  obtain ⟨C_f, _, hC⟩ := hf.exists_pos_bound
  rw [isDenseScaling_def] at hε; rw [hasLimitingWeightLaw_def] at hw
  have : ∀ N, IsProbabilityMeasure (P (N + 1)) := fun N ↦
    isProb_of_symmBernoulli (hM.symmBernoulli (N + 1))
  have hmE : ∀ N i j, Measurable fun ω ↦ M (N + 1) ω i j := fun N ↦
    measurable_entry_of_symmBernoulli (hM.symmBernoulli (N + 1))
  have hε_lim : Tendsto (fun N : ℕ ↦ ε (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hε.2.1
  have hmul_top : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr hε.2.2
  have hu0 : Tendsto (fun N : ℕ ↦ 2 * C_f * (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul (2 * C_f)
  refine tendsto_levyDist_inProb_of_eventually_integral_pow_three_le
    (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_denseScaledAdj (N + 1) ω))
    (fun N ω ↦ hM.isHermitian_denseScaledAdj (N + 1) ω)
    (fun N i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp only [zeroDiag_apply_of_ne _ hij, denseScaledAdj_apply]
        exact (hmE N i j).const_mul _)
    (fun N i j ↦ by simp only [denseScaledAdj_apply]; exact (hmE N i j).const_mul _) hu0 ?_ hδ
  filter_upwards [hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hmul_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hε_half hmul_pos
  have hSM := hM.symmBernoulli (N + 1)
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hε_pos : 0 < ε (N + 1) := pos_of_mul_pos_right hmul_pos hN_pos.le
  have hden_pos : 0 < ((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1)) :=
    mul_pos hmul_pos (by linarith)
  let A := fun ω ↦ denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω); let B := fun ω ↦ zeroDiag (A ω)
  have hA (ω) : (A ω).IsHermitian := hM.isHermitian_denseScaledAdj (N + 1) ω
  have hB (ω) : (B ω).IsHermitian := isHermitian_zeroDiag (hA ω)
  have hmA (i j : Fin (N + 1)) : Measurable fun ω ↦ A ω i j := by
    simp only [A, denseScaledAdj_apply]; exact (hmE N i j).const_mul _
  have hmB (i j : Fin (N + 1)) : Measurable fun ω ↦ B ω i j := by
    by_cases hij : i = j
    · subst hij; simp [B]
    · simpa [B, hij] using hmA i j
  set sc : ℝ := (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1)))⁻¹
  have hpt (ω : Ω (N + 1)) : (levyDist ((B ω).spectralMeasure (hB ω) : Measure ℝ)
        ((A ω).spectralMeasure (hA ω) : Measure ℝ)) ^ 3 ≤
      sc * ∑ i : Fin (N + 1), M (N + 1) ω i i := by
    refine (levyDist_spectralMeasure_pow_three_le_trace_sq (hB ω) (hA ω)).trans_eq ?_
    rw [trace_sq_eq_sum_sq_of_isHermitian ((hB ω).sub (hA ω)), mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [B, A, Matrix.sub_apply, zeroDiag_apply_diag, denseScaledAdj_apply, zero_sub,
        neg_sq, mul_pow, inv_pow, Real.sq_sqrt hden_pos.le, hSM.entry_sq ω i i]
    · intro j _ hji; simp [B, zeroDiag_apply_of_ne _ (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hintR : Integrable (fun ω ↦ sc * ∑ i : Fin (N + 1), M (N + 1) ω i i) (P (N + 1)) :=
    (integrable_sum_finset Finset.univ fun i _ ↦ hSM.integrable_entry i i).const_mul _
  refine (integral_mono
    (integrable_levyDist_spectralMeasure_pow_three (P := P (N + 1)) hB hA hmB hmA)
    hintR hpt).trans ?_
  calc ∫ ω, sc * ∑ i : Fin (N + 1), M (N + 1) ω i i ∂(P (N + 1))
      = sc * ∑ i : Fin (N + 1), ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val i.val := by
        rw [integral_const_mul, integral_sum_finset _ fun i _ ↦ hSM.integrable_entry i i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hSM.integral_entry i i)
    _ ≤ sc * ∑ _i : Fin (N + 1), ε (N + 1) * C_f := by
        gcongr with i
        exact (ierEdgeProb_le_mul (hε.1 (N + 1)) hf (hw.1 (N + 1) i) (hw.1 (N + 1) i)).trans
          (mul_le_mul_of_nonneg_left (hC (hw.1 (N + 1) i) (hw.1 (N + 1) i)) (hε.1 (N + 1)))
    _ = C_f / (((N + 1 : ℕ) : ℝ) * (1 - ε (N + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [sc]; field_simp [hN_pos.ne', hε_pos.ne', (by linarith : 1 - ε (N + 1) ≠ 0)]
    _ ≤ 2 * C_f * (((N + 1 : ℕ) : ℝ))⁻¹ := by
        rw [div_le_iff₀ (mul_pos hN_pos (by linarith))]
        have hcancel : 2 * C_f * (((N + 1 : ℕ) : ℝ))⁻¹ * (((N + 1 : ℕ) : ℝ) * (1 - ε (N + 1))) =
            2 * C_f * (1 - ε (N + 1)) := by field_simp [hN_pos.ne']
        rw [hcancel]; nlinarith

/-- Convergence in probability to `0` of the Lévy distance between `denseScaledAdj` and its
zero-diagonal edge-probability centered version in the dense scaling regime. -/
theorem tendsto_levyDist_zeroDiag_centered_denseScaledAdj_inProb
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hε : IsDenseScaling ε) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ levyDist ((zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
          (M (N + 1) ω - Matrix.of fun i j ↦
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))).spectralMeasure
          (isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) : Measure ℝ)
        ((denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_denseScaledAdj (N + 1) ω) : Measure ℝ)}) atTop (𝓝 0) := by
  obtain ⟨C_f, _, hC⟩ := hf.exists_pos_bound
  have hdiag := tendsto_levyDist_zeroDiag_denseScaledAdj_inProb hf hε hw hM (half_pos hδ)
  rw [isDenseScaling_def] at hε; rw [hasLimitingWeightLaw_def] at hw
  have : ∀ N, IsProbabilityMeasure (P (N + 1)) := fun N ↦
    isProb_of_symmBernoulli (hM.symmBernoulli (N + 1))
  have hε_lim : Tendsto (fun N : ℕ ↦ ε (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hε.2.1
  have hmul_top : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * ε (N + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr hε.2.2
  have hmean_zero : Tendsto (fun N : ℕ ↦ 2 * C_f ^ 2 * ε (N + 1)) atTop (𝓝 0) := by
    simpa using hε_lim.const_mul (2 * C_f ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdiag
  filter_upwards [hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hmul_top.eventually (eventually_gt_atTop (0 : ℝ)),
    hmean_zero.eventually (gt_mem_nhds (pow_pos (half_pos hδ) 3))] with N hε_half hmul_pos hsmall
  refine measureReal_mono fun ω hω ↦ ?_
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hε_pos : 0 < ε (N + 1) := pos_of_mul_pos_right hmul_pos hN_pos.le
  have hden_pos : 0 < ((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1)) :=
    mul_pos hmul_pos (by linarith)
  let Cmat := zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
    (M (N + 1) ω - Matrix.of fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val))
  let Bmat := zeroDiag (denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω))
  let Amat := denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω)
  have hCmat : Cmat.IsHermitian :=
    isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)
  have hBmat : Bmat.IsHermitian := isHermitian_zeroDiag (hM.isHermitian_denseScaledAdj (N + 1) ω)
  have hAmat : Amat.IsHermitian := hM.isHermitian_denseScaledAdj (N + 1) ω
  have hCB_cube : (levyDist (Cmat.spectralMeasure hCmat : Measure ℝ)
      (Bmat.spectralMeasure hBmat : Measure ℝ)) ^ 3 ≤ 2 * C_f ^ 2 * ε (N + 1) := by
    refine (levyDist_spectralMeasure_pow_three_le_trace_sq hCmat hBmat).trans ?_
    rw [trace_sq_eq_sum_sq_of_isHermitian (hCmat.sub hBmat)]
    have hentry (i j : Fin (N + 1)) : (Cmat i j - Bmat i j) ^ 2 ≤
        (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1)))⁻¹ * (ε (N + 1) * C_f) ^ 2 := by
      by_cases hij : i = j
      · subst hij; simp only [Cmat, Bmat, zeroDiag_apply_diag, sub_self, zero_pow two_ne_zero]
        exact mul_nonneg (inv_nonneg.mpr hden_pos.le) (sq_nonneg _)
      · simp only [Cmat, Bmat, zeroDiag_apply_of_ne _ hij, denseScaledAdj_apply, Matrix.sub_apply,
          Matrix.of_apply]
        have hdiff : (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹ *
              (M (N + 1) ω i j - ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val) -
            (Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹ * M (N + 1) ω i j =
            -(Real.sqrt (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1))))⁻¹ *
              ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val := by ring
        rw [hdiff, mul_pow, neg_sq, inv_pow, Real.sq_sqrt hden_pos.le]
        gcongr
        · exact (ierEdgeProb_mem_Icc _ _ _ _ _).1
        · exact (ierEdgeProb_le_mul (hε.1 (N + 1)) hf (hw.1 (N + 1) i) (hw.1 (N + 1) j)).trans
            (mul_le_mul_of_nonneg_left (hC (hw.1 (N + 1) i) (hw.1 (N + 1) j)) (hε.1 (N + 1)))
    calc (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (Cmat i j - Bmat i j) ^ 2
        ≤ (((N + 1 : ℕ) : ℝ))⁻¹ * ∑ _i : Fin (N + 1), ∑ _j : Fin (N + 1),
            (((N + 1 : ℕ) : ℝ) * ε (N + 1) * (1 - ε (N + 1)))⁻¹ * (ε (N + 1) * C_f) ^ 2 := by
          gcongr with i _ j _; exact hentry i j
      _ = C_f ^ 2 * ε (N + 1) / (1 - ε (N + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne', hε_pos.ne', (by linarith : 1 - ε (N + 1) ≠ 0)]
      _ ≤ 2 * C_f ^ 2 * ε (N + 1) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg C_f) (hε.1 (N + 1))]
  have hCB_lt : levyDist (Cmat.spectralMeasure hCmat : Measure ℝ)
      (Bmat.spectralMeasure hBmat : Measure ℝ) < δ / 2 := by
    by_contra hge
    linarith [pow_le_pow_left₀ (half_pos hδ).le (not_lt.mp hge) 3, hCB_cube.trans_lt hsmall]
  have htri := levyDist_triangle (Cmat.spectralMeasure hCmat : Measure ℝ)
    (Bmat.spectralMeasure hBmat : Measure ℝ) (Amat.spectralMeasure hAmat : Measure ℝ)
  change δ ≤ levyDist (Cmat.spectralMeasure hCmat : Measure ℝ)
    (Amat.spectralMeasure hAmat : Measure ℝ) at hω
  change δ / 2 ≤ levyDist (Bmat.spectralMeasure hBmat : Measure ℝ)
    (Amat.spectralMeasure hAmat : Measure ℝ)
  linarith

/-- In the dense scaling regime, replacing `denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω)` by
its zero-diagonal edge-probability centered version preserves `TendstoSpectralDistributionInProb`.
-/
theorem tendstoSpectralDistributionInProb_zeroDiag_centered_denseScaledAdj_iff
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hε : IsDenseScaling ε) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
        (fun N ω ↦ zeroDiag (denseScaledAdj (N + 1) (ε (N + 1))
          (M (N + 1) ω - Matrix.of fun i j ↦
            ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val)))
        (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_centered_denseScaledAdj (N + 1) ω)) μ ↔
      TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
        (fun N ω ↦ denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω))
        (fun N ω ↦ hM.isHermitian_denseScaledAdj (N + 1) ω) μ := by
  have : ∀ N, IsFiniteMeasure (P (N + 1)) := fun N ↦ by
    have := isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)); infer_instance
  exact tendstoSpectralDistributionInProb_congr_of_levyDist_inProb _ _
    fun {_} hδ ↦ tendsto_levyDist_zeroDiag_centered_denseScaledAdj_inProb hf hε hw hM hδ

/-- In the dense scaling regime, removing diagonal self-loops preserves
`TendstoSpectralDistributionInProb`. -/
theorem tendstoSpectralDistributionInProb_zeroDiag_denseScaledAdj_iff
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {f : ℝ → ℝ → ℝ}
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hε : IsDenseScaling ε) (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
        (fun N ω ↦ zeroDiag (denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω)))
        (fun N ω ↦ isHermitian_zeroDiag (hM.isHermitian_denseScaledAdj (N + 1) ω)) μ ↔
      TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
        (fun N ω ↦ denseScaledAdj (N + 1) (ε (N + 1)) (M (N + 1) ω))
        (fun N ω ↦ hM.isHermitian_denseScaledAdj (N + 1) ω) μ := by
  have : ∀ N, IsFiniteMeasure (P (N + 1)) := fun N ↦ by
    have := isProb_of_symmBernoulli (hM.symmBernoulli (N + 1)); infer_instance
  exact tendstoSpectralDistributionInProb_congr_of_levyDist_inProb _ _
    fun {_} hδ ↦ tendsto_levyDist_zeroDiag_denseScaledAdj_inProb hf hε hw hM hδ

end Papers.arxiv_2312_02805

end
