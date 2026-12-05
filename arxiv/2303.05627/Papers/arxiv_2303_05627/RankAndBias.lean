module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Expectation and Interior Besov Bias Bound for the Wavelet Copula Estimator

This module establishes the expectation formula for `tildeEstimatorZ`
(`integral_tildeEstimatorZ_eq`), the interior change-of-variables bias identity
(`estBn_interior_eq_integral`), the polynomial moment annihilation identity
(`integral_tensorKernelZ_mul_multilinear_eq_zero`), and the `O(2^{-j(N + α)})` uniform interior
bias bound of Theorem 1 (`estBn_interior_bound`) on `interiorCube d δ` for copula densities
`c ∈ B^{N + α}_{∞,∞}((0, 1)ᵈ)` with `0 < α ≤ 1`.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Kernel Bounds and Integrability Helpers -/

private theorem exists_waveletKernelZ_bound {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) :
    ∃ M_K : ℝ, 0 < M_K ∧ ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K := by
  obtain ⟨Φ, hΦ⟩ := h1.exists_waveletH2
  obtain ⟨_, _, ⟨M, _, _, _, hΦM, _⟩, hdom, _⟩ := (WaveletH2_def φ Φ).mp hΦ
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1),
    fun x y ↦ (hdom x y).trans ((hΦM (x - y)).trans (le_max_left M 1))⟩

private theorem tensorKernelZ_abs_le {d : ℕ} {φ : ℝ → ℝ} {M_K : ℝ}
    (hbd : ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K) (x y : Fin d → ℝ) :
    |tensorKernelZ d φ x y| ≤ M_K ^ d := by
  rw [tensorKernelZ_apply, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ hbd (x m) (y m)).trans_eq
    (by simp)

private theorem continuous_tensorKernelZ_fst {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (y : Fin d → ℝ) : Continuous (fun x : Fin d → ℝ ↦ tensorKernelZ d φ x y) := by
  simp_rw [tensorKernelZ_def]
  exact continuous_finsetProd _ fun m _ ↦
    (continuous_waveletKernelZ_fst h1.continuous h1.support (y m)).comp (continuous_apply m)

private theorem continuous_rescaled_tensorKernelZ {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    (j₀ : ℕ) (u : Fin d → ℝ) : Continuous (fun s : Fin d → ℝ ↦
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)) :=
  (continuous_tensorKernelZ_fst h1 _).comp
    (continuous_pi fun m ↦ continuous_const.mul (continuous_apply m))

private theorem tensorKernelZ_shift_eq_zero_of_notMem_box {d B : ℕ} {φ : ℝ → ℝ}
    (h1 : WaveletH1 φ B) (y h : Fin d → ℝ)
    (hh : h ∉ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(B : ℝ)) (B : ℝ)) :
    tensorKernelZ d φ (fun m ↦ y m + h m) y = 0 := by
  simp only [Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and] at hh
  obtain ⟨m, hm⟩ := hh
  have hgt : (B : ℝ) < |(y m + h m) - y m| := by
    rw [add_sub_cancel_left]
    rcases lt_or_ge (h m) (-(B : ℝ)) with hlt | hle
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith [lt_of_not_ge (hm hle)])]; linarith [lt_of_not_ge (hm hle)]
  rw [tensorKernelZ_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ m)
    (waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt)

private theorem integrable_of_compact_box_bound {d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bd : ∀ h ∈ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-B) B, |f h| ≤ C)
    (hf_zero : ∀ h ∉ Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-B) B, f h = 0) :
    Integrable f := by
  let Box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-B) B
  have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hBox_lt : volume Box < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have h0 : (0 : Fin d → ℝ) ∈ Box := fun _ _ ↦ Set.mem_Icc.mpr ⟨by simp [hB], by simp [hB]⟩
  have hC_nn : 0 ≤ C := (abs_nonneg (f 0)).trans (hf_bd 0 h0)
  have hf_on : IntegrableOn f Box :=
    (integrableOn_const (C := C) (hs := hBox_lt.ne)).mono' hf_meas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs]
        by_cases hh : h ∈ Box
        · exact hf_bd h hh
        · rw [hf_zero h hh, abs_zero]; exact hC_nn)
  rw [← show Box.indicator f = f by
    ext h; by_cases hh : h ∈ Box
    · simp [hh]
    · simp [hh, hf_zero h hh]]
  exact (integrable_indicator_iff hBox_meas).mpr hf_on

private theorem integral_abs_tensorKernelZ_shift_le {d B : ℕ} {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {M_K : ℝ} (hbd : ∀ x y : ℝ, |waveletKernelZ φ x y| ≤ M_K) (y : Fin d → ℝ) :
    ∫ h : Fin d → ℝ, |tensorKernelZ d φ (fun m ↦ y m + h m) y| ≤ (2 * (B : ℝ) * M_K) ^ d := by
  have hM_nn : 0 ≤ M_K := (abs_nonneg _).trans (hbd 0 0)
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have h1D (z : ℝ) : ∫ t : ℝ, |waveletKernelZ φ (z + t) z| ≤ 2 * (B : ℝ) * M_K := by
    let S : Set ℝ := Set.Icc (-(B : ℝ)) (B : ℝ)
    have hS_lt : volume S < ⊤ := isCompact_Icc.measure_lt_top
    have hS_vol : (volume S).toReal = 2 * (B : ℝ) := by
      dsimp [S]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hzero : ∀ t ∉ S, |waveletKernelZ φ (z + t) z| = 0 := fun t ht ↦ by
      have hgt : (B : ℝ) < |(z + t) - z| := by
        rw [add_sub_cancel_left]; simp only [S, Set.mem_Icc, not_and] at ht
        rcases lt_or_ge t (-(B : ℝ)) with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith [lt_of_not_ge (ht h)])]; linarith [lt_of_not_ge (ht h)]
      rw [waveletKernelZ_eq_zero_of_abs_sub_gt h1.support hgt, abs_zero]
    have hcont : Continuous (fun t : ℝ ↦ |waveletKernelZ φ (z + t) z|) :=
      ((continuous_waveletKernelZ_fst h1.continuous h1.support z).comp
        (continuous_const.add continuous_id)).abs
    have hon : IntegrableOn (fun t : ℝ ↦ |waveletKernelZ φ (z + t) z|) S :=
      (integrableOn_const (C := M_K) (hs := hS_lt.ne)).mono' hcont.aestronglyMeasurable.restrict
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs, abs_abs] using hbd (z + t) z)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact (setIntegral_mono_on hon (integrableOn_const (C := M_K) (hs := hS_lt.ne))
      measurableSet_Icc fun t _ ↦ hbd (z + t) z).trans_eq (by simp [Measure.real, hS_vol])
  have hprod : ∫ h : Fin d → ℝ, |tensorKernelZ d φ (fun m ↦ y m + h m) y| =
      ∏ m : Fin d, ∫ t : ℝ, |waveletKernelZ φ (y m + t) (y m)| := by
    simp_rw [tensorKernelZ_apply, Finset.abs_prod]
    exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun m t ↦ |waveletKernelZ φ (y m + t) (y m)|)
  rw [hprod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    fun m _ ↦ h1D (y m)).trans_eq (by simp)

/-! ### 2. Expectation and Interior Change-of-Variables Identities -/

/-- Exact expectation formula `E[c̃_{j₀}(u)] = ∫_{(0,1)ᵈ} K_{j₀}(s, u) c(s) ds` when `n > 0`. -/
theorem integral_tildeEstimatorZ_eq {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ}
    (h1 : WaveletH1 φ B) {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (hc_dens : IsCopulaDensity d C c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    {n : ℕ} (hn : 0 < n) (j₀ : ℕ) (u : Fin d → ℝ) :
    ∫ ω', tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u ∂μ =
      ∫ s in unitOpenCube d, tensorKernelZRescaled d φ j₀ s u * c s := by
  obtain ⟨M_K, _, hbd⟩ := exists_waveletKernelZ_bound h1
  let f : (Fin d → ℝ) → ℝ := fun s ↦
    tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m)
  have hf_meas : Measurable f := (continuous_rescaled_tensorKernelZ h1 j₀ u).measurable
  have hU_meas (i : ℕ) : Measurable (fun ω' m ↦ F m (X i ω' m)) :=
    measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp ((measurable_pi_apply m).comp (hX_meas i))
  have hf_int (i : ℕ) : Integrable (fun ω' ↦ f (fun m ↦ F m (X i ω' m))) μ :=
    Integrable.of_bound (hf_meas.comp (hU_meas i)).aestronglyMeasurable (M_K ^ d)
      (Eventually.of_forall fun ω' ↦ by
        simpa [Real.norm_eq_abs, f] using tensorKernelZ_abs_le hbd _ _)
  have hint_eq (i : ℕ) : ∫ ω', f (fun m ↦ F m (X i ω' m)) ∂μ = ∫ s, f s ∂C.measure := by
    rw [← hU_law i, integral_map (hU_meas i).aemeasurable hf_meas.aestronglyMeasurable]
  have htilde (ω' : Ω) : tildeEstimatorZ d φ j₀ n F (fun i ↦ X i ω') u =
      ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀)) * ∑ i : Fin n, f (fun m ↦ F m (X i ω' m)) := by
    rw [tildeEstimatorZ_apply]; simp_rw [tensorKernelZRescaled_eq]
    rw [← Finset.mul_sum]; change (n : ℝ)⁻¹ * ((2 : ℝ) ^ (d * j₀) * ∑ i : Fin n, f _) = _; ring
  have hscale : (n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j₀) * ((n : ℝ) * ∫ s, f s ∂C.measure) =
      ∫ s, (2 : ℝ) ^ (d * j₀) * f s ∂C.measure := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [integral_const_mul]; field_simp
  simp_rw [htilde]
  rw [integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun (i : Fin n) _ ↦ hf_int i]
  simp_rw [hint_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hscale, hc_dens.integral_eq]
  refine setIntegral_congr_fun (measurableSet_unitOpenCube d) fun s _ ↦ ?_
  dsimp only [f]; rw [tensorKernelZRescaled_eq]

private theorem tensorKernelZRescaled_eq_zero_of_notMem_unitOpenCube {d B : ℕ} {φ : ℝ → ℝ}
    {δ : ℝ} (h1 : WaveletH1 φ B) (j₀ : ℕ) (hjB : (B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) < δ)
    {u : Fin d → ℝ} (hu : u ∈ interiorCube d δ) {s : Fin d → ℝ} (hs : s ∉ unitOpenCube d) :
    tensorKernelZRescaled d φ j₀ s u = 0 := by
  rw [mem_unitOpenCube] at hs; push Not at hs
  obtain ⟨m, hm⟩ := hs
  have hdist : (B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) < |s m - u m| := by
    have hum := mem_interiorCube.mp hu m
    rcases le_or_gt (s m) 0 with hle | hgt
    · have : s m - u m < -((B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))) := by linarith
      rw [abs_of_neg (by linarith [show 0 ≤ (B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) by positivity])]
      linarith
    · have hge := hm hgt
      have : (B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) < s m - u m := by linarith
      rw [abs_of_pos (by linarith [show 0 ≤ (B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) by positivity])]
      exact this
  have h2 : (B : ℝ) < |(2 : ℝ) ^ j₀ * s m - (2 : ℝ) ^ j₀ * u m| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hmul : (2 : ℝ) ^ j₀ * ((B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))) = (B : ℝ) := by
      rw [mul_left_comm, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), mul_one]
    exact hmul ▸ mul_lt_mul_of_pos_left hdist (by positivity)
  rw [tensorKernelZRescaled_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ m) (by
    rw [waveletKernelZRescaled_apply, waveletKernelZ_eq_zero_of_abs_sub_gt h1.support h2,
      mul_zero])

private theorem integral_tensorKernelZRescaled_eq_one {d : ℕ} {φ : ℝ → ℝ} (h3 : WaveletH3 φ)
    (j₀ : ℕ) (u : Fin d → ℝ) : ∫ s : Fin d → ℝ, tensorKernelZRescaled d φ j₀ s u = 1 := by
  simp_rw [tensorKernelZRescaled_eq, integral_const_mul, tensorKernelZ_apply]
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod
    (fun m t ↦ waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m))]
  have hterm (m : Fin d) : ∫ t : ℝ, waveletKernelZ φ ((2 : ℝ) ^ j₀ * t) ((2 : ℝ) ^ j₀ * u m) =
      ((2 : ℝ) ^ j₀)⁻¹ := by
    rw [MeasureTheory.Measure.integral_comp_mul_left
        (fun x : ℝ ↦ waveletKernelZ φ x ((2 : ℝ) ^ j₀ * u m)) ((2 : ℝ) ^ j₀),
      smul_eq_mul, abs_of_pos (by positivity), (WaveletH3_def φ).mp h3, mul_one]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
    mul_comm j₀ d]
  exact mul_inv_cancel₀ (by positivity)

/-- Interior change-of-variables bias formula: for `u ∈ interiorCube d δ` and
`B * 2^{-j₀} < δ`, `estBn` reduces to an integral over `h ∈ [-B, B]ᵈ`. -/
theorem estBn_interior_eq_integral {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} {δ : ℝ}
    (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ) {C : ProbabilityTheory.MultivariateCopula d}
    {c : (Fin d → ℝ) → ℝ} (hc_dens : IsCopulaDensity d C c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    {n : ℕ} (hn : 0 < n) (j₀ : ℕ) (hjB : (B : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) < δ)
    {u : Fin d → ℝ} (hu : u ∈ interiorCube d δ) :
    estBn μ d φ j₀ n F X c u =
      ∫ h : Fin d → ℝ,
        tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * u m + h m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) *
          (c (u + (2 : ℝ) ^ (-(j₀ : ℤ)) • h) - c u) := by
  obtain ⟨M_K, _, hbd⟩ := exists_waveletKernelZ_bound h1
  let K : (Fin d → ℝ) → ℝ := fun s ↦ tensorKernelZRescaled d φ j₀ s u
  have hK_eq (s : Fin d → ℝ) : K s = (2 : ℝ) ^ (d * j₀) *
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) :=
    tensorKernelZRescaled_eq d φ j₀ s u
  have hK_meas : Measurable K := by
    rw [show K = fun s ↦ (2 : ℝ) ^ (d * j₀) *
        tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * s m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) from
      funext hK_eq]
    exact (continuous_const.mul (continuous_rescaled_tensorKernelZ h1 j₀ u)).measurable
  have hK_int_C : Integrable K C.measure :=
    Integrable.of_bound hK_meas.aestronglyMeasurable ((2 : ℝ) ^ (d * j₀) * M_K ^ d)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, hK_eq s, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (tensorKernelZ_abs_le hbd _ _) (by positivity))
  have hKc_on : IntegrableOn (fun s ↦ K s * c s) (unitOpenCube d) :=
    hc_dens.integrable_mul hK_int_C
  have hKc_zero : ∀ s ∉ unitOpenCube d, K s * c s = 0 := fun s hs ↦ by
    dsimp only [K]
    rw [tensorKernelZRescaled_eq_zero_of_notMem_unitOpenCube h1 j₀ hjB hu hs, zero_mul]
  have hKc_int : Integrable (fun s ↦ K s * c s) := by
    rw [← show (unitOpenCube d).indicator (fun s ↦ K s * c s) = fun s ↦ K s * c s by
      ext s; by_cases hs : s ∈ unitOpenCube d
      · simp [hs]
      · simp [hs, hKc_zero s hs]]
    exact (integrable_indicator_iff (measurableSet_unitOpenCube d)).mpr hKc_on
  have hK_zero : ∀ s ∉ unitOpenCube d, K s = 0 := fun s hs ↦
    tensorKernelZRescaled_eq_zero_of_notMem_unitOpenCube h1 j₀ hjB hu hs
  have hK_int : Integrable K := by
    have hK_on : IntegrableOn K (unitOpenCube d) :=
      (integrableOn_const (C := (2 : ℝ) ^ (d * j₀) * M_K ^ d)
        (hs := by rw [volume_unitOpenCube]; exact ENNReal.one_ne_top)).mono'
        hK_meas.aestronglyMeasurable.restrict (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, hK_eq s, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (tensorKernelZ_abs_le hbd _ _) (by positivity))
    rw [← show (unitOpenCube d).indicator K = K by
      ext s; by_cases hs : s ∈ unitOpenCube d
      · simp [hs]
      · simp [hs, hK_zero s hs]]
    exact (integrable_indicator_iff (measurableSet_unitOpenCube d)).mpr hK_on
  rw [estBn_apply, integral_tildeEstimatorZ_eq h1 hc_dens hX_meas hF_meas hU_law hn j₀ u,
    setIntegral_eq_integral_of_forall_compl_eq_zero hKc_zero]
  have hcu_eq : c u = ∫ s : Fin d → ℝ, K s * c u := by
    rw [integral_mul_const, show ∫ s, K s = 1 from integral_tensorKernelZRescaled_eq_one h3 j₀ u,
      one_mul]
  conv_lhs => rw [hcu_eq]
  rw [← integral_sub hKc_int (hK_int.mul_const (c u))]
  simp_rw [← mul_sub]
  rw [show (∫ s : Fin d → ℝ, K s * (c s - c u)) =
      ∫ y : Fin d → ℝ, K (u + y) * (c (u + y) - c u) from
    (MeasureTheory.integral_add_left_eq_self (fun s ↦ K s * (c s - c u)) u).symm]
  let r : ℝ := (2 : ℝ) ^ (-(j₀ : ℤ))
  have hr_pos : 0 < r := by positivity
  have hcov := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (Fin d → ℝ)))
    (fun y : Fin d → ℝ ↦ K (u + y) * (c (u + y) - c u)) r (hR := hr_pos.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at hcov
  have hy_eq : ∫ y : Fin d → ℝ, K (u + y) * (c (u + y) - c u) =
      r ^ d * ∫ h : Fin d → ℝ, K (u + r • h) * (c (u + r • h) - c u) := by
    rw [hcov, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hr_pos.ne'), one_mul]
  rw [hy_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  have hK_eval : K (u + r • h) = (2 : ℝ) ^ (d * j₀) *
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * u m + h m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) := by
    rw [hK_eq]
    congr 2; ext m
    have hpow : (2 : ℝ) ^ j₀ * r = 1 := by simp [r, zpow_neg, zpow_natCast]
    calc (2 : ℝ) ^ j₀ * (u m + (r • h) m) = (2 : ℝ) ^ j₀ * u m + ((2 : ℝ) ^ j₀ * r) * h m := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = (2 : ℝ) ^ j₀ * u m + h m := by rw [hpow, one_mul]
  have hr_pow : r ^ d * (2 : ℝ) ^ (d * j₀) = 1 := by
    rw [show r = ((2 : ℝ) ^ j₀)⁻¹ by simp [r, zpow_neg, zpow_natCast], inv_pow, ← pow_mul,
      mul_comm j₀ d, inv_mul_cancel₀ (by positivity)]
  dsimp only
  rw [hK_eval]; calc r ^ d * ((2 : ℝ) ^ (d * j₀) *
        tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * u m + h m) (fun m ↦ (2 : ℝ) ^ j₀ * u m) *
        (c (u + r • h) - c u))
      = (r ^ d * (2 : ℝ) ^ (d * j₀)) * (tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j₀ * u m + h m)
          (fun m ↦ (2 : ℝ) ^ j₀ * u m) * (c (u + r • h) - c u)) := by ring
    _ = _ := by rw [hr_pow, one_mul]

/-! ### 3. Polynomial Moment Annihilation and Besov Bias Bound -/

/-- Under `HasPolyReproduction φ N`, integrating `tensorKernelZ d φ (y + h) y` against any
continuous `k`-linear form `T (h, ..., h)` vanishes for `1 ≤ k ≤ N`. -/
theorem integral_tensorKernelZ_mul_multilinear_eq_zero {d N k : ℕ} {φ : ℝ → ℝ} {B : ℕ}
    (h1 : WaveletH1 φ B) (hpoly : HasPolyReproduction φ N) (y : Fin d → ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin d → ℝ) ℝ)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ h : Fin d → ℝ, tensorKernelZ d φ (fun m ↦ y m + h m) y * T (fun _ : Fin k ↦ h) = 0 := by
  obtain ⟨M_K, _, hbd⟩ := exists_waveletKernelZ_bound h1
  let deg (ι : Fin k → Fin d) (m : Fin d) : ℕ :=
    (Finset.univ.filter (fun i : Fin k ↦ ι i = m)).card
  have hdeg_le (ι : Fin k → Fin d) (m : Fin d) : deg ι m ≤ N :=
    ((Finset.card_filter_le _ _).trans_eq (by simp)).trans hkN
  have h_expand (h : Fin d → ℝ) :
      T (fun _ : Fin k ↦ h) =
        ∑ ι : Fin k → Fin d,
          T (fun i ↦ Pi.single (ι i) (1 : ℝ)) * ∏ m : Fin d, (h m) ^ deg ι m := by
    have hvec : h = ∑ m : Fin d, (h m) • Pi.single m (1 : ℝ) := by
      ext m₀; simp [Finset.sum_apply, Pi.single_apply]
    rw [show (fun _ : Fin k ↦ h) = fun _ : Fin k ↦ ∑ m : Fin d, (h m) • Pi.single m (1 : ℝ) from
      funext fun _ ↦ hvec, T.map_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [T.map_smul_univ (fun i ↦ h (ι i)) (fun i ↦ Pi.single (ι i) (1 : ℝ)), smul_eq_mul,
      mul_comm]
    congr 1
    have hfib : (∏ m : Fin d, (h m) ^ deg ι m) =
        ∏ m ∈ (Finset.univ : Finset (Fin d)),
          ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ ι i = m), h (ι i) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  have hterm_int (ι : Fin k → Fin d) : Integrable (fun h : Fin d → ℝ ↦
      tensorKernelZ d φ (fun m ↦ y m + h m) y *
        (T (fun i ↦ Pi.single (ι i) (1 : ℝ)) * ∏ m : Fin d, (h m) ^ deg ι m)) := by
    refine integrable_of_compact_box_bound (by positivity : (0 : ℝ) ≤ (B : ℝ))
      (((continuous_tensorKernelZ_fst h1 _).comp (continuous_const.add continuous_id)).mul
        (continuous_const.mul (continuous_finsetProd _ fun m _ ↦
          (continuous_apply m).pow _))).measurable
      (C := M_K ^ d * (|T (fun i ↦ Pi.single (ι i) (1 : ℝ))| * (max (B : ℝ) 1) ^ (d * k)))
      (fun h hh ↦ ?_) (fun h hh ↦ by
        rw [tensorKernelZ_shift_eq_zero_of_notMem_box h1 y h hh, zero_mul])
    rw [abs_mul, abs_mul, Finset.abs_prod]
    refine mul_le_mul (tensorKernelZ_abs_le hbd _ _) (mul_le_mul_of_nonneg_left ?_
      (abs_nonneg _)) (by positivity) (by positivity)
    calc ∏ m : Fin d, |h m ^ deg ι m|
        = ∏ m : Fin d, |h m| ^ deg ι m := by simp [abs_pow]
      _ ≤ ∏ _m : Fin d, (max (B : ℝ) 1) ^ k := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun m _ ↦ (pow_le_pow_left₀ (abs_nonneg _)
            ((abs_le.mpr (hh m (Set.mem_univ m))).trans (le_max_left _ _)) _).trans
              (pow_le_pow_right₀ (le_max_right _ _)
                ((Finset.card_filter_le _ _).trans_eq (by simp)))
      _ = (max (B : ℝ) 1) ^ (d * k) := by simp [← pow_mul, mul_comm k d]
  have hterm_zero (ι : Fin k → Fin d) :
      ∫ h : Fin d → ℝ, tensorKernelZ d φ (fun m ↦ y m + h m) y *
        (T (fun i ↦ Pi.single (ι i) (1 : ℝ)) * ∏ m : Fin d, (h m) ^ deg ι m) = 0 := by
    rw [show (fun h : Fin d → ℝ ↦ tensorKernelZ d φ (fun m ↦ y m + h m) y *
          (T (fun i ↦ Pi.single (ι i) (1 : ℝ)) * ∏ m : Fin d, (h m) ^ deg ι m)) =
        fun h ↦ T (fun i ↦ Pi.single (ι i) (1 : ℝ)) *
          (tensorKernelZ d φ (fun m ↦ y m + h m) y * ∏ m : Fin d, (h m) ^ deg ι m) by
      ext h; ring, integral_const_mul]
    simp_rw [tensorKernelZ_apply, ← Finset.prod_mul_distrib]
    rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun m t ↦ waveletKernelZ φ (y m + t) (y m) * t ^ deg ι m)]
    let m₀ : Fin d := ι ⟨0, hk1⟩
    have hm₀_pos : 1 ≤ deg ι m₀ :=
      Finset.card_pos.mpr ⟨⟨0, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hm₀_zero : ∫ t : ℝ, waveletKernelZ φ (y m₀ + t) (y m₀) * t ^ deg ι m₀ = 0 := by
      have hshift : ∫ t : ℝ, waveletKernelZ φ (y m₀ + t) (y m₀) * t ^ deg ι m₀ =
          ∫ x : ℝ, waveletKernelZ φ x (y m₀) * (x - y m₀) ^ deg ι m₀ := by
        simpa using MeasureTheory.integral_add_left_eq_self
          (fun x : ℝ ↦ waveletKernelZ φ x (y m₀) * (x - y m₀) ^ deg ι m₀) (y m₀)
      rw [hshift, (HasPolyReproduction_def φ N).mp hpoly (y m₀) (deg ι m₀) (hdeg_le ι m₀),
        ite_eq_right_iff.mpr fun _ ↦ by omega]
    rw [Finset.prod_eq_zero (Finset.mem_univ m₀) hm₀_zero, mul_zero]
  simp_rw [h_expand, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun ι _ ↦ hterm_int ι]
  exact Finset.sum_eq_zero fun ι _ ↦ hterm_zero ι

private theorem line_iteratedDeriv_eq_iteratedFDeriv {d N k : ℕ} {c : (Fin d → ℝ) → ℝ}
    (hc : ContDiffOn ℝ N c (unitOpenCube d)) {u h : Fin d → ℝ} {S_t : Set ℝ}
    (hS_eq : S_t = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h) ⁻¹'
      ((fun y ↦ u + y) ⁻¹' unitOpenCube d))
    {t₀ : ℝ} (ht₀ : t₀ ∈ S_t) (hk : k ≤ N) :
    iteratedDeriv k (fun t : ℝ ↦ c (u + t • h)) t₀ =
      iteratedFDeriv ℝ k c (u + t₀ • h) (fun _ : Fin k ↦ h) := by
  let S_c : Set (Fin d → ℝ) := (fun y ↦ u + y) ⁻¹' unitOpenCube d
  have hopen_cube : IsOpen (unitOpenCube d) := by
    rw [unitOpenCube_def]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hS_c_open : IsOpen S_c := hopen_cube.preimage (continuous_const.add continuous_id)
  let L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h
  have hS_t_open : IsOpen S_t := hS_eq ▸ hS_c_open.preimage L.continuous
  let f_shift : (Fin d → ℝ) → ℝ := fun y ↦ c (u + y)
  have hf_shift : ContDiffOn ℝ N f_shift S_c :=
    hc.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hy ↦ hy
  have hg_cd : ContDiffOn ℝ N (f_shift ∘ L) S_t := hS_eq ▸ hf_shift.comp_continuousLinearMap L
  have hg_at : ContDiffAt ℝ k (f_shift ∘ L) t₀ :=
    (hg_cd.contDiffAt (hS_t_open.mem_nhds ht₀)).of_le (mod_cast hk)
  have ht₀' : L t₀ ∈ S_c := by rwa [hS_eq] at ht₀
  have hf_at : ContDiffAt ℝ k f_shift (L t₀) :=
    (hf_shift.contDiffAt (hS_c_open.mem_nhds ht₀')).of_le (mod_cast hk)
  have hcomp : iteratedFDerivWithin ℝ k (f_shift ∘ L) S_t t₀ =
      (iteratedFDerivWithin ℝ k f_shift S_c (L t₀)).compContinuousLinearMap fun _ ↦ L := by
    rw [hS_eq]
    exact L.iteratedFDerivWithin_comp_right hf_shift hS_c_open.uniqueDiffOn
      (hS_eq ▸ hS_t_open.uniqueDiffOn) ht₀' (mod_cast hk)
  have hL1 : L 1 = h := by simp [L]
  have hLt : L t₀ = t₀ • h := by simp [L]
  calc iteratedDeriv k (fun t : ℝ ↦ c (u + t • h)) t₀
      = iteratedDeriv k (f_shift ∘ L) t₀ := rfl
    _ = iteratedDerivWithin k (f_shift ∘ L) S_t t₀ :=
        (iteratedDerivWithin_eq_iteratedDeriv hS_t_open.uniqueDiffOn hg_at ht₀).symm
    _ = (iteratedFDerivWithin ℝ k (f_shift ∘ L) S_t t₀) (fun _ : Fin k ↦ (1 : ℝ)) :=
        iteratedDerivWithin_eq_iteratedFDerivWithin
    _ = (iteratedFDerivWithin ℝ k f_shift S_c (L t₀)) (fun _ : Fin k ↦ L 1) := by rw [hcomp]; rfl
    _ = iteratedFDeriv ℝ k f_shift (L t₀) (fun _ : Fin k ↦ h) := by
        rw [hL1, iteratedFDerivWithin_eq_iteratedFDeriv hS_c_open.uniqueDiffOn hf_at ht₀']
    _ = iteratedFDeriv ℝ k c (u + t₀ • h) (fun _ : Fin k ↦ h) := by
        rw [hLt, iteratedFDeriv_comp_add_left]

private theorem norm_zero_order_sub_eq_abs {d : ℕ} {c : (Fin d → ℝ) → ℝ} (x y : Fin d → ℝ) :
    |c x - c y| = ‖iteratedFDeriv ℝ 0 c x - iteratedFDeriv ℝ 0 c y‖ := by
  refine le_antisymm ?_ ?_
  · have h := (iteratedFDeriv ℝ 0 c x - iteratedFDeriv ℝ 0 c y).le_opNorm (0 : Fin 0 → Fin d → ℝ)
    simpa [iteratedFDeriv_zero_apply] using h
  · refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v ↦ ?_
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv, iteratedFDeriv_zero_apply]

/-- **Theorem 1 interior Besov bias bound**: for `0 < δ`, `WaveletH1 φ B`,
`HasPolyReproduction φ N`, `IsCopulaDensity d C c`, and `InBesovInfInf d N α c`, there exist
`A > 0` and `J₀` such that for all `j ≥ J₀`, `n ≥ 1`, and `u ∈ interiorCube d δ`,
`|B_n(u)| ≤ A * 2^{-j (N + α)}`. -/
theorem estBn_interior_bound {d N : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} {α δ : ℝ}
    (hδ0 : 0 < δ) (h1 : WaveletH1 φ B) (hpoly : HasPolyReproduction φ N)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_besov : InBesovInfInf d N α c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∃ A : ℝ, 0 < A ∧ ∃ J₀ : ℕ, ∀ j ≥ J₀, ∀ n ≥ 1, ∀ u ∈ interiorCube d δ,
      |estBn μ d φ j n F X c u| ≤ A * (2 : ℝ) ^ (-((N : ℝ) + α) * (j : ℝ)) := by
  obtain ⟨M_K, _, hbd⟩ := exists_waveletKernelZ_bound h1
  obtain ⟨L_N, hLN_nn, hLN⟩ := hc_besov.holder (le_refl N)
  have hα_pos : 0 < α := hc_besov.alpha_pos
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast h1.pos_B
  have hpow_lim : Tendsto (fun j : ℕ ↦ (B : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
    simpa [zpow_neg, zpow_natCast] using
      tendsto_const_nhds.mul
        ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).inv_tendsto_atTop)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds hδ0))
  let K_int : ℝ := (2 * (B : ℝ) * M_K) ^ d
  let A : ℝ := max (K_int * (L_N * (B : ℝ) ^ ((N : ℝ) + α) / (Nat.factorial N : ℝ))) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, hA_pos, J₀, fun j hj n hn u hu ↦ ?_⟩
  have hjB : (B : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) < δ := by
    have hpow_le : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(J₀ : ℤ)) := by
      simp only [zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hj)
    exact (mul_le_mul_of_nonneg_left hpow_le hB_pos.le).trans_lt (hJ₀ J₀ le_rfl)
  rw [estBn_interior_eq_integral h1 hpoly.waveletH3 hc_dens hX_meas hF_meas hU_law hn j hjB hu]
  let r : ℝ := (2 : ℝ) ^ (-(j : ℤ))
  have hr_pos : 0 < r := by positivity
  let Box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(B : ℝ)) (B : ℝ)
  have hcube_t : ∀ h ∈ Box, ∀ t ∈ Set.uIcc (0 : ℝ) r, u + t • h ∈ unitOpenCube d := by
    intro h hh t ht; rw [Set.uIcc_of_le hr_pos.le] at ht
    rw [mem_unitOpenCube]; intro m
    have hum := mem_interiorCube.mp hu m
    have hhm := abs_le.mpr (hh m (Set.mem_univ m))
    have habs_t : |t * h m| ≤ r * (B : ℝ) := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul ht.2 hhm (abs_nonneg _) hr_pos.le
    have hlt_δ : |t * h m| < δ :=
      habs_t.trans_lt (by dsimp only [r]; simpa [mul_comm _ (B : ℝ)] using hjB)
    have hbd_m := abs_lt.mp hlt_δ
    exact ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith,
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
  have hu_cube : u ∈ unitOpenCube d := interiorCube_subset_unitOpenCube hδ0 hu
  have hrpow : r ^ ((N : ℝ) + α) = (2 : ℝ) ^ (-((N : ℝ) + α) * (j : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  let C_rem : ℝ :=
    L_N * (B : ℝ) ^ ((N : ℝ) + α) / (Nat.factorial N : ℝ) * (2 : ℝ) ^ (-((N : ℝ) + α) * (j : ℝ))
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  let ker (h : Fin d → ℝ) : ℝ :=
    tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j * u m + h m) (fun m ↦ (2 : ℝ) ^ j * u m)
  have hker_int : Integrable (fun h : Fin d → ℝ ↦ |ker h| * C_rem) := by
    refine integrable_of_compact_box_bound hB_pos.le
      ((((continuous_tensorKernelZ_fst h1 _).comp
        (continuous_const.add continuous_id)).abs.mul continuous_const).measurable)
      (C := M_K ^ d * C_rem) (fun h _ ↦ ?_) (fun h hh ↦ ?_)
    · rw [abs_mul, abs_abs, abs_of_nonneg hC_rem_nn]
      exact mul_le_mul_of_nonneg_right (tensorKernelZ_abs_le hbd _ _) hC_rem_nn
    · simp [ker, tensorKernelZ_shift_eq_zero_of_notMem_box h1 _ h hh]
  have hker_int_bd :
      ∫ h : Fin d → ℝ, |ker h| * C_rem ≤ A * (2 : ℝ) ^ (-((N : ℝ) + α) * (j : ℝ)) := by
    rw [integral_mul_const]
    have h1_le := mul_le_mul_of_nonneg_right
      (integral_abs_tensorKernelZ_shift_le h1 hbd (fun m ↦ (2 : ℝ) ^ j * u m)) hC_rem_nn
    refine h1_le.trans ?_
    have hK_eq : K_int * C_rem =
        (K_int * (L_N * (B : ℝ) ^ ((N : ℝ) + α) / (Nat.factorial N : ℝ))) *
          (2 : ℝ) ^ (-((N : ℝ) + α) * (j : ℝ)) := by dsimp only [C_rem]; ring
    rw [hK_eq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hc_u_int : Integrable (fun h : Fin d → ℝ ↦ ker h * (c (u + r • h) - c u)) := by
    obtain ⟨M_c, hMc⟩ := hc_besov.bounded
    have hmeas : Measurable (fun h : Fin d → ℝ ↦ ker h * (c (u + r • h) - c u)) := by
      refine (((continuous_tensorKernelZ_fst h1 _).comp
        (continuous_const.add continuous_id)).measurable).mul ?_
      exact (hc_dens.measurable.comp (measurable_const.add
        (continuous_const_smul r).measurable)).sub measurable_const
    refine integrable_of_compact_box_bound hB_pos.le hmeas (C := M_K ^ d * (2 * max M_c 0))
      (fun h hh ↦ ?_)
      (fun h hh ↦ by simp [ker, tensorKernelZ_shift_eq_zero_of_notMem_box h1 _ h hh])
    rw [abs_mul]
    have hur := hcube_t h hh r (Set.right_mem_uIcc)
    have hsub_bd : |c (u + r • h) - c u| ≤ 2 * max M_c 0 :=
      (abs_sub _ _).trans (by linarith [hMc (u + r • h) hur, hMc u hu_cube, le_max_left M_c 0])
    exact mul_le_mul (tensorKernelZ_abs_le hbd _ _) hsub_bd (abs_nonneg _) (by positivity)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hc_u_int.norm hker_int fun h ↦ ?_).trans hker_int_bd)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hh : h ∈ Box
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hur := hcube_t h hh r (Set.right_mem_uIcc)
      rw [norm_zero_order_sub_eq_abs]
      refine (hLN (u + r • h) hur u hu_cube).trans ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hnorm_h : ‖h‖ ≤ (B : ℝ) := (pi_norm_le_iff_of_nonneg hB_pos.le).mpr fun m ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (hh m (Set.mem_univ m))
      have hB_rpow : (r * ‖h‖) ^ α ≤ (r * (B : ℝ)) ^ α :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hnorm_h hr_pos.le) hα_pos.le
      calc L_N * (r * ‖h‖) ^ α ≤ L_N * (r * (B : ℝ)) ^ α :=
            mul_le_mul_of_nonneg_left hB_rpow hLN_nn
        _ = C_rem := by
            simp only [C_rem, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
            simp only [Nat.cast_zero, zero_add] at hrpow
            rw [← hrpow, Real.mul_rpow hr_pos.le hB_pos.le]; ring
    · simp [ker, tensorKernelZ_shift_eq_zero_of_notMem_box h1 _ h hh]
  · let P (h : Fin d → ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 N,
      ((Nat.factorial k : ℝ)⁻¹ * r ^ k) * (iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h))
    have hP_int_k (k : ℕ) : Integrable (fun h : Fin d → ℝ ↦ ker h *
        (((Nat.factorial k : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h))) := by
      have hmeas_k : Measurable (fun h : Fin d → ℝ ↦ ker h *
          (((Nat.factorial k : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h))) := by
        refine (((continuous_tensorKernelZ_fst h1 _).comp
          (continuous_const.add continuous_id)).measurable).mul (measurable_const.mul ?_)
        exact ((iteratedFDeriv ℝ k c u).cont.comp
          (continuous_pi fun _ ↦ continuous_id)).measurable
      refine integrable_of_compact_box_bound hB_pos.le hmeas_k
        (C := M_K ^ d * (((Nat.factorial k : ℝ)⁻¹ * r ^ k) *
          (‖iteratedFDeriv ℝ k c u‖ * (B : ℝ) ^ k)))
        (fun h hh ↦ ?_)
        (fun h hh ↦ by simp [ker, tensorKernelZ_shift_eq_zero_of_notMem_box h1 _ h hh])
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial k : ℝ)⁻¹ * r ^ k)]
      refine mul_le_mul (tensorKernelZ_abs_le hbd _ _)
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity) (by positivity)
      have hnorm_h : ‖h‖ ≤ (B : ℝ) := (pi_norm_le_iff_of_nonneg hB_pos.le).mpr fun m ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (hh m (Set.mem_univ m))
      calc |iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h)|
          ≤ ‖iteratedFDeriv ℝ k c u‖ * ∏ _i : Fin k, ‖h‖ :=
            (iteratedFDeriv ℝ k c u).le_opNorm _
        _ ≤ ‖iteratedFDeriv ℝ k c u‖ * (B : ℝ) ^ k := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_h k)
              (norm_nonneg _)
    have hP_int : Integrable (fun h : Fin d → ℝ ↦ ker h * P h) := by
      simp_rw [P, Finset.mul_sum]; exact integrable_finsetSum _ fun k _ ↦ hP_int_k k
    have hP_zero : ∫ h : Fin d → ℝ, ker h * P h = 0 := by
      simp_rw [P, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hP_int_k k]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      rw [show (fun h : Fin d → ℝ ↦ ker h * (((Nat.factorial k : ℝ)⁻¹ * r ^ k) *
            iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h))) =
          fun h ↦ ((Nat.factorial k : ℝ)⁻¹ * r ^ k) *
            (ker h * iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h)) by ext h; ring,
        integral_const_mul, integral_tensorKernelZ_mul_multilinear_eq_zero h1 hpoly _ _ hk1 hkN,
        mul_zero]
    rw [← sub_zero (∫ h : Fin d → ℝ, ker h * (c (u + r • h) - c u)), ← hP_zero,
      ← integral_sub hc_u_int hP_int]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hc_u_int.sub hP_int).norm hker_int fun h ↦ ?_).trans hker_int_bd)
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    by_cases hh : h ∈ Box
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      let S_t : Set ℝ := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h) ⁻¹'
        ((fun y ↦ u + y) ⁻¹' unitOpenCube d)
      have hS_t_sub : Set.uIcc (0 : ℝ) r ⊆ S_t := fun t ht ↦ hcube_t h hh t ht
      let g : ℝ → ℝ := fun t ↦ c (u + t • h)
      have hg_cd : ContDiffOn ℝ ((N - 1 : ℕ) + 1) g (Set.uIcc 0 r) := by
        have hg_N : ContDiffOn ℝ N g (Set.uIcc 0 r) :=
          (hc_besov.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn
            fun _ hy ↦ hy).comp_continuousLinearMap
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h) |>.mono hS_t_sub
        convert hg_N using 2
        norm_cast; omega
      obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hr_pos.ne hg_cd
      rw [Set.uIoo_of_le hr_pos.le] at hξ
      have hξ_St : ξ ∈ S_t := hS_t_sub (Set.uIcc_of_le hr_pos.le ▸ ⟨hξ.1.le, hξ.2.le⟩)
      have h0_St : (0 : ℝ) ∈ S_t := hS_t_sub Set.left_mem_uIcc
      have h_tw : taylorWithinEval g (N - 1) (Set.uIcc 0 r) 0 r =
          c u + ∑ k ∈ Finset.Icc 1 (N - 1),
            ((Nat.factorial k : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h) := by
        rw [taylor_within_apply, Nat.sub_add_cancel hN_pos]
        have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), sub_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, inv_one, mul_one, one_smul]
        have hopen_cube : IsOpen (unitOpenCube d) := by
          rw [unitOpenCube_def]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
        have hS_t_open : IsOpen S_t :=
          (hopen_cube.preimage (continuous_const.add continuous_id)).preimage
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h).continuous
        have hg_S : ContDiffOn ℝ N g S_t :=
          (hc_besov.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn
            fun _ hy ↦ hy).comp_continuousLinearMap
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h)
        have h0_eq : iteratedDerivWithin 0 g (Set.uIcc 0 r) 0 = c u := by
          simp [g, iteratedDerivWithin_zero]
        rw [h0_eq]; congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := by rw [Finset.mem_Icc] at hk; omega
        have hk_at : ContDiffAt ℝ k g 0 :=
          (hg_S.contDiffAt (hS_t_open.mem_nhds h0_St)).of_le (mod_cast hkN)
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hr_pos.ne)
            hk_at Set.left_mem_uIcc,
          line_iteratedDeriv_eq_iteratedFDeriv hc_besov.contDiffOn rfl h0_St hkN, zero_smul,
          add_zero]
      have hP_split : P h =
          (∑ k ∈ Finset.Icc 1 (N - 1),
            ((Nat.factorial k : ℝ)⁻¹ * r ^ k) * iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h)) +
          ((Nat.factorial N : ℝ)⁻¹ * r ^ N) * iteratedFDeriv ℝ N c u (fun _ : Fin N ↦ h) := by
        dsimp only [P]
        have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have hrem_eq : (c (u + r • h) - c u) - P h =
          ((iteratedFDeriv ℝ N c (u + ξ • h) - iteratedFDeriv ℝ N c u) (fun _ : Fin N ↦ h)) *
            r ^ N / (Nat.factorial N : ℝ) := by
        have hsub0 : r - 0 = r := sub_zero r
        have hN_deriv : iteratedDeriv ((N - 1) + 1) g ξ =
            iteratedFDeriv ℝ N c (u + ξ • h) (fun _ : Fin N ↦ h) := by
          rw [Nat.sub_add_cancel hN_pos]
          exact line_iteratedDeriv_eq_iteratedFDeriv hc_besov.contDiffOn rfl hξ_St le_rfl
        rw [h_tw] at hrem
        rw [hP_split, show (c (u + r • h) - c u) -
              ((∑ k ∈ Finset.Icc 1 (N - 1), ((Nat.factorial k : ℝ)⁻¹ * r ^ k) *
                iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h)) +
              ((Nat.factorial N : ℝ)⁻¹ * r ^ N) * iteratedFDeriv ℝ N c u (fun _ : Fin N ↦ h)) =
            (g r - (c u + ∑ k ∈ Finset.Icc 1 (N - 1), ((Nat.factorial k : ℝ)⁻¹ * r ^ k) *
                iteratedFDeriv ℝ k c u (fun _ : Fin k ↦ h))) -
              ((Nat.factorial N : ℝ)⁻¹ * r ^ N) * iteratedFDeriv ℝ N c u (fun _ : Fin N ↦ h) by
            dsimp only [g]; ring,
          hrem, hsub0, hN_deriv, Nat.sub_add_cancel hN_pos]
        simp only [sub_apply]; ring
      rw [hrem_eq, abs_div, abs_mul, abs_of_pos (pow_pos hr_pos N),
        abs_of_pos (a := (Nat.factorial N : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos N))]
      have hξ_cube : u + ξ • h ∈ unitOpenCube d :=
        hcube_t h hh ξ (Set.uIcc_of_le hr_pos.le ▸ Set.Ioo_subset_Icc_self hξ)
      have hnorm_h : ‖h‖ ≤ (B : ℝ) := (pi_norm_le_iff_of_nonneg hB_pos.le).mpr fun m ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (hh m (Set.mem_univ m))
      have hdiff_bd : |(iteratedFDeriv ℝ N c (u + ξ • h) - iteratedFDeriv ℝ N c u)
          (fun _ : Fin N ↦ h)| ≤ L_N * (r * (B : ℝ)) ^ α * (B : ℝ) ^ N := by
        calc |(iteratedFDeriv ℝ N c (u + ξ • h) - iteratedFDeriv ℝ N c u) (fun _ : Fin N ↦ h)|
            ≤ ‖iteratedFDeriv ℝ N c (u + ξ • h) - iteratedFDeriv ℝ N c u‖ *
                ∏ _i : Fin N, ‖h‖ :=
              (iteratedFDeriv ℝ N c (u + ξ • h) - iteratedFDeriv ℝ N c u).le_opNorm _
          _ ≤ (L_N * ‖(u + ξ • h) - u‖ ^ α) * (B : ℝ) ^ N := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact mul_le_mul (hLN _ hξ_cube u hu_cube)
                (pow_le_pow_left₀ (norm_nonneg _) hnorm_h N) (by positivity) (by positivity)
          _ ≤ (L_N * (r * (B : ℝ)) ^ α) * (B : ℝ) ^ N := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (mul_nonneg hξ.1.le (norm_nonneg _))
                  (mul_le_mul hξ.2.le hnorm_h (norm_nonneg _) hr_pos.le)
                  hα_pos.le) hLN_nn) (by positivity)
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_bd (by positivity))
        (by positivity)).trans_eq ?_
      dsimp only [C_rem]; rw [← hrpow, Real.mul_rpow hr_pos.le hB_pos.le,
        show (B : ℝ) ^ ((N : ℝ) + α) = (B : ℝ) ^ N * (B : ℝ) ^ α by
          rw [Real.rpow_add hB_pos, Real.rpow_natCast],
        show r ^ ((N : ℝ) + α) = r ^ N * r ^ α by
          rw [Real.rpow_add hr_pos, Real.rpow_natCast]]
      ring
    · simp [ker, P, tensorKernelZ_shift_eq_zero_of_notMem_box h1 _ h hh]

end Papers.arxiv_2303_05627
