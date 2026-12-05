module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.RieszFourierEnergy
public import Papers.arxiv_2304_02882.AnisotropicBoxes
public import Papers.arxiv_2304_02882.ConfigurationIntegral
public import Papers.arxiv_2304_02882.Standardization

import PaperLib.Analysis.ScatteringDispersionEstimates.OscillatoryPhase
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Spectral-Gap and Riesz-Energy Lower Bound for Configuration Integrals

Formalizes Section 2.2.2 and Section 7 of Bruce–Pramanik: singular curve measure `piMeasure`
(`π[Φ; j, c]`), Riesz exponent `sigmaIndex d N = d - 1 / (2 * N)`, small-scale derivative and
nonvanishing threshold, ball/convolution bounds, ratio splitting, Van der Corput Fourier decay,
Proposition 2.3 (spectral-gap configuration integral lower bound), and `[Nontrivial]` witnesses.

## Main declarations
- `Papers.arxiv_2304_02882.piMeasure`, `piMeasure_def`, `isFiniteMeasure_piMeasure`,
  `piMeasure_real_univ_le_one`, `norm_fourierMeasure_piMeasure_le_one`, `support_piMeasure_subset`,
  `exists_mem_Icc_rescaleStandardCurve_eq_of_mem_support_piMeasure`, `sigmaIndex`, `sigmaIndex_def`,
  `sigmaIndex_pos`, `sigmaIndex_lt_dim`.
- `Papers.arxiv_2304_02882.exists_scale_threshold_isStandardizedCurve`,
  `piMeasure_ball_lower_bound`, `lintegral_gaussianSchwartz_piMeasure_ge`,
  `measureConvFn_gaussianSchwartz_piMeasure_ge`, `exists_ratio_splitting_index`,
  `norm_fourierMeasure_piMeasure_le`, `spectral_gap_configIntegral_lower_bound`.
- Witnesses: `sigmaIndex_two_two_eq`, `exists_ratio_splitting_index_two_witness`,
  `piMeasure_quadCubicWitness_ball_le`, `support_piMeasure_quadCubicWitness_ne_zero`.

## Source correspondence (`main.tex`, Sec. 2.2.2 & 7)
- `\label{c1}`, `\label{CN J0}`:
  `exists_scale_threshold_isStandardizedCurve`.
- `\label{rescaled Phi}`, `\label{def sigma_N}`:
  `piMeasure`, `piMeasure_real_univ_le_one`, `support_piMeasure_subset`, `sigmaIndex`.
- `\label{pi ball lemma}`,
  `\label{convolution lower bound}`: `piMeasure_ball_lower_bound`,
  `lintegral_gaussianSchwartz_piMeasure_ge`, `measureConvFn_gaussianSchwartz_piMeasure_ge`.
- `\label{splitting lemma}`, `\label{Fourier decay bound}`:
  `exists_ratio_splitting_index`, `norm_fourierMeasure_piMeasure_le`.
- `\label{spectral gap lemma}`, `\label{spectral gap lemma proof}`:
  `spectral_gap_configIntegral_lower_bound`.

## Formalization Notes
None. (Under the paper's standing assumption `d ≥ 2`, the low-frequency exponent in Section 7.4
holds as written; `spectral_gap_configIntegral_lower_bound` additionally handles `d = 1` using the
intermediate scale `δ₀ = (A ^ 3 * Real.sqrt A)⁻¹`.)
-/
@[expose] public section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace SchwartzMap
namespace Papers.arxiv_2304_02882

/-! ### 1. Singular curve pushforward measure `piMeasure` -/
section PiMeasure
variable {d : ℕ}
/-- The pushforward measure `π[Φ; j, c]` obtained by pushing Lebesgue measure on `[c, 1]` forward
along the dyadically rescaled standardized curve `rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j)`. -/
noncomputable def piMeasure (Φ : ℝ → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℕ) (j : ℕ) (c : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j)) (volume.restrict (Set.Icc c 1))
/-- Definitional expansion of `piMeasure`. -/
lemma piMeasure_def (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℕ) (j : ℕ) (c : ℝ) :
    piMeasure Φ n j c =
      Measure.map (rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j)) (volume.restrict (Set.Icc c 1)) := rfl
/-- `piMeasure Φ n j c` is unconditionally a finite Borel measure because `[c, 1]` is compact. -/
instance isFiniteMeasure_piMeasure (Φ : ℝ → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℕ) (j : ℕ) (c : ℝ) : IsFiniteMeasure (piMeasure Φ n j c) := ⟨by
  rw [piMeasure_def]; set μ₀ := volume.restrict (Set.Icc c 1)
  by_cases hg : AEMeasurable (rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j)) μ₀
  · rw [Measure.map_apply_of_aemeasurable hg MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top
  · by_cases hμ₀ : μ₀ = 0
    · simp [hμ₀]
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hg hμ₀]; simp⟩
/-- For `0 ≤ c`, the total mass `(piMeasure Φ n j c).real Set.univ` is at most `1`. -/
theorem piMeasure_real_univ_le_one (Φ : ℝ → EuclideanSpace ℝ (Fin d))
    (n : Fin d → ℕ) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) : (piMeasure Φ n j c).real Set.univ ≤ 1 := by
  rw [piMeasure_def]; set μ₀ := volume.restrict (Set.Icc c 1)
  by_cases hc1 : c ≤ 1
  · by_cases hg : AEMeasurable (rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j)) μ₀
    · rw [Measure.real, Measure.map_apply_of_aemeasurable hg MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hc1)]
      linarith
    · by_cases hμ₀ : μ₀ = 0
      · simp [hμ₀]
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero hg hμ₀]; simp
  · simp [μ₀, Set.Icc_eq_empty hc1]
/-- For `0 ≤ c`, the Fourier transform of `piMeasure Φ n j c` has norm at most `1`. -/
theorem norm_fourierMeasure_piMeasure_le_one (Φ : ℝ → EuclideanSpace ℝ (Fin d)) (n : Fin d → ℕ)
    (j : ℕ) {c : ℝ} (hc : 0 ≤ c) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure (piMeasure Φ n j c) ξ‖ ≤ 1 :=
  (norm_fourierMeasure_le (piMeasure Φ n j c) ξ).trans (piMeasure_real_univ_le_one Φ n j hc)
private lemma continuousOn_rescaleStandardCurve_Icc {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContinuousOn Φ (Set.Icc 0 1)) (n : Fin d → ℕ) (j : ℕ) {c : ℝ} (hc0 : 0 ≤ c) :
    ContinuousOn (rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j)) (Set.Icc c 1) := by
  set r : ℝ := (2 : ℝ)⁻¹ ^ j
  have hr_nn : 0 ≤ r := pow_nonneg (by norm_num) j
  have hr_le : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcomp : ContinuousOn (fun s : ℝ ↦ Φ (r * s)) (Set.Icc c 1) := hΦ.comp
    (continuous_const.mul continuous_id).continuousOn fun s hs ↦
      ⟨mul_nonneg hr_nn (hc0.trans hs.1),
        ((mul_le_mul_of_nonneg_left hs.2 hr_nn).trans_eq (mul_one r)).trans hr_le⟩
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_const.mul
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hcomp))).congr fun _ _ ↦ rfl
/-- When `Φ` is continuous on `[0, 1]` and `0 ≤ c`, the support of `piMeasure Φ n j c` is
contained in the compact curve segment `rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j) '' Set.Icc c 1`. -/
theorem support_piMeasure_subset {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContinuousOn Φ (Set.Icc 0 1)) (n : Fin d → ℕ) (j : ℕ) {c : ℝ} (hc0 : 0 ≤ c) :
    (piMeasure Φ n j c).support ⊆ rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j) '' Set.Icc c 1 := by
  set g := rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j)
  have hg_cont := continuousOn_rescaleStandardCurve_Icc hΦ n j hc0
  have hK_closed : IsClosed (g '' Set.Icc c 1) :=
    (isCompact_Icc.image_of_continuousOn hg_cont).isClosed
  refine Measure.support_subset_of_isClosed hK_closed ?_
  rw [mem_ae_iff, piMeasure_def, Measure.map_apply_of_aemeasurable
    (hg_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable hK_closed.measurableSet.compl,
    Measure.restrict_apply' measurableSet_Icc,
    show g ⁻¹' (g '' Set.Icc c 1)ᶜ ∩ Set.Icc c 1 = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      fun s ⟨hnot, hs⟩ ↦ hnot (Set.mem_image_of_mem g hs), measure_empty]
/-- Every point in the support of `piMeasure Φ n j c` (`0 ≤ c`, `Φ` continuous on `[0, 1]`)
has the form `rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j) s` for some `s ∈ Set.Icc c 1`. -/
theorem exists_mem_Icc_rescaleStandardCurve_eq_of_mem_support_piMeasure
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} (hΦ : ContinuousOn Φ (Set.Icc 0 1)) (n : Fin d → ℕ)
    (j : ℕ) {c : ℝ} (hc0 : 0 ≤ c) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (piMeasure Φ n j c).support) :
    ∃ s ∈ Set.Icc c 1, rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j) s = x :=
  support_piMeasure_subset hΦ n j hc0 hx
end PiMeasure

/-! ### 2. Riesz energy exponent `sigmaIndex` -/
section SigmaIndex
/-- The Riesz potential exponent `σ_N = d - 1 / (2 * N)`. -/
noncomputable def sigmaIndex (d N : ℕ) : ℝ := (d : ℝ) - 1 / (2 * (N : ℝ))
/-- Definitional expansion of `sigmaIndex`. -/
lemma sigmaIndex_def (d N : ℕ) : sigmaIndex d N = (d : ℝ) - 1 / (2 * (N : ℝ)) := rfl
/-- Positivity `0 < sigmaIndex d N` whenever `1 ≤ d` and `1 ≤ N`. -/
theorem sigmaIndex_pos {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) : 0 < sigmaIndex d N := by
  rw [sigmaIndex_def]; have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * (N : ℝ))]
/-- Strict upper bound `sigmaIndex d N < d` whenever `1 ≤ N`. -/
theorem sigmaIndex_lt_dim {d N : ℕ} (hN : 1 ≤ N) : sigmaIndex d N < (d : ℝ) := by
  rw [sigmaIndex_def]; have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
end SigmaIndex

/-! ### 3. Small-scale derivative and nonvanishing threshold -/
section ScaleThreshold
private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv_of_eqOn {f G : ℝ → ℝ} (t : ℝ)
    (hG : ContDiff ℝ ∞ G) (hGf : Set.EqOn G f (Set.Icc 0 1)) (ht : t ∈ Set.Icc 0 1) (ℓ : ℕ) :
    iteratedDerivWithin ℓ f (Set.Icc 0 1) t = iteratedDeriv ℓ G t := by
  rw [← iteratedDerivWithin_congr hGf ht]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hG.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ht
/-- Small-scale derivative bounds and nonvanishing of dyadic rescalings for a standardized curve
on `[0, 1]`. -/
theorem exists_scale_threshold_isStandardizedCurve {d N : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ}
    (hΦ : IsStandardizedCurve Φ N n φ) :
    ∃ J₀ : ℕ,
      (∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀), ∀ ℓ < n i,
        |iteratedDerivWithin ℓ (fun s ↦ Φ s i) (Set.Icc 0 1) t| ≤
          2 * (N.factorial : ℝ) * t ^ (n i - ℓ)) ∧
      (∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
        (1 / 2 : ℝ) ≤ |iteratedDerivWithin (n i) (fun s ↦ Φ s i) (Set.Icc 0 1) t| ∧
          |iteratedDerivWithin (n i) (fun s ↦ Φ s i) (Set.Icc 0 1) t| ≤
            2 * (N.factorial : ℝ)) ∧
      (∀ j ≥ J₀, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j) s ≠ 0) := by
  classical
  choose ψ hψ hψ_eq using fun i : Fin d ↦
    TauCeti.exists_smooth_extension_Icc (φ i) (hΦ.contDiffOn_factor i)
  let F : Fin d → ℝ → ℝ := fun i s ↦ s ^ n i * ψ i s
  let g : Fin d → ℕ → ℝ → ℝ := fun i ℓ t ↦ ∑ k ∈ Finset.range (ℓ + 1),
    (ℓ.choose k : ℝ) * ((n i).descFactorial k : ℝ) * t ^ (ℓ - k) * iteratedDeriv (ℓ - k) (ψ i) t
  have hF_deriv_eq : ∀ (i : Fin d) (ℓ : ℕ) {t : ℝ}, t ∈ Set.Icc 0 1 →
      iteratedDerivWithin ℓ (fun s ↦ Φ s i) (Set.Icc 0 1) t = iteratedDeriv ℓ (F i) t :=
    fun i ℓ {t} ht ↦ iteratedDerivWithin_Icc_eq_iteratedDeriv_of_eqOn t
      ((contDiff_id.pow (n i)).mul (hψ i))
      (fun s hs ↦ by simp only [id_eq]; rw [hψ_eq i hs, hΦ.apply_eq hs i]) ht ℓ
  have hF_factor : ∀ (i : Fin d) {ℓ : ℕ}, ℓ ≤ n i → ∀ t : ℝ,
      iteratedDeriv ℓ (F i) t = t ^ (n i - ℓ) * g i ℓ t := fun i ℓ hℓ t ↦ by
    have hmul := iteratedDeriv_fun_mul (f := fun s : ℝ ↦ s ^ n i) (g := ψ i) (n := ℓ)
      (by fun_prop) (((hψ i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (x := t)
    dsimp only [F]; rw [hmul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iteratedDeriv_pow (n i) k, show n i - k = (n i - ℓ) + (ℓ - k) by omega, pow_add]; ring
  have hg_cont : ∀ (i : Fin d) (ℓ : ℕ), Continuous (g i ℓ) := fun i ℓ ↦ by
    have hterm : ∀ k ∈ Finset.range (ℓ + 1), Continuous (fun t : ℝ ↦
        (ℓ.choose k : ℝ) * ((n i).descFactorial k : ℝ) * t ^ (ℓ - k) *
          iteratedDeriv (ℓ - k) (ψ i) t) := fun k _ ↦ by
      have hd := ((hψ i).of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedDeriv
        (ℓ - k) le_rfl; fun_prop
    dsimp only [g]; fun_prop
  have hg_zero : ∀ (i : Fin d) {ℓ : ℕ}, ℓ ≤ n i → g i ℓ 0 = ((n i).descFactorial ℓ : ℝ) :=
    fun i ℓ _ ↦ by
      dsimp only [g]; rw [Finset.sum_eq_single ℓ]
      · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
          iteratedDeriv_zero]; rw [hψ_eq i ⟨le_rfl, zero_le_one⟩, hΦ.factor_zero i, mul_one]
      · intro k hk hkne
        have hk_lt : k < ℓ := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkne
        rw [zero_pow (by omega : ℓ - k ≠ 0)]; ring
      · exact fun hmem ↦ absurd (Finset.self_mem_range_succ ℓ) hmem
  have hex_η : ∀ p : Fin d × ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (p.2 ≤ n p.1 →
      ∀ t ∈ Set.Icc (0 : ℝ) η, (1 / 2 : ℝ) ≤ g p.1 p.2 t ∧ g p.1 p.2 t ≤ 2 * (N.factorial : ℝ)) :=
    fun ⟨i, ℓ⟩ ↦ by
      by_cases hℓ : ℓ ≤ n i
      · have hfac := Nat.factorial_mul_descFactorial hℓ
        have h1 : 1 ≤ (n i - ℓ).factorial := Nat.factorial_pos (n i - ℓ)
        have hle_N : (n i).descFactorial ℓ ≤ N.factorial :=
          (by nlinarith : (n i).descFactorial ℓ ≤ (n i).factorial).trans
            (Nat.factorial_le (hΦ.exp_le i))
        have hge1 : (1 : ℝ) ≤ g i ℓ 0 := (hg_zero i hℓ).symm ▸
          Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.descFactorial_pos.mpr hℓ))
        have hleN : g i ℓ 0 ≤ (N.factorial : ℝ) := (hg_zero i hℓ).symm ▸ Nat.cast_le.mpr hle_N
        have hN1 : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 / 2 : ℝ) ≤ g i ℓ t ∧ g i ℓ t ≤ 2 * (N.factorial : ℝ) :=
          (((hg_cont i ℓ).tendsto 0).eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono
            fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        refine ⟨min 1 (δ / 2), lt_min zero_lt_one (half_pos hδ_pos), min_le_left _ _,
          fun _ t ht ↦ hδ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2.trans (min_le_right 1 _)]
      · exact ⟨1, zero_lt_one, le_rfl, fun h ↦ absurd h hℓ⟩
  choose η hη_pos hη_le1 hη_bound using hex_η
  let S : Finset (Fin d × ℕ) := Finset.univ ×ˢ Finset.range (N + 1); let i₀ : Fin d :=
    ⟨0, hΦ.one_le_dim⟩
  have hp₀ : (i₀, 0) ∈ S :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  obtain ⟨J₀, hJ₀⟩ := exists_pow_lt_of_lt_one
    ((Finset.lt_inf'_iff ⟨(i₀, 0), hp₀⟩).mpr fun p _ ↦ hη_pos p) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hJ₀_le1 : (2 : ℝ)⁻¹ ^ J₀ ≤ 1 := hJ₀.le.trans ((Finset.inf'_le η hp₀).trans (hη_le1 (i₀, 0)))
  have hg_on_J₀ : ∀ (i : Fin d) {ℓ : ℕ}, ℓ ≤ n i → ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
      (1 / 2 : ℝ) ≤ g i ℓ t ∧ g i ℓ t ≤ 2 * (N.factorial : ℝ) := fun i ℓ hℓ t ht ↦
    hη_bound (i, ℓ) hℓ t ⟨ht.1, ht.2.trans (hJ₀.le.trans (Finset.inf'_le η
      (Finset.mem_product.mpr ⟨Finset.mem_univ i,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hℓ.trans (hΦ.exp_le i)))⟩)))⟩
  refine ⟨J₀, fun i t ht ℓ hℓ ↦ ?_, fun i t ht ↦ ?_, fun j hj s hs hzero ↦ ?_⟩
  · rw [hF_deriv_eq i ℓ ⟨ht.1, ht.2.trans hJ₀_le1⟩, hF_factor i hℓ.le t, abs_mul,
      abs_of_nonneg (pow_nonneg ht.1 (n i - ℓ))]
    have hgb := hg_on_J₀ i hℓ.le t ht; rw [abs_of_nonneg (by linarith [hgb.1]), mul_comm]
    exact mul_le_mul_of_nonneg_right hgb.2 (pow_nonneg ht.1 (n i - ℓ))
  · rw [hF_deriv_eq i (n i) ⟨ht.1, ht.2.trans hJ₀_le1⟩, hF_factor i le_rfl t,
      Nat.sub_self, pow_zero, one_mul]
    have hgb := hg_on_J₀ i le_rfl t ht; rwa [abs_of_nonneg (by linarith [hgb.1])]
  · let r : ℝ := (2 : ℝ)⁻¹ ^ j; have hr_pos : 0 < r := pow_pos (by norm_num) j
    have hr_le : r ≤ (2 : ℝ)⁻¹ ^ J₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have hrs_mem : r * s ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀) :=
      ⟨mul_nonneg hr_pos.le hs.1.le, by nlinarith [hs.2]⟩
    have hrs_01 : r * s ∈ Set.Icc 0 1 := ⟨hrs_mem.1, hrs_mem.2.trans hJ₀_le1⟩
    have hψ_ge : (1 / 2 : ℝ) ≤ ψ i₀ (r * s) := by
      simpa [g] using (hg_on_J₀ i₀ (Nat.zero_le (n i₀)) (r * s) hrs_mem).1
    have hcoord0 : rescaleStandardCurve Φ n r s i₀ = 0 := by
      simpa only [PiLp.zero_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) hzero
    rw [rescaleStandardCurve_apply, hΦ.apply_eq hrs_01 i₀, ← hψ_eq i₀ hrs_01] at hcoord0
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero (n i₀) hr_pos.ne'))
      (mul_ne_zero (pow_ne_zero (n i₀) (mul_pos hr_pos hs.1).ne') (by linarith)) hcoord0
end ScaleThreshold

/-! ### 4. Small-ball mass bound and Gaussian convolution estimate -/
section BallAndConvolution
private lemma complex_integral_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm
private lemma norm_euclideanSpace_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hx : x = ∑ i : Fin d, EuclideanSpace.single i (x i) := by ext j; simp [Pi.single_apply]
  exact ((congrArg norm hx).le.trans (norm_sum_le _ _)).trans_eq (by simp [Real.norm_eq_abs])
private lemma re_measureConvFn_gaussianSchwartz_nonneg {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {h : ℝ} (hh0 : 0 < h) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (measureConvFn μ (schwartzRescale (gaussianSchwartz d) h) y).re := by
  rw [measureConvFn_def, complex_integral_re (integrable_sub_of_continuous_of_norm_le μ
    (continuous_schwartzRescale (gaussianSchwartz d) h)
    (norm_schwartzRescale_le (gaussianSchwartz d) hh0) y)]
  exact integral_nonneg fun z ↦ by
    rw [schwartzRescale_apply, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hh0.le d)) (gaussianSchwartz_re_nonneg _)
/-- Small-scale Euclidean ball mass lower bound for `piMeasure Φ n j c`. -/
theorem piMeasure_ball_lower_bound {d N J₀ j : ℕ} {L_N r c : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ}
    (hΦ : IsStandardizedCurve Φ N n φ)
    (hJ₀ : ∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
      |Φ t i| ≤ 2 * (N.factorial : ℝ) * t ^ n i)
    (hL_ge : 2 * (d : ℝ) * (2 * (N.factorial : ℝ)) ≤ L_N) (hL_pos : 0 < L_N)
    (hj : J₀ ≤ j) (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hc : c ∈ Set.Ioc (0 : ℝ) (r / L_N)) :
    ENNReal.ofReal (r / L_N) ≤ piMeasure Φ n j c (Metric.closedBall 0 r) := by
  set ρ : ℝ := (2 : ℝ)⁻¹ ^ j; have hρ_pos : 0 < ρ := pow_pos (by norm_num) j
  have hρ_le_J₀ : ρ ≤ (2 : ℝ)⁻¹ ^ J₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  set g := rescaleStandardCurve Φ n ρ
  have hg_aem : AEMeasurable g (volume.restrict (Set.Icc c 1)) :=
    ((continuousOn_rescaleStandardCurve_Icc hΦ.isSmoothCurveOn.continuousOn n j
      hc.1.le).aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hΦ.one_le_dim
  have hN_ge1 : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
  have h2r_le1 : 2 * r / L_N ≤ 1 := (div_le_one hL_pos).mpr (by nlinarith [hr.2])
  have hsub : Set.Icc c (2 * r / L_N) ⊆ g ⁻¹' Metric.closedBall 0 r ∩ Set.Icc c 1 := fun s hs ↦ by
    refine ⟨?_, hs.1, hs.2.trans h2r_le1⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hs_nn : 0 ≤ s := hc.1.le.trans hs.1
    have hcoord : ∀ i : Fin d, |g s i| ≤ 2 * (N.factorial : ℝ) * s := fun i ↦ by
      rw [rescaleStandardCurve_apply, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hρ_pos (n i)))]
      have hΦi := hJ₀ i (ρ * s) ⟨mul_nonneg hρ_pos.le hs_nn, by nlinarith [hs.2.trans h2r_le1]⟩
      have hs_pow : s ^ n i ≤ s := by
        simpa only [pow_one] using pow_le_pow_of_le_one hs_nn (hs.2.trans h2r_le1) (hΦ.one_le_exp i)
      exact ((mul_le_mul_of_nonneg_left hΦi (inv_nonneg.mpr (pow_nonneg hρ_pos.le (n i)))).trans_eq
        (by rw [mul_pow]; field_simp [pow_ne_zero (n i) hρ_pos.ne'])).trans
        (mul_le_mul_of_nonneg_left hs_pow (by positivity))
    have hsum : ‖g s‖ ≤ 2 * (d : ℝ) * (2 * (N.factorial : ℝ)) * (s / 2) :=
      ((norm_euclideanSpace_le_sum_abs (g s)).trans
        (Finset.sum_le_sum (g := fun _ ↦ 2 * (N.factorial : ℝ) * s) fun i _ ↦ hcoord i)).trans_eq
        (by simp; ring)
    exact hsum.trans (((mul_le_mul_of_nonneg_right hL_ge (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hs.2] : s / 2 ≤ (2 * r / L_N) / 2)
        hL_pos.le)).trans_eq (by field_simp [hL_pos.ne']))
  rw [piMeasure_def, Measure.map_apply_of_aemeasurable hg_aem measurableSet_closedBall,
    Measure.restrict_apply' measurableSet_Icc]
  exact ((ENNReal.ofReal_le_ofReal (by linarith [hc.2,
    show 2 * r / L_N - r / L_N = r / L_N by ring])).trans_eq (Real.volume_Icc).symm).trans
    (measure_mono hsub)
private noncomputable def convConst (d N : ℕ) (a : ℝ) : ℝ :=
  max 1 (max (6 * (2 * (d : ℝ) * (2 * (N.factorial : ℝ))))
    ((6 * (2 * (d : ℝ) * (2 * (N.factorial : ℝ)))) / (a * (1 / 6 : ℝ) ^ d / 2)))
private lemma lintegral_gaussianSchwartz_piMeasure_ge_aux {d N J₀ j : ℕ} {a h c : ℝ}
    (hd : 1 ≤ d) (ha : 0 < a) {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ}
    (hΦ : IsStandardizedCurve Φ N n φ) (hJ₀ : ∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
      |Φ t i| ≤ 2 * (N.factorial : ℝ) * t ^ n i)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d))
    (hμ : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall x₀ r))
    (hj : J₀ ≤ j) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hc : c ∈ Set.Ioc (0 : ℝ) ((h / 6) / (2 * (d : ℝ) * (2 * (N.factorial : ℝ))))) :
    ENNReal.ofReal ((a * (1 / 6 : ℝ) ^ d / 2) *
        ((h / 6) / (2 * (d : ℝ) * (2 * (N.factorial : ℝ))))) ≤
      ∫⁻ w, ∫⁻ z, ENNReal.ofReal ((schwartzRescale (gaussianSchwartz d) h (x₀ - w - z)).re) ∂μ
        ∂(piMeasure Φ n j c) := by
  let L₀ : ℝ := 2 * (d : ℝ) * (2 * (N.factorial : ℝ)); let c₀ : ℝ := a * (1 / 6 : ℝ) ^ d / 2
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hN_ge1 : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  let ψ_h := schwartzRescale (gaussianSchwartz d) h
  have hF_ball : ∀ y ∈ Metric.closedBall x₀ (h / 6),
      ENNReal.ofReal c₀ ≤ ∫⁻ z, ENNReal.ofReal ((ψ_h (y - z)).re) ∂μ := fun y hy ↦ by
    let B_y := Metric.closedBall y (h / 3); let val : ℝ := (h ^ d)⁻¹ * (1 / 2)
    have hind : ∀ z, B_y.indicator (fun _ ↦ ENNReal.ofReal val) z ≤
        ENNReal.ofReal ((ψ_h (y - z)).re) := fun z ↦ by
      by_cases hz : z ∈ B_y
      · rw [Set.indicator_of_mem hz]; refine ENNReal.ofReal_le_ofReal ?_
        have hnorm : ‖h⁻¹ • (y - z)‖ ≤ 1 / 3 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh0), ← dist_eq_norm, dist_comm]
          exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz)
            (inv_nonneg.mpr hh0.le)).trans_eq (by field_simp [hh0.ne'])
        dsimp only [ψ_h, val]
        rw [schwartzRescale_apply, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left (gaussianSchwartz_re_ge_half_of_norm_le_one_third hnorm)
          (inv_nonneg.mpr (pow_nonneg hh0.le d))
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    have hμ_ge : ENNReal.ofReal (a * (h / 6) ^ d) ≤ μ B_y :=
      (hμ (h / 6) ⟨by linarith, by linarith⟩).trans (measure_mono fun z hz ↦ by
        rw [Metric.mem_closedBall] at hy hz ⊢; linarith [dist_triangle z x₀ y, dist_comm x₀ y])
    have hc₀_eq : ENNReal.ofReal c₀ = ENNReal.ofReal val * ENNReal.ofReal (a * (h / 6) ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      dsimp only [c₀, val]; rw [div_eq_mul_inv h 6, mul_pow]; field_simp [pow_ne_zero d hh0.ne']
    exact (hc₀_eq.le.trans (mul_le_mul_right hμ_ge _)).trans
      ((le_of_eq (lintegral_indicator_const measurableSet_closedBall _).symm).trans
        (lintegral_mono hind))
  let B₀ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (h / 6)
  have hind_w : ∀ w, B₀.indicator (fun _ ↦ ENNReal.ofReal c₀) w ≤
      ∫⁻ z, ENNReal.ofReal ((ψ_h (x₀ - w - z)).re) ∂μ := fun w ↦ by
    by_cases hw : w ∈ B₀
    · rw [Set.indicator_of_mem hw]; refine hF_ball _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp hw
    · rw [Set.indicator_of_notMem hw]; exact zero_le
  exact ((ENNReal.ofReal_mul (by positivity : 0 ≤ c₀)).le.trans (mul_le_mul_right
    (piMeasure_ball_lower_bound hΦ hJ₀ (le_rfl : L₀ ≤ L₀) hL₀_pos hj ⟨by linarith, by linarith⟩ hc)
    _)).trans ((le_of_eq (lintegral_indicator_const measurableSet_closedBall _).symm).trans
      (lintegral_mono hind_w))
private lemma re_measureConvFn_gaussianSchwartz_ge_of_lintegral {d : ℕ}
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure π]
    {h r : ℝ} (hh : 0 < h) (x₀ : EuclideanSpace ℝ (Fin d))
    (hle : ENNReal.ofReal r ≤ ∫⁻ w, ∫⁻ z,
      ENNReal.ofReal ((schwartzRescale (gaussianSchwartz d) h (x₀ - w - z)).re) ∂μ ∂π) :
    r ≤ (measureConvFn π (measureConvFn μ (schwartzRescale (gaussianSchwartz d) h)) x₀).re := by
  let ψ_h := schwartzRescale (gaussianSchwartz d) h
  have hψc := continuous_schwartzRescale (gaussianSchwartz d) h
  have hψb := norm_schwartzRescale_le (gaussianSchwartz d) hh
  have hint_F := integrable_sub_of_continuous_of_norm_le π (continuous_measureConvFn μ hψc hψb)
    (norm_measureConvFn_le μ (by positivity) hψb) x₀
  have hnn : 0 ≤ (measureConvFn π (measureConvFn μ ψ_h) x₀).re := by
    rw [measureConvFn_def, complex_integral_re hint_F]
    exact integral_nonneg fun w ↦ re_measureConvFn_gaussianSchwartz_nonneg μ hh (x₀ - w)
  have hint_Fre : Integrable (fun w ↦ (measureConvFn μ ψ_h (x₀ - w)).re) π :=
    Complex.reCLM.integrable_comp hint_F
  refine (ENNReal.ofReal_le_ofReal_iff hnn).mp (hle.trans_eq ?_)
  rw [measureConvFn_def, complex_integral_re hint_F, ofReal_integral_eq_lintegral_ofReal hint_Fre
    (ae_of_all _ fun w ↦ re_measureConvFn_gaussianSchwartz_nonneg μ hh (x₀ - w))]
  refine lintegral_congr fun w ↦ ?_
  have hint_z := integrable_sub_of_continuous_of_norm_le μ hψc hψb (x₀ - w)
  have hint_zre : Integrable (fun z ↦ (ψ_h (x₀ - w - z)).re) μ :=
    Complex.reCLM.integrable_comp hint_z
  rw [measureConvFn_def, complex_integral_re hint_z, ofReal_integral_eq_lintegral_ofReal hint_zre
    (ae_of_all _ fun z ↦ by
      dsimp only [ψ_h]; rw [schwartzRescale_apply, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)) (gaussianSchwartz_re_nonneg _))]
/-- Pointwise lower bound for Gaussian-smoothed convolutions with `piMeasure Φ n j (h ^ 2)` at
points `x₀` satisfying a lower ball density condition, valid for arbitrary Borel measures `μ`. -/
theorem lintegral_gaussianSchwartz_piMeasure_ge {d N : ℕ} {a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) :
    ∃ L_N : ℝ, 1 ≤ L_N ∧
      ∀ {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} {J₀ : ℕ},
        IsStandardizedCurve Φ N n φ →
        (∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
          |Φ t i| ≤ 2 * (N.factorial : ℝ) * t ^ n i) →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)),
          (∀ r ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall x₀ r)) →
          ∀ {j : ℕ}, J₀ ≤ j → ∀ h ∈ Set.Ioc (0 : ℝ) L_N⁻¹, ENNReal.ofReal (h / L_N) ≤
            ∫⁻ w, ∫⁻ z, ENNReal.ofReal ((schwartzRescale (gaussianSchwartz d) h (x₀ - w - z)).re)
              ∂μ ∂(piMeasure Φ n j (h ^ 2)) := by
  let L₀ : ℝ := 2 * (d : ℝ) * (2 * (N.factorial : ℝ)); let c₀ : ℝ := a * (1 / 6 : ℝ) ^ d / 2
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hN_ge1 : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  refine ⟨convConst d N a, le_max_left _ _, fun hΦ hJ₀ μ x₀ hμ j hj h hh ↦ ?_⟩
  have hh_6L₀ : h ≤ (6 * L₀)⁻¹ :=
    hh.2.trans (inv_anti₀ (by positivity) ((le_max_left _ _).trans (le_max_right _ _)))
  have hc_mem : h ^ 2 ∈ Set.Ioc (0 : ℝ) ((h / 6) / L₀) := ⟨sq_pos_of_pos hh.1,
    by rw [sq]; exact (mul_le_mul_of_nonneg_right hh_6L₀ hh.1.le).trans_eq (by ring)⟩
  have hstep : h / convConst d N a ≤ c₀ * ((h / 6) / L₀) := by
    rw [show c₀ * ((h / 6) / L₀) = h / (6 * L₀ / c₀) by
      field_simp [hL₀_pos.ne', (by positivity : 0 < c₀).ne']]
    exact div_le_div_of_nonneg_left hh.1.le (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _))
  exact (ENNReal.ofReal_le_ofReal hstep).trans (lintegral_gaussianSchwartz_piMeasure_ge_aux hd ha
    hΦ hJ₀ μ x₀ hμ hj hh.1 (hh.2.trans (inv_le_one_of_one_le₀ (le_max_left _ _))) hc_mem)
/-- Pointwise lower bound for Gaussian-smoothed convolutions `measureConvFn` with
`piMeasure Φ n j (h ^ 2)` for finite Borel measures `μ`. -/
theorem measureConvFn_gaussianSchwartz_piMeasure_ge {d N : ℕ} {a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) :
    ∃ L_N : ℝ, 1 ≤ L_N ∧
      ∀ {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} {J₀ : ℕ},
        IsStandardizedCurve Φ N n φ →
        (∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
          |Φ t i| ≤ 2 * (N.factorial : ℝ) * t ^ n i) →
        ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
          (x₀ : EuclideanSpace ℝ (Fin d)),
          (∀ r ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall x₀ r)) →
          ∀ {j : ℕ}, J₀ ≤ j → ∀ h ∈ Set.Ioc (0 : ℝ) L_N⁻¹, h / L_N ≤
            (measureConvFn (piMeasure Φ n j (h ^ 2))
              (measureConvFn μ (schwartzRescale (gaussianSchwartz d) h)) x₀).re :=
  let ⟨L_N, hL_ge1, hgen⟩ := lintegral_gaussianSchwartz_piMeasure_ge (d := d) (N := N) hd ha
  ⟨L_N, hL_ge1, fun {Φ n _ _} hΦ hJ₀ μ _ x₀ hμ {j} hj h hh ↦
    re_measureConvFn_gaussianSchwartz_ge_of_lintegral μ (piMeasure Φ n j (h ^ 2)) hh.1 x₀
      (hgen hΦ hJ₀ μ x₀ hμ hj h hh)⟩
end BallAndConvolution

/-! ### 5. Coordinate ratio splitting and uniform stationary-phase Fourier decay -/
section StationaryPhase
private lemma one_le_zpow_neg_nat {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (m : ℕ) :
    1 ≤ a ^ (-(m : ℤ)) := by
  rw [zpow_neg, zpow_natCast]; exact (one_le_inv₀ (pow_pos ha.1 m)).mpr (pow_le_one₀ ha.1.le ha.2)
/-- Coordinate ratio splitting lemma: for any `a ∈ (0, 1]` and nonzero tuple `x : Fin d → ℝ`
with nonnegative entries, there is an index `k : Fin d` with `x k ≠ 0`, `x i / x k ≤ a ^ (-d)`
for `i ≤ k`, and `x i / x k ≤ a` for `i > k`. -/
theorem exists_ratio_splitting_index {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (x : Fin d → ℝ) (hx_nn : ∀ i : Fin d, 0 ≤ x i) (hx_ne : ∃ i : Fin d, x i ≠ 0) :
    ∃ k : Fin d, x k ≠ 0 ∧ (∀ i ≤ k, x i / x k ≤ a ^ (-(d : ℤ))) ∧ ∀ i > k, x i / x k ≤ a := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · let k : Fin 1 := ⟨0, zero_lt_one⟩
      have hxk : x k ≠ 0 := by rcases hx_ne with ⟨i, hi⟩; rwa [← (Fin.ext (by omega) : i = k)]
      refine ⟨k, hxk, fun i _ ↦ ?_, fun i hi ↦ absurd hi (by omega)⟩
      rw [(Fin.ext (by omega) : i = k), div_self hxk]; exact one_le_zpow_neg_nat ha 1
    · let x' : Fin m → ℝ := fun i ↦ x i.castSucc
      by_cases h_init : ∃ i : Fin m, x' i ≠ 0
      · obtain ⟨k₀, hxk₀, hle_k₀, hgt_k₀⟩ := ih hm_pos x' (fun i ↦ hx_nn i.castSucc) h_init
        by_cases hlast : x (Fin.last m) / x k₀.castSucc ≤ a
        · refine ⟨k₀.castSucc, hxk₀, fun i hi ↦ ?_,
            fun i hi ↦ Fin.lastCases (fun _ ↦ hlast) (fun j hj ↦ hgt_k₀ j hj) i hi⟩
          obtain ⟨j, rfl⟩ : ∃ j : Fin m, j.castSucc = i :=
            ⟨⟨i.1, by have : i.1 ≤ k₀.1 := hi; omega⟩, Fin.ext rfl⟩
          refine (hle_k₀ j hi).trans ?_
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ ha.1.ne', zpow_neg_one]
          exact le_mul_of_one_le_right (zpow_nonneg ha.1.le _) ((one_le_inv₀ ha.1).mpr ha.2)
        · push Not at hlast
          have hxk₀_pos : 0 < x k₀.castSucc := lt_of_le_of_ne (hx_nn k₀.castSucc) (Ne.symm hxk₀)
          have hxlast_pos : 0 < x (Fin.last m) :=
            (div_pos_iff_of_pos_right hxk₀_pos).mp (lt_trans ha.1 hlast)
          have hinv_ratio : x k₀.castSucc / x (Fin.last m) ≤ a⁻¹ := by
            have hmul : a * x k₀.castSucc < x (Fin.last m) := (lt_div_iff₀ hxk₀_pos).mp hlast
            rw [div_le_iff₀ hxlast_pos, inv_mul_eq_div, le_div_iff₀ ha.1]; linarith
          refine ⟨Fin.last m, hxlast_pos.ne', fun i _ ↦ Fin.lastCases
            (by rw [div_self hxlast_pos.ne']; exact one_le_zpow_neg_nat ha (m + 1)) (fun j ↦ ?_) i,
            fun i hi ↦ absurd hi (not_lt_of_ge (Fin.le_last i))⟩
          have hj_le : x' j / x' k₀ ≤ a ^ (-(m : ℤ)) := (le_or_gt j k₀).elim (hle_k₀ j)
            fun hjk ↦ (hgt_k₀ j hjk).trans (ha.2.trans (one_le_zpow_neg_nat ha m))
          calc x j.castSucc / x (Fin.last m)
              = (x' j / x' k₀) * (x k₀.castSucc / x (Fin.last m)) := by
                dsimp only [x']; field_simp [hxk₀, hxlast_pos.ne']
            _ ≤ a ^ (-(m : ℤ)) * a⁻¹ := mul_le_mul hj_le hinv_ratio
                (div_nonneg (hx_nn _) hxlast_pos.le) (zpow_nonneg ha.1.le _)
            _ = a ^ (-((m + 1 : ℕ) : ℤ)) := by
                rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ ha.1.ne', zpow_neg_one]
      · push Not at h_init
        have hxlast : x (Fin.last m) ≠ 0 := by
          rcases hx_ne with ⟨i, hi⟩; revert hi
          exact Fin.lastCases (fun hi ↦ hi) (fun j hi ↦ absurd (h_init j) hi) i
        refine ⟨Fin.last m, hxlast, fun i _ ↦ Fin.lastCases
          (by rw [div_self hxlast]; exact one_le_zpow_neg_nat ha (m + 1)) (fun j ↦ ?_) i,
          fun i hi ↦ absurd hi (not_lt_of_ge (Fin.le_last i))⟩
        change x' j / x (Fin.last m) ≤ _; rw [h_init j, zero_div]; exact zpow_nonneg ha.1.le _
private lemma higher_order_coord_term_le {r s K_N : ℝ} {n_i m : ℕ}
    (hr_pos : 0 < r) (hs_nn : 0 ≤ s) (hs_le1 : s ≤ 1) (hm_lt : m < n_i) (hKN_nn : 0 ≤ K_N)
    {d_val : ℝ} (hd_le : |d_val| ≤ K_N * (r * s) ^ (n_i - m)) :
    |(r ^ n_i)⁻¹ * (r ^ m * d_val)| ≤ K_N := by
  have hpow_eq : (r ^ n_i)⁻¹ * r ^ m = (r ^ (n_i - m))⁻¹ := by
    conv_lhs => rw [← Nat.add_sub_cancel' hm_lt.le, pow_add, mul_inv]
    field_simp [pow_ne_zero m hr_pos.ne']
  rw [show (r ^ n_i)⁻¹ * (r ^ m * d_val) = (r ^ (n_i - m))⁻¹ * d_val by rw [← mul_assoc, hpow_eq],
    abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hr_pos (n_i - m)))]
  calc (r ^ (n_i - m))⁻¹ * |d_val| ≤ (r ^ (n_i - m))⁻¹ * (K_N * (r * s) ^ (n_i - m)) :=
        mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr (pow_nonneg hr_pos.le _))
    _ = K_N * s ^ (n_i - m) := by rw [mul_pow]; field_simp [pow_ne_zero (n_i - m) hr_pos.ne']
    _ ≤ K_N * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs_nn hs_le1) hKN_nn
    _ = K_N := mul_one K_N
private lemma erase_sum_bound {d : ℕ} (k : Fin d) (T : Fin d → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hT : ∀ i ∈ Finset.univ.erase k, |T i| ≤ B) :
    ∑ i ∈ Finset.univ.erase k, |T i| ≤ (d : ℝ) * B := by
  have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase k)).trans_eq (Fintype.card_fin d)
  exact ((Finset.sum_le_sum hT).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right hcard hB_nn)
private lemma norm_le_dim_mul_coord {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (k : Fin d) {C : ℝ}
    (hcoord : ∀ i : Fin d, |ξ i| ≤ C * |ξ k|) : ‖ξ‖ ≤ (d : ℝ) * C * |ξ k| := by
  calc ‖ξ‖ ≤ ∑ i : Fin d, |ξ i| := norm_euclideanSpace_le_sum_abs ξ
    _ ≤ ∑ _i : Fin d, (C * |ξ k|) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * C * |ξ k| := by simp; ring
private lemma rpow_neg_inv_le_of_coord_ge {d N m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hmN : m ≤ N)
    {C_coord xk freq norm_ξ : ℝ} (hC : 1 ≤ C_coord) (hxk_pos : 0 < xk)
    (hnorm_nn : 0 ≤ norm_ξ) (h1 : 1 ≤ (d : ℝ) * C_coord * xk)
    (hnorm_le : norm_ξ ≤ (d : ℝ) * C_coord * xk) (hfreq_ge : xk ≤ freq * (1 / 4)) :
    (freq * (1 / 4)) ^ (-(1 : ℝ) / (m : ℝ)) ≤
      (2 * (d : ℝ) * C_coord) * (1 + norm_ξ) ^ (-(1 : ℝ) / (N : ℝ)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let C_tot : ℝ := 2 * (d : ℝ) * C_coord; have hCtot_ge2 : 2 ≤ C_tot := by dsimp [C_tot]; nlinarith
  have hCtot_pos : 0 < C_tot := by linarith
  have hxk_ge : C_tot⁻¹ * (1 + norm_ξ) ≤ xk :=
    (mul_le_mul_of_nonneg_left (by linarith : 1 + norm_ξ ≤ 2 * ((d : ℝ) * C_coord * xk))
      (inv_nonneg.mpr hCtot_pos.le)).trans_eq (by dsimp only [C_tot]; field_simp [hCtot_pos.ne'])
  have hpow_freq : (freq * (1 / 4)) ^ (-(1 : ℝ) / (m : ℝ)) ≤
      (C_tot⁻¹ * (1 + norm_ξ)) ^ (-(1 : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hCtot_pos) (by positivity))
      (hxk_ge.trans hfreq_ge) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm_pos.le)
  have hpow_C : (C_tot⁻¹) ^ (-(1 : ℝ) / (m : ℝ)) ≤ C_tot := by
    rw [Real.inv_rpow hCtot_pos.le, ← Real.rpow_neg hCtot_pos.le,
      show -(-(1 : ℝ) / (m : ℝ)) = (1 : ℝ) / (m : ℝ) by ring]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
      ((div_le_one hm_pos).mpr (Nat.one_le_cast.mpr hm))).trans_eq (Real.rpow_one C_tot)
  have hpow_1p : (1 + norm_ξ) ^ (-(1 : ℝ) / (m : ℝ)) ≤ (1 + norm_ξ) ^ (-(1 : ℝ) / (N : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hfrac := one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr hmN)
    linarith [show -(1 : ℝ) / (m : ℝ) = -((1 : ℝ) / (m : ℝ)) by ring,
      show -(1 : ℝ) / (N : ℝ) = -((1 : ℝ) / (N : ℝ)) by ring]
  exact (hpow_freq.trans_eq (Real.mul_rpow (inv_nonneg.mpr hCtot_pos.le) (by positivity))).trans
    (mul_le_mul hpow_C hpow_1p (Real.rpow_nonneg (by positivity) _) hCtot_pos.le)
private lemma smooth_coord_extensions {d N : ℕ} {Φ : ℝ → EuclideanSpace ℝ (Fin d)}
    {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ} (hΦ : IsStandardizedCurve Φ N n φ) :
    ∃ (F : Fin d → ℝ → ℝ) (M_Φ : ℝ), 1 ≤ M_Φ ∧
      (∀ i : Fin d, ContDiff ℝ ∞ (F i)) ∧
      (∀ i : Fin d, Set.EqOn (F i) (fun t ↦ Φ t i) (Set.Icc 0 1)) ∧
      (∀ (i : Fin d) (m : ℕ) {t : ℝ}, t ∈ Set.Icc 0 1 →
        iteratedDerivWithin m (fun s ↦ Φ s i) (Set.Icc 0 1) t = iteratedDeriv m (F i) t) ∧
      (∀ (i : Fin d) {m : ℕ}, m ≤ max N 2 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv m (F i) t| ≤ M_Φ) := by
  classical
  choose F hF_smooth hF_eq using fun i : Fin d ↦ TauCeti.exists_smooth_extension_Icc (fun t ↦ Φ t i)
    ((ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_contDiffOn
      hΦ.isSmoothCurveOn.contDiffOn)
  have hex_B : ∀ p : Fin d × ℕ, ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv p.2 (F p.1) t| ≤ B := fun ⟨i, m⟩ ↦ by
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((hF_smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedDeriv m
        le_rfl).abs.continuousOn
    exact ⟨B₀, fun t ht ↦ by simpa [Real.norm_of_nonneg (abs_nonneg _)] using hB₀ t ht⟩
  choose B hB using hex_B; let S : Finset (Fin d × ℕ) := Finset.univ ×ˢ Finset.range (max N 2 + 1)
  refine ⟨F, 1 + ∑ p ∈ S, max (B p) 0,
    by linarith [Finset.sum_nonneg (s := S) (f := fun p ↦ max (B p) 0) fun _ _ ↦ le_max_right _ _],
    hF_smooth, hF_eq, fun i m {t} ht ↦
      iteratedDerivWithin_Icc_eq_iteratedDeriv_of_eqOn t (hF_smooth i) (hF_eq i) ht m,
    fun i m hm t ht ↦ ?_⟩
  linarith [hB (i, m) t ht, le_max_left (B (i, m)) 0,
    Finset.single_le_sum (s := S) (f := fun p ↦ max (B p) 0) (fun _ _ ↦ le_max_right _ _)
      (a := (i, m))
      (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_range.mpr (Nat.lt_succ_of_le hm)⟩)]
/-- Uniform power-law Fourier decay estimate for `piMeasure Φ n j c`. -/
theorem norm_fourierMeasure_piMeasure_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ L_N : ℝ, 1 ≤ L_N ∧
      ∀ {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ},
        IsStandardizedCurve Φ N n φ →
        ∃ J : ℕ,
          (∀ j ≥ J, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
            rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j) s ≠ 0) ∧
          ∀ {j : ℕ}, J ≤ j → ∀ {c : ℝ}, c ∈ Set.Ioc (0 : ℝ) 1 →
            ∀ ξ : EuclideanSpace ℝ (Fin d),
              ‖fourierMeasure (piMeasure Φ n j c) ξ‖ ≤
                L_N * (1 + ‖ξ‖) ^ (-(1 : ℝ) / (N : ℝ)) := by
  classical
  let K_N : ℝ := 2 * (N.factorial : ℝ); have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hKN_ge2 : 2 ≤ K_N := by
    have : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
    dsimp only [K_N]; linarith
  have hKN_pos : 0 < K_N := by linarith
  let a : ℝ := (8 * (d : ℝ) * K_N)⁻¹; have ha_pos : 0 < a := inv_pos.mpr (by positivity)
  have ha_mem : a ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha_pos, inv_le_one_of_one_le₀ (by nlinarith)⟩
  have hda_KN : (d : ℝ) * K_N * a = 1 / 8 := by dsimp only [a]; field_simp [hd_ne, hKN_pos.ne']
  let C_a : ℝ := 2 * (d : ℝ) * a ^ (-(d : ℤ))
  let L_N : ℝ := max 2 (max ((2 ^ (N + 1) : ℝ) * C_a) (20 * (d : ℝ)))
  have hL_ge2 : 2 ≤ L_N := le_max_left _ _
  have hL_case1 : (2 ^ (N + 1) : ℝ) * C_a ≤ L_N := (le_max_left _ _).trans (le_max_right _ _)
  have hL_case2 : 20 * (d : ℝ) ≤ L_N := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L_N, one_le_two.trans hL_ge2, fun {Φ n φ} hΦ ↦ ?_⟩
  obtain ⟨J₀, hJ₀_lt, hJ₀_eq, hJ₀_ne⟩ := exists_scale_threshold_isStandardizedCurve hΦ
  obtain ⟨F, M_Φ, hM_ge1, hF_smooth, hF_eq, hF_deriv_eq, hM_bound⟩ := smooth_coord_extensions hΦ
  have hpos_prod : 0 < 8 * (d : ℝ) * a ^ (-(d : ℤ)) * M_Φ := by
    have : 0 < a ^ (-(d : ℤ)) := zpow_pos ha_pos _; positivity
  obtain ⟨J₁, hJ₁⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos_prod) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let J : ℕ := max J₀ J₁
  have hJ_small : (d : ℝ) * a ^ (-(d : ℤ)) * M_Φ * ((2 : ℝ)⁻¹ ^ J) ≤ 1 / 8 := by
    have hmul := mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right J₀ J₁)).trans hJ₁.le)
      hpos_prod.le
    rw [mul_inv_cancel₀ hpos_prod.ne'] at hmul; linarith
  have hM_small : M_Φ * ((2 : ℝ)⁻¹ ^ J) ≤ 1 / 8 := (le_mul_of_one_le_left (by positivity)
    (by have := one_le_zpow_neg_nat ha_mem d; nlinarith : 1 ≤ (d : ℝ) * a ^ (-(d : ℤ)))).trans
      ((le_of_eq (by ring)).trans hJ_small)
  refine ⟨J, fun j hj s hs ↦ hJ₀_ne j ((le_max_left J₀ J₁).trans hj) s hs, fun {j} hj {c} hc ξ ↦ ?_⟩
  by_cases hξ_small : ‖ξ‖ ≤ 1
  · have hbase : (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) ≤ (1 + ‖ξ‖) ^ (-(1 : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hN_pos.le)
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hN_pos).mpr hN_ge1)
    have hprod : (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos, show (1 : ℝ) / (N : ℝ) + -(1 : ℝ) / (N : ℝ) = 0 by ring,
        Real.rpow_zero]
    exact ((norm_fourierMeasure_piMeasure_le_one Φ n j hc.1.le ξ).trans_eq hprod.symm).trans
      ((mul_le_mul h2pow hbase (Real.rpow_nonneg (by positivity) _) zero_le_two).trans
        (mul_le_mul_of_nonneg_right hL_ge2 (Real.rpow_nonneg (by positivity) _)))
  · push Not at hξ_small; rcases hc.2.eq_or_lt with rfl | hc_lt
    · rw [show piMeasure Φ n j 1 = 0 by
        rw [piMeasure_def, Set.Icc_self, show volume.restrict ({(1 : ℝ)} : Set ℝ) = 0 by
          rw [Measure.restrict_eq_zero, Real.volume_singleton], Measure.map_zero],
        fourierMeasure_zero_measure, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    · have hex_coord : ∃ i : Fin d, |ξ i| ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : ξ = 0 := by ext i; exact abs_eq_zero.mp (hall i)
        rw [h0, norm_zero] at hξ_small; linarith
      obtain ⟨k, hxk_abs_ne, hle_k, hgt_k⟩ :=
        exists_ratio_splitting_index hd ha_mem (fun i ↦ |ξ i|) (fun _ ↦ abs_nonneg _) hex_coord
      have hxk_ne : ξ k ≠ 0 := abs_ne_zero.mp hxk_abs_ne; have hxk_pos : 0 < |ξ k| :=
        abs_pos.mpr hxk_ne
      let r : ℝ := (2 : ℝ)⁻¹ ^ j; have hr_pos : 0 < r := pow_pos (by norm_num) j
      have hr_le_J : r ≤ (2 : ℝ)⁻¹ ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      have hr_le_J₀ : r ≤ (2 : ℝ)⁻¹ ^ J₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((le_max_left J₀ J₁).trans hj)
      have hr_le1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hrs_J₀ : ∀ {s : ℝ}, s ∈ Set.Icc c 1 → r * s ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀) :=
        fun hs ↦ ⟨mul_nonneg hr_pos.le (hc.1.le.trans hs.1), by nlinarith [hs.2]⟩
      have hrs_01 : ∀ {s : ℝ}, s ∈ Set.Icc c 1 → r * s ∈ Set.Icc (0 : ℝ) 1 :=
        fun hs ↦ ⟨(hrs_J₀ hs).1, (hrs_J₀ hs).2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
      let g := rescaleStandardCurve Φ n r; let ϕ : ℝ → ℝ := fun s ↦ (ξ k)⁻¹ * ⟪ξ, g s⟫_ℝ
      let ϕ_ext : ℝ → ℝ := fun s ↦ (ξ k)⁻¹ * ∑ i : Fin d, ξ i * ((r ^ n i)⁻¹ * F i (r * s))
      have hϕ_ext_smooth : ContDiff ℝ ∞ ϕ_ext := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
            ContDiff ℝ ∞ (fun s : ℝ ↦ ξ i * ((r ^ n i)⁻¹ * F i (r * s))) :=
          fun i _ ↦ by have hFi := hF_smooth i; fun_prop
        dsimp only [ϕ_ext]; fun_prop
      have hϕ_eq : Set.EqOn ϕ ϕ_ext (Set.Icc c 1) := fun s hs ↦ by
        dsimp only [ϕ, ϕ_ext]; congr 1; rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, g, rescaleStandardCurve_apply]
        rw [hF_eq i (hrs_01 hs)]; ring
      have hfour_osc : fourierMeasure (piMeasure Φ n j c) ξ =
          oscillatoryIntervalIntegral ϕ (fun _ ↦ (1 : ℂ)) (-2 * Real.pi * ξ k) c 1 := by
        rw [fourierMeasure_def, piMeasure_def,
          integral_map ((continuousOn_rescaleStandardCurve_Icc hΦ.isSmoothCurveOn.continuousOn n j
            hc.1.le).aestronglyMeasurable measurableSet_Icc).aemeasurable
            (continuous_expChar ξ).aestronglyMeasurable,
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le hc_lt.le, oscillatoryIntervalIntegral_def]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [ϕ]; rw [smul_eq_mul, mul_one, expChar_def]; congr 1
        rw [show (-2 * Real.pi * ξ k) * ((ξ k)⁻¹ * ⟪ξ, g s⟫_ℝ) = -2 * Real.pi * ⟪ξ, g s⟫_ℝ by
          field_simp [hxk_ne]]; push_cast; ring
      let T : ℕ → ℝ → Fin d → ℝ := fun m s i ↦
        (ξ k)⁻¹ * (ξ i * ((r ^ n i)⁻¹ * (r ^ m * iteratedDeriv m (F i) (r * s))))
      have hϕ_ext_deriv : ∀ (m : ℕ) (s : ℝ), iteratedDeriv m ϕ_ext s =
          T m s k + ∑ i ∈ Finset.univ.erase k, T m s i := fun m s ↦ by
        rw [Finset.add_sum_erase Finset.univ (T m s) (Finset.mem_univ k), ← Finset.mul_sum]
        dsimp only [ϕ_ext]; rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum]
        · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]; congr 2
          exact congrFun (iteratedDeriv_comp_const_mul
            ((hF_smooth i).of_le (WithTop.coe_le_coe.mpr le_top)) r) s
        · exact fun i _ ↦ (contDiff_const.mul (contDiff_const.mul
            (((hF_smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).comp
              (contDiff_const.mul contDiff_id)))).contDiffAt
      have hhigher_er : ∀ (m : ℕ) {s : ℝ}, s ∈ Set.Icc c 1 → ∀ {i : Fin d}, k < i → m < n i →
          |T m s i| ≤ a * K_N := fun m s hs i hki hm_lt ↦ by
        have hF_le : |iteratedDeriv m (F i) (r * s)| ≤ K_N * (r * s) ^ (n i - m) := by
          rw [← hF_deriv_eq i m (hrs_01 hs)]; exact hJ₀_lt i (r * s) (hrs_J₀ hs) m hm_lt
        rw [show T m s i = (ξ i / ξ k) * ((r ^ n i)⁻¹ * (r ^ m * iteratedDeriv m (F i) (r * s)))
          by dsimp only [T]; ring, abs_mul, abs_div]
        exact mul_le_mul (hgt_k i hki)
          (higher_order_coord_term_le hr_pos (hc.1.le.trans hs.1) hs.2 hm_lt hKN_pos.le hF_le)
          (abs_nonneg _) ha_pos.le
      have hlower_nk : ∀ s ∈ Set.Icc c 1, (1 / 4 : ℝ) ≤ |iteratedDeriv (n k) ϕ_ext s| := by
        intro s hs; set m : ℕ := n k; have hTk : (1 / 2 : ℝ) ≤ |T m s k| := by
          dsimp only [T, m]; rw [show (ξ k)⁻¹ * (ξ k * ((r ^ n k)⁻¹ * (r ^ n k *
            iteratedDeriv (n k) (F k) (r * s)))) = iteratedDeriv (n k) (F k) (r * s) by
              field_simp [hxk_ne, pow_ne_zero (n k) hr_pos.ne'], ← hF_deriv_eq k (n k) (hrs_01 hs)]
          exact (hJ₀_eq k (r * s) (hrs_J₀ hs)).1
        have hTi_bound : ∀ i ∈ Finset.univ.erase k,
            |T m s i| ≤ a ^ (-(d : ℤ)) * ((2 : ℝ)⁻¹ ^ J) * M_Φ + a * K_N := fun i hi ↦ by
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hik | hki
          · have hni_lt : n i < m := hΦ.strictMono hik
            have hpow_eq : (r ^ n i)⁻¹ * r ^ m = r ^ (m - n i) := by
              conv_lhs => rw [← Nat.add_sub_cancel' hni_lt.le, pow_add]
              field_simp [pow_ne_zero (n i) hr_pos.ne']
            have hpow_le : r ^ (m - n i) ≤ (2 : ℝ)⁻¹ ^ J :=
              (pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega : 1 ≤ m - n i)).trans
                (by simpa using hr_le_J)
            have h1 : |T m s i| ≤ a ^ (-(d : ℤ)) * ((2 : ℝ)⁻¹ ^ J * M_Φ) := by
              rw [show T m s i = (ξ i / ξ k) * (((r ^ n i)⁻¹ * r ^ m) *
                iteratedDeriv m (F i) (r * s)) by dsimp only [T]; ring,
                hpow_eq, abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hr_pos (m - n i))]
              exact mul_le_mul (hle_k i hik.le) (mul_le_mul hpow_le
                (hM_bound i ((hΦ.exp_le k).trans (le_max_left N 2)) (r * s) (hrs_01 hs))
                (abs_nonneg _) (pow_nonneg (by norm_num) J)) (by positivity)
                (zpow_nonneg ha_pos.le _)
            linarith [show (0 : ℝ) ≤ a * K_N by positivity,
              show a ^ (-(d : ℤ)) * ((2 : ℝ)⁻¹ ^ J * M_Φ) =
                a ^ (-(d : ℤ)) * ((2 : ℝ)⁻¹ ^ J) * M_Φ by ring]
          · have h1 := hhigher_er m hs hki (hΦ.strictMono hki)
            linarith [show (0 : ℝ) ≤ a ^ (-(d : ℤ)) * ((2 : ℝ)⁻¹ ^ J) * M_Φ by
              have : 0 ≤ a ^ (-(d : ℤ)) := zpow_nonneg ha_pos.le _; positivity]
        have hsum_er_le : ∑ i ∈ Finset.univ.erase k, |T m s i| ≤ 1 / 4 := by
          have hnn : 0 ≤ a ^ (-(d : ℤ)) * ((2 : ℝ)⁻¹ ^ J) * M_Φ + a * K_N := by
            have : 0 ≤ a ^ (-(d : ℤ)) := zpow_nonneg ha_pos.le _; positivity
          exact (erase_sum_bound k (T m s) hnn hTi_bound).trans (by
            linarith [hJ_small, hda_KN,
              show (d : ℝ) * (a ^ (-(d : ℤ)) * ((2 : ℝ)⁻¹ ^ J) * M_Φ + a * K_N) =
                (d : ℝ) * a ^ (-(d : ℤ)) * M_Φ * ((2 : ℝ)⁻¹ ^ J) + (d : ℝ) * K_N * a by ring])
        have htri := abs_sub_abs_le_abs_sub (T m s k) (-(∑ i ∈ Finset.univ.erase k, T m s i))
        rw [abs_neg, sub_neg_eq_add] at htri; rw [hϕ_ext_deriv m s]
        linarith [Finset.abs_sum_le_sum_abs (f := T m s) (s := Finset.univ.erase k)]
      let freq : ℝ := -2 * Real.pi * ξ k
      have hfreq_ne : freq ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hxk_ne
      have hfreq_abs : |ξ k| ≤ |freq| * (1 / 4) := by
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        rw [show |freq| * (1 / 4) = (Real.pi / 2) * |ξ k| by
          dsimp only [freq]
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring]
        nlinarith [hxk_pos]
      have hu : UniqueDiffOn ℝ (Set.Icc c 1) := uniqueDiffOn_Icc hc_lt
      have hϕ_smooth_on : ContDiffOn ℝ ∞ ϕ (Set.Icc c 1) := hϕ_ext_smooth.contDiffOn.congr hϕ_eq
      have hϕ_iter_eq : ∀ (m : ℕ) {s : ℝ}, s ∈ Set.Icc c 1 →
          iteratedDerivWithin m ϕ (Set.Icc c 1) s = iteratedDeriv m ϕ_ext s := fun m s hs ↦ by
        rw [iteratedDerivWithin_congr hϕ_eq hs, iteratedDerivWithin_eq_iteratedDeriv hu
          (hϕ_ext_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hs]
      rcases lt_or_eq_of_le (hΦ.one_le_exp k) with hnk_gt1 | hnk_eq1
      · have hvdc := norm_oscillatoryIntervalIntegral_one_le_of_iteratedDerivWithin_ge
          (ϕ := ϕ) (k := n k) (ξ := freq) (μ := 1 / 4) (a := c) (b := 1) hc_lt hnk_gt1 hfreq_ne
          (by norm_num) (hϕ_smooth_on.of_le (WithTop.coe_le_coe.mpr le_top))
          (fun s hs ↦ by rw [hϕ_iter_eq (n k) hs]; exact hlower_nk s hs)
        have hξ_norm_le : ‖ξ‖ ≤ (d : ℝ) * a ^ (-(d : ℤ)) * |ξ k| :=
          norm_le_dim_mul_coord ξ k fun i ↦ (le_or_gt i k).elim
            (fun hik ↦ (div_le_iff₀ hxk_pos).mp (hle_k i hik))
            (fun hki ↦ ((div_le_iff₀ hxk_pos).mp (hgt_k i hki)).trans (mul_le_mul_of_nonneg_right
              (ha_mem.2.trans (one_le_zpow_neg_nat ha_mem d)) hxk_pos.le))
        have hpow_le := rpow_neg_inv_le_of_coord_ge hd (hΦ.one_le_exp k) (hΦ.exp_le k)
          (one_le_zpow_neg_nat ha_mem d) hxk_pos (norm_nonneg ξ)
          (hξ_small.le.trans hξ_norm_le) hξ_norm_le hfreq_abs
        have h2pow : (2 ^ (n k + 1) : ℝ) ≤ (2 ^ (N + 1) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (hΦ.exp_le k) 1)
        rw [hfour_osc]
        exact hvdc.trans ((mul_le_mul h2pow hpow_le (Real.rpow_nonneg (by positivity) _)
          (by positivity)).trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hL_case1 (Real.rpow_nonneg (by positivity) _)))
      · have hnk1 : n k = 1 := hnk_eq1.symm
        have hk0 : k = ⟨0, hd⟩ := by
          ext; by_contra hk_ne
          have hlt : (⟨0, hd⟩ : Fin d) < k := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hk_ne)
          have := hΦ.strictMono hlt; have := hΦ.one_le_exp ⟨0, hd⟩; omega
        have hk_lt : ∀ {i : Fin d}, i ≠ k → k < i := fun {i} hik ↦ by
          rw [hk0] at hik ⊢; exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hik (Fin.ext h))
        have hupper_2 : ∀ s ∈ Set.Icc c 1, |iteratedDeriv 2 ϕ_ext s| ≤ 2 := fun s hs ↦ by
          have hT₂k : |T 2 s k| ≤ 1 / 8 := by
            dsimp only [T]; rw [show (ξ k)⁻¹ * (ξ k * ((r ^ n k)⁻¹ * (r ^ 2 *
              iteratedDeriv 2 (F k) (r * s)))) = r * iteratedDeriv 2 (F k) (r * s) by
                rw [hnk1, pow_one]; field_simp [hxk_ne, hr_pos.ne'], abs_mul, abs_of_pos hr_pos]
            exact (mul_le_mul hr_le_J (hM_bound k (le_max_right N 2) (r * s) (hrs_01 hs))
              (abs_nonneg _) (pow_nonneg (by norm_num) J)).trans
              ((le_of_eq (mul_comm _ _)).trans hM_small)
          have hT₂_er : ∀ i ∈ Finset.univ.erase k, |T 2 s i| ≤ a * K_N := fun i hi ↦ by
            have hki : k < i := hk_lt (Finset.ne_of_mem_erase hi)
            rcases lt_or_eq_of_le (by have := hΦ.strictMono hki; omega : 2 ≤ n i) with hgt2 | heq2
            · exact hhigher_er 2 hs hki hgt2
            · rw [show T 2 s i = (ξ i / ξ k) *
                ((r ^ n i)⁻¹ * (r ^ 2 * iteratedDeriv 2 (F i) (r * s))) by dsimp only [T]; ring,
                abs_mul, abs_div]
              have h2 : |(r ^ n i)⁻¹ * (r ^ 2 * iteratedDeriv 2 (F i) (r * s))| ≤ K_N := by
                rw [show (r ^ n i)⁻¹ * (r ^ 2 * iteratedDeriv 2 (F i) (r * s)) =
                  iteratedDeriv 2 (F i) (r * s) by
                    rw [← heq2]; field_simp [pow_ne_zero 2 hr_pos.ne'],
                  ← hF_deriv_eq i 2 (hrs_01 hs), heq2]; exact (hJ₀_eq i (r * s) (hrs_J₀ hs)).2
              exact mul_le_mul (hgt_k i hki) h2 (abs_nonneg _) ha_pos.le
          have hsum2_er : ∑ i ∈ Finset.univ.erase k, |T 2 s i| ≤ 1 / 8 :=
            (erase_sum_bound k (T 2 s) (by positivity) hT₂_er).trans (by
              linarith [hda_KN, show (d : ℝ) * (a * K_N) = (d : ℝ) * K_N * a by ring])
          rw [hϕ_ext_deriv 2 s]
          linarith [abs_add_le (T 2 s k) (∑ i ∈ Finset.univ.erase k, T 2 s i),
            Finset.abs_sum_le_sum_abs (T 2 s) (Finset.univ.erase k)]
        have hϕ_c2 : ContDiffOn ℝ 2 ϕ (Set.Icc c 1) :=
          hϕ_smooth_on.of_le (WithTop.coe_le_coe.mpr le_top)
        have hvdc1 := norm_oscillatoryIntervalIntegral_one_le_of_abs_derivWithin_ge
          (ϕ := ϕ) (ξ := freq) (m := 1 / 4) (a := c) (b := 1) hc_lt hfreq_ne (by norm_num) hϕ_c2
          (fun s hs ↦ by
            rw [← iteratedDerivWithin_one, hϕ_iter_eq 1 hs, ← hnk1]; exact hlower_nk s hs)
        have hint_2 : (∫ s in c..1, |iteratedDerivWithin 2 ϕ (Set.Icc c 1) s|) ≤ 2 :=
          (intervalIntegral.integral_mono_on hc_lt.le
            ((hϕ_c2.continuousOn_iteratedDerivWithin le_rfl hu).abs.intervalIntegrable_of_Icc
              hc_lt.le) intervalIntegrable_const
            fun s hs ↦ by rw [hϕ_iter_eq 2 hs]; exact hupper_2 s hs).trans
            (by simp only [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [hc.1])
        have hξ_norm_le : ‖ξ‖ ≤ (d : ℝ) * 1 * |ξ k| := norm_le_dim_mul_coord ξ k fun i ↦ by
          by_cases hik : i = k
          · rw [hik, one_mul]
          · have h1 := ((div_le_iff₀ hxk_pos).mp (hgt_k i (hk_lt hik))).trans
              (mul_le_mul_of_nonneg_right ha_mem.2 hxk_pos.le)
            linarith [show 1 * |ξ k| = |ξ k| by ring]
        have hpow_le : (|freq| * (1 / 4))⁻¹ ≤ (2 * (d : ℝ)) * (1 + ‖ξ‖) ^ (-(1 : ℝ) / (N : ℝ)) := by
          have h := rpow_neg_inv_le_of_coord_ge hd le_rfl hN le_rfl hxk_pos
            (norm_nonneg ξ) (hξ_small.le.trans hξ_norm_le) hξ_norm_le hfreq_abs
          rw [Nat.cast_one, show -(1 : ℝ) / (1 : ℝ) = -1 by norm_num, Real.rpow_neg_one] at h
          linarith [show 2 * (d : ℝ) * 1 = 2 * (d : ℝ) by ring]
        have hint_nn : 0 ≤ 2 + (1 / 4)⁻¹ * ∫ s in c..1, |iteratedDerivWithin 2 ϕ (Set.Icc c 1) s| :=
          add_nonneg zero_le_two (mul_nonneg (by norm_num)
            (intervalIntegral.integral_nonneg hc_lt.le fun _ _ ↦ abs_nonneg _))
        rw [hfour_osc]
        have hfac10 : 2 + (1 / 4)⁻¹ * ∫ s in c..1, |iteratedDerivWithin 2 ϕ (Set.Icc c 1) s| ≤
            10 := by linarith
        exact hvdc1.trans ((mul_le_mul hpow_le hfac10 hint_nn (by positivity)).trans
          ((le_of_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right hL_case2 (Real.rpow_nonneg (by positivity) _))))
end StationaryPhase

/-! ### 6. Spectral-gap and Riesz-energy lower bound (Proposition 2.3) -/
section SpectralGap
private lemma volume_closedBall_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall x r)).toReal =
      r ^ d * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  rw [Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr d)]
private lemma integrableOn_norm_fourierMeasure_sq_Icc {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (A B : ℝ) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖fourierMeasure μ ξ‖ ^ 2)
      {ξ | ‖ξ‖ ∈ Set.Icc A B} volume := by
  have hsub : {ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ∈ Set.Icc A B} ⊆ Metric.closedBall 0 B :=
    fun ξ hξ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2
  refine (integrableOn_const (C := 1)
    (hs := ((measure_mono hsub).trans_lt (isCompact_closedBall 0 B).measure_lt_top).ne)).mono'
    ((continuous_fourierMeasure μ).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (n := 2) (norm_nonneg _) (norm_fourierMeasure_le_one μ ξ))
private lemma norm_gaussianSchwartz_smul_diff_le {d : ℕ} {δ δ₀ A : ℝ}
    (hδ : δ ∈ Set.Ioc (0 : ℝ) δ₀) (hδ₀ : 0 < δ₀) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ A) :
    ‖gaussianSchwartz d (δ • ξ) - gaussianSchwartz d (δ₀ • ξ)‖ ≤ 2 * Real.pi * δ₀ ^ 2 * A ^ 2 := by
  have hbound : ∀ {t : ℝ}, 0 < t → t ≤ δ₀ →
      ‖gaussianSchwartz d (t • ξ) - 1‖ ≤ Real.pi * (δ₀ ^ 2 * A ^ 2) := fun ht ht_le ↦
    (norm_gaussianSchwartz_sub_one_le _).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ ht.le ht_le 2)
        (pow_le_pow_left₀ (norm_nonneg _) hξ 2) (sq_nonneg _) (sq_nonneg _)) Real.pi_pos.le)
  have htri := norm_sub_le (gaussianSchwartz d (δ • ξ) - 1) (gaussianSchwartz d (δ₀ • ξ) - 1)
  rw [sub_sub_sub_cancel_right] at htri
  linarith [hbound hδ.1 hδ.2, hbound hδ₀ le_rfl]
private lemma integrable_riesz_fourier_weight {d : ℕ} (hd : 1 ≤ d) {σ C : ℝ}
    (hσ0 : 0 < σ) (hσd : σ < (d : ℝ)) (hC : 0 ≤ C)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ_energy : rieszEnergy σ μ ≤ ENNReal.ofReal C) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (σ - (d : ℝ))) volume ∧
    (∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (σ - (d : ℝ))) ≤
      (rieszFourierConst d σ)⁻¹ * C := by
  have hγ_pos : 0 < rieszFourierConst d σ := rieszFourierConst_pos hσ0 hσd
  have hfin : rieszEnergy σ μ < ⊤ := hμ_energy.trans_lt ENNReal.ofReal_lt_top
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  have hae_ne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d) ∂volume, ξ ≠ 0 := by
    rw [ae_iff, show {ξ : EuclideanSpace ℝ (Fin d) | ¬ ξ ≠ 0} = {0} by ext; simp]
    exact measure_singleton 0
  have hF_lt := (rieszEnergy_lt_top_iff_lintegral_fourierMeasure_lt_top μ hσ0 hσd).mp hfin
  have hae_ofReal : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (σ - (d : ℝ))) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (σ - (d : ℝ))) :=
    hae_ne0.mono fun ξ hξ ↦ by
      dsimp only; rw [← ofReal_norm (fourierMeasure μ ξ), ← ofReal_norm ξ,
        ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hξ),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hofReal_lt : (∫⁻ ξ, ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (σ - (d : ℝ)))) < ⊤ :=
    by rwa [← lintegral_congr_ae hae_ofReal]
  refine ⟨⟨(((continuous_fourierMeasure μ).measurable.norm.pow_const 2).mul
    (measurable_norm.pow_const (σ - (d : ℝ)))).aestronglyMeasurable,
    by rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]⟩, ?_⟩
  have hre_eq := toReal_rieszEnergy_eq_integral_fourierMeasure μ hσ0 hσd hfin
  have hle_C : (rieszEnergy σ μ).toReal ≤ C := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_energy
    rwa [ENNReal.toReal_ofReal hC] at this
  exact (le_inv_mul_iff₀ hγ_pos).mpr (by linarith)
private lemma pos_A_of_spectral_gap {d : ℕ} (hd : 1 ≤ d) {A B L_N : ℝ}
    (hL_ge : ((1 / 4 : ℝ) * ((8 * (d : ℝ))⁻¹) ^ d *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)⁻¹ + 1 ≤ L_N)
    (hA : 4 * L_N ^ 2 ≤ A ^ d) (hB1 : 1 ≤ B)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ_supp : μ.support ⊆ closedUnitCube d)
    (hμ_gap : (∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | ‖ξ‖ ∈ Set.Icc A B},
      ‖fourierMeasure μ ξ‖ ^ 2) ≤ (A ^ (4 * d))⁻¹) : 0 < A := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  set V₁ : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    (isCompact_closedBall 0 1).measure_lt_top.ne
  have hL_ge1 : 1 ≤ L_N := by
    linarith [show 0 ≤ ((1 / 4 : ℝ) * ((8 * (d : ℝ))⁻¹) ^ d * V₁)⁻¹ by positivity]
  have hAd_ge4 : 4 ≤ A ^ d := by nlinarith
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega : d ≠ 0)] at hAd_ge4; linarith
  by_contra hA_le; have hA_neg : A < 0 := lt_of_le_of_ne (not_lt.mp hA_le) hA_ne
  let r₀ : ℝ := (8 * (d : ℝ))⁻¹; have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_le1 : r₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ ⊆
      {ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ∈ Set.Icc A B} := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    exact ⟨by linarith [norm_nonneg ξ], hξ.trans (hr₀_le1.trans hB1)⟩
  have hfour_ge : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀,
      (1 / 4 : ℝ) ≤ ‖fourierMeasure μ ξ‖ ^ 2 := fun ξ hξ ↦ by
    have hξ_norm : ‖ξ‖ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    have hre_ge : ∀ x ∈ closedUnitCube d, (1 / 2 : ℝ) ≤ (expChar ξ x).re := fun x hx ↦ by
      have hx_norm : ‖x‖ ≤ (d : ℝ) := (norm_euclideanSpace_le_sum_abs x).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
          rw [abs_of_nonneg (hx i).1]; exact (hx i).2).trans_eq (by simp))
      have hinner : |2 * Real.pi * ⟪ξ, x⟫_ℝ| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        have hrd : r₀ * (d : ℝ) = 1 / 8 := by
          dsimp only [r₀]; field_simp [(by positivity : (d : ℝ) ≠ 0)]
        nlinarith [abs_real_inner_le_norm ξ x, Real.pi_pos, Real.pi_le_four,
          mul_le_mul hξ_norm hx_norm (norm_nonneg x) hr₀_pos.le]
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) := by
        have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ⟪ξ, x⟫_ℝ)
        have hsq : (2 * Real.pi * ⟪ξ, x⟫_ℝ) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (2 * Real.pi * ⟪ξ, x⟫_ℝ)]
        linarith
      rwa [show (expChar ξ x).re = Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ) by
        rw [expChar_def, show -(2 * (Real.pi : ℂ) * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ) =
          ((-(2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]]
    have hre_int : (1 / 2 : ℝ) ≤ (fourierMeasure μ ξ).re := by
      rw [fourierMeasure_def, complex_integral_re (integrable_expChar ξ)]
      have hc : (1 / 2 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) ∂μ := by simp
      exact hc.le.trans (integral_mono_ae (integrable_const _) (integrable_expChar ξ).re
        (Filter.Eventually.mono Measure.support_mem_ae fun x hx ↦ hre_ge x (hμ_supp hx)))
    nlinarith [hre_int.trans (Complex.re_le_norm (fourierMeasure μ ξ))]
  have hint_on := integrableOn_norm_fourierMeasure_sq_Icc μ A B
  have hint_ball : (1 / 4 : ℝ) * (r₀ ^ d * V₁) ≤
      ∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | ‖ξ‖ ∈ Set.Icc A B}, ‖fourierMeasure μ ξ‖ ^ 2 :=
    (le_of_eq (by
      rw [setIntegral_const, Measure.real, volume_closedBall_eq 0 hr₀_pos.le, smul_eq_mul,
        mul_comm])).trans ((setIntegral_mono_on (integrableOn_const
        (hs := (isCompact_closedBall 0 r₀).measure_lt_top.ne)) (hint_on.mono_set hball_sub)
        measurableSet_closedBall hfour_ge).trans (setIntegral_mono_set hint_on
          (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hball_sub)))
  have hA4d_ge : 4 * L_N ≤ A ^ (4 * d) := by
    have hpow4 : A ^ d ≤ (A ^ d) ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith) (by norm_num : 1 ≤ 4)
    linarith [show 4 * L_N ≤ A ^ d by nlinarith,
      show (A ^ d) ^ 4 = A ^ (4 * d) by rw [← pow_mul, mul_comm]]
  have hcontra : (A ^ (4 * d))⁻¹ < (1 / 4 : ℝ) * (r₀ ^ d * V₁) := by
    have hL_gt : ((1 / 4 : ℝ) * (r₀ ^ d * V₁))⁻¹ < L_N := by
      dsimp only [r₀]; rw [show (1 / 4 : ℝ) * ((8 * (d : ℝ))⁻¹ ^ d * V₁) =
        (1 / 4 : ℝ) * (8 * (d : ℝ))⁻¹ ^ d * V₁ by ring]; linarith
    exact ((inv_anti₀ (by positivity) hA4d_ge).trans_lt
      (inv_strictAnti₀ (by linarith) (by linarith))).trans
      ((inv_lt_comm₀ (by positivity) (by linarith)).mp hL_gt)
  linarith
private lemma isClosed_ball_density_goodSet {d : ℕ} (a : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | x ∈ closedUnitCube d ∧
        ∀ r ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall x r)} := by
  change IsClosed (closedUnitCube d ∩ {x : EuclideanSpace ℝ (Fin d) |
    ∀ r ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall x r)})
  refine (isClosed_closedUnitCube d).inter (isSeqClosed_iff_isClosed.mp fun x l hx hlim r hr ↦ ?_)
  have hdist_lim : Tendsto (fun n ↦ dist (x n) l) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hcont : Continuous (fun t : ℝ ↦ ENNReal.ofReal (a * (r - t) ^ d)) :=
    ENNReal.continuous_ofReal.comp
      (continuous_const.mul ((continuous_const.sub continuous_id).pow d))
  exact le_of_tendsto (by simpa only [Function.comp_def, sub_zero] using
    (hcont.tendsto 0).comp hdist_lim) ((hdist_lim.eventually (gt_mem_nhds hr.1)).mono fun n hn ↦
      (hx n (r - dist (x n) l) ⟨sub_pos.mpr hn,
        by linarith [dist_nonneg (x := x n) (y := l), hr.2]⟩).trans
        (measure_mono fun z hz ↦ by
          rw [Metric.mem_closedBall] at hz ⊢; linarith [dist_triangle z (x n) l]))
private lemma half_le_real_goodSet {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ_supp : μ.support ⊆ closedUnitCube d) :
    let V₁ : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let a : ℝ := (1 / 2 : ℝ) * (15 : ℝ)⁻¹ ^ d * V₁
    let G : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ closedUnitCube d |
      ∀ r ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall x r)}
    MeasurableSet G ∧ (1 / 2 : ℝ) ≤ μ.real G := by
  classical
  intro V₁ a G; have hG_closed : IsClosed G := isClosed_ball_density_goodSet a μ
  refine ⟨hG_closed.measurableSet, ?_⟩
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    (isCompact_closedBall 0 1).measure_lt_top.ne
  let E : Set (EuclideanSpace ℝ (Fin d)) := closedUnitCube d \ G
  have hex_r : ∀ y ∈ E, ∃ r ∈ Set.Ioc (0 : ℝ) 1,
      μ (Metric.closedBall y r) ≤ ENNReal.ofReal (a * r ^ d) := fun y hy ↦ by
    have hnot : ¬ ∀ r ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall y r) :=
      fun hall ↦ hy.2 ⟨hy.1, hall⟩
    push Not at hnot; rcases hnot with ⟨r, hr, hlt⟩; exact ⟨r, hr, hlt.le⟩
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if hy : y ∈ E then (hex_r y hy).choose else 1
  have hr_mem : ∀ y ∈ E, r y ∈ Set.Ioc (0 : ℝ) 1 := fun y hy ↦ by
    dsimp only [r]; rw [dite_eq_left hy]; exact (hex_r y hy).choose_spec.1
  have hr_meas : ∀ y ∈ E, μ (Metric.closedBall y (r y)) ≤ ENNReal.ofReal (a * (r y) ^ d) :=
    fun y hy ↦ by dsimp only [r]; rw [dite_eq_left hy]; exact (hex_r y hy).choose_spec.2
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      E id (fun y ↦ r y / 5) (1 / 5) (fun y hy ↦ by linarith [(hr_mem y hy).2]) 5 (by norm_num)
  have hu_cnt : u.Countable :=
    (hu_disj.mono fun _ ↦ Metric.ball_subset_closedBall).countable_of_isOpen
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun z hz ↦ Metric.nonempty_ball.mpr (by linarith [(hr_mem z (hu_sub hz)).1]))
  have hE_cov' : E ⊆ ⋃ z : u, Metric.closedBall z.1 (r z.1) := fun y hy ↦ by
    obtain ⟨z, hzu, hsub⟩ := hu_cov y hy
    have hsub' : Metric.closedBall y (r y / 5) ⊆ Metric.closedBall z (r z) := by
      simpa [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)] using hsub
    exact Set.mem_iUnion.mpr ⟨⟨z, hzu⟩, hsub' (Metric.mem_closedBall_self
      (div_nonneg (hr_mem y hy).1.le (by norm_num)))⟩
  have hterm_le : ∀ z : u, μ (Metric.closedBall z.1 (r z.1)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ d) *
        volume (Metric.closedBall z.1 (r z.1 / 5)) := fun ⟨z, hz⟩ ↦ by
    have hrz_nn : 0 ≤ r z / 5 := div_nonneg (hr_mem z (hu_sub hz)).1.le (by norm_num)
    have hvol_z : volume (Metric.closedBall z (r z / 5)) = ENNReal.ofReal ((r z / 5) ^ d * V₁) := by
      rw [Measure.addHaar_closedBall' volume z hrz_nn, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (pow_nonneg hrz_nn d)]
      congr 1; exact (ENNReal.ofReal_toReal (isCompact_closedBall 0 1).measure_lt_top.ne).symm
    refine (hr_meas z (hu_sub hz)).trans ?_
    rw [hvol_z, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) d))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow_eq : (15 : ℝ)⁻¹ ^ d * (r z) ^ d = (3 : ℝ)⁻¹ ^ d * (r z / 5) ^ d := by
      rw [div_eq_mul_inv (r z) 5, show (15 : ℝ)⁻¹ = (3 : ℝ)⁻¹ * (5 : ℝ)⁻¹ by norm_num,
        mul_pow, mul_pow]; ring
    dsimp only [a]; calc (1 / 2 : ℝ) * (15 : ℝ)⁻¹ ^ d * V₁ * (r z) ^ d
        = (1 / 2 : ℝ) * ((15 : ℝ)⁻¹ ^ d * (r z) ^ d) * V₁ := by ring
      _ = (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ d * ((r z / 5) ^ d * V₁) := by rw [hpow_eq]; ring
  let Q_big : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 2}
  have hunion_sub : (⋃ z : u, Metric.closedBall z.1 (r z.1 / 5)) ⊆ Q_big := fun w hw i ↦ by
    rcases Set.mem_iUnion.mp hw with ⟨⟨z, hz⟩, hmem⟩
    have h1 : ‖w - z‖ ≤ r z / 5 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    have h2 : |w i - z i| ≤ ‖w - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - z) i
    have hdiff := abs_sub_le_iff.mp (by linarith [(hr_mem z (hu_sub hz)).2] : |w i - z i| ≤ 1 / 5)
    exact ⟨by linarith [((hu_sub hz).1 i).1], by linarith [((hu_sub hz).1 i).2]⟩
  have hQ_vol : volume Q_big = ENNReal.ofReal (3 ^ d) := by
    have hpre : Q_big = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 2) := by
      ext x; simp only [Q_big, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc]; rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
      (f := fun _ : Fin d ↦ (2 : ℝ) - (-1)) (fun _ _ ↦ by norm_num)]
    simp [Finset.prod_const, show (2 : ℝ) - (-1) = 3 by norm_num]
  have : Countable u := hu_cnt.to_subtype; have hpair_u : Pairwise (fun z₁ z₂ : u ↦
      Disjoint (Metric.closedBall z₁.1 (r z₁.1 / 5)) (Metric.closedBall z₂.1 (r z₂.1 / 5))) :=
    fun z₁ z₂ hne ↦ hu_disj z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hE_le : μ E ≤ ENNReal.ofReal (1 / 2) := by
    calc μ E ≤ ∑' z : u, μ (Metric.closedBall z.1 (r z.1)) :=
          (measure_mono hE_cov').trans (measure_iUnion_le _)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ d) *
            ∑' z : u, volume (Metric.closedBall z.1 (r z.1 / 5)) :=
          (tsum_le_tsum hterm_le).trans_eq ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ d) * volume Q_big := by
          rw [← measure_iUnion hpair_u (fun _ ↦ measurableSet_closedBall)]
          exact mul_le_mul_of_nonneg_left (measure_mono hunion_sub) zero_le
      _ = ENNReal.ofReal (1 / 2) := by
          rw [hQ_vol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ three_ne_zero, one_pow, mul_one]
  have hμ_cube : μ (closedUnitCube d) = 1 := by
    have hsum := measure_add_measure_compl (μ := μ) (isClosed_closedUnitCube d).measurableSet
    rwa [measure_mono_null (Set.compl_subset_compl.mpr hμ_supp) Measure.measure_compl_support,
      add_zero, measure_univ] at hsum
  have hsum_GE : μ G + μ E = 1 := by
    rw [← hμ_cube, ← Set.union_eq_self_of_subset_left (fun _ (hx : _ ∈ G) ↦ hx.1)]
    exact measure_add_sdiff hG_closed.measurableSet.nullMeasurableSet (closedUnitCube d)
  have hsum_real : μ.real G + μ.real E = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top μ G) (measure_ne_top μ E),
      hsum_GE, ENNReal.toReal_one]
  have hE_real : μ.real E ≤ 1 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_le
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  linarith
private lemma configIntegralAt_re_ge_of_goodSet {d N J₀ j : ℕ} {a δ₀ c : ℝ}
    (hd : 1 ≤ d) (ha : 0 < a)
    {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ}
    (hΦ : IsStandardizedCurve Φ N n φ)
    (hJ₀ : ∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
      |Φ t i| ≤ 2 * (N.factorial : ℝ) * t ^ n i)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (G : Set (EuclideanSpace ℝ (Fin d))) (hG_meas : MeasurableSet G)
    (hG_half : (1 / 2 : ℝ) ≤ μ.real G) (hG_dens : ∀ x ∈ G, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (a * r ^ d) ≤ μ (Metric.closedBall x r))
    (hj : J₀ ≤ j) (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (hc : c ∈ Set.Ioc (0 : ℝ) ((δ₀ / 6) / (2 * (d : ℝ) * (2 * (N.factorial : ℝ))))) :
    (1 / 2 : ℝ) * (convConst d N a)⁻¹ * δ₀ ≤
      (configIntegralAt (gaussianSchwartz d) μ (piMeasure Φ n j c) δ₀).re := by
  let L₀ : ℝ := 2 * (d : ℝ) * (2 * (N.factorial : ℝ)); let c₀ : ℝ := a * (1 / 6 : ℝ) ^ d / 2
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hN_ge1 : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  let π := piMeasure Φ n j c; let ψ := gaussianSchwartz d
  let F_conv := measureConvFn π (measureConvFn μ (schwartzRescale ψ δ₀))
  have hψc := continuous_schwartzRescale ψ δ₀; have hψb := norm_schwartzRescale_le ψ hδ₀_pos
  have hF_int : Integrable F_conv μ := integrable_measureConvFn π μ
    (continuous_measureConvFn μ hψc hψb) (by positivity)
    (norm_measureConvFn_le μ (by positivity) hψb)
  have hind_le : ∀ x, G.indicator (fun _ ↦ c₀ * ((δ₀ / 6) / L₀)) x ≤ (F_conv x).re := fun x ↦ by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      exact re_measureConvFn_gaussianSchwartz_ge_of_lintegral μ π hδ₀_pos x
        (lintegral_gaussianSchwartz_piMeasure_ge_aux hd ha hΦ hJ₀ μ x (hG_dens x hx)
          hj hδ₀_pos hδ₀_le1 hc)
    · rw [Set.indicator_of_notMem hx]; dsimp only [F_conv]
      rw [measureConvFn_def, complex_integral_re (integrable_sub_of_continuous_of_norm_le π
        (continuous_measureConvFn μ hψc hψb) (norm_measureConvFn_le μ (by positivity) hψb) x)]
      exact integral_nonneg fun y ↦ re_measureConvFn_gaussianSchwartz_nonneg μ hδ₀_pos (x - y)
  have hM₁_le : (convConst d N a)⁻¹ * δ₀ ≤ c₀ * ((δ₀ / 6) / L₀) := by
    rw [show c₀ * ((δ₀ / 6) / L₀) = (6 * L₀ / c₀)⁻¹ * δ₀ by
      field_simp [hL₀_pos.ne', (by positivity : 0 < c₀).ne']]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _))) hδ₀_pos.le
  rw [configIntegralAt_def, complex_integral_re hF_int]
  have hF_re : Integrable (fun x ↦ (F_conv x).re) μ := Complex.reCLM.integrable_comp hF_int
  exact ((mul_assoc (1 / 2 : ℝ) _ _).le.trans ((mul_le_mul_of_nonneg_left hM₁_le
    (by norm_num)).trans (mul_le_mul_of_nonneg_right hG_half (by positivity)))).trans
    ((le_of_eq (by rw [integral_indicator_const _ hG_meas, smul_eq_mul])).trans
      (integral_mono ((integrable_const _).indicator hG_meas) hF_re hind_le))
private lemma configIntegralAt_diff_le_of_spectral_gap {d N : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N) {M₂ L_N A B C δ₀ δ : ℝ}
    (hM₂_pos : 0 < M₂) (hM₂_le : M₂ ≤ L_N) (hL_pos : 0 < L_N)
    (hA_pos : 0 < A) (hA_le_B : A ≤ B) (hC : 1 ≤ C) (hB : (L_N * A ^ (4 * d) * C) ^ (2 * N) ≤ B)
    (hδ₀_pos : 0 < δ₀) (hδ : δ ∈ Set.Ioc (0 : ℝ) δ₀)
    (hδ₀_sq : δ₀ ^ 2 * A ^ (d + 2) ≤ (A ^ (4 * d))⁻¹)
    (μ π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsFiniteMeasure π] (hπ_univ : π.real Set.univ ≤ 1)
    (hμ_energy : rieszEnergy (sigmaIndex d N) μ ≤ ENNReal.ofReal C)
    (hμ_gap : (∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | ‖ξ‖ ∈ Set.Icc A B},
      ‖fourierMeasure μ ξ‖ ^ 2) ≤ (A ^ (4 * d))⁻¹)
    (hπ_decay : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖fourierMeasure π ξ‖ ≤ M₂ * (1 + ‖ξ‖) ^ (-(1 : ℝ) / (N : ℝ))) :
    ‖configIntegralAt (gaussianSchwartz d) μ π δ -
        configIntegralAt (gaussianSchwartz d) μ π δ₀‖ ≤
      (2 * Real.pi * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal +
        2 + 2 * (rieszFourierConst d (sigmaIndex d N))⁻¹) * (A ^ (4 * d))⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos hA_le_B
  let V₁ : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let σ : ℝ := sigmaIndex d N; let γ_N : ℝ := rieszFourierConst d σ
  have hγ_pos : 0 < γ_N := rieszFourierConst_pos (sigmaIndex_pos hd hN) (sigmaIndex_lt_dim hN)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ‖fourierMeasure μ ξ‖ ^ 2 *
    ‖gaussianSchwartz d (δ • ξ) - gaussianSchwartz d (δ₀ • ξ)‖ * ‖fourierMeasure π ξ‖
  have hf_int : Integrable f volume :=
    integrable_configIntegralAt_gaussianSchwartz_diff_bound μ π hδ.1 hδ₀_pos
  have hg2 : ∀ ξ, ‖gaussianSchwartz d (δ • ξ) - gaussianSchwartz d (δ₀ • ξ)‖ ≤ 2 := fun ξ ↦
    (norm_sub_le _ _).trans ((add_le_add (norm_gaussianSchwartz_le_one _)
      (norm_gaussianSchwartz_le_one _)).trans_eq (by norm_num))
  let R₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A
  let R₂ : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ ∈ Set.Ioc A B}
  let R₃ : Set (EuclideanSpace ℝ (Fin d)) := {ξ | B < ‖ξ‖}
  have hdisj₁₂ : Disjoint R₁ R₂ := Set.disjoint_left.mpr fun ξ h1 h2 ↦
    not_lt_of_ge (by simpa [R₁, Metric.mem_closedBall, dist_zero_right] using h1) h2.1
  have hdisj₁₂_₃ : Disjoint (R₁ ∪ R₂) R₃ := Set.disjoint_left.mpr fun ξ h12 h3 ↦ h12.elim
    (fun h1 ↦ not_lt_of_ge ((by simpa [R₁, Metric.mem_closedBall, dist_zero_right] using h1 :
      ‖ξ‖ ≤ A).trans hA_le_B) h3) (fun h2 ↦ not_lt_of_ge h2.2 h3)
  have hunion : (R₁ ∪ R₂) ∪ R₃ = Set.univ := by
    ext ξ; simp only [R₁, R₂, R₃, Set.mem_union, Metric.mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_univ, iff_true]
    exact (le_or_gt ‖ξ‖ A).elim (fun h1 ↦ Or.inl (Or.inl h1)) fun h1 ↦
      (le_or_gt ‖ξ‖ B).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1, h2⟩)) Or.inr
  have hsplit_int : ∫ ξ, f ξ = (∫ ξ in R₁, f ξ) + (∫ ξ in R₂, f ξ) + (∫ ξ in R₃, f ξ) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj₁₂_₃ (isOpen_lt continuous_const continuous_norm).measurableSet
        hf_int.integrableOn hf_int.integrableOn,
      setIntegral_union hdisj₁₂ (measurableSet_Ioc.preimage continuous_norm.measurable)
        hf_int.integrableOn hf_int.integrableOn]
  have hR₁_le : ∫ ξ in R₁, f ξ ≤ 2 * Real.pi * V₁ * (A ^ (4 * d))⁻¹ := by
    refine (setIntegral_mono_on hf_int.integrableOn (integrableOn_const
      (C := 2 * Real.pi * δ₀ ^ 2 * A ^ 2)
      (hs := (isCompact_closedBall 0 A).measure_lt_top.ne)) measurableSet_closedBall
      fun ξ hξ ↦ (le_of_eq (by dsimp only [f]; ring)).trans ((mul_le_mul (mul_le_mul
        (pow_le_one₀ (n := 2) (norm_nonneg _) (norm_fourierMeasure_le_one μ ξ))
        ((norm_fourierMeasure_le π ξ).trans hπ_univ) (norm_nonneg _) zero_le_one)
        (norm_gaussianSchwartz_smul_diff_le hδ hδ₀_pos
          (by simpa [R₁, Metric.mem_closedBall, dist_zero_right] using hξ))
        (norm_nonneg _) (by positivity)).trans_eq (by ring))).trans ((le_of_eq (by
          rw [setIntegral_const, Measure.real, volume_closedBall_eq 0 hA_pos.le, smul_eq_mul,
            pow_add]; ring)).trans (mul_le_mul_of_nonneg_left hδ₀_sq (by positivity)))
  have hR₂_le : ∫ ξ in R₂, f ξ ≤ 2 * (A ^ (4 * d))⁻¹ :=
    ((setIntegral_mono_set (s := R₂) (t := {ξ | ‖ξ‖ ∈ Set.Icc A B}) hf_int.integrableOn
      (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall fun _ hξ ↦ ⟨hξ.1.le, hξ.2⟩)).trans
      (setIntegral_mono hf_int.integrableOn
        ((integrableOn_norm_fourierMeasure_sq_Icc μ A B).const_mul (2 : ℝ)) fun ξ ↦
          (le_of_eq (by dsimp only [f]; ring)).trans ((mul_le_mul_of_nonneg_left
            (mul_le_mul (hg2 ξ) ((norm_fourierMeasure_le π ξ).trans hπ_univ)
              (norm_nonneg _) zero_le_two) (sq_nonneg _)).trans_eq (by ring)))).trans (by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hμ_gap zero_le_two)
  have hR₃_le : ∫ ξ in R₃, f ξ ≤ 2 * γ_N⁻¹ * (A ^ (4 * d))⁻¹ := by
    obtain ⟨hg_int, hg_int_le⟩ := integrable_riesz_fourier_weight hd
      (sigmaIndex_pos hd hN) (sigmaIndex_lt_dim hN) (by linarith) μ hμ_energy
    let c₃ : ℝ := 2 * M₂ * B ^ (-(1 : ℝ) / (2 * (N : ℝ)))
    have hc₃_nn : 0 ≤ c₃ := mul_nonneg (by positivity) (Real.rpow_nonneg hB_pos.le _)
    have hpt3 : ∀ ξ ∈ R₃, f ξ ≤ c₃ * (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (σ - (d : ℝ))) :=
      fun ξ hξ ↦ by
        have hξ_pos : 0 < ‖ξ‖ := lt_trans hB_pos hξ
        have h2 : (1 + ‖ξ‖) ^ (-(1 : ℝ) / (N : ℝ)) ≤
            B ^ (-(1 : ℝ) / (2 * (N : ℝ))) * ‖ξ‖ ^ (σ - (d : ℝ)) :=
          ((Real.rpow_le_rpow_of_nonpos hξ_pos (by linarith)
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hN_pos.le)).trans_eq (by
              rw [← Real.rpow_add hξ_pos]
              congr 1; dsimp only [σ]; rw [sigmaIndex_def]; ring)).trans
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hB_pos hξ.le
              (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
              (Real.rpow_nonneg hξ_pos.le _))
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hg2 ξ) (sq_nonneg _))
          ((hπ_decay ξ).trans (mul_le_mul_of_nonneg_left h2 hM₂_pos.le))
          (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [c₃]; ring)
    have hc₃_bound : c₃ * (γ_N⁻¹ * C) ≤ 2 * γ_N⁻¹ * (A ^ (4 * d))⁻¹ := by
      let X : ℝ := L_N * A ^ (4 * d) * C; have hX_pos : 0 < X := by
        have : 0 < A ^ (4 * d) := pow_pos hA_pos (4 * d); dsimp only [X]; positivity
      have hB_pow : B ^ (-(1 : ℝ) / (2 * (N : ℝ))) ≤ X⁻¹ :=
        (Real.rpow_le_rpow_of_nonpos (pow_pos hX_pos (2 * N)) hB
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans_eq (by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
              show ((2 * N : ℕ) : ℝ) * (-(1 : ℝ) / (2 * (N : ℝ))) = -1 by
                push_cast; field_simp [hN_pos.ne'], Real.rpow_neg_one])
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hM₂_le zero_le_two)
        hB_pow (Real.rpow_nonneg hB_pos.le _) (by positivity)) (by positivity)).trans_eq
        (by dsimp only [X]; field_simp [hL_pos.ne', (by linarith : C ≠ 0)])
    exact ((setIntegral_mono_on hf_int.integrableOn (hg_int.const_mul c₃).integrableOn
      (isOpen_lt continuous_const continuous_norm).measurableSet hpt3).trans_eq
      (integral_const_mul c₃ _)).trans ((mul_le_mul_of_nonneg_left (setIntegral_le_integral hg_int
        (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
        hc₃_nn).trans ((mul_le_mul_of_nonneg_left hg_int_le hc₃_nn).trans hc₃_bound))
  refine (norm_configIntegralAt_gaussianSchwartz_sub_le μ π hδ.1 hδ₀_pos).trans ?_
  change ∫ ξ, f ξ ≤ _; rw [hsplit_int]
  refine (add_le_add (add_le_add hR₁_le hR₂_le) hR₃_le).trans (le_of_eq ?_)
  dsimp only [V₁, γ_N, σ]; ring
private lemma scale_shift_bounds {d : ℕ} (hd : 1 ≤ d) {M₁ K L₀ L_N A : ℝ}
    (hM₁_ge1 : 1 ≤ M₁) (hK_ge2 : 2 ≤ K) (hL₀_pos : 0 < L₀)
    (hM₁_le : M₁ ≤ L_N) (hd1_le : M₁ * (K + 1) ≤ L_N) (h6L₀_le : 6 * L₀ ≤ L_N)
    (hA_pos : 0 < A) (hA : 4 * L_N ^ 2 ≤ A ^ d) :
    let δ₀ : ℝ := if d = 1 then (A ^ 3 * Real.sqrt A)⁻¹ else (A ^ (3 * d))⁻¹
    0 < δ₀ ∧ δ₀ ≤ 1 ∧ (A ^ (6 * d))⁻¹ ∈ Set.Ioc (0 : ℝ) ((δ₀ / 6) / L₀) ∧
      δ₀ ^ 2 * A ^ (d + 2) ≤ (A ^ (4 * d))⁻¹ ∧
      (A ^ (4 * d))⁻¹ ≤ (1 / 2 : ℝ) * M₁⁻¹ * δ₀ - K * (A ^ (4 * d))⁻¹ := by
  intro δ₀; have hM₁_pos : 0 < M₁ := by linarith
  have hL_ge1 : 1 ≤ L_N := hM₁_ge1.trans hM₁_le; have hAd_ge4 : 4 ≤ A ^ d := by nlinarith
  have hA_ge1 : 1 ≤ A := by
    by_contra hlt; push Not at hlt; linarith [pow_le_one₀ (n := d) hA_pos.le hlt.le]
  have hgap_of_fac : ∀ {M_fac : ℝ}, δ₀ = M_fac * (A ^ (4 * d))⁻¹ → 2 * L_N ≤ M_fac →
      (A ^ (4 * d))⁻¹ ≤ (1 / 2 : ℝ) * M₁⁻¹ * δ₀ - K * (A ^ (4 * d))⁻¹ :=
    fun {M_fac} hδ₀_rw hM_fac ↦ by
      have hcoef : 1 ≤ (1 / 2 : ℝ) * M₁⁻¹ * M_fac - K := by
        have := mul_le_mul_of_nonneg_left (by linarith : L_N ≤ (1 / 2 : ℝ) * M_fac)
          (inv_nonneg.mpr hM₁_pos.le)
        have h3 : K + 1 ≤ M₁⁻¹ * L_N := (le_inv_mul_iff₀ hM₁_pos).mpr hd1_le
        linarith [show M₁⁻¹ * ((1 / 2 : ℝ) * M_fac) = (1 / 2 : ℝ) * M₁⁻¹ * M_fac by ring]
      exact ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hcoef
        (inv_nonneg.mpr (pow_nonneg hA_pos.le _)))).trans_eq (by rw [hδ₀_rw]; ring)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hδ₀_eq : δ₀ = (A ^ 3 * Real.sqrt A)⁻¹ := ite_eq_left rfl
    have hsqrt_ge : 2 * L_N ≤ Real.sqrt A := by
      have h1 := Real.sqrt_le_sqrt (by simpa using hA : 4 * L_N ^ 2 ≤ A)
      rwa [show 4 * L_N ^ 2 = (2 * L_N) ^ 2 by ring, Real.sqrt_sq (by linarith)] at h1
    have hsqrt_le : Real.sqrt A ≤ A :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hA_pos.le)
    refine ⟨by rw [hδ₀_eq]; exact inv_pos.mpr (mul_pos (pow_pos hA_pos 3) (by positivity)),
      by rw [hδ₀_eq]; exact inv_le_one_of_one_le₀ (by nlinarith [one_le_pow₀ hA_ge1 (n := 3)]),
      ⟨inv_pos.mpr (pow_pos hA_pos _), ?_⟩, ?_, ?_⟩
    · rw [hδ₀_eq, div_div, div_eq_mul_inv, ← mul_inv]; refine inv_anti₀ (by positivity) ?_
      have hA1 : 6 * L₀ ≤ A := by nlinarith [show A ^ 1 = A from pow_one A]
      have h6L₀_le' : 6 * L₀ ≤ A ^ 2 := by nlinarith
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul h6L₀_le' hsqrt_le
        (Real.sqrt_nonneg A) (by positivity)) (pow_nonneg hA_pos.le 3)).trans_eq (by ring))
    · rw [hδ₀_eq, inv_pow, mul_pow, Real.sq_sqrt hA_pos.le]
      exact le_of_eq (by field_simp [hA_pos.ne']; ring)
    · refine hgap_of_fac (M_fac := Real.sqrt A) ?_ hsqrt_ge
      rw [hδ₀_eq, show A ^ (4 * 1) = A ^ 3 * (Real.sqrt A * Real.sqrt A) by
        rw [Real.mul_self_sqrt hA_pos.le]; ring, mul_inv, mul_inv]
      field_simp [hA_pos.ne', (Real.sqrt_pos.mpr hA_pos).ne']
  · have hδ₀_eq : δ₀ = (A ^ (3 * d))⁻¹ := ite_eq_right (by omega : d ≠ 1)
    refine ⟨by rw [hδ₀_eq]; exact inv_pos.mpr (pow_pos hA_pos (3 * d)),
      by rw [hδ₀_eq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hA_ge1),
      ⟨inv_pos.mpr (pow_pos hA_pos _), ?_⟩, ?_, ?_⟩
    · rw [hδ₀_eq, div_div, div_eq_mul_inv, ← mul_inv]; refine inv_anti₀ (by positivity) ?_
      have h6L₀_le' : 6 * L₀ ≤ A ^ (3 * d) :=
        (by nlinarith : 6 * L₀ ≤ A ^ d).trans (pow_le_pow_right₀ hA_ge1 (by omega : d ≤ 3 * d))
      exact (mul_le_mul_of_nonneg_left h6L₀_le' (by positivity)).trans_eq
        (by rw [← pow_add, show 3 * d + 3 * d = 6 * d by ring])
    · rw [hδ₀_eq, inv_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA_ge1 (by omega : d + 2 ≤ 2 * d))
        (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by
          rw [← pow_mul, show 3 * d * 2 = 4 * d + 2 * d by ring, pow_add, mul_inv]
          field_simp [pow_ne_zero (4 * d) hA_pos.ne', pow_ne_zero (2 * d) hA_pos.ne'])
    · refine hgap_of_fac (M_fac := A ^ d) ?_ (by nlinarith)
      rw [hδ₀_eq, show 4 * d = d + 3 * d by ring, pow_add, mul_inv]
      field_simp [pow_ne_zero d hA_pos.ne', pow_ne_zero (3 * d) hA_pos.ne']
/-- Spectral-gap and Riesz-energy lower bound for the normalized Gaussian configuration integral
along `piMeasure Φ n j ((A ^ (6 * d))⁻¹)`. -/
theorem spectral_gap_configIntegral_lower_bound {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    ∃ L_N : ℝ, 1 ≤ L_N ∧
      ∀ {Φ : ℝ → EuclideanSpace ℝ (Fin d)} {n : Fin d → ℕ} {φ : Fin d → ℝ → ℝ},
        IsStandardizedCurve Φ N n φ →
        ∃ J : ℕ,
          (∀ j ≥ J, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
            rescaleStandardCurve Φ n ((2 : ℝ)⁻¹ ^ j) s ≠ 0) ∧
          ∀ {A B C : ℝ},
            4 * L_N ^ 2 ≤ A ^ d →
            (L_N * A ^ (4 * d) * C) ^ (2 * N) ≤ B →
            1 ≤ C →
            ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
              μ.support ⊆ closedUnitCube d →
              rieszEnergy (sigmaIndex d N) μ ≤ ENNReal.ofReal C →
              (∫ ξ : EuclideanSpace ℝ (Fin d) in {ξ | ‖ξ‖ ∈ Set.Icc A B},
                ‖fourierMeasure μ ξ‖ ^ 2) ≤ (A ^ (4 * d))⁻¹ →
              ∀ {j : ℕ}, J ≤ j →
                ENNReal.ofReal ((A ^ (4 * d))⁻¹) ≤
                  configIntegral (gaussianSchwartz d) μ
                    (piMeasure Φ n j ((A ^ (6 * d))⁻¹)) := by
  have hN : 1 ≤ N := hd.trans hdN
  let V₁ : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    (isCompact_closedBall 0 1).measure_lt_top.ne
  let a : ℝ := (1 / 2 : ℝ) * (15 : ℝ)⁻¹ ^ d * V₁; let M₁ : ℝ := convConst d N a
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  obtain ⟨M₂, hM₂_ge1, hM₂_four⟩ := norm_fourierMeasure_piMeasure_le hd hN
  let σ : ℝ := sigmaIndex d N; have hγ_pos : 0 < rieszFourierConst d σ :=
    rieszFourierConst_pos (sigmaIndex_pos hd hN) (sigmaIndex_lt_dim hN)
  let K : ℝ := 2 * Real.pi * V₁ + 2 + 2 * (rieszFourierConst d σ)⁻¹
  have hK_ge2 : 2 ≤ K := by dsimp only [K]; have := inv_pos.mpr hγ_pos; nlinarith [Real.pi_pos]
  let L₀ : ℝ := 2 * (d : ℝ) * (2 * (N.factorial : ℝ))
  have hL₀_pos : 0 < L₀ := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have : (1 : ℝ) ≤ (N.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos N)
    dsimp only [L₀]; positivity
  let C_neg : ℝ := ((1 / 4 : ℝ) * ((8 * (d : ℝ))⁻¹) ^ d * V₁)⁻¹ + 1
  let L_N : ℝ := max (max M₁ M₂) (max (M₁ * (K + 1)) (max (6 * L₀) C_neg))
  have hL_ge1 : 1 ≤ L_N := hM₁_ge1.trans (by simp [L_N])
  refine ⟨L_N, hL_ge1, fun {Φ n φ} hΦ ↦ ?_⟩
  obtain ⟨J₀, hJ₀_lt, _, hJ₀_ne⟩ := exists_scale_threshold_isStandardizedCurve hΦ
  obtain ⟨J₂, _, hJ₂_decay⟩ := hM₂_four hΦ
  have hJ₀_le : ∀ i : Fin d, ∀ t ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹ ^ J₀),
      |Φ t i| ≤ 2 * (N.factorial : ℝ) * t ^ n i := fun i t ht ↦ by
    simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using hJ₀_lt i t ht 0 (hΦ.one_le_exp i)
  refine ⟨max J₀ J₂, fun j hj s hs ↦ hJ₀_ne j ((le_max_left J₀ J₂).trans hj) s hs,
    fun {A B C} hA hB hC μ hprob hμ_supp hμ_energy hμ_gap {j} hj ↦ ?_⟩
  have hAd_ge4 : 4 ≤ A ^ d := by nlinarith [hL_ge1]
  have hA4d_ge1 : 1 ≤ A ^ (4 * d) := by
    have := pow_le_pow_right₀ (by linarith : 1 ≤ A ^ d) (by norm_num : 1 ≤ 4)
    rw [pow_one, ← pow_mul, mul_comm] at this; linarith
  have hL_nn : 0 ≤ L_N := zero_le_one.trans hL_ge1
  have hA4d_nn : 0 ≤ A ^ (4 * d) := zero_le_one.trans hA4d_ge1
  have hbase1 : 1 ≤ L_N * A ^ (4 * d) * C := (le_of_eq (by ring)).trans (mul_le_mul
    (mul_le_mul hL_ge1 hA4d_ge1 zero_le_one hL_nn) hC zero_le_one (mul_nonneg hL_nn hA4d_nn))
  have hB_ge1 : 1 ≤ B :=
    le_trans (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hbase1 (2 * N)) hB
  have hA_pos : 0 < A := pos_A_of_spectral_gap hd (by change C_neg ≤ L_N; simp [L_N]) hA hB_ge1 μ
    hμ_supp hμ_gap
  have hA_ge1 : 1 ≤ A := by
    by_contra hlt; push Not at hlt; linarith [pow_le_one₀ (n := d) hA_pos.le hlt.le]
  have hA_le_B : A ≤ B := ((le_of_eq (by ring)).trans (mul_le_mul (mul_le_mul hL_ge1
    (by simpa only [pow_one] using pow_le_pow_right₀ hA_ge1 (by omega : 1 ≤ 4 * d)) hA_pos.le hL_nn)
    hC zero_le_one (mul_nonneg hL_nn hA4d_nn))).trans (le_trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hbase1 (by omega : 1 ≤ 2 * N)) hB)
  obtain ⟨hδ₀_pos, hδ₀_le1, hc_aux, hδ₀_sq, hgap⟩ := scale_shift_bounds hd hM₁_ge1 hK_ge2 hL₀_pos
    (by simp [L_N]) (by simp [L_N]) (by simp [L_N]) hA_pos hA
  set δ₀ : ℝ := if d = 1 then (A ^ 3 * Real.sqrt A)⁻¹ else (A ^ (3 * d))⁻¹
  set c : ℝ := (A ^ (6 * d))⁻¹; have hc_mem : c ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (pow_pos hA_pos (6 * d)), inv_le_one_of_one_le₀ (one_le_pow₀ hA_ge1)⟩
  set π := piMeasure Φ n j c; have hgood := half_le_real_goodSet μ hμ_supp
  have hI₁ : (1 / 2 : ℝ) * M₁⁻¹ * δ₀ ≤ (configIntegralAt (gaussianSchwartz d) μ π δ₀).re :=
    configIntegralAt_re_ge_of_goodSet hd (by dsimp only [a]; positivity) hΦ hJ₀_le μ _ hgood.1
      hgood.2 (fun _ hx ↦ hx.2) ((le_max_left J₀ J₂).trans hj) hδ₀_pos hδ₀_le1 hc_aux
  refine ofReal_le_configIntegral_of_eventually hδ₀_pos fun δ hδ_pos hδ_le ↦ ?_
  have hI₂ := configIntegralAt_diff_le_of_spectral_gap hd hN (by linarith) (by simp [L_N])
    (by linarith) hA_pos hA_le_B hC hB hδ₀_pos ⟨hδ_pos, hδ_le⟩ hδ₀_sq μ π
    (piMeasure_real_univ_le_one Φ n j hc_mem.1.le) hμ_energy hμ_gap
    (hJ₂_decay ((le_max_right J₀ J₂).trans hj) hc_mem)
  have h1 := norm_add_le
    (configIntegralAt (gaussianSchwartz d) μ π δ₀ - configIntegralAt (gaussianSchwartz d) μ π δ)
    (configIntegralAt (gaussianSchwartz d) μ π δ)
  rw [sub_add_cancel, norm_sub_rev] at h1
  have hre_le := Complex.re_le_norm (configIntegralAt (gaussianSchwartz d) μ π δ₀)
  change (A ^ (4 * d))⁻¹ ≤ (1 / 2 : ℝ) * M₁⁻¹ * δ₀ - K * (A ^ (4 * d))⁻¹ at hgap
  change ‖configIntegralAt (gaussianSchwartz d) μ π δ -
    configIntegralAt (gaussianSchwartz d) μ π δ₀‖ ≤ K * (A ^ (4 * d))⁻¹ at hI₂
  linarith
end SpectralGap

/-! ### 7. Concrete `[Nontrivial]` witnesses -/
section Witnesses
/-- Concrete Riesz exponent calculation `sigmaIndex 2 2 = 7 / 4` in `EuclideanSpace ℝ (Fin 2)`
for curve type `N = 2`. -/
theorem sigmaIndex_two_two_eq : sigmaIndex 2 2 = 7 / 4 := by rw [sigmaIndex_def]; norm_num
/-- Concrete coordinate ratio splitting witness in `ℝ²` (`Fin 2`) and sharpness showing that the
upper bound `a ^ (-d)` for `i ≤ k` cannot be tightened to `1` in general. -/
theorem exists_ratio_splitting_index_two_witness :
    (∃ k : Fin 2, ![(1 : ℝ), 4] k ≠ 0 ∧
      (∀ i ≤ k, ![(1 : ℝ), 4] i / ![(1 : ℝ), 4] k ≤ (1 / 2 : ℝ) ^ (-(2 : ℤ))) ∧
      (∀ i > k, ![(1 : ℝ), 4] i / ![(1 : ℝ), 4] k ≤ (1 / 2 : ℝ))) ∧
    ¬ ∃ k : Fin 2, ![(1 : ℝ), 4 / 5] k ≠ 0 ∧
      (∀ i ≤ k, ![(1 : ℝ), 4 / 5] i / ![(1 : ℝ), 4 / 5] k ≤ 1) ∧
      (∀ i > k, ![(1 : ℝ), 4 / 5] i / ![(1 : ℝ), 4 / 5] k ≤ (3 / 4 : ℝ)) := by
  refine ⟨exists_ratio_splitting_index (by norm_num) ⟨by norm_num, by norm_num⟩ ![(1 : ℝ), 4]
    (fun i ↦ by fin_cases i <;> norm_num) ⟨1, by norm_num⟩, fun ⟨k, _, hle, hgt⟩ ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · have h1 := hgt 1 (Fin.zero_lt_one); simp only [Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1; norm_num at h1
  · have h0 := hle 0 (Fin.zero_le 1); simp only [Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0; norm_num at h0
/-- Quantitative small-ball mass lower bound for `piMeasure` on the concrete standardized curve
`t ↦ (t, t^2 + t^3)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem piMeasure_quadCubicWitness_ball_le :
    ∃ J₀ : ℕ, ∀ j ≥ J₀, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc (0 : ℝ) (r / 16),
      ENNReal.ofReal (r / 16) ≤
        piMeasure (fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2 + t ^ 3] : EuclideanSpace ℝ (Fin 2)))
          ![1, 2] j c (Metric.closedBall 0 r) := by
  obtain ⟨J₀, hJ₀_lt, _, _⟩ :=
    exists_scale_threshold_isStandardizedCurve isStandardizedCurve_quadCubicWitness
  refine ⟨J₀, fun j hj r hr c hc ↦ piMeasure_ball_lower_bound isStandardizedCurve_quadCubicWitness
    (fun i t ht ↦ ?_) (by norm_num) (by norm_num) hj hr hc⟩
  simpa only [iteratedDerivWithin_zero, Nat.sub_zero] using
    hJ₀_lt i t ht 0 (isStandardizedCurve_quadCubicWitness.one_le_exp i)
/-- Every point in the support of `piMeasure` on `t ↦ (t, t^2 + t^3)` at scale `j ≥ J₀` with
`0 < c` is nonzero in `EuclideanSpace ℝ (Fin 2)`. -/
theorem support_piMeasure_quadCubicWitness_ne_zero :
    ∃ J₀ : ℕ, ∀ j ≥ J₀, ∀ {c : ℝ}, 0 < c → ∀ x ∈ (piMeasure
      (fun t : ℝ ↦ (WithLp.toLp 2 ![t, t ^ 2 + t ^ 3] : EuclideanSpace ℝ (Fin 2)))
        ![1, 2] j c).support, x ≠ 0 := by
  obtain ⟨J₀, _, _, hJ₀_ne⟩ :=
    exists_scale_threshold_isStandardizedCurve isStandardizedCurve_quadCubicWitness
  refine ⟨J₀, fun j hj {c} hc0 x hx ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_mem_Icc_rescaleStandardCurve_eq_of_mem_support_piMeasure
    isStandardizedCurve_quadCubicWitness.isSmoothCurveOn.continuousOn ![1, 2] j hc0.le hx
  exact hJ₀_ne j hj s ⟨hc0.trans_le hs.1, hs.2⟩
end Witnesses
end Papers.arxiv_2304_02882
