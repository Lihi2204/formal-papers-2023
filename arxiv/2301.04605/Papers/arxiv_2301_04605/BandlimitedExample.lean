module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Tomer Galanti, Shai Dekel,
   "Exploring the Approximation Capabilities of Multiplicative Neural Networks for Smooth
   Functions", arXiv:2301.04605 (v1), https://arxiv.org/abs/2301.04605v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2301_04605.Defs

import PaperLib.Analysis.Fourier.BandLimited
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Shannon–Nyquist Sampling and Unit-Cube Geometry

This module formalizes Appendix A, Example 1 and Figure 1 of `arXiv:2301.04605v1` under standard
Lean axioms:

* The normalized cardinal sine `normSinc` and its $d$-dimensional tensor-product shifts
  `tensorSinc` and `tensorSincShift` on `EuclideanSpace ℝ (Fin d)`.
* Exact Fourier transform representation and $L^2(\mathbb{R}^d)$ orthonormality of the integer
  lattice shifts `tensorSincShift d k` ($k \in \mathbb{Z}^d$).
* The multivariate Whittaker–Shannon–Nyquist sampling expansion in both $L^2(\mathbb{R}^d)$ and
  pointwise everywhere for $\pi$-bandlimited functions $f \in L^2(\mathbb{R}^d)$ with
  $\mathrm{supp}(\mathcal{F}f) \subseteq [-\pi, \pi]^d$.
* The unit-cube center-to-vertex distance $\sqrt{d}/2$ on $[0, 1]^d$ and explicit Figure 1 checks
  for $d = 1, 2, 3$.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2301.04605v1`):
  * Appendix A, Example 1 (, lines 582–593): `normSinc`, `intLatticePt`,
    `tensorSinc`, `tensorSincShift`, `memLp_tensorSincShift`, `orthonormal_tensorSincShift`,
    `bandlimitedContinuousRep`, `inner_toLp_tensorSincShift_eq`,
    `shannon_nyquist_hasSum_pointwise`, `shannon_nyquist_hasSum_L2`,
    `norm_sub_unitCubeCenter_of_vertex`.
  * Appendix A, Figure 1 (, lines 595–644): `unitCubeCenter`,
    `IsUnitCubeVertex`, `norm_sub_unitCubeCenter_dim_one`, `norm_sub_unitCubeCenter_dim_two`,
    `norm_sub_unitCubeCenter_dim_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04605

open MeasureTheory Real Set Filter Complex
open scoped ENNReal InnerProductSpace

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕃ℝ[" d ", " p "]" => Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d)))
local notation "𝕃ℂ[" d "]" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### 1. Normalized cardinal sine, tensor-product sinc shifts, and Fourier spectrum -/

/-- Normalized cardinal sine $\mathrm{sinc}(t) = \frac{\sin(\pi t)}{\pi t}$
(with value `1` at `0`). -/
noncomputable def normSinc (t : ℝ) : ℝ := Real.sinc (Real.pi * t)

theorem normSinc_def (t : ℝ) : normSinc t = Real.sinc (Real.pi * t) := by rfl

@[simp, grind =] theorem normSinc_zero : normSinc 0 = 1 := by simp [normSinc_def]

theorem normSinc_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    normSinc t = Real.sin (Real.pi * t) / (Real.pi * t) := by
  rw [normSinc_def, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]

@[simp, grind =] theorem normSinc_neg (t : ℝ) : normSinc (-t) = normSinc t := by
  rw [normSinc_def, normSinc_def, mul_neg, Real.sinc_neg]

@[simp, grind =] theorem normSinc_int (k : ℤ) : normSinc (k : ℝ) = if k = 0 then 1 else 0 := by
  rw [normSinc_def]
  split_ifs with hk
  · simp [hk]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)),
      mul_comm, Real.sin_int_mul_pi, zero_div]

theorem continuous_normSinc : Continuous normSinc := by
  rw [show normSinc = fun t ↦ Real.sinc (Real.pi * t) from funext normSinc_def]
  exact Real.continuous_sinc.comp (continuous_const.mul continuous_id)

theorem abs_normSinc_le_one (t : ℝ) : |normSinc t| ≤ 1 := by
  rw [normSinc_def]; exact Real.abs_sinc_le_one _

/-- Integer lattice point $k \in \mathbb{Z}^d$ embedded in $\mathbb{R}^d$. -/
noncomputable def intLatticePt (d : ℕ) (k : Fin d → ℤ) : 𝔼[d] :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ (k i : ℝ)

theorem intLatticePt_def (d : ℕ) (k : Fin d → ℤ) :
    intLatticePt d k = (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ (k i : ℝ) := by rfl

@[simp, grind =] theorem intLatticePt_apply (d : ℕ) (k : Fin d → ℤ) (i : Fin d) :
    intLatticePt d k i = (k i : ℝ) := by
  rw [intLatticePt_def]; rfl

/-- Tensor-product normalized sinc $\phi(x) = \prod_{j=1}^d \mathrm{sinc}(x_j)$
on $\mathbb{R}^d$. -/
noncomputable def tensorSinc (d : ℕ) (x : 𝔼[d]) : ℝ := ∏ i : Fin d, normSinc (x i)

theorem tensorSinc_def (d : ℕ) (x : 𝔼[d]) :
    tensorSinc d x = ∏ i : Fin d, normSinc (x i) := by rfl

@[simp, grind =] theorem tensorSinc_zero (d : ℕ) : tensorSinc d 0 = 1 := by
  simp [tensorSinc_def]

theorem tensorSinc_intLatticePt (d : ℕ) (k : Fin d → ℤ) :
    tensorSinc d (intLatticePt d k) = if k = 0 then 1 else 0 := by
  rw [tensorSinc_def]
  simp only [intLatticePt_apply, normSinc_int]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ (hi h).elim)

theorem continuous_tensorSinc (d : ℕ) : Continuous (tensorSinc d) := by
  rw [show tensorSinc d = fun x ↦ ∏ i : Fin d, normSinc (x i) from funext (tensorSinc_def d)]
  have := continuous_normSinc
  fun_prop

theorem abs_tensorSinc_le_one (d : ℕ) (x : 𝔼[d]) : |tensorSinc d x| ≤ 1 := by
  rw [tensorSinc_def, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_normSinc_le_one _

/-- Lattice-shifted sinc basis function $\phi_k(x) = \phi(x - k)$ on $\mathbb{R}^d$. -/
noncomputable def tensorSincShift (d : ℕ) (k : Fin d → ℤ) (x : 𝔼[d]) : ℝ :=
  tensorSinc d (x - intLatticePt d k)

theorem tensorSincShift_def (d : ℕ) (k : Fin d → ℤ) (x : 𝔼[d]) :
    tensorSincShift d k x = tensorSinc d (x - intLatticePt d k) := by rfl

theorem tensorSincShift_intLatticePt (d : ℕ) (k m : Fin d → ℤ) :
    tensorSincShift d k (intLatticePt d m) = if m = k then 1 else 0 := by
  rw [tensorSincShift_def, tensorSinc_def]
  have hsub : ∀ i : Fin d, (intLatticePt d m - intLatticePt d k) i = ((m i - k i : ℤ) : ℝ) := by
    intro i; simp
  simp_rw [hsub, normSinc_int]
  split_ifs with hmk
  · simp [hmk]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hmk
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun h ↦ (hi (sub_eq_zero.mp h)).elim)

theorem continuous_tensorSincShift (d : ℕ) (k : Fin d → ℤ) : Continuous (tensorSincShift d k) := by
  rw [show tensorSincShift d k = fun x ↦ tensorSinc d (x - intLatticePt d k) from
    funext (tensorSincShift_def d k)]
  exact (continuous_tensorSinc d).comp (continuous_id.sub continuous_const)

theorem abs_tensorSincShift_le_one (d : ℕ) (k : Fin d → ℤ) (x : 𝔼[d]) :
    |tensorSincShift d k x| ≤ 1 := by
  rw [tensorSincShift_def]; exact abs_tensorSinc_le_one d _

/-- 1D Fourier integral of the indicator of $[-\pi, \pi]$. -/
theorem integral_Icc_pi_exp_mul_I (x : ℝ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      ((2 * Real.pi * normSinc x : ℝ) : ℂ) := by
  have hinv := bochnerFourierInv_indicator_Icc Real.pi_pos.le x
  rw [bochnerFourierInv_apply, Module.finrank_self ℝ] at hinv
  have hint_eq : (∫ t : ℝ, Complex.exp ((⟪t, x⟫_ℝ : ℂ) * Complex.I) •
        (Set.Icc (-Real.pi) Real.pi).indicator (fun _ ↦ (1 : ℂ)) t) =
      ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc (-Real.pi) Real.pi
    · simp [ht, RCLike.inner_apply, mul_comm]
    · simp [ht]
  rw [hint_eq, Nat.cast_one, Complex.real_smul] at hinv
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmul := congrArg (((((2 * Real.pi) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) * ·) hinv
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpi,
    show (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one,
    one_mul] at hmul
  rw [hmul, ← Complex.ofReal_mul, normSinc_def]
  congr 1
  have hsqrt : (2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (2 / Real.pi) = 2 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hpi.le,
      show 2 * Real.pi * (2 / Real.pi) = (2 : ℝ) ^ 2 by field_simp [Real.pi_ne_zero],
      Real.sqrt_sq zero_le_two]
  calc (2 * Real.pi) ^ ((1 : ℝ) / 2) * (Real.sqrt (2 / Real.pi) * Real.pi * Real.sinc (Real.pi * x))
      = ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (2 / Real.pi)) * Real.pi *
          Real.sinc (Real.pi * x) := by ring
    _ = 2 * Real.pi * Real.sinc (Real.pi * x) := by rw [hsqrt]

/-- Multivariate Fourier integral over $[-\pi, \pi]^d$:
$\int_{[-\pi, \pi]^d} e^{i\langle \omega, y \rangle}\,\mathrm{d}\omega = (2\pi)^d \phi(y)$. -/
theorem integral_freqCube_pi_exp_mul_I (d : ℕ) (y : 𝔼[d]) :
    ∫ ω in freqCube d Real.pi, Complex.exp ((⟪ω, y⟫_ℝ : ℂ) * Complex.I) =
      (((2 * Real.pi) ^ d * tensorSinc d y : ℝ) : ℂ) := by
  let e : 𝔼[d] ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let cubePi : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi
  have hpre : freqCube d Real.pi = e ⁻¹' cubePi := by
    ext ω
    simp only [freqCube_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, cubePi]
    rfl
  rw [← integral_indicator (measurableSet_freqCube d Real.pi), hpre]
  have hcomp : ∫ ω : 𝔼[d], (e ⁻¹' cubePi).indicator
        (fun ω ↦ Complex.exp ((⟪ω, y⟫_ℝ : ℂ) * Complex.I)) ω =
      ∫ t : Fin d → ℝ, cubePi.indicator
        (fun t ↦ Complex.exp ((∑ i : Fin d, (t i : ℂ) * (y i : ℂ)) * Complex.I)) t := by
    rw [← he.symm.integral_comp']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have he_apply : e (e.symm t) = t := e.apply_symm_apply t
    by_cases ht : t ∈ cubePi
    · have hmem : e.symm t ∈ e ⁻¹' cubePi := by simpa [Set.mem_preimage, he_apply] using ht
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem ht]
      congr 2
      have hinner : ⟪e.symm t, y⟫_ℝ = ∑ i : Fin d, t i * y i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (e.symm t) i = t i := congrFun he_apply i
        rw [RCLike.inner_apply, conj_trivial, hi, mul_comm]
      rw [hinner]; push_cast; rfl
    · have hnmem : e.symm t ∉ e ⁻¹' cubePi := by simpa [Set.mem_preimage, he_apply] using ht
      simp [hnmem, ht]
  rw [hcomp, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  have hrest : (volume : Measure (Fin d → ℝ)).restrict cubePi =
      MeasureTheory.Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (-Real.pi) Real.pi) :=
    MeasureTheory.Measure.restrict_pi_pi (fun _ ↦ volume) (fun _ ↦ Set.Icc (-Real.pi) Real.pi)
  have hprod_fn : (fun t : Fin d → ℝ ↦
        Complex.exp ((∑ i : Fin d, (t i : ℂ) * (y i : ℂ)) * Complex.I)) =
      fun t : Fin d → ℝ ↦ ∏ i : Fin d, Complex.exp ((t i : ℂ) * (y i : ℂ) * Complex.I) := by
    ext t; rw [Finset.sum_mul, Complex.exp_sum]
  rw [hrest, hprod_fn]
  have hprod_int : (∫ t : (i : Fin d) → ℝ,
        ∏ i : Fin d, Complex.exp ((t i : ℂ) * (y i : ℂ) * Complex.I)
        ∂MeasureTheory.Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Icc (-Real.pi) Real.pi)) =
      ∏ i : Fin d, ∫ s in Set.Icc (-Real.pi) Real.pi,
        Complex.exp ((s : ℂ) * (y i : ℂ) * Complex.I) :=
    MeasureTheory.integral_fin_nat_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (fun i s ↦ Complex.exp ((s : ℂ) * (y i : ℂ) * Complex.I))
  rw [hprod_int]
  simp_rw [integral_Icc_pi_exp_mul_I]
  rw [Finset.prod_congr rfl (fun i _ ↦ Complex.ofReal_mul (2 * Real.pi) (normSinc (y i))),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Complex.ofReal_prod,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, tensorSinc_def]

/-- Shifted multivariate Fourier integral over $[-\pi, \pi]^d$:
$\int_{[-\pi, \pi]^d} e^{i\langle \omega, x - k \rangle}\,\mathrm{d}\omega = (2\pi)^d \phi_k(x)$. -/
theorem integral_freqCube_pi_exp_inner_sub (d : ℕ) (k : Fin d → ℤ) (x : 𝔼[d]) :
    ∫ ω in freqCube d Real.pi, Complex.exp ((⟪ω, x - intLatticePt d k⟫_ℝ : ℂ) * Complex.I) =
      (((2 * Real.pi) ^ d * tensorSincShift d k x : ℝ) : ℂ) := by
  rw [tensorSincShift_def]
  exact integral_freqCube_pi_exp_mul_I d (x - intLatticePt d k)

private noncomputable def phiHat (d : ℕ) (k : Fin d → ℤ) (ω : 𝔼[d]) : ℂ :=
  (freqCube d Real.pi).indicator
    (fun ω ↦ Complex.exp (-(⟪intLatticePt d k, ω⟫_ℝ : ℂ) * Complex.I)) ω

private lemma phiHat_integrable_and_memLp (d : ℕ) (k : Fin d → ℤ) :
    Integrable (phiHat d k) volume ∧ MemLp (phiHat d k) 2 volume := by
  have hintOn : IntegrableOn
      (fun ω : 𝔼[d] ↦ Complex.exp (-(⟪intLatticePt d k, ω⟫_ℝ : ℂ) * Complex.I))
      (freqCube d Real.pi) volume :=
    (by fun_prop : Continuous fun ω : 𝔼[d] ↦
      Complex.exp (-(⟪intLatticePt d k, ω⟫_ℝ : ℂ) * Complex.I)).continuousOn.integrableOn_compact
      (isCompact_freqCube d Real.pi)
  have hint : Integrable (phiHat d k) volume :=
    (integrable_indicator_iff (measurableSet_freqCube d Real.pi)).mpr hintOn
  have h1 : Integrable ((freqCube d Real.pi).indicator (fun _ : 𝔼[d] ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := (volume_freqCube_lt_top d Real.pi).ne)).integrable_indicator
      (measurableSet_freqCube d Real.pi)
  have hsq : Integrable (fun ω ↦ ‖phiHat d k ω‖ ^ 2) volume := by
    refine h1.congr (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ freqCube d Real.pi
    · have hnorm : ‖Complex.exp (-(⟪intLatticePt d k, ω⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
      simp only [phiHat, Set.indicator_of_mem hω, hnorm, one_pow]
    · simp [phiHat, hω]
  exact ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr hsq⟩

private lemma bochnerInv_phiHat_ae_eq (d : ℕ) (k : Fin d → ℤ) :
    (⇑(((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm
          ((phiHat_integrable_and_memLp d k).2.toLp (phiHat d k))) : 𝔼[d] → ℂ) =ᵐ[volume]
      fun x ↦ (tensorSincShift d k x : ℂ) := by
  obtain ⟨hphi_int, hphi₂⟩ := phiHat_integrable_and_memLp d k
  have hpi : 0 < 2 * Real.pi := by positivity
  filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ)
      ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm (hphi₂.toLp (phiHat d k))),
    hphi_int.coeFn_bochnerPlancherelEquiv_symm_toLp hphi₂] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, bochnerFourierInv_apply, finrank_euclideanSpace_fin,
    smul_smul, ← Real.rpow_add hpi, show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
  have hint_eq : (∫ ω : 𝔼[d], Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) • phiHat d k ω) =
      ∫ ω in freqCube d Real.pi,
        Complex.exp ((⟪ω, x - intLatticePt d k⟫_ℝ : ℂ) * Complex.I) := by
    rw [← integral_indicator (measurableSet_freqCube d Real.pi)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ freqCube d Real.pi
    · simp only [phiHat, Set.indicator_of_mem hω, smul_eq_mul, ← Complex.exp_add]
      congr 1
      rw [inner_sub_right]
      have hcomm : ⟪intLatticePt d k, ω⟫_ℝ = ⟪ω, intLatticePt d k⟫_ℝ :=
        real_inner_comm _ _
      rw [hcomm]
      push_cast; ring
    · simp [phiHat, hω]
  rw [hint_eq, integral_freqCube_pi_exp_inner_sub, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast (2 * Real.pi) d, ← mul_assoc, ← Real.rpow_add hpi,
    show -(d : ℝ) + (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul]

/-- Every lattice-shifted tensor sinc function belongs to $L^2(\mathbb{R}^d)$. -/
theorem memLp_tensorSincShift (d : ℕ) (k : Fin d → ℤ) :
    MemLp (tensorSincShift d k) 2 volume := by
  have hre : MemLp (fun x ↦ ((⇑(((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
      (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm
        ((phiHat_integrable_and_memLp d k).2.toLp (phiHat d k))) : 𝔼[d] → ℂ) x).re) 2 volume :=
    Complex.reCLM.comp_memLp' (Lp.memLp _)
  exact hre.ae_eq ((bochnerInv_phiHat_ae_eq d k).mono fun _ hx ↦ by rw [hx]; rfl)

/-- Unnormalized angular Fourier transform of $\phi_k(x) = \phi(x - k)$ is
$1_{[-\pi, \pi]^d}(\omega) e^{-i \langle k, \omega \rangle}$ almost everywhere. -/
theorem angularFourier_tensorSincShift (d : ℕ) (k : Fin d → ℤ) :
    angularFourier (tensorSincShift d k) =ᵐ[volume]
      (freqCube d Real.pi).indicator
        (fun ω ↦ Complex.exp (-(⟪intLatticePt d k, ω⟫_ℝ : ℂ) * Complex.I)) := by
  have hmem := memLp_tensorSincShift d k
  obtain ⟨-, hphi₂⟩ := phiHat_integrable_and_memLp d k
  let F : 𝕃ℂ[d] := hphi₂.toLp (phiHat d k)
  let uC : 𝕃ℂ[d] :=
    ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) • (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm F
  have hcomp : Complex.ofRealCLM.compLp (hmem.toLp (tensorSincShift d k)) = uC := by
    apply Lp.ext_iff.mpr
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hmem.toLp (tensorSincShift d k)),
      hmem.coeFn_toLp, bochnerInv_phiHat_ae_eq d k] with x hx1 hx2 hx3
    rw [hx1, Complex.ofRealCLM_apply, hx2, hx3]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfour : angularFourierLp d (hmem.toLp (tensorSincShift d k)) = F := by
    rw [angularFourierLp_def, hcomp]
    dsimp only [uC]
    have hsmul : Lp.bochnerPlancherelEquiv 𝔼[d] ℂ
          (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
            (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm F) =
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) • F := by
      have hc : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
            (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm F) =
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
            (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm F) := by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ)
            ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm F),
          Lp.coeFn_smul (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
            ((Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).symm F)] with ω h1 h2
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hc, LinearIsometryEquiv.map_smul, (Lp.bochnerPlancherelEquiv 𝔼[d] ℂ).apply_symm_apply]
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) F,
        Lp.coeFn_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) F] with ω h1 h2
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hsmul, smul_smul, ← Real.rpow_add hpi,
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]
  rw [angularFourier_eq_angularFourierLp hmem, hfour]
  exact hphi₂.coeFn_toLp

/-! ### 2. Orthonormality and sampling coefficient identity -/

private lemma real_inner_toLp_eq_angularFourier {d : ℕ} {f g : 𝔼[d] → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (⟪hf.toLp f, hg.toLp g⟫_ℝ : ℂ) = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ∫ ω : 𝔼[d], starRingEnd ℂ (angularFourier f ω) * angularFourier g ω := by
  have hreal : (⟪hf.toLp f, hg.toLp g⟫_ℝ : ℂ) =
      ⟪Complex.ofRealCLM.compLp (hf.toLp f), Complex.ofRealCLM.compLp (hg.toLp g)⟫_ℂ := by
    have hco := (Complex.ofRealCLM.integral_comp_comm
      (L2.integrable_inner (hf.toLp f) (hg.toLp g))).symm
    rw [L2.inner_def, L2.inner_def]
    change Complex.ofRealCLM (∫ a : 𝔼[d], ⟪(hf.toLp f) a, (hg.toLp g) a⟫_ℝ) = _
    rw [hco]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, Complex.ofRealCLM.coeFn_compLp (hf.toLp f),
      Complex.ofRealCLM.coeFn_compLp (hg.toLp g)] with x hx1 hx2 hx3 hx4
    simp only [Complex.ofRealCLM_apply, RCLike.inner_apply, conj_trivial, hx3, hx4, hx1, hx2,
      Complex.conj_ofReal, Complex.ofReal_mul]
  have hpl : ⟪angularFourierLp d (hf.toLp f), angularFourierLp d (hg.toLp g)⟫_ℂ =
      (((2 * Real.pi) ^ (d : ℝ) : ℝ) : ℂ) *
        ⟪Complex.ofRealCLM.compLp (hf.toLp f), Complex.ofRealCLM.compLp (hg.toLp g)⟫_ℂ := by
    rw [angularFourierLp_def, angularFourierLp_def]
    have hsmul_real : ∀ w : 𝕃ℂ[d],
        (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • w) =
          ((((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) • w) := fun w ↦ by
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) w,
        Lp.coeFn_smul (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) w] with ω h1 h2
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hsmul_real, hsmul_real, inner_smul_left, inner_smul_right,
      Lp.inner_bochnerPlancherelEquiv, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity), show (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) by ring]
  have hL2 : ⟪angularFourierLp d (hf.toLp f), angularFourierLp d (hg.toLp g)⟫_ℂ =
      ∫ ω : 𝔼[d], starRingEnd ℂ (angularFourier f ω) * angularFourier g ω := by
    rw [L2.inner_def, ← angularFourier_eq_angularFourierLp hf,
      ← angularFourier_eq_angularFourierLp hg]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [hreal, ← hL2, hpl, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpi,
    show -(d : ℝ) + (d : ℝ) = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Canonical continuous representative of a $\pi$-bandlimited function $f \in L^2(\mathbb{R}^d)$:
$\tilde{f}(x) = (2\pi)^{-d} \mathrm{Re}\int_{[-\pi, \pi]^d} (\mathcal{F}f)(\omega)
e^{i\langle\omega, x\rangle}\,\mathrm{d}\omega$. -/
noncomputable def bandlimitedContinuousRep (d : ℕ) (f : 𝔼[d] → ℝ) (x : 𝔼[d]) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    (∫ ω in freqCube d Real.pi,
      angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re

theorem bandlimitedContinuousRep_def (d : ℕ) (f : 𝔼[d] → ℝ) (x : 𝔼[d]) :
    bandlimitedContinuousRep d f x = (2 * Real.pi) ^ (-(d : ℝ)) *
      (∫ ω in freqCube d Real.pi,
        angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re := by rfl

/-- The Fourier-inversion representative `bandlimitedContinuousRep d f` is continuous on
$\mathbb{R}^d$ for every $f \in L^2(\mathbb{R}^d)$. -/
theorem continuous_bandlimitedContinuousRep (d : ℕ) {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume) :
    Continuous (bandlimitedContinuousRep d f) := by
  have : IsFiniteMeasure (volume.restrict (freqCube d Real.pi)) :=
    isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d Real.pi).ne
  have hF_meas : AEStronglyMeasurable (angularFourier f) (volume.restrict (freqCube d Real.pi)) :=
    (memLp_angularFourier hf₂).aestronglyMeasurable.restrict
  have hbound_int : Integrable (fun ω ↦ ‖angularFourier f ω‖)
      (volume.restrict (freqCube d Real.pi)) :=
    ((memLp_angularFourier hf₂).norm.restrict (freqCube d Real.pi)).integrable one_le_two
  have hint_cont : Continuous fun x : 𝔼[d] ↦ ∫ ω in freqCube d Real.pi,
      angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) := by
    refine MeasureTheory.continuous_of_dominated (fun x ↦ hF_meas.mul (by fun_prop))
      (fun x ↦ .of_forall fun ω ↦ ?_) hbound_int (.of_forall fun ω ↦ by fun_prop)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [show bandlimitedContinuousRep d f = fun x ↦ (2 * Real.pi) ^ (-(d : ℝ)) *
      (∫ ω in freqCube d Real.pi,
        angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).re from
    funext (bandlimitedContinuousRep_def d f)]
  exact continuous_const.mul (Complex.continuous_re.comp hint_cont)

/-- Every $\pi$-bandlimited $f \in L^2(\mathbb{R}^d)$ agrees a.e. with its continuous
representative `bandlimitedContinuousRep d f`. -/
theorem ae_eq_bandlimitedContinuousRep {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0) :
    f =ᵐ[volume] bandlimitedContinuousRep d f := by
  have : IsFiniteMeasure (volume.restrict (freqCube d Real.pi)) :=
    isFiniteMeasure_restrict.mpr (volume_freqCube_lt_top d Real.pi).ne
  have hF_intOn : IntegrableOn (angularFourier f) (freqCube d Real.pi) volume :=
    ((memLp_angularFourier hf₂).restrict (freqCube d Real.pi)).integrable one_le_two
  have hF_int : Integrable (angularFourier f) volume := by
    refine (hF_intOn.integrable_indicator (measurableSet_freqCube d Real.pi)).congr ?_
    filter_upwards [hf_band] with ω hω
    by_cases hm : ω ∈ freqCube d Real.pi
    · exact Set.indicator_of_mem hm _
    · exact (Set.indicator_of_notMem hm _).trans (hω hm).symm
  filter_upwards [ae_eq_inv_angularFourier_of_integrable hf₂ hF_int] with x hx
  rw [hx, bandlimitedContinuousRep_def]
  congr 2
  rw [← integral_indicator (measurableSet_freqCube d Real.pi)]
  refine integral_congr_ae ?_
  filter_upwards [hf_band] with ω hω
  by_cases hm : ω ∈ freqCube d Real.pi
  · exact (Set.indicator_of_mem hm
      (fun ω ↦ angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I))).symm
  · rw [Set.indicator_of_notMem hm, hω hm, zero_mul]

/-- A continuous $\pi$-bandlimited $f \in L^2(\mathbb{R}^d)$ equals `bandlimitedContinuousRep d f`
everywhere. -/
theorem eq_bandlimitedContinuousRep_of_continuous {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0)
    (hf_cont : Continuous f) : f = bandlimitedContinuousRep d f :=
  MeasureTheory.Measure.eq_of_ae_eq (ae_eq_bandlimitedContinuousRep hf₂ hf_band)
    hf_cont (continuous_bandlimitedContinuousRep d hf₂)

/-- Exact Fourier integral representation of `(bandlimitedContinuousRep d f x : ℂ)` without `.re`
when $f$ is $\pi$-bandlimited. -/
theorem ofReal_bandlimitedContinuousRep_eq {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0) (x : 𝔼[d]) :
    (bandlimitedContinuousRep d f x : ℂ) = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ∫ ω in freqCube d Real.pi,
        angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) := by
  have him : (∫ ω in freqCube d Real.pi,
      angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)).im = 0 := by
    have heq : (∫ ω in freqCube d Real.pi,
          angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)) =
        ∫ ω, angularFourier f ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I) := by
      rw [← integral_indicator (measurableSet_freqCube d Real.pi)]
      refine integral_congr_ae ?_
      filter_upwards [hf_band] with ω hω
      by_cases hm : ω ∈ freqCube d Real.pi
      · exact Set.indicator_of_mem hm _
      · rw [Set.indicator_of_notMem hm, hω hm, zero_mul]
    rw [heq]; exact im_integral_angularFourier_mul_exp_eq_zero hf₂ x
  rw [bandlimitedContinuousRep_def, Complex.ofReal_mul]
  congr 1
  exact Complex.ext rfl (by simp [him])

/-- Sampling inner-product identity: for every $f \in L^2(\mathbb{R}^d)$ and $k \in \mathbb{Z}^d$,
$\langle f, \phi_k \rangle_{L^2(\mathbb{R}^d)} = \tilde{f}(k)$. -/
theorem inner_toLp_tensorSincShift_eq {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (k : Fin d → ℤ) :
    ⟪hf₂.toLp f, (memLp_tensorSincShift d k).toLp (tensorSincShift d k)⟫_ℝ =
      bandlimitedContinuousRep d f (intLatticePt d k) := by
  have hc : ((⟪hf₂.toLp f, (memLp_tensorSincShift d k).toLp (tensorSincShift d k)⟫_ℝ : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
        ∫ ω in freqCube d Real.pi,
          angularFourier f ω * Complex.exp ((⟪ω, intLatticePt d k⟫_ℝ : ℂ) * Complex.I) := by
    rw [real_inner_comm, real_inner_toLp_eq_angularFourier (memLp_tensorSincShift d k) hf₂]
    congr 1
    rw [← integral_indicator (measurableSet_freqCube d Real.pi)]
    refine integral_congr_ae ?_
    filter_upwards [angularFourier_tensorSincShift d k] with ω hω
    by_cases hm : ω ∈ freqCube d Real.pi
    · rw [Set.indicator_of_mem hm, hω, Set.indicator_of_mem hm, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
      rw [real_inner_comm (intLatticePt d k) ω, mul_comm]
    · rw [Set.indicator_of_notMem hm, hω, Set.indicator_of_notMem hm, map_zero, zero_mul]
  have hre := congrArg Complex.re hc
  rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at hre

/-- Orthonormality of the lattice-shifted tensor sinc family $\{\phi_k\}_{k \in \mathbb{Z}^d}$ in
$L^2(\mathbb{R}^d)$. -/
theorem orthonormal_tensorSincShift (d : ℕ) :
    Orthonormal ℝ (fun k : Fin d → ℤ ↦
      (memLp_tensorSincShift d k).toLp (tensorSincShift d k)) := by
  rw [orthonormal_iff_ite]
  intro m k
  rw [inner_toLp_tensorSincShift_eq (memLp_tensorSincShift d m) k, bandlimitedContinuousRep_def]
  have hint_eq : (∫ ω in freqCube d Real.pi,
        angularFourier (tensorSincShift d m) ω *
          Complex.exp ((⟪ω, intLatticePt d k⟫_ℝ : ℂ) * Complex.I)) =
      ∫ ω in freqCube d Real.pi,
        Complex.exp ((⟪ω, intLatticePt d k - intLatticePt d m⟫_ℝ : ℂ) * Complex.I) := by
    rw [← integral_indicator (measurableSet_freqCube d Real.pi),
      ← integral_indicator (measurableSet_freqCube d Real.pi)]
    refine integral_congr_ae ?_
    filter_upwards [angularFourier_tensorSincShift d m] with ω hω
    by_cases hm : ω ∈ freqCube d Real.pi
    · simp only [Set.indicator_of_mem hm, hω, ← Complex.exp_add]
      congr 1
      rw [inner_sub_right]
      have hcomm : ⟪intLatticePt d m, ω⟫_ℝ = ⟪ω, intLatticePt d m⟫_ℝ :=
        real_inner_comm _ _
      rw [hcomm]
      push_cast; ring
    · simp [hm]
  rw [hint_eq, integral_freqCube_pi_exp_inner_sub, Complex.ofReal_re]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [← mul_assoc, ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add hpi,
    show -(d : ℝ) + (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul,
    tensorSincShift_intLatticePt]
  by_cases hmk : m = k
  · subst hmk; simp
  · have hkm : k ≠ m := fun h ↦ hmk h.symm
    simp [hmk, hkm]

/-! ### 3. Multivariate Whittaker–Shannon–Nyquist sampling theorem -/

section TorusBridge

private noncomputable local instance instBandlimitedUnitAddCircle :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private local instance instBandlimitedUnitAddCircleHaar :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private local instance instBandlimitedUnitAddCircleProb :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private noncomputable def torusToCube (d : ℕ) (z : UnitAddTorus (Fin d)) : 𝔼[d] :=
  (2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ))
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) z).1)

private lemma measurable_torusToCube (d : ℕ) : Measurable (torusToCube d) := by
  refine Measurable.const_smul ?_ (2 * Real.pi)
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)

private lemma torusToCube_coe_of_mem {d : ℕ} {t : Fin d → ℝ}
    (ht : ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    torusToCube d (fun i ↦ (t i : UnitAddCircle)) =
      (2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) t := by
  have ht' : ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := fun i ↦ by
    have hi := ht i; norm_num at *; exact hi
  have hsym : (fun i : Fin d ↦ (t i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ))).symm ⟨t, ht'⟩ := rfl
  dsimp only [torusToCube]
  rw [hsym, (UnitAddTorus.measurableEquivPiIoc _).apply_symm_apply]

private lemma mFourier_eq_exp_torusToCube (d : ℕ) (k : Fin d → ℤ) (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k z =
      Complex.exp ((⟪torusToCube d z, intLatticePt d k⟫_ℝ : ℂ) * Complex.I) := by
  let y := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) z
  have hz : z = fun i ↦ (y.1 i : UnitAddCircle) := by
    have := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ))).symm_apply_apply z
    simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using this.symm
  have htor : torusToCube d z = (2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) y.1 := rfl
  have hmf : UnitAddTorus.mFourier k z =
      UnitAddTorus.mFourier k (fun i ↦ (y.1 i : UnitAddCircle)) :=
    congrArg (UnitAddTorus.mFourier k) hz
  rw [hmf, htor, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  have hinner : ⟪(2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) y.1,
      intLatticePt d k⟫_ℝ = ∑ i : Fin d, 2 * Real.pi * (k i : ℝ) * y.1 i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, intLatticePt_apply, PiLp.smul_apply, smul_eq_mul]
    have hyi : ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) y.1) i = y.1 i := rfl
    rw [hyi]; ring
  rw [hinner]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma restrict_pi_Ioc_eq_Icc (d : ℕ) (a b : ℝ) :
    (volume : Measure (Fin d → ℝ)).restrict {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc a b} =
      (volume : Measure (Fin d → ℝ)).restrict
        {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Icc a b} := by
  have h1 : {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc a b} =
      Set.univ.pi fun _ : Fin d ↦ Set.Ioc a b := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  have h2 : {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Icc a b} =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc a b := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [h1, h2]
  change (MeasureTheory.Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ : Fin d ↦ Set.Ioc a b) =
    (MeasureTheory.Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc a b)
  rw [MeasureTheory.Measure.restrict_pi_pi, MeasureTheory.Measure.restrict_pi_pi]
  congr 1; funext i
  exact MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc

private lemma smul_mem_freqCube_pi_iff (d : ℕ) (y : 𝔼[d]) :
    (2 * Real.pi) • y ∈ freqCube d Real.pi ↔ y ∈ freqCube d (1 / 2) := by
  simp only [mem_freqCube_iff, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  refine forall_congr' fun i ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [Real.pi_pos]

private lemma integral_torusToCube {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 𝔼[d] → E) :
    ∫ z : UnitAddTorus (Fin d), h (torusToCube d z) =
      ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) • ∫ ω in freqCube d Real.pi, h ω := by
  rw [UnitAddTorus.integral_preimage (fun z ↦ h (torusToCube d z)) (fun _ ↦ (-1 / 2 : ℝ))]
  have hset : {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)} =
      {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} := by
    ext t; norm_num
  rw [hset]
  have hmeas_ioc :
      MeasurableSet {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} := by
    rw [show {t : Fin d → ℝ | ∀ i, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} =
        Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2) by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hmeas_icc :
      MeasurableSet {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
    rw [show {t : Fin d → ℝ | ∀ i, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} =
        Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2) by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcongr : (∫ t : Fin d → ℝ in {t | ∀ i, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)},
        h (torusToCube d fun i ↦ (t i : UnitAddCircle))) =
      ∫ t : Fin d → ℝ in {t | ∀ i, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)},
        h ((2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) t) :=
    setIntegral_congr_fun hmeas_ioc fun t ht ↦ by rw [torusToCube_coe_of_mem ht]
  rw [hcongr, restrict_pi_Ioc_eq_Icc, ← integral_indicator hmeas_icc]
  let e : 𝔼[d] ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp_eq : (fun t : Fin d → ℝ ↦
        ({t : Fin d → ℝ | ∀ i, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}).indicator
          (fun t ↦ h ((2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) t)) t) =
      fun t : Fin d → ℝ ↦
        ((freqCube d (1 / 2)).indicator (fun y ↦ h ((2 * Real.pi) • y))) (e.symm t) := by
    ext t
    have ht_apply : e (e.symm t) = t := e.apply_symm_apply t
    by_cases ht : t ∈ {t : Fin d → ℝ | ∀ i, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    · have hy : e.symm t ∈ freqCube d (1 / 2) := by
        rw [mem_freqCube_iff]; intro i
        have hi : (e.symm t) i = t i := congrFun ht_apply i
        have hti := ht i; rw [neg_div] at hti
        rw [hi]; exact hti
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hy]; rfl
    · have hy : e.symm t ∉ freqCube d (1 / 2) := by
        intro hy; apply ht; intro i
        have hi : (e.symm t) i = t i := congrFun ht_apply i
        have hmem := (mem_freqCube_iff.mp hy) i
        rw [hi, ← neg_div] at hmem; exact hmem
      simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem hy]
  rw [hcomp_eq, he.symm.integral_comp']
  have hscale : (fun y : 𝔼[d] ↦
        (freqCube d (1 / 2)).indicator (fun y ↦ h ((2 * Real.pi) • y)) y) =
      fun y : 𝔼[d] ↦ ((freqCube d Real.pi).indicator h) ((2 * Real.pi) • y) := by
    ext y
    by_cases hy : y ∈ freqCube d (1 / 2)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((smul_mem_freqCube_pi_iff d y).mpr hy)]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (mt (smul_mem_freqCube_pi_iff d y).mp hy)]
  rw [hscale, MeasureTheory.Measure.integral_comp_smul volume ((freqCube d Real.pi).indicator h)
      (2 * Real.pi),
    finrank_euclideanSpace_fin, integral_indicator (measurableSet_freqCube d Real.pi)]
  congr 1
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr (pow_pos hpi d)), Real.rpow_neg hpi.le, Real.rpow_natCast]

private lemma lintegral_torusToCube {d : ℕ} {g : 𝔼[d] → ENNReal} (hg : Measurable g) :
    ∫⁻ z : UnitAddTorus (Fin d), g (torusToCube d z) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) * ∫⁻ ω in freqCube d Real.pi, g ω := by
  rw [UnitAddTorus.lintegral_preimage (fun z ↦ g (torusToCube d z)) (fun _ ↦ (-1 / 2 : ℝ))]
  have hset : {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)} =
      {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} := by
    ext t; norm_num
  rw [hset]
  have hmeas_ioc :
      MeasurableSet {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} := by
    rw [show {t : Fin d → ℝ | ∀ i, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} =
        Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2) by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hmeas_icc :
      MeasurableSet {t : Fin d → ℝ | ∀ i : Fin d, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
    rw [show {t : Fin d → ℝ | ∀ i, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} =
        Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2) by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hcongr : (∫⁻ t : Fin d → ℝ in {t | ∀ i, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)},
        g (torusToCube d fun i ↦ (t i : UnitAddCircle))) =
      ∫⁻ t : Fin d → ℝ in {t | ∀ i, t i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)},
        g ((2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) t) :=
    setLIntegral_congr_fun hmeas_ioc fun t ht ↦ by rw [torusToCube_coe_of_mem ht]
  rw [hcongr, restrict_pi_Ioc_eq_Icc, ← lintegral_indicator hmeas_icc]
  let e : 𝔼[d] ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp_eq : (fun t : Fin d → ℝ ↦
        ({t : Fin d → ℝ | ∀ i, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}).indicator
          (fun t ↦ g ((2 * Real.pi) • (MeasurableEquiv.toLp 2 (Fin d → ℝ)) t)) t) =
      fun t : Fin d → ℝ ↦
        ((freqCube d (1 / 2)).indicator (fun y ↦ g ((2 * Real.pi) • y))) (e.symm t) := by
    ext t
    have ht_apply : e (e.symm t) = t := e.apply_symm_apply t
    by_cases ht : t ∈ {t : Fin d → ℝ | ∀ i, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    · have hy : e.symm t ∈ freqCube d (1 / 2) := by
        rw [mem_freqCube_iff]; intro i
        have hi : (e.symm t) i = t i := congrFun ht_apply i
        have hti := ht i; rw [neg_div] at hti
        rw [hi]; exact hti
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hy]; rfl
    · have hy : e.symm t ∉ freqCube d (1 / 2) := by
        intro hy; apply ht; intro i
        have hi : (e.symm t) i = t i := congrFun ht_apply i
        have hmem := (mem_freqCube_iff.mp hy) i
        rw [hi, ← neg_div] at hmem; exact hmem
      simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem hy]
  have hcomp_meas : AEMeasurable
      ((freqCube d (1 / 2)).indicator fun y : 𝔼[d] ↦ g ((2 * Real.pi) • y)) volume :=
    ((hg.comp (measurable_const_smul (2 * Real.pi))).indicator
      (measurableSet_freqCube d (1 / 2))).aemeasurable
  rw [hcomp_eq, he.symm.lintegral_comp' hcomp_meas]
  have hscale : (fun y : 𝔼[d] ↦
        (freqCube d (1 / 2)).indicator (fun y ↦ g ((2 * Real.pi) • y)) y) =
      fun y : 𝔼[d] ↦ ((freqCube d Real.pi).indicator g) ((2 * Real.pi) • y) := by
    ext y
    by_cases hy : y ∈ freqCube d (1 / 2)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((smul_mem_freqCube_pi_iff d y).mpr hy)]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (mt (smul_mem_freqCube_pi_iff d y).mp hy)]
  rw [hscale]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmap : ∫⁻ y : 𝔼[d], ((freqCube d Real.pi).indicator g) ((2 * Real.pi) • y) =
      ∫⁻ ω : 𝔼[d], (freqCube d Real.pi).indicator g ω
        ∂Measure.map (fun y : 𝔼[d] ↦ (2 * Real.pi) • y) volume :=
    (lintegral_map (hg.indicator (measurableSet_freqCube d Real.pi))
      (measurable_const_smul (2 * Real.pi))).symm
  rw [hmap, MeasureTheory.Measure.map_addHaar_smul volume (by positivity : (2 * Real.pi) ≠ 0),
    lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace_fin,
    lintegral_indicator (measurableSet_freqCube d Real.pi)]
  congr 1
  rw [abs_of_pos (inv_pos.mpr (pow_pos hpi d)), Real.rpow_neg hpi.le, Real.rpow_natCast]

private lemma memLp_torusSpectrum {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume) :
    let F₀ := (memLp_angularFourier hf₂).aestronglyMeasurable.mk (angularFourier f)
    MemLp (fun z : UnitAddTorus (Fin d) ↦ F₀ (torusToCube d z)) 2 volume := by
  intro F₀
  have hF₀_sm : StronglyMeasurable F₀ :=
    (memLp_angularFourier hf₂).aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_ae : angularFourier f =ᵐ[volume] F₀ :=
    (memLp_angularFourier hf₂).aestronglyMeasurable.ae_eq_mk
  have hg_sm : StronglyMeasurable fun z : UnitAddTorus (Fin d) ↦ F₀ (torusToCube d z) :=
    hF₀_sm.comp_measurable (measurable_torusToCube d)
  change eLpNorm (fun z : UnitAddTorus (Fin d) ↦ F₀ (torusToCube d z)) 2 volume < ⊤
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg_sm.aestronglyMeasurable, eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [lintegral_torusToCube (hF₀_sm.measurable.eNorm.pow_const 2)]
  have hF_lp : (∫⁻ ω in freqCube d Real.pi, ‖F₀ ω‖ₑ ^ (2 : ℝ)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
    have heq : (∫⁻ ω : 𝔼[d], ‖F₀ ω‖ₑ ^ (2 : ℝ)) =
        ∫⁻ ω : 𝔼[d], ‖angularFourier f ω‖ₑ ^ (2 : ℝ) :=
      lintegral_congr_ae (hF₀_ae.symm.mono fun _ hω ↦ by dsimp only; rw [hω])
    rw [heq]
    have h2 : eLpNorm (angularFourier f) 2 volume < ⊤ := (memLp_angularFourier hf₂).eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
        (memLp_angularFourier hf₂).aestronglyMeasurable, eLpNorm'] at h2
    simp only [ENNReal.toReal_ofNat] at h2
    have hpow : (∫⁻ ω : 𝔼[d], ‖angularFourier f ω‖ₑ ^ (2 : ℝ)) =
        ((∫⁻ ω : 𝔼[d], ‖angularFourier f ω‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [← ENNReal.rpow_mul]; norm_num
    rw [hpow]
    exact ENNReal.rpow_lt_top_of_nonneg zero_le_two h2.ne
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF_lp).ne

private lemma mFourierCoeff_torusSpectrum_neg {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0)
    (k : Fin d → ℤ) :
    let F₀ := (memLp_angularFourier hf₂).aestronglyMeasurable.mk (angularFourier f)
    UnitAddTorus.mFourierCoeff (fun z : UnitAddTorus (Fin d) ↦ F₀ (torusToCube d z)) (-k) =
      (bandlimitedContinuousRep d f (intLatticePt d k) : ℂ) := by
  intro F₀
  have hF₀_ae : angularFourier f =ᵐ[volume] F₀ :=
    (memLp_angularFourier hf₂).aestronglyMeasurable.ae_eq_mk
  rw [UnitAddTorus.mFourierCoeff]
  have hfn : (fun z : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-(-k)) z • F₀ (torusToCube d z)) =
      fun z : UnitAddTorus (Fin d) ↦
        F₀ (torusToCube d z) *
          Complex.exp ((⟪torusToCube d z, intLatticePt d k⟫_ℝ : ℂ) * Complex.I) := by
    ext z; rw [neg_neg, mFourier_eq_exp_torusToCube, smul_eq_mul, mul_comm]
  rw [hfn,
    integral_torusToCube
      (fun ω ↦ F₀ ω * Complex.exp ((⟪ω, intLatticePt d k⟫_ℝ : ℂ) * Complex.I)),
    Complex.real_smul, ofReal_bandlimitedContinuousRep_eq hf₂ hf_band (intLatticePt d k)]
  congr 1
  refine setIntegral_congr_ae (measurableSet_freqCube d Real.pi) ?_
  filter_upwards [hF₀_ae] with ω hω _
  rw [← hω]

/-- **Pointwise multivariate Shannon–Nyquist sampling theorem**: for every $\pi$-bandlimited
$f \in L^2(\mathbb{R}^d)$, the cardinal series $\sum_{k \in \mathbb{Z}^d} \tilde{f}(k)\,\phi_k(x)$
converges unconditionally to $\tilde{f}(x)$ at every point $x \in \mathbb{R}^d$. -/
theorem shannon_nyquist_hasSum_pointwise {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0)
    (x : 𝔼[d]) :
    HasSum (fun k : Fin d → ℤ ↦
      bandlimitedContinuousRep d f (intLatticePt d k) * tensorSincShift d k x)
      (bandlimitedContinuousRep d f x) := by
  let F₀ := (memLp_angularFourier hf₂).aestronglyMeasurable.mk (angularFourier f)
  let gT : UnitAddTorus (Fin d) → ℂ := fun z ↦ F₀ (torusToCube d z)
  have hg₂ : MemLp gT 2 volume := memLp_torusSpectrum hf₂
  let hT : UnitAddTorus (Fin d) → ℂ :=
    fun z ↦ Complex.exp (-(⟪torusToCube d z, x⟫_ℝ : ℂ) * Complex.I)
  have hh_meas : Measurable hT :=
    (by fun_prop : Continuous fun ω : 𝔼[d] ↦
      Complex.exp (-(⟪ω, x⟫_ℝ : ℂ) * Complex.I)).measurable.comp (measurable_torusToCube d)
  have hh₂ : MemLp hT 2 volume := by
    refine MemLp.of_bound hh_meas.aestronglyMeasurable 1 (.of_forall fun z ↦ ?_)
    dsimp only [hT]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  let gLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hg₂.toLp gT
  let hLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hh₂.toLp hT
  have hparseval := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr
    (UnitAddTorus.hasSum_prod_mFourierCoeff hLp gLp)
  have hF₀_ae : angularFourier f =ᵐ[volume] F₀ :=
    (memLp_angularFourier hf₂).aestronglyMeasurable.ae_eq_mk
  have hcoeff_h : ∀ k : Fin d → ℤ,
      starRingEnd ℂ (UnitAddTorus.mFourierCoeff hLp (-k)) = (tensorSincShift d k x : ℂ) := by
    intro k
    have hcongr : UnitAddTorus.mFourierCoeff hLp (-k) = UnitAddTorus.mFourierCoeff hT (-k) := by
      refine integral_congr_ae ?_
      filter_upwards [hh₂.coeFn_toLp] with z hz
      rw [hz]
    rw [hcongr, UnitAddTorus.mFourierCoeff]
    have hfn : (fun z : UnitAddTorus (Fin d) ↦
          UnitAddTorus.mFourier (-(-k)) z • hT z) =
        fun z : UnitAddTorus (Fin d) ↦
          Complex.exp ((⟪torusToCube d z, intLatticePt d k - x⟫_ℝ : ℂ) * Complex.I) := by
      ext z
      rw [neg_neg, mFourier_eq_exp_torusToCube, smul_eq_mul]
      dsimp only [hT]
      rw [← Complex.exp_add]
      congr 1; rw [inner_sub_right]; push_cast; ring
    rw [hfn,
      integral_torusToCube (fun ω ↦ Complex.exp ((⟪ω, intLatticePt d k - x⟫_ℝ : ℂ) * Complex.I)),
      Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
    have hconj_int : (∫ ω in freqCube d Real.pi,
          starRingEnd ℂ (Complex.exp ((⟪ω, intLatticePt d k - x⟫_ℝ : ℂ) * Complex.I))) =
        ∫ ω in freqCube d Real.pi,
          Complex.exp ((⟪ω, x - intLatticePt d k⟫_ℝ : ℂ) * Complex.I) := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      congr 1; rw [← neg_sub (intLatticePt d k) x, inner_neg_right]; push_cast; ring
    rw [hconj_int, integral_freqCube_pi_exp_inner_sub, ← Complex.ofReal_mul]
    congr 1
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [← mul_assoc, ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add hpi,
      show -(d : ℝ) + (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
  have hcoeff_g : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff gLp (-k) =
        (bandlimitedContinuousRep d f (intLatticePt d k) : ℂ) := by
    intro k
    have hcongr : UnitAddTorus.mFourierCoeff gLp (-k) = UnitAddTorus.mFourierCoeff gT (-k) := by
      refine integral_congr_ae ?_
      filter_upwards [hg₂.coeFn_toLp] with z hz
      rw [hz]
    rw [hcongr]
    exact mFourierCoeff_torusSpectrum_neg hf₂ hf_band k
  have htot : (∫ z : UnitAddTorus (Fin d), starRingEnd ℂ (hLp z) * gLp z) =
      (bandlimitedContinuousRep d f x : ℂ) := by
    have hcongr : (∫ z : UnitAddTorus (Fin d), starRingEnd ℂ (hLp z) * gLp z) =
        ∫ z : UnitAddTorus (Fin d), starRingEnd ℂ (hT z) * gT z := by
      refine integral_congr_ae ?_
      filter_upwards [hh₂.coeFn_toLp, hg₂.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2]
    have hfn : (fun z : UnitAddTorus (Fin d) ↦ starRingEnd ℂ (hT z) * gT z) =
        fun z : UnitAddTorus (Fin d) ↦
          F₀ (torusToCube d z) * Complex.exp ((⟪torusToCube d z, x⟫_ℝ : ℂ) * Complex.I) := by
      ext z
      dsimp only [hT, gT]
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
      rw [mul_comm]
    rw [hcongr, hfn,
      integral_torusToCube (fun ω ↦ F₀ ω * Complex.exp ((⟪ω, x⟫_ℝ : ℂ) * Complex.I)),
      Complex.real_smul, ofReal_bandlimitedContinuousRep_eq hf₂ hf_band x]
    congr 1
    refine setIntegral_congr_ae (measurableSet_freqCube d Real.pi) ?_
    filter_upwards [hF₀_ae] with ω hω _
    rw [← hω]
  have hsumC : HasSum (fun k : Fin d → ℤ ↦
      ((bandlimitedContinuousRep d f (intLatticePt d k) * tensorSincShift d k x : ℝ) : ℂ))
      (bandlimitedContinuousRep d f x : ℂ) := by
    rw [← htot]
    refine hparseval.congr_fun fun k ↦ ?_
    change ((bandlimitedContinuousRep d f (intLatticePt d k) * tensorSincShift d k x : ℝ) : ℂ) =
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff hLp (-k)) *
        UnitAddTorus.mFourierCoeff gLp (-k)
    rw [hcoeff_h k, hcoeff_g k, mul_comm, Complex.ofReal_mul]
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsumC

/-- Pointwise Shannon–Nyquist sampling theorem with inner-product coefficients
$\langle f, \phi_k \rangle_{L^2(\mathbb{R}^d)}$. -/
theorem shannon_nyquist_hasSum_pointwise_inner {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0)
    (x : 𝔼[d]) :
    HasSum (fun k : Fin d → ℤ ↦
      ⟪hf₂.toLp f, (memLp_tensorSincShift d k).toLp (tensorSincShift d k)⟫_ℝ *
        tensorSincShift d k x)
      (bandlimitedContinuousRep d f x) := by
  refine (shannon_nyquist_hasSum_pointwise hf₂ hf_band x).congr_fun fun k ↦ ?_
  rw [inner_toLp_tensorSincShift_eq hf₂ k]

/-- Pointwise Shannon–Nyquist sampling theorem for continuous $\pi$-bandlimited
$f \in L^2(\mathbb{R}^d)$: $f(x) = \sum_{k \in \mathbb{Z}^d} f(k)\,\phi_k(x)$ everywhere. -/
theorem shannon_nyquist_hasSum_pointwise_of_continuous {d : ℕ} {f : 𝔼[d] → ℝ}
    (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0)
    (hf_cont : Continuous f) (x : 𝔼[d]) :
    HasSum (fun k : Fin d → ℤ ↦ f (intLatticePt d k) * tensorSincShift d k x) (f x) := by
  have heq := eq_bandlimitedContinuousRep_of_continuous hf₂ hf_band hf_cont
  rw [heq]
  exact (shannon_nyquist_hasSum_pointwise hf₂ hf_band x).congr_fun fun k ↦ by
    rw [← heq]

/-- **$L^2(\mathbb{R}^d)$ multivariate Shannon–Nyquist sampling theorem**: for every
$\pi$-bandlimited $f \in L^2(\mathbb{R}^d)$, the cardinal series
$\sum_{k \in \mathbb{Z}^d} \langle f, \phi_k \rangle_{L^2(\mathbb{R}^d)}\,\phi_k$ converges
unconditionally to $f$ in $L^2(\mathbb{R}^d)$. -/
theorem shannon_nyquist_hasSum_L2 {d : ℕ} {f : 𝔼[d] → ℝ} (hf₂ : MemLp f 2 volume)
    (hf_band : ∀ᵐ ω ∂volume, ω ∉ freqCube d Real.pi → angularFourier f ω = 0) :
    HasSum (fun k : Fin d → ℤ ↦
      ⟪hf₂.toLp f, (memLp_tensorSincShift d k).toLp (tensorSincShift d k)⟫_ℝ •
        (memLp_tensorSincShift d k).toLp (tensorSincShift d k))
      (hf₂.toLp f) := by
  let F₀ := (memLp_angularFourier hf₂).aestronglyMeasurable.mk (angularFourier f)
  let gT : UnitAddTorus (Fin d) → ℂ := fun z ↦ F₀ (torusToCube d z)
  have hg₂ : MemLp gT 2 volume := memLp_torusSpectrum hf₂
  let gLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hg₂.toLp gT
  have hF₀_ae : angularFourier f =ᵐ[volume] F₀ :=
    (memLp_angularFourier hf₂).aestronglyMeasurable.ae_eq_mk
  let phiLp : (Fin d → ℤ) → 𝕃ℝ[d, 2] :=
    fun k ↦ (memLp_tensorSincShift d k).toLp (tensorSincShift d k)
  let u : 𝕃ℝ[d, 2] := hf₂.toLp f
  let c : (Fin d → ℤ) → ℝ := fun k ↦ ⟪u, phiLp k⟫_ℝ
  have hparseval_torus := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr
    (UnitAddTorus.hasSum_sq_mFourierCoeff gLp)
  have hcoeff_sq : ∀ k : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff gLp (-k)‖ ^ 2 = ‖c k‖ ^ 2 := by
    intro k
    have hcongr : UnitAddTorus.mFourierCoeff gLp (-k) = UnitAddTorus.mFourierCoeff gT (-k) := by
      refine integral_congr_ae ?_
      filter_upwards [hg₂.coeFn_toLp] with z hz
      rw [hz]
    rw [hcongr, mFourierCoeff_torusSpectrum_neg hf₂ hf_band k,
      ← inner_toLp_tensorSincShift_eq hf₂ k]
    simp [c, u, phiLp]
  have hnorm_tot : (∫ z : UnitAddTorus (Fin d), ‖gLp z‖ ^ 2) = ‖u‖ ^ 2 := by
    have hcongr : (∫ z : UnitAddTorus (Fin d), ‖gLp z‖ ^ 2) =
        ∫ z : UnitAddTorus (Fin d), ‖gT z‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hg₂.coeFn_toLp] with z hz
      rw [hz]
    rw [hcongr, integral_torusToCube (fun ω ↦ ‖F₀ ω‖ ^ 2), smul_eq_mul]
    have hset_eq : (∫ ω in freqCube d Real.pi, ‖F₀ ω‖ ^ 2) =
        ∫ ω : 𝔼[d], ‖angularFourier f ω‖ ^ 2 := by
      rw [← integral_indicator (measurableSet_freqCube d Real.pi)]
      refine integral_congr_ae ?_
      filter_upwards [hF₀_ae, hf_band] with ω hω hband
      by_cases hm : ω ∈ freqCube d Real.pi
      · rw [Set.indicator_of_mem hm, hω]
      · rw [Set.indicator_of_notMem hm, hband hm, norm_zero, sq, mul_zero]
    rw [hset_eq, integral_norm_sq_angularFourier hf₂, ← real_inner_self_eq_norm_sq u, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with x hx
    simp [u, hx, sq]
  have hparseval : HasSum (fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2) (‖u‖ ^ 2) := by
    rw [← hnorm_tot]
    refine hparseval_torus.congr_fun fun k ↦ ?_
    change ‖c k‖ ^ 2 = ‖UnitAddTorus.mFourierCoeff gLp (-k)‖ ^ 2
    exact (hcoeff_sq k).symm
  have horth := orthonormal_tensorSincShift d
  have hsub_sq : ∀ s : Finset (Fin d → ℤ),
      ‖u - ∑ k ∈ s, c k • phiLp k‖ ^ 2 = ‖u‖ ^ 2 - ∑ k ∈ s, ‖c k‖ ^ 2 := by
    intro s
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, horth.inner_sum, sum_inner, inner_sum]
    have hsum1 : (∑ k ∈ s, ⟪u, c k • phiLp k⟫_ℝ) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, Real.norm_eq_abs, sq_abs]; exact (sq (c k)).symm
    have hsum2 : (∑ k ∈ s, ⟪c k • phiLp k, u⟫_ℝ) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
        Real.norm_eq_abs, sq_abs]; exact (sq (c k)).symm
    have hsum3 : (∑ k ∈ s, (starRingEnd ℝ) (c k) * c k) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs, sq]
    rw [hsum1, hsum2, hsum3]; ring
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hlim_sub : Tendsto (fun s : Finset (Fin d → ℤ) ↦
      Real.sqrt (‖u‖ ^ 2 - ∑ k ∈ s, ‖c k‖ ^ 2)) atTop (nhds 0) := by
    have h0 : Real.sqrt (‖u‖ ^ 2 - ‖u‖ ^ 2) = 0 := by simp
    rw [← h0]
    exact ((continuous_const.sub continuous_id).sqrt).continuousAt.tendsto.comp hparseval
  refine hlim_sub.congr fun s ↦ ?_
  rw [← hsub_sq s, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

end TorusBridge

/-! ### 4. Unit-cube center-to-vertex geometry and Figure 1 checks -/

/-- Center $(1/2, \dots, 1/2)$ of the unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
noncomputable def unitCubeCenter (d : ℕ) : 𝔼[d] :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun _ ↦ (1 / 2 : ℝ)

theorem unitCubeCenter_def (d : ℕ) :
    unitCubeCenter d = (EuclideanSpace.equiv (Fin d) ℝ).symm fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp, grind =] theorem unitCubeCenter_apply (d : ℕ) (i : Fin d) :
    unitCubeCenter d i = 1 / 2 := by
  rw [unitCubeCenter_def]; rfl

theorem unitCubeCenter_mem_unitCube (d : ℕ) : unitCubeCenter d ∈ unitCube d := by
  rw [mem_unitCube_iff]; intro i; rw [unitCubeCenter_apply]; norm_num

/-- Predicate characterizing vertices $v \in \{0, 1\}^d$ of the unit cube $[0, 1]^d$. -/
def IsUnitCubeVertex (d : ℕ) (v : 𝔼[d]) : Prop :=
  ∀ i : Fin d, v i = 0 ∨ v i = 1

theorem isUnitCubeVertex_def (d : ℕ) (v : 𝔼[d]) :
    IsUnitCubeVertex d v = (∀ i : Fin d, v i = 0 ∨ v i = 1) := by rfl

@[simp, grind =] theorem isUnitCubeVertex_iff {d : ℕ} {v : 𝔼[d]} :
    IsUnitCubeVertex d v ↔ ∀ i : Fin d, v i = 0 ∨ v i = 1 := by rfl

theorem IsUnitCubeVertex.mem_unitCube {d : ℕ} {v : 𝔼[d]} (hv : IsUnitCubeVertex d v) :
    v ∈ unitCube d := by
  rw [mem_unitCube_iff]; intro i
  rcases hv i with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- Every vertex $v \in \{0, 1\}^d$ of the unit cube lies at Euclidean distance $\sqrt{d}/2$
from the center $(1/2, \dots, 1/2)$. -/
theorem norm_sub_unitCubeCenter_of_vertex {d : ℕ} {v : 𝔼[d]} (hv : IsUnitCubeVertex d v) :
    ‖v - unitCubeCenter d‖ = Real.sqrt d / 2 := by
  have hsq : ‖v - unitCubeCenter d‖ ^ 2 = (d : ℝ) / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(v - unitCubeCenter d).ofLp i‖ ^ 2 = 1 / 4 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, unitCubeCenter_apply]
      rcases hv i with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  calc ‖v - unitCubeCenter d‖ = Real.sqrt (‖v - unitCubeCenter d‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((d : ℝ) / 4) := by rw [hsq]
    _ = Real.sqrt d / 2 := by
        rw [Real.sqrt_div (Nat.cast_nonneg d),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- Every point $x \in [0, 1]^d$ lies within Euclidean distance $\sqrt{d}/2$ of the center
$(1/2, \dots, 1/2)$. -/
theorem norm_sub_unitCubeCenter_le_of_mem_unitCube {d : ℕ} {x : 𝔼[d]} (hx : x ∈ unitCube d) :
    ‖x - unitCubeCenter d‖ ≤ Real.sqrt d / 2 := by
  rw [mem_unitCube_iff] at hx
  have hsq : ‖x - unitCubeCenter d‖ ^ 2 ≤ (d : ℝ) / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(x - unitCubeCenter d).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨h0, h1⟩ := hx i
          rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, unitCubeCenter_apply]
          have habs : |x i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [abs_nonneg (x i - 1 / 2), sq_abs (x i - 1 / 2)]
      _ = (d : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ‖x - unitCubeCenter d‖ = Real.sqrt (‖x - unitCubeCenter d‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((d : ℝ) / 4) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d / 2 := by
        rw [Real.sqrt_div (Nat.cast_nonneg d),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- Every integer lattice sample point $k \in \mathbb{Z}^d$ has distance at least $\sqrt{d}/2$ from
the unit cube center $(1/2, \dots, 1/2)$. -/
theorem le_norm_unitCubeCenter_sub_intLatticePt (d : ℕ) (k : Fin d → ℤ) :
    Real.sqrt d / 2 ≤ ‖unitCubeCenter d - intLatticePt d k‖ := by
  have hsq : (d : ℝ) / 4 ≤ ‖unitCubeCenter d - intLatticePt d k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (d : ℝ) / 4 = ∑ _i : Fin d, (1 / 4 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin d, ‖(unitCubeCenter d - intLatticePt d k).ofLp i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, unitCubeCenter_apply, intLatticePt_apply]
            have hcases : k i ≤ 0 ∨ 1 ≤ k i := by omega
            rcases hcases with hk | hk
            · have hk' : (k i : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk
              nlinarith
            · have hk' : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk
              nlinarith
  calc Real.sqrt d / 2 = Real.sqrt ((d : ℝ) / 4) := by
        rw [Real.sqrt_div (Nat.cast_nonneg d),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    _ ≤ Real.sqrt (‖unitCubeCenter d - intLatticePt d k‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖unitCubeCenter d - intLatticePt d k‖ := Real.sqrt_sq (norm_nonneg _)

/-- Figure 1 (`d = 1`): distance from the vertex `0` to the center `1/2` of `[0, 1]` is `1/2`. -/
theorem norm_sub_unitCubeCenter_dim_one :
    IsUnitCubeVertex 1 (0 : 𝔼[1]) ∧ ‖(0 : 𝔼[1]) - unitCubeCenter 1‖ = 1 / 2 := by
  have hv : IsUnitCubeVertex 1 (0 : 𝔼[1]) := fun _ ↦ Or.inl rfl
  refine ⟨hv, ?_⟩
  simpa using norm_sub_unitCubeCenter_of_vertex hv

/-- Figure 1 (`d = 2`): distance from the vertex `(0, 0)` to `(1/2, 1/2)` is `√2 / 2`. -/
theorem norm_sub_unitCubeCenter_dim_two :
    IsUnitCubeVertex 2 (0 : 𝔼[2]) ∧ ‖(0 : 𝔼[2]) - unitCubeCenter 2‖ = Real.sqrt 2 / 2 := by
  have hv : IsUnitCubeVertex 2 (0 : 𝔼[2]) := fun _ ↦ Or.inl rfl
  refine ⟨hv, ?_⟩
  simpa using norm_sub_unitCubeCenter_of_vertex hv

/-- Figure 1 (`d = 3`) vertex `(1, 0, 1)` of `[0, 1]^3`. -/
noncomputable def figOneVertex3 : 𝔼[3] :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 1]

/-- Figure 1 (`d = 3`): distance from `(1, 0, 1)` to `(1/2, 1/2, 1/2)` is `√3 / 2`. -/
theorem norm_sub_unitCubeCenter_dim_three :
    IsUnitCubeVertex 3 figOneVertex3 ∧
      ‖figOneVertex3 - unitCubeCenter 3‖ = Real.sqrt 3 / 2 := by
  have hv : IsUnitCubeVertex 3 figOneVertex3 := fun i ↦ by
    fin_cases i <;> simp [figOneVertex3]
  refine ⟨hv, ?_⟩
  simpa using norm_sub_unitCubeCenter_of_vertex hv

end Papers.arxiv_2301_04605
