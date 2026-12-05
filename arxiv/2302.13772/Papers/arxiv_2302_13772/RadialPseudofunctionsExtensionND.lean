module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.HigherDimSobolev
public import Papers.arxiv_2302_13772.ProductEstimates

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Non-Pole Fourier Transform, Sobolev Regularity, and Fourier Products of `r^λ`

Extends the Section 7 radial pseudofunction theory of Heiko Gimperlein and Michael
Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772v2`, `main.tex`, Section 7, lines 598–640) under
standard Lean axioms: frequency-side Laplacian and quadratic multiplication
(`fourier_laplacianTempered`, `fourier_smul_norm_sq`, `smul_norm_sq_radPowTempered_of_neg_dim_lt`,
`smul_norm_sq_radPowTempered`), full non-pole Fourier transform of `r^λ`
(`fourier_radPowTempered_of_neg`, `fourier_radPowTempered_nonpole`), full Remark
`\ref{rem:HsPrpoertiesOfPseudofunctions2}` `(a)` for all non-pole `\lambda < 0`
(`rem_HsPropertiesOfPseudofunctions2_a2_of_neg`, `rem_HsPropertiesOfPseudofunctions2_a1_of_neg`,
`rem_HsPropertiesOfPseudofunctions2_of_neg`), and Fourier products and integer powers of `r^λ`
(`rem_radPow_product_nd`, `rem_radPow_pow_nd`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section RadialExtensionND

/-! ### Part 1: Frequency-side Laplacian, quadratic multiplication,
  and non-pole Fourier transform -/

private lemma hasTemperateGrowth_norm_sq_complex (n : ℕ) :
    (fun x : SpaceND n ↦ (‖x‖ ^ 2 : ℂ)).HasTemperateGrowth := by
  have hreal : (fun x : SpaceND n ↦ ‖x‖ ^ 2).HasTemperateGrowth := by
    rw [show (fun x : SpaceND n ↦ ‖x‖ ^ 2) = fun x : SpaceND n ↦ ∑ i : Fin n,
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x) *
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x) by
      ext x; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq]]
    exact Function.HasTemperateGrowth.sum fun i _ ↦
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth.mul
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
  convert Complex.ofRealCLM.hasTemperateGrowth.comp hreal using 1; ext x; simp

private lemma hasTemperateGrowth_neg_four_pi_sq_norm_sq (n : ℕ) :
    (fun ξ : SpaceND n ↦ (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ))).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const (-4 * (Real.pi : ℂ) ^ 2)).mul
    (hasTemperateGrowth_norm_sq_complex n)

private lemma smulLeftCLM_neg_four_pi_sq_norm_sq (n : ℕ) (u : 𝓢'(SpaceND n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : SpaceND n ↦ (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ))) u =
      (-4 * (Real.pi : ℂ) ^ 2) •
        TemperedDistribution.smulLeftCLM ℂ (fun ξ : SpaceND n ↦ (‖ξ‖ ^ 2 : ℂ)) u := by
  ext φ; simp only [TemperedDistribution.smulLeftCLM_apply_apply, smul_apply]
  rw [← map_smul]; congr 1; ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_neg_four_pi_sq_norm_sq n),
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_norm_sq_complex n)]
  simp only [smul_eq_mul]; ring

private lemma laplacianTempered_smul (n : ℕ) (c : ℂ) (u : 𝓢'(SpaceND n, ℂ)) :
    laplacianTempered n (c • u) = c • laplacianTempered n u := by
  ext φ
  rw [laplacianTempered_def, laplacianTempered_def, smul_apply, sum_apply, sum_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [TemperedDistribution.lineDerivOp_apply_apply]

private lemma fourier_tempered_smul (n : ℕ) (c : ℂ) (u : 𝓢'(SpaceND n, ℂ)) :
    𝓕 (c • u) = c • 𝓕 u := (fourierEquiv ℂ (𝓢'(SpaceND n, ℂ))).map_smul c u

private lemma fourier_tempered_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → 𝓢'(SpaceND n, ℂ)) :
    𝓕 (∑ i ∈ s, f i) = ∑ i ∈ s, 𝓕 (f i) := map_sum (fourierEquiv ℂ (𝓢'(SpaceND n, ℂ))) f s

private lemma hasTemperateGrowth_inner_single_complex (n : ℕ) (i : Fin n) :
    (fun x : SpaceND n ↦ ((⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℝ) : ℂ)).HasTemperateGrowth := by
  rw [show (fun x : SpaceND n ↦ ((⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℝ) : ℂ)) =
      fun x : SpaceND n ↦ Complex.ofRealCLM (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x) by
    ext x; simp [real_inner_comm]]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth

private lemma sum_inner_sq_smulLeftCLM (n : ℕ) (φ : 𝓢(SpaceND n, ℂ)) :
    (∑ i : Fin n, (-4 * (Real.pi : ℂ) ^ 2) •
      SchwartzMap.smulLeftCLM ℂ (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ))
        (SchwartzMap.smulLeftCLM ℂ
          (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) φ)) =
      SchwartzMap.smulLeftCLM ℂ
        (fun ξ : SpaceND n ↦ (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ))) φ := by
  ext ξ; simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_neg_four_pi_sq_norm_sq n)]
  have hterm : ∀ i : Fin n,
      SchwartzMap.smulLeftCLM ℂ (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ))
        (SchwartzMap.smulLeftCLM ℂ
          (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) φ) ξ =
        (((ξ i) ^ 2 : ℝ) : ℂ) * φ ξ := fun i ↦ by
    have htg := hasTemperateGrowth_inner_single_complex n i
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial]; push_cast; ring
  simp_rw [hterm]
  have hnorm_sq : (∑ i : Fin n, (ξ i) ^ 2) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [smul_eq_mul, show (‖ξ‖ ^ 2 : ℂ) = (((∑ i : Fin n, (ξ i) ^ 2 : ℝ)) : ℂ) by
      rw [hnorm_sq]; push_cast; rfl,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Frequency-side distributional Laplacian identity:
`\mathcal{F}(\Delta u) = -4\pi^2 |\xi|^2 \mathcal{F}(u)` in `𝓢'(ℝ^n, ℂ)`. -/
theorem fourier_laplacianTempered (n : ℕ) (u : 𝓢'(SpaceND n, ℂ)) :
    𝓕 (laplacianTempered n u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : SpaceND n ↦ (-4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ))) (𝓕 u) := by
  ext φ
  rw [laplacianTempered_def, fourier_tempered_sum, sum_apply,
    TemperedDistribution.smulLeftCLM_apply_apply]
  have hterm : ∀ i : Fin n,
      (𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single i (1 : ℝ)} u))) φ =
        (𝓕 u) ((-4 * (Real.pi : ℂ) ^ 2) •
          SchwartzMap.smulLeftCLM ℂ
            (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ))
            (SchwartzMap.smulLeftCLM ℂ
              (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) φ)) := fun i ↦ by
    rw [TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.fourier_lineDerivOp_eq]
    simp only [map_smul, smul_apply, smul_eq_mul, TemperedDistribution.smulLeftCLM_apply_apply]
    rw [← mul_assoc]; congr 1; ring_nf; simp [Complex.I_sq]
  simp_rw [hterm]; rw [← map_sum (𝓕 u), sum_inner_sq_smulLeftCLM n φ]

/-- Dual frequency-side identity for multiplication by `|x|^2`:
`\mathcal{F}(|x|^2 u) = -(4\pi^2)^{-1} \Delta \mathcal{F}(u)` in `𝓢'(ℝ^n, ℂ)`. -/
theorem fourier_smul_norm_sq (n : ℕ) (u : 𝓢'(SpaceND n, ℂ)) :
    𝓕 (TemperedDistribution.smulLeftCLM ℂ (fun x : SpaceND n ↦ (‖x‖ ^ 2 : ℂ)) u) =
      (-(1 / (4 * (Real.pi : ℂ) ^ 2))) • laplacianTempered n (𝓕 u) := by
  have hlap : laplacianTempered n (𝓕 u) =
      (-4 * (Real.pi : ℂ) ^ 2) •
        𝓕 (TemperedDistribution.smulLeftCLM ℂ (fun x : SpaceND n ↦ (‖x‖ ^ 2 : ℂ)) u) := by
    rw [← fourier_tempered_smul, ← smulLeftCLM_neg_four_pi_sq_norm_sq, laplacianTempered_def]
    simp_rw [TemperedDistribution.lineDerivOp_fourier_eq]
    rw [← fourier_tempered_sum]; congr 1; ext φ
    simp only [sum_apply, smul_apply, map_smul, TemperedDistribution.smulLeftCLM_apply_apply,
      smul_eq_mul]
    have hc : (-(2 * (Real.pi : ℂ) * Complex.I)) * (-(2 * (Real.pi : ℂ) * Complex.I)) =
        -4 * (Real.pi : ℂ) ^ 2 := by ring_nf; simp [Complex.I_sq]
    have hterm : ∀ i : Fin n, (-(2 * (Real.pi : ℂ) * Complex.I)) *
        ((-(2 * (Real.pi : ℂ) * Complex.I)) * u (SchwartzMap.smulLeftCLM ℂ
          (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ))
          (SchwartzMap.smulLeftCLM ℂ
            (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) φ))) =
        u ((-4 * (Real.pi : ℂ) ^ 2) • SchwartzMap.smulLeftCLM ℂ
          (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ))
          (SchwartzMap.smulLeftCLM ℂ
            (fun x : SpaceND n ↦ (⟪x, EuclideanSpace.single i (1 : ℝ)⟫ : ℂ)) φ)) := fun i ↦ by
      rw [map_smul, smul_eq_mul, ← mul_assoc, hc]
    simp_rw [hterm]; rw [← map_sum u, sum_inner_sq_smulLeftCLM n φ]
  have hpi : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rw [hlap, smul_smul, show (-(1 / (4 * (Real.pi : ℂ) ^ 2))) * (-4 * (Real.pi : ℂ) ^ 2) = 1 by
    field_simp [hpi], one_smul]

/-- For `1 ≤ n` and `-(n : ℝ) < μ`, multiplying `r^μ` by `|x|^2` yields `r^{μ + 2}`. -/
theorem smul_norm_sq_radPowTempered_of_neg_dim_lt {n : ℕ} (hn : 1 ≤ n) {μ : ℝ}
    (hμ : -(n : ℝ) < μ) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : SpaceND n ↦ (‖x‖ ^ 2 : ℂ))
        (radPowTempered n μ) =
      radPowTempered n (μ + 2) := by
  rw [radPowTempered_eq_of_neg_dim_lt hn hμ, radPowTempered_eq_of_neg_dim_lt hn (by linarith)]
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, temperedOfPolyLocInt_apply,
    temperedOfPolyLocInt_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_spaceND hn] with x hx
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_norm_sq_complex n), smul_eq_mul,
    radPowFun_of_ne_zero (μ : ℂ) hx, radPowFun_of_ne_zero ((μ + 2 : ℝ) : ℂ) hx,
    ← Complex.ofReal_cpow (norm_nonneg x), ← Complex.ofReal_cpow (norm_nonneg x),
    Real.rpow_add (norm_pos_iff.mpr hx), Real.rpow_two]; push_cast; ring

private def radPowFourierConstExt (n : ℕ) (lam : ℝ) : ℂ :=
  ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
    (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) / Complex.Gamma ((-lam / 2 : ℝ)))

private lemma radPowFourierConstExt_ne_zero_of_neg {n : ℕ} {lam : ℝ}
    (hlam_neg : lam < 0) (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) :
    radPowFourierConstExt n lam ≠ 0 := by
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hGa : Complex.Gamma ((-lam / 2 : ℝ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGb : Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    exact hpole k (by linarith)
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)) (div_ne_zero hGb hGa)

private lemma radPowFourierConstExt_step_neg {n : ℕ} {lam : ℝ}
    (hlam_lt : lam < -(n : ℝ)) (hn : 2 ≤ n) :
    ((((lam + 2) * (lam + (n : ℝ)) : ℝ) : ℂ)⁻¹) * (-4 * (Real.pi : ℂ) ^ 2) *
        radPowFourierConstExt n (lam + 2) =
      radPowFourierConstExt n lam := by
  have hpi_ne : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let a : ℂ := (((lam + (n : ℝ)) / 2 : ℝ) : ℂ); let b : ℂ := ((-(lam + 2) / 2 : ℝ) : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hG1 : Complex.Gamma ((((lam + 2) + (n : ℝ)) / 2 : ℝ)) =
      a * Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) := by
    rw [show ((((lam + 2) + (n : ℝ)) / 2 : ℝ) : ℂ) = a + 1 by dsimp [a]; push_cast; ring]
    exact Complex.Gamma_add_one a ha_ne
  have hG2 : Complex.Gamma ((-lam / 2 : ℝ)) = b * Complex.Gamma ((-(lam + 2) / 2 : ℝ)) := by
    rw [show ((-lam / 2 : ℝ) : ℂ) = b + 1 by dsimp [b]; push_cast; ring]
    exact Complex.Gamma_add_one b hb
  have hG2_ne : Complex.Gamma ((-(lam + 2) / 2 : ℝ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi_pow : ((Real.pi : ℝ) : ℂ) ^ 2 *
      ((Real.pi : ℝ) : ℂ) ^ (-((lam + 2 : ℝ) : ℂ) - (n : ℝ) / 2) =
      ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) := by
    rw [← Complex.cpow_natCast ((Real.pi : ℝ) : ℂ) 2, ← Complex.cpow_add _ _ hpi_ne]
    congr 1; push_cast; ring
  have hprod_eq : (((lam + 2) * (lam + (n : ℝ)) : ℝ) : ℂ) = -4 * a * b := by
    dsimp [a, b]; push_cast; ring
  dsimp only [radPowFourierConstExt]; rw [hG1, hG2, ← hpi_pow, hprod_eq]
  set g1 := Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ))
  set g2 := Complex.Gamma ((-(lam + 2) / 2 : ℝ))
  field_simp [hG2_ne, hb, ha_ne]

/-- Distributional Fourier transform of `r^λ` for all non-pole `λ < 0` on `ℝ^n` (`n ≥ 2`). -/
theorem fourier_radPowTempered_of_neg {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam_neg : lam < 0) (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) :
    𝓕 (radPowTempered n lam) =
      (((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
        (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) /
          Complex.Gamma ((-lam / 2 : ℝ)))) •
        radPowTempered n (-lam - (n : ℝ)) := by
  have hmain : ∀ m : ℕ, ∀ lam : ℝ, lam < 0 → (∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) →
      -(n : ℝ) - 2 * (m : ℝ) < lam →
      𝓕 (radPowTempered n lam) =
        radPowFourierConstExt n lam • radPowTempered n (-lam - (n : ℝ)) := by
    intro m; induction m with
    | zero =>
      intro lam hlam_neg _ hgt
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hgt
      exact fourier_radPowTempered (by omega) hgt hlam_neg
    | succ m ih =>
      intro lam hlam_neg hpole hgt
      by_cases hbase : -(n : ℝ) < lam
      · exact fourier_radPowTempered (by omega) hbase hlam_neg
      · push Not at hbase
        have hlam_lt : lam < -(n : ℝ) := lt_of_le_of_ne hbase (by simpa using hpole 0)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hih := ih (lam + 2) (by linarith)
          (fun k hk ↦ hpole (k + 1) (by push_cast; linarith)) (by push_cast at hgt; linarith)
        rw [radPowTempered_eq_inv_smul_laplacian (by omega) hbase (by omega) hpole,
          fourier_tempered_smul, fourier_laplacianTempered, hih, map_smul,
          smulLeftCLM_neg_four_pi_sq_norm_sq,
          smul_norm_sq_radPowTempered_of_neg_dim_lt (by omega) (by linarith),
          show -(lam + 2) - (n : ℝ) + 2 = -lam - (n : ℝ) by ring, smul_smul, smul_smul]
        congr 1; rw [← radPowFourierConstExt_step_neg hlam_lt hn]; ring
  obtain ⟨m, hm⟩ := exists_nat_gt ((-lam - (n : ℝ)) / 2)
  exact hmain m lam hlam_neg hpole (by linarith)

private lemma radPowFourierConstExt_step_pos {n : ℕ} {lam : ℝ}
    (hlam_pos : 0 < lam) (hn : 2 ≤ n) (hpole_pos : ∀ k : ℕ, lam ≠ 2 * (k : ℝ)) :
    (-(1 / (4 * (Real.pi : ℂ) ^ 2))) * radPowFourierConstExt n (lam - 2) *
        (((-(lam - 2) - (n : ℝ)) * (-(lam - 2) - (n : ℝ) + (n : ℝ) - 2) : ℝ) : ℂ) =
      radPowFourierConstExt n lam := by
  have hpi_ne : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let a : ℂ := ((((lam - 2) + (n : ℝ)) / 2 : ℝ) : ℂ); let b : ℂ := ((-lam / 2 : ℝ) : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hG1 : Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) =
      a * Complex.Gamma ((((lam - 2) + (n : ℝ)) / 2 : ℝ)) := by
    rw [show (((lam + (n : ℝ)) / 2 : ℝ) : ℂ) = a + 1 by dsimp [a]; push_cast; ring]
    exact Complex.Gamma_add_one a (Complex.ofReal_ne_zero.mpr (by linarith))
  have hG2 : Complex.Gamma ((-(lam - 2) / 2 : ℝ)) = b * Complex.Gamma ((-lam / 2 : ℝ)) := by
    rw [show ((-(lam - 2) / 2 : ℝ) : ℂ) = b + 1 by dsimp [b]; push_cast; ring]
    exact Complex.Gamma_add_one b hb
  have hG0_ne : Complex.Gamma ((-lam / 2 : ℝ)) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    exact hpole_pos k (by linarith)
  have hpi_pow : ((Real.pi : ℝ) : ℂ) ^ (-((lam - 2 : ℝ) : ℂ) - (n : ℝ) / 2) /
      ((Real.pi : ℝ) : ℂ) ^ 2 = ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) := by
    rw [← Complex.cpow_natCast ((Real.pi : ℝ) : ℂ) 2, ← Complex.cpow_sub _ _ hpi_ne]
    congr 1; push_cast; ring
  have hprod_eq :
      (((-(lam - 2) - (n : ℝ)) * (-(lam - 2) - (n : ℝ) + (n : ℝ) - 2) : ℝ) : ℂ) = -4 * a * b := by
    dsimp [a, b]; push_cast; ring
  dsimp only [radPowFourierConstExt]; rw [hG1, hG2, ← hpi_pow, hprod_eq]
  set g1 := Complex.Gamma (((lam - 2 + (n : ℝ)) / 2 : ℝ))
  set g0 := Complex.Gamma ((-lam / 2 : ℝ))
  field_simp [hpi_ne, hb, hG0_ne]

/-- Distributional Fourier transform of `r^λ` for all `λ ∈ ℝ` with `λ ≠ -n - 2k` and
`λ ≠ 2k` (`k ∈ ℕ`) on `ℝ^n` (`n ≥ 2`). -/
theorem fourier_radPowTempered_nonpole {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hpole_neg : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ))
    (hpole_pos : ∀ k : ℕ, lam ≠ 2 * (k : ℝ)) :
    𝓕 (radPowTempered n lam) =
      (((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
        (Complex.Gamma (((lam + (n : ℝ)) / 2 : ℝ)) /
          Complex.Gamma ((-lam / 2 : ℝ)))) •
        radPowTempered n (-lam - (n : ℝ)) := by
  have hmain : ∀ m : ℕ, ∀ lam : ℝ, (∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) →
      (∀ k : ℕ, lam ≠ 2 * (k : ℝ)) → lam < 2 * (m : ℝ) →
      𝓕 (radPowTempered n lam) =
        radPowFourierConstExt n lam • radPowTempered n (-lam - (n : ℝ)) := by
    intro m; induction m with
    | zero =>
      intro lam hpole_neg _ hlt
      exact fourier_radPowTempered_of_neg hn (by simpa using hlt) hpole_neg
    | succ m ih =>
      intro lam hpole_neg hpole_pos hlt
      by_cases hneg : lam < 0
      · exact fourier_radPowTempered_of_neg hn hneg hpole_neg
      · push Not at hneg
        have hlam_pos : 0 < lam := lt_of_le_of_ne hneg (Ne.symm (by simpa using hpole_pos 0))
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hih := ih (lam - 2)
          (fun k hk ↦ by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
          (fun k hk ↦ hpole_pos (k + 1) (by push_cast; linarith)) (by push_cast at hlt; linarith)
        have hsmul : radPowTempered n lam = TemperedDistribution.smulLeftCLM ℂ
            (fun x : SpaceND n ↦ (‖x‖ ^ 2 : ℂ)) (radPowTempered n (lam - 2)) := by
          simpa [sub_add_cancel] using
            (smul_norm_sq_radPowTempered_of_neg_dim_lt (by omega)
              (by linarith : -(n : ℝ) < lam - 2)).symm
        rw [hsmul, fourier_smul_norm_sq, hih, laplacianTempered_smul,
          laplacian_radPowTempered (by omega)
            (fun k hk ↦ hpole_pos (k + 1) (by push_cast; linarith))
            (fun k hk ↦ hpole_pos k (by linarith)),
          show -(lam - 2) - (n : ℝ) - 2 = -lam - (n : ℝ) by ring, smul_smul, smul_smul]
        congr 1; exact radPowFourierConstExt_step_pos hlam_pos hn hpole_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (lam / 2)
  exact hmain m lam hpole_neg hpole_pos (by linarith)

/-- For `2 ≤ n` and every non-pole `μ` (`∀ k : ℕ, μ ≠ -n - 2k`), multiplying `r^μ` by `|x|^2`
equals `r^{μ + 2}` in `𝓢'(ℝ^n, ℂ)`. -/
theorem smul_norm_sq_radPowTempered {n : ℕ} (hn : 2 ≤ n) {μ : ℝ}
    (hpole : ∀ k : ℕ, μ ≠ -(n : ℝ) - 2 * (k : ℝ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : SpaceND n ↦ (‖x‖ ^ 2 : ℂ))
        (radPowTempered n μ) =
      radPowTempered n (μ + 2) := by
  by_cases hgt : -(n : ℝ) < μ
  · exact smul_norm_sq_radPowTempered_of_neg_dim_lt (by omega) hgt
  · push Not at hgt
    have hμ_lt : μ < -(n : ℝ) := lt_of_le_of_ne hgt (by simpa using hpole 0)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    apply (fourierEquiv ℂ (𝓢'(SpaceND n, ℂ))).injective
    change 𝓕 (TemperedDistribution.smulLeftCLM ℂ (fun x : SpaceND n ↦ (‖x‖ ^ 2 : ℂ))
        (radPowTempered n μ)) = 𝓕 (radPowTempered n (μ + 2))
    rw [fourier_smul_norm_sq, fourier_radPowTempered_of_neg hn (by linarith) hpole,
      fourier_radPowTempered_of_neg hn (by linarith)
        (fun k hk ↦ hpole (k + 1) (by push_cast; linarith))]
    change (-(1 / (4 * (Real.pi : ℂ) ^ 2))) •
        laplacianTempered n (radPowFourierConstExt n μ • radPowTempered n (-μ - (n : ℝ))) =
      radPowFourierConstExt n (μ + 2) • radPowTempered n (-(μ + 2) - (n : ℝ))
    rw [laplacianTempered_smul, laplacian_radPowTempered (by omega)
        (fun k hk ↦ by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
        (fun k hk ↦ by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith),
      show -μ - (n : ℝ) - 2 = -(μ + 2) - (n : ℝ) by ring, smul_smul, smul_smul]
    congr 1; rw [← radPowFourierConstExt_step_neg hμ_lt hn,
      show (((-μ - (n : ℝ)) * (-μ - (n : ℝ) + (n : ℝ) - 2) : ℝ) : ℂ) =
        (((μ + 2) * (μ + (n : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    have hfac_ne : (((μ + 2) * (μ + (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by linarith) (by linarith))
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', hfac_ne]

/-! ### Part 2: Sobolev regularity of `r^λ` for all non-pole `λ < 0` -/

private lemma rpow_one_add_sq_ge {x r : ℝ} (hx : 1 ≤ x) :
    min 1 (2 ^ r) * x ^ (2 * r) ≤ (1 + x ^ 2) ^ r := by
  have hx0 : 0 ≤ x := by linarith
  have hsq : (x ^ 2) ^ r = x ^ (2 * r) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0, Nat.cast_ofNat]
  by_cases hr : 0 ≤ r
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg hx0 _) (min_le_left _ _)).trans
      (hsq ▸ Real.rpow_le_rpow (sq_nonneg _) (by linarith) hr)
  · have h := Real.rpow_le_rpow_of_nonpos (by positivity) (show 1 + x ^ 2 ≤ 2 * x ^ 2 by nlinarith)
      (not_le.mp hr).le
    rw [Real.mul_rpow zero_le_two (sq_nonneg x), hsq] at h
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx0 _)).trans h

private lemma rpow_one_add_sq_le {x r : ℝ} (hx : 1 ≤ x) :
    (1 + x ^ 2) ^ r ≤ max 1 (2 ^ r) * x ^ (2 * r) := by
  have hx0 : 0 ≤ x := by linarith
  have hsq : (x ^ 2) ^ r = x ^ (2 * r) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0, Nat.cast_ofNat]
  by_cases hr : 0 ≤ r
  · have h := Real.rpow_le_rpow (by positivity) (show 1 + x ^ 2 ≤ 2 * x ^ 2 by nlinarith) hr
    rw [Real.mul_rpow zero_le_two (sq_nonneg x), hsq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0 _))
  · have h1 : (1 + x ^ 2) ^ r ≤ x ^ (2 * r) :=
      hsq ▸ Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (by linarith)) (by linarith)
        (not_le.mp hr).le
    exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0 _) (le_max_left _ _))

private lemma memSobolev_of_continuous_fourierRep {n : ℕ} (hn : 1 ≤ n)
    {u : 𝓢'(SpaceND n, ℂ)} {h : SpaceND n → ℂ} {s α C : ℝ}
    (hh_cont : Continuous h)
    (hh_rep : ∀ φ : 𝓢(SpaceND n, ℂ), (𝓕 u) φ = ∫ ξ : SpaceND n, φ ξ • h ξ)
    (hupper : ∀ ξ : SpaceND n, ‖h ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (α / 2))
    (hs : 2 * (s + α) < -(n : ℝ)) : u.MemSobolev s 2 := by
  have := nontrivial_spaceND hn
  rw [memSobolev_two_iff_exists_fourier_fun]
  refine ⟨h, fun K hK ↦ ?_, hh_rep, ?_⟩
  · obtain ⟨M_K, hM_K⟩ := hK.exists_bound_of_continuousOn hh_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact MemLp.of_bound hh_cont.aestronglyMeasurable (max M_K 0)
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ (hM_K x hx).trans (le_max_left _ _))
  · have hcont_wt : Continuous (fun ξ : SpaceND n ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • h ξ) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun ξ ↦ Or.inl (by dsimp; positivity)).smul hh_cont
    rw [memLp_two_iff_integrable_sq_norm hcont_wt.aestronglyMeasurable,
      ← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : SpaceND n) 1)]
    refine IntegrableOn.union
      ((hcont_wt.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)) ?_
    have hint_rpow : IntegrableOn (fun ξ : SpaceND n ↦ ‖ξ‖ ^ (2 * (s + α)))
        (Metric.closedBall (0 : SpaceND n) 1)ᶜ :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := SpaceND n) (R := 1)
        zero_lt_one).mpr (by rw [finrank_euclideanSpace_fin]; exact hs)
    refine (hint_rpow.const_mul (C ^ 2 * max 1 (2 ^ (s + α)))).mono'
      (hcont_wt.norm.pow 2).aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_closedBall.compl]
    refine .of_forall fun ξ hξ ↦ ?_
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      Real.rpow_div_two_sq (by positivity)]
    have hsq : ‖h ξ‖ ^ 2 ≤ C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ α := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hupper ξ) 2
      rwa [mul_pow, Real.rpow_div_two_sq (by positivity)] at this
    have hwt := rpow_one_add_sq_le (r := s + α) hξ.le
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤
      1 + ‖ξ‖ ^ 2) s)
    rw [← mul_assoc, mul_comm ((1 + ‖ξ‖ ^ 2) ^ s) (C ^ 2), mul_assoc,
      ← Real.rpow_add (by positivity)] at hmul
    nlinarith [sq_nonneg C]

private lemma lt_of_memSobolev_continuous_lower {n : ℕ} (hn : 1 ≤ n)
    {u : 𝓢'(SpaceND n, ℂ)} {h : SpaceND n → ℂ} {s α M C_low : ℝ}
    (hsob : u.MemSobolev s 2) (hh_cont : Continuous h)
    (hh_rep : ∀ φ : 𝓢(SpaceND n, ℂ), (𝓕 u) φ = ∫ ξ : SpaceND n, φ ξ • h ξ)
    (hM : 1 ≤ M) (hC : 0 < C_low)
    (hlow : ∀ ξ : SpaceND n, M ≤ ‖ξ‖ → C_low * ‖ξ‖ ^ α ≤ ‖h ξ‖) :
    2 * s + 2 * α < -(n : ℝ) := by
  have := nontrivial_spaceND hn
  rw [memSobolev_two_iff_exists_fourier_fun] at hsob
  obtain ⟨g, hg_loc, hg_rep, hg_L2⟩ := hsob
  have hae : g =ᵐ[volume] h := by
    have hg_loc_int : LocallyIntegrable g volume := fun x ↦ by
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 1)) :=
        ⟨by simp [(isCompact_closedBall x 1).measure_lt_top]⟩
      exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
        (hg_loc _ (isCompact_closedBall x 1)).integrable one_le_two⟩
    refine ae_eq_of_integral_contDiff_smul_eq hg_loc_int hh_cont.locallyIntegrable
      fun ψ hψ hψc ↦ ?_
    let ψs : 𝓢(SpaceND n, ℂ) :=
      (hψc.comp_left rfl).toSchwartzMap ((Complex.ofRealCLM.contDiff).comp hψ)
    simpa [ψs, HasCompactSupport.toSchwartzMap_toFun] using (hg_rep ψs).symm.trans (hh_rep ψs)
  have hL2' : MemLp (fun ξ : SpaceND n ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • h ξ) 2 volume :=
    hg_L2.ae_eq (hae.mono fun ξ hξ ↦ by simp [hξ])
  let m0 : ℝ := min 1 (2 ^ s)
  have hm0 : 0 < m0 := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two s)
  have hint_compl : IntegrableOn (fun ξ : SpaceND n ↦ ‖ξ‖ ^ (2 * s + 2 * α))
      (Metric.closedBall (0 : SpaceND n) M)ᶜ := by
    refine (((memLp_two_iff_integrable_sq_norm hL2'.aestronglyMeasurable).mp
      hL2').integrableOn.const_mul (m0 * C_low ^ 2)⁻¹).mono'
      (measurable_norm.pow_const _).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_closedBall.compl]
    refine .of_forall fun ξ hξ ↦ ?_
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      le_inv_mul_iff₀ (by positivity), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow,
      Real.rpow_div_two_sq (by positivity), Real.rpow_add (by linarith)]
    have hwt := rpow_one_add_sq_ge (r := s) (by linarith : (1 : ℝ) ≤ ‖ξ‖)
    have hsq : C_low ^ 2 * ‖ξ‖ ^ (2 * α) ≤ ‖h ξ‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (hlow ξ hξ.le) 2
      rwa [mul_pow, ← Real.rpow_natCast (‖ξ‖ ^ α) 2, ← Real.rpow_mul (norm_nonneg ξ),
        Nat.cast_ofNat, mul_comm α 2] at this
    calc m0 * C_low ^ 2 * (‖ξ‖ ^ (2 * s) * ‖ξ‖ ^ (2 * α))
        = (m0 * ‖ξ‖ ^ (2 * s)) * (C_low ^ 2 * ‖ξ‖ ^ (2 * α)) := by ring
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ s * ‖h ξ‖ ^ 2 := by gcongr
  rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := SpaceND n) (R := M)
    (by linarith), finrank_euclideanSpace_fin] at hint_compl
  exact hint_compl

private lemma rpow_add_le_two_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) :
    (a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (max a b) ^ α ≤ a ^ α + b ^ α := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha α]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb α]
  exact ((Real.rpow_le_rpow (by linarith) h1 hα.le).trans_eq
    (Real.mul_rpow zero_le_two (ha.trans (le_max_left _ _)))).trans
    (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two α))

private lemma norm_sub_rpow_le_of_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (ξ t : SpaceND n) :
    ‖ξ - t‖ ^ α ≤ 2 ^ α * (‖ξ‖ ^ α + ‖t‖ ^ α) :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le ξ t) hα.le).trans
    (rpow_add_le_two_rpow (norm_nonneg _) (norm_nonneg _) hα)

private lemma radPowFun_eq_ofReal_rpow_of_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (x : SpaceND n) :
    radPowFun n (α : ℂ) x = ((‖x‖ ^ α : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · rw [hx, radPowFun_zero, norm_zero, Real.zero_rpow hα.ne', Complex.ofReal_zero]
  · rw [radPowFun_of_ne_zero (α : ℂ) hx, ← Complex.ofReal_cpow (norm_nonneg x)]

private lemma integrable_schwartz_norm_rpow_of_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (φ : 𝓢(SpaceND n, ℂ)) : Integrable (fun t : SpaceND n ↦ ‖φ t‖ * ‖t‖ ^ α) volume :=
  (integrable_schwartz_mul_of_isPolyLocInt_nd (isPolyLocInt_radPowFun hn (lam := (α : ℂ))
    (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])) φ).norm.congr (.of_forall fun t ↦ by
      dsimp only; rw [norm_mul, radPowFun_eq_ofReal_rpow_of_pos hα t, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg t) α)])

private lemma integrable_schwartz_mul_rpow_sub_of_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (φ : 𝓢(SpaceND n, ℂ)) (ξ : SpaceND n) :
    Integrable (fun t : SpaceND n ↦ φ t * ((‖ξ - t‖ ^ α : ℝ) : ℂ)) volume := by
  refine (((φ.integrable.norm.const_mul (‖ξ‖ ^ α)).add
    (integrable_schwartz_norm_rpow_of_pos hn hα φ)).const_mul (2 ^ α)).mono'
    ((φ.continuous.mul (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).norm.rpow_const
        fun _ ↦ Or.inr hα.le))).aestronglyMeasurable) (.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  dsimp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left (norm_sub_rpow_le_of_pos hα ξ t) (norm_nonneg (φ t))]

private def radPowPosConvRep (n : ℕ) (lam : ℝ) (ψ : 𝓢(SpaceND n, ℂ)) (ξ : SpaceND n) : ℂ :=
  radPowFourierConstExt n lam *
    ∫ t : SpaceND n, (𝓕 ψ) t * ((‖ξ - t‖ ^ (-lam - (n : ℝ)) : ℝ) : ℂ)

private lemma radPowPosConvRep_pair {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam_lt : lam < -(n : ℝ)) (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ))
    (ψ η : 𝓢(SpaceND n, ℂ)) :
    (𝓕 (TemperedDistribution.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (radPowTempered n lam))) η =
      ∫ ξ : SpaceND n, η ξ • radPowPosConvRep n lam ψ ξ := by
  have h1n : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let α : ℝ := -lam - (n : ℝ)
  have hα : 0 < α := by dsimp [α]; linarith
  let χ : 𝓢(SpaceND n, ℂ) := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (𝓕 η))
  have hχ_val : ∀ x : SpaceND n, χ x = ∫ t : SpaceND n, (𝓕 ψ) t * η (x + t) := fun x ↦ by
    have h1 : χ x =
        𝓕 (SchwartzMap.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (𝓕 η) : SpaceND n → ℂ) (-x) := by
      simpa [χ, SchwartzMap.fourierInv_coe] using Real.fourierInv_eq_fourier_neg
        (SchwartzMap.smulLeftCLM ℂ (ψ : SpaceND n → ℂ) (𝓕 η) : SpaceND n → ℂ) x
    rw [h1, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_smulLeftCLM_apply]
    congr 1; ext t
    have h := Real.fourierInv_eq_fourier_neg ((𝓕 η : 𝓢(SpaceND n, ℂ)) : SpaceND n → ℂ) (x + t)
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq,
      ← SchwartzMap.fourier_coe] at h
    have hη_inv : (𝓕 (𝓕 η)) (-x - t) = η (x + t) := by
      simpa [neg_add, sub_eq_add_neg, add_comm] using h.symm
    rw [hη_inv, smul_eq_mul]
  have hstep1 : (𝓕 (TemperedDistribution.smulLeftCLM ℂ (ψ : SpaceND n → ℂ)
      (radPowTempered n lam))) η = (𝓕 (radPowTempered n lam)) χ := by
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.fourier_apply]
    congr 1; exact (FourierTransform.fourier_fourierInv_eq _).symm
  rw [hstep1, fourier_radPowTempered_of_neg hn (by linarith) hpole,
    radPowTempered_eq_of_neg_dim_lt h1n (by linarith : -(n : ℝ) < α),
    smul_apply, temperedOfPolyLocInt_apply, smul_eq_mul]
  change radPowFourierConstExt n lam * ∫ x : SpaceND n, χ x * radPowFun n (α : ℂ) x = _
  simp_rw [hχ_val, radPowFun_eq_ofReal_rpow_of_pos hα]
  have hjoint2 : Integrable (fun p : SpaceND n × SpaceND n ↦
      η p.2 * ((𝓕 ψ) p.1 * ((‖p.2 - p.1‖ ^ α : ℝ) : ℂ))) (volume.prod volume) := by
    have hcont : Continuous (fun p : SpaceND n × SpaceND n ↦
        η p.2 * ((𝓕 ψ) p.1 * ((‖p.2 - p.1‖ ^ α : ℝ) : ℂ))) :=
      (η.continuous.comp continuous_snd).mul (((𝓕 ψ).continuous.comp continuous_fst).mul
        (Complex.continuous_ofReal.comp
          ((continuous_snd.sub continuous_fst).norm.rpow_const fun _ ↦ Or.inr hα.le)))
    refine (((((𝓕 ψ).integrable (μ := volume)).norm.mul_prod
        (integrable_schwartz_norm_rpow_of_pos h1n hα η)).add
      ((integrable_schwartz_norm_rpow_of_pos h1n hα (𝓕 ψ)).mul_prod
        (η.integrable (μ := volume)).norm)).const_mul (2 ^ α)).mono'
      hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    dsimp only [Pi.add_apply]
    have htri := mul_le_mul_of_nonneg_left (norm_sub_rpow_le_of_pos hα p.2 p.1)
      (mul_nonneg (norm_nonneg (η p.2)) (norm_nonneg ((𝓕 ψ) p.1)))
    linarith
  let e : SpaceND n × SpaceND n ≃ᵐ SpaceND n × SpaceND n :=
    { toFun := fun p ↦ (p.2, p.1 + p.2), invFun := fun q ↦ (q.2 - q.1, q.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      measurable_toFun := measurable_snd.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_fst }
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    ⟨e.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply_symm (e.measurable hs),
        Measure.prod_apply hs]
      exact lintegral_congr fun t ↦ measure_preimage_add_right volume t (Prod.mk t ⁻¹' s)⟩
  have hjoint : Integrable (fun p : SpaceND n × SpaceND n ↦
      ((𝓕 ψ) p.2 * η (p.1 + p.2)) * ((‖p.1‖ ^ α : ℝ) : ℂ)) (volume.prod volume) :=
    ((he_mp.integrable_comp_emb e.measurableEmbedding).mpr hjoint2).congr (.of_forall fun p ↦ by
      dsimp only [Function.comp_apply, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [add_sub_cancel_right]; ring)
  have hstep2 : (∫ x : SpaceND n, (∫ t : SpaceND n, (𝓕 ψ) t * η (x + t)) * ((‖x‖ ^ α : ℝ) : ℂ)) =
      ∫ t : SpaceND n, ∫ ξ : SpaceND n, η ξ * ((𝓕 ψ) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ)) := by
    simp_rw [← integral_mul_const]; rw [integral_integral_swap hjoint]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hsh := integral_add_right_eq_self (μ := volume)
      (fun ξ : SpaceND n ↦ ((𝓕 ψ) t * η ξ) * ((‖ξ - t‖ ^ α : ℝ) : ℂ)) t
    simp only [add_sub_cancel_right] at hsh
    dsimp only; rw [hsh]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hstep2, integral_integral_swap hjoint2, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only [radPowPosConvRep]; rw [smul_eq_mul, integral_const_mul]; ring)

private lemma continuous_radPowPosConvRep {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_lt : lam < -(n : ℝ)) (ψ : 𝓢(SpaceND n, ℂ)) :
    Continuous (radPowPosConvRep n lam ψ) := by
  let α : ℝ := -lam - (n : ℝ)
  have hα : 0 < α := by dsimp [α]; linarith
  change Continuous (fun ξ : SpaceND n ↦ radPowFourierConstExt n lam *
    ∫ t : SpaceND n, (𝓕 ψ) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ))
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun ξ₀ ↦ ?_)
  let bound : SpaceND n → ℝ := fun t ↦ 2 ^ α * ((‖ξ₀‖ + 1) ^ α * ‖(𝓕 ψ) t‖ + ‖(𝓕 ψ) t‖ * ‖t‖ ^ α)
  have hcont_on : ContinuousOn (fun ξ ↦ ∫ t : SpaceND n, (𝓕 ψ) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ))
      (Metric.ball ξ₀ 1) := by
    refine continuousOn_of_dominated (bound := bound)
      (fun ξ _ ↦ ((𝓕 ψ).continuous.mul (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).norm.rpow_const
          fun _ ↦ Or.inr hα.le))).aestronglyMeasurable)
      (fun ξ hξ ↦ .of_forall fun t ↦ ?_)
      (((((𝓕 ψ).integrable (μ := volume)).norm.const_mul ((‖ξ₀‖ + 1) ^ α)).add
        (integrable_schwartz_norm_rpow_of_pos hn hα (𝓕 ψ))).const_mul (2 ^ α))
      (.of_forall fun t ↦ (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_id.sub continuous_const).norm.rpow_const
          fun _ ↦ Or.inr hα.le))).continuousOn)
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    have hξ_le : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
      have := norm_add_le (ξ - ξ₀) ξ₀; simp only [sub_add_cancel] at this; linarith
    dsimp only [bound]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hξ_le hα.le
    have htri := (norm_sub_rpow_le_of_pos hα ξ t).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hpow _) (Real.rpow_nonneg zero_le_two α))
    linarith [mul_le_mul_of_nonneg_left htri (norm_nonneg ((𝓕 ψ) t))]
  exact hcont_on.continuousAt (Metric.ball_mem_nhds ξ₀ zero_lt_one)

private lemma upper_radPowPosConvRep {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_lt : lam < -(n : ℝ)) (ψ : 𝓢(SpaceND n, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : SpaceND n,
      ‖radPowPosConvRep n lam ψ ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((-lam - (n : ℝ)) / 2) := by
  let α : ℝ := -lam - (n : ℝ); have hα : 0 < α := by dsimp [α]; linarith
  let I0 : ℝ := ∫ t : SpaceND n, ‖(𝓕 ψ) t‖; let Iα : ℝ := ∫ t : SpaceND n, ‖(𝓕 ψ) t‖ * ‖t‖ ^ α
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ ↦ norm_nonneg _
  have hIα_nn : 0 ≤ Iα := integral_nonneg fun _ ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) α)
  let C : ℝ := ‖radPowFourierConstExt n lam‖ * (2 ^ α * (I0 + Iα)) + 1
  refine ⟨C, by positivity, fun ξ ↦ ?_⟩
  change ‖radPowFourierConstExt n lam * ∫ t, (𝓕 ψ) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ)‖ ≤
    C * (1 + ‖ξ‖ ^ 2) ^ (α / 2)
  rw [norm_mul]
  have hdom := ((((𝓕 ψ).integrable (μ := volume)).norm.const_mul (‖ξ‖ ^ α)).add
    (integrable_schwartz_norm_rpow_of_pos hn hα (𝓕 ψ))).const_mul (2 ^ α)
  have hint_bd : ‖∫ t : SpaceND n, (𝓕 ψ) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ)‖ ≤
      2 ^ α * (‖ξ‖ ^ α * I0 + Iα) := by
    refine (norm_integral_le_of_norm_le hdom (.of_forall fun t ↦ ?_)).trans_eq ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)]
      dsimp only [Pi.add_apply]
      linarith [mul_le_mul_of_nonneg_left (norm_sub_rpow_le_of_pos hα ξ t) (norm_nonneg ((𝓕 ψ) t))]
    · rw [integral_const_mul]; dsimp only [Pi.add_apply]
      rw [integral_add (((𝓕 ψ).integrable (μ := volume)).norm.const_mul _)
        (integrable_schwartz_norm_rpow_of_pos hn hα (𝓕 ψ)), integral_const_mul]
  have hbr1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (α / 2) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) (by positivity)
  have hbr2 : ‖ξ‖ ^ α ≤ (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by
    rw [← Real.sq_rpow_div_two (norm_nonneg ξ) α]
    exact Real.rpow_le_rpow (sq_nonneg ‖ξ‖) (by linarith) (by positivity)
  have hpos_br : 0 < (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by positivity
  have h2α : (0 : ℝ) ≤ 2 ^ α := Real.rpow_nonneg zero_le_two α
  have h1 := mul_le_mul_of_nonneg_left hint_bd (norm_nonneg (radPowFourierConstExt n lam))
  have h2 : ‖ξ‖ ^ α * I0 + Iα ≤ (I0 + Iα) * (1 + ‖ξ‖ ^ 2) ^ (α / 2) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h2α)
    (norm_nonneg (radPowFourierConstExt n lam))
  dsimp only [C]; linarith

private lemma exists_radPowPosConvRep_lower_bound {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam_lt : lam < -(n : ℝ)) (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) :
    ∃ (φ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)) (φs : 𝓢(SpaceND n, ℂ)) (M C_low : ℝ),
      2 ≤ M ∧ 0 < C_low ∧ (∀ x : SpaceND n, φs x = (φ x : ℂ)) ∧
      ∀ ξ : SpaceND n, M ≤ ‖ξ‖ →
        C_low * ‖ξ‖ ^ (-lam - (n : ℝ)) ≤ ‖radPowPosConvRep n lam φs ξ‖ := by
  have h1n : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let α : ℝ := -lam - (n : ℝ)
  have hα : 0 < α := by dsimp [α]; linarith
  have hc_ne := radPowFourierConstExt_ne_zero_of_neg (by linarith) hpole
  let b : ContDiffBump (0 : SpaceND n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (SpaceND n)), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩
  let φs : 𝓢(SpaceND n, ℂ) := (φ.hasCompactSupport.comp_left rfl).toSchwartzMap
    ((Complex.ofRealCLM.contDiff).comp φ.contDiff)
  have hint_Fφs : (∫ t : SpaceND n, (𝓕 φs) t) = 1 := by
    have hinv : (𝓕⁻ (𝓕 φs)) 0 = 1 := by
      rw [FourierTransform.fourierInv_fourier_eq]
      change ((b 0 : ℝ) : ℂ) = 1; rw [b.one_of_mem_closedBall (by simp [b]), Complex.ofReal_one]
    rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp)
  let g : SpaceND n → ℝ := fun t ↦ ‖(𝓕 φs) t‖ * (2 ^ α * (1 + ‖t‖ ^ α) + 1)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hg_int : Integrable g volume :=
    (((𝓕 φs).integrable.norm.const_mul (2 ^ α + 1)).add
      ((integrable_schwartz_norm_rpow_of_pos h1n hα (𝓕 φs)).const_mul (2 ^ α))).congr
      (.of_forall fun _ ↦ by dsimp [g]; ring)
  have htend_tail : Tendsto (fun k : ℕ ↦
      ∫ t : SpaceND n, (Metric.closedBall (0 : SpaceND n) (k : ℝ))ᶜ.indicator g t) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ : SpaceND n ↦ (0 : ℝ)) g
      (fun k ↦ hg_int.aestronglyMeasurable.indicator measurableSet_closedBall.compl) hg_int
      (fun k ↦ .of_forall fun t ↦ by
        by_cases ht : t ∈ (Metric.closedBall (0 : SpaceND n) (k : ℝ))ᶜ
        · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (hg_nn t)]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact hg_nn t)
      (.of_forall fun t ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖t‖
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        have ht_in : t ∈ Metric.closedBall (0 : SpaceND n) (k : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hN.trans (Nat.cast_le.mpr hk)
        simp [ht_in]))
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend_tail (1 / 4) (by norm_num)
  let R : ℝ := max (k₀ : ℝ) 1
  have htail_lt : (∫ t : SpaceND n in (Metric.closedBall (0 : SpaceND n) R)ᶜ, g t) < 1 / 4 := by
    have hk_bound := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun t ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) t),
      integral_indicator measurableSet_closedBall.compl] at hk_bound
    exact (setIntegral_mono_set hg_int.integrableOn (.of_forall hg_nn)
      (.of_forall fun _ ht ↦ compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (le_max_left (k₀ : ℝ) 1)) ht)).trans_lt hk_bound
  let I1 : ℝ := ∫ t : SpaceND n, ‖(𝓕 φs) t‖
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    (continuousAt_id.rpow_const (p := α) (Or.inl one_ne_zero)) (1 / (4 * (I1 + 1))) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (1 / 2); have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  let M : ℝ := max 2 (R / δ)
  refine ⟨φ, φs, M, ‖radPowFourierConstExt n lam‖ / 2, le_max_left _ _,
    half_pos (norm_pos_iff.mpr hc_ne), fun _ ↦ rfl, fun ξ hξ ↦ ?_⟩
  have hM_ge2 : 2 ≤ M := le_max_left _ _; have hξ_pos : 0 < ‖ξ‖ := by linarith
  let diff : SpaceND n → ℂ := fun t ↦ (𝓕 φs) t * ((((‖ξ - t‖ / ‖ξ‖) ^ α - 1 : ℝ)) : ℂ)
  have hdiff_bound : ∀ t : SpaceND n, ‖diff t‖ ≤ g t := fun t ↦ by
    dsimp only [diff]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hratio : ‖ξ - t‖ / ‖ξ‖ ≤ 1 + ‖t‖ := (div_le_iff₀ hξ_pos).mpr
      ((norm_sub_le ξ t).trans (by nlinarith [norm_nonneg t]))
    have h1t : (1 + ‖t‖) ^ α ≤ 2 ^ α * (1 + ‖t‖ ^ α) := by
      simpa [Real.one_rpow] using rpow_add_le_two_rpow zero_le_one (norm_nonneg t) hα
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (norm_nonneg _)
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_one]
    linarith [Real.rpow_le_rpow (by positivity) hratio hα.le]
  have hint_diff : Integrable diff volume := hg_int.mono' (((𝓕 φs).continuous.mul
    (Complex.continuous_ofReal.comp
      ((((continuous_const.sub continuous_id).norm.div_const ‖ξ‖).rpow_const
        fun _ ↦ Or.inr hα.le).sub continuous_const))).aestronglyMeasurable) (.of_forall hdiff_bound)
  have hpart1 : ‖∫ t in Metric.closedBall (0 : SpaceND n) R, diff t‖ ≤ 1 / 4 := by
    have hle1 : ‖∫ t in Metric.closedBall (0 : SpaceND n) R, diff t‖ ≤
        ∫ t in Metric.closedBall (0 : SpaceND n) R, (1 / (4 * (I1 + 1))) * ‖(𝓕 φs) t‖ := by
      refine norm_integral_le_of_norm_le
        (((𝓕 φs).integrable.norm.const_mul (1 / (4 * (I1 + 1)))).integrableOn) ?_
      rw [ae_restrict_iff' measurableSet_closedBall]; refine .of_forall fun t ht ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      dsimp only [diff]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      have hdist : dist (‖ξ - t‖ / ‖ξ‖) 1 < δ₀ := by
        rw [Real.dist_eq, show ‖ξ - t‖ / ‖ξ‖ - 1 = (‖ξ - t‖ - ‖ξ‖) / ‖ξ‖ by
          field_simp [hξ_pos.ne'], abs_div, abs_of_pos hξ_pos]
        have h2 : |‖ξ - t‖ - ‖ξ‖| ≤ ‖t‖ := by
          simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (ξ - t) ξ
        have h3 : ‖t‖ / ‖ξ‖ ≤ R / M := (div_le_div_of_nonneg_right ht hξ_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by linarith) hξ)
        have h4 : R / M ≤ δ := (div_le_iff₀ (by linarith)).mpr
          ((div_le_iff₀ hδ_pos).mp (le_max_right 2 (R / δ)) |>.trans_eq (mul_comm _ _))
        exact lt_of_le_of_lt ((div_le_div_of_nonneg_right h2 hξ_pos.le).trans (h3.trans h4))
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
      have hbd := hδ₀ hdist; simp only [Real.dist_eq, id_eq, Real.one_rpow] at hbd
      exact mul_le_mul_of_nonneg_right hbd.le (norm_nonneg _)
    have hle2 : (∫ t in Metric.closedBall (0 : SpaceND n) R, (1 / (4 * (I1 + 1))) * ‖(𝓕 φs) t‖) ≤
        (1 / (4 * (I1 + 1))) * I1 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (𝓕 φs).integrable.norm (.of_forall fun _ ↦ norm_nonneg _))
        (by positivity)
    exact hle1.trans (hle2.trans (by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_four]; linarith))
  have hpart2 : ‖∫ t in (Metric.closedBall (0 : SpaceND n) R)ᶜ, diff t‖ < 1 / 4 :=
    (norm_integral_le_of_norm_le hg_int.integrableOn (.of_forall hdiff_bound)).trans_lt htail_lt
  have hdiff_eq : ((‖ξ‖ ^ (-α) : ℝ) : ℂ) *
      (∫ t : SpaceND n, (𝓕 φs) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ)) - 1 = ∫ t : SpaceND n, diff t := by
    rw [← integral_const_mul, ← hint_Fφs,
      ← integral_sub ((integrable_schwartz_mul_rpow_sub_of_pos h1n hα (𝓕 φs) ξ).const_mul _)
        (𝓕 φs).integrable]
    exact integral_congr_ae (.of_forall fun t ↦ by
      have hdiv : ‖ξ‖ ^ (-α) * ‖ξ - t‖ ^ α = (‖ξ - t‖ / ‖ξ‖) ^ α := by
        rw [Real.div_rpow (norm_nonneg _) hξ_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hξ_pos.le, mul_comm]
      dsimp only [diff]; rw [← hdiv]; push_cast; ring)
  have hnorm_half : (1 / 2 : ℝ) ≤
      ‖((‖ξ‖ ^ (-α) : ℝ) : ℂ) * (∫ t : SpaceND n, (𝓕 φs) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ)
      (((‖ξ‖ ^ (-α) : ℝ) : ℂ) * (∫ t : SpaceND n, (𝓕 φs) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ)))
    rw [norm_one, norm_sub_rev, hdiff_eq,
      ← integral_add_compl measurableSet_closedBall hint_diff] at htri
    linarith [norm_add_le (∫ t in Metric.closedBall (0 : SpaceND n) R, diff t)
      (∫ t in (Metric.closedBall (0 : SpaceND n) R)ᶜ, diff t)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hξ_pos.le _)] at hnorm_half
  have hint_lb : (1 / 2 : ℝ) * ‖ξ‖ ^ α ≤
      ‖∫ t : SpaceND n, (𝓕 φs) t * ((‖ξ - t‖ ^ α : ℝ) : ℂ)‖ := by
    have hmul := mul_le_mul_of_nonneg_right hnorm_half (Real.rpow_nonneg hξ_pos.le α)
    rwa [mul_comm (‖ξ‖ ^ (-α)), mul_assoc, ← Real.rpow_add hξ_pos, neg_add_cancel,
      Real.rpow_zero, mul_one] at hmul
  dsimp only [radPowPosConvRep]; rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left hint_lb (norm_nonneg (radPowFourierConstExt n lam))]

/-- Global Sobolev membership of `r^λ` for all non-pole `λ < 0` on `ℝ^n` (`n ≥ 2`). -/
theorem rem_HsPropertiesOfPseudofunctions2_a2_of_neg {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam_neg : lam < 0) (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) (s : ℝ) :
    (radPowTempered n lam).MemSobolev s 2 ↔ lam < -(n : ℝ) / 2 ∧ s < lam + (n : ℝ) / 2 := by
  by_cases hgt : -(n : ℝ) < lam
  · exact rem_HsPropertiesOfPseudofunctions2_a2 (by omega) hgt hlam_neg s
  · push Not at hgt
    have h1n : 1 ≤ n := by omega
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlam_lt : lam < -(n : ℝ) := lt_of_le_of_ne hgt (by simpa using hpole 0)
    let α : ℝ := -lam - (n : ℝ); have hα : 0 < α := by dsimp [α]; linarith
    let c : ℂ := radPowFourierConstExt n lam
    have hc_ne : c ≠ 0 := radPowFourierConstExt_ne_zero_of_neg hlam_neg hpole
    let h : SpaceND n → ℂ := fun ξ ↦ c * ((‖ξ‖ ^ α : ℝ) : ℂ)
    have hFour : ∀ φ : 𝓢(SpaceND n, ℂ), (𝓕 (radPowTempered n lam)) φ = ∫ ξ, φ ξ • h ξ := fun φ ↦ by
      rw [fourier_radPowTempered_of_neg hn hlam_neg hpole,
        radPowTempered_eq_of_neg_dim_lt h1n (by linarith : -(n : ℝ) < α),
        smul_apply, temperedOfPolyLocInt_apply, smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only [h, c, radPowFourierConstExt]
        rw [radPowFun_eq_ofReal_rpow_of_pos hα ξ, smul_eq_mul]; ring)
    have hcont : Continuous h := continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le))
    constructor
    · intro hsob
      have hlt := lt_of_memSobolev_continuous_lower h1n hsob hcont hFour le_rfl
        (norm_pos_iff.mpr hc_ne) fun ξ _ ↦ by
          dsimp only [h]; rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨-, hs⟩
      refine memSobolev_of_continuous_fourierRep (α := α) (C := ‖c‖) h1n hcont hFour (fun ξ ↦ ?_)
        (by dsimp [α]; linarith)
      dsimp only [h]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
      rw [← Real.sq_rpow_div_two (norm_nonneg ξ) α]
      exact Real.rpow_le_rpow (sq_nonneg ‖ξ‖) (by linarith) (by positivity)

/-- Local Sobolev membership of `r^λ` for all non-pole `λ < 0` on `ℝ^n` (`n ≥ 2`). -/
theorem rem_HsPropertiesOfPseudofunctions2_a1_of_neg {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam_neg : lam < 0) (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) (s : ℝ) :
    MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) ↔
      s < lam + (n : ℝ) / 2 := by
  by_cases hgt : -(n : ℝ) < lam
  · exact rem_HsPropertiesOfPseudofunctions2_a1 (by omega) hgt hlam_neg s
  · push Not at hgt
    have h1n : 1 ≤ n := by omega
    have hlam_lt : lam < -(n : ℝ) := lt_of_le_of_ne hgt (by simpa using hpole 0)
    rw [← memSobolevLoc_iff_memDistributionSobolevLoc]
    constructor
    · intro hloc
      obtain ⟨φ, φs, M, C_low, hM_ge2, hC_low, hφ_coe, hlow_bound⟩ :=
        exists_radPowPosConvRep_lower_bound hn hlam_lt hpole
      have hsob := hloc φ
      rw [show (fun x : SpaceND n ↦ (φ x : ℂ)) = (φs : SpaceND n → ℂ) from
        funext fun x ↦ (hφ_coe x).symm] at hsob
      linarith [lt_of_memSobolev_continuous_lower h1n hsob
        (continuous_radPowPosConvRep h1n hlam_lt φs)
        (radPowPosConvRep_pair hn hlam_lt hpole φs) (by linarith) hC_low hlow_bound]
    · intro hs ψ
      let ψs : 𝓢(SpaceND n, ℂ) := (ψ.hasCompactSupport.comp_left rfl).toSchwartzMap
        ((Complex.ofRealCLM.contDiff).comp ψ.contDiff)
      rw [show (fun x : SpaceND n ↦ (ψ x : ℂ)) = (ψs : SpaceND n → ℂ) from
        funext fun x ↦ by simp [ψs, HasCompactSupport.toSchwartzMap_toFun]]
      obtain ⟨C, _, hC⟩ := upper_radPowPosConvRep h1n hlam_lt ψs
      exact memSobolev_of_continuous_fourierRep h1n (continuous_radPowPosConvRep h1n hlam_lt ψs)
        (radPowPosConvRep_pair hn hlam_lt hpole ψs) hC (by linarith)

/-- Combined local and global Sobolev regularity of `r^λ` for all non-pole `λ < 0` on `ℝ^n`
(`n ≥ 2`). -/
theorem rem_HsPropertiesOfPseudofunctions2_of_neg {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam_neg : lam < 0) (hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ)) :
    (∀ s : ℝ, MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) ↔
      s < lam + (n : ℝ) / 2) ∧
    (∀ s : ℝ, (radPowTempered n lam).MemSobolev s 2 ↔
      lam < -(n : ℝ) / 2 ∧ s < lam + (n : ℝ) / 2) :=
  ⟨rem_HsPropertiesOfPseudofunctions2_a1_of_neg hn hlam_neg hpole,
    rem_HsPropertiesOfPseudofunctions2_a2_of_neg hn hlam_neg hpole⟩

/-! ### Part 3: Fourier products and integer powers of `r^λ` -/

private lemma lintegral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r * t)))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)),
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]

private lemma lintegral_rpow_div_one_add_rpow_Ioi {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (p - 1) * (1 + r) ^ (-(p + q)))) =
      ENNReal.ofReal (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
  have hGp := Real.Gamma_pos_of_pos hp
  have hGpq := Real.Gamma_pos_of_pos (by linarith : 0 < p + q)
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hGpq).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [← ENNReal.ofReal_mul hGpq.le, mul_div_cancel₀ _ hGpq.ne',
    ← lintegral_const_mul _ (by fun_prop : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r ^ (p - 1) * (1 + r) ^ (-(p + q))))]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.Gamma (p + q)) * ENNReal.ofReal (r ^ (p - 1) * (1 + r) ^ (-(p + q))) =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (p - 1) * (u ^ (p + q - 1) * Real.exp (-((1 + r) * u)))) :=
    fun r (hr : 0 < r) ↦ by
      have h1r : 0 < 1 + r := by linarith
      have hlap := lintegral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < p + q) h1r
      rw [one_div, Real.inv_rpow h1r.le, ← Real.rpow_neg h1r.le] at hlap
      rw [← ENNReal.ofReal_mul hGpq.le,
        show Real.Gamma (p + q) * (r ^ (p - 1) * (1 + r) ^ (-(p + q))) =
          r ^ (p - 1) * ((1 + r) ^ (-(p + q)) * Real.Gamma (p + q)) by ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← hlap,
        ← lintegral_const_mul _ (by fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
        (ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)).symm
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_lintegral_swap (by fun_prop : AEMeasurable (Function.uncurry fun r u : ℝ ↦ _) _)]
  have hswap : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (p - 1) * (u ^ (p + q - 1) * Real.exp (-((1 + r) * u))))) =
      ENNReal.ofReal (Real.Gamma p) * ENNReal.ofReal (u ^ (q - 1) * Real.exp (-(1 * u))) :=
    fun u (hu : 0 < u) ↦ by
      have hrew : ∀ r ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (p - 1) * (u ^ (p + q - 1) * Real.exp (-((1 + r) * u)))) =
            ENNReal.ofReal (u ^ (p + q - 1) * Real.exp (-u)) *
              ENNReal.ofReal (r ^ (p - 1) * Real.exp (-(u * r))) := fun r _ ↦ by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _))]
        congr 1; rw [show -((1 + r) * u) = -u + -(u * r) by ring, Real.exp_add]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew, lintegral_const_mul _ (by fun_prop),
        lintegral_rpow_mul_exp_neg_mul_Ioi hp hu,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)),
        ← ENNReal.ofReal_mul hGp.le]
      congr 1
      have hu_pow : u ^ (p + q - 1) * (1 / u) ^ p = u ^ (q - 1) := by
        rw [one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]; congr 1; ring
      rw [one_mul, ← hu_pow]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hswap, lintegral_const_mul _ (by fun_prop),
    lintegral_rpow_mul_exp_neg_mul_Ioi hq zero_lt_one, ← ENNReal.ofReal_mul hGp.le]; simp

private lemma lintegral_comp_mul_left_Ioi {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ s in Set.Ioi (0 : ℝ), f s) = ENNReal.ofReal t * ∫⁻ r in Set.Ioi (0 : ℝ), f (t * r) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have hmap : Measure.map (t * ·) (volume : Measure ℝ) = ENNReal.ofReal t⁻¹ • volume :=
    Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (measurable_const_mul t) hs,
        Real.volume_preimage_mul_left ht.ne', abs_of_pos (inv_pos.mpr ht)]; rfl
  have hcov : (∫⁻ r : ℝ, (Set.Ioi (0 : ℝ)).indicator f (t * r)) =
      ENNReal.ofReal t⁻¹ * ∫⁻ s : ℝ, (Set.Ioi (0 : ℝ)).indicator f s := by
    rw [← lintegral_map (hf.indicator measurableSet_Ioi) (measurable_const_mul t),
      hmap, lintegral_smul_measure]; rfl
  have hmul_eq : (fun r : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (t * r)) =
      (Set.Ioi (0 : ℝ)).indicator (fun r ↦ f (t * r)) := funext fun r ↦ by
    by_cases hr : 0 < r
    · simp [Set.mem_Ioi, hr, mul_pos ht hr]
    · simp [Set.mem_Ioi, hr, show ¬ (0 < t * r) from fun h ↦ hr (pos_of_mul_pos_right h ht.le)]
  rw [← hmul_eq, hcov, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
    ENNReal.ofReal_one, one_mul]

private lemma lintegral_gaussian_conv_spaceND {n : ℕ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (ξ : SpaceND n) :
    (∫⁻ η : SpaceND n, ENNReal.ofReal (Real.exp (-(Real.pi * t * ‖ξ - η‖ ^ 2)) *
        Real.exp (-(Real.pi * s * ‖η‖ ^ 2)))) =
      ENNReal.ofReal ((t + s) ^ (-(n : ℝ) / 2) *
        Real.exp (-(Real.pi * (t * s / (t + s)) * ‖ξ‖ ^ 2))) := by
  have hts : 0 < t + s := by linarith
  let v : SpaceND n := (t / (t + s)) • ξ
  have hsq : ∀ η : SpaceND n, t * ‖ξ - η‖ ^ 2 + s * ‖η‖ ^ 2 =
      (t + s) * ‖η - v‖ ^ 2 + (t * s / (t + s)) * ‖ξ‖ ^ 2 := fun η ↦ by
    rw [norm_sub_sq_real ξ η, norm_sub_sq_real η v]; dsimp only [v]
    rw [inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      real_inner_comm η ξ]; field_simp [hts.ne']; ring
  have hrew : ∀ η : SpaceND n,
      ENNReal.ofReal (Real.exp (-(Real.pi * t * ‖ξ - η‖ ^ 2)) *
          Real.exp (-(Real.pi * s * ‖η‖ ^ 2))) =
        ENNReal.ofReal (Real.exp (-(Real.pi * (t * s / (t + s)) * ‖ξ‖ ^ 2))) *
          ENNReal.ofReal (Real.exp (-(Real.pi * (t + s) * ‖η - v‖ ^ 2))) := fun η ↦ by
    rw [← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; linear_combination -Real.pi * hsq η
  simp_rw [hrew]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_right_eq_self (fun y : SpaceND n ↦
    ENNReal.ofReal (Real.exp (-(Real.pi * (t + s) * ‖y‖ ^ 2)))) v]
  let b : ℂ := ((Real.pi * (t + s) : ℝ) : ℂ); have hb : 0 < b.re := by dsimp [b]; positivity
  have hint_g : Integrable (fun y : SpaceND n ↦ Real.exp (-(Real.pi * (t + s) * ‖y‖ ^ 2))) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := SpaceND n) hb (0 : ℂ) (0 : SpaceND n)).re.congr (.of_forall fun y ↦ by
      have heq : Complex.exp (-b * ↑‖y‖ ^ 2 + 0 * ↑⟪(0 : SpaceND n), y⟫) =
          ((Real.exp (-(Real.pi * (t + s) * ‖y‖ ^ 2)) : ℝ) : ℂ) := by
        dsimp [b]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      change (Complex.exp _).re = _; rw [heq, Complex.ofReal_re])
  have hgauss : (∫ y : SpaceND n, Real.exp (-(Real.pi * (t + s) * ‖y‖ ^ 2))) =
      (t + s) ^ (-(n : ℝ) / 2) := by
    have hF := fourier_gaussian_innerProductSpace (V := SpaceND n) hb 0
    have h0 : 𝓕 (fun x : SpaceND n ↦ Complex.exp (-b * ‖x‖ ^ 2)) 0 =
        ((∫ x : SpaceND n, Real.exp (-(Real.pi * (t + s) * ‖x‖ ^ 2)) : ℝ) : ℂ) := by
      rw [Real.fourier_eq, ← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun _ ↦ by
        simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, b,
          Complex.ofReal_exp]; congr 1; push_cast; ring)
    rw [h0, norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero,
      zero_div, Complex.exp_zero, mul_one, finrank_euclideanSpace_fin] at hF
    refine Complex.ofReal_injective (hF.trans ?_)
    rw [show (Real.pi : ℂ) / b = (((t + s)⁻¹ : ℝ) : ℂ) by
        dsimp [b]; push_cast; field_simp [Real.pi_ne_zero, hts.ne'],
      show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (inv_nonneg.mpr hts.le)]
    congr 1; rw [Real.inv_rpow hts.le, ← Real.rpow_neg hts.le]; congr 1; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ Real.exp_nonneg _),
    hgauss, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

private lemma integrable_and_integral_norm_rpow_conv_spaceND {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha_pos : 0 < a) (ha_lt : a < (n : ℝ)) (hb_pos : 0 < b) (hb_lt : b < (n : ℝ))
    (hab : (n : ℝ) < a + b) {ξ : SpaceND n} (hξ : ξ ≠ 0) :
    Integrable (fun η : SpaceND n ↦ ‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b)) volume ∧
      (∫ η : SpaceND n, ‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b)) =
        (Real.pi ^ ((n : ℝ) / 2) * (Real.Gamma ((a + b - (n : ℝ)) / 2) *
            Real.Gamma (((n : ℝ) - a) / 2) * Real.Gamma (((n : ℝ) - b) / 2)) /
          (Real.Gamma (a / 2) * Real.Gamma (b / 2) * Real.Gamma ((2 * (n : ℝ) - a - b) / 2))) *
          ‖ξ‖ ^ (-(a + b - (n : ℝ))) := by
  have := nontrivial_spaceND hn; have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have habn2 : 0 < (a + b - (n : ℝ)) / 2 := by linarith
  have hna2 : 0 < ((n : ℝ) - a) / 2 := by linarith
  have hnb2 : 0 < ((n : ℝ) - b) / 2 := by linarith
  let Ka : ℝ := Real.pi ^ (-a / 2) * Real.Gamma (a / 2)
  let Kb : ℝ := Real.pi ^ (-b / 2) * Real.Gamma (b / 2)
  have hKa_pos : 0 < Ka := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (half_pos ha_pos))
  have hKb_pos : 0 < Kb := mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (half_pos hb_pos))
  have hlap : ∀ (c : ℝ), 0 < c → ∀ x : SpaceND n, x ≠ 0 →
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (c / 2 - 1) * Real.exp (-(Real.pi * t * ‖x‖ ^ 2)))) =
        ENNReal.ofReal (Real.pi ^ (-c / 2) * Real.Gamma (c / 2) * ‖x‖ ^ (-c)) := fun c hc x hx ↦ by
    have hr : 0 < Real.pi * ‖x‖ ^ 2 :=
      mul_pos Real.pi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    simp_rw [show ∀ t : ℝ, Real.pi * t * ‖x‖ ^ 2 = (Real.pi * ‖x‖ ^ 2) * t by intro t; ring]
    rw [lintegral_rpow_mul_exp_neg_mul_Ioi (half_pos hc) hr]; congr 1
    rw [one_div, Real.inv_rpow hr.le, Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖), mul_inv_rev,
      Real.sq_rpow_div_two (norm_nonneg x), ← Real.rpow_neg Real.pi_pos.le,
      ← Real.rpow_neg (norm_nonneg x), show -(c / 2) = -c / 2 by ring]; ring
  let K1 : ℝ → SpaceND n → ℝ≥0∞ := fun t η ↦
    ENNReal.ofReal (t ^ (a / 2 - 1) * Real.exp (-(Real.pi * t * ‖ξ - η‖ ^ 2)))
  let K2 : ℝ → SpaceND n → ℝ≥0∞ := fun s η ↦
    ENNReal.ofReal (s ^ (b / 2 - 1) * Real.exp (-(Real.pi * s * ‖η‖ ^ 2)))
  let Rval : ℝ := Real.Gamma ((a + b - (n : ℝ)) / 2) * Real.pi ^ (-(a + b - (n : ℝ)) / 2) *
    ‖ξ‖ ^ (-(a + b - (n : ℝ))) * (Real.Gamma (((n : ℝ) - a) / 2) *
      Real.Gamma (((n : ℝ) - b) / 2) / Real.Gamma ((2 * (n : ℝ) - a - b) / 2))
  have hlint : ENNReal.ofReal (Ka * Kb) *
      (∫⁻ η : SpaceND n, ENNReal.ofReal (‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b))) = ENNReal.ofReal Rval := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    have hstep1 : (∫⁻ η : SpaceND n,
        ENNReal.ofReal (Ka * Kb) * ENNReal.ofReal (‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b))) =
        ∫⁻ η : SpaceND n, ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ), K1 t η * K2 s η := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_ne_zero_spaceND hn,
        (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae
          (ae_ne_zero_spaceND hn)] with η hη0 hξη0
      rw [← ENNReal.ofReal_mul (mul_nonneg hKa_pos.le hKb_pos.le),
        show Ka * Kb * (‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b)) =
          (Ka * ‖ξ - η‖ ^ (-a)) * (Kb * ‖η‖ ^ (-b)) by ring,
        ENNReal.ofReal_mul (mul_nonneg hKa_pos.le (Real.rpow_nonneg (norm_nonneg _) _)),
        ← hlap a ha_pos (ξ - η) hξη0, ← hlap b hb_pos η hη0,
        ← lintegral_mul_const _ (by fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
        (lintegral_const_mul _ (by fun_prop)).symm
    have hm1 : Measurable (fun p : (SpaceND n × ℝ) × ℝ ↦ K1 p.1.2 p.1.1 * K2 p.2 p.1.1) := by
      dsimp [K1, K2]; fun_prop
    rw [hstep1, lintegral_lintegral_swap hm1.lintegral_prod_right'.aemeasurable]
    have hstep2 : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫⁻ η : SpaceND n, ∫⁻ s in Set.Ioi (0 : ℝ), K1 t η * K2 s η) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (b / 2 - 1) * (1 + r) ^ (-(n : ℝ) / 2)) *
          ENNReal.ofReal (t ^ ((a + b - (n : ℝ)) / 2 - 1) *
            Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * (r / (1 + r)) * t))) := fun t (ht : 0 < t) ↦ by
      rw [lintegral_lintegral_swap (by dsimp [K1, K2]; fun_prop)]
      have hconv : ∀ s ∈ Set.Ioi (0 : ℝ), (∫⁻ η : SpaceND n, K1 t η * K2 s η) =
          ENNReal.ofReal (t ^ (a / 2 - 1) * s ^ (b / 2 - 1) * ((t + s) ^ (-(n : ℝ) / 2) *
            Real.exp (-(Real.pi * (t * s / (t + s)) * ‖ξ‖ ^ 2)))) := fun s (hs : 0 < s) ↦ by
        simp_rw [show ∀ η : SpaceND n, K1 t η * K2 s η =
            ENNReal.ofReal (t ^ (a / 2 - 1) * s ^ (b / 2 - 1)) *
              ENNReal.ofReal (Real.exp (-(Real.pi * t * ‖ξ - η‖ ^ 2)) *
                Real.exp (-(Real.pi * s * ‖η‖ ^ 2))) by
          intro η; dsimp only [K1, K2]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hs.le _))]
          congr 1; ring]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussian_conv_spaceND ht hs ξ,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hs.le _))]
      rw [setLIntegral_congr_fun measurableSet_Ioi hconv,
        lintegral_comp_mul_left_Ioi ht (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have h1r : 0 < 1 + r := by linarith
      rw [← ENNReal.ofReal_mul ht.le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg h1r.le _))]
      congr 1
      rw [show t + t * r = t * (1 + r) by ring, Real.mul_rpow ht.le hr.le,
        Real.mul_rpow ht.le h1r.le, show t * (t * r) / (t * (1 + r)) = (r / (1 + r)) * t by
          field_simp [ht.ne', h1r.ne']]
      have ht_pow : t * (t ^ (a / 2 - 1) * t ^ (b / 2 - 1) * t ^ (-(n : ℝ) / 2)) =
          t ^ ((a + b - (n : ℝ)) / 2 - 1) := by
        rw [show t * (t ^ (a / 2 - 1) * t ^ (b / 2 - 1) * t ^ (-(n : ℝ) / 2)) =
            t ^ (1 : ℝ) * t ^ (a / 2 - 1) * t ^ (b / 2 - 1) * t ^ (-(n : ℝ) / 2) by
              rw [Real.rpow_one]; ring,
          ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
      rw [show -(Real.pi * ((r / (1 + r)) * t) * ‖ξ‖ ^ 2) =
        -(Real.pi * ‖ξ‖ ^ 2 * (r / (1 + r)) * t) by ring, ← ht_pow]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep2,
      lintegral_lintegral_swap (by fun_prop : AEMeasurable (Function.uncurry fun t r : ℝ ↦ _) _)]
    have hstep4 : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (b / 2 - 1) * (1 + r) ^ (-(n : ℝ) / 2)) *
          ENNReal.ofReal (t ^ ((a + b - (n : ℝ)) / 2 - 1) *
            Real.exp (-(Real.pi * ‖ξ‖ ^ 2 * (r / (1 + r)) * t)))) =
        ENNReal.ofReal (Real.Gamma ((a + b - (n : ℝ)) / 2) *
          Real.pi ^ (-(a + b - (n : ℝ)) / 2) * ‖ξ‖ ^ (-(a + b - (n : ℝ)))) *
        ENNReal.ofReal (r ^ (((n : ℝ) - a) / 2 - 1) *
          (1 + r) ^ (-((((n : ℝ) - a) / 2) + (((n : ℝ) - b) / 2)))) := fun r (hr : 0 < r) ↦ by
      have h1r : 0 < 1 + r := by linarith
      have hrate : 0 < Real.pi * ‖ξ‖ ^ 2 * (r / (1 + r)) := by positivity
      rw [lintegral_const_mul _ (by fun_prop), lintegral_rpow_mul_exp_neg_mul_Ioi habn2 hrate,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg h1r.le _)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hinv : (1 / (Real.pi * ‖ξ‖ ^ 2 * (r / (1 + r)))) ^ ((a + b - (n : ℝ)) / 2) =
          Real.pi ^ (-(a + b - (n : ℝ)) / 2) * ‖ξ‖ ^ (-(a + b - (n : ℝ))) *
          (r ^ (-((a + b - (n : ℝ)) / 2)) * (1 + r) ^ ((a + b - (n : ℝ)) / 2)) := by
        rw [one_div, Real.inv_rpow hrate.le,
          Real.mul_rpow (mul_nonneg Real.pi_pos.le (sq_nonneg ‖ξ‖)) (by positivity),
          Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖ξ‖), Real.div_rpow hr.le h1r.le,
          mul_inv_rev, mul_inv_rev, inv_div, Real.sq_rpow_div_two (norm_nonneg ξ),
          ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg (norm_nonneg ξ), div_eq_mul_inv,
          ← Real.rpow_neg hr.le, show -((a + b - (n : ℝ)) / 2) = -(a + b - (n : ℝ)) / 2 by ring]
        ring
      have hr_pow : r ^ (b / 2 - 1) * r ^ (-((a + b - (n : ℝ)) / 2)) =
          r ^ (((n : ℝ) - a) / 2 - 1) := by rw [← Real.rpow_add hr]; congr 1; ring
      have h1r_pow : (1 + r) ^ (-(n : ℝ) / 2) * (1 + r) ^ ((a + b - (n : ℝ)) / 2) =
          (1 + r) ^ (-((((n : ℝ) - a) / 2) + (((n : ℝ) - b) / 2))) := by
        rw [← Real.rpow_add h1r]; congr 1; ring
      rw [hinv, ← hr_pow, ← h1r_pow]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep4, lintegral_const_mul _ (by fun_prop),
      lintegral_rpow_div_one_add_rpow_Ioi hna2 hnb2, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [show ((n : ℝ) - a) / 2 + ((n : ℝ) - b) / 2 = (2 * (n : ℝ) - a - b) / 2 by ring]
  have hnn : ∀ η : SpaceND n, 0 ≤ ‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b) := fun η ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint : Integrable (fun η : SpaceND n ↦ ‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b)) volume := by
    refine ⟨((continuous_const.sub continuous_id).norm.measurable.pow_const (-a) |>.mul
      (measurable_norm.pow_const (-b))).aestronglyMeasurable, ?_⟩
    have hlt : (∫⁻ η : SpaceND n, ENNReal.ofReal (‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b))) < ⊤ := by
      by_contra htop; push Not at htop
      rw [top_le_iff.mp htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hKa_pos hKb_pos)).ne'] at hlint
      exact ENNReal.top_ne_ofReal hlint
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hnn _)] using hlt
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    ← ENNReal.ofReal_mul (mul_nonneg hKa_pos.le hKb_pos.le)] at hlint
  have hG4 := Real.Gamma_pos_of_pos (show 0 < (2 * (n : ℝ) - a - b) / 2 by linarith)
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (mul_nonneg hKa_pos.le hKb_pos.le) (integral_nonneg hnn))
    (by dsimp [Rval]; have := Real.Gamma_pos_of_pos habn2; have := Real.Gamma_pos_of_pos hna2
        have := Real.Gamma_pos_of_pos hnb2; positivity)).mp hlint
  have hpi_eq : Real.pi ^ (-(a + b - (n : ℝ)) / 2) / (Real.pi ^ (-a / 2) * Real.pi ^ (-b / 2)) =
      Real.pi ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_sub Real.pi_pos]; congr 1; ring
  rw [← mul_div_cancel_left₀ (∫ η : SpaceND n, ‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b))
      (mul_pos hKa_pos hKb_pos).ne', hreal, ← hpi_eq]
  dsimp only [Ka, Kb, Rval]
  field_simp [(Real.Gamma_pos_of_pos (half_pos ha_pos)).ne',
    (Real.Gamma_pos_of_pos (half_pos hb_pos)).ne', hG4.ne',
    (Real.rpow_pos_of_pos Real.pi_pos _).ne']

/-- Fourier products of radial pseudofunctions `r^λ · r^μ = r^{λ + μ}` on `ℝ^n` when
`-n < λ < 0`, `-n < μ < 0`, and `-n < λ + μ`. -/
theorem rem_radPow_product_nd {n : ℕ} (hn : 1 ≤ n) {lam mu : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0)
    (hmu_gt : -(n : ℝ) < mu) (hmu_lt : mu < 0)
    (hsum_gt : -(n : ℝ) < lam + mu) :
    HasFourierProduct (radPowTempered n lam) (radPowTempered n mu)
      (radPowTempered n (lam + mu)) ∧
    fourierProduct (radPowTempered n lam) (radPowTempered n mu) =
      radPowTempered n (lam + mu) ∧
    LocallyIntegrable (radPowFun n (lam : ℂ)) volume ∧
    LocallyIntegrable (radPowFun n (mu : ℂ)) volume ∧
    LocallyIntegrable (radPowFun n ((lam + mu : ℝ) : ℂ)) volume ∧
    ∀ x : SpaceND n,
      radPowFun n (lam : ℂ) x * radPowFun n (mu : ℂ) x =
        radPowFun n ((lam + mu : ℝ) : ℂ) x := by
  have hsum_lt : lam + mu < 0 := by linarith
  have hhas : HasFourierProduct (radPowTempered n lam) (radPowTempered n mu)
      (radPowTempered n (lam + mu)) := by
    let α : ℝ := -lam - (n : ℝ); let β : ℝ := -mu - (n : ℝ); let γ : ℝ := -(lam + mu) - (n : ℝ)
    let c1 : ℂ := radPowFourierConstExt n lam; let c2 : ℂ := radPowFourierConstExt n mu
    let c3 : ℂ := radPowFourierConstExt n (lam + mu)
    have hpoly_scale : ∀ (c : ℂ) (ν : ℝ), -(n : ℝ) < ν →
        IsPolyLocInt (fun ξ : SpaceND n ↦ c * radPowFun n (ν : ℂ) ξ) := fun c ν hν ↦ by
      obtain ⟨hm, N, hint⟩ := isPolyLocInt_radPowFun hn (lam := (ν : ℂ)) (by simpa using hν)
      exact ⟨hm.const_mul c, N, (hint.const_mul ‖c‖).congr (.of_forall fun _ ↦ by
        dsimp only; rw [norm_mul]; ring)⟩
    have hfu := hpoly_scale c1 α (by dsimp [α]; linarith)
    have hfv := hpoly_scale c2 β (by dsimp [β]; linarith)
    have hfw := hpoly_scale c3 γ (by dsimp [γ]; linarith)
    have hrep : ∀ (ν : ℝ) (hν_gt : -(n : ℝ) < ν) (hν_lt : ν < 0)
        (hpoly : IsPolyLocInt (fun ξ : SpaceND n ↦
          radPowFourierConstExt n ν * radPowFun n ((-ν - (n : ℝ) : ℝ) : ℂ) ξ)),
        𝓕 (radPowTempered n ν) = temperedOfPolyLocInt (fun ξ : SpaceND n ↦
          radPowFourierConstExt n ν * radPowFun n ((-ν - (n : ℝ) : ℝ) : ℂ) ξ) hpoly :=
      fun ν hν_gt hν_lt hpoly ↦ by
        rw [fourier_radPowTempered hn hν_gt hν_lt, radPowTempered_eq_of_neg_dim_lt hn (by linarith)]
        ext φ
        rw [smul_apply, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply, smul_eq_mul,
          ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [radPowFourierConstExt]; ring)
    refine ⟨fun ξ ↦ c1 * radPowFun n (α : ℂ) ξ, fun ξ ↦ c2 * radPowFun n (β : ℂ) ξ,
      fun ξ ↦ c3 * radPowFun n (γ : ℂ) ξ, hfu, hfv, hfw,
      hrep lam hlam_gt hlam_lt hfu, hrep mu hmu_gt hmu_lt hfv, ?_,
      hrep (lam + mu) hsum_gt hsum_lt hfw⟩
    filter_upwards [ae_ne_zero_spaceND hn] with ξ hξ
    let a : ℝ := lam + (n : ℝ); let b : ℝ := mu + (n : ℝ)
    obtain ⟨hint_real, hval_real⟩ := integrable_and_integral_norm_rpow_conv_spaceND hn
      (a := a) (b := b) (by dsimp [a]; linarith) (by dsimp [a]; linarith)
      (by dsimp [b]; linarith) (by dsimp [b]; linarith) (by dsimp [a, b]; linarith) hξ
    have hae_fun : (fun η : SpaceND n ↦
        (c1 * radPowFun n (α : ℂ) (ξ - η)) * (c2 * radPowFun n (β : ℂ) η)) =ᵐ[volume]
        fun η : SpaceND n ↦ (c1 * c2) * ((‖ξ - η‖ ^ (-a) * ‖η‖ ^ (-b) : ℝ) : ℂ) := by
      filter_upwards [ae_ne_zero_spaceND hn,
        (Measure.measurePreserving_sub_left volume ξ).quasiMeasurePreserving.ae
          (ae_ne_zero_spaceND hn)] with η hη0 hξη0
      rw [radPowFun_of_ne_zero (α : ℂ) hξη0, radPowFun_of_ne_zero (β : ℂ) hη0,
        ← Complex.ofReal_cpow (norm_nonneg _), ← Complex.ofReal_cpow (norm_nonneg _),
        show α = -a by dsimp [α, a]; ring, show β = -b by dsimp [β, b]; ring]
      push_cast; ring
    refine ⟨(hint_real.ofReal.const_mul (c1 * c2)).congr hae_fun.symm, ?_⟩
    rw [integral_congr_ae hae_fun, integral_const_mul, integral_complex_ofReal, hval_real,
      radPowFun_of_ne_zero (γ : ℂ) hξ, ← Complex.ofReal_cpow (norm_nonneg ξ),
      show -(a + b - (n : ℝ)) = γ by dsimp [a, b, γ]; ring, Complex.ofReal_mul, ← mul_assoc]
    congr 1
    have hpi_ne : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hpi_prod : ((Real.pi : ℝ) : ℂ) ^ (-(lam : ℂ) - (n : ℝ) / 2) *
        ((Real.pi : ℝ) : ℂ) ^ (-(mu : ℂ) - (n : ℝ) / 2) * ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        ((Real.pi : ℝ) : ℂ) ^ (-((lam + mu : ℝ) : ℂ) - (n : ℝ) / 2) := by
      rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.cpow_add _ _ hpi_ne,
        ← Complex.cpow_add _ _ hpi_ne]; congr 1; push_cast; ring
    have hGne : ∀ x : ℝ, 0 < x → Complex.Gamma (x : ℂ) ≠ 0 := fun x hx ↦
      Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
    have hGa_ne := hGne ((lam + (n : ℝ)) / 2) (by linarith)
    have hGb_ne := hGne ((mu + (n : ℝ)) / 2) (by linarith)
    have hGl_ne := hGne (-lam / 2) (by linarith)
    have hGm_ne := hGne (-mu / 2) (by linarith)
    have hGsum_ne := hGne (-(lam + mu) / 2) (by linarith)
    dsimp only [c1, c2, c3, radPowFourierConstExt]
    rw [show ((a + b - (n : ℝ)) / 2 : ℝ) = (lam + mu + (n : ℝ)) / 2 by dsimp [a, b]; ring,
      show (((n : ℝ) - a) / 2 : ℝ) = -lam / 2 by dsimp [a]; ring,
      show (((n : ℝ) - b) / 2 : ℝ) = -mu / 2 by dsimp [b]; ring,
      show ((2 * (n : ℝ) - a - b) / 2 : ℝ) = -(lam + mu) / 2 by dsimp [a, b]; ring,
      show (a / 2 : ℝ) = (lam + (n : ℝ)) / 2 by dsimp [a],
      show (b / 2 : ℝ) = (mu + (n : ℝ)) / 2 by dsimp [b]]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← hpi_prod,
      neg_div] at hGa_ne hGb_ne hGl_ne hGm_ne hGsum_ne ⊢
    field_simp [hGa_ne, hGb_ne, hGl_ne, hGm_ne, hGsum_ne]
  refine ⟨hhas, fourierProduct_eq_of_hasFourierProduct hhas,
    (isPolyLocInt_radPowFun hn (by simpa using hlam_gt)).locallyIntegrable,
    (isPolyLocInt_radPowFun hn (by simpa using hmu_gt)).locallyIntegrable,
    (isPolyLocInt_radPowFun hn (by simpa using hsum_gt)).locallyIntegrable, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · rw [radPowFun_of_ne_zero (lam : ℂ) hx, radPowFun_of_ne_zero (mu : ℂ) hx,
      radPowFun_of_ne_zero ((lam + mu : ℝ) : ℂ) hx, Complex.ofReal_add,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx).ne')]

/-- Integer Fourier powers `(r^λ)^p = r^{p λ}` on `ℝ^n` when `1 ≤ p`, `λ < 0`, and `-n < p λ`. -/
theorem rem_radPow_pow_nd {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {lam : ℝ}
    (hlam_neg : lam < 0) (hp_lam : -(n : ℝ) < (p : ℝ) * lam) :
    coneFourierPow p (radPowTempered n lam) = radPowTempered n ((p : ℝ) * lam) ∧
    LocallyIntegrable (fun x : SpaceND n ↦ ‖radPowFun n (lam : ℂ) x‖ ^ p) volume ∧
    ∀ x : SpaceND n, x ≠ 0 →
      (radPowFun n (lam : ℂ) x) ^ p = radPowFun n (((p : ℝ) * lam : ℝ) : ℂ) x := by
  have hpow_eq : coneFourierPow p (radPowTempered n lam) =
      radPowTempered n ((p : ℝ) * lam) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp; clear hp
    induction k with
    | zero => simp [coneFourierPow_one]
    | succ m ih =>
      have h1 : -(n : ℝ) < ((1 + m : ℕ) : ℝ) * lam := by push_cast at hp_lam ⊢; nlinarith
      have h2 : -(n : ℝ) < lam := by push_cast at hp_lam; nlinarith
      have h3 : ((1 + m : ℕ) : ℝ) * lam < 0 := mul_neg_of_pos_of_neg (by positivity) hlam_neg
      have hsum : ((1 + m : ℕ) : ℝ) * lam + lam = ((1 + (m + 1) : ℕ) : ℝ) * lam := by
        push_cast; ring
      have hstep : coneFourierPow (1 + (m + 1)) (radPowTempered n lam) =
          fourierProduct (coneFourierPow (1 +
            m) (radPowTempered n lam)) (radPowTempered n lam) := by
        rw [show 1 + (m + 1) = m + 2 by omega, show 1 + m = m + 1 by omega,
          coneFourierPow_succ_succ]
      rw [hstep, ih h1, (rem_radPow_product_nd hn h1 h3 h2 hlam_neg (by linarith)).2.1, hsum]
  have hpt : ∀ x : SpaceND n, x ≠ 0 →
      (radPowFun n (lam : ℂ) x) ^ p = radPowFun n (((p : ℝ) * lam : ℝ) : ℂ) x := fun x hx ↦ by
    rw [radPowFun_of_ne_zero (lam : ℂ) hx, radPowFun_of_ne_zero (((p : ℝ) * lam : ℝ) : ℂ) hx,
      ← Complex.ofReal_cpow (norm_nonneg x), ← Complex.ofReal_cpow (norm_nonneg x),
      ← Complex.ofReal_pow, ← Real.rpow_natCast (‖x‖ ^ lam) p,
      ← Real.rpow_mul (norm_nonneg x), mul_comm]
  refine ⟨hpow_eq, fun x ↦ ?_, hpt⟩
  obtain ⟨s, hs, hint⟩ := (isPolyLocInt_radPowFun hn (lam := (((p : ℝ) * lam : ℝ) : ℂ))
    (by simpa using hp_lam)).locallyIntegrable x
  exact ⟨s, hs, hint.norm.congr (ae_restrict_of_ae (by
    filter_upwards [ae_ne_zero_spaceND hn] with y hy; rw [← hpt y hy, norm_pow]))⟩

end RadialExtensionND
end Papers.arxiv_2302_13772
