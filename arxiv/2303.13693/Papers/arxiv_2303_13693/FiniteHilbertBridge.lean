module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2303_13693.ApproxSchemes
public import Papers.arxiv_2303_13693.ExactSolutions
public import Papers.arxiv_2303_13693.Stability

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.PiSystem
import TauCeti.Analysis.Fourier.RieszTransform.Kernel

/-!
# Whole-Line Spectrum, Hölder Jump Relations, and Operator–PV Bridge

Bridges the spectral-operator theory of Section 2.1 and the principal-value /
Cauchy-integral analysis of Section 2.3 in Martin Costabel's *Convergence of a
simple discretization of the finite Hilbert transformation* (`arXiv:2303.13693v2`).

## Main declarations

- `Papers.arxiv_2303_13693.spectrum_wholeLineHilbertOp`,
  `Papers.arxiv_2303_13693.numericalRange_wholeLineHilbertOp_eq`,
  `Papers.arxiv_2303_13693.wholeLine_eigenspace_one_infinite`,
  `Papers.arxiv_2303_13693.wholeLine_eigenspace_neg_one_infinite`.
- `Papers.arxiv_2303_13693.tendsto_cauchyIntegral_plus_of_holder`,
  `Papers.arxiv_2303_13693.tendsto_cauchyIntegral_minus_of_holder`,
  `Papers.arxiv_2303_13693.memLp_exactCauchy0Plus`,
  `Papers.arxiv_2303_13693.memLp_exactCauchy0Minus`,
  `Papers.arxiv_2303_13693.memLp_exactCauchy1Plus`,
  `Papers.arxiv_2303_13693.memLp_exactCauchy1Minus`,
  `Papers.arxiv_2303_13693.memLp_exactCauchy2Plus`,
  `Papers.arxiv_2303_13693.memLp_exactCauchy2Minus`.
- `Papers.arxiv_2303_13693.ae_eq_zero_restrict_Ioo_of_integral_Ioo_eq_zero`,
  `Papers.arxiv_2303_13693.wholeLineHilbertOp_poisson_pairing`,
  `Papers.arxiv_2303_13693.finiteHilbertOp_ae_eq_finiteHilbertApply`,
  `Papers.arxiv_2303_13693.wholeLineHilbertOp_indicatorIoo_ae_eq`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1
  (lines 131–135) and Section 2.3 (`\eqref{E:jump}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval FourierTransform Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-! ### 1. Whole-Line Spectrum, Numerical Range, and Infinite Multiplicity -/

private def unitIntervalChi (c : ℝ) : L2Real :=
  indicatorConstLp 2 (s := Ioo c (c + 1)) measurableSet_Ioo measure_Ioo_lt_top.ne (1 : ℂ)

private def unitMode (c : ℝ) : L2Real :=
  (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).symm (unitIntervalChi c)

private lemma unitIntervalChi_coeFn (c : ℝ) :
    (unitIntervalChi c : ℝ → ℂ) =ᵐ[volume] (Ioo c (c + 1)).indicator fun _ ↦ (1 : ℂ) :=
  indicatorConstLp_coeFn

private lemma norm_unitIntervalChi (c : ℝ) : ‖unitIntervalChi c‖ = 1 := by
  change ‖indicatorConstLp 2 (s := Ioo c (c + 1)) measurableSet_Ioo
    measure_Ioo_lt_top.ne (1 : ℂ)‖ = 1
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, Measure.real_def,
    Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one, Real.one_rpow]

private lemma orthonormal_unitMode_seq (c : ℕ → ℝ)
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (Ioo (c m) (c m + 1)) (Ioo (c n) (c n + 1))) :
    Orthonormal ℂ (fun n ↦ unitMode (c n)) := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · dsimp only [unitMode]; rw [LinearIsometryEquiv.norm_map, norm_unitIntervalChi]
  · dsimp only [unitMode]
    rw [LinearIsometryEquiv.inner_map_map, MeasureTheory.L2.inner_def]
    have hae : (fun ξ : ℝ ↦ ⟪(unitIntervalChi (c m) : ℝ → ℂ) ξ,
        (unitIntervalChi (c n) : ℝ → ℂ) ξ⟫_ℂ) =ᵐ[volume] 0 := by
      filter_upwards [unitIntervalChi_coeFn (c m), unitIntervalChi_coeFn (c n)] with ξ hm hn
      rw [hm, hn]
      by_cases h1 : ξ ∈ Ioo (c m) (c m + 1)
      · simp [h1, (hdisj m n hmn).notMem_of_mem_left h1]
      · simp [h1]
    rw [integral_congr_ae hae]; simp

private lemma wholeLineHilbertOp_unitMode {c σ : ℝ}
    (hσ : ∀ ξ ∈ Ioo c (c + 1), ξ / |ξ| = σ) :
    wholeLineHilbertOp (unitMode c) = (σ : ℂ) • unitMode c := by
  apply (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).injective
  have hF : (Lp.fourierTransformₗᵢ (E := ℝ) ℂ) (unitMode c) = unitIntervalChi c :=
    (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).apply_symm_apply _
  rw [wholeLineHilbertOp_def, smul_apply, map_smul, map_smul]
  change Complex.I • 𝓕 (TauCeti.rieszTransform ℂ (1 : ℝ) (unitMode c)) = _
  rw [TauCeti.fourier_rieszTransform]
  change Complex.I • (TauCeti.rieszSymbolLp (1 : ℝ) •
    (Lp.fourierTransformₗᵢ (E := ℝ) ℂ) (unitMode c)) = _
  rw [hF]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul Complex.I (TauCeti.rieszSymbolLp (1 : ℝ) • unitIntervalChi c),
    Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (unitIntervalChi c),
    Lp.coeFn_smul (σ : ℂ) (unitIntervalChi c),
    TauCeti.coeFn_rieszSymbolLp (1 : ℝ), unitIntervalChi_coeFn c]
    with ξ h1 h2 h3 hsym hchi
  rw [h1, Pi.smul_apply, h2, Pi.smul_apply', smul_eq_mul, smul_eq_mul, h3, Pi.smul_apply,
    smul_eq_mul, hsym, hchi]
  by_cases hξ : ξ ∈ Ioo c (c + 1)
  · simp only [indicator_of_mem hξ, mul_one, TauCeti.rieszSymbol_apply, RCLike.inner_apply,
      conj_trivial, one_mul, Real.norm_eq_abs, hσ ξ hξ]
    linear_combination -(σ : ℂ) * Complex.I_sq
  · simp [hξ]

private lemma wholeLineHilbertOp_posMode (n : ℕ) :
    wholeLineHilbertOp (unitMode (n : ℝ)) = unitMode (n : ℝ) := by
  have h := wholeLineHilbertOp_unitMode (c := (n : ℝ)) (σ := 1) fun ξ hξ ↦ by
    have hpos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg n) hξ.1
    rw [abs_of_pos hpos, div_self hpos.ne']
  simpa using h

private lemma wholeLineHilbertOp_negMode (n : ℕ) :
    wholeLineHilbertOp (unitMode (-(n : ℝ) - 1)) = -unitMode (-(n : ℝ) - 1) := by
  have h := wholeLineHilbertOp_unitMode (c := -(n : ℝ) - 1) (σ := -1) fun ξ hξ ↦ by
    have hlt : ξ < 0 := lt_of_lt_of_le hξ.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [abs_of_neg hlt, div_neg, div_self hlt.ne]
  simpa using h

private lemma disjoint_unitIoo_of_cast {a b : ℕ} (hab : a ≠ b) :
    ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 →
      Disjoint (Ioo (σ * a - (1 - σ) / 2) (σ * a - (1 - σ) / 2 + 1))
        (Ioo (σ * b - (1 - σ) / 2) (σ * b - (1 - σ) / 2 + 1)) := by
  intro σ hσ; refine disjoint_left.mpr fun ξ h1 h2 ↦ ?_
  rcases hσ with rfl | rfl <;> rcases lt_or_gt_of_ne hab with hlt | hgt <;>
    have := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (by assumption)) <;>
    push_cast at * <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma orthonormal_posMode : Orthonormal ℂ (fun n : ℕ ↦ unitMode (n : ℝ)) :=
  orthonormal_unitMode_seq (fun n ↦ (n : ℝ)) fun m n hmn ↦ by
    simpa using disjoint_unitIoo_of_cast hmn (Or.inl rfl)

private lemma orthonormal_negMode : Orthonormal ℂ (fun n : ℕ ↦ unitMode (-(n : ℝ) - 1)) :=
  orthonormal_unitMode_seq (fun n ↦ -(n : ℝ) - 1) fun m n hmn ↦ by
    simpa [sub_eq_add_neg, add_comm] using disjoint_unitIoo_of_cast hmn (Or.inr rfl)

/-- The spectrum of the whole-line Hilbert transform $A = i R_1$ on $L^2(\mathbb{R}; \mathbb{C})$
is $\{-1, 1\}$. -/
theorem spectrum_wholeLineHilbertOp :
    spectrum ℂ wholeLineHilbertOp = {(1 : ℂ), (-1 : ℂ)} := by
  refine Subset.antisymm ?_ ?_
  · intro lam hlam
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hlam2 : lam ^ 2 - 1 ≠ 0 := by
      rw [show lam ^ 2 - 1 = (lam - 1) * (lam + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hnot.1) (fun h ↦ hnot.2 (eq_neg_of_add_eq_zero_left h))
    set B : L2Real →L[ℂ] L2Real := wholeLineHilbertOp
    set R : L2Real →L[ℂ] L2Real := (lam ^ 2 - 1)⁻¹ • (lam • (1 : L2Real →L[ℂ] L2Real) + B)
    have hB2 : B * B = 1 := wholeLineHilbertOp_comp_self
    have hprodL : (lam • (1 : L2Real →L[ℂ] L2Real) - B) * (lam • 1 + B) =
        (lam ^ 2 - 1) • (1 : L2Real →L[ℂ] L2Real) := by
      rw [sub_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        one_mul, one_mul, mul_one, smul_smul, hB2, ← sq, add_comm (lam • B) 1,
        add_sub_add_comm, sub_self, add_zero, sub_smul, one_smul]
    have hprodR : (lam • (1 : L2Real →L[ℂ] L2Real) + B) * (lam • 1 - B) =
        (lam ^ 2 - 1) • (1 : L2Real →L[ℂ] L2Real) := by
      rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        one_mul, one_mul, mul_one, smul_smul, hB2, ← sq, sub_add_sub_cancel, sub_smul, one_smul]
    have hmulL : (lam • (1 : L2Real →L[ℂ] L2Real) - B) * R = 1 := by
      rw [show R = (lam ^ 2 - 1)⁻¹ • (lam • 1 + B) from rfl, mul_smul_comm, hprodL, smul_smul,
        inv_mul_cancel₀ hlam2, one_smul]
    have hmulR : R * (lam • (1 : L2Real →L[ℂ] L2Real) - B) = 1 := by
      rw [show R = (lam ^ 2 - 1)⁻¹ • (lam • 1 + B) from rfl, smul_mul_assoc, hprodR, smul_smul,
        inv_mul_cancel₀ hlam2, one_smul]
    have hunit : IsUnit (lam • (1 : L2Real →L[ℂ] L2Real) - B) :=
      ⟨⟨lam • 1 - B, R, hmulL, hmulR⟩, rfl⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam
    exact hlam hunit
  · rintro z (rfl | rfl)
    · have hn0 : ‖unitMode (0 : ℝ)‖ = 1 := by
        simpa only [Nat.cast_zero] using orthonormal_posMode.1 0
      have hp : wholeLineHilbertOp (unitMode (0 : ℝ)) = unitMode 0 := by
        simpa only [Nat.cast_zero] using wholeLineHilbertOp_posMode 0
      refine mem_spectrum_of_approx_eigen wholeLineHilbertOp 1 (fun _ ↦ unitMode 0)
        (fun _ ↦ hn0) ?_
      simp only [sub_apply, one_smul, one_apply_eq_self, hp, sub_self, norm_zero,
        tendsto_const_nhds]
    · have hn1 : ‖unitMode (-1 : ℝ)‖ = 1 := by
        simpa only [Nat.cast_zero, neg_zero, zero_sub] using orthonormal_negMode.1 0
      have hn : wholeLineHilbertOp (unitMode (-1 : ℝ)) = -unitMode (-1) := by
        simpa only [Nat.cast_zero, neg_zero, zero_sub] using wholeLineHilbertOp_negMode 0
      refine mem_spectrum_of_approx_eigen wholeLineHilbertOp (-1) (fun _ ↦ unitMode (-1))
        (fun _ ↦ hn1) ?_
      simp only [sub_apply, neg_smul, one_smul, neg_apply, one_apply_eq_self, hn, sub_self,
        norm_zero, tendsto_const_nhds]

/-- The numerical range of `wholeLineHilbertOp` equals the closed real interval $[-1, 1]$. -/
theorem numericalRange_wholeLineHilbertOp_eq :
    wholeLineHilbertOp.numericalRange = unitRealIntervalℂ := by
  refine Subset.antisymm numericalRange_wholeLineHilbertOp_subset ?_
  rintro z ⟨r, hr, rfl⟩
  have hn0 : ‖unitMode (0 : ℝ)‖ = 1 := by
    simpa only [Nat.cast_zero] using orthonormal_posMode.1 0
  have hp : wholeLineHilbertOp (unitMode (0 : ℝ)) = unitMode 0 := by
    simpa only [Nat.cast_zero] using wholeLineHilbertOp_posMode 0
  have h1 : (1 : ℂ) ∈ wholeLineHilbertOp.numericalRange :=
    mem_numericalRange_iff.mpr ⟨unitMode 0, hn0, by
      rw [hp, inner_self_eq_norm_sq_to_K, hn0]; simp⟩
  have hn1 : ‖unitMode (-1 : ℝ)‖ = 1 := by
    simpa only [Nat.cast_zero, neg_zero, zero_sub] using orthonormal_negMode.1 0
  have hn : wholeLineHilbertOp (unitMode (-1 : ℝ)) = -unitMode (-1) := by
    simpa only [Nat.cast_zero, neg_zero, zero_sub] using wholeLineHilbertOp_negMode 0
  have hm1 : (-1 : ℂ) ∈ wholeLineHilbertOp.numericalRange :=
    mem_numericalRange_iff.mpr ⟨unitMode (-1), hn1, by
      rw [hn, inner_neg_right, inner_self_eq_norm_sq_to_K, hn1]; simp⟩
  have hconv := wholeLineHilbertOp.convex_numericalRange hm1 h1
    (show 0 ≤ (1 - r) / 2 by linarith [hr.2])
    (show 0 ≤ (1 + r) / 2 by linarith [hr.1]) (by ring)
  convert hconv using 1
  simp only [Complex.real_smul]; push_cast; ring

private lemma infinite_eigenspace_of_orthonormal {μ : ℂ} (v : ℕ → L2Real)
    (horth : Orthonormal ℂ v) (heig : ∀ n, wholeLineHilbertOp (v n) = μ • v n) :
    ¬ Module.Finite ℂ (Module.End.eigenspace wholeLineHilbertOp.toLinearMap μ) := by
  intro hfin
  let E := Module.End.eigenspace wholeLineHilbertOp.toLinearMap μ
  let w : Fin (Module.finrank ℂ E + 1) → E :=
    fun k ↦ ⟨v k, Module.End.mem_eigenspace_iff.mpr (heig k)⟩
  have hlin : LinearIndependent ℂ w :=
    LinearIndependent.of_comp E.subtype
      (horth.linearIndependent.comp (fun k : Fin (Module.finrank ℂ E + 1) ↦ (k : ℕ))
        Fin.val_injective)
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- The $+1$-eigenspace of `wholeLineHilbertOp` is infinite-dimensional. -/
theorem wholeLine_eigenspace_one_infinite :
    ¬ Module.Finite ℂ (Module.End.eigenspace wholeLineHilbertOp.toLinearMap (1 : ℂ)) :=
  infinite_eigenspace_of_orthonormal (fun n ↦ unitMode (n : ℝ)) orthonormal_posMode
    (fun n ↦ by rw [one_smul]; exact wholeLineHilbertOp_posMode n)

/-- The $-1$-eigenspace of `wholeLineHilbertOp` is infinite-dimensional. -/
theorem wholeLine_eigenspace_neg_one_infinite :
    ¬ Module.Finite ℂ (Module.End.eigenspace wholeLineHilbertOp.toLinearMap (-1 : ℂ)) :=
  infinite_eigenspace_of_orthonormal (fun n ↦ unitMode (-(n : ℝ) - 1)) orthonormal_negMode
    (fun n ↦ by rw [neg_one_smul]; exact wholeLineHilbertOp_negMode n)

/-! ### 2. Hölder Sokhotski–Plemelj Jump Relations and $L^2(a, b)$ Traces -/

private lemma cauchyDen_ne_zero {x ε σ : ℝ} (hε : 0 < ε) (hσ : σ ^ 2 = 1) (y : ℝ) :
    (y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.zero_im, mul_zero,
    add_zero, mul_one, zero_sub, neg_eq_zero] at him
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> linarith

private lemma tendsto_arctan_div {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun ε : ℝ ↦ Real.arctan (t / ε)) (nhdsWithin 0 (Ioi 0))
      (𝓝 (if 0 < t then Real.pi / 2 else -(Real.pi / 2))) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le)]
    have hmul : Tendsto (fun ε : ℝ ↦ t * ε⁻¹) (nhdsWithin 0 (Ioi 0)) atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hneg tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (hmul.congr fun ε ↦ (div_eq_mul_inv t ε).symm)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    have hmul : Tendsto (fun ε : ℝ ↦ t * ε⁻¹) (nhdsWithin 0 (Ioi 0)) atTop :=
      Filter.Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (hmul.congr fun ε ↦ (div_eq_mul_inv t ε).symm)

private lemma cauchyKernel_integral_eval {a b x ε σ : ℝ} (hε : 0 < ε) (hσ : σ ^ 2 = 1) :
    (∫ y in a..b, (1 : ℂ) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) =
      ((1 / 2 * (Real.log ((b - x) ^ 2 + ε ^ 2) -
        Real.log ((a - x) ^ 2 + ε ^ 2)) : ℝ) : ℂ) +
        (σ : ℂ) * Complex.I *
          ((Real.arctan ((b - x) / ε) - Real.arctan ((a - x) / ε) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun y ↦ ((1 / 2 * Real.log ((y - x) ^ 2 + ε ^ 2) : ℝ) : ℂ) +
    (σ : ℂ) * Complex.I * (Real.arctan ((y - x) / ε) : ℂ)
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt F ((1 : ℂ) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) y := fun y _ ↦ by
    have hden_pos : 0 < (y - x) ^ 2 + ε ^ 2 := by positivity
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2 + ε ^ 2) (2 * (y - x)) y := by
      convert (((hasDerivAt_id' y).sub_const x).pow 2).add_const (ε ^ 2) using 1; ring
    have hd_log : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log ((t - x) ^ 2 + ε ^ 2))
        ((y - x) / ((y - x) ^ 2 + ε ^ 2)) y := by
      convert (hd_sq.log hden_pos.ne').const_mul (1 / 2 : ℝ) using 1; ring
    have hd_atan : HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - x) / ε))
        (ε / ((y - x) ^ 2 + ε ^ 2)) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t - x) / ε) ε⁻¹ y := by
        convert ((hasDerivAt_id' y).sub_const x).div_const ε using 1; ring
      convert hlin.arctan using 1; field_simp [hε.ne', hden_pos.ne']; ring
    convert hd_log.ofReal_comp.add ((hd_atan.ofReal_comp).const_mul ((σ : ℂ) * Complex.I)) using 1
    have hzC := cauchyDen_ne_zero hε hσ (x := x) y
    have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have hdenC : ((y : ℂ) - x) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
    push_cast; field_simp [hzC, hdenC]
    calc (y - x : ℂ) ^ 2 + ε ^ 2
        = ((y - x : ℂ) ^ 2 - (σ : ℂ) ^ 2 * Complex.I ^ 2 * ε ^ 2) := by
          rw [hσC, Complex.I_sq]; ring
      _ = ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε)) *
          ((y - x : ℂ) + (σ : ℂ) * Complex.I * ε) := by ring
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) volume a b :=
    (continuousOn_const.div (Complex.continuous_ofReal.sub continuous_const).continuousOn
      fun y _ ↦ cauchyDen_ne_zero hε hσ y).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; push_cast; ring

private lemma tendsto_cauchyKernel_integral {a b x σ : ℝ} (hx : x ∈ Ioo a b) (hσ : σ ^ 2 = 1) :
    Tendsto (fun ε : ℝ ↦
        ∫ y in a..b, (1 : ℂ) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((Real.log ((b - x) / (x - a)) : ℂ) + (σ : ℂ) * Complex.I * Real.pi)) := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hlogB : Tendsto (fun ε : ℝ ↦ Real.log ((b - x) ^ 2 + ε ^ 2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log ((b - x) ^ 2))) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.log ((b - x) ^ 2 + ε ^ 2)) 0 :=
      (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add (continuousAt_id.pow 2))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlogA : Tendsto (fun ε : ℝ ↦ Real.log ((a - x) ^ 2 + ε ^ 2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.log ((a - x) ^ 2))) := by
    have hne : a - x ≠ 0 := sub_ne_zero.mpr hx.1.ne
    have hc : ContinuousAt (fun ε : ℝ ↦ Real.log ((a - x) ^ 2 + ε ^ 2)) 0 :=
      (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add (continuousAt_id.pow 2))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hatanB : Tendsto (fun ε : ℝ ↦ Real.arctan ((b - x) / ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi / 2)) := by
    simpa [hbx] using tendsto_arctan_div hbx.ne'
  have hatanA : Tendsto (fun ε : ℝ ↦ Real.arctan ((a - x) / ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-(Real.pi / 2))) := by
    simpa [not_lt.mpr (sub_neg.mpr hx.1).le] using tendsto_arctan_div (sub_ne_zero.mpr hx.1.ne)
  have hre : Tendsto (fun ε : ℝ ↦ 1 / 2 * (Real.log ((b - x) ^ 2 + ε ^ 2) -
      Real.log ((a - x) ^ 2 + ε ^ 2))) (nhdsWithin 0 (Ioi 0))
      (𝓝 (Real.log ((b - x) / (x - a)))) := by
    have hval : 1 / 2 * (Real.log ((b - x) ^ 2) - Real.log ((a - x) ^ 2)) =
        Real.log ((b - x) / (x - a)) := by
      rw [show (a - x) ^ 2 = (x - a) ^ 2 by ring, Real.log_pow, Real.log_pow,
        Real.log_div hbx.ne' hxa.ne']; push_cast; ring
    rw [← hval]
    exact tendsto_const_nhds.mul (hlogB.sub hlogA)
  have him : Tendsto (fun ε : ℝ ↦ Real.arctan ((b - x) / ε) - Real.arctan ((a - x) / ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 Real.pi) := by
    simpa [sub_neg_eq_add, add_halves] using hatanB.sub hatanA
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((tendsto_const_nhds (x := (σ : ℂ) * Complex.I)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp him))
  exact hcomb.congr' (Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) fun ε hε ↦
    (cauchyKernel_integral_eval hε hσ).symm)

private lemma norm_holder_diff_div_cauchy_le {a b x y : ℝ} (ε σ : ℝ) {K α : ℝ≥0} {u : ℝ → ℂ}
    (hα0 : 0 < α) (hu : HolderOnWith K α u (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖(u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))‖ ≤
      (K : ℝ) * |y - x| ^ ((α : ℝ) - 1) := by
  by_cases hyx : y = x
  · subst hyx; simp only [sub_self, zero_div, norm_zero]; positivity
  · have hre : |y - x| ≤ ‖(y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε)‖ := by
      have h1 : (((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))).re = y - x := by simp
      calc |y - x| = |(((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))).re| := by rw [h1]
        _ ≤ ‖(y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε)‖ := Complex.abs_re_le_norm _
    have hnorm_yx : ‖(y : ℂ) - x‖ = |y - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiv : ‖(u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))‖ ≤
        ‖(u y - u x) / ((y : ℂ) - x)‖ := by
      rw [norm_div, norm_div, hnorm_yx]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr hyx)) hre
    exact hdiv.trans (norm_holder_diff_div_le hα0 hu hx hy)

private lemma holder_rpow_left_ii (a x : ℝ) {K α : ℝ≥0} (hα0 : 0 < α) :
    IntervalIntegrable (fun y : ℝ ↦ (K : ℝ) * (x - y) ^ ((α : ℝ) - 1)) volume a x := by
  have hsub := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a)
    (r := (α : ℝ) - 1) (by linarith [show (0 : ℝ) < α from hα0])).comp_sub_left
    x).symm.const_mul (K : ℝ)
  rwa [sub_zero, sub_sub_cancel] at hsub

private lemma holder_rpow_right_ii (x b : ℝ) {K α : ℝ≥0} (hα0 : 0 < α) :
    IntervalIntegrable (fun y : ℝ ↦ (K : ℝ) * (y - x) ^ ((α : ℝ) - 1)) volume x b := by
  have hsub := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - x)
    (r := (α : ℝ) - 1) (by linarith [show (0 : ℝ) < α from hα0])).comp_sub_right x).const_mul
    (K : ℝ)
  rwa [zero_add, sub_add_cancel] at hsub

private lemma holder_diff_div_dom_integrableOn {a b x : ℝ} {K α : ℝ≥0}
    (hα0 : 0 < α) (hx : x ∈ Ioo a b) :
    IntegrableOn (fun y : ℝ ↦ (K : ℝ) * |y - x| ^ ((α : ℝ) - 1)) (Ioc a b) volume := by
  rw [← Ioc_union_Ioc_eq_Ioc hx.1.le hx.2.le, integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
    refine (holder_rpow_left_ii a x (K := K) hα0).congr fun y hy ↦ ?_
    rw [uIoc_of_le hx.1.le] at hy; rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le]
    refine (holder_rpow_right_ii x b (K := K) hα0).congr fun y hy ↦ ?_
    rw [uIoc_of_le hx.2.le] at hy; rw [abs_of_pos (sub_pos.mpr hy.1)]

private lemma norm_integral_holder_diff_div_cauchy_le {a b x : ℝ} (ε σ : ℝ) {K α : ℝ≥0}
    {u : ℝ → ℂ} (hab : a < b) (hα0 : 0 < α) (hu : HolderOnWith K α u (Icc a b))
    (hx : x ∈ Ioo a b)
    (hint : IntervalIntegrable
      (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) volume a b) :
    ‖∫ y in a..b, (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))‖ ≤
      (K : ℝ) * (((b - a) ^ (α : ℝ) + (b - a) ^ (α : ℝ)) / (α : ℝ)) := by
  have had := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hx.2.le))
    (hint.mono_set (by
      rw [uIcc_of_le hx.2.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_left hx.1.le))
  have hL : ‖∫ y in a..x, (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))‖ ≤
      (K : ℝ) * ((x - a) ^ (α : ℝ) / (α : ℝ)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.1.le ?_
      (holder_rpow_left_ii a x hα0)).trans_eq (integral_sub_left_rpow a x hα0)
    filter_upwards with y hy
    refine (norm_holder_diff_div_cauchy_le ε σ hα0 hu (Ioo_subset_Icc_self hx)
      ⟨hy.1.le, hy.2.trans hx.2.le⟩).trans_eq ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
  have hR : ‖∫ y in x..b, (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))‖ ≤
      (K : ℝ) * ((b - x) ^ (α : ℝ) / (α : ℝ)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.2.le ?_
      (holder_rpow_right_ii x b hα0)).trans_eq (integral_sub_right_rpow x b hα0)
    filter_upwards with y hy
    refine (norm_holder_diff_div_cauchy_le ε σ hα0 hu (Ioo_subset_Icc_self hx)
      ⟨hx.1.le.trans hy.1.le, hy.2⟩).trans_eq ?_
    rw [abs_of_pos (sub_pos.mpr hy.1)]
  have hpow1 : (x - a) ^ (α : ℝ) ≤ (b - a) ^ (α : ℝ) :=
    Real.rpow_le_rpow (sub_pos.mpr hx.1).le (by linarith [hx.2]) hα0.le
  have hpow2 : (b - x) ^ (α : ℝ) ≤ (b - a) ^ (α : ℝ) :=
    Real.rpow_le_rpow (sub_pos.mpr hx.2).le (by linarith [hx.1]) hα0.le
  rw [← had]
  calc ‖(∫ y in a..x, _) + ∫ y in x..b, _‖
      ≤ ‖∫ y in a..x, _‖ + ‖∫ y in x..b, _‖ := norm_add_le _ _
    _ ≤ (K : ℝ) * ((x - a) ^ (α : ℝ) / (α : ℝ)) +
        (K : ℝ) * ((b - x) ^ (α : ℝ) / (α : ℝ)) := add_le_add hL hR
    _ ≤ (K : ℝ) * (((b - a) ^ (α : ℝ) + (b - a) ^ (α : ℝ)) / (α : ℝ)) := by
        rw [← mul_add, ← add_div]; gcongr

private lemma cauchyIntegral_eq_split {a b x ε σ : ℝ} {u : ℝ → ℂ} (hab : a < b)
    (hcont : ContinuousOn u (Icc a b)) (hε : 0 < ε) (hσ : σ ^ 2 = 1) :
    IntervalIntegrable
        (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) volume a b ∧
      cauchyIntegral a b u ((x : ℂ) + (σ : ℂ) * Complex.I * ε) =
        (1 / (2 * Real.pi * Complex.I)) *
          ((∫ y in a..b, (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) +
            u x * ∫ y in a..b,
              (1 : ℂ) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) := by
  have hden_cont : Continuous fun y : ℝ ↦ (y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε) :=
    Complex.continuous_ofReal.sub continuous_const
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab.le]
    exact (hcont.sub continuousOn_const).div hden_cont.continuousOn
      fun y _ ↦ cauchyDen_ne_zero hε hσ y
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) volume a b :=
    (continuousOn_const.div hden_cont.continuousOn
      fun y _ ↦ cauchyDen_ne_zero hε hσ y).intervalIntegrable
  refine ⟨hint1, ?_⟩
  rw [cauchyIntegral_def]
  congr 1
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint1 (hint2.const_mul (u x))]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

private lemma tendsto_cauchyIntegral_sign_of_holder {a b x σ : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith K α u (Icc a b))
    (hx : x ∈ Ioo a b) (hσ : σ ^ 2 = 1) :
    Tendsto (fun ε : ℝ ↦ cauchyIntegral a b u ((x : ℂ) + (σ : ℂ) * Complex.I * ε))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (((σ / 2 : ℝ) : ℂ) * u x + (1 / 2 : ℂ) * finiteHilbertApply a b u x)) := by
  have hcont : ContinuousOn u (Icc a b) := hu.continuousOn hα0
  have hfirst : Tendsto (fun ε : ℝ ↦
        ∫ y in a..b, (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ y in a..b, (u y - u x) / ((y : ℂ) - x))) := by
    simp_rw [intervalIntegral.integral_of_le hab.le]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ (K : ℝ) * |y - x| ^ ((α : ℝ) - 1)) ?_ ?_
      (holder_diff_div_dom_integrableOn hα0 hx) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (((hcont.mono Ioc_subset_Icc_self).sub continuousOn_const).div
        (Complex.continuous_ofReal.sub continuous_const).continuousOn
        fun y _ ↦ cauchyDen_ne_zero hε hσ y).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact norm_holder_diff_div_cauchy_le ε σ hα0 hu (Ioo_subset_Icc_self hx)
        (Ioc_subset_Icc_self hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume x)] with y _ hyx
      have hden0 : (y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * (0 : ℝ)) ≠ 0 := by
        simpa using sub_ne_zero.mpr (Complex.ofReal_injective.ne hyx)
      have hc : ContinuousAt
          (fun ε : ℝ ↦ (u y - u x) / ((y : ℂ) - ((x : ℂ) + (σ : ℂ) * Complex.I * ε))) 0 :=
        continuousAt_const.div (continuousAt_const.sub (continuousAt_const.add
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))) hden0
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb := (hfirst.add ((tendsto_const_nhds (x := u x)).mul
    (tendsto_cauchyKernel_integral hx hσ))).const_mul (1 / (2 * Real.pi * Complex.I))
  have htarget : (1 / (2 * Real.pi * Complex.I)) *
      ((∫ y in a..b, (u y - u x) / ((y : ℂ) - x)) +
        u x * ((Real.log ((b - x) / (x - a)) : ℂ) + (σ : ℂ) * Complex.I * Real.pi)) =
      ((σ / 2 : ℝ) : ℂ) * u x + (1 / 2 : ℂ) * finiteHilbertApply a b u x := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [finiteHilbertApply_def, cauchyPV_holder_eq hα0 hα1 hu hx]
    push_cast; field_simp [Complex.I_ne_zero, hpi]; ring
  rw [htarget] at hcomb
  exact hcomb.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦
    (cauchyIntegral_eq_split hab hcont hε hσ).2.symm)

/-- Upper boundary limit of the Cauchy integral for a Hölder continuous function on `[a, b]`. -/
theorem tendsto_cauchyIntegral_plus_of_holder {a b x : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith K α u (Icc a b))
    (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ cauchyIntegral a b u ((x : ℂ) + Complex.I * ε))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((1 / 2 : ℂ) * u x + (1 / 2 : ℂ) * finiteHilbertApply a b u x)) := by
  simpa using tendsto_cauchyIntegral_sign_of_holder (σ := 1) hab hα0 hα1 hu hx (by norm_num)

/-- Lower boundary limit of the Cauchy integral for a Hölder continuous function on `[a, b]`. -/
theorem tendsto_cauchyIntegral_minus_of_holder {a b x : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith K α u (Icc a b))
    (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ cauchyIntegral a b u ((x : ℂ) - Complex.I * ε))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (-(1 / 2 : ℂ) * u x + (1 / 2 : ℂ) * finiteHilbertApply a b u x)) := by
  have h := tendsto_cauchyIntegral_sign_of_holder (σ := -1) hab hα0 hα1 hu hx (by norm_num)
  simpa [sub_eq_add_neg, neg_mul, neg_div] using h

private lemma integrableOn_sub_left_rpow_Ioo {a b p : ℝ} (hab : a < b) (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ (x - a) ^ p) (Ioo a b) volume := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + a) volume volume :=
    measurePreserving_add_right volume a
  have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Ioo a b = Ioo (0 : ℝ) (b - a) := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hmp.integrableOn_comp_preimage (Homeomorph.addRight a).measurableEmbedding, hpre]
  have hcong : IntegrableOn (fun u : ℝ ↦ u ^ p) (Ioo (0 : ℝ) (b - a)) ↔
      IntegrableOn (fun x : ℝ ↦ ((fun y : ℝ ↦ (y - a) ^ p) ∘ fun u : ℝ ↦ u + a) x)
        (Ioo (0 : ℝ) (b - a)) :=
    integrableOn_congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
  rw [← hcong, intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hab)]
  exact hp

private lemma measurePreserving_reflect_Ioo (a b : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ a + b - x)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo a b)) := by
  have hpre : (fun x : ℝ ↦ a + b - x) ⁻¹' Ioo a b = Ioo a b := by
    ext x; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left volume (a + b)).restrict_preimage
    (s := Ioo a b) measurableSet_Ioo
  rwa [hpre] at hmp

private lemma abs_log_le_rpow_quart {t : ℝ} (ht : 0 < t) :
    |Real.log t| ≤ 4 * (t ^ (-1 / 4 : ℝ) + t ^ (1 / 4 : ℝ)) := by
  rcases le_or_gt 1 t with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog := Real.log_le_rpow_div ht.le (by norm_num : (0 : ℝ) < 1 / 4)
    have hrw : t ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * t ^ (1 / 4 : ℝ) := by ring
    linarith [Real.rpow_nonneg ht.le (-1 / 4 : ℝ)]
  · rw [abs_of_nonpos (Real.log_nonpos ht.le h1.le), ← Real.log_inv]
    have hlog := Real.log_le_rpow_div (inv_pos.mpr ht).le (by norm_num : (0 : ℝ) < 1 / 4)
    have hrw : (t⁻¹) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * t ^ (-1 / 4 : ℝ) := by
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]; ring
    linarith [Real.rpow_nonneg ht.le (1 / 4 : ℝ)]

private lemma memLp_ofReal_log_sub_left {a b : ℝ} (hab : a < b) :
    MemLp (fun x : ℝ ↦ (Real.log (x - a) : ℂ)) 2 (volume.restrict (Ioo a b)) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.log (x - a) : ℂ))
      (volume.restrict (Ioo a b)) :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp (measurable_id.sub_const a))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hdom : IntegrableOn (fun x : ℝ ↦ 32 * ((x - a) ^ (-1 / 2 : ℝ) + (b - a) ^ (1 / 2 : ℝ)))
      (Ioo a b) volume :=
    ((integrableOn_sub_left_rpow_Ioo hab (by norm_num)).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul 32
  refine hdom.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  set A : ℝ := (x - a) ^ (-1 / 4 : ℝ)
  set B : ℝ := (b - a) ^ (1 / 4 : ℝ)
  have hup : (x - a) ^ (1 / 4 : ℝ) ≤ B :=
    Real.rpow_le_rpow hxa.le (by linarith [hx.2]) (by norm_num)
  have h1 : |Real.log (x - a)| ≤ 4 * (A + B) := by
    have hl := abs_log_le_rpow_quart hxa
    dsimp only [A, B]; linarith
  have hsqA : A ^ 2 = (x - a) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxa.le]; congr 1; norm_num
  have hsqB : B ^ 2 = (b - a) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hab).le]; congr 1; norm_num
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc (Real.log (x - a)) ^ 2 = |Real.log (x - a)| ^ 2 := (sq_abs _).symm
    _ ≤ (4 * (A + B)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ 32 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
    _ = 32 * ((x - a) ^ (-1 / 2 : ℝ) + (b - a) ^ (1 / 2 : ℝ)) := by rw [hsqA, hsqB]

private lemma memLp_ofReal_log_sub_right {a b : ℝ} (hab : a < b) :
    MemLp (fun x : ℝ ↦ (Real.log (b - x) : ℂ)) 2 (volume.restrict (Ioo a b)) := by
  have hcomp := (memLp_ofReal_log_sub_left hab).comp_measurePreserving
    (measurePreserving_reflect_Ioo a b)
  refine hcomp.ae_eq (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]; ring_nf

private lemma memLp_exactCauchy0_sign {a b : ℝ} (hab : a < b) (c : ℂ) :
    MemLp (fun x : ℝ ↦ (Real.log ((x - a) / (b - x)) : ℂ) + c) 2
      (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine (((memLp_ofReal_log_sub_left hab).sub (memLp_ofReal_log_sub_right hab)).add
    (memLp_const c)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [Real.log_div (sub_pos.mpr hx.1).ne' (sub_pos.mpr hx.2).ne', Complex.ofReal_sub]

/-- Square-integrability of `exactCauchy0Plus a b` on `(a, b)`. -/
theorem memLp_exactCauchy0Plus {a b : ℝ} (hab : a < b) :
    MemLp (exactCauchy0Plus a b) 2 (volume.restrict (Ioo a b)) := by
  rw [show exactCauchy0Plus a b =
      fun x ↦ (Real.log ((x - a) / (b - x)) : ℂ) + -(Complex.I * Real.pi)
    from funext fun x ↦ by rw [exactCauchy0Plus_def]; ring]
  exact memLp_exactCauchy0_sign hab _

/-- Square-integrability of `exactCauchy0Minus a b` on `(a, b)`. -/
theorem memLp_exactCauchy0Minus {a b : ℝ} (hab : a < b) :
    MemLp (exactCauchy0Minus a b) 2 (volume.restrict (Ioo a b)) := by
  rw [show exactCauchy0Minus a b =
      fun x ↦ (Real.log ((x - a) / (b - x)) : ℂ) + Complex.I * Real.pi
    from funext fun x ↦ exactCauchy0Minus_def a b x]
  exact memLp_exactCauchy0_sign hab _

private lemma memLp_two_Ioo_of_continuous {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hsub : Ioo a b ⊆ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (hsub hx)

/-- Square-integrability of `exactCauchy1Plus a b` on `(a, b)`. -/
theorem memLp_exactCauchy1Plus {a b : ℝ} (hab : a < b) :
    MemLp (exactCauchy1Plus a b) 2 (volume.restrict (Ioo a b)) := by
  rw [show exactCauchy1Plus a b = fun x ↦
      Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) - x + ((a + b : ℝ) : ℂ) / 2
    from funext fun x ↦ exactCauchy1Plus_def a b x]
  exact memLp_two_Ioo_of_continuous hab (by fun_prop)

/-- Square-integrability of `exactCauchy1Minus a b` on `(a, b)`. -/
theorem memLp_exactCauchy1Minus {a b : ℝ} (hab : a < b) :
    MemLp (exactCauchy1Minus a b) 2 (volume.restrict (Ioo a b)) := by
  rw [show exactCauchy1Minus a b = fun x ↦
      -Complex.I * (Real.sqrt ((x - a) * (b - x)) : ℂ) - x + ((a + b : ℝ) : ℂ) / 2
    from funext fun x ↦ exactCauchy1Minus_def a b x]
  exact memLp_two_Ioo_of_continuous hab (by fun_prop)

private lemma memLp_exactCauchy2_branch {a b : ℝ} (hab : a < b) {α : ℝ}
    (hα1 : -1 / 2 < α) (hα2 : α < 1 / 2) (c : ℂ) :
    MemLp (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ (α : ℂ) * ((b - x : ℝ) : ℂ) ^ (-(α : ℂ)) * c - 1)
      2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  by_cases hα0 : α = 0
  · subst hα0; simpa [Complex.cpow_zero] using memLp_const (c - 1)
  · have hsin : Complex.sin (Real.pi * (α : ℂ)) ≠ 0 := by
      have hsinR : Real.sin (Real.pi * α) ≠ 0 := by
        have hpi := Real.pi_pos
        rcases lt_or_gt_of_ne hα0 with hneg | hpos
        · have hs := Real.sin_pos_of_pos_of_lt_pi (x := -(Real.pi * α))
            (by nlinarith) (by nlinarith)
          rw [Real.sin_neg] at hs; linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * α)
            (by nlinarith) (by nlinarith)).ne'
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr hsinR
    have hcoeff : (-2 * Complex.I * Complex.sin (Real.pi * (α : ℂ))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin
    have hpow : MemLp (fun x : ℝ ↦ (((x - a) / (b - x) : ℝ) : ℂ) ^ (α : ℂ)) 2
        (volume.restrict (Ioo a b)) := by
      refine ((memLp_exactSol2_two hab hα1 hα2).const_smul
        (-2 * Complex.I * Complex.sin (Real.pi * (α : ℂ)))⁻¹).ae_eq (.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul, exactSol2_def]
      rw [← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
    refine ((hpow.mul_const c).sub (memLp_const 1)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hbx : 0 < b - x := sub_pos.mpr hx.2
    have hpos : 0 < (x - a) / (b - x) := div_pos hxa hbx
    simp only [Pi.sub_apply]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxa.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hbx.ne'),
      ← Complex.exp_add, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_log hxa.le,
      ← Complex.ofReal_log hbx.le, Real.log_div hxa.ne' hbx.ne']
    congr 3; push_cast; ring

/-- Square-integrability of `exactCauchy2Plus a b α` on `(a, b)` for `-1 / 2 < α < 1 / 2`. -/
theorem memLp_exactCauchy2Plus {a b : ℝ} (hab : a < b) {α : ℝ} (hα1 : -1 / 2 < α)
    (hα2 : α < 1 / 2) :
    MemLp (exactCauchy2Plus a b α) 2 (volume.restrict (Ioo a b)) := by
  rw [show exactCauchy2Plus a b α = fun x ↦
      ((x - a : ℝ) : ℂ) ^ (α : ℂ) * ((b - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * α) - 1
    from funext fun x ↦ exactCauchy2Plus_def a b α x]
  exact memLp_exactCauchy2_branch hab hα1 hα2 _

/-- Square-integrability of `exactCauchy2Minus a b α` on `(a, b)` for `-1 / 2 < α < 1 / 2`. -/
theorem memLp_exactCauchy2Minus {a b : ℝ} (hab : a < b) {α : ℝ} (hα1 : -1 / 2 < α)
    (hα2 : α < 1 / 2) :
    MemLp (exactCauchy2Minus a b α) 2 (volume.restrict (Ioo a b)) := by
  rw [show exactCauchy2Minus a b α = fun x ↦
      ((x - a : ℝ) : ℂ) ^ (α : ℂ) * ((b - x : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.exp (Complex.I * Real.pi * α) - 1
    from funext fun x ↦ exactCauchy2Minus_def a b α x]
  exact memLp_exactCauchy2_branch hab hα1 hα2 _

/-! ### 3. Operator vs Principal Value Bridge and Interval Indicator Hilbert Transform -/

private lemma integral_Ioo_sub_eq_zero {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo a b) volume)
    (hzero : ∀ c d : ℝ, a < c → c < d → d < b → (∫ x in Ioo c d, f x) = 0)
    {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    (∫ x in Ioo c d, f x) = 0 := by
  let δ : ℕ → ℝ := fun n ↦ (d - c) / (2 * ((n : ℝ) + 2))
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_lt : ∀ n : ℕ, 2 * δ n < d - c := fun n ↦ by
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show 2 * δ n = (d - c) / ((n : ℝ) + 2) by dsimp [δ]; field_simp]
    exact div_lt_self (sub_pos.mpr hcd) h1
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) atTop atTop :=
      (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    simpa [δ, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlim)
  let F : ℕ → ℝ → ℂ := fun n ↦ (Ioo (c + δ n) (d - δ n)).indicator f
  have hF_int : ∀ n : ℕ, (∫ x : ℝ, F n x) = 0 := fun n ↦ by
    rw [integral_indicator measurableSet_Ioo]
    exact hzero _ _ (by linarith [hδ_pos n]) (by linarith [hδ_lt n]) (by linarith [hδ_pos n])
  have hg : Integrable ((Ioo a b).indicator f) volume := hf.integrable_indicator measurableSet_Ioo
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    ((hf.mono_set (Ioo_subset_Ioo (by linarith [hδ_pos n])
      (by linarith [hδ_pos n]))).integrable_indicator measurableSet_Ioo).aestronglyMeasurable
  have hF_dom : ∀ n : ℕ, ∀ᵐ x : ℝ ∂volume, ‖F n x‖ ≤ ‖(Ioo a b).indicator f x‖ := fun n ↦
    .of_forall fun x ↦ by
      by_cases hx : x ∈ Ioo (c + δ n) (d - δ n)
      · simp [F, hx, show x ∈ Ioo a b from ⟨by linarith [hx.1, hδ_pos n],
          by linarith [hx.2, hδ_pos n]⟩]
      · simp [F, hx]
  have hF_lim : ∀ᵐ x : ℝ ∂volume, Tendsto (fun n ↦ F n x) atTop (𝓝 ((Ioo c d).indicator f x)) :=
    .of_forall fun x ↦ by
      by_cases hx : x ∈ Ioo c d
      · have hev : ∀ᶠ n : ℕ in atTop, F n x = (Ioo c d).indicator f x := by
          filter_upwards [hδ_tend.eventually (gt_mem_nhds (lt_min (sub_pos.mpr hx.1)
            (sub_pos.mpr hx.2)))] with n hn
          simp [F, hx, show x ∈ Ioo (c + δ n) (d - δ n) from
            ⟨by linarith [lt_of_lt_of_le hn (min_le_left _ _)],
             by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩]
        exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
      · have heq : ∀ n : ℕ, F n x = (Ioo c d).indicator f x := fun n ↦ by
          simp [F, hx, show x ∉ Ioo (c + δ n) (d - δ n) from
            fun h ↦ hx ⟨by linarith [h.1, hδ_pos n], by linarith [h.2, hδ_pos n]⟩]
        simp_rw [heq]; exact tendsto_const_nhds
  have htend := tendsto_integral_of_dominated_convergence (fun x ↦ ‖(Ioo a b).indicator f x‖)
    hF_meas hg.norm hF_dom hF_lim
  simp_rw [hF_int] at htend
  rw [← integral_indicator measurableSet_Ioo]
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- If an integrable function on `(a, b)` has vanishing integral on every compactly contained open
subinterval `(c, d)`, then it vanishes almost everywhere on `(a, b)`. -/
theorem ae_eq_zero_restrict_Ioo_of_integral_Ioo_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Ioo a b) volume)
    (hzero : ∀ c d : ℝ, a < c → c < d → d < b → (∫ x in Ioo c d, f x) = 0) :
    f =ᵐ[volume.restrict (Ioo a b)] 0 := by
  let g : ℝ → ℂ := (Ioo a b).indicator f
  have hg : Integrable g volume := hf.integrable_indicator measurableSet_Ioo
  have hg_univ : (∫ x : ℝ, g x) = 0 := by
    rw [integral_indicator measurableSet_Ioo]
    exact integral_Ioo_sub_eq_zero hf hzero le_rfl hab le_rfl
  have hg_Ioo : ∀ c d : ℝ, (∫ x in Ioo c d, g x) = 0 := fun c d ↦ by
    rw [setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo]
    by_cases hlt : max c a < min d b
    · exact integral_Ioo_sub_eq_zero hf hzero (le_max_right c a) hlt (min_le_right d b)
    · rw [Ioo_eq_empty hlt, setIntegral_empty]
  let S : Set (Set ℝ) := ⋃ p : ℚ, ⋃ q : ℚ, ⋃ (_ : p < q), {Ioo (p : ℝ) (q : ℝ)}
  have hpi : IsPiSystem S := by
    rintro s hs t ht hne
    simp only [S, mem_iUnion, mem_singleton_iff] at hs ht ⊢
    rcases hs with ⟨p₁, q₁, _, rfl⟩
    rcases ht with ⟨p₂, q₂, _, rfl⟩
    rw [Ioo_inter_Ioo] at hne ⊢
    obtain ⟨_, hy1, hy2⟩ := hne
    have hlt : max p₁ p₂ < min q₁ q₂ := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_max, Rat.cast_min]; exact hy1.trans hy2
    exact ⟨max p₁ p₂, min q₁ q₂, hlt, by push_cast; rfl⟩
  have hall : ∀ s : Set ℝ, MeasurableSet s → (∫ x in s, g x) = 0 := by
    refine MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Ioo_rat) hpi (by simp) ?_ ?_ ?_
    · rintro t ht
      simp only [mem_iUnion, mem_singleton_iff] at ht
      rcases ht with ⟨p, q, _, rfl⟩; exact hg_Ioo p q
    · intro t htm ht
      have hsum := integral_add_compl htm hg
      rw [ht, zero_add, hg_univ] at hsum; exact hsum
    · intro u hdisj hum hu
      rw [integral_iUnion hum hdisj hg.integrableOn]; simp [hu]
  have hg0 := hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs
  filter_upwards [ae_restrict_of_ae hg0, ae_restrict_mem measurableSet_Ioo] with x hx hmem
  simpa [g, hmem] using hx

private lemma star_cauchyUpperFun (x₀ ε x : ℝ) :
    star (cauchyUpperFun x₀ ε x) = ((x : ℂ) - x₀ - Complex.I * ε)⁻¹ := by
  simp only [cauchyUpperFun_apply, star_inv₀, Complex.star_def, map_add, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_I]; ring

private lemma star_cauchyLowerFun (x₀ ε x : ℝ) :
    star (cauchyLowerFun x₀ ε x) = ((x : ℂ) - x₀ + Complex.I * ε)⁻¹ := by
  simp only [cauchyLowerFun_apply, star_inv₀, Complex.star_def, map_sub, map_mul,
    Complex.conj_ofReal, Complex.conj_I]; ring

/-- Poisson-kernel pairing identity connecting `wholeLineHilbertOp f` to Cauchy integrals. -/
theorem wholeLineHilbertOp_poisson_pairing (f : L2Real) (x₀ ε : ℝ) (hε : 0 < ε) :
    (∫ x : ℝ, ((ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2)) : ℝ) : ℂ) *
        (wholeLineHilbertOp f : ℝ → ℂ) x) =
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ y : ℝ, (((y : ℂ) - x₀ - Complex.I * ε)⁻¹ + ((y : ℂ) - x₀ + Complex.I * ε)⁻¹) *
          (f : ℝ → ℂ) y := by
  set U := (memLp_cauchyUpperFun x₀ ε hε).toLp (cauchyUpperFun x₀ ε)
  set L := (memLp_cauchyLowerFun x₀ ε hε).toLp (cauchyLowerFun x₀ ε)
  set uLp : L2Real := U - L
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_wholeLineHilbertOp
  have hL_eq : (2 * Real.pi * Complex.I)⁻¹ * ⟪uLp, wholeLineHilbertOp f⟫_ℂ =
      ∫ x : ℝ, ((ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2)) : ℝ) : ℂ) *
        (wholeLineHilbertOp f : ℝ → ℂ) x := by
    rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub U L, (memLp_cauchyUpperFun x₀ ε hε).coeFn_toLp,
      (memLp_cauchyLowerFun x₀ ε hε).coeFn_toLp] with x hsub hU hL
    rw [hsub, Pi.sub_apply, hU, hL, RCLike.inner_apply', starRingEnd_apply, star_sub,
      star_cauchyUpperFun, star_cauchyLowerFun, ← mul_assoc]
    congr 1
    have hz1 : (x : ℂ) - x₀ - Complex.I * ε ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp at him; linarith
    have hz2 : (x : ℂ) - x₀ + Complex.I * ε ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp at him; linarith
    have hden : ((x : ℂ) - x₀ - Complex.I * ε) * ((x : ℂ) - x₀ + Complex.I * ε) =
        (((x - x₀) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -(ε : ℂ) ^ 2 * Complex.I_sq
    have hden' : (((x - x₀) ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsub_inv : ((x : ℂ) - x₀ - Complex.I * ε)⁻¹ - ((x : ℂ) - x₀ + Complex.I * ε)⁻¹ =
        (2 * Complex.I * ε) / (((x - x₀) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hz1 hz2, ← hden]; ring
    rw [hsub_inv]; push_cast; field_simp [hpi, Complex.I_ne_zero, hden']
  have hR_eq : (2 * Real.pi * Complex.I)⁻¹ * ⟪wholeLineHilbertOp uLp, f⟫_ℂ =
      (1 / (2 * Real.pi * Complex.I)) *
        ∫ y : ℝ, (((y : ℂ) - x₀ - Complex.I * ε)⁻¹ + ((y : ℂ) - x₀ + Complex.I * ε)⁻¹) *
          (f : ℝ → ℂ) y := by
    have hHu : wholeLineHilbertOp uLp = U + L := by
      dsimp only [uLp]
      rw [map_sub, wholeLineHilbertOp_cauchyUpperLp x₀ ε hε,
        wholeLineHilbertOp_cauchyLowerLp x₀ ε hε, sub_neg_eq_add]
    rw [hHu, one_div]; congr 1
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add U L, (memLp_cauchyUpperFun x₀ ε hε).coeFn_toLp,
      (memLp_cauchyLowerFun x₀ ε hε).coeFn_toLp] with y hadd hU hL
    rw [hadd, Pi.add_apply, hU, hL, RCLike.inner_apply', starRingEnd_apply, star_add,
      star_cauchyUpperFun, star_cauchyLowerFun]
  rw [← hL_eq, ← hR_eq]; exact congrArg _ (hsym uLp f).symm

private lemma poissonIntervalKernel_eval {c d ε x : ℝ} (hcd : c ≤ d) (hε : 0 < ε) :
    (∫ x₀ in Ioo c d, ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2))) =
      (1 / Real.pi) * (Real.arctan ((x - c) / ε) - Real.arctan ((x - d) / ε)) := by
  let F : ℝ → ℝ := fun x₀ ↦ -(1 / Real.pi) * Real.arctan ((x - x₀) / ε)
  have hderiv : ∀ x₀ ∈ uIcc c d,
      HasDerivAt F (ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2))) x₀ := fun x₀ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (x - t) / ε) (-ε⁻¹) x₀ := by
      convert (((hasDerivAt_id' x₀).const_sub x).div_const ε) using 1; ring
    convert (hlin.arctan).const_mul (-(1 / Real.pi)) using 1
    have hden : (x - x₀) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hε.ne', hden]; ring
  have hint : IntervalIntegrable (fun x₀ : ℝ ↦ ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2)))
      volume c d :=
    (continuousOn_const.div (continuousOn_const.mul
      (((continuousOn_const.sub continuousOn_id).pow 2).add continuousOn_const))
      fun x₀ _ ↦ mul_ne_zero Real.pi_ne_zero
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne').intervalIntegrable
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; ring

private lemma poissonIntervalKernel_memLp {c d : ℝ} (hcd : c < d) :
    MemLp (fun x : ℝ ↦ if x < c - 1 then (d - c) / (Real.pi * (c - x) ^ 2)
      else if x ≤ d + 1 then (1 : ℝ)
      else (d - c) / (Real.pi * (x - d) ^ 2)) 2 volume := by
  let M : ℝ → ℝ := fun x ↦ if x < c - 1 then (d - c) / (Real.pi * (c - x) ^ 2)
    else if x ≤ d + 1 then (1 : ℝ)
    else (d - c) / (Real.pi * (x - d) ^ 2)
  have hmeas : AEStronglyMeasurable M volume :=
    (Measurable.ite measurableSet_Iio (by fun_prop)
      (Measurable.ite measurableSet_Iic measurable_const (by fun_prop))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hpow4 : ∀ t : ℝ, 1 ≤ t → (t⁻¹ ^ 2) ^ 2 ≤ t⁻¹ ^ 2 := fun t ht ↦ by
    have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hsq : t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ t)]
    nlinarith [sq_nonneg (t⁻¹ ^ 2)]
  have h1 : IntegrableOn (fun x : ℝ ↦ ‖M x‖ ^ 2) (Iio (c - 1)) volume := by
    refine ((integrableOn_inv_abs_sub_sq_Iio (a := c)).const_mul
      (((d - c) / Real.pi) ^ 2)).mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hcx : c - x ≠ 0 := by linarith [show x < c - 1 from hx]
    have hM : M x = (d - c) / (Real.pi * (c - x) ^ 2) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
    have habs : |x - c| = c - x := by
      rw [abs_of_neg (by linarith [show x < c - 1 from hx]), neg_sub]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, hM, habs,
      (show ((d - c) / (Real.pi * (c - x) ^ 2)) ^ 2 =
        ((d - c) / Real.pi) ^ 2 * ((c - x)⁻¹ ^ 2) ^ 2 by field_simp [Real.pi_ne_zero, hcx])]
    exact mul_le_mul_of_nonneg_left (hpow4 (c - x) (by linarith [show x < c - 1 from hx]))
      (sq_nonneg _)
  have h2 : IntegrableOn (fun x : ℝ ↦ ‖M x‖ ^ 2) (Icc (c - 1) (d + 1)) volume := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).mono'
      (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hM : M x = 1 := by
      dsimp only [M]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hx.1 (not_le.mpr h),
        ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
    rw [Real.norm_of_nonneg (sq_nonneg _), hM]; norm_num
  have h3 : IntegrableOn (fun x : ℝ ↦ ‖M x‖ ^ 2) (Ioi (d + 1)) volume := by
    refine ((integrableOn_inv_abs_sub_sq_Ioi (a := d)).const_mul
      (((d - c) / Real.pi) ^ 2)).mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxd : x - d ≠ 0 := by linarith [show d + 1 < x from hx]
    have hM : M x = (d - c) / (Real.pi * (x - d) ^ 2) := by
      dsimp only [M]; rw [ite_eq_right_iff.mpr fun _ ↦ by linarith [hcd, show d + 1 < x from hx],
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
    have habs : |x - d| = x - d := abs_of_pos (by linarith [show d + 1 < x from hx])
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, hM, habs,
      (show ((d - c) / (Real.pi * (x - d) ^ 2)) ^ 2 =
        ((d - c) / Real.pi) ^ 2 * ((x - d)⁻¹ ^ 2) ^ 2 by field_simp [Real.pi_ne_zero, hxd])]
    exact mul_le_mul_of_nonneg_left (hpow4 (x - d) (by linarith [show d + 1 < x from hx]))
      (sq_nonneg _)
  have huniv : Iio (c - 1) ∪ (Icc (c - 1) (d + 1) ∪ Ioi (d + 1)) = univ := by
    ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    exact (lt_or_ge x (c - 1)).imp_right fun hge ↦
      (le_or_gt x (d + 1)).imp (fun hle ↦ ⟨hge, hle⟩) id
  rw [← integrableOn_univ, ← huniv, integrableOn_union, integrableOn_union]
  exact ⟨h1, h2, h3⟩

private lemma cauchyIntegral_uniform_bound_Ioo {a b c d : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hab : a < b) (hα0 : 0 < α) (hu : HolderOnWith K α u (Icc a b))
    (hac : a < c) (hcd : c < d) (hdb : d < b) :
    ∃ B : ℝ, ∀ x₀ ∈ Ioo c d, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ‖cauchyIntegral a b u ((x₀ : ℂ) + Complex.I * ε)‖ +
        ‖cauchyIntegral a b u ((x₀ : ℂ) - Complex.I * ε)‖ ≤ B := by
  have hcont : ContinuousOn u (Icc a b) := hu.continuousOn hα0
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hMu_nn : 0 ≤ Mu := le_trans (norm_nonneg _) (hMu a (left_mem_Icc.mpr hab.le))
  set Idom : ℝ := (K : ℝ) * (((b - a) ^ (α : ℝ) + (b - a) ^ (α : ℝ)) / (α : ℝ))
  set Lmax : ℝ := max |Real.log ((b - d) ^ 2)| |Real.log ((b - a) ^ 2 + 1)| +
    max |Real.log ((c - a) ^ 2)| |Real.log ((b - a) ^ 2 + 1)|
  set C1 : ℝ := (1 / (2 * Real.pi)) * (Idom + Mu * ((1 / 2) * Lmax + Real.pi))
  have hlog_bd : ∀ lo hi t : ℝ, 0 < lo → lo ≤ t → t ≤ hi →
      |Real.log t| ≤ max |Real.log lo| |Real.log hi| := by
    intro lo hi t hlo h1 h2
    have hl1 := Real.log_le_log hlo h1
    have hl2 := Real.log_le_log (lt_of_lt_of_le hlo h1) h2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (Real.log lo), le_max_left |Real.log lo| |Real.log hi|],
      by linarith [le_abs_self (Real.log hi), le_max_right |Real.log lo| |Real.log hi|]⟩
  refine ⟨2 * C1, fun x₀ hx₀ ε hε ↦ ?_⟩
  have h_sign : ∀ σ : ℝ, σ ^ 2 = 1 →
      ‖cauchyIntegral a b u ((x₀ : ℂ) + (σ : ℂ) * Complex.I * ε)‖ ≤ C1 := fun σ hσ ↦ by
    obtain ⟨hint1, hsplit⟩ := cauchyIntegral_eq_split hab hcont hε.1 hσ
    have hx₀_ab : x₀ ∈ Ioo a b := ⟨hac.trans hx₀.1, hx₀.2.trans hdb⟩
    have hfirst_bd := norm_integral_holder_diff_div_cauchy_le ε σ hab hα0 hu hx₀_ab hint1
    have hsec_bd : ‖∫ y in a..b,
        (1 : ℂ) / ((y : ℂ) - ((x₀ : ℂ) + (σ : ℂ) * Complex.I * ε))‖ ≤
        (1 / 2) * Lmax + Real.pi := by
      rw [cauchyKernel_integral_eval hε.1 hσ]
      have hnorm_at : ‖((Real.arctan ((b - x₀) / ε) -
          Real.arctan ((a - x₀) / ε) : ℝ) : ℂ)‖ ≤ Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.neg_pi_div_two_lt_arctan ((b - x₀) / ε),
          Real.arctan_lt_pi_div_two ((b - x₀) / ε),
          Real.neg_pi_div_two_lt_arctan ((a - x₀) / ε),
          Real.arctan_lt_pi_div_two ((a - x₀) / ε)]
      have hlog1 := hlog_bd ((b - d) ^ 2) ((b - a) ^ 2 + 1) ((b - x₀) ^ 2 + ε ^ 2)
        (sq_pos_of_pos (sub_pos.mpr hdb)) (by nlinarith [hx₀.2, hdb, hε.1])
        (by nlinarith [hx₀_ab.1, hx₀_ab.2, hε.1, hε.2])
      have hlog2 := hlog_bd ((c - a) ^ 2) ((b - a) ^ 2 + 1) ((a - x₀) ^ 2 + ε ^ 2)
        (sq_pos_of_pos (sub_pos.mpr hac)) (by nlinarith [hx₀.1, hac, hε.1])
        (by nlinarith [hx₀_ab.1, hx₀_ab.2, hε.1, hε.2])
      have hlog_sub : |1 / 2 * (Real.log ((b - x₀) ^ 2 + ε ^ 2) -
          Real.log ((a - x₀) ^ 2 + ε ^ 2))| ≤ (1 / 2) * Lmax := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hlog1 hlog2)) (by norm_num)
      have hsig : ‖(σ : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hsig, Complex.norm_I,
        one_mul, one_mul]
      exact add_le_add hlog_sub hnorm_at
    have hpref : ‖1 / (2 * Real.pi * Complex.I)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    rw [hsplit, norm_mul, hpref]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul]
    exact add_le_add hfirst_bd (mul_le_mul (hMu x₀ (Ioo_subset_Icc_self hx₀_ab)) hsec_bd
      (norm_nonneg _) hMu_nn)
  have h1 := h_sign 1 (by norm_num)
  have h2 := h_sign (-1) (by norm_num)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1 h2
  linarith

private lemma aestronglyMeasurable_cauchyIntegral_shift {a b ε : ℝ} {u : ℝ → ℂ}
    (hab : a ≤ b) (hu : IntervalIntegrable u volume a b) (hε : 0 < ε) (s : Set ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦
      cauchyIntegral a b u ((x : ℂ) + Complex.I * ε) +
      cauchyIntegral a b u ((x : ℂ) - Complex.I * ε)) (volume.restrict s) := by
  have hcontC := (differentiableOn_cauchyIntegral hab hu).continuousOn
  have hp : Continuous fun x : ℝ ↦ cauchyIntegral a b u ((x : ℂ) + Complex.I * ε) :=
    hcontC.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun x ⟨_, _, hy⟩ ↦ by
      have him := congrArg Complex.im hy; simp at him; linarith
  have hm : Continuous fun x : ℝ ↦ cauchyIntegral a b u ((x : ℂ) - Complex.I * ε) :=
    hcontC.comp_continuous (Complex.continuous_ofReal.sub continuous_const) fun x ⟨_, _, hy⟩ ↦ by
      have him := congrArg Complex.im hy; simp at him; linarith
  exact (hp.add hm).aestronglyMeasurable

private lemma integrableOn_finiteHilbertApply {a b : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith K α u (Icc a b)) :
    IntegrableOn (finiteHilbertApply a b u) (Ioo a b) volume := by
  have hcont : ContinuousOn u (Icc a b) := hu.continuousOn hα0
  have hint_u : IntervalIntegrable u volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hcont.integrableOn_Icc
  have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable (fun x : ℝ ↦
      cauchyIntegral a b u ((x : ℂ) + Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) +
      cauchyIntegral a b u ((x : ℂ) - Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
      (volume.restrict (Ioo a b)) := fun n ↦
    aestronglyMeasurable_cauchyIntegral_shift hab.le hint_u (by positivity) (Ioo a b)
  have htend_ae : ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioo a b)), Tendsto (fun n : ℕ ↦
      cauchyIntegral a b u ((x : ℂ) + Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) +
      cauchyIntegral a b u ((x : ℂ) - Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
      atTop (𝓝 (finiteHilbertApply a b u x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hε_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n ↦ mem_Ioi.mpr (by positivity)⟩
    have hsum := ((tendsto_cauchyIntegral_plus_of_holder hab hα0 hα1 hu hx).comp hε_tend).add
      ((tendsto_cauchyIntegral_minus_of_holder hab hα0 hα1 hu hx).comp hε_tend)
    have heq : ((1 / 2 : ℂ) * u x + (1 / 2 : ℂ) * finiteHilbertApply a b u x) +
        (-(1 / 2 : ℂ) * u x + (1 / 2 : ℂ) * finiteHilbertApply a b u x) =
        finiteHilbertApply a b u x := by ring
    rwa [heq] at hsum
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop hmeas_n htend_ae
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hMu_nn : 0 ≤ Mu := le_trans (norm_nonneg _) (hMu a (left_mem_Icc.mpr hab.le))
  set C0 : ℝ := (K : ℝ) * (((b - a) ^ (α : ℝ) + (b - a) ^ (α : ℝ)) / (α : ℝ))
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hlog_int : IntegrableOn (fun x : ℝ ↦
      |Real.log (x - a)| + |Real.log (b - x)|) (Ioo a b) volume := by
    have h1 := ((memLp_ofReal_log_sub_left hab).integrable one_le_two).norm
    have h2 := ((memLp_ofReal_log_sub_right hab).integrable one_le_two).norm
    rw [IntegrableOn]
    simpa only [Pi.add_def, Complex.norm_real, Real.norm_eq_abs] using h1.add h2
  have hdom : IntegrableOn (fun x : ℝ ↦
      (1 / Real.pi) * (C0 + Mu * (|Real.log (x - a)| + |Real.log (b - x)|))) (Ioo a b) volume :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
      (hlog_int.const_mul Mu)).const_mul (1 / Real.pi)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  rw [finiteHilbertApply_def, cauchyPV_holder_eq hα0 hα1 hu hx, norm_mul, norm_div, norm_one,
    norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_mul]
  have hreg_bd : ‖∫ y in a..b, (u y - u x) / ((y : ℂ) - x)‖ ≤ C0 := by
    have h := norm_integral_holder_diff_div_cauchy_le (0 : ℝ) 1 hab hα0 hu hx
      (by simpa using holder_diff_div_intervalIntegrable hα0 hu (Ioo_subset_Icc_self hx))
    simpa using h
  have hlog_bd : ‖u x * (Real.log ((b - x) / (x - a)) : ℂ)‖ ≤
      Mu * (|Real.log (x - a)| + |Real.log (b - x)|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.log_div hbx.ne' hxa.ne']
    exact mul_le_mul (hMu x (Ioo_subset_Icc_self hx))
      ((abs_sub _ _).trans (by rw [add_comm])) (abs_nonneg _) hMu_nn
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hreg_bd hlog_bd))
    (by positivity)

/-- For a Hölder continuous function `u ∈ L²(a, b)` with exponent `0 < α ≤ 1`, the $L^2$
operator `finiteHilbertOp a b` agrees almost everywhere on `(a, b)` with the pointwise
Cauchy principal value transform `finiteHilbertApply a b u`. -/
theorem finiteHilbertOp_ae_eq_finiteHilbertApply {a b : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith K α u (Icc a b))
    (hu_mem : MemLp u 2 (volume.restrict (Ioo a b))) :
    (finiteHilbertOp a b (hu_mem.toLp u) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      finiteHilbertApply a b u := by
  let uLp : L2Interval a b := hu_mem.toLp u
  let f : L2Real := extendIntervalToL2 a b uLp
  let Af : L2Real := wholeLineHilbertOp f
  have hdiff_int : IntegrableOn
      (fun x : ℝ ↦ (finiteHilbertOp a b uLp : ℝ → ℂ) x - finiteHilbertApply a b u x)
      (Ioo a b) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    exact ((Lp.memLp (finiteHilbertOp a b uLp)).integrable one_le_two).sub
      (integrableOn_finiteHilbertApply hab hα0 hα1 hu)
  suffices h0 : (fun x : ℝ ↦ (finiteHilbertOp a b uLp : ℝ → ℂ) x - finiteHilbertApply a b u x)
      =ᵐ[volume.restrict (Ioo a b)] 0 by
    filter_upwards [h0] with x hx; exact sub_eq_zero.mp hx
  refine ae_eq_zero_restrict_Ioo_of_integral_Ioo_eq_zero hab hdiff_int fun c d hac hcd hdb ↦ ?_
  have hAe_op : (∫ x in Ioo c d, (finiteHilbertOp a b uLp : ℝ → ℂ) x) =
      ∫ x in Ioo c d, (Af : ℝ → ℂ) x := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_restrictL2ToInterval a b Af)]
      with x hfx hx
    exact hfx ⟨hac.trans hx.1, hx.2.trans hdb⟩
  have h_sub_eq : (∫ x in Ioo c d,
      ((finiteHilbertOp a b uLp : ℝ → ℂ) x - finiteHilbertApply a b u x)) =
      (∫ x in Ioo c d, (Af : ℝ → ℂ) x) - ∫ x in Ioo c d, finiteHilbertApply a b u x := by
    have h1 : IntegrableOn (finiteHilbertOp a b uLp : ℝ → ℂ) (Ioo c d) volume :=
      IntegrableOn.mono_set ((Lp.memLp (finiteHilbertOp a b uLp)).integrable one_le_two)
        (Ioo_subset_Ioo hac.le hdb.le)
    have h2 : IntegrableOn (finiteHilbertApply a b u) (Ioo c d) volume :=
      (integrableOn_finiteHilbertApply hab hα0 hα1 hu).mono_set (Ioo_subset_Ioo hac.le hdb.le)
    rw [integral_sub h1 h2, hAe_op]
  rw [h_sub_eq, sub_eq_zero]
  have hf_ae : (f : ℝ → ℂ) =ᵐ[volume] (Ioo a b).indicator u := by
    have h1 := ae_extendIntervalToL2 a b uLp
    have h2 := (ae_restrict_iff' measurableSet_Ioo).mp hu_mem.coeFn_toLp
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1]
    by_cases hym : y ∈ Ioo a b
    · rw [indicator_of_mem hym, indicator_of_mem hym]; exact hy2 hym
    · simp [hym]
  have hrhs_eq : ∀ (x₀ ε : ℝ), 0 < ε →
      (1 / (2 * Real.pi * Complex.I)) *
        (∫ y : ℝ, (((y : ℂ) - x₀ - Complex.I * ε)⁻¹ + ((y : ℂ) - x₀ + Complex.I * ε)⁻¹) *
          (f : ℝ → ℂ) y) =
      cauchyIntegral a b u ((x₀ : ℂ) + Complex.I * ε) +
        cauchyIntegral a b u ((x₀ : ℂ) - Complex.I * ε) := by
    intro x₀ ε hε
    have hcongr : (∫ y : ℝ, (((y : ℂ) - x₀ - Complex.I * ε)⁻¹ +
          ((y : ℂ) - x₀ + Complex.I * ε)⁻¹) * (f : ℝ → ℂ) y) =
        ∫ y in Ioo a b, (((y : ℂ) - x₀ - Complex.I * ε)⁻¹ +
          ((y : ℂ) - x₀ + Complex.I * ε)⁻¹) * u y := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (hf_ae.mono fun y hy ↦ ?_)
      dsimp only; rw [hy]; by_cases hyab : y ∈ Ioo a b <;> simp [hyab]
    have hint_pm : ∀ σ : ℝ, σ ^ 2 = 1 → IntervalIntegrable
        (fun y : ℝ ↦ u y / ((y : ℂ) - ((x₀ : ℂ) + (σ : ℂ) * Complex.I * ε))) volume a b :=
      fun σ hσ ↦ ContinuousOn.intervalIntegrable <| by
        rw [uIcc_of_le hab.le]
        exact (hu.continuousOn hα0).div
          (Complex.continuous_ofReal.sub continuous_const).continuousOn
          fun y _ ↦ cauchyDen_ne_zero (x := x₀) hε hσ y
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      cauchyIntegral_def, cauchyIntegral_def, ← mul_add, ← intervalIntegral.integral_add
        (by simpa using hint_pm 1 (by norm_num))
        (by simpa [sub_eq_add_neg, add_assoc] using hint_pm (-1) (by norm_num))]
    congr 1; exact intervalIntegral.integral_congr fun y _ ↦ by ring
  let M : ℝ → ℝ := fun x ↦ if x < c - 1 then (d - c) / (Real.pi * (c - x) ^ 2)
    else if x ≤ d + 1 then (1 : ℝ)
    else (d - c) / (Real.pi * (x - d) ^ 2)
  have hMAf : Integrable (fun x : ℝ ↦ M x * ‖(Af : ℝ → ℂ) x‖) volume :=
    (poissonIntervalKernel_memLp hcd).integrable_mul (Lp.memLp Af).norm
  let Kε : ℝ → ℝ → ℝ := fun ε x ↦ ∫ x₀ in Ioo c d, ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2))
  have hKε_bounds : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ Kε ε x ∧ Kε ε x ≤ M x := by
    intro ε hε x
    have hK_eval := poissonIntervalKernel_eval (x := x) hcd.le hε.1
    have hnn : 0 ≤ Kε ε x := by
      dsimp only [Kε]; rw [hK_eval]
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith [hcd]) hε.1.le)))
    have hle1 : Kε ε x ≤ 1 := by
      dsimp only [Kε]; rw [hK_eval]
      have h1 := Real.arctan_lt_pi_div_two ((x - c) / ε)
      have h2 := Real.neg_pi_div_two_lt_arctan ((x - d) / ε)
      calc (1 / Real.pi) * (Real.arctan ((x - c) / ε) - Real.arctan ((x - d) / ε))
          ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 := one_div_mul_cancel Real.pi_ne_zero
    have hdist_le : ∀ {r : ℝ}, 0 < r → (∀ x₀ ∈ Ioo c d, r ≤ |x - x₀|) →
        Kε ε x ≤ (d - c) / (Real.pi * r ^ 2) := fun {r} hr_pos hr_bd ↦ by
      have hpt : ∫ x₀ in Ioo c d, ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2)) ≤
          ∫ _x₀ in Ioo c d, (1 : ℝ) / (Real.pi * r ^ 2) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo fun x₀ hx₀ ↦ ?_
        · refine (ContinuousOn.integrableOn_Icc (continuousOn_const.div
            (continuousOn_const.mul
              (((continuousOn_const.sub continuousOn_id).pow 2).add continuousOn_const))
            fun x₀ _ ↦ mul_ne_zero Real.pi_ne_zero
              (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε.1)).ne')).mono_set
            Ioo_subset_Icc_self
        · have hsq : r ^ 2 ≤ (x - x₀) ^ 2 + ε ^ 2 := by
            have h1 := pow_le_pow_left₀ hr_pos.le (hr_bd x₀ hx₀) 2
            rw [sq_abs] at h1; linarith [sq_nonneg ε]
          exact div_le_div₀ (by positivity) hε.2 (mul_pos Real.pi_pos (sq_pos_of_pos hr_pos))
            (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)
      refine hpt.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr hcd).le]; ring
    refine ⟨hnn, ?_⟩
    dsimp only [M]
    split_ifs with hlt hle
    · exact hdist_le (by linarith) fun x₀ hx₀ ↦
        (by linarith [hx₀.1] : c - x ≤ -(x - x₀)).trans (neg_le_abs _)
    · exact hle1
    · exact hdist_le (by linarith [not_le.mp hle]) fun x₀ hx₀ ↦
        (by linarith [hx₀.2] : x - d ≤ x - x₀).trans (le_abs_self _)
  have hK_cont : ∀ ε : ℝ, 0 < ε → Continuous (Kε ε) := fun ε hε ↦ by
    rw [show Kε ε = fun x ↦ (1 / Real.pi) *
        (Real.arctan ((x - c) / ε) - Real.arctan ((x - d) / ε)) from
      funext fun x ↦ poissonIntervalKernel_eval hcd.le hε]
    fun_prop
  have hlhs_fubini : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∫ x₀ in Ioo c d, ∫ x : ℝ, ((ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2)) : ℝ) : ℂ) *
        (Af : ℝ → ℂ) x) =
      ∫ x : ℝ, (Kε ε x : ℂ) * (Af : ℝ → ℂ) x := by
    intro ε hε
    let G : ℝ × ℝ → ℂ := fun p ↦
      ((ε / (Real.pi * ((p.2 - p.1) ^ 2 + ε ^ 2)) : ℝ) : ℂ) * (Af : ℝ → ℂ) p.2
    have hG_meas : AEStronglyMeasurable G ((volume.restrict (Ioo c d)).prod volume) :=
      (Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.mul (((continuous_snd.sub continuous_fst).pow 2).add continuous_const))
        fun p ↦ mul_ne_zero Real.pi_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos hε.1)).ne')).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable Af).comp_snd)
    have hG_int : Integrable G ((volume.restrict (Ioo c d)).prod volume) := by
      have hG_swap : Integrable (G ∘ Prod.swap) (volume.prod (volume.restrict (Ioo c d))) := by
        rw [integrable_prod_iff (hG_meas.comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving)]
        refine ⟨.of_forall fun x ↦ ?_, ?_⟩
        · change IntegrableOn (fun y : ℝ ↦
              ((ε / (Real.pi * ((x - y) ^ 2 + ε ^ 2)) : ℝ) : ℂ) * (Af : ℝ → ℂ) x)
            (Ioo c d) volume
          refine (ContinuousOn.integrableOn_Icc ((Complex.continuous_ofReal.comp
            (continuous_const.div (continuous_const.mul
              (((continuous_const.sub continuous_id).pow 2).add continuous_const))
              fun x₀ ↦ mul_ne_zero Real.pi_ne_zero
                (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε.1)).ne')).continuousOn.mul
            continuousOn_const)).mono_set Ioo_subset_Icc_self
        · have hcongr : (fun x : ℝ ↦ ∫ y in Ioo c d, ‖(G ∘ Prod.swap) (x, y)‖) =
              fun x : ℝ ↦ Kε ε x * ‖(Af : ℝ → ℂ) x‖ := by
            ext x
            have hnorm_eq : (fun x₀ : ℝ ↦ ‖(G ∘ Prod.swap) (x, x₀)‖) =
                fun x₀ : ℝ ↦ (ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2))) * ‖(Af : ℝ → ℂ) x‖ := by
              ext x₀
              change ‖((ε / (Real.pi * ((x - x₀) ^ 2 + ε ^ 2)) : ℝ) : ℂ) * (Af : ℝ → ℂ) x‖ = _
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hε.1.le
                (mul_nonneg Real.pi_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))))]
            dsimp only [Kε]; rw [hnorm_eq, integral_mul_const]
          rw [hcongr]
          refine hMAf.mono' ((hK_cont ε hε.1).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable Af).norm) (.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hKε_bounds ε hε x).1 (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hKε_bounds ε hε x).2 (norm_nonneg _)
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        (MeasurableEquiv.prodComm).measurableEmbedding).mp hG_swap
    rw [MeasureTheory.integral_integral_swap hG_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [G, Kε]
    rw [integral_mul_const]
    congr 1; exact integral_ofReal
  have hL_tend : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, (Kε ε x : ℂ) * (Af : ℝ → ℂ) x)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x in Ioo c d, (Af : ℝ → ℂ) x)) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ M x * ‖(Af : ℝ → ℂ) x‖)
      ?_ ?_ hMAf ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      exact (Complex.continuous_ofReal.comp (hK_cont ε hε.1)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable Af)
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      refine .of_forall fun x ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hKε_bounds ε hε x).1]
      exact mul_le_mul_of_nonneg_right (hKε_bounds ε hε x).2 (norm_nonneg _)
    · filter_upwards [Measure.ae_ne volume c, Measure.ae_ne volume d] with x hxc hxd
      have hK_lim : Tendsto (fun ε : ℝ ↦ Kε ε x) (nhdsWithin 0 (Ioi 0))
          (𝓝 ((Ioo c d).indicator (fun _ ↦ (1 : ℝ)) x)) := by
        have hev : (fun ε ↦ Kε ε x) =ᶠ[nhdsWithin 0 (Ioi 0)] fun ε ↦
            (1 / Real.pi) * (Real.arctan ((x - c) / ε) - Real.arctan ((x - d) / ε)) :=
          Eventually.mono self_mem_nhdsWithin fun ε hε ↦
            poissonIntervalKernel_eval (x := x) hcd.le hε
        refine Tendsto.congr' hev.symm ?_
        have htend := tendsto_const_nhds (x := 1 / Real.pi) |>.mul
          ((tendsto_arctan_div (sub_ne_zero.mpr hxc)).sub
            (tendsto_arctan_div (sub_ne_zero.mpr hxd)))
        convert htend using 2
        by_cases hmem : x ∈ Ioo c d
        · simp [hmem, sub_pos.mpr hmem.1, not_lt.mpr (sub_neg.mpr hmem.2).le, Real.pi_ne_zero]
        · rcases lt_or_gt_of_ne hxc with h1 | h1
          · simp [hmem, not_lt.mpr (sub_neg.mpr h1).le,
              not_lt.mpr (sub_neg.mpr (h1.trans hcd)).le]
          · have hdx : d < x := lt_of_le_of_ne (not_lt.mp fun h ↦ hmem ⟨h1, h⟩) hxd.symm
            simp [hmem, sub_pos.mpr h1, sub_pos.mpr hdx]
      have hmul : Tendsto (fun ε : ℝ ↦ (Kε ε x : ℂ) * (Af : ℝ → ℂ) x)
          (nhdsWithin 0 (Ioi 0))
          (𝓝 ((((Ioo c d).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) * (Af : ℝ → ℂ) x)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hK_lim).mul tendsto_const_nhds
      have hind_eq : (((Ioo c d).indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) * (Af : ℝ → ℂ) x =
          (Ioo c d).indicator (Af : ℝ → ℂ) x := by by_cases hx : x ∈ Ioo c d <;> simp [hx]
      rwa [hind_eq] at hmul
  obtain ⟨B, hB⟩ := cauchyIntegral_uniform_bound_Ioo hab hα0 hu hac hcd hdb
  have hint_u : IntervalIntegrable u volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hu.continuousOn hα0).integrableOn_Icc
  have hR_tend : Tendsto (fun ε : ℝ ↦ ∫ x₀ in Ioo c d,
        cauchyIntegral a b u ((x₀ : ℂ) + Complex.I * ε) +
        cauchyIntegral a b u ((x₀ : ℂ) - Complex.I * ε))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x₀ in Ioo c d, finiteHilbertApply a b u x₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ B) ?_ ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      exact aestronglyMeasurable_cauchyIntegral_shift hab.le hint_u hε.1 (Ioo c d)
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x₀ hx₀
      exact (norm_add_le _ _).trans (hB x₀ hx₀ ε hε)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x₀ hx₀
      have hx₀_ab : x₀ ∈ Ioo a b := ⟨hac.trans hx₀.1, hx₀.2.trans hdb⟩
      have hsum := (tendsto_cauchyIntegral_plus_of_holder hab hα0 hα1 hu hx₀_ab).add
        (tendsto_cauchyIntegral_minus_of_holder hab hα0 hα1 hu hx₀_ab)
      have heq : ((1 / 2 : ℂ) * u x₀ + (1 / 2 : ℂ) * finiteHilbertApply a b u x₀) +
          (-(1 / 2 : ℂ) * u x₀ + (1 / 2 : ℂ) * finiteHilbertApply a b u x₀) =
          finiteHilbertApply a b u x₀ := by ring
      rwa [heq] at hsum
  have hL_eq_R : (fun ε : ℝ ↦ ∫ x : ℝ, (Kε ε x : ℂ) * (Af : ℝ → ℂ) x) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun ε : ℝ ↦ ∫ x₀ in Ioo c d,
        cauchyIntegral a b u ((x₀ : ℂ) + Complex.I * ε) +
        cauchyIntegral a b u ((x₀ : ℂ) - Complex.I * ε) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    rw [← hlhs_fubini ε hε]
    exact setIntegral_congr_fun measurableSet_Ioo fun x₀ _ ↦
      (wholeLineHilbertOp_poisson_pairing f x₀ ε hε.1).trans (hrhs_eq x₀ ε hε.1)
  exact tendsto_nhds_unique hL_tend (hR_tend.congr' hL_eq_R.symm)

/-- Explicit pointwise formula for the whole-line Hilbert transform of an interval indicator. -/
theorem wholeLineHilbertOp_indicatorIoo_ae_eq {c d : ℝ} (hcd : c < d) :
    (wholeLineHilbertOp (indicatorConstLp 2 (s := Ioo c d) measurableSet_Ioo
      measure_Ioo_lt_top.ne (1 : ℂ)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (1 / (Complex.I * Real.pi)) * (Real.log (|d - x| / |c - x|) : ℂ) := by
  let χ : L2Real :=
    indicatorConstLp 2 (s := Ioo c d) measurableSet_Ioo measure_Ioo_lt_top.ne (1 : ℂ)
  have hχ_ae : (χ : ℝ → ℂ) =ᵐ[volume] (Ioo c d).indicator fun _ ↦ (1 : ℂ) :=
    indicatorConstLp_coeFn
  have h_out : ∀ᵐ x : ℝ ∂volume, x ∉ Icc c d →
      (wholeLineHilbertOp χ : ℝ → ℂ) x =
        (1 / (Complex.I * Real.pi)) * (Real.log (|d - x| / |c - x|) : ℂ) := by
    have hriesz := TauCeti.ae_rieszTransform_eq_integral (1 : ℝ) χ (s := Icc c d) isCompact_Icc ?_
    · filter_upwards [hriesz, Lp.coeFn_smul Complex.I (TauCeti.rieszTransform ℂ (1 : ℝ) χ)]
        with x hx hsmul hnot
      have hmul : (wholeLineHilbertOp χ : ℝ → ℂ) x =
          Complex.I * TauCeti.rieszTransform ℂ (1 : ℝ) χ x := by
        rw [wholeLineHilbertOp_def, smul_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      rw [hmul, hx hnot]
      have hconst1 : TauCeti.rieszConst ℝ = 1 / Real.pi := by
        rw [TauCeti.rieszConst_def, Module.finrank_self]; norm_num [Real.Gamma_one]
      have hcongr : (∫ y : ℝ, TauCeti.rieszKernel (1 : ℝ) (x - y) • (χ : ℝ → ℂ) y) =
          (1 / Real.pi : ℂ) * ∫ y in c..d, (x - y : ℂ)⁻¹ := by
        have h1 : (∫ y : ℝ, TauCeti.rieszKernel (1 : ℝ) (x - y) • (χ : ℝ → ℂ) y) =
            ∫ y in Ioo c d, (1 / Real.pi : ℂ) * (x - y : ℂ)⁻¹ := by
          rw [← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (hχ_ae.mono fun y hy ↦ ?_)
          dsimp only; rw [hy]
          by_cases hycd : y ∈ Ioo c d
          · have hyx : x - y ≠ 0 := fun h0 ↦ by
              have : x = y := sub_eq_zero.mp h0; subst this; exact hnot (Ioo_subset_Icc_self hycd)
            rw [indicator_of_mem hycd, indicator_of_mem hycd, Complex.real_smul,
              TauCeti.rieszKernel_apply, hconst1, Module.finrank_self, RCLike.inner_apply,
              conj_trivial, one_mul, Real.norm_eq_abs, sq_abs]
            push_cast; field_simp [Real.pi_ne_zero, hyx]
          · simp [hycd]
        rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd.le,
          intervalIntegral.integral_const_mul]
      have hlog_eval : (∫ y in c..d, (x - y : ℂ)⁻¹) = -(Real.log (|d - x| / |c - x|) : ℂ) := by
        have hnot_mem : x < c ∨ d < x := by by_contra h; push Not at h; exact hnot h
        have hint : IntervalIntegrable (fun y : ℝ ↦ (x - y : ℂ)⁻¹) volume c d := by
          refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
          rw [uIcc_of_le hcd.le] at hy
          refine ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).inv₀
            ?_).continuousWithinAt
          change (x : ℂ) - (y : ℂ) ≠ 0
          rcases hnot_mem with hxc | hdx
          · exact_mod_cast (by linarith [hy.1] : x - y ≠ 0)
          · exact_mod_cast (by linarith [hy.2] : x - y ≠ 0)
        rcases hnot_mem with hxc | hdx
        · have hderiv : ∀ y ∈ uIcc c d,
              HasDerivAt (fun t : ℝ ↦ -(Real.log (t - x) : ℂ)) ((x - y : ℂ)⁻¹) y := by
            intro y hy; rw [uIcc_of_le hcd.le] at hy
            have hyx : 0 < y - x := by linarith [hy.1]
            convert (((hasDerivAt_id' y).sub_const x).log hyx.ne').ofReal_comp.neg using 1
            have hyxC : (y : ℂ) - x ≠ 0 := by exact_mod_cast hyx.ne'
            have hxyC : (x : ℂ) - y ≠ 0 := by exact_mod_cast (by linarith : x - y ≠ 0)
            push_cast; field_simp [hyxC, hxyC]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
            abs_of_pos (by linarith : 0 < d - x), abs_of_pos (by linarith : 0 < c - x),
            Real.log_div (by linarith : d - x ≠ 0) (by linarith : c - x ≠ 0)]
          push_cast; ring
        · have hderiv : ∀ y ∈ uIcc c d,
              HasDerivAt (fun t : ℝ ↦ -(Real.log (x - t) : ℂ)) ((x - y : ℂ)⁻¹) y := by
            intro y hy; rw [uIcc_of_le hcd.le] at hy
            have hxy : 0 < x - y := by linarith [hy.2]
            convert (((hasDerivAt_id' y).const_sub x).log hxy.ne').ofReal_comp.neg using 1
            have hxyC : (x : ℂ) - y ≠ 0 := by exact_mod_cast hxy.ne'
            push_cast; field_simp [hxyC]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
            abs_of_neg (by linarith : d - x < 0), abs_of_neg (by linarith : c - x < 0),
            neg_sub, neg_sub, Real.log_div (by linarith : x - d ≠ 0) (by linarith : x - c ≠ 0)]
          push_cast; ring
      rw [hcongr, hlog_eval]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [Complex.I_ne_zero, hpi]
      linear_combination -(Real.log (|d - x| / |c - x|) : ℂ) * Complex.I_sq
    · filter_upwards [hχ_ae] with x hx hnot
      rw [hx, indicator_of_notMem fun h ↦ hnot (Ioo_subset_Icc_self h)]
  have : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hu_mem : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume.restrict (Ioo c d)) := memLp_const 1
  have hu_toLp : extendIntervalToL2 c d (hu_mem.toLp (fun _ : ℝ ↦ (1 : ℂ))) = χ := by
    apply Lp.ext
    filter_upwards [ae_extendIntervalToL2 c d (hu_mem.toLp (fun _ : ℝ ↦ (1 : ℂ))),
      (ae_restrict_iff' measurableSet_Ioo).mp hu_mem.coeFn_toLp, hχ_ae] with x h1 h2 h3
    rw [h1, h3]
    by_cases hx : x ∈ Ioo c d
    · rw [indicator_of_mem hx, indicator_of_mem hx]; exact h2 hx
    · simp [hx]
  have hbridge := finiteHilbertOp_ae_eq_finiteHilbertApply hcd zero_lt_one le_rfl
    (show HolderOnWith (0 : ℝ≥0) 1 (fun _ : ℝ ↦ (1 : ℂ)) (Icc c d) from
      fun _ _ _ _ ↦ by simp) hu_mem
  have h_in : ∀ᵐ x : ℝ ∂volume, x ∈ Ioo c d →
      (wholeLineHilbertOp χ : ℝ → ℂ) x =
        (1 / (Complex.I * Real.pi)) * (Real.log (|d - x| / |c - x|) : ℂ) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_restrictL2ToInterval c d (wholeLineHilbertOp χ)),
      (ae_restrict_iff' measurableSet_Ioo).mp hbridge] with x hx1 hx2 hmem
    have heq : (finiteHilbertOp c d (hu_mem.toLp (fun _ : ℝ ↦ (1 : ℂ))) : ℝ → ℂ) x =
        (restrictL2ToInterval c d (wholeLineHilbertOp χ) : ℝ → ℂ) x := by
      rw [finiteHilbertOp_def, comp_apply, comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, hu_toLp]
    rw [← hx1 hmem, ← heq, hx2 hmem, finiteHilbertApply_def, cauchyPV_const_eq hmem,
      abs_of_pos (sub_pos.mpr hmem.2), abs_of_neg (sub_neg.mpr hmem.1), neg_sub]
  change (wholeLineHilbertOp χ : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [h_out, h_in, Measure.ae_ne volume c, Measure.ae_ne volume d]
    with x hout hin hxc hxd
  by_cases hmem : x ∈ Ioo c d
  · exact hin hmem
  · exact hout fun ⟨h1, h2⟩ ↦ hmem ⟨lt_of_le_of_ne h1 hxc.symm, lt_of_le_of_ne h2 hxd⟩

end Papers.arxiv_2303_13693
