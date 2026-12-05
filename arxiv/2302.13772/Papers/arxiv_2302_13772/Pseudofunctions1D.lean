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

public import TauCeti.Analysis.Distribution.SingularSupport
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Papers.arxiv_2302_13772.WellPosedness1D

import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# One-Dimensional Pseudofunctions `(x + i0)^λ`

This module constructs the one-dimensional boundary-value pseudofunctions `(x + i0)^λ ∈ 𝓢'(ℝ, ℂ)`
and `ξ_+^μ ∈ 𝓢'(ℝ, ℂ)` (`Section 2`, Eq. `\eqref{eq:xplusi0}`) and
proves their distributional derivatives (`Section 4`, line 337) and boundary-value limit as
`ε → 0⁺`:

* `xPlusIEps`: upper-half-plane regularized power `(x^2 + ε^2)^{λ/2} exp(i λ arg(x + i ε))`
  (`Eq. \eqref{eq:xplusi0}`).
* `xPlusI0Fun`, `logXPlusI0Fun`, `xiPlusFun`: locally integrable kernel functions for
  `(x + i0)^λ`, `log(x + i0)`, and `ξ_+^μ`.
* `xPlusI0Tempered`, `xPlusI0LogTempered`, `xiPlusTempered`: tempered distributions
  `(x + i0)^λ, log(x + i0), ξ_+^μ ∈ 𝓢'(ℝ, ℂ)` defined via `temperedOfPolyLocInt` for
  `λ > -1` and extended recursively to all `λ ∈ ℝ` via `∂_x (x + i0)^λ = λ (x + i0)^{λ - 1}`.
* `tendsto_xPlusIEps`: weak-`*` boundary-value convergence `(x + i ε)^λ → (x + i0)^λ` in
  `𝓢'(ℝ, ℂ)` as `ε → 0⁺` for `λ > -1`.
* `lineDerivOp_xPlusI0Tempered`, `iteratedLineDerivOp_two_xPlusI0Tempered`: distributional
  derivatives `∂_x (x + i0)^λ = λ (x + i0)^{λ - 1}` and
  `∂_x^2 (x + i0)^λ = λ(λ - 1) (x + i0)^{λ - 2}`.

(Fourier transforms, Sobolev regularity, singular support, Fourier-product powers, and 1D wave
solutions for `(x + i0)^λ` are formalized in `PseudofunctionsFourier1D`,
`PseudofunctionsFourierBound1D`, `PseudofunctionsSobolev1D`, `PseudofunctionsSingularSupport1D`,
`PseudofunctionsProduct1D`, and `AnomalousWave1D`.)

## Source correspondence

`main.tex`:
* Section 2 (`\label{sec:notations}`, Eq. `\eqref{eq:xplusi0}`, lines 245–254): `xPlusIEps`,
  `xPlusI0Fun`, `xiPlusFun`, `xiPlusTempered`, `xPlusI0Tempered`, `tendsto_xPlusIEps`.
* Section 4 (Proof of Proposition `\ref{prop:NLW1D}`, line 337): `lineDerivOp_xPlusI0Tempered`,
  `iteratedLineDerivOp_two_xPlusI0Tempered`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section Pseudofunctions1D

/-- Upper-half-plane regularized power function `x ↦ (x + i ε)^λ` for `ε > 0`, matching
Eq. `\eqref{eq:xplusi0}`: `(x^2 + ε^2)^{λ/2} exp(i λ arg(x + i ε))`. -/
def xPlusIEps (lam : ℂ) (ε x : ℝ) : ℂ :=
  ((x : ℂ) + (ε : ℂ) * Complex.I) ^ lam

theorem xPlusIEps_def (lam : ℂ) (ε x : ℝ) :
    xPlusIEps lam ε x = ((x : ℂ) + (ε : ℂ) * Complex.I) ^ lam :=
  rfl

/-- Pointwise boundary-value function of `(x + i0)^λ` on `ℝ \ {0}`: `x^λ` for `x > 0` and
`e^{i π λ} (-x)^λ` for `x < 0` (vanishing at `0`). -/
def xPlusI0Fun (lam : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then (x : ℂ) ^ lam
  else if x < 0 then Complex.exp (Complex.I * Real.pi * lam) * ((-x : ℝ) : ℂ) ^ lam
  else 0

theorem xPlusI0Fun_def (lam : ℂ) (x : ℝ) :
    xPlusI0Fun lam x =
      if 0 < x then (x : ℂ) ^ lam
      else if x < 0 then Complex.exp (Complex.I * Real.pi * lam) * ((-x : ℝ) : ℂ) ^ lam
      else 0 :=
  rfl

/-- Half-line power function `ξ_+^μ = max(ξ, 0)^μ` on `ℝ` (`ξ^μ` for `ξ > 0`, `0` for `ξ ≤ 0`). -/
def xiPlusFun (μ : ℂ) (ξ : ℝ) : ℂ :=
  if 0 < ξ then (ξ : ℂ) ^ μ else 0

theorem xiPlusFun_def (μ : ℂ) (ξ : ℝ) :
    xiPlusFun μ ξ = if 0 < ξ then (ξ : ℂ) ^ μ else 0 :=
  rfl

/-- `xPlusIEps lam ε x` agrees with `(x^2 + ε^2)^{λ/2} exp(i λ arg(x + i ε))` for `ε > 0`. -/
theorem xPlusIEps_eq_polar (lam : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    xPlusIEps lam ε x =
      (((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ (lam / 2)) *
        Complex.exp (Complex.I * lam * (Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I) : ℂ)) := by
  have hz : (x : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hsum_pos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hsum_ne : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  have hnorm_sq : ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + ε ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hlog_eq : Complex.log ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) =
      2 * (Real.log ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ : ℂ) := by
    rw [← Complex.ofReal_log hsum_pos.le, ← hnorm_sq,
      Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [xPlusIEps, Complex.cpow_def_of_ne_zero hz, Complex.log,
    Complex.cpow_def_of_ne_zero hsum_ne, ← Complex.exp_add, hlog_eq]
  congr 1
  ring

private theorem integrableOn_rpow_Ioc_zero {α : ℝ} (hα : -1 < α) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : ℝ ↦ x ^ α) (Set.Ioc 0 R) := by
  have h := intervalIntegral.intervalIntegrable_rpow' hα (a := 0) (b := R)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at h
  exact h

private theorem integrableOn_abs_rpow_Icc {α : ℝ} (hα : -1 < α) (R : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ α) (Set.Icc (-R) R) := by
  rcases le_or_gt R 0 with hR | hR
  · by_cases hR0 : R = 0
    · subst hR0; simp
    · have hlt : R < 0 := lt_of_le_of_ne hR hR0
      have hemp : Set.Icc (-R) R = ∅ := Set.Icc_eq_empty (by linarith)
      rw [hemp]; exact integrableOn_empty
  · have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ α) (Set.Ioc 0 R) := by
      refine (integrableOn_rpow_Ioc_zero hα hR).congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
      rw [abs_of_pos hx.1]
    have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ α) (Set.Ico (-R) 0) := by
      have h1 : (fun x : ℝ ↦ -x) ⁻¹' Set.Ico (-R) 0 = Set.Ioc 0 R := by
        ext x; simp [and_comm]
      rw [← ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding), h1]
      refine (integrableOn_rpow_Ioc_zero hα hR).congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
      simp [abs_of_pos hx.1]
    have hunion : Set.Icc (-R) R = Set.Ico (-R) 0 ∪ Set.Icc 0 R := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x < 0
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨not_lt.mp hx, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [hunion]
    exact hneg.union (hpos.congr_set_ae Ioc_ae_eq_Icc.symm)

theorem integrableOn_abs_rpow_compl_Icc {β : ℝ} (hβ : β < -1) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ β) (Set.Icc (-1 : ℝ) 1)ᶜ := by
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ β) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt hβ zero_lt_one).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos (lt_trans zero_lt_one hx)]
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ β) (Set.Iio (-1 : ℝ)) := by
    have h1 : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext x; simp
    rw [← ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding), h1]
    refine (integrableOn_Ioi_rpow_of_lt hβ zero_lt_one).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    simp [abs_of_pos (lt_trans zero_lt_one hx)]
  have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases h1 : x < -1
      · exact Or.inl h1
      · by_cases h2 : x ≤ 1
        · exact False.elim (h ⟨not_lt.mp h1, h2⟩)
        · exact Or.inr (not_le.mp h2)
    · rintro (h | h) <;> intro ⟨h1, h2⟩ <;> linarith
  rw [hcompl]
  exact hneg.union hpos

theorem integrable_poly_rpow_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    ∃ N : ℕ, Integrable (fun x : ℝ ↦ |x| ^ α * japaneseBracket x ^ (-(N : ℝ))) volume := by
  let N : ℕ := Nat.ceil (max 0 α) + 2
  refine ⟨N, ?_⟩
  have hN_ge : α + 2 ≤ (N : ℝ) := by
    have h1 : α ≤ (Nat.ceil (max 0 α) : ℝ) := le_trans (le_max_right 0 α) (Nat.le_ceil _)
    have h2 : ((Nat.ceil (max 0 α) + 2 : ℕ) : ℝ) = (Nat.ceil (max 0 α) : ℝ) + 2 := by
      push_cast; ring
    dsimp [N]; linarith
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ |x| ^ α * japaneseBracket x ^ (-(N : ℝ))) volume :=
    ((continuous_abs.measurable.pow_const α).mul
      ((Continuous.sqrt (continuous_const.add (continuous_norm.pow 2))).measurable.pow_const
        (-(N : ℝ)))).aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_abs_rpow_Icc hα 1).mono' hmeas.restrict ?_
    refine .of_forall fun x ↦ ?_
    have hnonneg : 0 ≤ |x| ^ α * japaneseBracket x ^ (-(N : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (japaneseBracket_pos x).le _)
    have hbr_le : japaneseBracket x ^ (-(N : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by simp)
    rw [Real.norm_of_nonneg hnonneg]
    calc
      |x| ^ α * japaneseBracket x ^ (-(N : ℝ))
          ≤ |x| ^ α * 1 := by gcongr
      _ = |x| ^ α := mul_one _
  · refine (integrableOn_abs_rpow_compl_Icc (β := α - (N : ℝ)) (by linarith)).mono'
      hmeas.restrict ?_
    rw [ae_restrict_iff' measurableSet_Icc.compl]
    refine .of_forall fun x hx ↦ ?_
    have hx_gt : 1 < |x| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc] at hx
      by_cases h1 : x < -1
      · rw [abs_of_neg (by linarith)]; linarith
      · have hx1 : 1 < x := by
          by_cases h2 : x ≤ 1
          · exact False.elim (hx ⟨not_lt.mp h1, h2⟩)
          · linarith
        rw [abs_of_pos (by linarith)]; linarith
    have hx_pos : 0 < |x| := lt_trans zero_lt_one hx_gt
    have hnonneg : 0 ≤ |x| ^ α * japaneseBracket x ^ (-(N : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg (japaneseBracket_pos x).le _)
    have hbr_ge : |x| ≤ japaneseBracket x := by
      simpa [Real.norm_eq_abs] using norm_le_japaneseBracket x
    have hbr_pow : japaneseBracket x ^ (-(N : ℝ)) ≤ |x| ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hbr_ge (by simp)
    rw [Real.norm_of_nonneg hnonneg]
    calc
      |x| ^ α * japaneseBracket x ^ (-(N : ℝ))
          ≤ |x| ^ α * |x| ^ (-(N : ℝ)) := by gcongr
      _ = |x| ^ (α - (N : ℝ)) := by
            rw [← Real.rpow_add hx_pos, sub_eq_add_neg]

/-- For `-1 < lam.re`, `xPlusI0Fun lam` is polynomially locally integrable on `ℝ`. -/
theorem isPolyLocInt_xPlusI0Fun {lam : ℂ} (hlam : -1 < lam.re) :
    IsPolyLocInt (xPlusI0Fun lam) := by
  have hae : AEStronglyMeasurable (xPlusI0Fun lam) volume := by
    unfold xPlusI0Fun
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite measurableSet_Ioi
      (Complex.measurable_ofReal.pow_const lam)
      (Measurable.ite measurableSet_Iio
        (measurable_const.mul
          ((Complex.measurable_ofReal.comp measurable_neg).pow_const lam))
        measurable_const)
  obtain ⟨N, hint⟩ := integrable_poly_rpow_of_gt_neg_one hlam
  let C : ℝ := 1 + Real.exp (Real.pi * |lam.im|)
  refine ⟨hae, N, (hint.const_mul C).mono' ?_ (.of_forall fun x ↦ ?_)⟩
  · exact hae.norm.mul
      (((Continuous.sqrt (continuous_const.add (continuous_norm.pow 2))).measurable.pow_const
        (-(N : ℝ))).aestronglyMeasurable)
  · have hnonneg : 0 ≤ ‖xPlusI0Fun lam x‖ * japaneseBracket x ^ (-(N : ℝ)) :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _)
    rw [Real.norm_of_nonneg hnonneg]
    have hnorm_x : ‖xPlusI0Fun lam x‖ ≤ C * |x| ^ lam.re := by
      unfold xPlusI0Fun
      split_ifs with hx1 hx2
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hx1, abs_of_pos hx1]
        dsimp [C]
        nlinarith [Real.rpow_nonneg hx1.le lam.re, Real.exp_pos (Real.pi * |lam.im|)]
      · have hnx : 0 < -x := neg_pos.mpr hx2
        rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hnx, abs_of_neg hx2]
        have him_eq : (Complex.I * ↑Real.pi * lam).re = -Real.pi * lam.im := by
          simp [mul_comm]
        rw [him_eq]
        have hexp_le : Real.exp (-Real.pi * lam.im) ≤ Real.exp (Real.pi * |lam.im|) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, neg_abs_le lam.im])
        dsimp [C]
        calc
          Real.exp (-Real.pi * lam.im) * (-x) ^ lam.re
              ≤ Real.exp (Real.pi * |lam.im|) * (-x) ^ lam.re := by gcongr
          _ ≤ (1 + Real.exp (Real.pi * |lam.im|)) * (-x) ^ lam.re := by
                nlinarith [Real.rpow_nonneg hnx.le lam.re]
      · simp only [norm_zero]
        positivity
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnorm_x (Real.rpow_nonneg (japaneseBracket_pos x).le _)

/-- For `-1 < μ.re`, `xiPlusFun μ` is polynomially locally integrable on `ℝ`. -/
theorem isPolyLocInt_xiPlusFun {μ : ℂ} (hμ : -1 < μ.re) :
    IsPolyLocInt (xiPlusFun μ) := by
  have hae : AEStronglyMeasurable (xiPlusFun μ) volume :=
    (Measurable.ite measurableSet_Ioi
      (Complex.measurable_ofReal.pow_const μ) measurable_const).aestronglyMeasurable
  obtain ⟨N, hint⟩ := integrable_poly_rpow_of_gt_neg_one hμ
  refine ⟨hae, N, hint.mono' ?_ (.of_forall fun ξ ↦ ?_)⟩
  · exact hae.norm.mul
      (((Continuous.sqrt (continuous_const.add (continuous_norm.pow 2))).measurable.pow_const
        (-(N : ℝ))).aestronglyMeasurable)
  · have hnonneg : 0 ≤ ‖xiPlusFun μ ξ‖ * japaneseBracket ξ ^ (-(N : ℝ)) :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
    rw [Real.norm_of_nonneg hnonneg]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
    unfold xiPlusFun
    split_ifs with hξ
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos hξ, abs_of_pos hξ]
    · simp only [norm_zero]; positivity

theorem integrable_schwartz_mul_of_isPolyLocInt
    {f : ℝ → ℂ} (hf : IsPolyLocInt f) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ f x * φ x) volume := by
  obtain ⟨hmeas, N, hint⟩ := hf
  let s : Finset (ℕ × ℕ) := {(0, 0), (N, 0)}
  let C : ℝ := 2 ^ (N + 1) * ((s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ)
  refine (hint.mul_const C).mono' (hmeas.mul φ.continuous.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  have hbr_le : japaneseBracket x ≤ 1 + ‖x‖ := by
    rw [japaneseBracket_def]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩
  have hpow : japaneseBracket x ^ (N : ℝ) ≤ (1 + ‖x‖) ^ N := by
    calc
      japaneseBracket x ^ (N : ℝ) ≤ (1 + ‖x‖) ^ (N : ℝ) :=
        Real.rpow_le_rpow (japaneseBracket_pos x).le hbr_le (Nat.cast_nonneg N)
      _ = (1 + ‖x‖) ^ N := Real.rpow_natCast _ _
  have h1plus : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
    by_cases hx1 : ‖x‖ ≤ 1
    · calc
        (1 + ‖x‖) ^ N ≤ (2 : ℝ) ^ N := by gcongr; linarith
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
          nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N, pow_nonneg (norm_nonneg x) N]
    · push Not at hx1
      calc
        (1 + ‖x‖) ^ N ≤ (2 * ‖x‖) ^ N := by gcongr; linarith
        _ = 2 ^ N * ‖x‖ ^ N := mul_pow 2 ‖x‖ N
        _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
          nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N]
  have h0 : ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ :=
    (by simpa using SchwartzMap.le_seminorm ℂ 0 0 φ x :
      ‖φ x‖ ≤ (schwartzSeminormFamily ℂ ℝ ℂ (0, 0)) φ).trans
      (Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) (by simp [s] : (0, 0) ∈ s)) φ)
  have hN : ‖x‖ ^ N * ‖φ x‖ ≤ (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ :=
    (by simpa using SchwartzMap.le_seminorm ℂ N 0 φ x :
      ‖x‖ ^ N * ‖φ x‖ ≤ (schwartzSeminormFamily ℂ ℝ ℂ (N, 0)) φ).trans
      (Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) (by simp [s] : (N, 0) ∈ s)) φ)
  have hsemi : ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤ C := by
    calc
      ‖φ x‖ * japaneseBracket x ^ (N : ℝ) ≤ ‖φ x‖ * (1 + ‖x‖) ^ N :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ ≤ ‖φ x‖ * (2 ^ N * (1 + ‖x‖ ^ N)) :=
        mul_le_mul_of_nonneg_left h1plus (norm_nonneg _)
      _ = 2 ^ N * (‖φ x‖ + ‖x‖ ^ N * ‖φ x‖) := by ring
      _ ≤ 2 ^ N * ((s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ +
            (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) := by gcongr
      _ = C := by dsimp [C]; rw [pow_succ]; ring
  rw [norm_mul, mul_comm (‖f x‖ * _) C, ← mul_assoc]
  have hcancel : japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ)) = 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
  calc
    ‖f x‖ * ‖φ x‖ = ‖f x‖ * 1 * ‖φ x‖ := by ring
    _ = ‖f x‖ * (japaneseBracket x ^ (N : ℝ) * japaneseBracket x ^ (-(N : ℝ))) * ‖φ x‖ := by
      rw [hcancel]
    _ = (‖φ x‖ * japaneseBracket x ^ (N : ℝ)) *
          (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) := by ring
    _ ≤ C * (‖f x‖ * japaneseBracket x ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_right hsemi
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _))
    _ = C * ‖f x‖ * japaneseBracket x ^ (-(N : ℝ)) := by ring

/-- The half-line pseudofunction `ξ_+^μ ∈ 𝓢'(ℝ, ℂ)` for `-1 < μ.re`. -/
def xiPlusTempered {μ : ℂ} (hμ : -1 < μ.re) : 𝓢'(ℝ, ℂ) :=
  temperedOfPolyLocInt (xiPlusFun μ) (isPolyLocInt_xiPlusFun hμ)

theorem xiPlusTempered_def {μ : ℂ} (hμ : -1 < μ.re) :
    xiPlusTempered hμ = temperedOfPolyLocInt (xiPlusFun μ) (isPolyLocInt_xiPlusFun hμ) :=
  rfl

/-- Logarithmic kernel `\log(x + i0) = \log|x| + i \pi \mathbf{1}_{x < 0}` on `ℝ \ {0}`, whose
distributional derivative is `(x + i0)^{-1}`. -/
def logXPlusI0Fun (x : ℝ) : ℂ :=
  if 0 < x then (Real.log x : ℂ)
  else if x < 0 then (Real.log (-x) : ℂ) + Complex.I * Real.pi
  else 0

theorem logXPlusI0Fun_def (x : ℝ) :
    logXPlusI0Fun x =
      if 0 < x then (Real.log x : ℂ)
      else if x < 0 then (Real.log (-x) : ℂ) + Complex.I * Real.pi
      else 0 :=
  rfl

/-- `logXPlusI0Fun` is polynomially locally integrable on `ℝ`. -/
theorem isPolyLocInt_logXPlusI0Fun : IsPolyLocInt logXPlusI0Fun := by
  have hae : AEStronglyMeasurable logXPlusI0Fun volume := by
    unfold logXPlusI0Fun
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.ite measurableSet_Ioi
      (Complex.measurable_ofReal.comp Real.measurable_log)
      (Measurable.ite measurableSet_Iio
        ((Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_neg)).add
          measurable_const)
        measurable_const)
  obtain ⟨N1, hN1⟩ := integrable_poly_rpow_of_gt_neg_one (α := -1 / 2) (by norm_num)
  obtain ⟨N2, hN2⟩ := integrable_poly_rpow_of_gt_neg_one (α := 1) (by norm_num)
  obtain ⟨N3, hN3⟩ := integrable_poly_rpow_of_gt_neg_one (α := 0) (by norm_num)
  let N : ℕ := max (max N1 N2) N3
  have hlog_bound : ∀ t : ℝ, 0 < t → |Real.log t| ≤ 2 * t ^ (-1 / 2 : ℝ) + t := by
    intro t ht
    by_cases ht1 : 1 ≤ t
    · rw [abs_of_nonneg (Real.log_nonneg ht1)]
      have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht
      have h2 : 0 ≤ t ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
      linarith
    · push Not at ht1
      rw [abs_of_nonpos (Real.log_nonpos ht.le ht1.le), ← Real.log_inv]
      have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
      have hhalf_pos : 0 < t ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
      have hlog_half : Real.log t⁻¹ = 2 * Real.log (t ^ (-1 / 2 : ℝ)) := by
        have heq : t⁻¹ = (t ^ (-1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul ht.le, ← Real.rpow_neg_one]; ring_nf
        rw [heq, Real.log_rpow hhalf_pos]
      have hle1 : Real.log (t ^ (-1 / 2 : ℝ)) ≤ t ^ (-1 / 2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hhalf_pos
      linarith
  have hmono (k : ℕ) (hk : k ≤ N) (α : ℝ)
      (hint : Integrable (fun x : ℝ ↦ |x| ^ α * japaneseBracket x ^ (-(k : ℝ))) volume) :
      Integrable (fun x : ℝ ↦ |x| ^ α * japaneseBracket x ^ (-(N : ℝ))) volume := by
    refine hint.mono' (((continuous_abs.measurable.pow_const α).mul
      ((Continuous.sqrt (continuous_const.add (continuous_norm.pow 2))).measurable.pow_const
        (-(N : ℝ)))).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (japaneseBracket_pos x).le _))]
    have hle : japaneseBracket x ^ (-(N : ℝ)) ≤ japaneseBracket x ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x)
        (by have : (k : ℝ) ≤ N := Nat.cast_le.mpr hk; linarith)
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (abs_nonneg _) _)
  have hint1 := hmono N1 ((le_max_left N1 N2).trans (le_max_left _ N3)) (-1 / 2) hN1
  have hint2 := hmono N2 ((le_max_right N1 N2).trans (le_max_left _ N3)) 1 hN2
  have hint3 := hmono N3 (le_max_right _ N3) 0 hN3
  refine ⟨hae, N, (((hint1.const_mul 2).add hint2).add (hint3.const_mul Real.pi)).mono'
    (hae.norm.mul
      (((Continuous.sqrt (continuous_const.add (continuous_norm.pow 2))).measurable.pow_const
        (-(N : ℝ))).aestronglyMeasurable)) (.of_forall fun x ↦ ?_)⟩
  have hnonneg : 0 ≤ ‖logXPlusI0Fun x‖ * japaneseBracket x ^ (-(N : ℝ)) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos x).le _)
  rw [Real.norm_of_nonneg hnonneg]
  have hnorm_x : ‖logXPlusI0Fun x‖ ≤ 2 * |x| ^ (-1 / 2 : ℝ) + |x| + Real.pi * |x| ^ (0 : ℝ) := by
    unfold logXPlusI0Fun
    split_ifs with hx1 hx2
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx1]
      have h1 := hlog_bound x hx1
      have hpi : 0 ≤ Real.pi * x ^ (0 : ℝ) := by positivity
      linarith
    · have hnx : 0 < -x := neg_pos.mpr hx2
      rw [abs_of_neg hx2]
      calc
        ‖(Real.log (-x) : ℂ) + Complex.I * Real.pi‖
            ≤ ‖(Real.log (-x) : ℂ)‖ + ‖Complex.I * Real.pi‖ := norm_add_le _ _
        _ = |Real.log (-x)| + Real.pi := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        _ ≤ 2 * (-x) ^ (-1 / 2 : ℝ) + (-x) + Real.pi := by linarith [hlog_bound (-x) hnx]
        _ = 2 * (-x) ^ (-1 / 2 : ℝ) + (-x) + Real.pi * (-x) ^ (0 : ℝ) := by simp
    · simp only [norm_zero]; positivity
  have hbr_nn : 0 ≤ japaneseBracket x ^ (-(N : ℝ)) :=
    Real.rpow_nonneg (japaneseBracket_pos x).le _
  dsimp only [Pi.add_apply]
  calc
    ‖logXPlusI0Fun x‖ * japaneseBracket x ^ (-(N : ℝ))
        ≤ (2 * |x| ^ (-1 / 2 : ℝ) + |x| + Real.pi * |x| ^ (0 : ℝ)) *
            japaneseBracket x ^ (-(N : ℝ)) :=
          mul_le_mul_of_nonneg_right hnorm_x hbr_nn
    _ = 2 * (|x| ^ (-1 / 2 : ℝ) * japaneseBracket x ^ (-(N : ℝ))) +
          |x| ^ (1 : ℝ) * japaneseBracket x ^ (-(N : ℝ)) +
          Real.pi * (|x| ^ (0 : ℝ) * japaneseBracket x ^ (-(N : ℝ))) := by
          simp only [Real.rpow_one]; ring

/-- Tempered distribution `\log(x + i0) ∈ 𝓢'(ℝ, ℂ)` whose derivative is `(x + i0)^{-1}`. -/
def xPlusI0LogTempered : 𝓢'(ℝ, ℂ) :=
  temperedOfPolyLocInt logXPlusI0Fun isPolyLocInt_logXPlusI0Fun

theorem xPlusI0LogTempered_def :
    xPlusI0LogTempered = temperedOfPolyLocInt logXPlusI0Fun isPolyLocInt_logXPlusI0Fun :=
  rfl

/-- Recursive analytic continuation of `(x + i0)^λ ∈ 𝓢'(ℝ, ℂ)` to all `λ : ℝ` via
`(x + i0)^λ = (λ + 1)⁻¹ \frac{d}{dx} (x + i0)^{λ + 1}` for `λ < -1` and
`(x + i0)^{-1} = \frac{d}{dx} \log(x + i0)` at `λ = -1`, starting from the locally integrable
kernel `xPlusI0Fun lam` for `-1 < λ`. -/
def xPlusI0TemperedAux : ℕ → ℝ → 𝓢'(ℝ, ℂ)
  | 0, lam =>
    if h : -1 < lam then
      temperedOfPolyLocInt (xPlusI0Fun (lam : ℂ))
        (isPolyLocInt_xPlusI0Fun (lam := (lam : ℂ)) (by simpa using h))
    else if lam = -1 then
      ∂_{(1 : ℝ)} xPlusI0LogTempered
    else 0
  | k + 1, lam =>
    if h : -1 < lam then
      temperedOfPolyLocInt (xPlusI0Fun (lam : ℂ))
        (isPolyLocInt_xPlusI0Fun (lam := (lam : ℂ)) (by simpa using h))
    else if lam = -1 then
      ∂_{(1 : ℝ)} xPlusI0LogTempered
    else
      (((lam + 1 : ℝ) : ℂ)⁻¹) • ∂_{(1 : ℝ)} (xPlusI0TemperedAux k (lam + 1))

theorem xPlusI0TemperedAux_succ (k : ℕ) (lam : ℝ) :
    xPlusI0TemperedAux (k + 1) lam =
      if h : -1 < lam then
        temperedOfPolyLocInt (xPlusI0Fun (lam : ℂ))
          (isPolyLocInt_xPlusI0Fun (lam := (lam : ℂ)) (by simpa using h))
      else if lam = -1 then
        ∂_{(1 : ℝ)} xPlusI0LogTempered
      else
        (((lam + 1 : ℝ) : ℂ)⁻¹) • ∂_{(1 : ℝ)} (xPlusI0TemperedAux k (lam + 1)) :=
  rfl

/-- The tempered pseudofunction `(x + i0)^λ ∈ 𝓢'(ℝ, ℂ)` for every real exponent `λ : ℝ`
(in particular for all `λ < 0`). -/
def xPlusI0Tempered (lam : ℝ) : 𝓢'(ℝ, ℂ) :=
  xPlusI0TemperedAux (Nat.floor (-lam) + 1) lam

/-- Step-invariance of `xPlusI0TemperedAux`: once `k ≥ Nat.floor (-lam) + 1`, increasing `k` leaves
`xPlusI0TemperedAux k lam` unchanged. -/
theorem xPlusI0TemperedAux_eq_of_ge {k : ℕ} {lam : ℝ} (hk : Nat.floor (-lam) + 1 ≤ k) :
    xPlusI0TemperedAux k lam = xPlusI0Tempered lam := by
  unfold xPlusI0Tempered
  suffices h : ∀ m n : ℕ, ∀ μ : ℝ, Nat.floor (-μ) + 1 ≤ m → Nat.floor (-μ) + 1 ≤ n →
      xPlusI0TemperedAux m μ = xPlusI0TemperedAux n μ from
    h k (Nat.floor (-lam) + 1) lam hk le_rfl
  intro m
  induction m with
  | zero => intro n μ hm _; omega
  | succ m ih =>
    intro n μ hm hn
    cases n with
    | zero => omega
    | succ n =>
      rw [xPlusI0TemperedAux_succ, xPlusI0TemperedAux_succ]
      split_ifs with hμ hμ1
      · rfl
      · rfl
      · congr 2
        have hfl : Nat.floor (-(μ + 1)) + 1 ≤ Nat.floor (-μ) := by
          have heq : -μ = (-(μ + 1)) + 1 := by ring
          rw [heq, Nat.floor_add_one (by linarith)]
        exact ih n (μ + 1) (by omega) (by omega)

/-- For `-1 < lam`, `xPlusI0Tempered lam` equals `temperedOfPolyLocInt (xPlusI0Fun lam) _`. -/
theorem xPlusI0Tempered_eq_of_neg_one_lt {lam : ℝ} (hlam : -1 < lam) :
    xPlusI0Tempered lam =
      temperedOfPolyLocInt (xPlusI0Fun (lam : ℂ))
        (isPolyLocInt_xPlusI0Fun (lam := (lam : ℂ)) (by simpa using hlam)) := by
  unfold xPlusI0Tempered
  rw [xPlusI0TemperedAux_succ, dite_eq_left hlam]

/-- At `lam = -1`, `(x + i0)^{-1} = \frac{d}{dx} \log(x + i0)`. -/
theorem xPlusI0Tempered_neg_one :
    xPlusI0Tempered (-1) = ∂_{(1 : ℝ)} xPlusI0LogTempered := by
  unfold xPlusI0Tempered
  rw [xPlusI0TemperedAux_succ, dite_eq_right (by norm_num), ite_eq_left rfl]

/-- **Derivative formula for `(x + i0)^λ`** (`Section 4`, line 337):
For every `lam : ℝ` with `lam ≠ 0` (in particular for all `lam < 0`),
`\frac{d}{dx} (x + i0)^λ = λ (x + i0)^{λ - 1}` in `𝓢'(ℝ, ℂ)`. -/
theorem lineDerivOp_xPlusI0Tempered {lam : ℝ} (hlam : lam ≠ 0) :
    ∂_{(1 : ℝ)} (xPlusI0Tempered lam) = (lam : ℂ) • xPlusI0Tempered (lam - 1) := by
  by_cases hgt : 0 < lam
  · have hlam_m1 : -1 < lam - 1 := by linarith
    rw [xPlusI0Tempered_eq_of_neg_one_lt (by linarith : -1 < lam),
      xPlusI0Tempered_eq_of_neg_one_lt hlam_m1]
    ext φ
    rw [TemperedDistribution.lineDerivOp_apply_apply,
      temperedOfPolyLocInt_apply, smul_apply,
      temperedOfPolyLocInt_apply, smul_eq_mul, ← integral_const_mul]
    have hneg_pos : ∫ x : ℝ, ((-∂_{(1 : ℝ)} φ) x * xPlusI0Fun (lam : ℂ) x) =
        ∫ x : ℝ, ((lam : ℂ) * (xPlusI0Fun ((lam - 1 : ℝ) : ℂ) x * φ x)) := by
      have hint1 : Integrable (fun x : ℝ ↦ (-∂_{(1 : ℝ)} φ) x * xPlusI0Fun (lam : ℂ) x) volume :=
        (integrable_schwartz_mul_of_isPolyLocInt
          (isPolyLocInt_xPlusI0Fun (lam := (lam : ℂ)) (by simpa using (show -1 < lam by linarith)))
          (∂_{(1 : ℝ)} φ)).neg.congr (.of_forall fun x ↦ by simp [mul_comm])
      have hint2 : Integrable
          (fun x : ℝ ↦ (lam : ℂ) * (xPlusI0Fun ((lam - 1 : ℝ) : ℂ) x * φ x)) volume :=
        (integrable_schwartz_mul_of_isPolyLocInt
          (isPolyLocInt_xPlusI0Fun (lam := ((lam - 1 : ℝ) : ℂ)) (by simpa using hlam_m1))
          φ).const_mul (lam : ℂ)
      let g : ℝ → ℂ := fun x ↦
        (-∂_{(1 : ℝ)} φ) x * xPlusI0Fun (lam : ℂ) x -
          (lam : ℂ) * (xPlusI0Fun ((lam - 1 : ℝ) : ℂ) x * φ x)
      have hg_int : Integrable g volume := hint1.sub hint2
      suffices hzero : ∫ x : ℝ, g x = 0 by
        simp only [g, integral_sub hint1 hint2] at hzero
        exact sub_eq_zero.mp hzero
      have hpos_int : ∀ (B : ℝ), 0 ≤ B →
          (∫ x in (0 : ℝ)..B, g x) = -(((B : ℝ) : ℂ) ^ (lam : ℂ) * φ B) := by
        intro B hB
        have h1 : (∫ x in (0 : ℝ)..B, g x) =
            ∫ x in (0 : ℝ)..B,
              -(((lam : ℂ) * ((x : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x +
                ((x : ℂ) ^ (lam : ℂ)) * (∂_{(1 : ℝ)} φ) x) := by
          refine intervalIntegral.integral_congr_ae ?_
          refine .of_forall fun x hx ↦ ?_
          rw [uIoc_of_le hB] at hx
          dsimp [g]
          simp only [xPlusI0Fun, hx.1, ↓reduceIte, neg_apply]
          ring
        rw [h1, intervalIntegral.integral_neg]
        have hcontF : ContinuousOn (fun x : ℝ ↦ ((x : ℂ) ^ (lam : ℂ)) * φ x) (Icc 0 B) := by
          refine ContinuousOn.mul ?_ φ.continuous.continuousOn
          rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
          intro xn x₀ hxn
          have hlim : Tendsto (fun n ↦ (xn n : ℝ)) atTop (𝓝 (x₀ : ℝ)) :=
            continuous_subtype_val.continuousAt.tendsto.comp hxn
          change Tendsto (fun n ↦ ((xn n : ℝ) : ℂ) ^ (lam : ℂ)) atTop
            (𝓝 (((x₀ : ℝ) : ℂ) ^ (lam : ℂ)))
          have heq_n : (fun n ↦ ((xn n : ℝ) : ℂ) ^ (lam : ℂ)) =
              fun n ↦ ((((xn n : ℝ) ^ lam) : ℝ) : ℂ) :=
            funext fun n ↦ (Complex.ofReal_cpow (xn n).2.1 lam).symm
          have heq_0 : ((x₀ : ℝ) : ℂ) ^ (lam : ℂ) = ((((x₀ : ℝ) ^ lam) : ℝ) : ℂ) :=
            (Complex.ofReal_cpow x₀.2.1 lam).symm
          rw [heq_n, heq_0]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((Real.continuous_rpow_const hgt.le).continuousAt.tendsto.comp hlim)
        have hderiv : ∀ x ∈ Ioo 0 B,
            HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ (lam : ℂ)) * φ x)
              (((lam : ℂ) * ((x : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x +
                ((x : ℂ) ^ (lam : ℂ)) * (∂_{(1 : ℝ)} φ) x) x := by
          intro x hx
          have hcp : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) ^ (lam : ℂ)))
              ((lam : ℂ) * ((x : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) x := by
            have hreal : HasDerivAt (fun x : ℝ ↦ x ^ lam) (lam * x ^ (lam - 1)) x := by
              simpa using (hasDerivAt_id x).rpow_const (p := lam) (Or.inl hx.1.ne')
            have hc : HasDerivAt (fun x : ℝ ↦ (((x ^ lam) : ℝ) : ℂ))
                (((lam * x ^ (lam - 1) : ℝ) : ℂ)) x :=
              (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).congr_deriv (by simp)
            have hev : (fun y : ℝ ↦ (((y ^ lam) : ℝ) : ℂ)) =ᶠ[𝓝 x]
                (fun y : ℝ ↦ ((y : ℂ) ^ (lam : ℂ))) := by
              filter_upwards [Ioi_mem_nhds hx.1] with y hy
              exact Complex.ofReal_cpow hy.le lam
            have hval : (((lam * x ^ (lam - 1) : ℝ) : ℂ)) =
                (lam : ℂ) * ((x : ℂ) ^ ((lam - 1 : ℝ) : ℂ)) := by
              rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le (lam - 1)]
            rw [← hval]
            exact hc.congr_of_eventuallyEq hev.symm
          have hφ : HasDerivAt (fun x : ℝ ↦ φ x) ((∂_{(1 : ℝ)} φ) x) x := by
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
            exact (φ.differentiableAt).hasFDerivAt.hasDerivAt
          exact hcp.mul hφ
        have hint_tot : IntervalIntegrable
            (fun x : ℝ ↦ ((lam : ℂ) * ((x : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x +
              ((x : ℂ) ^ (lam : ℂ)) * (∂_{(1 : ℝ)} φ) x) volume 0 B := by
          refine (hg_int.neg.intervalIntegrable (a := 0) (b := B)).congr_ae ?_
          refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
          rw [uIoc_of_le hB] at hx
          dsimp [g]
          simp only [xPlusI0Fun, hx.1, ↓reduceIte, neg_apply]
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hcontF hderiv hint_tot
        have h0 : ((0 : ℝ) : ℂ) ^ (lam : ℂ) * φ 0 = 0 := by
          simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hlam)]
        rw [hftc, h0, sub_zero]
      have hneg_int : ∀ (B : ℝ), 0 ≤ B →
          (∫ x in (-B)..0, g x) =
            (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((B : ℝ) : ℂ) ^ (lam : ℂ)) *
              φ (-B) := by
        intro B hB
        have hae0 : ∀ᵐ x : ℝ, x ≠ 0 := ae_iff.mpr (by simp)
        have h1 : (∫ x in (-B)..0, g x) =
            ∫ x in (-B)..0,
              -((lam : ℂ) * (Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) *
                ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x -
                (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ)) *
                  (∂_{(1 : ℝ)} φ) x := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hae0] with x hx0 hx
          rw [uIoc_of_le (by linarith)] at hx
          have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
          have hx_not_pos : ¬ (0 < x) := not_lt.mpr hx_neg.le
          dsimp [g]
          simp only [xPlusI0Fun, hx_not_pos, hx_neg, ↓reduceIte, neg_apply]
          ring
        rw [h1]
        have hcontF : ContinuousOn
            (fun x : ℝ ↦
              (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ)) *
                φ x) (Icc (-B) 0) := by
          refine (continuousOn_const.mul ?_).mul φ.continuous.continuousOn
          rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
          intro xn x₀ hxn
          have hlim : Tendsto (fun n ↦ -(xn n : ℝ)) atTop (𝓝 (-(x₀ : ℝ))) :=
            (continuous_neg.comp continuous_subtype_val).continuousAt.tendsto.comp hxn
          change Tendsto (fun n ↦ ((-(xn n : ℝ) : ℝ) : ℂ) ^ (lam : ℂ)) atTop
            (𝓝 (((-(x₀ : ℝ) : ℝ) : ℂ) ^ (lam : ℂ)))
          have heq_n : (fun n ↦ ((-(xn n : ℝ) : ℝ) : ℂ) ^ (lam : ℂ)) =
              fun n ↦ ((((-(xn n : ℝ)) ^ lam) : ℝ) : ℂ) :=
            funext fun n ↦ (Complex.ofReal_cpow (by linarith [(xn n).2.2]) lam).symm
          have heq_0 : ((-(x₀ : ℝ) : ℝ) : ℂ) ^ (lam : ℂ) = ((((-(x₀ : ℝ)) ^ lam) : ℝ) : ℂ) :=
            (Complex.ofReal_cpow (by linarith [x₀.2.2]) lam).symm
          rw [heq_n, heq_0]
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((Real.continuous_rpow_const hgt.le).continuousAt.tendsto.comp hlim)
        have hderiv : ∀ x ∈ Ioo (-B) 0,
            HasDerivAt
              (fun x : ℝ ↦
                (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ)) *
                  φ x)
              (((lam : ℂ) * (Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) *
                ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x +
                (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ)) *
                  (∂_{(1 : ℝ)} φ) x) x := by
          intro x hx
          have hnx : 0 < -x := neg_pos.mpr hx.2
          have hcp0 : HasDerivAt (fun x : ℝ ↦ ((-x : ℝ) : ℂ) ^ (lam : ℂ))
              (((lam : ℂ) * ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ)) * (-1)) x := by
            have hreal : HasDerivAt (fun x : ℝ ↦ (-x) ^ lam)
                ((lam * (-x) ^ (lam - 1)) * (-1)) x := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using
                (hasDerivAt_neg x).rpow_const (p := lam) (Or.inl hnx.ne')
            have hc : HasDerivAt (fun x : ℝ ↦ ((((-x) ^ lam) : ℝ) : ℂ))
                ((((lam * (-x) ^ (lam - 1)) * (-1) : ℝ) : ℂ)) x :=
              (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).congr_deriv (by simp)
            have hev : (fun y : ℝ ↦ ((((-y) ^ lam) : ℝ) : ℂ)) =ᶠ[𝓝 x]
                (fun y : ℝ ↦ ((-y : ℝ) : ℂ) ^ (lam : ℂ)) := by
              filter_upwards [Iio_mem_nhds hx.2] with y hy
              exact Complex.ofReal_cpow (by linarith [show y < 0 from hy]) lam
            have hval : ((((lam * (-x) ^ (lam - 1)) * (-1) : ℝ) : ℂ)) =
                ((lam : ℂ) * ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ)) * (-1) := by
              rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hnx.le (lam - 1)]
              norm_num
            rw [← hval]
            exact hc.congr_of_eventuallyEq hev.symm
          have hexp_shift : Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * (-1) =
              Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) := by
            have hsub_eq : Complex.I * Real.pi * (lam : ℂ) =
                Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ) + ↑Real.pi * Complex.I := by
              push_cast; ring
            rw [hsub_eq, Complex.exp_add, Complex.exp_pi_mul_I]
            ring
          have hcp : HasDerivAt
              (fun x : ℝ ↦
                Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ))
              ((lam : ℂ) * (Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) *
                ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) x := by
            refine (hcp0.const_mul _).congr_deriv ?_
            calc
              Complex.exp (Complex.I * Real.pi * (lam : ℂ)) *
                  ((lam : ℂ) * ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ) * (-1))
                  = (lam : ℂ) * ((Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * (-1)) *
                      ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ)) := by ring
              _ = (lam : ℂ) * (Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) *
                      ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ)) := by rw [hexp_shift]
          have hφ : HasDerivAt (fun x : ℝ ↦ φ x) ((∂_{(1 : ℝ)} φ) x) x := by
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
            exact (φ.differentiableAt).hasFDerivAt.hasDerivAt
          exact hcp.mul hφ
        have hint_tot : IntervalIntegrable
            (fun x : ℝ ↦
              ((lam : ℂ) * (Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) *
                ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x +
              (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ)) *
                (∂_{(1 : ℝ)} φ) x) volume (-B) 0 := by
          refine (hg_int.neg.intervalIntegrable (a := -B) (b := 0)).congr_ae ?_
          rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          filter_upwards [hae0] with x hx0 hx
          rw [uIoc_of_le (by linarith)] at hx
          have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
          have hx_not_pos : ¬ (0 < x) := not_lt.mpr hx_neg.le
          dsimp [g]
          simp only [xPlusI0Fun, hx_not_pos, hx_neg, ↓reduceIte, neg_apply]
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (by linarith) hcontF hderiv hint_tot
        have h0 : (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) *
            ((-(0 : ℝ) : ℝ) : ℂ) ^ (lam : ℂ)) * φ 0 = 0 := by
          simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hlam)]
        have hneg_eq : (∫ x in (-B)..0,
            -((lam : ℂ) * (Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) *
              ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x -
              (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ)) *
                (∂_{(1 : ℝ)} φ) x) =
            -∫ x in (-B)..0,
              (((lam : ℂ) * (Complex.exp (Complex.I * Real.pi * ((lam - 1 : ℝ) : ℂ)) *
                ((-x : ℝ) : ℂ) ^ ((lam - 1 : ℝ) : ℂ))) * φ x +
              (Complex.exp (Complex.I * Real.pi * (lam : ℂ)) * ((-x : ℝ) : ℂ) ^ (lam : ℂ)) *
                (∂_{(1 : ℝ)} φ) x) := by
          rw [← intervalIntegral.integral_neg]
          congr 1; ext x; ring
        rw [hneg_eq, hftc, h0, zero_sub, neg_neg]
        simp
      -- Send `B : ℕ → ∞` using rapid decay of Schwartz `φ`
      let K_deg : ℕ := Nat.ceil lam + 1
      obtain ⟨C_dec, hdec⟩ := φ.decay' K_deg 0
      have hK_ge : lam + 1 ≤ (K_deg : ℝ) := by
        have h1 : lam ≤ (Nat.ceil lam : ℝ) := Nat.le_ceil lam
        dsimp [K_deg]; push_cast; linarith
      have hdom_tendsto : Tendsto (fun n : ℕ ↦ C_dec * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ C_dec * (n : ℝ)⁻¹) atTop (𝓝 (C_dec * 0)) :=
          (tendsto_const_nhds (x := C_dec)).mul (tendsto_natCast_atTop_atTop.inv_tendsto_atTop)
        rwa [mul_zero] at h0
      have hdecay_B :
          Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ) ^ (lam : ℂ) * φ (n : ℝ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_tendsto
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        rcases eq_or_ne n 0 with rfl | hn
        · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hlam)]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have h1 := hdec (n : ℝ)
          simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hn_pos] at h1
          change (n : ℝ) ^ K_deg * ‖φ (n : ℝ)‖ ≤ C_dec at h1
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
          have hpow_le : (n : ℝ) ^ lam * ‖φ (n : ℝ)‖ ≤ C_dec * (n : ℝ)⁻¹ := by
            have hle1 : (n : ℝ) ^ (lam + 1) ≤ (n : ℝ) ^ (K_deg : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hK_ge
            rw [Real.rpow_natCast] at hle1
            calc
              (n : ℝ) ^ lam * ‖φ (n : ℝ)‖
                  = ((n : ℝ) ^ (lam + 1) * ‖φ (n : ℝ)‖) * (n : ℝ)⁻¹ := by
                      rw [Real.rpow_add hn_pos, Real.rpow_one]
                      field_simp
              _ ≤ ((n : ℝ) ^ K_deg * ‖φ (n : ℝ)‖) * (n : ℝ)⁻¹ := by gcongr
              _ ≤ C_dec * (n : ℝ)⁻¹ := by gcongr
          exact hpow_le
      have hdecay_negB :
          Tendsto (fun n : ℕ ↦ ((n : ℝ) : ℂ) ^ (lam : ℂ) * φ (-(n : ℝ))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_tendsto
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        rcases eq_or_ne n 0 with rfl | hn
        · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hlam)]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have h1 := hdec (-(n : ℝ))
          simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_neg, abs_of_pos hn_pos] at h1
          change (n : ℝ) ^ K_deg * ‖φ (-(n : ℝ))‖ ≤ C_dec at h1
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.ofReal_re]
          have hle1 : (n : ℝ) ^ (lam + 1) ≤ (n : ℝ) ^ (K_deg : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hK_ge
          rw [Real.rpow_natCast] at hle1
          calc
            (n : ℝ) ^ lam * ‖φ (-(n : ℝ))‖
                = ((n : ℝ) ^ (lam + 1) * ‖φ (-(n : ℝ))‖) * (n : ℝ)⁻¹ := by
                    rw [Real.rpow_add hn_pos, Real.rpow_one]
                    field_simp
            _ ≤ ((n : ℝ) ^ K_deg * ‖φ (-(n : ℝ))‖) * (n : ℝ)⁻¹ := by gcongr
            _ ≤ C_dec * (n : ℝ)⁻¹ := by gcongr
      have hlim_pos : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(n : ℝ), g x) atTop
          (𝓝 (∫ x in Set.Ioi (0 : ℝ), g x)) :=
        intervalIntegral_tendsto_integral_Ioi 0 hg_int.integrableOn tendsto_natCast_atTop_atTop
      have hlim_neg : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..0, g x) atTop
          (𝓝 (∫ x in Set.Iic (0 : ℝ), g x)) :=
        intervalIntegral_tendsto_integral_Iic 0 hg_int.integrableOn
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hlim_pos0 : (∫ x in Set.Ioi (0 : ℝ), g x) = 0 := by
        have h1 : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(n : ℝ), g x) atTop (𝓝 0) := by
          have heq : (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(n : ℝ), g x) =
              fun n : ℕ ↦ -(((n : ℝ) : ℂ) ^ (lam : ℂ) * φ (n : ℝ)) :=
            funext fun n ↦ hpos_int n (Nat.cast_nonneg n)
          rw [heq]
          simpa using hdecay_B.neg
        exact tendsto_nhds_unique hlim_pos h1
      have hlim_neg0 : (∫ x in Set.Iic (0 : ℝ), g x) = 0 := by
        have h1 : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..0, g x) atTop (𝓝 0) := by
          have heq : (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..0, g x) =
              fun n : ℕ ↦
                Complex.exp (Complex.I * Real.pi * (lam : ℂ)) *
                  (((n : ℝ) : ℂ) ^ (lam : ℂ) * φ (-(n : ℝ))) :=
            funext fun n ↦ by rw [hneg_int n (Nat.cast_nonneg n), mul_assoc]
          rw [heq]
          simpa using hdecay_negB.const_mul _
        exact tendsto_nhds_unique hlim_neg h1
      rw [← integral_add_compl measurableSet_Iic hg_int, Set.compl_Iic, hlim_neg0, hlim_pos0,
        add_zero]
    rw [hneg_pos]
    congr 1; ext x; ring
  · have hle : lam ≤ 0 := le_of_not_gt hgt
    have hlt : lam < 0 := lt_of_le_of_ne hle hlam
    have hnot : ¬ (-1 < lam - 1) := by linarith
    have hfl_eq : Nat.floor (-(lam - 1)) = Nat.floor (-lam) + 1 := by
      have : -(lam - 1) = -lam + 1 := by ring
      rw [this, Nat.floor_add_one (by linarith)]
    have hstep : xPlusI0Tempered (lam - 1) =
        (((lam : ℝ) : ℂ)⁻¹) • ∂_{(1 : ℝ)} (xPlusI0Tempered lam) := by
      unfold xPlusI0Tempered
      rw [hfl_eq, xPlusI0TemperedAux_succ, dite_eq_right hnot, ite_eq_right (by linarith),
        sub_add_cancel]
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    rw [hstep, smul_smul, mul_inv_cancel₀ hlamC, one_smul]

/-- **Second derivative of `(x + i0)^λ`** (`Section 4`, line 337):
For `lam < 0`, `\frac{d^2}{dx^2} (x + i0)^λ = λ(λ - 1) (x + i0)^{λ - 2}`. -/
theorem iteratedLineDerivOp_two_xPlusI0Tempered {lam : ℝ} (hlam : lam < 0) :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (xPlusI0Tempered lam)) =
      ((lam * (lam - 1) : ℝ) : ℂ) • xPlusI0Tempered (lam - 2) := by
  rw [lineDerivOp_xPlusI0Tempered hlam.ne, LineDeriv.lineDerivOp_smul,
    lineDerivOp_xPlusI0Tempered (by linarith), smul_smul, Complex.ofReal_mul]
  congr 2; ring

/-- **Upper-half-plane boundary limit `\eqref{eq:xplusi0}` (pointwise on `ℝ \ {0}`)**:
For every `lam : ℝ` and `x ≠ 0`, `xPlusIEps (lam : ℂ) ε x → xPlusI0Fun (lam : ℂ) x` as `ε → 0⁺`. -/
theorem tendsto_xPlusIEps_pointwise (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ xPlusIEps (lam : ℂ) ε x) (𝓝[>] 0)
      (𝓝 (xPlusI0Fun (lam : ℂ) x)) := by
  have hsq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hlim_rad_re : Tendsto (fun ε : ℝ ↦ (x ^ 2 + ε ^ 2) ^ (lam / 2))
      (𝓝[>] 0) (𝓝 (|x| ^ lam)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ x ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2 + (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.add ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h1 : Tendsto (fun ε : ℝ ↦ x ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) := by simpa using h0
    have h2 := (Real.continuousAt_rpow_const (x ^ 2) (lam / 2) (Or.inl hsq_pos.ne')).tendsto.comp h1
    have hval : (x ^ 2) ^ (lam / 2) = |x| ^ lam := by
      have hsq : x ^ 2 = |x| ^ (2 : ℝ) := by
        rw [← sq_abs, ← Real.rpow_natCast]; norm_num
      rw [hsq, ← Real.rpow_mul (abs_nonneg x)]
      ring_nf
    rwa [hval] at h2
  have hlim_rad : Tendsto (fun ε : ℝ ↦ (((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ ((lam : ℂ) / 2)))
      (𝓝[>] 0) (𝓝 (((|x| : ℝ) : ℂ) ^ (lam : ℂ))) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_rad_re
    rw [Complex.ofReal_cpow (abs_nonneg x) lam] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpos_sum : 0 ≤ x ^ 2 + ε ^ 2 := by positivity
    dsimp only [Function.comp_apply]
    rw [Complex.ofReal_cpow hpos_sum (lam / 2)]
    push_cast; rfl
  have hlim_quot : Tendsto (fun ε : ℝ ↦ x / Real.sqrt (x ^ 2 + ε ^ 2))
      (𝓝[>] 0) (𝓝 (x / |x|)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ x ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2 + (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.add ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h1 : Tendsto (fun ε : ℝ ↦ x ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) := by simpa using h0
    have hden : Tendsto (fun ε : ℝ ↦ Real.sqrt (x ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 |x|) := by
      have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rwa [Real.sqrt_sq_eq_abs] at h2
    exact tendsto_const_nhds.div hden (abs_ne_zero.mpr hx)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hnot : ¬ (0 < x) := not_lt.mpr hneg.le
    simp only [xPlusI0Fun, hnot, hneg, ↓reduceIte, abs_of_neg hneg] at hlim_rad hlim_quot ⊢
    have hlim_arg : Tendsto
        (fun ε : ℝ ↦ Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have hq : Tendsto (fun ε : ℝ ↦ x / Real.sqrt (x ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (-1)) := by
        have h3 : x / (-x) = -1 := by
          have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
          field_simp
        rwa [h3] at hlim_quot
      have harc := Real.continuous_arccos.continuousAt.tendsto.comp hq
      rw [Real.arccos_neg_one] at harc
      refine harc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have him : 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hε]
      rw [Complex.arg_of_im_pos him]
      have hnorm : ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + ε ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      simp [hnorm]
    have hlim_exp : Tendsto
        (fun ε : ℝ ↦
          Complex.exp (Complex.I * (lam : ℂ) * (Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I) : ℂ)))
        (𝓝[>] 0) (𝓝 (Complex.exp (Complex.I * Real.pi * (lam : ℂ)))) := by
      have h1 := Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := Complex.I * (lam : ℂ))).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_arg))
      have heq : Complex.I * (lam : ℂ) * (Real.pi : ℂ) = Complex.I * Real.pi * (lam : ℂ) := by ring
      rwa [heq] at h1
    have hprod := hlim_exp.mul hlim_rad
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [xPlusIEps_eq_polar (lam : ℂ) hε x, mul_comm]
  · simp only [xPlusI0Fun, hpos, ↓reduceIte, abs_of_pos hpos] at hlim_rad hlim_quot ⊢
    have hlim_arg : Tendsto
        (fun ε : ℝ ↦ Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
      have hq : Tendsto (fun ε : ℝ ↦ x / Real.sqrt (x ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 1) := by
        have h3 : x / x = 1 := div_self hx
        rwa [h3] at hlim_quot
      have harc := Real.continuous_arccos.continuousAt.tendsto.comp hq
      rw [Real.arccos_one] at harc
      refine harc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have him : 0 < ((x : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hε]
      rw [Complex.arg_of_im_pos him]
      have hnorm : ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + ε ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
      simp [hnorm]
    have hlim_exp : Tendsto
        (fun ε : ℝ ↦
          Complex.exp (Complex.I * (lam : ℂ) * (Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I) : ℂ)))
        (𝓝[>] 0) (𝓝 1) := by
      have h1 := Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := Complex.I * (lam : ℂ))).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_arg))
      simpa [Function.comp_def] using h1
    have hprod := hlim_rad.mul hlim_exp
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (xPlusIEps_eq_polar (lam : ℂ) hε x).symm

/-- **Distributional upper-half-plane limit `\eqref{eq:xplusi0}`**:
For `-1 < lam`, `(x + i ε)^λ → (x + i0)^λ` in `𝓢'(ℝ, ℂ)` as `ε → 0⁺`. -/
theorem tendsto_xPlusIEps {lam : ℝ} (hlam : -1 < lam) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * φ x) (𝓝[>] 0)
      (𝓝 (xPlusI0Tempered lam φ)) := by
  rw [xPlusI0Tempered_eq_of_neg_one_lt hlam, temperedOfPolyLocInt_apply]
  have heq_target : (∫ x : ℝ, φ x * xPlusI0Fun (lam : ℂ) x) =
      ∫ x : ℝ, xPlusI0Fun (lam : ℂ) x * φ x :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [heq_target]
  let bound : ℝ → ℝ := fun x ↦ (|x| ^ lam + japaneseBracket x ^ lam) * ‖φ x‖
  have hbound_int : Integrable bound volume := by
    have hbr_cont : Continuous (japaneseBracket : ℝ → ℝ) := continuous_japaneseBracket
    have hbr_pow_cont : Continuous (fun x : ℝ ↦ japaneseBracket x ^ lam) :=
      hbr_cont.rpow_const fun x ↦ Or.inl (japaneseBracket_pos x).ne'
    have hmeas_abs : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ lam) volume :=
      (continuous_abs.measurable.pow_const lam).aestronglyMeasurable
    have hpoly : IsPolyLocInt (fun x : ℝ ↦ (((|x| ^ lam + japaneseBracket x ^ lam : ℝ) : ℂ))) := by
      have hae : AEStronglyMeasurable
          (fun x : ℝ ↦ (((|x| ^ lam + japaneseBracket x ^ lam : ℝ) : ℂ))) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hmeas_abs.add hbr_pow_cont.aestronglyMeasurable)
      obtain ⟨N1, hN1⟩ := integrable_poly_rpow_of_gt_neg_one hlam
      let N2 : ℕ := Nat.ceil (max 0 lam) + 2
      have hN2_ge : lam + 2 ≤ (N2 : ℝ) := by
        have h1 : lam ≤ (Nat.ceil (max 0 lam) : ℝ) := le_trans (le_max_right 0 lam) (Nat.le_ceil _)
        dsimp [N2]; push_cast; linarith
      let N : ℕ := max N1 N2
      refine ⟨hae, N, ?_⟩
      have hbr_negN_cont : Continuous (fun x : ℝ ↦ japaneseBracket x ^ (-(N : ℝ))) :=
        hbr_cont.rpow_const fun x ↦ Or.inl (japaneseBracket_pos x).ne'
      have hint1 : Integrable (fun x : ℝ ↦ |x| ^ lam * japaneseBracket x ^ (-(N : ℝ))) volume := by
        refine hN1.mono' (hmeas_abs.mul hbr_negN_cont.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (japaneseBracket_pos x).le _))]
        have hle : japaneseBracket x ^ (-(N : ℝ)) ≤ japaneseBracket x ^ (-(N1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x)
            (by have : (N1 : ℝ) ≤ N := Nat.cast_le.mpr (le_max_left N1 N2); linarith)
        exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (abs_nonneg _) _)
      have hint2 : Integrable
          (fun x : ℝ ↦ japaneseBracket x ^ lam * japaneseBracket x ^ (-(N : ℝ))) volume := by
        have h_est :
            Integrable (fun x : ℝ ↦ if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-2 : ℝ)) volume := by
          have hcomp := integrableOn_abs_rpow_compl_Icc (β := -2) (by norm_num)
          rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
          refine IntegrableOn.union ?_ ?_
          · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).congr_fun
              (fun x hx ↦ ?_) measurableSet_Icc
            have hx1 : |x| ≤ 1 := abs_le.mpr hx
            simp [hx1]
          · refine hcomp.congr_fun (fun x hx ↦ ?_) measurableSet_Icc.compl
            have hx1 : ¬ (|x| ≤ 1) := fun hle ↦ hx (abs_le.mp hle)
            simp [hx1]
        refine h_est.mono' (hbr_pow_cont.mul hbr_negN_cont).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        have hnonneg : 0 ≤ japaneseBracket x ^ lam * japaneseBracket x ^ (-(N : ℝ)) :=
          mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _)
            (Real.rpow_nonneg (japaneseBracket_pos x).le _)
        rw [Real.norm_of_nonneg hnonneg, ← Real.rpow_add (japaneseBracket_pos x),
          ← sub_eq_add_neg]
        split_ifs with hx1
        · exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x)
            (by have : (N2 : ℝ) ≤ N := Nat.cast_le.mpr (le_max_right N1 N2); linarith)
        · push Not at hx1
          have hx_pos : 0 < |x| := lt_trans zero_lt_one hx1
          have hbr_ge : |x| ≤ japaneseBracket x := by
            simpa [Real.norm_eq_abs] using norm_le_japaneseBracket x
          have hN_le : (N2 : ℝ) ≤ N := Nat.cast_le.mpr (le_max_right N1 N2)
          calc
            japaneseBracket x ^ (lam - (N : ℝ)) ≤ |x| ^ (lam - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hx_pos hbr_ge (by linarith)
            _ ≤ |x| ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      refine (hint1.add hint2).congr (.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      have hnn : 0 ≤ |x| ^ lam + japaneseBracket x ^ lam :=
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (japaneseBracket_pos x).le _)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn, add_mul]
    refine (integrable_schwartz_mul_of_isPolyLocInt hpoly φ).norm.congr (.of_forall fun x ↦ ?_)
    dsimp only [bound]
    have hnn : 0 ≤ |x| ^ lam + japaneseBracket x ^ lam :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (japaneseBracket_pos x).le _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcont : Continuous fun x : ℝ ↦ xPlusIEps (lam : ℂ) ε x * φ x := by
      refine Continuous.mul ?_ φ.continuous
      have heq_f : xPlusIEps (lam : ℂ) ε =
          fun x : ℝ ↦
            (((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ ((lam : ℂ) / 2)) *
              Complex.exp (Complex.I * (lam : ℂ) *
                (Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I) : ℂ)) :=
        funext fun x ↦ xPlusIEps_eq_polar (lam : ℂ) hε x
      rw [heq_f]
      refine Continuous.mul ?_ ?_
      · have heq_r : (fun x : ℝ ↦ (((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ^ ((lam : ℂ) / 2))) =
            fun x : ℝ ↦ ((((x ^ 2 + ε ^ 2) ^ (lam / 2) : ℝ) : ℂ)) := by
          ext x
          rw [Complex.ofReal_cpow (by positivity) (lam / 2)]
          push_cast; rfl
        rw [heq_r]
        exact Complex.continuous_ofReal.comp
          (((continuous_pow 2).add continuous_const).rpow_const fun x : ℝ ↦
            Or.inl (by dsimp; positivity))
      · refine Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
        rw [continuous_iff_continuousAt]
        intro x
        exact (Complex.continuousAt_arg (Or.inr (by simp [hε.ne']))).comp
          (Complex.continuous_ofReal.add continuous_const).continuousAt
    exact hcont.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hae0 : ∀ᵐ x : ℝ, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hae0] with x hx0
    have hnorm_pow : ‖xPlusIEps (lam : ℂ) ε x‖ = (x ^ 2 + ε ^ 2) ^ (lam / 2) := by
      rw [xPlusIEps_eq_polar (lam : ℂ) hε.1 x, norm_mul, Complex.norm_exp]
      have him0 : (Complex.I * (lam : ℂ) *
          (Complex.arg ((x : ℂ) + (ε : ℂ) * Complex.I) : ℂ)).re = 0 := by
        simp [mul_comm]
      rw [him0, Real.exp_zero, mul_one]
      have hpos_sum : 0 ≤ x ^ 2 + ε ^ 2 := by positivity
      have hdiv_eq : ((lam : ℂ) / 2) = ((lam / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv_eq, ← Complex.ofReal_cpow hpos_sum (lam / 2), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos_sum _)]
    rw [norm_mul, hnorm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hlam0 : lam ≤ 0
    · have h1 : (x ^ 2 + ε ^ 2) ^ (lam / 2) ≤ |x| ^ lam := by
        have hsq : x ^ 2 = |x| ^ (2 : ℝ) := by
          rw [← sq_abs, ← Real.rpow_natCast]; norm_num
        calc
          (x ^ 2 + ε ^ 2) ^ (lam / 2) ≤ (x ^ 2) ^ (lam / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero hx0) (by nlinarith [sq_nonneg ε])
              (by linarith)
          _ = (|x| ^ (2 : ℝ)) ^ (lam / 2) := by rw [hsq]
          _ = |x| ^ lam := by rw [← Real.rpow_mul (abs_nonneg x)]; ring_nf
      linarith [Real.rpow_nonneg (japaneseBracket_pos x).le lam]
    · push Not at hlam0
      have h1 : (x ^ 2 + ε ^ 2) ^ (lam / 2) ≤ japaneseBracket x ^ lam := by
        rw [japaneseBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        have hexp : 1 / 2 * lam = lam / 2 := by ring
        rw [hexp, Real.norm_eq_abs, sq_abs]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith [hε.1, hε.2]) (by linarith)
      linarith [Real.rpow_nonneg (abs_nonneg x) lam]
  · have hae0 : ∀ᵐ x : ℝ, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hae0] with x hx0
    exact (tendsto_xPlusIEps_pointwise lam hx0).mul tendsto_const_nhds

/-- Euler-Beta integral on `(0, ∞)`:
`\int_0^\infty \frac{v^{a - 1}}{v + 1} dv = \frac{\pi}{\sin(\pi a)}` for `0 < a < 1`. -/
theorem integral_Ioi_rpow_div_one_add {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ v : ℝ in Set.Ioi 0, v ^ (a - 1) / (v + 1)) = Real.pi / Real.sin (Real.pi * a) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha0
  have h1aC : 0 < ((1 - a : ℝ) : ℂ).re := by simp; linarith
  have hbeta : Complex.betaIntegral (a : ℂ) ((1 - a : ℝ) : ℂ) =
      ((Real.pi / Real.sin (Real.pi * a) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ haC h1aC]
    have hsum : (a : ℂ) + ((1 - a : ℝ) : ℂ) = 1 := by push_cast; ring
    have hsub : ((1 - a : ℝ) : ℂ) = 1 - (a : ℂ) := by push_cast; ring
    rw [hsum, Complex.Gamma_one, div_one, hsub, Complex.Gamma_mul_Gamma_one_sub]
    push_cast; rfl
  let g : ℝ → ℝ := fun v ↦ v / (v + 1)
  have hg_deriv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (((v + 1) ^ 2)⁻¹) (Set.Ioi 0) v := by
    intro v hv
    have hv1 : v + 1 ≠ 0 := by linarith [show (0 : ℝ) < v from hv]
    have hd : HasDerivAt g (((v + 1) ^ 2)⁻¹) v := by
      have h1 := (hasDerivAt_id v).div ((hasDerivAt_id v).add_const 1) hv1
      refine h1.congr_deriv ?_
      simp
    exact hd.hasDerivWithinAt
  have hg_bij : Set.BijOn g (Set.Ioi (0 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    refine ⟨fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ h ↦ ?_, fun t ht ↦ ?_⟩
    · have hv' : 0 < v := hv
      exact ⟨div_pos hv' (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · dsimp [g] at h
      have hv₁' : 0 < v₁ := hv₁
      have hv₂' : 0 < v₂ := hv₂
      rw [div_eq_div_iff (by linarith) (by linarith)] at h
      linarith
    · refine ⟨t / (1 - t), div_pos ht.1 (by linarith [ht.2]), ?_⟩
      dsimp [g]
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      rw [div_add_one ht1, div_div_div_cancel_right₀ ht1]
      ring
  let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ (((1 - a : ℝ) : ℂ) - 1)
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hg_deriv hg_bij.injOn F
  rw [hg_bij.image_eq] at himg
  have hF_Ioo : (∫ t : ℝ in Set.Ioo 0 1, F t) = Complex.betaIntegral (a : ℂ) ((1 - a : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  have hF_Ioi : (∫ v : ℝ in Set.Ioi 0, |((v + 1) ^ 2)⁻¹| • F (g v)) =
      ∫ v : ℝ in Set.Ioi 0, (((v ^ (a - 1) / (v + 1) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv' : 0 < v := hv
    have hv1 : 0 < v + 1 := by linarith
    have hg_pos : 0 < g v := div_pos hv' hv1
    have h1g : 1 - g v = (v + 1)⁻¹ := by
      dsimp [g]; field_simp; ring
    have h1g_pos : 0 < 1 - g v := by rw [h1g]; exact inv_pos.mpr hv1
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv1)), Complex.real_smul]
    dsimp [F]
    have hsub1 : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
    have hsub2 : (((1 - a : ℝ) : ℂ) - 1) = ((-a : ℝ) : ℂ) := by push_cast; ring
    have hc1 : ((1 : ℂ) - (g v : ℂ)) = (((1 - g v : ℝ) : ℂ)) := by push_cast; ring
    rw [hsub1, hsub2, hc1, ← Complex.ofReal_cpow hg_pos.le (a - 1),
      ← Complex.ofReal_cpow h1g_pos.le (-a), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [h1g, Real.div_rpow hv'.le hv1.le, Real.inv_rpow hv1.le, Real.rpow_neg hv1.le, inv_inv]
    have hpow_cancel : (v + 1) ^ (a - 1) * ((v + 1) ^ 2) = (v + 1) ^ a * (v + 1) := by
      have h2 : (v + 1) ^ 2 = (v + 1) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      have h1 : (v + 1) ^ a * (v + 1) = (v + 1) ^ (a + 1) := by
        rw [Real.rpow_add hv1, Real.rpow_one]
      rw [h2, h1, ← Real.rpow_add hv1]
      congr 1; ring
    calc
      (((v + 1) ^ 2)⁻¹ * (v ^ (a - 1) / (v + 1) ^ (a - 1) * (v + 1) ^ a))
          = v ^ (a - 1) * (v + 1) ^ a / ((v + 1) ^ (a - 1) * (v + 1) ^ 2) := by
              symm; rw [div_eq_mul_inv, mul_inv]; ring
      _ = v ^ (a - 1) * (v + 1) ^ a / ((v + 1) ^ a * (v + 1)) := by rw [hpow_cancel]
      _ = v ^ (a - 1) / (v + 1) := by
            have hne : (v + 1) ^ a ≠ 0 := (Real.rpow_pos_of_pos hv1 a).ne'
            field_simp
  rw [← Complex.ofReal_inj, ← hbeta, ← hF_Ioo, himg, hF_Ioi]
  exact (integral_ofReal (μ := volume.restrict (Set.Ioi 0))).symm

/-- Fourier-space `L^2`-weight characterization of `u ∈ H^s(E)` on `𝓢'(E, ℂ)`. -/
theorem memSobolev_two_iff_exists_fourier_rep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {u : 𝓢'(E, ℂ)} :
    u.MemSobolev s 2 ↔
      ∃ g : E → ℂ,
        (∀ K : Set E, IsCompact K → MemLp g 2 (volume.restrict K)) ∧
        (∀ φ : 𝓢(E, ℂ), (𝓕 u) φ = ∫ ξ : E, φ ξ • g ξ) ∧
        MemLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ) 2 volume := by
  have hw₁ : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hw₂ : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  constructor
  · rintro ⟨G, hG⟩
    let g : E → ℂ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) • (G : E → ℂ) ξ
    have hmul_wt : ∀ ξ : E,
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ = (G : E → ℂ) ξ := fun ξ ↦ by
      dsimp only [g, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
        show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
    refine ⟨g, fun K hK ↦ ?_, fun φ ↦ ?_, ?_⟩
    · have hcont : Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
          Or.inl (by dsimp; positivity)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      have hG_K : MemLp (G : E → ℂ) 2 (volume.restrict K) := (Lp.memLp G).restrict K
      refine (hG_K.norm.const_mul (max M 0)).mono'
        (hcont.aestronglyMeasurable.smul hG_K.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' hK.measurableSet]
      refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
      dsimp only [g]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_left _ _)) (norm_nonneg _)
    · have hinv : 𝓕 u = TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (G : 𝓢'(E, ℂ)) := by
        rw [← hG, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hw₁ hw₂]
        have h1 : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
            (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
          ext ξ
          simp only [Pi.mul_apply]
          norm_cast
          rw [← Real.rpow_add (by positivity), show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
        rw [h1]
        simp
      rw [hinv, TemperedDistribution.smulLeftCLM_apply_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply hw₂ φ ξ]
      simp only [g, smul_eq_mul, Complex.real_smul]
      ring
    · simpa [hmul_wt] using Lp.memLp G
  · rintro ⟨g, _, hg_rep, hg_L2⟩
    refine ⟨hg_L2.toLp (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) • g ξ), ?_⟩
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, hg_rep,
      MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg_L2.coeFn_toLp] with ξ hξ
    rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hw₁ φ ξ]
    simp only [smul_eq_mul, Complex.real_smul]
    ring

end Pseudofunctions1D

end Papers.arxiv_2302_13772
