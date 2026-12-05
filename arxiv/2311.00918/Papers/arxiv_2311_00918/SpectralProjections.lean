module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.Estimates
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Spectral Projections, Riesz Contours, Kernel Decay, and Translation Conjugation

This module develops spectral localization, gap constancy, positive scalar invariance, the
Riesz rectangular contour representation, quantitative exponential kernel decay (`\label{lem:1a}`),
local perturbation estimates for spectral projections (`\label{lem:1b}`), and lattice translation
conjugation invariance on $\ell^2(\mathbb{Z}^2, \mathbb{C}^d)$ under standard Lean axioms.

## Main declarations

- `spectrum_complex_eq_ofReal_of_isSelfAdjoint`, `spectrum_real_subset_Icc_norm`,
  `spectralProj_eq_zero_of_le_neg_norm`, `spectralProj_eq_one_of_norm_lt`: real spectrum
  localization and trivial-regime formulas for $P_\lambda(H)$.
- `spectralProj_eq_of_isSpectralGap`, `bulkConductance_eq_of_isSpectralGap`,
  `spectralProj_smul_pos`, `bulkConductance_smul_pos`: constancy of $P_\lambda(H)$ and
  $\sigma(H, \lambda)$ across a spectral gap and under positive rescaling.
- `rieszRectIntegral`, `spectralProj_eq_rieszRectIntegral`, `infDist_spectrum_ge_of_rieszRect`:
  Riesz rectangular contour integral representation of $P_\lambda(H)$ and spectral-distance lower
  bound along the contour boundary (`\label{fig:3}`, `\label{eq-1k}`).
- `norm_opBlock_spectralProj_le_of_assumption4`, `exists_const_norm_opBlock_spectralProj_le`:
  exponential off-diagonal decay of $P_\lambda(H)(\mathbf{x}, \mathbf{y})$ (`\label{lem:1a}`).
- `norm_opBlock_spectralProj_sub_le_of_assumption4`,
  `exists_const_norm_opBlock_spectralProj_sub_le`: local stability of
  $(P_\lambda(H_1) - P_\lambda(H_2))(\mathbf{x}, \mathbf{y})$ under local agreement of $H_1, H_2$
  (`\label{lem:1b}`, `\label{eq-1n}`).
- `opBlock_conj_translateOp`, `conj_translateOp_switchOp₁`, `conj_translateOp_switchOp₂`,
  `spectralProj_conj_translateOp`, `isSelfAdjoint_conj_translateOp`,
  `isShortRange_conj_translateOp`, `spectrum_real_conj_translateOp`,
  `assumption4_conj_translateOp`: lattice translation conjugation identities and invariance of
  Assumption 4 (`main2.tex:661-671`).

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`):
- Section 1.2: gap constancy of $P_\lambda(H)$ and $\sigma(H, \lambda)$.
- Section 3.2 (`\label{lem:1a}`, `\label{eq-1i}`, `\label{fig:3}`, `\label{eq-1k}`,
  `\label{lem:1b}`, `\label{eq-1n}`): `rieszRectIntegral`, `spectralProj_eq_rieszRectIntegral`,
  `norm_opBlock_spectralProj_le_of_assumption4`,
  `norm_opBlock_spectralProj_sub_le_of_assumption4`.
- Section 3.4 (`main2.tex:661-671`): translation conjugation invariance of switch operators,
  spectral projections, and Assumption 3 (`Assumption4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace lp

/-! ### 1. Spectrum Localization, Gap Constancy, and Positive Scaling -/

theorem spectrum_complex_eq_ofReal_of_isSelfAdjoint {d : ℕ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hH : IsSelfAdjoint H) :
    spectrum ℂ H = Complex.ofReal '' spectrum ℝ H :=
  (hH.spectrumRestricts.algebraMap_image).symm

theorem spectrum_real_subset_Icc_norm {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) :
    spectrum ℝ H ⊆ Set.Icc (-‖H‖) ‖H‖ :=
  (hH.norm_le_iff_spectrum_subset_Icc (norm_nonneg H)).1 le_rfl

theorem spectralProj_eq_zero_of_le_neg_norm {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {lam : ℝ} (hlam : lam ≤ -‖H‖) :
    spectralProj H lam = 0 := by
  rw [spectralProj_def]
  have hcongr : cfc ((Set.Iio lam).indicator (1 : ℝ → ℝ)) H = cfc (fun _ : ℝ ↦ (0 : ℝ)) H := by
    refine cfc_congr fun r hr ↦ ?_
    have hr_ge : -‖H‖ ≤ r := (spectrum_real_subset_Icc_norm hH hr).1
    have hnot : r ∉ Set.Iio lam := not_lt.2 (hlam.trans hr_ge)
    simp [Set.indicator_of_notMem hnot]
  rw [hcongr, cfc_const_zero ℝ H]

theorem spectralProj_eq_one_of_norm_lt {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {lam : ℝ} (hlam : ‖H‖ < lam) :
    spectralProj H lam = 1 := by
  rw [spectralProj_def]
  have hcongr : cfc ((Set.Iio lam).indicator (1 : ℝ → ℝ)) H = cfc (fun _ : ℝ ↦ (1 : ℝ)) H := by
    refine cfc_congr fun r hr ↦ ?_
    have hr_le : r ≤ ‖H‖ := (spectrum_real_subset_Icc_norm hH hr).2
    have hmem : r ∈ Set.Iio lam := lt_of_le_of_lt hr_le hlam
    simp [Set.indicator_of_mem hmem]
  rw [hcongr, cfc_const_one ℝ H hH]

private lemma continuousOn_indicator_Iio {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    {b : ℝ} (hb : b ∉ spectrum ℝ H) :
    ContinuousOn ((Set.Iio b).indicator (1 : ℝ → ℝ)) (spectrum ℝ H) := by
  rw [← Set.piecewise_eq_indicator]
  refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
  have hxb : x ∈ frontier (Set.Iio b) := hx.2
  rw [frontier_Iio, Set.mem_singleton_iff] at hxb
  exact False.elim (hb (hxb ▸ hx.1))

theorem spectralProj_eq_of_isSpectralGap {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {G : Set ℝ} (hG : IsSpectralGap H G)
    {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ G) (h₂ : lam₂ ∈ G) :
    spectralProj H lam₁ = spectralProj H lam₂ := by
  obtain ⟨_, hord, hdisj⟩ := isSpectralGap_iff.1 hG
  have hcont₁ : ContinuousOn ((Set.Iio lam₁).indicator (1 : ℝ → ℝ)) (spectrum ℝ H) :=
    continuousOn_indicator_Iio (Set.disjoint_left.1 hdisj h₁)
  have hcont₂ : ContinuousOn ((Set.Iio lam₂).indicator (1 : ℝ → ℝ)) (spectrum ℝ H) :=
    continuousOn_indicator_Iio (Set.disjoint_left.1 hdisj h₂)
  rw [spectralProj_def, spectralProj_def, cfc_apply _ H hH hcont₁, cfc_apply _ H hH hcont₂]
  congr 1
  ext ⟨r, hr⟩
  have hrG : r ∉ G := Set.disjoint_right.1 hdisj hr
  rcases le_total lam₁ lam₂ with hle | hle
  · by_cases hlt1 : r < lam₁
    · have hlt2 : r < lam₂ := lt_of_lt_of_le hlt1 hle
      simp [Set.indicator_of_mem, hlt1, hlt2]
    · have hnot2 : ¬ r < lam₂ := fun hlt2 ↦ hrG (hord.out h₁ h₂ ⟨not_lt.1 hlt1, hlt2.le⟩)
      simp [Set.indicator_of_notMem, hlt1, hnot2]
  · by_cases hlt2 : r < lam₂
    · have hlt1 : r < lam₁ := lt_of_lt_of_le hlt2 hle
      simp [Set.indicator_of_mem, hlt1, hlt2]
    · have hnot1 : ¬ r < lam₁ := fun hlt1 ↦ hrG (hord.out h₂ h₁ ⟨not_lt.1 hlt2, hlt1.le⟩)
      simp [Set.indicator_of_notMem, hnot1, hlt2]

theorem bulkConductance_eq_of_isSpectralGap {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {G : Set ℝ} (hG : IsSpectralGap H G)
    {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ G) (h₂ : lam₂ ∈ G) :
    bulkConductance H lam₁ = bulkConductance H lam₂ := by
  simp only [bulkConductance_def, bulkConductanceOp_def,
    spectralProj_eq_of_isSpectralGap hH hG h₁ h₂]

theorem spectralProj_smul_pos {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {c : ℝ} (hc : 0 < c) :
    spectralProj ((c : ℂ) • H) 0 = spectralProj H 0 := by
  rcases subsingleton_or_nontrivial (LatticeL2 d) with hsub | hnontriv
  · exact Subsingleton.elim _ _
  have hreal_smul : (c : ℂ) • H = c • H := Complex.coe_smul c H
  have hspec_eq : spectrum ℝ (c • H) = (c * ·) '' spectrum ℝ H := by
    let u : ℝˣ := Units.mk0 c hc.ne'
    have hu : c • H = u • H := (Units.smul_def u H).symm
    rw [hu, spectrum.unit_smul_eq_smul H u]
    ext r
    simp only [Set.mem_smul_set, Units.smul_def, smul_eq_mul, Set.mem_image, u, Units.val_mk0]
  let f : ℝ → ℝ := (Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hf_mul (x : ℝ) : f (c * x) = f x := by
    have hiff : c * x < 0 ↔ x < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    by_cases hx : x < 0
    · simp [f, Set.indicator_of_mem, hx, hiff.2 hx]
    · simp [f, Set.indicator_of_notMem, hx, mt hiff.1 hx]
  have hcont_iff :
      ContinuousOn f (spectrum ℝ (c • H)) ↔ ContinuousOn f (spectrum ℝ H) := by
    rw [hspec_eq]
    constructor
    · intro h
      have hcomp : ContinuousOn (fun x : ℝ ↦ f (c * x)) (spectrum ℝ H) :=
        h.comp (continuous_const.mul continuous_id).continuousOn (Set.mapsTo_image _ _)
      exact hcomp.congr fun x _ ↦ (hf_mul x).symm
    · intro h
      have hcomp : ContinuousOn (fun x : ℝ ↦ f (c⁻¹ * x)) ((c * ·) '' spectrum ℝ H) := by
        refine h.comp (continuous_const.mul continuous_id).continuousOn ?_
        rintro _ ⟨x, hx, rfl⟩
        simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using hx
      refine hcomp.congr fun y hy ↦ ?_
      rcases hy with ⟨x, _, rfl⟩
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, hf_mul]
  rw [spectralProj_def, spectralProj_def, hreal_smul]
  by_cases hcont : ContinuousOn f (spectrum ℝ H)
  · have hcont' : ContinuousOn f ((c * ·) '' spectrum ℝ H) := by
      rw [← hspec_eq]; exact hcont_iff.2 hcont
    rw [← cfc_comp_const_mul c f H hcont' hH]
    exact cfc_congr fun x _ ↦ hf_mul x
  · have hcont' : ¬ ContinuousOn f (spectrum ℝ (c • H)) := mt hcont_iff.1 hcont
    rw [cfc_apply_of_not_continuousOn (c • H) hcont', cfc_apply_of_not_continuousOn H hcont]

theorem bulkConductance_smul_pos {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {c : ℝ} (hc : 0 < c) :
    bulkConductance ((c : ℂ) • H) 0 = bulkConductance H 0 := by
  simp only [bulkConductance_def, bulkConductanceOp_def, spectralProj_smul_pos hH hc]

/-! ### 2. Riesz Rectangular Contour Representation (`\label{fig:3}`, `\label{eq-1k}`) -/

/-- The Riesz rectangular contour integral
`-(2πi)⁻¹ ∮_{[a,b] × [-ε,ε]} (H - z)⁻¹ dz`, oriented counterclockwise around `[a, b] × [-ε, ε]`.
-/
def rieszRectIntegral {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (a b ε : ℝ) :
    LatticeL2 d →L[ℂ] LatticeL2 d :=
  (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
    ((∫ u : ℝ in a..b, Ring.inverse (H - ((u : ℂ) - (ε : ℂ) * Complex.I) • 1)) -
      (∫ u : ℝ in a..b, Ring.inverse (H - ((u : ℂ) + (ε : ℂ) * Complex.I) • 1)) +
      Complex.I • (∫ y : ℝ in (-ε)..ε,
        Ring.inverse (H - ((b : ℂ) + (y : ℂ) * Complex.I) • 1)) -
      Complex.I • (∫ y : ℝ in (-ε)..ε,
        Ring.inverse (H - ((a : ℂ) + (y : ℂ) * Complex.I) • 1)))

theorem rieszRectIntegral_def {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d) (a b ε : ℝ) :
    rieszRectIntegral H a b ε =
      (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        ((∫ u : ℝ in a..b, Ring.inverse (H - ((u : ℂ) - (ε : ℂ) * Complex.I) • 1)) -
          (∫ u : ℝ in a..b, Ring.inverse (H - ((u : ℂ) + (ε : ℂ) * Complex.I) • 1)) +
          Complex.I • (∫ y : ℝ in (-ε)..ε,
            Ring.inverse (H - ((b : ℂ) + (y : ℂ) * Complex.I) • 1)) -
          Complex.I • (∫ y : ℝ in (-ε)..ε,
            Ring.inverse (H - ((a : ℂ) + (y : ℂ) * Complex.I) • 1))) := by rfl

private def OnRieszRect (a b δ : ℝ) (z : ℂ) : Prop :=
  (∃ u : ℝ, z = (u : ℂ) - (δ : ℂ) * Complex.I ∨ z = (u : ℂ) + (δ : ℂ) * Complex.I) ∨
    (∃ y : ℝ, z = (a : ℂ) + (y : ℂ) * Complex.I ∨ z = (b : ℂ) + (y : ℂ) * Complex.I)

private lemma intervalIntegral_inv_add_mul_I (p q r : ℝ) (hr : r ≠ 0) :
    (∫ t : ℝ in p..q, ((r : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
      ((Real.arctan (q / r) - Real.arctan (p / r) : ℝ) : ℂ) -
        Complex.I * (((Real.log (r ^ 2 + q ^ 2) - Real.log (r ^ 2 + p ^ 2)) / 2 : ℝ) : ℂ) := by
  have hpos (t : ℝ) : 0 < r ^ 2 + t ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg t)
  have heq (t : ℝ) : ((r : ℂ) + (t : ℂ) * Complex.I)⁻¹ =
      ((r / (r ^ 2 + t ^ 2) : ℝ) : ℂ) - Complex.I * ((t / (r ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    have h2 : ((r : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hpos t).ne'
    apply inv_eq_of_mul_eq_one_right
    push_cast
    field_simp [h2]
    rw [show ((r : ℂ) + t * Complex.I) * (r - t * Complex.I) =
      r ^ 2 - t ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
    ring
  have hc1 : Continuous fun t : ℝ ↦ ((r / (r ^ 2 + t ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun t ↦ (hpos t).ne')
  have hc2 : Continuous fun t : ℝ ↦ Complex.I * ((t / (r ^ 2 + t ^ 2) : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_const.add (continuous_pow 2)) fun t ↦ (hpos t).ne'))
  simp_rw [heq]
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable p q) (hc2.intervalIntegrable p q),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_div_sq_add_sq, integral_id_div_sq_add_sq hr]

private lemma intervalIntegral_inv_sub_rect_eq {a b ε x : ℝ} (hε : 0 < ε)
    (hax : a < x) (hxb : x < b) :
    (∫ u : ℝ in a..b, (((x : ℂ) - ((u : ℂ) - (ε : ℂ) * Complex.I))⁻¹)) -
      (∫ u : ℝ in a..b, (((x : ℂ) - ((u : ℂ) + (ε : ℂ) * Complex.I))⁻¹)) +
      Complex.I * (∫ y : ℝ in (-ε)..ε, (((x : ℂ) - ((b : ℂ) + (y : ℂ) * Complex.I))⁻¹)) -
      Complex.I * (∫ y : ℝ in (-ε)..ε, (((x : ℂ) - ((a : ℂ) + (y : ℂ) * Complex.I))⁻¹)) =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
  let p : ℝ := x - a
  let q : ℝ := b - x
  have hp : 0 < p := sub_pos.2 hax
  have hq : 0 < q := sub_pos.2 hxb
  have hhor (s : ℝ) (hs : s ≠ 0) :
      Continuous fun u : ℝ ↦ (((u : ℂ) + (s : ℂ) * Complex.I) - (x : ℂ))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun u h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, Complex.zero_im] at him
      exact hs him
  have hbot_top : (∫ u : ℝ in a..b, (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
      (∫ u : ℝ in a..b, (((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
      2 * Complex.I * ((Real.arctan (q / ε) + Real.arctan (p / ε) : ℝ) : ℂ) := by
    have hbot : Continuous fun u : ℝ ↦ (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹ := by
      convert hhor (-ε) (neg_ne_zero.2 hε.ne') using 2
      push_cast; ring
    rw [← intervalIntegral.integral_sub (hbot.intervalIntegrable a b)
      ((hhor ε hε.ne').intervalIntegrable a b)]
    have heq (u : ℝ) : (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹ -
        (((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹ =
        (2 * Complex.I) * ((ε / (ε ^ 2 + (u - x) ^ 2) : ℝ) : ℂ) := by
      have hne1 : ((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ) ≠ 0 := fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_sub, sub_zero, Complex.zero_im] at him
        exact hε.ne' (neg_eq_zero.1 him)
      have hne2 : ((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ) ≠ 0 := fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, Complex.zero_im] at him
        exact hε.ne' him
      have hden : ((ε ^ 2 + (u - x) ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε.ne') (sq_nonneg _)).ne'
      rw [inv_sub_inv hne1 hne2]; push_cast
      rw [show ((u : ℂ) - ε * Complex.I - x) * ((u : ℂ) + ε * Complex.I - x) =
          (ε : ℂ) ^ 2 + ((u : ℂ) - x) ^ 2 by
        rw [show ((u : ℂ) - ε * Complex.I - x) * ((u : ℂ) + ε * Complex.I - x) =
          ((u : ℂ) - x) ^ 2 - (ε : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]; ring]
      field_simp [hden]; ring
    simp_rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ ε / (ε ^ 2 + t ^ 2)) x,
      integral_div_sq_add_sq]
    rw [show a - x = -p by dsimp [p]; ring, show b - x = q from rfl, neg_div, Real.arctan_neg,
      sub_neg_eq_add]
  have hright : (∫ y : ℝ in (-ε)..ε, (((b : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
      ((2 * Real.arctan (ε / q) : ℝ) : ℂ) := by
    simp_rw [show ∀ y : ℝ, (((b : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹ =
      ((q : ℂ) + (y : ℂ) * Complex.I)⁻¹ from fun y ↦ by dsimp [q]; push_cast; ring_nf,
      intervalIntegral_inv_add_mul_I (-ε) ε q hq.ne', neg_sq, sub_self, zero_div,
      Complex.ofReal_zero, mul_zero, sub_zero, neg_div, Real.arctan_neg, sub_neg_eq_add,
      ← two_mul]
  have hleft : (∫ y : ℝ in (-ε)..ε, (((a : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
      ((-2 * Real.arctan (ε / p) : ℝ) : ℂ) := by
    simp_rw [show ∀ y : ℝ, (((a : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹ =
        (((-p : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ from
      fun y ↦ by congr 1; dsimp [p]; push_cast; ring,
      intervalIntegral_inv_add_mul_I (-ε) ε (-p) (neg_ne_zero.2 hp.ne'), neg_sq, sub_self,
      zero_div, Complex.ofReal_zero, mul_zero, sub_zero, neg_div, div_neg, neg_neg,
      Real.arctan_neg]
    push_cast; ring
  have hpi {c : ℝ} (hc : 0 < c) : Real.arctan (c / ε) + Real.arctan (ε / c) = Real.pi / 2 := by
    rw [show ε / c = (c / ε)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (div_pos hc hε)]
    ring
  have hpos :
      (∫ u : ℝ in a..b, (((u : ℂ) - (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
        (∫ u : ℝ in a..b, (((u : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ))⁻¹) +
        Complex.I * (∫ y : ℝ in (-ε)..ε, (((b : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) -
        Complex.I * (∫ y : ℝ in (-ε)..ε, (((a : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ))⁻¹) =
        2 * (Real.pi : ℂ) * Complex.I := by
    rw [hbot_top, hright, hleft]
    calc _ = 2 * Complex.I * (((Real.arctan (p / ε) + Real.arctan (ε / p) : ℝ) : ℂ) +
            ((Real.arctan (q / ε) + Real.arctan (ε / q) : ℝ) : ℂ)) := by push_cast; ring
      _ = 2 * (Real.pi : ℂ) * Complex.I := by rw [hpi hp, hpi hq]; push_cast; ring
  have hflip (γ : ℝ → ℂ) (s t : ℝ) : (∫ u : ℝ in s..t, ((x : ℂ) - γ u)⁻¹) =
      -(∫ u : ℝ in s..t, (γ u - (x : ℂ))⁻¹) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext u; rw [← neg_sub (γ u) _, inv_neg]
  rw [hflip _ a b, hflip _ a b, hflip _ (-ε) ε, hflip _ (-ε) ε]
  linear_combination -hpos

private lemma ringInverse_sub_smul_eq_cfc {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : z ∉ spectrum ℂ H) :
    Ring.inverse (H - z • 1) = cfc (fun w : ℂ ↦ (w - z)⁻¹) H := by
  rcases subsingleton_or_nontrivial (LatticeL2 d) with hsub | hnontriv
  · exact Subsingleton.elim _ _
  have hnorm : IsStarNormal H := hH.isStarNormal
  have hunit : IsUnit (H - z • 1) := by
    have h1 : IsUnit (algebraMap ℂ (LatticeL2 d →L[ℂ] LatticeL2 d) z - H) :=
      (spectrum.notMem_iff).1 hz
    rw [Algebra.algebraMap_eq_smul_one] at h1
    rw [show H - z • 1 = -(z • 1 - H) from (neg_sub (z • 1) H).symm]
    exact h1.neg
  let f : ℂ → ℂ := fun w ↦ (w - z)⁻¹
  have hcont : ContinuousOn f (spectrum ℂ H) :=
    continuousOn_id.sub continuousOn_const |>.inv₀ fun w hw h0 ↦
      hz (by rwa [← sub_eq_zero.1 (show w - z = 0 from h0)])
  have hcont_lin : ContinuousOn (fun w : ℂ ↦ w - z) (spectrum ℂ H) :=
    continuousOn_id.sub continuousOn_const
  have hmul1 : cfc (fun w : ℂ ↦ w - z) H * cfc f H = 1 := by
    rw [← cfc_mul _ _ H hcont_lin hcont, ← cfc_const_one ℂ H]
    refine cfc_congr fun w hw ↦ ?_
    exact mul_inv_cancel₀ fun h ↦ hz (by rw [← sub_eq_zero.1 h]; exact hw)
  have hcfc_lin : cfc (fun w : ℂ ↦ w - z) H = H - z • 1 := by
    rw [show (fun w : ℂ ↦ w - z) = fun x : ℂ ↦ id x - z from rfl]
    rw [cfc_sub id (fun _ ↦ z) H continuousOn_id continuousOn_const, cfc_id ℂ H, cfc_const z H,
      Algebra.algebraMap_eq_smul_one]
  rw [hcfc_lin] at hmul1
  obtain ⟨u, hu⟩ := hunit
  rw [← hu, Ring.inverse_unit]
  calc (↑u⁻¹ : LatticeL2 d →L[ℂ] LatticeL2 d)
      = ↑u⁻¹ * ((H - z • 1) * cfc f H) := by rw [hmul1, mul_one]
    _ = (↑u⁻¹ * ↑u) * cfc f H := by rw [hu, mul_assoc]
    _ = cfc f H := by rw [Units.inv_mul, one_mul]

private lemma continuous_ringInverse_sub_smul {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d)
    {γ : ℝ → ℂ} (hγc : Continuous γ) (hγ_not : ∀ t : ℝ, γ t ∉ spectrum ℂ H) :
    Continuous fun t : ℝ ↦ Ring.inverse (H - γ t • 1) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : IsUnit (algebraMap ℂ (LatticeL2 d →L[ℂ] LatticeL2 d) (γ t) - H) :=
    (spectrum.notMem_iff).1 (hγ_not t)
  rw [Algebra.algebraMap_eq_smul_one] at h1
  have hunit : IsUnit (H - γ t • 1) := by
    rw [show H - γ t • 1 = -(γ t • 1 - H) from (neg_sub (γ t • 1) H).symm]
    exact h1.neg
  obtain ⟨u, hu⟩ := hunit
  have hca : ContinuousAt (fun s : ℝ ↦ H - γ s • (1 : LatticeL2 d →L[ℂ] LatticeL2 d)) t :=
    (continuous_const.sub (hγc.smul continuous_const)).continuousAt
  exact (hu ▸ NormedRing.inverse_continuousAt u).tendsto.comp hca.tendsto

theorem spectralProj_eq_rieszRectIntegral {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d}
    (hH : IsSelfAdjoint H) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (hleft : spectrum ℝ H ⊆ Set.Ioi a) (hb : b ∉ spectrum ℝ H) :
    spectralProj H b = rieszRectIntegral H a b ε := by
  have hnorm : IsStarNormal H := hH.isStarNormal
  let L : C(spectrum ℂ H, ℂ) →L[ℂ] (LatticeL2 d →L[ℂ] LatticeL2 d) := cfcL hnorm
  have hnot_im (s : ℝ) (hs : s ≠ 0) (u : ℝ) :
      (u : ℂ) + (s : ℂ) * Complex.I ∉ spectrum ℂ H := by
    rw [spectrum_complex_eq_ofReal_of_isSelfAdjoint hH]
    rintro ⟨r, _, hr⟩
    have him := congrArg Complex.im hr
    simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at him
    exact hs him.symm
  have hb_not (u : ℝ) : (u : ℂ) - (ε : ℂ) * Complex.I ∉ spectrum ℂ H := by
    simpa [sub_eq_add_neg, neg_mul] using hnot_im (-ε) (neg_ne_zero.2 hε.ne') u
  have ht_not (u : ℝ) : (u : ℂ) + (ε : ℂ) * Complex.I ∉ spectrum ℂ H := hnot_im ε hε.ne' u
  have hr_not (y : ℝ) : (b : ℂ) + (y : ℂ) * Complex.I ∉ spectrum ℂ H := by
    rw [spectrum_complex_eq_ofReal_of_isSelfAdjoint hH]
    rintro ⟨r, hr, hre⟩
    have h1 := congrArg Complex.re hre
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h1
    exact hb (h1 ▸ hr)
  have hl_not (y : ℝ) : (a : ℂ) + (y : ℂ) * Complex.I ∉ spectrum ℂ H := by
    rw [spectrum_complex_eq_ofReal_of_isSelfAdjoint hH]
    rintro ⟨r, hr, hre⟩
    have h1 := congrArg Complex.re hre
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h1
    exact (hleft hr).ne' h1
  let mkSide (γ : ℝ → ℂ) (hγ : ∀ t, γ t ∉ spectrum ℂ H) : ℝ → C(spectrum ℂ H, ℂ) :=
    fun t ↦ ⟨fun w ↦ (w.1 - γ t)⁻¹, (continuous_subtype_val.sub continuous_const).inv₀
      fun w h ↦ hγ t ((by simpa using sub_eq_zero.1 h : w.1 = γ t) ▸ w.2)⟩
  have hside_c (γ : ℝ → ℂ) (hγc : Continuous γ) (hγ : ∀ t, γ t ∉ spectrum ℂ H) :
      Continuous (mkSide γ hγ) := ContinuousMap.continuous_of_continuous_uncurry _ <|
    Continuous.inv₀ ((continuous_subtype_val.comp continuous_snd).sub (hγc.comp continuous_fst))
      fun ⟨t, w⟩ h ↦ hγ t ((by simpa using sub_eq_zero.1 h : w.1 = γ t) ▸ w.2)
  have hL_side (γ : ℝ → ℂ) (hγc : Continuous γ) (hγ : ∀ t, γ t ∉ spectrum ℂ H) (p q : ℝ) :
      L (∫ t in p..q, mkSide γ hγ t) = ∫ t in p..q, Ring.inverse (H - γ t • 1) := by
    rw [← L.intervalIntegral_comp_comm ((hside_c γ hγc hγ).intervalIntegrable p q)]
    congr 1; ext1 t
    have hinv : ContinuousOn (fun w : ℂ ↦ (w - γ t)⁻¹) (spectrum ℂ H) :=
      (continuousOn_id.sub continuousOn_const).inv₀
        fun w hw h0 ↦ hγ t (sub_eq_zero.1 (by simpa using h0) ▸ hw)
    rw [cfcL_apply, show mkSide γ hγ t = ⟨(spectrum ℂ H).domRestrict (fun w ↦ (w - γ t)⁻¹),
        hinv.domRestrict⟩ from ContinuousMap.ext fun _ ↦ rfl,
      ← cfc_apply _ H hnorm hinv, ringInverse_sub_smul_eq_cfc hH (hγ t)]
  let gb := mkSide (fun u : ℝ ↦ (u : ℂ) - (ε : ℂ) * Complex.I) hb_not
  let gt := mkSide (fun u : ℝ ↦ (u : ℂ) + (ε : ℂ) * Complex.I) ht_not
  let gr := mkSide (fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * Complex.I) hr_not
  let gl := mkSide (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * Complex.I) hl_not
  let G : C(spectrum ℂ H, ℂ) := (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
    ((∫ u : ℝ in a..b, gb u) - (∫ u : ℝ in a..b, gt u) +
      Complex.I • (∫ y : ℝ in (-ε)..ε, gr y) - Complex.I • (∫ y : ℝ in (-ε)..ε, gl y))
  let indC : ℂ → ℂ := fun w ↦ (((Set.Iio b).indicator (1 : ℝ → ℝ) w.re : ℝ) : ℂ)
  have hcont_C : ContinuousOn indC (spectrum ℂ H) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (continuousOn_indicator_Iio hb).comp Complex.continuous_re.continuousOn ?_
    intro w hw
    rw [spectrum_complex_eq_ofReal_of_isSelfAdjoint hH] at hw
    rcases hw with ⟨x, hx, rfl⟩
    simpa using hx
  have hG_eq : G = ⟨(spectrum ℂ H).domRestrict indC, hcont_C.domRestrict⟩ := by
    ext w
    have hw_spec : (w : ℂ) ∈ Complex.ofReal '' spectrum ℝ H := by
      rw [← spectrum_complex_eq_ofReal_of_isSelfAdjoint hH]
      exact w.2
    obtain ⟨x, hx, hwx⟩ := hw_spec
    have hev (g : ℝ → C(spectrum ℂ H, ℂ)) {p q : ℝ} (hg : IntervalIntegrable g volume p q) :
        (∫ t in p..q, g t) w = ∫ t in p..q, g t w :=
      ((ContinuousMap.evalCLM ℂ w).intervalIntegral_comp_comm hg).symm
    change (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) * ((∫ u : ℝ in a..b, gb u) w -
      (∫ u : ℝ in a..b, gt u) w + Complex.I * (∫ y : ℝ in (-ε)..ε, gr y) w -
      Complex.I * (∫ y : ℝ in (-ε)..ε, gl y) w) = indC w.1
    rw [hev gb ((hside_c _ (by fun_prop) hb_not).intervalIntegrable a b),
      hev gt ((hside_c _ (by fun_prop) ht_not).intervalIntegrable a b),
      hev gr ((hside_c _ (by fun_prop) hr_not).intervalIntegrable (-ε) ε),
      hev gl ((hside_c _ (by fun_prop) hl_not).intervalIntegrable (-ε) ε)]
    dsimp only [gb, gt, gr, gl, mkSide]
    have hw1 : w.1 = (x : ℂ) := hwx.symm
    simp only [ContinuousMap.coe_mk, indC, hw1, Complex.ofReal_re]
    have hax : a < x := hleft hx
    have hne : x ≠ b := fun h ↦ hb (h ▸ hx)
    rcases lt_or_gt_of_ne hne with hxb | hbx
    · rw [intervalIntegral_inv_sub_rect_eq hε hax hxb, Set.indicator_of_mem hxb, Pi.one_apply,
        Complex.ofReal_one]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp [mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero]
    · let z₀ : ℂ := (a : ℂ) - (ε : ℂ) * Complex.I
      let w₀ : ℂ := (b : ℂ) + (ε : ℂ) * Complex.I
      have hre_le :
          ∀ u ∈ Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im, u.re ≤ b := by
        intro u hu
        have hre := hu.1
        simp only [z₀, w₀, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_re,
          add_zero] at hre
        exact hre.2.trans (max_le hab.le le_rfl)
      have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ((x : ℂ) - z)⁻¹)
          (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := by
        refine ((differentiableOn_const _).sub differentiableOn_id).inv fun u hu h0 ↦ ?_
        have hux : u = (x : ℂ) := (sub_eq_zero.1 h0).symm
        have hle := hre_le u hu
        rw [hux, Complex.ofReal_re] at hle
        linarith
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun z : ℂ ↦ ((x : ℂ) - z)⁻¹) z₀ w₀ hdiff
      simp only [show z₀.re = a by simp [z₀], show z₀.im = -ε by simp [z₀],
        show w₀.re = b by simp [w₀], show w₀.im = ε by simp [w₀],
        smul_eq_mul, Complex.ofReal_neg] at hrect
      rw [show (∫ u : ℝ in a..b, ((x : ℂ) - ((u : ℂ) + -(ε : ℂ) * Complex.I))⁻¹) =
          (∫ u : ℝ in a..b, ((x : ℂ) - ((u : ℂ) - (ε : ℂ) * Complex.I))⁻¹) from by
            congr 1; ext u; congr 1; ring] at hrect
      rw [hrect, mul_zero, Set.indicator_of_notMem (not_lt.2 hbx.le), Complex.ofReal_zero]
  have hproj : spectralProj H b = L G := by
    rw [spectralProj_def]
    exact (cfc_real_eq_complex _ hH).trans
      (by rw [hG_eq, cfcL_apply, ← cfc_apply indC H hnorm hcont_C])
  rw [hproj, rieszRectIntegral_def]
  simp only [G, map_smul, map_sub, map_add]
  rw [hL_side _ (by fun_prop) hb_not, hL_side _ (by fun_prop) ht_not,
    hL_side _ (by fun_prop) hr_not, hL_side _ (by fun_prop) hl_not]

theorem infDist_spectrum_ge_of_rieszRect {d : ℕ} (hd : 0 < d) {ν : ℝ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ a : ℝ} (hH : Assumption4 ν H lam δ)
    (ha : a ≤ -‖H‖ - δ) {z : ℂ}
    (hz : (∃ u : ℝ, z = (u : ℂ) - (δ : ℂ) * Complex.I ∨ z = (u : ℂ) + (δ : ℂ) * Complex.I) ∨
      (∃ y : ℝ, z = (a : ℂ) + (y : ℂ) * Complex.I ∨ z = (lam : ℂ) + (y : ℂ) * Complex.I)) :
    δ ≤ Metric.infDist z (spectrum ℂ H) := by
  have hnontriv : Nontrivial (LatticeL2 d) := by
    refine ⟨⟨lp.single 2 (0 : ℤ × ℤ) (EuclideanSpace.basisFun (Fin d) ℂ ⟨0, hd⟩), 0, ?_⟩⟩
    intro h0
    have h1 := congrArg (fun f : LatticeL2 d ↦ f (0 : ℤ × ℤ)) h0
    simp only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h1
    have hnorm : ‖EuclideanSpace.basisFun (Fin d) ℂ ⟨0, hd⟩‖ = 1 :=
      (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.1 ⟨0, hd⟩
    rw [h1, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  have hne : (spectrum ℂ H).Nonempty := spectrum.nonempty H
  refine (Metric.le_infDist hne).2 fun w hw ↦ ?_
  rw [spectrum_complex_eq_ofReal_of_isSelfAdjoint hH.isSelfAdjoint] at hw
  obtain ⟨r, hr, rfl⟩ := hw
  have hδ0 : 0 < δ := hH.δ_mem.1
  have hr_norm := spectrum_real_subset_Icc_norm hH.isSelfAdjoint hr
  rw [dist_eq_norm]
  rcases hz with ⟨u, rfl | rfl⟩ | ⟨y, rfl | rfl⟩
  · have him : |((u : ℂ) - (δ : ℂ) * Complex.I - (r : ℂ)).im| = δ := by simp [abs_of_pos hδ0]
    exact him.symm.trans_le (Complex.abs_im_le_norm _)
  · have him : |((u : ℂ) + (δ : ℂ) * Complex.I - (r : ℂ)).im| = δ := by simp [abs_of_pos hδ0]
    exact him.symm.trans_le (Complex.abs_im_le_norm _)
  · have hre : ((a : ℂ) + (y : ℂ) * Complex.I - (r : ℂ)).re = a - r := by simp
    have hle : δ ≤ |((a : ℂ) + (y : ℂ) * Complex.I - (r : ℂ)).re| := by
      rw [hre, abs_of_nonpos (by linarith [hr_norm.1])]
      linarith [hr_norm.1]
    exact hle.trans (Complex.abs_re_le_norm _)
  · have hnot : r ∉ Set.Ioo (lam - δ) (lam + δ) :=
      Set.disjoint_right.1 hH.gap_disjoint hr
    have hgap : δ ≤ |lam - r| := by
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have hre : ((lam : ℂ) + (y : ℂ) * Complex.I - (r : ℂ)).re = lam - r := by simp
    exact (hre ▸ hgap).trans (Complex.abs_re_le_norm _)

/-! ### 3. Exponential Kernel Decay of Spectral Projections (`\label{lem:1a}`, `\label{eq-1i}`) -/

private def opBlockCLM {d : ℕ} (x y : ℤ × ℤ) :
    (LatticeL2 d →L[ℂ] LatticeL2 d) →L[ℂ] (FiberSpace d →L[ℂ] FiberSpace d) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ opBlock A x y
      map_add' := fun A B ↦ opBlock_add A B x y
      map_smul' := fun c A ↦ opBlock_smul c A x y }
    1 (fun A ↦ (norm_opBlock_le A x y).trans_eq (one_mul _).symm)

private lemma opBlock_fiber_zero {x y : ℤ × ℤ} (A : LatticeL2 0 →L[ℂ] LatticeL2 0) :
    opBlock A x y = 0 :=
  Subsingleton.elim _ _

private lemma combesThomas_resolvent_bound_riesz {d : ℕ} (hd : 0 < d) {ν : ℝ}
    (hν : ν ∈ Set.Ioc 0 1) {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ a : ℝ}
    (hA4 : Assumption4 ν H lam δ) (ha : a ≤ -‖H‖ - δ) {z : ℂ} (hz : OnRieszRect a lam δ z) :
    z ∉ spectrum ℂ H ∧ IsUnit (H - z • 1) ∧
      ∀ x y : ℤ × ℤ, ‖opBlock (Ring.inverse (H - z • 1)) x y‖ ≤
        (2 / δ) * Real.exp (-(ν ^ 4 * δ / 32) * l1Dist x y) := by
  have hν0 : 0 < ν := hν.1
  have hν1 : ν ≤ 1 := hν.2
  have hδ0 : 0 < δ := hA4.δ_mem.1
  have hδ1 : δ < 1 := hA4.δ_mem.2
  set α : ℝ := ν ^ 4 * δ / 32
  have hα0 : 0 < α := by positivity
  have hαν : α ≤ ν := by
    have h1 : ν ^ 3 * δ ≤ 1 :=
      (mul_le_mul (pow_le_one₀ (n := 3) hν0.le hν1) hδ1.le hδ0.le zero_le_one).trans_eq
        (one_mul 1)
    dsimp only [α]
    nlinarith [pow_succ ν 3]
  have hα2 : α < 2 * ν := by linarith
  have hSα : combesThomasSum α H ≤ δ / 2 := by
    have h1 := combesThomasSum_div_le_div hν0 hα0 hαν hA4.isShortRange
    have h2 := combesThomasSum_div_le_sixteen_div_pow_four hν0 hν1 hA4.isShortRange
    have hmul : combesThomasSum α H ≤ (16 / ν ^ 4) * α := (div_le_iff₀ hα0).1 (h1.trans h2)
    refine hmul.trans_eq ?_
    dsimp only [α]
    field_simp [hν0.ne']
    ring
  have hΔ : δ ≤ Metric.infDist z (spectrum ℂ H) :=
    infDist_spectrum_ge_of_rieszRect hd hA4 ha hz
  have hΔ_gt : combesThomasSum α H < Metric.infDist z (spectrum ℂ H) := by linarith
  have hΔpos : 0 < Metric.infDist z (spectrum ℂ H) := hδ0.trans_le hΔ
  obtain ⟨hz_not, _, _⟩ := notMem_spectrum_and_norm_inv_le_of_infDist_pos hA4.isSelfAdjoint hΔpos
  obtain ⟨hunit, hbound⟩ := combesThomas_resolvent_bound hA4.isSelfAdjoint hν0 hA4.isShortRange
    hα0 hα2 hΔ_gt
  refine ⟨hz_not, hunit, fun x y ↦ (hbound x y).trans ?_⟩
  have hsub_ge : δ / 2 ≤ Metric.infDist z (spectrum ℂ H) - combesThomasSum α H := by linarith
  have hinv_le : (Metric.infDist z (spectrum ℂ H) - combesThomasSum α H)⁻¹ ≤ 2 / δ := by
    rw [show (2 / δ : ℝ) = (δ / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) hsub_ge
  exact mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le

private lemma opBlock_rieszRectIntegral_eq {d : ℕ} (H : LatticeL2 d →L[ℂ] LatticeL2 d)
    {a b δ : ℝ} (hnot : ∀ z, OnRieszRect a b δ z → z ∉ spectrum ℂ H) (x y : ℤ × ℤ) :
    opBlock (rieszRectIntegral H a b δ) x y =
      (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        ((∫ u : ℝ in a..b,
            opBlock (Ring.inverse (H - ((u : ℂ) - (δ : ℂ) * Complex.I) • 1)) x y) -
          (∫ u : ℝ in a..b,
            opBlock (Ring.inverse (H - ((u : ℂ) + (δ : ℂ) * Complex.I) • 1)) x y) +
          Complex.I • (∫ y' : ℝ in (-δ)..δ,
            opBlock (Ring.inverse (H - ((b : ℂ) + (y' : ℂ) * Complex.I) • 1)) x y) -
          Complex.I • (∫ y' : ℝ in (-δ)..δ,
            opBlock (Ring.inverse (H - ((a : ℂ) + (y' : ℂ) * Complex.I) • 1)) x y)) := by
  let B : (LatticeL2 d →L[ℂ] LatticeL2 d) →L[ℂ] (FiberSpace d →L[ℂ] FiberSpace d) :=
    opBlockCLM x y
  have hint {γ : ℝ → ℂ} (hγc : Continuous γ) (hγ : ∀ t : ℝ, γ t ∉ spectrum ℂ H) (p q : ℝ) :
      IntervalIntegrable (fun t : ℝ ↦ Ring.inverse (H - γ t • 1)) volume p q :=
    (continuous_ringInverse_sub_smul H hγc hγ).intervalIntegrable p q
  change B (rieszRectIntegral H a b δ) = _
  rw [rieszRectIntegral_def, map_smul, map_sub, map_add, map_sub, map_smul, map_smul,
    ← B.intervalIntegral_comp_comm
      (hint (by fun_prop) (fun u ↦ hnot _ (Or.inl ⟨u, Or.inl rfl⟩)) a b),
    ← B.intervalIntegral_comp_comm
      (hint (by fun_prop) (fun u ↦ hnot _ (Or.inl ⟨u, Or.inr rfl⟩)) a b),
    ← B.intervalIntegral_comp_comm
      (hint (by fun_prop) (fun y' ↦ hnot _ (Or.inr ⟨y', Or.inr rfl⟩)) (-δ) δ),
    ← B.intervalIntegral_comp_comm
      (hint (by fun_prop) (fun y' ↦ hnot _ (Or.inr ⟨y', Or.inl rfl⟩)) (-δ) δ)]
  rfl

private lemma norm_rieszRect_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) {ν a b δ M : ℝ} (hab : a ≤ b) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ha : -(4 / ν ^ 3) - δ ≤ a) (hb : b ≤ 4 / ν ^ 3)
    (hM : 0 ≤ M) (hbd : ∀ z, OnRieszRect a b δ z → ‖f z‖ ≤ M) :
    ‖(-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
      ((∫ u : ℝ in a..b, f ((u : ℂ) - (δ : ℂ) * Complex.I)) -
        (∫ u : ℝ in a..b, f ((u : ℂ) + (δ : ℂ) * Complex.I)) +
        Complex.I • (∫ y' : ℝ in (-δ)..δ, f ((b : ℂ) + (y' : ℂ) * Complex.I)) -
        Complex.I • (∫ y' : ℝ in (-δ)..δ, f ((a : ℂ) + (y' : ℂ) * Complex.I)))‖ ≤
      (4 / ν ^ 3) * M := by
  have hnb : ‖∫ u : ℝ in a..b, f ((u : ℂ) - (δ : ℂ) * Complex.I)‖ ≤ M * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
      hbd _ (Or.inl ⟨u, Or.inl rfl⟩)).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.2 hab), mul_comm]
  have hnt : ‖∫ u : ℝ in a..b, f ((u : ℂ) + (δ : ℂ) * Complex.I)‖ ≤ M * (b - a) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
      hbd _ (Or.inl ⟨u, Or.inr rfl⟩)).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.2 hab), mul_comm]
  have hnr : ‖Complex.I • ∫ y' : ℝ in (-δ)..δ, f ((b : ℂ) + (y' : ℂ) * Complex.I)‖ ≤
      M * (2 * δ) := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y' _ ↦
      hbd _ (Or.inr ⟨y', Or.inr rfl⟩)).trans_eq ?_
    rw [show δ - (-δ) = 2 * δ by ring, abs_of_nonneg (by positivity), mul_comm]
  have hnl : ‖Complex.I • ∫ y' : ℝ in (-δ)..δ, f ((a : ℂ) + (y' : ℂ) * Complex.I)‖ ≤
      M * (2 * δ) := by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y' _ ↦
      hbd _ (Or.inr ⟨y', Or.inl rfl⟩)).trans_eq ?_
    rw [show δ - (-δ) = 2 * δ by ring, abs_of_nonneg (by positivity), mul_comm]
  have hsum_norm :
      ‖(∫ u : ℝ in a..b, f ((u : ℂ) - (δ : ℂ) * Complex.I)) -
        (∫ u : ℝ in a..b, f ((u : ℂ) + (δ : ℂ) * Complex.I)) +
        Complex.I • (∫ y' : ℝ in (-δ)..δ, f ((b : ℂ) + (y' : ℂ) * Complex.I)) -
        Complex.I • (∫ y' : ℝ in (-δ)..δ, f ((a : ℂ) + (y' : ℂ) * Complex.I))‖ ≤
        M * (2 * (b - a) + 4 * δ) := by
    have htri1 := norm_sub_le
      ((∫ u : ℝ in a..b, f ((u : ℂ) - (δ : ℂ) * Complex.I)) -
        (∫ u : ℝ in a..b, f ((u : ℂ) + (δ : ℂ) * Complex.I)) +
        Complex.I • (∫ y' : ℝ in (-δ)..δ, f ((b : ℂ) + (y' : ℂ) * Complex.I)))
      (Complex.I • ∫ y' : ℝ in (-δ)..δ, f ((a : ℂ) + (y' : ℂ) * Complex.I))
    have htri2 := norm_add_le
      ((∫ u : ℝ in a..b, f ((u : ℂ) - (δ : ℂ) * Complex.I)) -
        (∫ u : ℝ in a..b, f ((u : ℂ) + (δ : ℂ) * Complex.I)))
      (Complex.I • ∫ y' : ℝ in (-δ)..δ, f ((b : ℂ) + (y' : ℂ) * Complex.I))
    have htri3 := norm_sub_le
      (∫ u : ℝ in a..b, f ((u : ℂ) - (δ : ℂ) * Complex.I))
      (∫ u : ℝ in a..b, f ((u : ℂ) + (δ : ℂ) * Complex.I))
    linarith
  have hlen_le : 2 * (b - a) + 4 * δ ≤ 24 / ν ^ 3 := by
    have hδ_le : δ ≤ 1 / ν ^ 3 :=
      hδ1.le.trans ((one_le_div (pow_pos hν0 3)).2 (pow_le_one₀ hν0.le hν1))
    calc 2 * (b - a) + 4 * δ
        ≤ 2 * (4 / ν ^ 3 - (-(4 / ν ^ 3) - δ)) + 4 * δ := by linarith
      _ = 16 / ν ^ 3 + 6 * δ := by ring
      _ ≤ 16 / ν ^ 3 + 6 * (1 / ν ^ 3) := by linarith
      _ = 22 / ν ^ 3 := by ring
      _ ≤ 24 / ν ^ 3 := by gcongr; norm_num
  have hnorm_scalar : ‖-(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_neg, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hpi_le : (2 * Real.pi)⁻¹ * (24 / ν ^ 3) ≤ 4 / ν ^ 3 := by
    have h1 : (2 * Real.pi)⁻¹ ≤ (2 * 3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [Real.pi_gt_three])
    calc (2 * Real.pi)⁻¹ * (24 / ν ^ 3)
        ≤ (2 * 3 : ℝ)⁻¹ * (24 / ν ^ 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 / ν ^ 3 := by ring
  rw [norm_smul, hnorm_scalar]
  calc (2 * Real.pi)⁻¹ * ‖_‖
      ≤ (2 * Real.pi)⁻¹ * (M * (2 * (b - a) + 4 * δ)) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (M * (24 / ν ^ 3)) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * (24 / ν ^ 3)) * M := by ring
    _ ≤ (4 / ν ^ 3) * M := by gcongr

theorem norm_opBlock_spectralProj_le_of_assumption4 {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc 0 1)
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ} (hA4 : Assumption4 ν H lam δ)
    (x y : ℤ × ℤ) :
    ‖opBlock (spectralProj H lam) x y‖ ≤
      (32 / (ν ^ 4 * δ)) * Real.exp (-(ν ^ 4 * δ / 32) * l1Dist x y) := by
  have hν0 : 0 < ν := hν.1
  have hν1 : ν ≤ 1 := hν.2
  have hδ0 : 0 < δ := hA4.δ_mem.1
  have hδ1 : δ < 1 := hA4.δ_mem.2
  have hcoef_ge : 1 ≤ 32 / (ν ^ 4 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    have hle1 : ν ^ 4 * δ ≤ 1 :=
      (mul_le_mul (pow_le_one₀ (n := 4) hν0.le hν1) hδ1.le hδ0.le zero_le_one).trans_eq
        (one_mul 1)
    linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [opBlock_fiber_zero, norm_zero]; positivity
  have hnormH : ‖H‖ ≤ 4 / ν ^ 3 :=
    norm_le_four_div_cube_of_isShortRange hν0 hν1 hA4.isShortRange
  rcases le_or_gt lam (-(4 / ν ^ 3)) with hlow | hmid_low
  · rw [spectralProj_eq_zero_of_le_neg_norm hA4.isSelfAdjoint (by linarith),
      opBlock_zero, norm_zero]
    positivity
  rcases lt_or_ge (4 / ν ^ 3) lam with hhigh | hmid_high
  · rw [spectralProj_eq_one_of_norm_lt hA4.isSelfAdjoint (by linarith)]
    rcases eq_or_ne x y with rfl | hne
    · rw [l1Dist_self, mul_zero, Real.exp_zero, mul_one]
      exact (norm_opBlock_le 1 x x).trans (norm_id_le.trans hcoef_ge)
    · rw [opBlock_one_of_ne d hne, norm_zero]; positivity
  set a : ℝ := -(4 / ν ^ 3) - δ
  have ha_le : a ≤ -‖H‖ - δ := by dsimp [a]; linarith
  have hab : a < lam := by dsimp [a]; linarith
  have hleft : spectrum ℝ H ⊆ Set.Ioi a := fun r hr ↦ by
    have hr_ge := (spectrum_real_subset_Icc_norm hA4.isSelfAdjoint hr).1
    calc a = -(4 / ν ^ 3) - δ := rfl
      _ < -(4 / ν ^ 3) := by linarith
      _ ≤ -‖H‖ := by linarith
      _ ≤ r := hr_ge
  have hlam_not : lam ∉ spectrum ℝ H :=
    Set.disjoint_left.1 hA4.gap_disjoint ⟨sub_lt_self lam hδ0, lt_add_of_pos_right lam hδ0⟩
  have hnot (z : ℂ) (hz : OnRieszRect a lam δ z) :=
    combesThomas_resolvent_bound_riesz hd hν hA4 ha_le hz
  rw [spectralProj_eq_rieszRectIntegral hA4.isSelfAdjoint hab hδ0 hleft hlam_not,
    opBlock_rieszRectIntegral_eq H (fun z hz ↦ (hnot z hz).1) x y]
  refine (norm_rieszRect_le (fun z ↦ opBlock (Ring.inverse (H - z • 1)) x y)
    hab.le hν0 hν1 hδ0 hδ1 le_rfl hmid_high (by positivity)
    (fun z hz ↦ (hnot z hz).2.2 x y)).trans ?_
  calc (4 / ν ^ 3) * ((2 / δ) * Real.exp (-(ν ^ 4 * δ / 32) * l1Dist x y))
      = (8 / (ν ^ 3 * δ)) * Real.exp (-(ν ^ 4 * δ / 32) * l1Dist x y) := by ring
    _ ≤ (32 / (ν ^ 4 * δ)) * Real.exp (-(ν ^ 4 * δ / 32) * l1Dist x y) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hν4 : ν ^ 4 ≤ ν ^ 3 := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hν1
        have hmul : ν ^ 4 * δ ≤ ν ^ 3 * δ := mul_le_mul_of_nonneg_right hν4 hδ0.le
        linarith [show 0 ≤ ν ^ 3 * δ by positivity]

theorem exists_const_norm_opBlock_spectralProj_le {ν : ℝ} (hν : ν ∈ Set.Ioc 0 1) :
    ∃ C ≥ (1 : ℝ), ∀ {d : ℕ} {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ},
      Assumption4 ν H lam δ → ∀ x y : ℤ × ℤ,
        ‖opBlock (spectralProj H lam) x y‖ ≤ (C / δ) * Real.exp (-(δ / C) * l1Dist x y) := by
  refine ⟨32 / ν ^ 4, ?_, fun {d H lam δ} hA4 x y ↦ ?_⟩
  · change 1 ≤ 32 / ν ^ 4
    rw [le_div_iff₀ (pow_pos hν.1 4)]
    have h1 : ν ^ 4 ≤ 1 := pow_le_one₀ hν.1.le hν.2
    linarith
  · have h := norm_opBlock_spectralProj_le_of_assumption4 hν hA4 x y
    rw [show (32 / ν ^ 4) / δ = 32 / (ν ^ 4 * δ) by ring,
      show δ / (32 / ν ^ 4) = ν ^ 4 * δ / 32 by field_simp]
    exact h

/-! ### 4. Difference of Two Spectral Projections (`\label{lem:1b}`, `\label{eq-1n}`) -/

private lemma ringInverse_sub_ringInverse_eq {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse a - Ring.inverse b = Ring.inverse b * (b - a) * Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  simp only [Ring.inverse_unit]
  calc (↑u⁻¹ : R) - ↑v⁻¹
      = 1 * ↑u⁻¹ - ↑v⁻¹ * 1 := by simp
    _ = (↑v⁻¹ * ↑v) * ↑u⁻¹ - ↑v⁻¹ * (↑u * ↑u⁻¹) := by rw [Units.inv_mul, Units.mul_inv]
    _ = ↑v⁻¹ * (↑v - ↑u) * ↑u⁻¹ := by noncomm_ring

private lemma norm_opBlock_mul_le {d : ℕ} (A B : LatticeL2 d →L[ℂ] LatticeL2 d)
    {x z : ℤ × ℤ} (hsum : Summable fun y : ℤ × ℤ ↦ ‖opBlock A x y‖ * ‖opBlock B y z‖) :
    ‖opBlock (A * B) x z‖ ≤ ∑' y : ℤ × ℤ, ‖opBlock A x y‖ * ‖opBlock B y z‖ := by
  refine opNorm_le_bound _ (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  have hpt (y : ℤ × ℤ) : ‖opBlock A x y (opBlock B y z v)‖ ≤
      (‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ := by
    calc ‖opBlock A x y (opBlock B y z v)‖
        ≤ ‖opBlock A x y‖ * ‖opBlock B y z v‖ := (opBlock A x y).le_opNorm _
      _ ≤ ‖opBlock A x y‖ * (‖opBlock B y z‖ * ‖v‖) := by
            gcongr; exact (opBlock B y z).le_opNorm v
      _ = (‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ := by ring
  have hs_v : Summable fun y : ℤ × ℤ ↦ opBlock A x y (opBlock B y z v) :=
    .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsum.mul_right ‖v‖))
  rw [← (hasSum_opBlock_comp_apply A B x z v).tsum_eq]
  calc ‖∑' y : ℤ × ℤ, opBlock A x y (opBlock B y z v)‖
      ≤ ∑' y : ℤ × ℤ, ‖opBlock A x y (opBlock B y z v)‖ := norm_tsum_le_tsum_norm hs_v.norm
    _ ≤ ∑' y : ℤ × ℤ, (‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ :=
          hs_v.norm.tsum_le_tsum hpt (hsum.mul_right ‖v‖)
    _ = (∑' y : ℤ × ℤ, ‖opBlock A x y‖ * ‖opBlock B y z‖) * ‖v‖ := tsum_mul_right

private lemma summable_exp_neg_alpha_l1Dist {α : ℝ} (hα : 0 < α) (x : ℤ × ℤ) :
    Summable fun y : ℤ × ℤ ↦ Real.exp (-α * l1Dist x y) := by
  have h1 := (Equiv.subLeft x).summable_iff.2
    (summable_exp_neg_two_mul_l1Norm (by positivity : 0 < α / 2))
  refine h1.congr fun y ↦ ?_
  dsimp only [Function.comp_def]
  rw [Equiv.subLeft_apply, l1Dist_def]
  congr 1; ring

private lemma tsum_exp_neg_alpha_l1Dist_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, Real.exp (-α * l1Dist x y)) ≤ 16 / α ^ 2 := by
  have heq : (fun y : ℤ × ℤ ↦ Real.exp (-α * l1Dist x y)) =
      fun y : ℤ × ℤ ↦ Real.exp (-2 * (α / 2) * (l1Norm (Equiv.subLeft x y) : ℝ)) := by
    ext y; rw [Equiv.subLeft_apply, l1Dist_def]; congr 1; ring
  rw [heq, (Equiv.subLeft x).tsum_eq (fun z : ℤ × ℤ ↦ Real.exp (-2 * (α / 2) * (l1Norm z : ℝ)))]
  exact (tsum_exp_neg_two_mul_l1Norm_le (by positivity) (by linarith)).trans_eq (by ring)

private lemma tsum_exp_neg_alpha_l1Dist_tail_le {α r : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hr : 0 ≤ r) (x : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, if 2 * r ≤ l1Dist x y then Real.exp (-α * l1Dist x y) else 0) ≤
      (32 / α ^ 2) * Real.exp (-α * r) := by
  have hsub := tsum_subtype (α := ℝ) {y : ℤ × ℤ | 2 * r ≤ l1Dist x y}
    (fun y : ℤ × ℤ ↦ Real.exp (-α * l1Dist x y))
  have hset : (fun y : ℤ × ℤ ↦ if 2 * r ≤ l1Dist x y then Real.exp (-α * l1Dist x y) else 0) =
      {y : ℤ × ℤ | 2 * r ≤ l1Dist x y}.indicator (fun y : ℤ × ℤ ↦ Real.exp (-α * l1Dist x y)) := by
    ext y; simp [Set.indicator]
  rw [hset, ← hsub]
  change (∑' y : {y : ℤ × ℤ // 2 * r ≤ l1Dist x y}, Real.exp (-α * l1Dist x y.1)) ≤
    (32 / α ^ 2) * Real.exp (-α * r)
  let e : {y : ℤ × ℤ // 2 * r ≤ l1Dist x y} ≃ {z : ℤ × ℤ // 2 * r ≤ (l1Norm z : ℝ)} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨x - y, by simpa [l1Dist_def] using hy⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨x - z, by simpa [l1Dist_def] using hz⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (sub_sub_cancel x y)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sub_sub_cancel x z) }
  have hcongr_tsum :
      (∑' y : {y : ℤ × ℤ // 2 * r ≤ l1Dist x y}, Real.exp (-α * l1Dist x y.1)) =
        ∑' y : {y : ℤ × ℤ // 2 * r ≤ l1Dist x y},
          Real.exp (-2 * (α / 2) * (l1Norm (e y).1 : ℝ)) :=
    tsum_congr fun ⟨y, _⟩ ↦ by simp only [e, Equiv.coe_fn_mk, l1Dist_def]; congr 1; ring
  rw [hcongr_tsum,
    e.tsum_eq (fun z : {z : ℤ × ℤ // 2 * r ≤ (l1Norm z : ℝ)} ↦
      Real.exp (-2 * (α / 2) * (l1Norm z.1 : ℝ)))]
  have htail := tsum_exp_neg_two_mul_l1Norm_tail_le (a := α / 2) (R := 2 * r)
    (by positivity) (by linarith) (by positivity)
  refine htail.trans_eq ?_
  rw [show -(α / 2) * (2 * r) = -α * r by ring]
  ring

private lemma kernel_convolution_bound {d : ℕ} {ν α r ε : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 0 < r) (hε : 0 < ε)
    {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d} (hdiff_sr : ∀ x' y', ‖opBlock (H₂ - H₁) x' y'‖ ≤ 2 / ν)
    (hclose : ∀ x' ∈ l1Ball 0 (4 * r), ∀ y' ∈ l1Ball 0 (4 * r), ‖opBlock (H₁ - H₂) x' y'‖ ≤ ε)
    {x y : ℤ × ℤ} (hx : x ∈ l1Ball 0 (2 * r)) (hy : y ∈ l1Ball 0 (2 * r)) :
    (∑' p : (ℤ × ℤ) × (ℤ × ℤ),
      ‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
        Real.exp (-α * l1Dist y p.2)) ≤
      (8 / ν) * (2 ^ 8 / α ^ 4) * (Real.exp (-α * r) + ε) := by
  have hkern_pt (x' y' : ℤ × ℤ) :
      ‖opBlock (H₂ - H₁) x' y'‖ * Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y') ≤
        ε * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) +
          (if 2 * r ≤ l1Dist x x' then
            (2 / ν) * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) else 0) +
          (if 2 * r ≤ l1Dist y y' then
            (2 / ν) * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) else 0) := by
    have hexp_pos : 0 ≤ Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y') := by positivity
    by_cases hboth : x' ∈ l1Ball 0 (4 * r) ∧ y' ∈ l1Ball 0 (4 * r)
    · have hcl : ‖opBlock (H₂ - H₁) x' y'‖ ≤ ε := by
        rw [show H₂ - H₁ = -(H₁ - H₂) by abel, opBlock_neg, norm_neg]
        exact hclose x' hboth.1 y' hboth.2
      have h1 : ‖opBlock (H₂ - H₁) x' y'‖ * Real.exp (-α * l1Dist x x') *
          Real.exp (-α * l1Dist y y') ≤
          ε * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcl hexp_pos
      have ht2 : 0 ≤ if 2 * r ≤ l1Dist x x' then
          (2 / ν) * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) else 0 := by
        split_ifs <;> positivity
      have ht3 : 0 ≤ if 2 * r ≤ l1Dist y y' then
          (2 / ν) * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) else 0 := by
        split_ifs <;> positivity
      linarith
    · have h2ν : ‖opBlock (H₂ - H₁) x' y'‖ * Real.exp (-α * l1Dist x x') *
          Real.exp (-α * l1Dist y y') ≤
          (2 / ν) * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hdiff_sr x' y') hexp_pos
      have hfar : 2 * r ≤ l1Dist x x' ∨ 2 * r ≤ l1Dist y y' := by
        rw [not_and_or, mem_l1Ball_iff, mem_l1Ball_iff, not_le, not_le] at hboth
        rcases hboth with hx' | hy'
        · left
          have hx0 : l1Dist x 0 ≤ 2 * r := mem_l1Ball_iff.1 hx
          have htri := l1Dist_triangle x' x 0
          rw [l1Dist_comm x' x] at htri; linarith
        · right
          have hy0 : l1Dist y 0 ≤ 2 * r := mem_l1Ball_iff.1 hy
          have htri := l1Dist_triangle y' y 0
          rw [l1Dist_comm y' y] at htri; linarith
      rcases hfar with hfx | hfy
      · rw [ite_eq_left_iff.2 (fun h ↦ (h hfx).elim)]
        have ht1 : 0 ≤ ε * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) := by
          positivity
        have ht3 : 0 ≤ if 2 * r ≤ l1Dist y y' then
            (2 / ν) * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) else 0 := by
          split_ifs <;> positivity
        linarith
      · rw [ite_eq_left_iff.2 (fun h ↦ (h hfy).elim)]
        have ht1 : 0 ≤ ε * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) := by
          positivity
        have ht2 : 0 ≤ if 2 * r ≤ l1Dist x x' then
            (2 / ν) * (Real.exp (-α * l1Dist x x') * Real.exp (-α * l1Dist y y')) else 0 := by
          split_ifs <;> positivity
        linarith
  have hsx := summable_exp_neg_alpha_l1Dist hα0 x
  have hsy := summable_exp_neg_alpha_l1Dist hα0 y
  have hs_prod : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2) :=
    summable_mul_of_summable_norm hsx.norm hsy.norm
  have hs_t1 := hs_prod.mul_left ε
  have hsx_tail : Summable fun x' : ℤ × ℤ ↦
      if 2 * r ≤ l1Dist x x' then Real.exp (-α * l1Dist x x') else 0 :=
    .of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun x' ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hsx
  have hsy_tail : Summable fun y' : ℤ × ℤ ↦
      if 2 * r ≤ l1Dist y y' then Real.exp (-α * l1Dist y y') else 0 :=
    .of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun y' ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hsy
  have hs_t2 : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      if 2 * r ≤ l1Dist x p.1 then
        (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0 :=
    ((summable_mul_of_summable_norm hsx_tail.norm hsy.norm).mul_left (2 / ν)).congr
      fun ⟨x', y'⟩ ↦ by split_ifs <;> ring
  have hs_t3 : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      if 2 * r ≤ l1Dist y p.2 then
        (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0 :=
    ((summable_mul_of_summable_norm hsx.norm hsy_tail.norm).mul_left (2 / ν)).congr
      fun ⟨x', y'⟩ ↦ by split_ifs <;> ring
  have hs_lhs : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
        Real.exp (-α * l1Dist y p.2) := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) (hs_prod.mul_left (2 / ν))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdiff_sr p.1 p.2) (by positivity)
  have hle1 : (∑' p : (ℤ × ℤ) × (ℤ × ℤ),
      ‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
        Real.exp (-α * l1Dist y p.2)) ≤
      (∑' p : (ℤ × ℤ) × (ℤ × ℤ),
        ε * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2))) +
      (∑' p : (ℤ × ℤ) × (ℤ × ℤ), if 2 * r ≤ l1Dist x p.1 then
        (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0) +
      (∑' p : (ℤ × ℤ) × (ℤ × ℤ), if 2 * r ≤ l1Dist y p.2 then
        (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0) := by
    rw [← hs_t1.tsum_add hs_t2, ← (hs_t1.add hs_t2).tsum_add hs_t3]
    exact hs_lhs.tsum_le_tsum (fun p ↦ hkern_pt p.1 p.2) ((hs_t1.add hs_t2).add hs_t3)
  have hx_le := tsum_exp_neg_alpha_l1Dist_le hα0 hα1 x
  have hy_le := tsum_exp_neg_alpha_l1Dist_le hα0 hα1 y
  have hxt_le := tsum_exp_neg_alpha_l1Dist_tail_le hα0 hα1 hr.le x
  have hyt_le := tsum_exp_neg_alpha_l1Dist_tail_le hα0 hα1 hr.le y
  have hxt0 : 0 ≤ ∑' x' : ℤ × ℤ, if 2 * r ≤ l1Dist x x' then Real.exp (-α * l1Dist x x') else 0 :=
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hyt0 : 0 ≤ ∑' y' : ℤ × ℤ, if 2 * r ≤ l1Dist y y' then Real.exp (-α * l1Dist y y') else 0 :=
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hx0 : 0 ≤ ∑' x' : ℤ × ℤ, Real.exp (-α * l1Dist x x') :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hy0 : 0 ≤ ∑' y' : ℤ × ℤ, Real.exp (-α * l1Dist y y') :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hvt1 : (∑' p : (ℤ × ℤ) × (ℤ × ℤ),
      ε * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2))) ≤
      ε * (2 ^ 8 / α ^ 4) := by
    rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hsx.norm hsy.norm]
    calc ε * ((∑' x', Real.exp (-α * l1Dist x x')) * (∑' y', Real.exp (-α * l1Dist y y')))
        ≤ ε * ((16 / α ^ 2) * (16 / α ^ 2)) := by gcongr
      _ = ε * (2 ^ 8 / α ^ 4) := by ring
  have hvt2 : (∑' p : (ℤ × ℤ) × (ℤ × ℤ), if 2 * r ≤ l1Dist x p.1 then
      (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0) ≤
      (4 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) := by
    have heq2 : (∑' p : (ℤ × ℤ) × (ℤ × ℤ), if 2 * r ≤ l1Dist x p.1 then
        (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0) =
        ∑' p : (ℤ × ℤ) × (ℤ × ℤ), (2 / ν) * ((if 2 * r ≤ l1Dist x p.1 then
          Real.exp (-α * l1Dist x p.1) else 0) * Real.exp (-α * l1Dist y p.2)) :=
      tsum_congr fun ⟨x', y'⟩ ↦ by split_ifs <;> ring
    rw [heq2, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hsx_tail.norm hsy.norm]
    calc (2 / ν) * ((∑' x', if 2 * r ≤ l1Dist x x' then Real.exp (-α * l1Dist x x') else 0) *
          (∑' y', Real.exp (-α * l1Dist y y')))
        ≤ (2 / ν) * (((32 / α ^ 2) * Real.exp (-α * r)) * (16 / α ^ 2)) := by gcongr
      _ = (4 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) := by ring
  have hvt3 : (∑' p : (ℤ × ℤ) × (ℤ × ℤ), if 2 * r ≤ l1Dist y p.2 then
      (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0) ≤
      (4 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) := by
    have heq3 : (∑' p : (ℤ × ℤ) × (ℤ × ℤ), if 2 * r ≤ l1Dist y p.2 then
        (2 / ν) * (Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2)) else 0) =
        ∑' p : (ℤ × ℤ) × (ℤ × ℤ), (2 / ν) * (Real.exp (-α * l1Dist x p.1) *
          (if 2 * r ≤ l1Dist y p.2 then Real.exp (-α * l1Dist y p.2) else 0)) :=
      tsum_congr fun ⟨x', y'⟩ ↦ by split_ifs <;> ring
    rw [heq3, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hsx.norm hsy_tail.norm]
    calc (2 / ν) * ((∑' x', Real.exp (-α * l1Dist x x')) *
          (∑' y', if 2 * r ≤ l1Dist y y' then Real.exp (-α * l1Dist y y') else 0))
        ≤ (2 / ν) * ((16 / α ^ 2) * ((32 / α ^ 2) * Real.exp (-α * r))) := by gcongr
      _ = (4 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) := by ring
  have h1_le : 1 ≤ 8 / ν := (one_le_div hν0).2 (by linarith)
  have hle_nu : 1 * (2 ^ 8 / α ^ 4) * ε ≤ (8 / ν) * (2 ^ 8 / α ^ 4) * ε := by gcongr
  calc _ ≤ ε * (2 ^ 8 / α ^ 4) + (4 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) +
        (4 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) := by linarith
    _ = (8 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) + 1 * (2 ^ 8 / α ^ 4) * ε := by ring
    _ ≤ (8 / ν) * (2 ^ 8 / α ^ 4) * Real.exp (-α * r) +
          (8 / ν) * (2 ^ 8 / α ^ 4) * ε := by linarith
    _ = (8 / ν) * (2 ^ 8 / α ^ 4) * (Real.exp (-α * r) + ε) := by ring

private lemma resolvent_diff_opBlock_le {d : ℕ} {ν α δ : ℝ}
    (hν0 : 0 < ν) (hα0 : 0 < α) (hδ0 : 0 < δ) {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d}
    {z : ℂ} (hu1 : IsUnit (H₁ - z • 1)) (hu2 : IsUnit (H₂ - z • 1))
    (hb1 : ∀ x' y' : ℤ × ℤ, ‖opBlock (Ring.inverse (H₁ - z • 1)) x' y'‖ ≤
      (2 / δ) * Real.exp (-α * l1Dist x' y'))
    (hb2 : ∀ x' y' : ℤ × ℤ, ‖opBlock (Ring.inverse (H₂ - z • 1)) x' y'‖ ≤
      (2 / δ) * Real.exp (-α * l1Dist x' y'))
    (hdiff_sr : ∀ x' y' : ℤ × ℤ, ‖opBlock (H₂ - H₁) x' y'‖ ≤ 2 / ν)
    (x y : ℤ × ℤ) :
    ‖opBlock (Ring.inverse (H₁ - z • 1) - Ring.inverse (H₂ - z • 1)) x y‖ ≤
      (4 / δ ^ 2) * ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
        ‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
          Real.exp (-α * l1Dist y p.2) := by
  have hsx := summable_exp_neg_alpha_l1Dist hα0 x
  have hsy := summable_exp_neg_alpha_l1Dist hα0 y
  have hs_prod : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      Real.exp (-α * l1Dist x p.1) * Real.exp (-α * l1Dist y p.2) :=
    summable_mul_of_summable_norm hsx.norm hsy.norm
  rw [ringInverse_sub_ringInverse_eq hu1 hu2, sub_sub_sub_cancel_right, mul_assoc]
  have hsum_inner (x' : ℤ × ℤ) :
      Summable fun y' : ℤ × ℤ ↦
        ‖opBlock (H₂ - H₁) x' y'‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) y' y‖ := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun y' ↦ ?_)
      ((hsy.mul_left (2 / δ)).mul_left (2 / ν))
    calc ‖opBlock (H₂ - H₁) x' y'‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) y' y‖
        ≤ (2 / ν) * ((2 / δ) * Real.exp (-α * l1Dist y' y)) :=
          mul_le_mul (hdiff_sr x' y') (hb1 y' y) (norm_nonneg _) (by positivity)
      _ = (2 / ν) * ((2 / δ) * Real.exp (-α * l1Dist y y')) := by rw [l1Dist_comm y' y]
  have hsum_outer : Summable fun x' : ℤ × ℤ ↦
      ‖opBlock (Ring.inverse (H₂ - z • 1)) x x'‖ *
        ‖opBlock ((H₂ - H₁) * Ring.inverse (H₁ - z • 1)) x' y‖ := by
    have hconst_y (x' : ℤ × ℤ) : ‖opBlock ((H₂ - H₁) * Ring.inverse (H₁ - z • 1)) x' y‖ ≤
        (2 / ν) * (2 / δ) * ∑' y' : ℤ × ℤ, Real.exp (-α * l1Dist y y') := by
      refine (norm_opBlock_mul_le _ _ (hsum_inner x')).trans ?_
      have hpt (y' : ℤ × ℤ) :
          ‖opBlock (H₂ - H₁) x' y'‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) y' y‖ ≤
            (2 / ν) * (2 / δ) * Real.exp (-α * l1Dist y y') := by
        calc ‖opBlock (H₂ - H₁) x' y'‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) y' y‖
            ≤ (2 / ν) * ((2 / δ) * Real.exp (-α * l1Dist y' y)) :=
              mul_le_mul (hdiff_sr x' y') (hb1 y' y) (norm_nonneg _) (by positivity)
          _ = (2 / ν) * (2 / δ) * Real.exp (-α * l1Dist y y') := by
              rw [l1Dist_comm y' y]; ring
      refine ((hsum_inner x').tsum_le_tsum hpt (hsy.mul_left _)).trans_eq tsum_mul_left
    set C0 : ℝ := (2 / ν) * (2 / δ) * ∑' y' : ℤ × ℤ, Real.exp (-α * l1Dist y y')
    exact .of_nonneg_of_le (fun _ ↦ by positivity)
      (fun x' ↦ mul_le_mul (hb2 x x') (hconst_y x') (norm_nonneg _) (by positivity))
      ((hsx.mul_left (2 / δ)).mul_right C0)
  have hprod_bound (p : (ℤ × ℤ) × (ℤ × ℤ)) :
      ‖opBlock (Ring.inverse (H₂ - z • 1)) x p.1‖ *
        (‖opBlock (H₂ - H₁) p.1 p.2‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) p.2 y‖) ≤
        (4 / δ ^ 2) * (‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
          Real.exp (-α * l1Dist y p.2)) := by
    have h2 := hb2 x p.1
    have h1 : ‖opBlock (Ring.inverse (H₁ - z • 1)) p.2 y‖ ≤
        (2 / δ) * Real.exp (-α * l1Dist y p.2) := by
      simpa [l1Dist_comm p.2 y] using hb1 p.2 y
    calc ‖opBlock (Ring.inverse (H₂ - z • 1)) x p.1‖ *
          (‖opBlock (H₂ - H₁) p.1 p.2‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) p.2 y‖)
        ≤ ((2 / δ) * Real.exp (-α * l1Dist x p.1)) *
            (‖opBlock (H₂ - H₁) p.1 p.2‖ * ((2 / δ) * Real.exp (-α * l1Dist y p.2))) := by
          gcongr
      _ = (4 / δ ^ 2) * (‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
            Real.exp (-α * l1Dist y p.2)) := by ring
  have hs_prod_op : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      ‖opBlock (Ring.inverse (H₂ - z • 1)) x p.1‖ *
        (‖opBlock (H₂ - H₁) p.1 p.2‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) p.2 y‖) := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
      (hs_prod.mul_left ((4 / δ ^ 2) * (2 / ν)))
    refine (hprod_bound p).trans ?_
    rw [mul_assoc (4 / δ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdiff_sr p.1 p.2) (by positivity)
  have hiter_op := (summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hs_prod_op
  have hs_rhs : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦
      (4 / δ ^ 2) * (‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
        Real.exp (-α * l1Dist y p.2)) := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
      (hs_prod.mul_left ((4 / δ ^ 2) * (2 / ν)))
    rw [mul_assoc (4 / δ ^ 2), mul_assoc (‖opBlock (H₂ - H₁) p.1 p.2‖)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hdiff_sr p.1 p.2) (by positivity)) (by positivity)
  have hsum_step2 : Summable fun x' : ℤ × ℤ ↦
      ‖opBlock (Ring.inverse (H₂ - z • 1)) x x'‖ *
        ∑' y' : ℤ × ℤ, ‖opBlock (H₂ - H₁) x' y'‖ *
          ‖opBlock (Ring.inverse (H₁ - z • 1)) y' y‖ := by
    simpa only [← tsum_mul_left] using hiter_op.2
  calc ‖opBlock (Ring.inverse (H₂ - z • 1) * ((H₂ - H₁) * Ring.inverse (H₁ - z • 1))) x y‖
      ≤ ∑' x' : ℤ × ℤ, ‖opBlock (Ring.inverse (H₂ - z • 1)) x x'‖ *
          ‖opBlock ((H₂ - H₁) * Ring.inverse (H₁ - z • 1)) x' y‖ :=
        norm_opBlock_mul_le _ _ hsum_outer
    _ ≤ ∑' x' : ℤ × ℤ, ‖opBlock (Ring.inverse (H₂ - z • 1)) x x'‖ *
          ∑' y' : ℤ × ℤ, ‖opBlock (H₂ - H₁) x' y'‖ *
            ‖opBlock (Ring.inverse (H₁ - z • 1)) y' y‖ :=
          hsum_outer.tsum_le_tsum (fun x' ↦
            mul_le_mul_of_nonneg_left (norm_opBlock_mul_le _ _ (hsum_inner x')) (norm_nonneg _))
            hsum_step2
    _ = ∑' x' : ℤ × ℤ, ∑' y' : ℤ × ℤ,
          ‖opBlock (Ring.inverse (H₂ - z • 1)) x x'‖ *
            (‖opBlock (H₂ - H₁) x' y'‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) y' y‖) := by
          congr 1; ext x'; exact tsum_mul_left.symm
    _ = ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
          ‖opBlock (Ring.inverse (H₂ - z • 1)) x p.1‖ *
            (‖opBlock (H₂ - H₁) p.1 p.2‖ * ‖opBlock (Ring.inverse (H₁ - z • 1)) p.2 y‖) :=
          (hs_prod_op.tsum_prod' hiter_op.1).symm
    _ ≤ ∑' p : (ℤ × ℤ) × (ℤ × ℤ), (4 / δ ^ 2) *
          (‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
            Real.exp (-α * l1Dist y p.2)) :=
          hs_prod_op.tsum_le_tsum hprod_bound hs_rhs
    _ = (4 / δ ^ 2) * ∑' p : (ℤ × ℤ) × (ℤ × ℤ),
          ‖opBlock (H₂ - H₁) p.1 p.2‖ * Real.exp (-α * l1Dist x p.1) *
            Real.exp (-α * l1Dist y p.2) := tsum_mul_left

private lemma rieszRect_sub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f₁ f₂ : ℂ → E) {a b δ : ℝ}
    (hb1 : IntervalIntegrable (fun u : ℝ ↦ f₁ ((u : ℂ) - (δ : ℂ) * Complex.I)) volume a b)
    (hb2 : IntervalIntegrable (fun u : ℝ ↦ f₂ ((u : ℂ) - (δ : ℂ) * Complex.I)) volume a b)
    (ht1 : IntervalIntegrable (fun u : ℝ ↦ f₁ ((u : ℂ) + (δ : ℂ) * Complex.I)) volume a b)
    (ht2 : IntervalIntegrable (fun u : ℝ ↦ f₂ ((u : ℂ) + (δ : ℂ) * Complex.I)) volume a b)
    (hr1 : IntervalIntegrable (fun y' : ℝ ↦ f₁ ((b : ℂ) + (y' : ℂ) * Complex.I)) volume (-δ) δ)
    (hr2 : IntervalIntegrable (fun y' : ℝ ↦ f₂ ((b : ℂ) + (y' : ℂ) * Complex.I)) volume (-δ) δ)
    (hl1 : IntervalIntegrable (fun y' : ℝ ↦ f₁ ((a : ℂ) + (y' : ℂ) * Complex.I)) volume (-δ) δ)
    (hl2 : IntervalIntegrable (fun y' : ℝ ↦ f₂ ((a : ℂ) + (y' : ℂ) * Complex.I)) volume (-δ) δ) :
    ((-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        ((∫ u : ℝ in a..b, f₁ ((u : ℂ) - (δ : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..b, f₁ ((u : ℂ) + (δ : ℂ) * Complex.I)) +
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₁ ((b : ℂ) + (y' : ℂ) * Complex.I)) -
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₁ ((a : ℂ) + (y' : ℂ) * Complex.I)))) -
      ((-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        ((∫ u : ℝ in a..b, f₂ ((u : ℂ) - (δ : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..b, f₂ ((u : ℂ) + (δ : ℂ) * Complex.I)) +
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₂ ((b : ℂ) + (y' : ℂ) * Complex.I)) -
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₂ ((a : ℂ) + (y' : ℂ) * Complex.I)))) =
      (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        ((∫ u : ℝ in a..b, f₁ ((u : ℂ) - (δ : ℂ) * Complex.I) -
            f₂ ((u : ℂ) - (δ : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..b, f₁ ((u : ℂ) + (δ : ℂ) * Complex.I) -
            f₂ ((u : ℂ) + (δ : ℂ) * Complex.I)) +
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₁ ((b : ℂ) + (y' : ℂ) * Complex.I) -
            f₂ ((b : ℂ) + (y' : ℂ) * Complex.I)) -
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₁ ((a : ℂ) + (y' : ℂ) * Complex.I) -
            f₂ ((a : ℂ) + (y' : ℂ) * Complex.I))) := by
  rw [← smul_sub]
  congr 1
  have hrearr :
      ((∫ u : ℝ in a..b, f₁ ((u : ℂ) - (δ : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..b, f₁ ((u : ℂ) + (δ : ℂ) * Complex.I)) +
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₁ ((b : ℂ) + (y' : ℂ) * Complex.I)) -
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₁ ((a : ℂ) + (y' : ℂ) * Complex.I))) -
        ((∫ u : ℝ in a..b, f₂ ((u : ℂ) - (δ : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..b, f₂ ((u : ℂ) + (δ : ℂ) * Complex.I)) +
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₂ ((b : ℂ) + (y' : ℂ) * Complex.I)) -
          Complex.I • (∫ y' : ℝ in (-δ)..δ, f₂ ((a : ℂ) + (y' : ℂ) * Complex.I))) =
        ((∫ u : ℝ in a..b, f₁ ((u : ℂ) - (δ : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..b, f₂ ((u : ℂ) - (δ : ℂ) * Complex.I))) -
          ((∫ u : ℝ in a..b, f₁ ((u : ℂ) + (δ : ℂ) * Complex.I)) -
            (∫ u : ℝ in a..b, f₂ ((u : ℂ) + (δ : ℂ) * Complex.I))) +
          Complex.I • ((∫ y' : ℝ in (-δ)..δ, f₁ ((b : ℂ) + (y' : ℂ) * Complex.I)) -
            (∫ y' : ℝ in (-δ)..δ, f₂ ((b : ℂ) + (y' : ℂ) * Complex.I))) -
          Complex.I • ((∫ y' : ℝ in (-δ)..δ, f₁ ((a : ℂ) + (y' : ℂ) * Complex.I)) -
            (∫ y' : ℝ in (-δ)..δ, f₂ ((a : ℂ) + (y' : ℂ) * Complex.I))) := by
    rw [smul_sub, smul_sub]
    abel
  rw [hrearr, ← intervalIntegral.integral_sub hb1 hb2, ← intervalIntegral.integral_sub ht1 ht2,
    ← intervalIntegral.integral_sub hr1 hr2, ← intervalIntegral.integral_sub hl1 hl2]

theorem norm_opBlock_spectralProj_sub_le_of_assumption4 {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioc 0 1)
    {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hA4₁ : Assumption4 ν H₁ lam δ) (hA4₂ : Assumption4 ν H₂ lam δ)
    (hclose : ∀ x' ∈ l1Ball 0 (4 * r), ∀ y' ∈ l1Ball 0 (4 * r), ‖opBlock (H₁ - H₂) x' y'‖ ≤ ε)
    {x y : ℤ × ℤ} (hx : x ∈ l1Ball 0 (2 * r)) (hy : y ∈ l1Ball 0 (2 * r)) :
    ‖opBlock (spectralProj H₁ lam - spectralProj H₂ lam) x y‖ ≤
      (2 ^ 35 / (ν ^ 20 * δ ^ 6)) * (Real.exp (-(ν ^ 4 * δ * r / 32)) + ε) := by
  have hν0 : 0 < ν := hν.1
  have hν1 : ν ≤ 1 := hν.2
  have hδ0 : 0 < δ := hA4₁.δ_mem.1
  have hδ1 : δ < 1 := hA4₁.δ_mem.2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [opBlock_fiber_zero, norm_zero]; positivity
  have hnorm1 : ‖H₁‖ ≤ 4 / ν ^ 3 :=
    norm_le_four_div_cube_of_isShortRange hν0 hν1 hA4₁.isShortRange
  have hnorm2 : ‖H₂‖ ≤ 4 / ν ^ 3 :=
    norm_le_four_div_cube_of_isShortRange hν0 hν1 hA4₂.isShortRange
  rcases le_or_gt lam (-(4 / ν ^ 3)) with hlow | hmid_low
  · rw [spectralProj_eq_zero_of_le_neg_norm hA4₁.isSelfAdjoint (by linarith),
      spectralProj_eq_zero_of_le_neg_norm hA4₂.isSelfAdjoint (by linarith), sub_self,
      opBlock_zero, norm_zero]
    positivity
  rcases lt_or_ge (4 / ν ^ 3) lam with hhigh | hmid_high
  · rw [spectralProj_eq_one_of_norm_lt hA4₁.isSelfAdjoint (by linarith),
      spectralProj_eq_one_of_norm_lt hA4₂.isSelfAdjoint (by linarith), sub_self,
      opBlock_zero, norm_zero]
    positivity
  set a : ℝ := -(4 / ν ^ 3) - δ
  have ha1 : a ≤ -‖H₁‖ - δ := by dsimp [a]; linarith
  have ha2 : a ≤ -‖H₂‖ - δ := by dsimp [a]; linarith
  have hab : a < lam := by dsimp [a]; linarith
  have hleft1 : spectrum ℝ H₁ ⊆ Set.Ioi a := fun s hs ↦ by
    have := (spectrum_real_subset_Icc_norm hA4₁.isSelfAdjoint hs).1
    calc a = -(4 / ν ^ 3) - δ := rfl
      _ < -(4 / ν ^ 3) := by linarith
      _ ≤ -‖H₁‖ := by linarith
      _ ≤ s := this
  have hleft2 : spectrum ℝ H₂ ⊆ Set.Ioi a := fun s hs ↦ by
    have := (spectrum_real_subset_Icc_norm hA4₂.isSelfAdjoint hs).1
    calc a = -(4 / ν ^ 3) - δ := rfl
      _ < -(4 / ν ^ 3) := by linarith
      _ ≤ -‖H₂‖ := by linarith
      _ ≤ s := this
  have hnot1 : lam ∉ spectrum ℝ H₁ :=
    Set.disjoint_left.1 hA4₁.gap_disjoint ⟨sub_lt_self lam hδ0, lt_add_of_pos_right lam hδ0⟩
  have hnot2 : lam ∉ spectrum ℝ H₂ :=
    Set.disjoint_left.1 hA4₂.gap_disjoint ⟨sub_lt_self lam hδ0, lt_add_of_pos_right lam hδ0⟩
  set α : ℝ := ν ^ 4 * δ / 32
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by
    have h1 : ν ^ 4 * δ ≤ 1 :=
      (mul_le_mul (pow_le_one₀ (n := 4) hν0.le hν1) hδ1.le hδ0.le zero_le_one).trans_eq
        (one_mul 1)
    dsimp [α]; linarith
  have hdiff_sr (x' y' : ℤ × ℤ) : ‖opBlock (H₂ - H₁) x' y'‖ ≤ 2 / ν := by
    rw [opBlock_sub]
    have h2 := isShortRange_iff.1 hA4₂.isShortRange x' y'
    have h1 := isShortRange_iff.1 hA4₁.isShortRange x' y'
    have hexp2 : Real.exp (-2 * ν * l1Dist x' y') ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (l1Dist_nonneg x' y'))
    have h2' := h2.trans (mul_le_of_le_one_right (by positivity) hexp2)
    have h1' := h1.trans (mul_le_of_le_one_right (by positivity) hexp2)
    calc ‖opBlock H₂ x' y' - opBlock H₁ x' y'‖
        ≤ ‖opBlock H₂ x' y'‖ + ‖opBlock H₁ x' y'‖ := norm_sub_le _ _
      _ ≤ ν⁻¹ + ν⁻¹ := add_le_add h2' h1'
      _ = 2 / ν := by ring
  have hkern := kernel_convolution_bound hν0 hν1 hα0 hα1 hr hε hdiff_sr hclose hx hy
  have hbnd1 (z : ℂ) (hz : OnRieszRect a lam δ z) :=
    combesThomas_resolvent_bound_riesz hd hν hA4₁ ha1 hz
  have hbnd2 (z : ℂ) (hz : OnRieszRect a lam δ z) :=
    combesThomas_resolvent_bound_riesz hd hν hA4₂ ha2 hz
  have hres_diff (z : ℂ) (hz : OnRieszRect a lam δ z) :
      ‖opBlock (Ring.inverse (H₁ - z • 1)) x y - opBlock (Ring.inverse (H₂ - z • 1)) x y‖ ≤
        (4 / δ ^ 2) * ((8 / ν) * (2 ^ 8 / α ^ 4) * (Real.exp (-α * r) + ε)) := by
    rw [← opBlock_sub]
    obtain ⟨_, hu1, h1⟩ := hbnd1 z hz
    obtain ⟨_, hu2, h2⟩ := hbnd2 z hz
    exact (resolvent_diff_opBlock_le hν0 hα0 hδ0 hu1 hu2 h1 h2 hdiff_sr x y).trans
      (mul_le_mul_of_nonneg_left hkern (by positivity))
  let f₁ : ℂ → (FiberSpace d →L[ℂ] FiberSpace d) :=
    fun z ↦ opBlock (Ring.inverse (H₁ - z • 1)) x y
  let f₂ : ℂ → (FiberSpace d →L[ℂ] FiberSpace d) :=
    fun z ↦ opBlock (Ring.inverse (H₂ - z • 1)) x y
  have hint (H : LatticeL2 d →L[ℂ] LatticeL2 d) {γ : ℝ → ℂ} (hγc : Continuous γ)
      (hγ : ∀ t : ℝ, γ t ∉ spectrum ℂ H) (p q : ℝ) :
      IntervalIntegrable (fun t : ℝ ↦ opBlock (Ring.inverse (H - γ t • 1)) x y) volume p q :=
    ((opBlockCLM x y).continuous.comp
      (continuous_ringInverse_sub_smul H hγc hγ)).intervalIntegrable p q
  rw [spectralProj_eq_rieszRectIntegral hA4₁.isSelfAdjoint hab hδ0 hleft1 hnot1,
    spectralProj_eq_rieszRectIntegral hA4₂.isSelfAdjoint hab hδ0 hleft2 hnot2,
    opBlock_sub,
    opBlock_rieszRectIntegral_eq H₁ (fun z hz ↦ (hbnd1 z hz).1) x y,
    opBlock_rieszRectIntegral_eq H₂ (fun z hz ↦ (hbnd2 z hz).1) x y,
    rieszRect_sub_eq f₁ f₂
      (hint H₁ (by fun_prop) (fun u ↦ (hbnd1 _ (Or.inl ⟨u, Or.inl rfl⟩)).1) a lam)
      (hint H₂ (by fun_prop) (fun u ↦ (hbnd2 _ (Or.inl ⟨u, Or.inl rfl⟩)).1) a lam)
      (hint H₁ (by fun_prop) (fun u ↦ (hbnd1 _ (Or.inl ⟨u, Or.inr rfl⟩)).1) a lam)
      (hint H₂ (by fun_prop) (fun u ↦ (hbnd2 _ (Or.inl ⟨u, Or.inr rfl⟩)).1) a lam)
      (hint H₁ (by fun_prop) (fun y' ↦ (hbnd1 _ (Or.inr ⟨y', Or.inr rfl⟩)).1) (-δ) δ)
      (hint H₂ (by fun_prop) (fun y' ↦ (hbnd2 _ (Or.inr ⟨y', Or.inr rfl⟩)).1) (-δ) δ)
      (hint H₁ (by fun_prop) (fun y' ↦ (hbnd1 _ (Or.inr ⟨y', Or.inl rfl⟩)).1) (-δ) δ)
      (hint H₂ (by fun_prop) (fun y' ↦ (hbnd2 _ (Or.inr ⟨y', Or.inl rfl⟩)).1) (-δ) δ)]
  refine (norm_rieszRect_le (fun z ↦ f₁ z - f₂ z) hab.le hν0 hν1 hδ0 hδ1 le_rfl
    hmid_high (by positivity) hres_diff).trans_eq ?_
  dsimp [α]
  field_simp [hν0.ne', hδ0.ne']
  ring

theorem exists_const_norm_opBlock_spectralProj_sub_le {ν : ℝ} (hν : ν ∈ Set.Ioc 0 1) :
    ∃ C ≥ (1 : ℝ), ∀ {d : ℕ} {H₁ H₂ : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ r ε : ℝ},
      0 < r → 0 < ε → Assumption4 ν H₁ lam δ → Assumption4 ν H₂ lam δ →
      (∀ x' ∈ l1Ball 0 (4 * r), ∀ y' ∈ l1Ball 0 (4 * r), ‖opBlock (H₁ - H₂) x' y'‖ ≤ ε) →
      ∀ x ∈ l1Ball 0 (2 * r), ∀ y ∈ l1Ball 0 (2 * r),
        ‖opBlock (spectralProj H₁ lam - spectralProj H₂ lam) x y‖ ≤
          (C / δ ^ 6) * (Real.exp (-(δ * r / C)) + ε) := by
  refine ⟨2 ^ 35 / ν ^ 20, ?_, fun {d H₁ H₂ lam δ r ε} hr hε hA4₁ hA4₂ hclose x hx y hy ↦ ?_⟩
  · change 1 ≤ 2 ^ 35 / ν ^ 20
    rw [le_div_iff₀ (pow_pos hν.1 20)]
    have h1 : ν ^ 20 ≤ 1 := pow_le_one₀ hν.1.le hν.2
    linarith [show (1 : ℝ) ≤ 2 ^ 35 by norm_num]
  · have h := norm_opBlock_spectralProj_sub_le_of_assumption4 hν hr hε hA4₁ hA4₂ hclose hx hy
    have hδ0 : 0 < δ := hA4₁.δ_mem.1
    have hexp : Real.exp (-(ν ^ 4 * δ * r / 32)) ≤
        Real.exp (-(δ * r / (2 ^ 35 / ν ^ 20))) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_le_neg_iff, div_eq_mul_inv (δ * r), inv_div,
        show δ * r * (ν ^ 20 / 2 ^ 35) = (ν ^ 20 / 2 ^ 35) * (δ * r) by ring,
        show ν ^ 4 * δ * r / 32 = (ν ^ 4 / 32) * (δ * r) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (mul_pos hδ0 hr).le
      have hν20 : ν ^ 20 ≤ ν ^ 4 := by
        rw [show (20 : ℕ) = 4 + 16 by rfl, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hν.1.le 4) (pow_le_one₀ hν.1.le hν.2)
      calc ν ^ 20 / 2 ^ 35
          ≤ ν ^ 4 / 2 ^ 35 := by gcongr
        _ ≤ ν ^ 4 / 32 := by gcongr; norm_num
    refine h.trans ?_
    rw [show (2 ^ 35 / ν ^ 20) / δ ^ 6 = 2 ^ 35 / (ν ^ 20 * δ ^ 6) by ring]
    gcongr

/-! ### 5. Lattice Translation Conjugation Invariance (`main2.tex:661-671`) -/

@[simp]
theorem translateOp_single (d : ℕ) (n y : ℤ × ℤ) (v : FiberSpace d) :
    translateOp d n (lp.single 2 y v) = lp.single 2 (y + n) v := by
  refine lp.ext (funext fun z ↦ ?_)
  rw [translateOp_apply]
  by_cases hzy : z = y + n
  · subst hzy; simp
  · have h1 : z - n ≠ y := fun h ↦ hzy (eq_add_of_sub_eq h)
    have hs1 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v) (z - n) = 0 :=
      lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 y v h1
    have hs2 : (lp.single (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 (y + n) v) z = 0 :=
      lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace d) 2 (y + n) v hzy
    rw [hs1, hs2]

theorem translateOp_mul_adjoint (d : ℕ) (n : ℤ × ℤ) :
    translateOp d n * adjoint (translateOp d n) = 1 := by
  ext u x; simp [ContinuousLinearMap.one_def]

theorem adjoint_mul_translateOp (d : ℕ) (n : ℤ × ℤ) :
    adjoint (translateOp d n) * translateOp d n = 1 := by
  ext u x; simp [ContinuousLinearMap.one_def]

theorem opBlock_conj_translateOp {d : ℕ} (n : ℤ × ℤ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) (x y : ℤ × ℤ) :
    opBlock (adjoint (translateOp d n) * A * translateOp d n) x y =
      opBlock A (x + n) (y + n) := by
  ext v
  simp only [opBlock_apply, mul_apply_eq_comp, translateOp_single,
    adjoint_translateOp, translateOp_apply, sub_neg_eq_add]

theorem conj_translateOp_switchOp₁ (d : ℕ) (n : ℤ × ℤ) (m₁ : ℤ) :
    translateOp d n * switchOp₁ d m₁ * adjoint (translateOp d n) = switchOp₁ d (m₁ + n.1) := by
  ext u x
  simp only [switchOp₁_def, mul_apply_eq_comp, adjoint_translateOp,
    translateOp_apply, indOp_apply, sub_neg_eq_add, sub_add_cancel]
  have hmem : x - n ∈ {z : ℤ × ℤ | m₁ ≤ z.1} ↔ x ∈ {z : ℤ × ℤ | m₁ + n.1 ≤ z.1} := by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Prod.fst_sub]; omega
  by_cases hx : x ∈ {z : ℤ × ℤ | m₁ + n.1 ≤ z.1}
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.1 hx)]

theorem conj_translateOp_switchOp₂ (d : ℕ) (n : ℤ × ℤ) (m₂ : ℤ) :
    translateOp d n * switchOp₂ d m₂ * adjoint (translateOp d n) = switchOp₂ d (m₂ + n.2) := by
  ext u x
  simp only [switchOp₂_def, mul_apply_eq_comp, adjoint_translateOp,
    translateOp_apply, indOp_apply, sub_neg_eq_add, sub_add_cancel]
  have hmem : x - n ∈ {z : ℤ × ℤ | m₂ ≤ z.2} ↔ x ∈ {z : ℤ × ℤ | m₂ + n.2 ≤ z.2} := by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Prod.snd_sub]; omega
  by_cases hx : x ∈ {z : ℤ × ℤ | m₂ + n.2 ≤ z.2}
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.1 hx)]

private lemma conjStarAlgEquiv_translateEquiv_neg_apply {d : ℕ} (n : ℤ × ℤ)
    (A : LatticeL2 d →L[ℂ] LatticeL2 d) :
    (translateEquiv d (-n)).conjStarAlgEquiv A =
      adjoint (translateOp d n) * A * translateOp d n := by
  ext u x
  have htr_u : translateEquiv d n u = translateOp d n u :=
    lp.ext (funext fun y ↦ by rw [translateEquiv_apply, translateOp_apply])
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply, translateEquiv_symm, neg_neg,
    ContinuousLinearMap.comp_apply, mul_apply_eq_comp, adjoint_translateOp, translateOp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    translateEquiv_apply, htr_u]

theorem spectralProj_conj_translateOp {d : ℕ} (n : ℤ × ℤ)
    (H : LatticeL2 d →L[ℂ] LatticeL2 d) (lam : ℝ) :
    adjoint (translateOp d n) * spectralProj H lam * translateOp d n =
      spectralProj (adjoint (translateOp d n) * H * translateOp d n) lam := by
  let e : (LatticeL2 d →L[ℂ] LatticeL2 d) ≃⋆ₐ[ℝ] (LatticeL2 d →L[ℂ] LatticeL2 d) :=
    (translateEquiv d (-n)).conjStarAlgEquiv.restrictScalars ℝ
  have he_cont : Continuous e := (translateEquiv d (-n)).continuous_conjStarAlgEquiv
  have he_sa : ∀ X : LatticeL2 d →L[ℂ] LatticeL2 d, IsSelfAdjoint X ↔ IsSelfAdjoint (e X) := by
    intro X
    refine ⟨fun hX ↦ hX.map e, fun hX ↦ ?_⟩
    simpa only [e.symm_apply_apply] using hX.map e.symm
  have htr := cfc_eq_cfc_transfer e he_cont he_sa ((Set.Iio lam).indicator (1 : ℝ → ℝ)) (e H)
  have he_symm : e.symm (e H) = H := e.symm_apply_apply H
  rw [he_symm] at htr
  simpa only [spectralProj_def, e, StarAlgEquiv.restrictScalars_apply,
    conjStarAlgEquiv_translateEquiv_neg_apply] using htr.symm

theorem isSelfAdjoint_conj_translateOp {d : ℕ} (n : ℤ × ℤ)
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hH : IsSelfAdjoint H) :
    IsSelfAdjoint (adjoint (translateOp d n) * H * translateOp d n) := by
  rw [← conjStarAlgEquiv_translateEquiv_neg_apply]
  exact hH.map (translateEquiv d (-n)).conjStarAlgEquiv

theorem isShortRange_conj_translateOp {d : ℕ} (n : ℤ × ℤ) {ν : ℝ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} (hH : IsShortRange ν H) :
    IsShortRange ν (adjoint (translateOp d n) * H * translateOp d n) := by
  rw [isShortRange_iff]
  intro x y
  rw [opBlock_conj_translateOp, show l1Dist x y = l1Dist (x + n) (y + n) by
    rw [l1Dist_def, l1Dist_def, add_sub_add_right_eq_sub]]
  exact isShortRange_iff.1 hH (x + n) (y + n)

theorem spectrum_real_conj_translateOp {d : ℕ} (n : ℤ × ℤ)
    (H : LatticeL2 d →L[ℂ] LatticeL2 d) :
    spectrum ℝ (adjoint (translateOp d n) * H * translateOp d n) = spectrum ℝ H := by
  rw [← conjStarAlgEquiv_translateEquiv_neg_apply]
  exact AlgEquiv.spectrum_eq ((translateEquiv d (-n)).conjStarAlgEquiv.restrictScalars ℝ) H

theorem assumption4_conj_translateOp {d : ℕ} (n : ℤ × ℤ) {ν : ℝ}
    {H : LatticeL2 d →L[ℂ] LatticeL2 d} {lam δ : ℝ} (hA4 : Assumption4 ν H lam δ) :
    Assumption4 ν (adjoint (translateOp d n) * H * translateOp d n) lam δ :=
  ⟨isSelfAdjoint_conj_translateOp n hA4.isSelfAdjoint,
    isShortRange_conj_translateOp n hA4.isShortRange,
    hA4.δ_mem,
    by rw [spectrum_real_conj_translateOp]; exact hA4.gap_disjoint⟩

end Papers.arxiv_2311_00918
