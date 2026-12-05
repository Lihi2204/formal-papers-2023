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

public import Papers.arxiv_2302_13772.PseudofunctionsFourierBound1D

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Local Sobolev Regularity and Singular Support of `(x + i0)^λ`

This module formalizes Remark `\ref{rem:HsPrpoertiesOfPseudofunctions}` (a) (`Section 2`, line 259)
and the singular-support characterization `\mathrm{sing\,supp}((x + i0)^λ) = \{0\}`
(`Section 4`, Proposition `\ref{prop:NLW1D}`, lines 321–328) of Heiko Gimperlein and
Michael Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`).

## Source correspondence

`main.tex`:
* Section 2 (`Remark \ref{rem:HsPrpoertiesOfPseudofunctions}`, line 259):
  `rem_HsPropertiesOfPseudofunctions_a`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section PseudofunctionsSobolev1D

/-- High-frequency lower bound `c₀ * ξ ^ (-λ - 1) ≤ ‖fourierConvXPlusI0Fun lam χ ξ‖`
when `χ 0 = 1`. -/
private theorem lower_bound_fourierConvXPlusI0Fun {lam : ℝ} (hlam : lam < 0) {χ : 𝓢(ℝ, ℂ)}
    (hχ0 : χ 0 = 1) :
    ∃ (R₀ c₀ : ℝ), 1 ≤ R₀ ∧ 0 < c₀ ∧ ∀ ξ : ℝ, R₀ ≤ ξ →
      c₀ * ξ ^ (-lam - 1) ≤ ‖fourierConvXPlusI0Fun lam χ ξ‖ := by
  let f : 𝓢(ℝ, ℂ) := FourierTransform.fourier χ
  let α : ℝ := -lam - 1
  have hα : -1 < α := by dsimp [α]; linarith
  have hf_int1 : (∫ z : ℝ, f z) = 1 := by
    have hinv : FourierTransform.fourierInv f 0 = χ 0 :=
      congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ φ 0) (FourierTransform.fourierInv_fourier_eq χ)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, hχ0] at hinv
    simpa [smul_eq_mul] using hinv
  let K : ℕ := Nat.ceil (max 0 (max (|α| + 3) 4)) + 1
  have hK_ge1 : |α| + 3 ≤ (K : ℝ) := by
    have h1 : |α| + 3 ≤ (Nat.ceil (max 0 (max (|α| + 3) 4)) : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_ceil _)
    dsimp [K]; push_cast; linarith
  have hK_ge2 : (4 : ℝ) ≤ (K : ℝ) := by
    have h1 : (4 : ℝ) ≤ (Nat.ceil (max 0 (max (|α| + 3) 4)) : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_ceil _)
    dsimp [K]; push_cast; linarith
  obtain ⟨CK, hCK0, hCK⟩ := schwartz_norm_le_japaneseBracket_rpow f K
  have hI_br2 : Integrable (fun z : ℝ ↦ japaneseBracket z ^ (-2 : ℝ)) volume :=
    integrable_japaneseBracket_rpow (E := ℝ) (by norm_num : (-2 : ℝ) < -(Module.finrank ℝ ℝ : ℝ))
  let I2 : ℝ := ∫ z : ℝ, japaneseBracket z ^ (-2 : ℝ)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun z ↦ Real.rpow_nonneg (japaneseBracket_pos z).le _
  let M_α : ℝ := max ((1 / 2 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1))
  have hMα_nn : 0 ≤ M_α := le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
  let Iz : ℝ := ∫ z : ℝ, |z| * ‖f z‖
  have hIz_nn : 0 ≤ Iz := integral_nonneg fun z ↦ mul_nonneg (abs_nonneg z) (norm_nonneg _)
  let B1 : ℝ := |α| * M_α * Iz
  let B2 : ℝ := 2 * CK * (3 : ℝ) ^ (max 0 α) * (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) * I2
  let B3 : ℝ := CK * (2 : ℝ) ^ (K : ℝ) * ((1 / 2 : ℝ) ^ (α + 1) / (α + 1) + 1 / 2)
  let B4 : ℝ := CK * (2 : ℝ) ^ ((K : ℝ) - 2) * I2
  let R₀ : ℝ := max 2 (max (8 * B1 + 1) (max (8 * B2 + 1) (max (8 * B3 + 1) (8 * B4 + 1))))
  let c_norm : ℝ := ‖(((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)‖
  have hc_pos : 0 < c_norm := by
    dsimp [c_norm]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg
      (Real.rpow_nonneg (by positivity) _) (Real.Gamma_nonneg_of_nonneg (by linarith))),
      Complex.norm_exp]
    have hre : (Complex.I * (lam : ℂ) * Real.pi / 2).re = 0 := by simp [mul_comm]
    rw [hre, Real.exp_zero, mul_one]
    exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨R₀, c_norm * (1 / 2), ?_, by positivity, fun ξ hξR ↦ ?_⟩
  · exact le_trans (by norm_num) (le_max_left _ _)
  have hξ2 : 2 ≤ ξ := le_trans (le_max_left _ _) hξR
  have hξ1 : 1 ≤ ξ := by linarith
  have hξ0 : 0 < ξ := by linarith
  rw [fourierConvXPlusI0Fun_def, norm_mul]
  have hlb : (1 / 2 : ℝ) * ξ ^ α ≤
      ‖∫ y : ℝ in Set.Ioi 0, f (ξ - y) * ((y : ℂ) ^ ((α : ℝ) : ℂ))‖ := by
    let g : ℝ → ℂ := fun z ↦ if z < ξ then f z * (((ξ - z : ℝ) : ℂ) ^ ((α : ℝ) : ℂ)) else 0
    have hchange : (∫ y : ℝ in Set.Ioi 0, f (ξ - y) * ((y : ℂ) ^ ((α : ℝ) : ℂ))) =
        ∫ z : ℝ, g z := by
      have hpre : (fun z : ℝ ↦ ξ - z) ⁻¹' Set.Ioi 0 = Set.Iio ξ := by
        ext z; simp
      have hmp' : (∫ y : ℝ in Set.Ioi 0, f (ξ - y) * ((y : ℂ) ^ ((α : ℝ) : ℂ))) =
          ∫ z : ℝ in Set.Iio ξ, f z * (((ξ - z : ℝ) : ℂ) ^ ((α : ℝ) : ℂ)) := by
        have h1 := (Measure.measurePreserving_sub_left volume ξ).setIntegral_preimage_emb
          (MeasurableEquiv.subLeft ξ).measurableEmbedding
          (fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((α : ℝ) : ℂ))) (Set.Ioi 0)
        rw [hpre] at h1
        simpa [sub_sub_cancel] using h1.symm
      rw [hmp', ← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [g, Set.indicator]
    rw [hchange]
    have hg_int : Integrable g volume := by
      have hpre : (fun z : ℝ ↦ ξ - z) ⁻¹' Set.Ioi 0 = Set.Iio ξ := by ext z; simp
      let K0 : ℕ := Nat.ceil (max 0 (-lam + 1)) + 1
      have hK0_ge : -lam + 1 ≤ (K0 : ℝ) := by
        have h1 : -lam + 1 ≤ (Nat.ceil (max 0 (-lam + 1)) : ℝ) :=
          le_trans (le_max_right 0 _) (Nat.le_ceil _)
        dsimp [K0]; push_cast; linarith
      obtain ⟨CK0, _, hCK0'⟩ := schwartz_norm_le_japaneseBracket_rpow f K0
      let B0 : ℝ := CK0 * (2 : ℝ) ^ K0 * japaneseBracket ξ ^ (K0 : ℝ)
      have hmp := ((Measure.measurePreserving_sub_left volume ξ).integrableOn_comp_preimage
        (MeasurableEquiv.subLeft ξ).measurableEmbedding (s := Set.Ioi 0)
        (f := fun y : ℝ ↦ f (ξ - y) * ((y : ℂ) ^ ((α : ℝ) : ℂ)))).mpr ?_
      · rw [hpre] at hmp
        have hmp' : IntegrableOn (fun z : ℝ ↦ f z * (((ξ - z : ℝ) : ℂ) ^ ((α : ℝ) : ℂ)))
            (Set.Iio ξ) := hmp.congr_fun (fun z _ ↦ by simp) measurableSet_Iio
        rw [← integrable_indicator_iff measurableSet_Iio] at hmp'
        exact hmp'.congr (Filter.Eventually.of_forall fun z ↦ by simp [g, Set.indicator])
      · refine ((integrableOn_Ioi_rpow_mul_japaneseBracket_neg hlam hK0_ge).const_mul B0).mono'
          ?_ ?_
        · have hmeas_y : Measurable (fun y : ℝ ↦ (y : ℂ) ^ ((α : ℝ) : ℂ)) :=
            Complex.measurable_ofReal.pow_const _
          exact ((f.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
            hmeas_y).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
          have hy0 : 0 < y := hy
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.ofReal_re]
          have hpeetre := peetre_sub_le (ξ - y) ξ K0
          have hsub_eq : (ξ - y) - ξ = -y := by ring
          have hbr_neg : japaneseBracket (-y) = japaneseBracket y := by simp [japaneseBracket_def]
          rw [hsub_eq, hbr_neg] at hpeetre
          rw [Real.rpow_neg (japaneseBracket_pos ξ).le, ← div_eq_mul_inv,
            div_le_iff₀ (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) K0)] at hpeetre
          dsimp [B0]
          calc
            ‖f (ξ - y)‖ * y ^ α ≤ (CK0 * japaneseBracket (ξ - y) ^ (-(K0 : ℝ))) * y ^ α := by
              gcongr; exact hCK0' (ξ - y)
            _ ≤ (CK0 * ((2 : ℝ) ^ K0 * japaneseBracket y ^ (-(K0 : ℝ)) *
                  japaneseBracket ξ ^ (K0 : ℝ))) * y ^ α := by gcongr
            _ = CK0 * (2 : ℝ) ^ K0 * japaneseBracket ξ ^ (K0 : ℝ) *
                  (y ^ (-lam - 1) * japaneseBracket y ^ (-(K0 : ℝ))) := by dsimp [α]; ring
    have hdiff_id : (∫ z : ℝ, g z) = ((ξ : ℂ) ^ ((α : ℝ) : ℂ)) +
        ∫ z : ℝ, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))) := by
      have hfξ_int : Integrable (fun z : ℝ ↦ f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))) volume :=
        f.integrable.mul_const _
      rw [integral_sub hg_int hfξ_int, integral_mul_const, hf_int1, one_mul, add_sub_cancel]
    rw [hdiff_id]
    have herr_le : ‖∫ z : ℝ, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ ≤ (1 / 2 : ℝ) * ξ ^ α := by
      let S_mid : Set ℝ := Set.Icc (-(ξ / 2)) (ξ / 2)
      let S_neg : Set ℝ := Set.Iio (-(ξ / 2))
      let S_pos1 : Set ℝ := Set.Ioc (ξ / 2) ξ
      let S_pos2 : Set ℝ := Set.Ioi ξ
      have huniv : (Set.univ : Set ℝ) = S_neg ∪ (S_mid ∪ (S_pos1 ∪ S_pos2)) := by
        ext z
        simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioc, Set.mem_Ioi,
          true_iff, S_neg, S_mid, S_pos1, S_pos2]
        by_cases h1 : z < -(ξ / 2)
        · exact Or.inl h1
        · push Not at h1
          by_cases h2 : z ≤ ξ / 2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · push Not at h2
            by_cases h3 : z ≤ ξ
            · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
            · push Not at h3
              exact Or.inr (Or.inr (Or.inr h3))
      have hd1 : Disjoint S_neg (S_mid ∪ (S_pos1 ∪ S_pos2)) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        simp only [S_neg, S_mid, S_pos1, S_pos2, Set.mem_Iio, Set.mem_union, Set.mem_Icc,
          Set.mem_Ioc, Set.mem_Ioi] at hz1 hz2
        rcases hz2 with ⟨h2, _⟩ | ⟨h3, _⟩ | h4 <;> linarith
      have hd2 : Disjoint S_mid (S_pos1 ∪ S_pos2) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        simp only [S_mid, S_pos1, S_pos2, Set.mem_Icc, Set.mem_union, Set.mem_Ioc,
          Set.mem_Ioi] at hz1 hz2
        rcases hz2 with ⟨h2, _⟩ | h3 <;> linarith
      have hd3 : Disjoint S_pos1 S_pos2 := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        simp only [S_pos1, S_pos2, Set.mem_Ioc, Set.mem_Ioi] at hz1 hz2
        linarith
      have herr_int : Integrable (fun z : ℝ ↦ g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))) volume :=
        hg_int.sub (f.integrable.mul_const _)
      rw [← setIntegral_univ, huniv,
        setIntegral_union hd1 (measurableSet_Icc.union (measurableSet_Ioc.union measurableSet_Ioi))
          herr_int.integrableOn (herr_int.integrableOn.union
            (herr_int.integrableOn.union herr_int.integrableOn)),
        setIntegral_union hd2 (measurableSet_Ioc.union measurableSet_Ioi) herr_int.integrableOn
          (herr_int.integrableOn.union herr_int.integrableOn),
        setIntegral_union hd3 measurableSet_Ioi herr_int.integrableOn herr_int.integrableOn]
      -- Bound on S_mid: `|z| ≤ ξ / 2`
      have hm_mid : ‖∫ z : ℝ in S_mid, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ ≤
          (1 / 8 : ℝ) * ξ ^ α := by
        have hIz_int : Integrable (fun z : ℝ ↦ |z| * ‖f z‖) volume := by
          have htemp : (fun z : ℝ ↦ (z : ℂ)).HasTemperateGrowth := by fun_prop
          refine ((SchwartzMap.smulLeftCLM ℂ (fun z : ℝ ↦ (z : ℂ)) f).integrable
            (μ := volume)).norm.congr (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [SchwartzMap.smulLeftCLM_apply_apply htemp, norm_smul, Complex.norm_real,
            Real.norm_eq_abs]
        calc
          ‖∫ z : ℝ in S_mid, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖
              ≤ ∫ z : ℝ in S_mid, ‖g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ z : ℝ in S_mid, (|α| * M_α * ξ ^ (α - 1)) * (|z| * ‖f z‖) := by
              refine setIntegral_mono_on herr_int.norm.integrableOn
                (hIz_int.integrableOn.const_mul _) measurableSet_Icc fun z hz ↦ ?_
              have hz_lt : z < ξ := by linarith [hz.2]
              have hξz_pos : 0 < ξ - z := by linarith [hz.2]
              simp only [g, hz_lt, ↓reduceIte]
              rw [← mul_sub, norm_mul,
                ← Complex.ofReal_cpow hξz_pos.le α, ← Complex.ofReal_cpow hξ0.le α,
                ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              have hmvt : |(ξ - z) ^ α - ξ ^ α| ≤ (|α| * M_α * ξ ^ (α - 1)) * |z| := by
                have hconv : Convex ℝ (Set.Icc (ξ / 2) (3 * ξ / 2)) := convex_Icc _ _
                have hdiff : ∀ t ∈ Set.Icc (ξ / 2) (3 * ξ / 2),
                    HasDerivWithinAt (fun u : ℝ ↦ u ^ α) (α * t ^ (α - 1))
                      (Set.Icc (ξ / 2) (3 * ξ / 2)) t := fun t ht ↦
                  (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).hasDerivWithinAt
                have hbound : ∀ t ∈ Set.Icc (ξ / 2) (3 * ξ / 2),
                    ‖α * t ^ (α - 1)‖ ≤ |α| * M_α * ξ ^ (α - 1) := fun t ht ↦ by
                  have ht0 : 0 < t := by linarith [ht.1]
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
                  have ht_le : t ^ (α - 1) ≤ M_α * ξ ^ (α - 1) := by
                    by_cases hα1 : 0 ≤ α - 1
                    · calc
                        t ^ (α - 1) ≤ (3 * ξ / 2) ^ (α - 1) :=
                          Real.rpow_le_rpow ht0.le ht.2 hα1
                        _ = (3 / 2 : ℝ) ^ (α - 1) * ξ ^ (α - 1) := by
                          rw [show 3 * ξ / 2 = (3 / 2) * ξ by ring]
                          exact Real.mul_rpow (by norm_num) hξ0.le
                        _ ≤ M_α * ξ ^ (α - 1) :=
                          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ0.le _)
                    · push Not at hα1
                      calc
                        t ^ (α - 1) ≤ (ξ / 2) ^ (α - 1) :=
                          Real.rpow_le_rpow_of_nonpos (half_pos hξ0) ht.1 hα1.le
                        _ = (1 / 2 : ℝ) ^ (α - 1) * ξ ^ (α - 1) := by
                          rw [show ξ / 2 = (1 / 2) * ξ by ring]
                          exact Real.mul_rpow (by norm_num) hξ0.le
                        _ ≤ M_α * ξ ^ (α - 1) :=
                          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ0.le _)
                  calc
                    |α| * t ^ (α - 1) ≤ |α| * (M_α * ξ ^ (α - 1)) :=
                      mul_le_mul_of_nonneg_left ht_le (abs_nonneg α)
                    _ = |α| * M_α * ξ ^ (α - 1) := by ring
                have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound
                  (x := ξ) ⟨by linarith, by linarith⟩
                  (y := ξ - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
                simpa [Real.norm_eq_abs] using hlip
              calc
                ‖f z‖ * |(ξ - z) ^ α - ξ ^ α|
                    ≤ ‖f z‖ * ((|α| * M_α * ξ ^ (α - 1)) * |z|) :=
                      mul_le_mul_of_nonneg_left hmvt (norm_nonneg _)
                _ = (|α| * M_α * ξ ^ (α - 1)) * (|z| * ‖f z‖) := by ring
          _ = (|α| * M_α * ξ ^ (α - 1)) * ∫ z : ℝ in S_mid, |z| * ‖f z‖ := by
                rw [integral_const_mul]
          _ ≤ (|α| * M_α * ξ ^ (α - 1)) * Iz := by
                gcongr
                exact setIntegral_le_integral hIz_int
                  (Filter.Eventually.of_forall fun _ ↦ by positivity)
          _ = B1 * ξ ^ (α - 1) := by dsimp [B1]; ring
          _ = (B1 * ξ⁻¹) * ξ ^ α := by
                rw [show α - 1 = α + (-1 : ℝ) by ring, Real.rpow_add hξ0,
                  Real.rpow_neg_one]; ring
          _ ≤ (1 / 8 : ℝ) * ξ ^ α := by
                have hB1_le : 8 * B1 ≤ ξ := by
                  have h1 : 8 * B1 ≤ 8 * B1 + 1 := by linarith
                  have h2 : 8 * B1 + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right 2 _)
                  linarith
                have hquot : B1 * ξ⁻¹ ≤ 1 / 8 := by
                  rw [mul_inv_le_iff₀ hξ0]; linarith
                exact mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg hξ0.le _)
      -- Bound on S_neg: `z < -(ξ / 2)`
      have hm_neg : ‖∫ z : ℝ in S_neg, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ ≤
          (1 / 8 : ℝ) * ξ ^ α := by
        have hIio_br2 := hI_br2.integrableOn (s := S_neg)
        have hB2_nn : 0 ≤ B2 := by
          dsimp [B2]
          have h1 : 0 ≤ (3 : ℝ) ^ (max 0 α) := Real.rpow_nonneg (by norm_num) _
          have h2 : 0 ≤ (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) := Real.rpow_nonneg (by norm_num) _
          positivity
        calc
          ‖∫ z : ℝ in S_neg, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖
              ≤ ∫ z : ℝ in S_neg, ‖g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ z : ℝ in S_neg,
                (2 * CK * (3 : ℝ) ^ (max 0 α) * (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) *
                  ξ ^ (α - 1)) * japaneseBracket z ^ (-2 : ℝ) := by
              refine setIntegral_mono_on herr_int.norm.integrableOn
                (hIio_br2.const_mul _) measurableSet_Iio fun z hz ↦ ?_
              have hz_neg : z < -(ξ / 2) := hz
              have hz_lt : z < ξ := by linarith
              have hξz_pos : 0 < ξ - z := by linarith
              have hbr_ge1 : ξ / 2 ≤ japaneseBracket z := by
                have hle : ξ / 2 ≤ |z| := by rw [abs_of_neg (by linarith)]; linarith
                exact hle.trans (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket z)
              have hξz_pow : (ξ - z) ^ α ≤ (3 : ℝ) ^ (max 0 α) * japaneseBracket z ^ (max 0 α) := by
                by_cases hα0 : 0 ≤ α
                · rw [max_eq_right hα0]
                  have hle3 : ξ - z ≤ 3 * japaneseBracket z := by
                    have h1 : |z| ≤ japaneseBracket z := by
                      simpa [Real.norm_eq_abs] using norm_le_japaneseBracket z
                    rw [abs_of_neg (by linarith)] at h1
                    linarith
                  calc
                    (ξ - z) ^ α ≤ (3 * japaneseBracket z) ^ α :=
                      Real.rpow_le_rpow hξz_pos.le hle3 hα0
                    _ = (3 : ℝ) ^ α * japaneseBracket z ^ α :=
                      Real.mul_rpow (by norm_num) (japaneseBracket_pos z).le
                · push Not at hα0
                  rw [max_eq_left hα0.le, Real.rpow_zero, Real.rpow_zero, mul_one]
                  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hα0.le
              have hξ_pow : ξ ^ α ≤ (3 : ℝ) ^ (max 0 α) * japaneseBracket z ^ (max 0 α) := by
                by_cases hα0 : 0 ≤ α
                · rw [max_eq_right hα0]
                  have hle3 : ξ ≤ 3 * japaneseBracket z := by linarith
                  calc
                    ξ ^ α ≤ (3 * japaneseBracket z) ^ α :=
                      Real.rpow_le_rpow hξ0.le hle3 hα0
                    _ = (3 : ℝ) ^ α * japaneseBracket z ^ α :=
                      Real.mul_rpow (by norm_num) (japaneseBracket_pos z).le
                · push Not at hα0
                  rw [max_eq_left hα0.le, Real.rpow_zero, Real.rpow_zero, mul_one]
                  exact Real.rpow_le_one_of_one_le_of_nonpos hξ1 hα0.le
              have hexp_le : max 0 α + 2 - (K : ℝ) ≤ α - 1 := by
                have hmax_le : max 0 α - α ≤ |α| := by
                  rcases le_total 0 α with h | h
                  · rw [max_eq_right h, abs_of_nonneg h]; linarith
                  · rw [max_eq_left h, abs_of_nonpos h]; linarith
                linarith
              have hmax_abs : max 0 α ≤ |α| := max_le (abs_nonneg α) (le_abs_self α)
              have hbr_tail : japaneseBracket z ^ (max 0 α + 2 - (K : ℝ)) ≤
                  (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) * ξ ^ (α - 1) := by
                calc
                  japaneseBracket z ^ (max 0 α + 2 - (K : ℝ))
                      ≤ (ξ / 2) ^ (max 0 α + 2 - (K : ℝ)) :=
                        Real.rpow_le_rpow_of_nonpos (half_pos hξ0) hbr_ge1 (by linarith)
                  _ = (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) * ξ ^ (max 0 α + 2 - (K : ℝ)) := by
                        rw [div_eq_mul_inv, Real.mul_rpow hξ0.le (by positivity),
                          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                          (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (max 0 α + 2 - (K : ℝ))).symm,
                          show -(max 0 α + 2 - (K : ℝ)) = (K : ℝ) - max 0 α - 2 by ring, mul_comm]
                  _ ≤ (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) * ξ ^ (α - 1) := by gcongr
              simp only [g, hz_lt, ↓reduceIte]
              calc
                ‖f z * (((ξ - z : ℝ) : ℂ) ^ ((α : ℝ) : ℂ)) - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖
                    ≤ ‖f z * (((ξ - z : ℝ) : ℂ) ^ ((α : ℝ) : ℂ))‖ +
                        ‖f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖ := norm_sub_le _ _
                _ = ‖f z‖ * (ξ - z) ^ α + ‖f z‖ * ξ ^ α := by
                      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξz_pos,
                        Complex.norm_cpow_eq_rpow_re_of_pos hξ0, Complex.ofReal_re]
                _ ≤ (CK * japaneseBracket z ^ (-(K : ℝ))) *
                      ((3 : ℝ) ^ (max 0 α) * japaneseBracket z ^ (max 0 α)) +
                    (CK * japaneseBracket z ^ (-(K : ℝ))) *
                      ((3 : ℝ) ^ (max 0 α) * japaneseBracket z ^ (max 0 α)) := by
                      have hnn_l : 0 ≤ CK * japaneseBracket z ^ (-(K : ℝ)) :=
                        mul_nonneg hCK0 (Real.rpow_nonneg (japaneseBracket_pos z).le _)
                      exact add_le_add
                        (mul_le_mul (hCK z) hξz_pow (Real.rpow_nonneg hξz_pos.le _) hnn_l)
                        (mul_le_mul (hCK z) hξ_pow (Real.rpow_nonneg hξ0.le _) hnn_l)
                _ = 2 * CK * (3 : ℝ) ^ (max 0 α) *
                      (japaneseBracket z ^ (max 0 α + 2 - (K : ℝ)) *
                        japaneseBracket z ^ (-2 : ℝ)) := by
                      rw [← Real.rpow_add (japaneseBracket_pos z), ← two_mul,
                        show max 0 α + 2 - (K : ℝ) + -2 = max 0 α + -(K : ℝ) by ring]
                      simp only [mul_assoc, mul_left_comm, mul_comm,
                        ← Real.rpow_add (japaneseBracket_pos z)]
                _ ≤ 2 * CK * (3 : ℝ) ^ (max 0 α) *
                      (((2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) * ξ ^ (α - 1)) *
                        japaneseBracket z ^ (-2 : ℝ)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right hbr_tail
                          (Real.rpow_nonneg (japaneseBracket_pos z).le _))
                        (mul_nonneg (mul_nonneg (by norm_num) hCK0)
                          (Real.rpow_nonneg (by norm_num) _))
                _ = (2 * CK * (3 : ℝ) ^ (max 0 α) * (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) *
                      ξ ^ (α - 1)) * japaneseBracket z ^ (-2 : ℝ) := by ring
          _ = (2 * CK * (3 : ℝ) ^ (max 0 α) * (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) *
                ξ ^ (α - 1)) * ∫ z : ℝ in S_neg, japaneseBracket z ^ (-2 : ℝ) := by
                rw [integral_const_mul]
          _ ≤ (2 * CK * (3 : ℝ) ^ (max 0 α) * (2 : ℝ) ^ ((K : ℝ) - max 0 α - 2) *
                ξ ^ (α - 1)) * I2 := by
                gcongr
                exact setIntegral_le_integral hI_br2
                  (Filter.Eventually.of_forall fun z ↦
                    Real.rpow_nonneg (japaneseBracket_pos z).le _)
          _ = (B2 * ξ⁻¹) * ξ ^ α := by
                dsimp [B2]
                rw [show α - 1 = α + (-1 : ℝ) by ring, Real.rpow_add hξ0,
                  Real.rpow_neg_one]; ring
          _ ≤ (1 / 8 : ℝ) * ξ ^ α := by
                have hB2_le : 8 * B2 ≤ ξ := by
                  have h1 : 8 * B2 ≤ 8 * B2 + 1 := by linarith
                  have h2 : 8 * B2 + 1 ≤ R₀ :=
                    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right 2 _)
                  linarith
                have hquot : B2 * ξ⁻¹ ≤ 1 / 8 := by rw [mul_inv_le_iff₀ hξ0]; linarith
                exact mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg hξ0.le _)
      -- Bound on S_pos1: `ξ / 2 < z ≤ ξ`
      have hm_pos1 : ‖∫ z : ℝ in S_pos1, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ ≤
          (1 / 8 : ℝ) * ξ ^ α := by
        have hIoo_ae : S_pos1 =ᵐ[volume] Set.Ioo (ξ / 2) ξ := Ioo_ae_eq_Ioc.symm
        rw [setIntegral_congr_set hIoo_ae]
        have hdom_int : IntegrableOn (fun z : ℝ ↦
            (CK * (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ))) * ((ξ - z) ^ α + ξ ^ α))
            (Set.Ioo (ξ / 2) ξ) := by
          have h1 : IntegrableOn (fun z : ℝ ↦ (ξ - z) ^ α) (Set.Ioo (ξ / 2) ξ) := by
            have hmp := ((Measure.measurePreserving_sub_left volume ξ).integrableOn_comp_preimage
              (MeasurableEquiv.subLeft ξ).measurableEmbedding (s := Set.Ioo 0 (ξ / 2))
              (f := fun y : ℝ ↦ y ^ α)).mpr
              (((intervalIntegral.intervalIntegrable_rpow' hα (a := 0) (b := ξ / 2)).1).mono_set
                Set.Ioo_subset_Ioc_self)
            have hpre : (fun z : ℝ ↦ ξ - z) ⁻¹' Set.Ioo 0 (ξ / 2) = Set.Ioo (ξ / 2) ξ := by
              ext z; simp only [Set.mem_preimage, Set.mem_Ioo]
              constructor <;> intro h <;> constructor <;> linarith
            rwa [hpre] at hmp
          exact (h1.add (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul _
        calc
          ‖∫ z : ℝ in Set.Ioo (ξ / 2) ξ, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖
              ≤ ∫ z : ℝ in Set.Ioo (ξ / 2) ξ, ‖g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ z : ℝ in Set.Ioo (ξ / 2) ξ,
                (CK * (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ))) * ((ξ - z) ^ α + ξ ^ α) := by
              refine setIntegral_mono_on (herr_int.norm.integrableOn) hdom_int measurableSet_Ioo
                fun z hz ↦ ?_
              have hz_lt : z < ξ := hz.2
              have hξz_pos : 0 < ξ - z := sub_pos.mpr hz_lt
              have hbr_ge : ξ / 2 ≤ japaneseBracket z := by
                have hle : ξ / 2 ≤ |z| := by rw [abs_of_pos (by linarith [hz.1])]; linarith [hz.1]
                exact hle.trans (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket z)
              have hpow_le :
                  japaneseBracket z ^ (-(K : ℝ)) ≤ (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ)) := by
                calc
                  japaneseBracket z ^ (-(K : ℝ)) ≤ (ξ / 2) ^ (-(K : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (half_pos hξ0) hbr_ge (by simp)
                  _ = (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ)) := by
                    rw [div_eq_mul_inv, Real.mul_rpow hξ0.le (by positivity),
                      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
              simp only [g, hz_lt, ↓reduceIte]
              calc
                ‖f z * (((ξ - z : ℝ) : ℂ) ^ ((α : ℝ) : ℂ)) - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖
                    ≤ ‖f z * (((ξ - z : ℝ) : ℂ) ^ ((α : ℝ) : ℂ))‖ +
                        ‖f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖ := norm_sub_le _ _
                _ = ‖f z‖ * ((ξ - z) ^ α + ξ ^ α) := by
                      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξz_pos,
                        Complex.norm_cpow_eq_rpow_re_of_pos hξ0, Complex.ofReal_re, mul_add]
                _ ≤ (CK * japaneseBracket z ^ (-(K : ℝ))) * ((ξ - z) ^ α + ξ ^ α) := by
                      gcongr; exact hCK z
                _ ≤ (CK * ((2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ)))) * ((ξ - z) ^ α + ξ ^ α) := by
                      gcongr
                _ = (CK * (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ))) * ((ξ - z) ^ α + ξ ^ α) := by ring
          _ = (CK * (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ))) *
                ((∫ z : ℝ in Set.Ioo (ξ / 2) ξ, (ξ - z) ^ α) +
                  ∫ _ : ℝ in Set.Ioo (ξ / 2) ξ, ξ ^ α) := by
                rw [integral_const_mul, integral_add]
                · have hmp :=
                    ((Measure.measurePreserving_sub_left volume ξ).integrableOn_comp_preimage
                      (MeasurableEquiv.subLeft ξ).measurableEmbedding (s := Set.Ioo 0 (ξ / 2))
                      (f := fun y : ℝ ↦ y ^ α)).mpr
                      (((intervalIntegral.intervalIntegrable_rpow' hα (a := 0)
                        (b := ξ / 2)).1).mono_set Set.Ioo_subset_Ioc_self)
                  have hpre : (fun z : ℝ ↦ ξ - z) ⁻¹' Set.Ioo 0 (ξ / 2) = Set.Ioo (ξ / 2) ξ := by
                    ext z; simp only [Set.mem_preimage, Set.mem_Ioo]
                    constructor <;> intro h <;> constructor <;> linarith
                  rwa [hpre] at hmp
                · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
          _ = (CK * (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ))) *
                (((1 / 2 : ℝ) ^ (α + 1) / (α + 1)) * ξ ^ (α + 1) + (1 / 2) * ξ ^ (α + 1)) := by
                have h1 : (∫ z : ℝ in Set.Ioo (ξ / 2) ξ, (ξ - z) ^ α) =
                    ((1 / 2 : ℝ) ^ (α + 1) / (α + 1)) * ξ ^ (α + 1) := by
                  have hmp := (Measure.measurePreserving_sub_left volume ξ).setIntegral_preimage_emb
                    (MeasurableEquiv.subLeft ξ).measurableEmbedding
                    (fun y : ℝ ↦ y ^ α) (Set.Ioo 0 (ξ / 2))
                  have hpre : (fun z : ℝ ↦ ξ - z) ⁻¹' Set.Ioo 0 (ξ / 2) = Set.Ioo (ξ / 2) ξ := by
                    ext z; simp only [Set.mem_preimage, Set.mem_Ioo]
                    constructor <;> intro h <;> constructor <;> linarith
                  rw [hpre] at hmp
                  rw [hmp, setIntegral_congr_set Ioo_ae_eq_Ioc,
                    ← intervalIntegral.integral_of_le (half_pos hξ0).le,
                    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero,
                    show ξ / 2 = (1 / 2) * ξ by ring, Real.mul_rpow (by norm_num) hξ0.le]
                  ring
                have h2 : (∫ _ : ℝ in Set.Ioo (ξ / 2) ξ, ξ ^ α) = (1 / 2) * ξ ^ (α + 1) := by
                  rw [setIntegral_const, Measure.real, Real.volume_Ioo,
                    ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
                    Real.rpow_add hξ0, Real.rpow_one]
                  ring
                rw [h1, h2]
          _ = B3 * ξ ^ (α + 1 - (K : ℝ)) := by
                dsimp [B3]
                have hpow : ξ ^ (-(K : ℝ)) * ξ ^ (α + 1) = ξ ^ (α + 1 - (K : ℝ)) := by
                  rw [← Real.rpow_add hξ0]; congr 1; ring
                calc
                  CK * (2 : ℝ) ^ (K : ℝ) * ξ ^ (-(K : ℝ)) *
                      ((1 / 2 : ℝ) ^ (α + 1) / (α + 1) * ξ ^ (α + 1) + 1 / 2 * ξ ^ (α + 1))
                      = CK * (2 : ℝ) ^ (K : ℝ) *
                          ((1 / 2 : ℝ) ^ (α + 1) / (α + 1) + 1 / 2) *
                          (ξ ^ (-(K : ℝ)) * ξ ^ (α + 1)) := by ring
                  _ = _ := by rw [hpow]
          _ ≤ B3 * ξ ^ (α - 1) := by
                have hB3_nn : 0 ≤ B3 := by
                  dsimp [B3]; have hden : 0 < α + 1 := by linarith
                  positivity
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith)) hB3_nn
          _ = (B3 * ξ⁻¹) * ξ ^ α := by
                rw [show α - 1 = α + (-1 : ℝ) by ring, Real.rpow_add hξ0,
                  Real.rpow_neg_one]; ring
          _ ≤ (1 / 8 : ℝ) * ξ ^ α := by
                have hB3_le : 8 * B3 ≤ ξ := by
                  have h1 : 8 * B3 ≤ 8 * B3 + 1 := by linarith
                  have h2 : 8 * B3 + 1 ≤ R₀ :=
                    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
                      (le_max_right _ _))) (le_max_right 2 _)
                  linarith
                have hquot : B3 * ξ⁻¹ ≤ 1 / 8 := by rw [mul_inv_le_iff₀ hξ0]; linarith
                exact mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg hξ0.le _)
      -- Bound on S_pos2: `ξ < z`
      have hm_pos2 : ‖∫ z : ℝ in S_pos2, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ ≤
          (1 / 8 : ℝ) * ξ ^ α := by
        have hIoi_br2 := hI_br2.integrableOn (s := S_pos2)
        calc
          ‖∫ z : ℝ in S_pos2, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖
              ≤ ∫ z : ℝ in S_pos2, ‖g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ z : ℝ in S_pos2,
                (CK * (2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (α - 1)) * japaneseBracket z ^ (-2 : ℝ) := by
              refine setIntegral_mono_on herr_int.norm.integrableOn
                (hIoi_br2.const_mul _) measurableSet_Ioi fun z hz ↦ ?_
              have hz_gt : ξ < z := hz
              have hnot_lt : ¬ (z < ξ) := not_lt.mpr hz_gt.le
              have hbr_ge : ξ / 2 ≤ japaneseBracket z := by
                have hle : ξ / 2 ≤ |z| := by rw [abs_of_pos (lt_trans hξ0 hz_gt)]; linarith
                exact hle.trans (by simpa [Real.norm_eq_abs] using norm_le_japaneseBracket z)
              have hsplit_K : japaneseBracket z ^ (-(K : ℝ)) =
                  japaneseBracket z ^ (-((K : ℝ) - 2)) * japaneseBracket z ^ (-2 : ℝ) := by
                rw [← Real.rpow_add (japaneseBracket_pos z)]; congr 1; ring
              have hbr_pow : japaneseBracket z ^ (-((K : ℝ) - 2)) ≤
                  (2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (-((K : ℝ) - 2)) := by
                calc
                  japaneseBracket z ^ (-((K : ℝ) - 2)) ≤ (ξ / 2) ^ (-((K : ℝ) - 2)) :=
                    Real.rpow_le_rpow_of_nonpos (half_pos hξ0) hbr_ge
                      (by linarith : -((K : ℝ) - 2) ≤ 0)
                  _ = (2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (-((K : ℝ) - 2)) := by
                    rw [div_eq_mul_inv, Real.mul_rpow hξ0.le (by positivity),
                      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                      (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _).symm,
                      show -(-((K : ℝ) - 2)) = (K : ℝ) - 2 by ring, mul_comm]
              simp only [g, hnot_lt, ↓reduceIte, zero_sub, norm_neg]
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ0, Complex.ofReal_re]
              calc
                ‖f z‖ * ξ ^ α ≤ (CK * japaneseBracket z ^ (-(K : ℝ))) * ξ ^ α := by
                  gcongr; exact hCK z
                _ = CK * (japaneseBracket z ^ (-((K : ℝ) - 2)) * japaneseBracket z ^ (-2 : ℝ)) *
                      ξ ^ α := by rw [hsplit_K]
                _ ≤ CK * ((2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (-((K : ℝ) - 2)) *
                      japaneseBracket z ^ (-2 : ℝ)) * ξ ^ α := by
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right hbr_pow
                            (Real.rpow_nonneg (japaneseBracket_pos z).le _))
                          hCK0)
                        (Real.rpow_nonneg hξ0.le _)
                _ = (CK * (2 : ℝ) ^ ((K : ℝ) - 2) *
                      (ξ ^ (-((K : ℝ) - 2)) * ξ ^ α)) * japaneseBracket z ^ (-2 : ℝ) := by ring
                _ ≤ (CK * (2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (α - 1)) *
                      japaneseBracket z ^ (-2 : ℝ) := by
                      have hnn1 : 0 ≤ CK * (2 : ℝ) ^ ((K : ℝ) - 2) := by
                        have : 0 ≤ (2 : ℝ) ^ ((K : ℝ) - 2) := Real.rpow_nonneg (by norm_num) _
                        positivity
                      have hpow2 : ξ ^ (-((K : ℝ) - 2)) * ξ ^ α ≤ ξ ^ (α - 1) := by
                        rw [← Real.rpow_add hξ0]
                        exact Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith)
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hpow2 hnn1)
                        (Real.rpow_nonneg (japaneseBracket_pos z).le _)
          _ = (CK * (2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (α - 1)) *
                ∫ z : ℝ in S_pos2, japaneseBracket z ^ (-2 : ℝ) := by
                rw [integral_const_mul]
          _ ≤ (CK * (2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (α - 1)) * I2 := by
                have hnn1 : 0 ≤ CK * (2 : ℝ) ^ ((K : ℝ) - 2) * ξ ^ (α - 1) := by
                  have : 0 ≤ (2 : ℝ) ^ ((K : ℝ) - 2) := Real.rpow_nonneg (by norm_num) _
                  positivity
                exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hI_br2
                  (Filter.Eventually.of_forall fun z ↦
                    Real.rpow_nonneg (japaneseBracket_pos z).le _)) hnn1
          _ = (B4 * ξ⁻¹) * ξ ^ α := by
                dsimp [B4]
                rw [show α - 1 = α + (-1 : ℝ) by ring, Real.rpow_add hξ0,
                  Real.rpow_neg_one]; ring
          _ ≤ (1 / 8 : ℝ) * ξ ^ α := by
                have hB4_le : 8 * B4 ≤ ξ := by
                  have h1 : 8 * B4 ≤ 8 * B4 + 1 := by linarith
                  have h2 : 8 * B4 + 1 ≤ R₀ :=
                    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                      (le_max_right _ _))) (le_max_right 2 _)
                  linarith
                have hquot : B4 * ξ⁻¹ ≤ 1 / 8 := by
                  rw [mul_inv_le_iff₀ hξ0]; linarith
                exact mul_le_mul_of_nonneg_right hquot (Real.rpow_nonneg hξ0.le _)
      calc
        ‖(∫ z : ℝ in S_neg, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))) +
            ((∫ z : ℝ in S_mid, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))) +
              ((∫ z : ℝ in S_pos1, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))) +
                ∫ z : ℝ in S_pos2, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))))‖
            ≤ ‖∫ z : ℝ in S_neg, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ +
                (‖∫ z : ℝ in S_mid, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ +
                  (‖∫ z : ℝ in S_pos1, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖ +
                    ‖∫ z : ℝ in S_pos2, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))‖)) := by
              have htri1 := norm_add_le
                (∫ z : ℝ in S_pos1, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))))
                (∫ z : ℝ in S_pos2, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))))
              have htri2 := (norm_add_le
                (∫ z : ℝ in S_mid, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))))
                ((∫ z : ℝ in S_pos1, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ)))) +
                  ∫ z : ℝ in S_pos2, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))))).trans
                (add_le_add_right htri1 _)
              exact (norm_add_le _ _).trans (add_le_add_right htri2 _)
        _ ≤ (1 / 8 : ℝ) * ξ ^ α + ((1 / 8 : ℝ) * ξ ^ α +
              ((1 / 8 : ℝ) * ξ ^ α + (1 / 8 : ℝ) * ξ ^ α)) := by gcongr
        _ = (1 / 2 : ℝ) * ξ ^ α := by ring
    have hrev := norm_sub_norm_le ((ξ : ℂ) ^ ((α : ℝ) : ℂ))
      (-∫ z : ℝ, (g z - f z * ((ξ : ℂ) ^ ((α : ℝ) : ℂ))))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hξ0,
      Complex.ofReal_re] at hrev
    linarith
  calc
    c_norm * (1 / 2) * ξ ^ (-lam - 1) = c_norm * ((1 / 2 : ℝ) * ξ ^ α) := by dsimp [α]; ring
    _ ≤ c_norm * ‖∫ y : ℝ in Set.Ioi 0, (FourierTransform.fourier χ) (ξ - y) *
          ((y : ℂ) ^ ((-lam - 1 : ℝ) : ℂ))‖ :=
        mul_le_mul_of_nonneg_left hlb hc_pos.le

/-- `fourierConvXPlusI0Fun lam χ` has polynomial growth on `ℝ`. -/
private theorem isPolyLocInt_fourierConvXPlusI0Fun {lam : ℝ} (hlam : lam < 0) (χ : 𝓢(ℝ, ℂ)) :
    IsPolyLocInt (fourierConvXPlusI0Fun lam χ) := by
  have hcont := continuous_fourierConvXPlusI0Fun hlam χ
  obtain ⟨C1, hC10, hC1⟩ := norm_fourierConvXPlusI0Fun_le_pos hlam χ
  obtain ⟨C0, hC00, hC0⟩ := norm_fourierConvXPlusI0Fun_le_nonpos hlam χ 2
  let K_mid : ℝ := sSup (Set.image (fun ξ : ℝ ↦ ‖fourierConvXPlusI0Fun lam χ ξ‖) (Set.Icc (-1) 1))
  have hK_bdd : BddAbove (Set.image (fun ξ : ℝ ↦ ‖fourierConvXPlusI0Fun lam χ ξ‖)
      (Set.Icc (-1) 1)) :=
    (isCompact_Icc.image (continuous_norm.comp hcont)).bddAbove
  let B : ℝ := max (max C0 C1) (max 0 K_mid)
  have hB0 : 0 ≤ B := le_trans (le_max_left 0 K_mid) (le_max_right _ _)
  let M : ℕ := Nat.ceil (max 0 (-lam - 1)) + 3
  have hM_ge : -lam - 1 + 3 ≤ (M : ℝ) := by
    have h1 : -lam - 1 + 3 ≤ (Nat.ceil (max 0 (-lam - 1)) : ℝ) + 3 := by
      gcongr; exact le_trans (le_max_right 0 _) (Nat.le_ceil _)
    dsimp [M]; push_cast; linarith
  have hI2 := integrable_japaneseBracket_rpow (E := ℝ)
    (by norm_num : (-2 : ℝ) < -(Module.finrank ℝ ℝ : ℝ))
  refine ⟨hcont.aestronglyMeasurable, M, (hI2.const_mul (4 * B)).mono' ?_ ?_⟩
  · have hbr_cont : Continuous (japaneseBracket : ℝ → ℝ) := continuous_japaneseBracket
    exact (hcont.norm.mul (hbr_cont.rpow_const fun _ ↦
      Or.inl (japaneseBracket_pos _).ne')).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hbr_pos : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    have hbr1 : 1 ≤ japaneseBracket ξ := one_le_japaneseBracket ξ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hbr_pos.le _))]
    by_cases hle0 : ξ ≤ 0
    · have hbr_pow : japaneseBracket ξ ^ (-2 - (M : ℝ)) ≤ japaneseBracket ξ ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbr1 (by linarith [Nat.cast_nonneg (α := ℝ) M])
      calc
        ‖fourierConvXPlusI0Fun lam χ ξ‖ * japaneseBracket ξ ^ (-(M : ℝ))
            ≤ (C0 * japaneseBracket ξ ^ (-2 : ℝ)) * japaneseBracket ξ ^ (-(M : ℝ)) := by
              gcongr; exact hC0 ξ hle0
        _ = C0 * japaneseBracket ξ ^ (-2 - (M : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hbr_pos, sub_eq_add_neg]
        _ ≤ (4 * B) * japaneseBracket ξ ^ (-2 : ℝ) := by
              have hC0_le : C0 ≤ 4 * B := by
                dsimp [B]
                linarith [le_max_left C0 C1, le_max_left (max C0 C1) (max 0 K_mid)]
              gcongr
    · push Not at hle0
      by_cases hle1 : ξ ≤ 1
      · have hmem : ‖fourierConvXPlusI0Fun lam χ ξ‖ ≤ K_mid :=
          le_csSup hK_bdd ⟨ξ, ⟨by linarith, hle1⟩, rfl⟩
        have hbr_pow : japaneseBracket ξ ^ (-(M : ℝ)) ≤ japaneseBracket ξ ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbr1 (by linarith [Nat.cast_nonneg (α := ℝ) M])
        calc
          ‖fourierConvXPlusI0Fun lam χ ξ‖ * japaneseBracket ξ ^ (-(M : ℝ))
              ≤ K_mid * japaneseBracket ξ ^ (-(M : ℝ)) :=
                mul_le_mul_of_nonneg_right hmem (Real.rpow_nonneg hbr_pos.le _)
          _ ≤ (4 * B) * japaneseBracket ξ ^ (-2 : ℝ) := by
                have hK_le : K_mid ≤ 4 * B := by
                  dsimp [B]
                  linarith [le_max_right (0 : ℝ) K_mid, le_max_right (max C0 C1) (max 0 K_mid)]
                gcongr
      · push Not at hle1
        have hbr_ge : ξ ≤ japaneseBracket ξ := by
          simpa [Real.norm_eq_abs, abs_of_pos hle0] using norm_le_japaneseBracket ξ
        have hbr_pow : japaneseBracket ξ ^ (-(M : ℝ)) ≤ ξ ^ (-(M : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hle0 hbr_ge (by simp)
        have hξ_pow : ξ ^ (-lam - 1 - (M : ℝ)) ≤ ξ ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hle1.le (by linarith)
        have hbr_le2 : japaneseBracket ξ ≤ 2 * ξ := by
          have hsq : 1 + ‖ξ‖ ^ 2 ≤ (2 * ξ) ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs]; nlinarith
          have hsqrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity), ← japaneseBracket_def] at hsqrt
        have hbr_inv2 : ξ ^ (-2 : ℝ) ≤ 4 * japaneseBracket ξ ^ (-2 : ℝ) := by
          have h1 := Real.rpow_le_rpow_of_nonpos hbr_pos hbr_le2 (by norm_num : (-2 : ℝ) ≤ 0)
          rw [Real.mul_rpow (by norm_num) hle0.le] at h1
          have h2 : (2 : ℝ) ^ (-2 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
          rw [h2] at h1
          linarith
        calc
          ‖fourierConvXPlusI0Fun lam χ ξ‖ * japaneseBracket ξ ^ (-(M : ℝ))
              ≤ (C1 * ξ ^ (-lam - 1)) * ξ ^ (-(M : ℝ)) := by
                gcongr; exact hC1 ξ hle1.le
          _ = C1 * ξ ^ (-lam - 1 - (M : ℝ)) := by
                rw [mul_assoc, ← Real.rpow_add hle0]; congr 2
          _ ≤ (4 * B) * japaneseBracket ξ ^ (-2 : ℝ) := by
                have hC1_le : C1 ≤ B := le_trans (le_max_right C0 C1) (le_max_left _ _)
                calc
                  C1 * ξ ^ (-lam - 1 - (M : ℝ)) ≤ B * ξ ^ (-2 : ℝ) := by gcongr
                  _ ≤ B * (4 * japaneseBracket ξ ^ (-2 : ℝ)) :=
                        mul_le_mul_of_nonneg_left hbr_inv2 hB0
                  _ = (4 * B) * japaneseBracket ξ ^ (-2 : ℝ) := by ring

/-- For `λ < 0`, `s < λ + 1/2`, and any `χ : 𝓢(ℝ, ℂ)`, `χ · (x + i0)^λ ∈ H^s(ℝ)`. -/
private theorem memSobolev_smul_xPlusI0Tempered_of_lt {lam s : ℝ} (hlam : lam < 0)
    (hs : s < lam + 1 / 2) (χ : 𝓢(ℝ, ℂ)) :
    (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ χ x)
      (xPlusI0Tempered lam)).MemSobolev s 2 := by
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  let W : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fourierConvXPlusI0Fun lam χ ξ
  have hW_cont : Continuous W :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
        Or.inl (by dsimp; positivity :
          ((fun _ : ℝ ↦ (1 : ℝ)) + (fun a : ℝ ↦ ‖a‖) ^ 2) x ≠ 0))).mul
      (continuous_fourierConvXPlusI0Fun hlam χ)
  let N : ℕ := Nat.ceil (max 0 s) + 2
  have hN_ge : s + 2 ≤ (N : ℝ) := by
    have h1 : s + 2 ≤ (Nat.ceil (max 0 s) : ℝ) + 2 := by
      gcongr; exact le_trans (le_max_right 0 s) (Nat.le_ceil _)
    dsimp [N]; push_cast; linarith
  obtain ⟨C0, hC00, hC0⟩ := norm_fourierConvXPlusI0Fun_le_nonpos hlam χ N
  obtain ⟨C1, hC10, hC1⟩ := norm_fourierConvXPlusI0Fun_le_pos hlam χ
  have hW_memLp : MemLp W 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hW_cont.aestronglyMeasurable]
    rw [← integrableOn_univ]
    have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ (Set.Ioc 0 1 ∪ Set.Ioi 1) := by
      ext ξ
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, true_iff]
      by_cases h1 : ξ ≤ 0
      · exact Or.inl h1
      · push Not at h1
        by_cases h2 : ξ ≤ 1
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · push Not at h2
          exact Or.inr (Or.inr h2)
    rw [huniv]
    refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
    · -- On `(-∞, 0]`
      have hI2 := (integrable_japaneseBracket_rpow (E := ℝ)
        (by norm_num : (-2 : ℝ) < -(Module.finrank ℝ ℝ : ℝ))).integrableOn (s := Set.Iic 0)
      refine (hI2.const_mul (C0 ^ 2)).mono' (hW_cont.norm.pow 2).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Iic fun ξ hξ ↦ ?_
      have hbr_pos : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
      have hbr1 : 1 ≤ japaneseBracket ξ := one_le_japaneseBracket ξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [W]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        mul_pow, ← Real.rpow_two ((1 + |ξ| ^ 2) ^ (s / 2)), ← Real.rpow_mul (by positivity),
        show s / 2 * 2 = s by ring]
      have hbr_sq : 1 + |ξ| ^ 2 = japaneseBracket ξ ^ 2 := by
        rw [japaneseBracket_def, Real.norm_eq_abs, Real.sq_sqrt (by positivity)]
      rw [hbr_sq, ← Real.rpow_natCast (japaneseBracket ξ) 2, ← Real.rpow_mul hbr_pos.le,
        Nat.cast_ofNat]
      have hconv_sq : ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2 ≤
          C0 ^ 2 * japaneseBracket ξ ^ (-2 * (N : ℝ)) := by
        calc
          ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2
              ≤ (C0 * japaneseBracket ξ ^ (-(N : ℝ))) ^ 2 := by gcongr; exact hC0 ξ hξ
          _ = C0 ^ 2 * (japaneseBracket ξ ^ (-(N : ℝ))) ^ 2 := by ring
          _ = C0 ^ 2 * japaneseBracket ξ ^ (-2 * (N : ℝ)) := by
                rw [← Real.rpow_natCast (japaneseBracket ξ ^ (-(N : ℝ))) 2,
                  ← Real.rpow_mul hbr_pos.le]; congr 2; norm_num; ring
      have hexp_le : 2 * s + -2 * (N : ℝ) ≤ -2 := by linarith
      calc
        japaneseBracket ξ ^ (2 * s) * ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2
            ≤ japaneseBracket ξ ^ (2 * s) * (C0 ^ 2 * japaneseBracket ξ ^ (-2 * (N : ℝ))) := by
              gcongr
        _ = C0 ^ 2 * japaneseBracket ξ ^ (2 * s + -2 * (N : ℝ)) := by
              rw [mul_left_comm, ← Real.rpow_add hbr_pos]
        _ ≤ C0 ^ 2 * japaneseBracket ξ ^ (-2 : ℝ) := by
              gcongr
    · -- On `(0, 1]`
      exact ((hW_cont.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · -- On `(1, ∞)`
      let M2 : ℝ := max 1 ((2 : ℝ) ^ s) * C1 ^ 2
      have hIoi : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * s - 2 * lam - 2)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
      refine (hIoi.const_mul M2).mono' (hW_cont.norm.pow 2).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_
      have hξ1 : 1 < ξ := hξ
      have hξ0 : 0 < ξ := lt_trans zero_lt_one hξ1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [W]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        mul_pow, ← Real.rpow_two ((1 + |ξ| ^ 2) ^ (s / 2)), ← Real.rpow_mul (by positivity),
        show s / 2 * 2 = s by ring, sq_abs]
      have hbr_le : (1 + ξ ^ 2) ^ s ≤ max 1 ((2 : ℝ) ^ s) * ξ ^ (2 * s) := by
        have hsq : ξ ^ (2 * s) = (ξ ^ 2) ^ s := by
          have h2' : ξ ^ 2 = ξ ^ (2 : ℝ) := (Real.rpow_natCast ξ 2).symm
          rw [h2', ← Real.rpow_mul hξ0.le]
        by_cases hs0 : 0 ≤ s
        · calc
            (1 + ξ ^ 2) ^ s ≤ (2 * ξ ^ 2) ^ s :=
              Real.rpow_le_rpow (by positivity) (by nlinarith) hs0
            _ = (2 : ℝ) ^ s * (ξ ^ 2) ^ s := Real.mul_rpow zero_le_two (sq_nonneg ξ)
            _ ≤ max 1 ((2 : ℝ) ^ s) * ξ ^ (2 * s) := by
                rw [← hsq]
                exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ0.le _)
        · push Not at hs0
          have h1 : (1 + ξ ^ 2) ^ s ≤ (ξ ^ 2) ^ s :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero hξ0.ne') (by linarith) hs0.le
          rw [← hsq] at h1
          calc
            (1 + ξ ^ 2) ^ s ≤ ξ ^ (2 * s) := h1
            _ = 1 * ξ ^ (2 * s) := (one_mul _).symm
            _ ≤ max 1 ((2 : ℝ) ^ s) * ξ ^ (2 * s) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ0.le _)
      have hconv_sq : ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2 ≤ C1 ^ 2 * ξ ^ (-2 * lam - 2) := by
        calc
          ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2
              ≤ (C1 * ξ ^ (-lam - 1)) ^ 2 := by gcongr; exact hC1 ξ hξ1.le
          _ = C1 ^ 2 * (ξ ^ (-lam - 1)) ^ 2 := by ring
          _ = C1 ^ 2 * ξ ^ (-2 * lam - 2) := by
                rw [← Real.rpow_natCast (ξ ^ (-lam - 1)) 2, ← Real.rpow_mul hξ0.le]
                congr 2; norm_num; ring
      have hpow_split : ξ ^ (2 * s - 2 * lam - 2) = ξ ^ (2 * s) * ξ ^ (-2 * lam - 2) := by
        rw [← Real.rpow_add hξ0]; congr 1; ring
      dsimp [M2]
      rw [hpow_split]
      calc
        (1 + ξ ^ 2) ^ s * ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2
            ≤ (max 1 ((2 : ℝ) ^ s) * ξ ^ (2 * s)) * (C1 ^ 2 * ξ ^ (-2 * lam - 2)) := by
              gcongr
        _ = max 1 ((2 : ℝ) ^ s) * C1 ^ 2 * (ξ ^ (2 * s) * ξ ^ (-2 * lam - 2)) := by ring
  refine ⟨hW_memLp.toLp W, ?_⟩
  ext η
  rw [MeasureTheory.Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    fourier_smul_xPlusI0Tempered_apply hlam χ]
  refine integral_congr_ae (hW_memLp.coeFn_toLp.mono fun ξ hξ ↦ ?_)
  have htemp : (fun y : ℝ ↦ (((1 + ‖y‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  dsimp only
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply htemp]
  dsimp [W]; ring

/-- For `λ < 0`, `λ + 1/2 ≤ s`, and `χ : 𝓢(ℝ, ℂ)` with `χ 0 = 1`,
`χ · (x + i0)^λ ∉ H^s(ℝ)`. -/
theorem not_memSobolev_smul_xPlusI0Tempered_of_ge {lam s : ℝ} (hlam : lam < 0)
    (hs : lam + 1 / 2 ≤ s) {χ : 𝓢(ℝ, ℂ)} (hχ0 : χ 0 = 1) :
    ¬ (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ χ x)
      (xPlusI0Tempered lam)).MemSobolev s 2 := by
  intro hmem
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier] at hmem
  obtain ⟨g, hg⟩ := hmem
  let W : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * fourierConvXPlusI0Fun lam χ ξ
  have hbr_s_cont : Continuous (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
        Or.inl (by dsimp; positivity : ((fun _ : ℝ ↦ (1 : ℝ)) + (fun a : ℝ ↦ ‖a‖) ^ 2) x ≠ 0))
  have hW_poly : IsPolyLocInt W := by
    obtain ⟨hmeas, M, hM⟩ := isPolyLocInt_fourierConvXPlusI0Fun hlam χ
    let M' : ℕ := M + Nat.ceil (max 0 s) + 1
    have hbr_cont : Continuous (japaneseBracket : ℝ → ℝ) := continuous_japaneseBracket
    refine ⟨hbr_s_cont.aestronglyMeasurable.mul hmeas, M',
      hM.mono' ((hbr_s_cont.aestronglyMeasurable.mul hmeas).norm.mul
        ((hbr_cont.rpow_const fun _ ↦ Or.inl (japaneseBracket_pos _).ne').aestronglyMeasurable))
        (Filter.Eventually.of_forall fun ξ ↦ ?_)⟩
    have hbr_pos : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
    have hbr1 : 1 ≤ japaneseBracket ξ := one_le_japaneseBracket ξ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hbr_pos.le _))]
    dsimp [W]
    have hbr_sq : 1 + |ξ| ^ 2 = japaneseBracket ξ ^ 2 := by
      rw [japaneseBracket_def, Real.norm_eq_abs, Real.sq_sqrt (by positivity)]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), hbr_sq,
      ← Real.rpow_natCast (japaneseBracket ξ) 2, ← Real.rpow_mul hbr_pos.le,
      show ((2 : ℕ) : ℝ) * (s / 2) = s by norm_num; ring]
    have hs_le : s ≤ (Nat.ceil (max 0 s) : ℝ) := le_trans (le_max_right 0 s) (Nat.le_ceil _)
    have hM_le : s - (M' : ℝ) ≤ -(M : ℝ) := by dsimp [M']; push_cast; linarith
    calc
      japaneseBracket ξ ^ s * ‖fourierConvXPlusI0Fun lam χ ξ‖ * japaneseBracket ξ ^ (-(M' : ℝ))
          = ‖fourierConvXPlusI0Fun lam χ ξ‖ *
              (japaneseBracket ξ ^ s * japaneseBracket ξ ^ (-(M' : ℝ))) := by ring
      _ = ‖fourierConvXPlusI0Fun lam χ ξ‖ * japaneseBracket ξ ^ (s - (M' : ℝ)) := by
            rw [← Real.rpow_add hbr_pos, sub_eq_add_neg]
      _ ≤ ‖fourierConvXPlusI0Fun lam χ ξ‖ * japaneseBracket ξ ^ (-(M : ℝ)) := by
            gcongr
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] W := by
    refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq g
      hW_poly.locallyIntegrable fun η ↦ ?_
    rw [← hg, TemperedDistribution.smulLeftCLM_apply_apply,
      fourier_smul_xPlusI0Tempered_apply hlam χ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have htemp : (fun y : ℝ ↦ (((1 + ‖y‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply htemp]
    dsimp [W]; ring
  have hW_memLp : MemLp W 2 volume := (Lp.memLp g).ae_eq hg_ae
  have hW_sq_int : Integrable (fun ξ : ℝ ↦ ‖W ξ‖ ^ 2) volume := by
    simpa using hW_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
  obtain ⟨R₀, c₀, hR₀1, hc₀, hlb⟩ := lower_bound_fourierConvXPlusI0Fun hlam hχ0
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀1
  let m : ℝ := min 1 ((2 : ℝ) ^ s)
  have hm_pos : 0 < m := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two s)
  have hIoi_int : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (2 * s - 2 * lam - 2)) (Set.Ioi R₀) := by
    refine ((hW_sq_int.integrableOn (s := Set.Ioi R₀)).const_mul (m * c₀ ^ 2)⁻¹).mono'
      ((continuous_id.measurable.pow_const _).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_
    have hξR : R₀ < ξ := hξ
    have hξ0 : 0 < ξ := lt_trans hR₀_pos hξR
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    have hm_le : m * ξ ^ (2 * s) ≤ (1 + ξ ^ 2) ^ s := by
      have hsq : ξ ^ (2 * s) = (ξ ^ 2) ^ s := by
        have h2' : ξ ^ 2 = ξ ^ (2 : ℝ) := (Real.rpow_natCast ξ 2).symm
        rw [h2', ← Real.rpow_mul hξ0.le]
      by_cases hs0 : 0 ≤ s
      · calc
          m * ξ ^ (2 * s) ≤ 1 * ξ ^ (2 * s) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hξ0.le _)
          _ = (ξ ^ 2) ^ s := by rw [one_mul, hsq]
          _ ≤ (1 + ξ ^ 2) ^ s := Real.rpow_le_rpow (sq_nonneg ξ) (by linarith) hs0
      · push Not at hs0
        calc
          m * ξ ^ (2 * s) ≤ (2 : ℝ) ^ s * (ξ ^ 2) ^ s := by
            rw [← hsq]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hξ0.le _)
          _ = (2 * ξ ^ 2) ^ s := (Real.mul_rpow zero_le_two (sq_nonneg ξ)).symm
          _ ≤ (1 + ξ ^ 2) ^ s :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hs0.le
    have hW_lb : m * c₀ ^ 2 * ξ ^ (2 * s - 2 * lam - 2) ≤ ‖W ξ‖ ^ 2 := by
      dsimp [W]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        mul_pow, ← Real.rpow_two ((1 + |ξ| ^ 2) ^ (s / 2)),
        ← Real.rpow_mul (by positivity), show s / 2 * 2 = s by ring, sq_abs]
      have hconv_sq : c₀ ^ 2 * ξ ^ (-2 * lam - 2) ≤ ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2 := by
        calc
          c₀ ^ 2 * ξ ^ (-2 * lam - 2) = (c₀ * ξ ^ (-lam - 1)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (ξ ^ (-lam - 1)) 2, ← Real.rpow_mul hξ0.le]
            congr 2; norm_num; ring
          _ ≤ ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2 := by gcongr; exact hlb ξ hξR.le
      have hpow_split : ξ ^ (2 * s - 2 * lam - 2) = ξ ^ (2 * s) * ξ ^ (-2 * lam - 2) := by
        rw [← Real.rpow_add hξ0]; congr 1; ring
      rw [hpow_split]
      calc
        m * c₀ ^ 2 * (ξ ^ (2 * s) * ξ ^ (-2 * lam - 2))
            = (m * ξ ^ (2 * s)) * (c₀ ^ 2 * ξ ^ (-2 * lam - 2)) := by ring
        _ ≤ (1 + ξ ^ 2) ^ s * ‖fourierConvXPlusI0Fun lam χ ξ‖ ^ 2 := by gcongr
    have hmc_pos : 0 < m * c₀ ^ 2 := mul_pos hm_pos (sq_pos_of_ne_zero hc₀.ne')
    calc
      ξ ^ (2 * s - 2 * lam - 2) = (m * c₀ ^ 2)⁻¹ * (m * c₀ ^ 2 * ξ ^ (2 * s - 2 * lam - 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hmc_pos.ne', one_mul]
      _ ≤ (m * c₀ ^ 2)⁻¹ * ‖W ξ‖ ^ 2 := by gcongr
  rw [integrableOn_Ioi_rpow_iff hR₀_pos] at hIoi_int
  linarith

/-- **Remark `\ref{rem:HsPrpoertiesOfPseudofunctions}` (a)** (`Section 2`, line 259):
For `λ < 0`, `(x + i0)^λ ∈ H^s_{\mathrm{loc}}(\mathbb{R})` if and only if `s < λ + 1/2`. -/
theorem rem_HsPropertiesOfPseudofunctions_a {lam s : ℝ} (hlam : lam < 0) :
    MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ↔
      s < lam + 1 / 2 := by
  rw [← memSobolevLoc_iff_memDistributionSobolevLoc]
  constructor
  · intro hloc
    by_contra hnot
    push Not at hnot
    obtain ⟨f, hf_smooth, _, hf_eq1, hf_supp, _⟩ :=
      (isCompact_closedBall (0 : ℝ) 1).exists_contDiff_cutoff isOpen_univ (Set.subset_univ _)
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨f, hf_smooth, hf_supp, fun _ _ ↦ trivial⟩
    have hψ0 : ψ 0 = 1 :=
      Set.mem_singleton_iff.mp
        (Set.mem_preimage.mp (interior_subset (hf_eq1 (Metric.mem_closedBall_self zero_le_one))))
    let χ : 𝓢(ℝ, ℂ) := toSchwartzComplex ψ
    have hχ_eq : (fun x : ℝ ↦ (ψ x : ℂ)) = fun x : ℝ ↦ χ x :=
      funext fun x ↦ by simp [χ]
    have hχ0 : χ 0 = 1 := by simp [χ, hψ0]
    have hmem : (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ χ x)
        (xPlusI0Tempered lam)).MemSobolev s 2 := by
      rw [← hχ_eq]; exact hloc ψ
    exact not_memSobolev_smul_xPlusI0Tempered_of_ge hlam hnot hχ0 hmem
  · intro hs ψ
    let χ : 𝓢(ℝ, ℂ) := toSchwartzComplex ψ
    have hχ_eq : (fun x : ℝ ↦ (ψ x : ℂ)) = fun x : ℝ ↦ χ x :=
      funext fun x ↦ by simp [χ]
    rw [hχ_eq]
    exact memSobolev_smul_xPlusI0Tempered_of_lt hlam hs χ


end PseudofunctionsSobolev1D

end Papers.arxiv_2302_13772
