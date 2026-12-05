module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.MainTheorem
public import PaperLib.Analysis.Fourier.BochnerPlancherel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Antipodal Symmetrization, `L²(ℝ²)` Density Bounds, and Three-Fold Pushforward

Formalization of antipodal symmetrization `g_#`, `L²(ℝ²)` integrability of the radial convolution
density `ρ(‖x‖)`, and bounded complex three-fold pushforward identities (prerequisites for Steps
1–2 of Section 2, lines 136–142) of Lars Becker, *Sharp Fourier extension for functions with
localized support on the circle* (`arXiv:2304.02345`):

1. **Antipodal symmetrization `g_#`** (`symmetrizeAntipodal`):
   `g_#(θ) = √((|g(θ)|^2 + |g(θ + π)|^2)/2)` is nonnegative, `π`-periodic (antipodal), preserves
   `‖g‖_{L^2(0, 2π)}` (`eLpNorm_symmetrizeAntipodal_two_eq`), and preserves localized support in
   `(-ε', ε') + π ℤ` (`symmetrizeAntipodal_eq_zero_of_support`).
2. **`L²(ℝ²)` integrability of `ρ(‖x‖)`** (`integrable_rhoFormula_norm_sq`,
   `memLp_rhoFormula_norm_two`):
   near `r = 1`, `ρ(r) = O(|log|r - 1|| + 1) ∈ L²(0, 3)`, so `x ↦ ρ(‖x‖) ∈ L²(ℝ²)`.
3. **Bounded three-fold pushforward** (`norm_triplePushforward_ae_le_mul_rhoFormula`,
   `integrable_and_memLp_triplePushforward_of_bdd`, `integral_mul_triplePushforward_eq`):
   every bounded measurable `2π`-periodic `H : (Fin 3 → ℝ) → ℂ` satisfies `T H ∈ L¹(ℝ²) ∩ L²(ℝ²)`
   and the complex test-function identity `∫ x, Ψ x * T H x = ∫_{(0, 2π)³} Ψ(sumThree θ) H(θ) dθ`.

## Main declarations

- `Papers.arxiv_2304_02345.symmetrizeAntipodal`
- `Papers.arxiv_2304_02345.symmetrizeAntipodal_add_pi`,
  `Papers.arxiv_2304_02345.symmetrizeAntipodal_add_two_pi`
- `Papers.arxiv_2304_02345.symmetrizeAntipodal_eq_zero_of_support`
- `Papers.arxiv_2304_02345.eLpNorm_symmetrizeAntipodal_two_eq`
- `Papers.arxiv_2304_02345.integrable_rhoFormula_norm_sq`
- `Papers.arxiv_2304_02345.memLp_rhoFormula_norm_two`
- `Papers.arxiv_2304_02345.norm_triplePushforward_ae_le_mul_rhoFormula`
- `Papers.arxiv_2304_02345.integrable_and_memLp_triplePushforward_of_bdd`
- `Papers.arxiv_2304_02345.integral_mul_triplePushforward_eq`

## Source correspondence

In `main.tex`:
- Section 2, definition of `g_#` and pushforward prerequisites for Steps 1–2 (lines 136–142).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2304_02345


/-! ### 1. Antipodal Symmetrization `g_#` -/

/-- Antipodal symmetrization `g_#(θ) = √((|g(θ)|^2 + |g(θ + π)|^2) / 2)`
(`arXiv:2304.02345`, Section 2, line 138). -/
noncomputable def symmetrizeAntipodal (g : ℝ → ℂ) (θ : ℝ) : ℝ :=
  Real.sqrt ((‖g θ‖ ^ 2 + ‖g (θ + Real.pi)‖ ^ 2) / 2)

theorem symmetrizeAntipodal_def (g : ℝ → ℂ) (θ : ℝ) :
    symmetrizeAntipodal g θ = Real.sqrt ((‖g θ‖ ^ 2 + ‖g (θ + Real.pi)‖ ^ 2) / 2) := rfl

theorem symmetrizeAntipodal_nonneg (g : ℝ → ℂ) (θ : ℝ) : 0 ≤ symmetrizeAntipodal g θ :=
  Real.sqrt_nonneg _

/-- Antipodality (`π`-periodicity) of `symmetrizeAntipodal g` for `2π`-periodic `g`. -/
theorem symmetrizeAntipodal_add_pi {g : ℝ → ℂ} (hg : ∀ θ, g (θ + 2 * Real.pi) = g θ) (θ : ℝ) :
    symmetrizeAntipodal g (θ + Real.pi) = symmetrizeAntipodal g θ := by
  dsimp only [symmetrizeAntipodal]
  rw [show θ + Real.pi + Real.pi = θ + 2 * Real.pi by ring, hg θ, add_comm]

/-- `2π`-periodicity of `symmetrizeAntipodal g` for `2π`-periodic `g`. -/
theorem symmetrizeAntipodal_add_two_pi {g : ℝ → ℂ} (hg : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (θ : ℝ) :
    symmetrizeAntipodal g (θ + 2 * Real.pi) = symmetrizeAntipodal g θ := by
  rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring,
    symmetrizeAntipodal_add_pi hg, symmetrizeAntipodal_add_pi hg]

/-- Uniform bound preservation `symmetrizeAntipodal g θ ≤ M` when `‖g θ‖ ≤ M`. -/
theorem symmetrizeAntipodal_le_of_norm_le {g : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ θ, ‖g θ‖ ≤ M) (θ : ℝ) :
    symmetrizeAntipodal g θ ≤ M := by
  dsimp only [symmetrizeAntipodal]
  rw [← Real.sqrt_sq hM]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖g θ‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]; exact hg θ)
  have h2 : ‖g (θ + Real.pi)‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]; exact hg _)
  linarith

@[fun_prop]
theorem measurable_symmetrizeAntipodal {g : ℝ → ℂ} (hg : Measurable g) :
    Measurable (symmetrizeAntipodal g) := by
  unfold symmetrizeAntipodal
  exact Real.continuous_sqrt.measurable.comp
    (((hg.norm.pow_const 2).add
      ((hg.comp (measurable_id.add_const _)).norm.pow_const 2)).div_const 2)

/-- Support localization preservation: if `g` vanishes outside `(-ε', ε') + π ℤ`, then so does
`symmetrizeAntipodal g`. -/
theorem symmetrizeAntipodal_eq_zero_of_support {ε' : ℝ} {g : ℝ → ℂ}
    (hg_supp : ∀ θ, (∀ k : ℤ, ε' ≤ |θ - (k : ℝ) * Real.pi|) → g θ = 0)
    (θ : ℝ) (hnot : ∀ k : ℤ, ε' ≤ |θ - (k : ℝ) * Real.pi|) :
    symmetrizeAntipodal g θ = 0 := by
  dsimp only [symmetrizeAntipodal]
  have h0 : g θ = 0 := hg_supp θ hnot
  have hpi : g (θ + Real.pi) = 0 := by
    refine hg_supp (θ + Real.pi) fun k ↦ ?_
    have heq : θ + Real.pi - (k : ℝ) * Real.pi = θ - ((k - 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [heq]
    exact hnot (k - 1)
  simp [h0, hpi]

private lemma lintegral_Ioo_two_pi_add_pi {f : ℝ → ℝ≥0∞}
    (hf_per : ∀ θ, f (θ + 2 * Real.pi) = f θ) :
    ∫⁻ θ in Ioo 0 (2 * Real.pi), f (θ + Real.pi) = ∫⁻ θ in Ioo 0 (2 * Real.pi), f θ := by
  have hsplit : ∀ (g : ℝ → ℝ≥0∞),
      ∫⁻ x in Ioo 0 (2 * Real.pi), g x =
        (∫⁻ x in Ioo 0 Real.pi, g x) + ∫⁻ x in Ioo Real.pi (2 * Real.pi), g x := by
    intro g
    have hae : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
        (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) : Set ℝ) := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton Real.pi)
        simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx ⊢
        rcases hx with ⟨⟨hx0, hx2pi⟩, h1, h2⟩
        exact mem_singleton_iff.mpr
          (le_antisymm (h2.resolve_right (not_le.mpr hx2pi)) (h1.resolve_left (not_le.mpr hx0)))
      · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
        simp only [Set.mem_sdiff, mem_empty_iff_false] at hx ⊢
        rcases hx with ⟨hxu, hnot⟩
        rcases hxu with ⟨hx0, hxp⟩ | ⟨hxp, hx2pi⟩
        · exact hnot ⟨hx0, by linarith [Real.pi_pos]⟩
        · exact hnot ⟨by linarith [Real.pi_pos], hx2pi⟩
    rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioo 0 Real.pi)
        (h2 : x ∈ Ioo Real.pi (2 * Real.pi)) ↦ lt_asymm h1.2 h2.1)]
  rw [hsplit (fun θ ↦ f (θ + Real.pi)), hsplit f]
  have hp1 : ∫⁻ θ in Ioo 0 Real.pi, f (θ + Real.pi) = ∫⁻ β in Ioo Real.pi (2 * Real.pi), f β := by
    have hmp : MeasurePreserving (Homeomorph.addRight Real.pi) volume volume :=
      measurePreserving_add_right (volume : Measure ℝ) Real.pi
    have hemb := (Homeomorph.addRight Real.pi).measurableEmbedding
    have himg : (Homeomorph.addRight Real.pi) '' Ioo (0 : ℝ) Real.pi =
        Ioo Real.pi (2 * Real.pi) := by
      ext β; simp only [mem_image, Homeomorph.coe_addRight, mem_Ioo]
      exact ⟨fun ⟨θ, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨β - Real.pi, ⟨by linarith, by linarith⟩, sub_add_cancel β Real.pi⟩⟩
    change ∫⁻ θ in Ioo 0 Real.pi, f ((Homeomorph.addRight Real.pi) θ) = _
    rw [← himg, hmp.setLIntegral_comp_emb hemb]
  have hp2 : ∫⁻ θ in Ioo Real.pi (2 * Real.pi), f (θ + Real.pi) = ∫⁻ β in Ioo 0 Real.pi, f β := by
    have hcongr : ∫⁻ θ in Ioo Real.pi (2 * Real.pi), f (θ + Real.pi) =
        ∫⁻ θ in Ioo Real.pi (2 * Real.pi), f (θ - Real.pi) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [show θ + Real.pi = (θ - Real.pi) + 2 * Real.pi by ring, hf_per]
    rw [hcongr]
    have hmp : MeasurePreserving (Homeomorph.addRight (-Real.pi)) volume volume :=
      measurePreserving_add_right (volume : Measure ℝ) (-Real.pi)
    have hemb := (Homeomorph.addRight (-Real.pi)).measurableEmbedding
    have himg : (Homeomorph.addRight (-Real.pi)) '' Ioo Real.pi (2 * Real.pi) =
        Ioo 0 Real.pi := by
      ext β; simp only [mem_image, Homeomorph.coe_addRight, mem_Ioo]
      exact ⟨fun ⟨θ, ⟨h0, h1⟩, hβ⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨β + Real.pi, ⟨by linarith, by linarith⟩, by ring⟩⟩
    change ∫⁻ θ in Ioo Real.pi (2 * Real.pi), f ((Homeomorph.addRight (-Real.pi)) θ) = _
    rw [← himg, hmp.setLIntegral_comp_emb hemb]
  rw [hp1, hp2, add_comm]

/-- `L²(0, 2π)` norm preservation `‖g_#‖_{L²(0, 2π)} = ‖g‖_{L²(0, 2π)}`. -/
theorem eLpNorm_symmetrizeAntipodal_two_eq {g : ℝ → ℂ} (hg_m : Measurable g)
    (hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ) :
    eLpNorm (fun θ ↦ (symmetrizeAntipodal g θ : ℂ)) 2 (volume.restrict (Ioo 0 (2 * Real.pi))) =
      eLpNorm g 2 (volume.restrict (Ioo 0 (2 * Real.pi))) := by
  have hm_s : Measurable fun θ ↦ (symmetrizeAntipodal g θ : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_symmetrizeAntipodal hg_m)
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top,
    eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top]
  · unfold eLpNorm'
    congr 1
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    have hpt : ∀ θ : ℝ, ‖(symmetrizeAntipodal g θ : ℂ)‖ₑ ^ 2 =
        ENNReal.ofReal (1 / 2) * (‖g θ‖ₑ ^ 2 + ‖g (θ + Real.pi)‖ₑ ^ 2) := by
      intro θ
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (symmetrizeAntipodal_nonneg g θ),
        ← ENNReal.ofReal_pow (symmetrizeAntipodal_nonneg g θ)]
      dsimp only [symmetrizeAntipodal]
      rw [Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ofReal_norm]
      norm_num
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (hg_m.eNorm.pow_const 2),
      lintegral_Ioo_two_pi_add_pi (f := fun θ ↦ ‖g θ‖ₑ ^ 2) (fun θ ↦ by simp [hg_per θ]),
      ← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · exact hg_m.aestronglyMeasurable
  · exact hm_s.aestronglyMeasurable

/-! ### 2. `L²(ℝ²)` Integrability of `rhoFormula ‖x‖` -/

private lemma log_sq_le_sixteen_rpow_neg_half {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    (Real.log t) ^ 2 ≤ 16 * t ^ (-(1 / 2 : ℝ)) := by
  rcases le_total 1 t with ht1 | ht1
  · have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_le : Real.log t ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos ht0]
    have hrpow_ge : (1 / 2 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg ht0.le, ← one_div]
      refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht0 _) ?_
      calc
        t ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow ht0.le ht2 (by norm_num)
        _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
    nlinarith [sq_nonneg (Real.log t)]
  · have hq_pos : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht0 _
    have hlog_eq : -Real.log t = 4 * Real.log (t ^ (-(1 / 4 : ℝ))) := by
      rw [Real.log_rpow ht0]; ring
    have hlog_q : Real.log (t ^ (-(1 / 4 : ℝ))) ≤ t ^ (-(1 / 4 : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos hq_pos]
    have hneg_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
    have hsq : (Real.log t) ^ 2 ≤ (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 := by
      nlinarith
    have hrpow_sq : (t ^ (-(1 / 4 : ℝ))) ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1; norm_num
    linarith [show (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * (t ^ (-(1 / 4 : ℝ))) ^ 2 by ring]

private lemma integrableOn_log_sub_one_sq :
    IntegrableOn (fun r : ℝ ↦ (Real.log |r - 1|) ^ 2) (Ioo 0 3) volume := by
  have hmeas : Measurable (fun r : ℝ ↦ (Real.log |r - 1|) ^ 2) :=
    (Real.measurable_log.comp
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable).pow_const 2
  have hdom_l : IntegrableOn (fun r : ℝ ↦ 16 * (1 - r) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) volume := by
    have h1 := ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).const_mul 16
    refine ⟨((measurable_const.mul ((measurable_const.sub measurable_id).pow_const
      (-(1 / 2 : ℝ)))).aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have himg1 : (Homeomorph.neg ℝ) '' Ioo (0 : ℝ) 1 = Ioo (-1) 0 := by
      ext y; simp only [mem_image, Homeomorph.coe_neg, mem_Ioo]
      exact ⟨fun ⟨r, ⟨h0, h1⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
    have himg2 : (Homeomorph.addRight (1 : ℝ)) '' Ioo (-1 : ℝ) 0 = Ioo 0 1 := by
      ext y; simp only [mem_image, Homeomorph.coe_addRight, mem_Ioo]
      exact ⟨fun ⟨r, ⟨h0, h1⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨y - 1, ⟨by linarith, by linarith⟩, sub_add_cancel y 1⟩⟩
    have hmp1 : MeasurePreserving (Homeomorph.neg ℝ) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hmp2 : MeasurePreserving (Homeomorph.addRight (1 : ℝ)) volume volume :=
      measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
    have hemb1 := (Homeomorph.neg ℝ).measurableEmbedding
    have hemb2 := (Homeomorph.addRight (1 : ℝ)).measurableEmbedding
    have hrew : ∫⁻ r in Ioo (0 : ℝ) 1, ‖16 * (1 - r) ^ (-(1 / 2 : ℝ))‖ₑ =
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ‖16 * ((Homeomorph.addRight (1 : ℝ)) ((Homeomorph.neg ℝ) r)) ^ (-(1 / 2 : ℝ))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      simp [sub_eq_add_neg, add_comm]
    have hstep1 := hmp1.setLIntegral_comp_emb hemb1
      (f := fun y ↦ ‖16 * ((Homeomorph.addRight (1 : ℝ)) y) ^ (-(1 / 2 : ℝ))‖ₑ) (s := Ioo (0 : ℝ) 1)
    have hstep2 := hmp2.setLIntegral_comp_emb hemb2
      (f := fun z ↦ ‖16 * z ^ (-(1 / 2 : ℝ))‖ₑ) (s := Ioo (-1 : ℝ) 0)
    rw [hrew, hstep1, himg1, hstep2, himg2]
    exact h1.2
  have hdom_r : IntegrableOn (fun r : ℝ ↦ 16 * (r - 1) ^ (-(1 / 2 : ℝ))) (Ioo 1 3) volume := by
    have h1 := ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 2)).mpr
      (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).const_mul 16
    refine ⟨((measurable_const.mul ((measurable_id.sub measurable_const).pow_const
      (-(1 / 2 : ℝ)))).aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have himg : (Homeomorph.addRight (-1 : ℝ)) '' Ioo (1 : ℝ) 3 = Ioo 0 2 := by
      ext y; simp only [mem_image, Homeomorph.coe_addRight, mem_Ioo]
      exact ⟨fun ⟨r, ⟨h0, h1⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨y + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hmp : MeasurePreserving (Homeomorph.addRight (-1 : ℝ)) volume volume :=
      measurePreserving_add_right (volume : Measure ℝ) (-1 : ℝ)
    have hemb := (Homeomorph.addRight (-1 : ℝ)).measurableEmbedding
    have hrew : ∫⁻ r in Ioo (1 : ℝ) 3, ‖16 * (r - 1) ^ (-(1 / 2 : ℝ))‖ₑ =
        ∫⁻ r in Ioo (1 : ℝ) 3,
          ‖16 * ((Homeomorph.addRight (-1 : ℝ)) r) ^ (-(1 / 2 : ℝ))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      simp [sub_eq_add_neg]
    have hstep := hmp.setLIntegral_comp_emb hemb
      (f := fun z ↦ ‖16 * z ^ (-(1 / 2 : ℝ))‖ₑ) (s := Ioo (1 : ℝ) 3)
    rw [hrew, hstep, himg]
    exact h1.2
  have hint_l : IntegrableOn (fun r : ℝ ↦ (Real.log |r - 1|) ^ 2) (Ioo 0 1) volume := by
    refine hdom_l.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rcases hr with ⟨hr0, hr1⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), abs_of_neg (by linarith),
      show -(r - 1) = 1 - r by ring]
    exact log_sq_le_sixteen_rpow_neg_half (by linarith) (by linarith)
  have hint_r : IntegrableOn (fun r : ℝ ↦ (Real.log |r - 1|) ^ 2) (Ioo 1 3) volume := by
    refine hdom_r.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rcases hr with ⟨hr1, hr3⟩
    rw [Real.norm_of_nonneg (sq_nonneg _), abs_of_pos (by linarith)]
    exact log_sq_le_sixteen_rpow_neg_half (by linarith) (by linarith)
  have hunion : Ioo (0 : ℝ) 3 = Ioo 0 1 ∪ {1} ∪ Ioo 1 3 := by
    ext r; simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨h0, h3⟩
      rcases lt_trichotomy r 1 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨h0, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hgt, h3⟩
    · rintro ((⟨h0, h1⟩ | rfl) | ⟨h1, h3⟩) <;> constructor <;> linarith
  rw [hunion]
  exact (hint_l.union (IntegrableOn.of_measure_zero (measure_singleton 1))).union hint_r

private lemma rhoFormula_le_six_log_add_1000 (r : ℝ) :
    rhoFormula r ≤ 6 * max 0 (-Real.log |r - 1|) + 1000 := by
  by_cases hmem : 0 < r ∧ r < 3 ∧ r ≠ 1
  · rcases hmem with ⟨hr0, hr3, hr1⟩
    by_cases hnear : |r - 1| ≤ 1 / 10
    · set t := |r - 1|
      have ht0 : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hr1)
      have hasy := asymptotics_rhoFormula hnear hr1
      rw [abs_sub_comm 1 r] at hasy
      have hrho_le : rhoFormula r ≤
          -6 * Real.log t + 12 * Real.log 2 - 22 * t * Real.log t + 23 * t := by
        linarith [(abs_le.mp hasy).2]
      have ht_log_le : t * (-Real.log t) ≤ 1 := by
        rw [← Real.log_inv]
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
        have : t * (t⁻¹ - 1) ≤ 1 := by rw [mul_sub, mul_inv_cancel₀ ht0.ne', mul_one]; linarith
        exact (mul_le_mul_of_nonneg_left hle ht0.le).trans this
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hmax_ge : -Real.log t ≤ max 0 (-Real.log t) := le_max_right 0 _
      nlinarith [sq_nonneg t]
    · push Not at hnear
      have h1000 : rhoFormula r ≤ 1000 := by
        rcases lt_or_gt_of_ne hr1 with hlt | hgt
        · have hr_lt : r < 9 / 10 := by rw [abs_of_neg (by linarith)] at hnear; linarith
          calc
            rhoFormula r ≤ 8 * Real.pi / ((1 - r) * Real.sqrt ((1 - r) * (3 + r))) :=
              rhoFormula_le_of_lt_one hr0 hlt
            _ ≤ 8 * 4 / ((1 / 10) * (1 / 2)) := by
              have hden : (1 / 10 : ℝ) * (1 / 2) ≤ (1 - r) * Real.sqrt ((1 - r) * (3 + r)) := by
                have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt ((1 - r) * (3 + r)) := by
                  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
                    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                  exact Real.sqrt_le_sqrt (by nlinarith)
                nlinarith
              refine div_le_div₀ (by positivity) (by linarith [Real.pi_lt_four])
                (by norm_num) hden
            _ ≤ 1000 := by norm_num
        · have hr_gt : 11 / 10 < r := by rw [abs_of_pos (by linarith)] at hnear; linarith
          calc
            rhoFormula r ≤ 8 * Real.pi / ((r - 1) * Real.sqrt ((r - 1) * (3 + r))) :=
              rhoFormula_le_of_gt_one hgt hr3
            _ ≤ 8 * 4 / ((1 / 10) * (1 / 2)) := by
              have hden : (1 / 10 : ℝ) * (1 / 2) ≤ (r - 1) * Real.sqrt ((r - 1) * (3 + r)) := by
                have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt ((r - 1) * (3 + r)) := by
                  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
                    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
                  exact Real.sqrt_le_sqrt (by nlinarith)
                nlinarith
              refine div_le_div₀ (by positivity) (by linarith [Real.pi_lt_four])
                (by norm_num) hden
            _ ≤ 1000 := by norm_num
      linarith [le_max_left (0 : ℝ) (-Real.log |r - 1|)]
  · rw [rhoFormula_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hmem)]
    linarith [le_max_left (0 : ℝ) (-Real.log |r - 1|)]

private lemma measurable_rhoFormula_local : Measurable rhoFormula := by
  have hrho_eq : rhoFormula = fun r : ℝ ↦
      if 0 < r ∧ r < 3 ∧ r ≠ 1 then
        (triplePushforwardENNReal (fun _ ↦ 1) (WithLp.toLp 2 ![r, 0])).toReal
      else 0 := by
    ext r; split_ifs with h
    · have hnorm : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
        have hsq : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)), h.1]
      have h1 := triplePushforwardENNReal_one_eq_rhoFormula
        (x := (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)))
        (hnorm.symm ▸ h.1) (hnorm.symm ▸ h.2.1) (hnorm.symm ▸ h.2.2)
      rw [hnorm] at h1
      rw [h1, ENNReal.toReal_ofReal (rhoFormula_nonneg r)]
    · rw [rhoFormula_def, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
  have hpt_meas : Measurable fun r : ℝ ↦
      (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_id
    · exact measurable_const
  rw [hrho_eq]
  refine Measurable.ite ?_ ((measurable_triplePushforwardENNReal measurable_const).comp
    hpt_meas).ennreal_toReal measurable_const
  exact (measurableSet_Ioi (a := (0 : ℝ))).inter
    ((measurableSet_Iio (a := (3 : ℝ))).inter (measurableSet_singleton (1 : ℝ)).compl)

/-- `x ↦ ρ(‖x‖)²` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_rhoFormula_norm_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ rhoFormula ‖x‖ ^ 2) volume := by
  have hm_r : Measurable rhoFormula := measurable_rhoFormula_local
  have hm_x : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ rhoFormula ‖x‖ ^ 2 :=
    (hm_r.comp continuous_norm.measurable).pow_const 2
  refine ⟨hm_x.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let e2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  have hmp : MeasurePreserving e2ToComplex.symm volume volume := e2ToComplex.symm.measurePreserving
  have hm_enn : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖rhoFormula ‖x‖ ^ 2‖ₑ := hm_x.eNorm
  rw [(hmp.lintegral_comp hm_enn).symm, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod]
  · simp only [smul_eq_mul]
    have hrad : ∀ r : ℝ, 0 < r →
        (∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            ‖rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2‖ₑ) =
        ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal r * ENNReal.ofReal (rhoFormula r ^ 2)) := by
      intro r hr
      have hcongr : ∀ φ : ℝ,
          ENNReal.ofReal r *
            ‖rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2‖ₑ =
          ENNReal.ofReal r * ENNReal.ofReal (rhoFormula r ^ 2) := by
        intro φ
        have hn : ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ = r := by
          rw [e2ToComplex.symm.norm_map, Complex.norm_polarCoord_symm, abs_of_pos hr]
        rw [hn, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [hcongr]
      rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, two_mul, mul_comm]
    have hsplit_r : ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            ‖rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2‖ₑ =
        ∫⁻ r in Ioo (0 : ℝ) 3, ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal r * ENNReal.ofReal (rhoFormula r ^ 2)) := by
      have hzero_ge3 : ∫⁻ r in Ici (3 : ℝ),
          ∫⁻ φ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r *
              ‖rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2‖ₑ = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ici fun r hr ↦ ?_
        have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
        rw [hrad r hr0, rhoFormula_def,
          ite_eq_right_iff.mpr (fun h' ↦ False.elim (not_lt.mpr hr h'.2.1))]
        simp
      have hunion_r : Ioi (0 : ℝ) = Ioo 0 3 ∪ Ici 3 := by
        ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        exact ⟨fun h0 ↦ (lt_or_ge r 3).imp (fun h3 ↦ ⟨h0, h3⟩) id,
          fun h ↦ h.elim And.left (lt_of_lt_of_le (by norm_num))⟩
      rw [hunion_r, lintegral_union measurableSet_Ici
        (Set.disjoint_left.mpr fun r (h1 : r ∈ Ioo 0 3) (h2 : r ∈ Ici 3) ↦ not_lt.mpr h2 h1.2),
        hzero_ge3, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hrad r hr.1
    rw [hsplit_r, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hdom_int : IntegrableOn (fun r : ℝ ↦ 3 * (72 * (Real.log |r - 1|) ^ 2 + 2000000))
        (Ioo 0 3) volume :=
      ((integrableOn_log_sub_one_sq.const_mul 72).add
        (integrableOn_const (hs := by simp))).const_mul 3
    have hle_dom : ∫⁻ r in Ioo (0 : ℝ) 3, ENNReal.ofReal r * ENNReal.ofReal (rhoFormula r ^ 2) ≤
        ∫⁻ r in Ioo (0 : ℝ) 3, ‖3 * (72 * (Real.log |r - 1|) ^ 2 + 2000000)‖ₑ := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      rw [← ENNReal.ofReal_mul hr.1.le, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrho_nn : 0 ≤ rhoFormula r := rhoFormula_nonneg r
      have hrho_ub := rhoFormula_le_six_log_add_1000 r
      have hsq1 : rhoFormula r ^ 2 ≤ (6 * max 0 (-Real.log |r - 1|) + 1000) ^ 2 := by nlinarith
      have hmax_sq : (max 0 (-Real.log |r - 1|)) ^ 2 ≤ (Real.log |r - 1|) ^ 2 := by
        rcases le_total 0 (-Real.log |r - 1|) with h | h
        · rw [max_eq_right h]; ring_nf; exact le_rfl
        · rw [max_eq_left h]; simp [sq_nonneg]
      have hsq2 : (6 * max 0 (-Real.log |r - 1|) + 1000) ^ 2 ≤
          72 * (Real.log |r - 1|) ^ 2 + 2000000 := by
        nlinarith [sq_nonneg (6 * max 0 (-Real.log |r - 1|) - 1000)]
      nlinarith [hr.1, hr.2, sq_nonneg (rhoFormula r)]
    exact lt_of_le_of_lt hle_dom hdom_int.2
  · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hm_enn.comp (e2ToComplex.symm.continuous.comp
        (Complex.equivRealProdCLM.symm.continuous.comp
          continuous_polarCoord_symm)).measurable)).aemeasurable

/-- `x ↦ ρ(‖x‖)` belongs to `L²(ℝ²)`. -/
theorem memLp_rhoFormula_norm_two :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ rhoFormula ‖x‖) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_rhoFormula_local.comp continuous_norm.measurable).aestronglyMeasurable).mpr ?_
  exact integrable_rhoFormula_norm_sq.congr
    (ae_of_all _ fun x ↦ by simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs])

/-! ### 3. Bounded Three-Fold Pushforward and Plancherel Identity -/

/-- Almost-everywhere pointwise bound `‖T H x‖ ≤ M * ρ(‖x‖)` for a bounded measurable
`2π`-periodic function `H : (Fin 3 → ℝ) → ℂ`. -/
theorem norm_triplePushforward_ae_le_mul_rhoFormula {H : (Fin 3 → ℝ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH_bdd : ∀ θ, ‖H θ‖ ≤ M) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2), ‖triplePushforward H x‖ ≤ M * rhoFormula ‖x‖ := by
  filter_upwards [triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hx
  have hm_rhs : Measurable fun t : ℝ ↦
      if ‖x - circlePoint t‖ < 2 then
        ((1 : ℝ≥0∞) + 1) * ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹
      else 0 := by
    have hdiff_m : Measurable fun t : ℝ ↦ x - circlePoint t :=
      measurable_const.sub continuous_circlePoint.measurable
    refine Measurable.ite (measurableSet_Iio.preimage (continuous_norm.measurable.comp hdiff_m))
      (measurable_const.mul (ENNReal.measurable_ofReal.comp
        ((measurable_twoCircleJacobian.comp hdiff_m).inv))) measurable_const
  have h1 : triplePushforwardENNReal (fun θ ↦ ‖H θ‖ₑ) x ≤
      ENNReal.ofReal M * triplePushforwardENNReal (fun _ ↦ 1) x := by
    rw [triplePushforwardENNReal_def, triplePushforwardENNReal_def,
      ← lintegral_const_mul _ hm_rhs]
    refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
    split_ifs with hlt
    · have ha1 : ‖H ![twoCircleAngleMinus (x - circlePoint t),
          twoCircleAnglePlus (x - circlePoint t), t]‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hH_bdd _)
      have ha2 : ‖H ![twoCircleAnglePlus (x - circlePoint t),
          twoCircleAngleMinus (x - circlePoint t), t]‖ₑ ≤ ENNReal.ofReal M := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hH_bdd _)
      calc
        (‖H ![twoCircleAngleMinus (x - circlePoint t),
              twoCircleAnglePlus (x - circlePoint t), t]‖ₑ +
            ‖H ![twoCircleAnglePlus (x - circlePoint t),
              twoCircleAngleMinus (x - circlePoint t), t]‖ₑ) *
            ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹
          ≤ (ENNReal.ofReal M + ENNReal.ofReal M) *
              ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹ :=
            mul_le_mul_of_nonneg_right (add_le_add ha1 ha2) zero_le
        _ = ENNReal.ofReal M *
              (((1 : ℝ≥0∞) + 1) *
                ENNReal.ofReal (twoCircleJacobian (x - circlePoint t))⁻¹) := by ring
    · simp
  rw [hx, ← ENNReal.ofReal_mul hM] at h1
  have hfin : triplePushforwardENNReal (fun θ ↦ ‖H θ‖ₑ) x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  exact (norm_triplePushforward_le hfin).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hM (rhoFormula_nonneg ‖x‖))))

/-- Every bounded measurable `2π`-periodic function `H : (Fin 3 → ℝ) → ℂ` has
`triplePushforward H ∈ L¹(ℝ²) ∩ L²(ℝ²)`. -/
theorem integrable_and_memLp_triplePushforward_of_bdd {H : (Fin 3 → ℝ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH_m : Measurable H) (hH_per : IsTwoPiPeriodic3 H) (hH_bdd : ∀ θ, ‖H θ‖ ≤ M) :
    Integrable (triplePushforward H) volume ∧ MemLp (triplePushforward H) 2 volume := by
  have hH_L2 : MemLp H 2 (volume.restrict cube2Pi3) := by
    have hfin : volume cube2Pi3 < ⊤ := by
      rw [cube2Pi3_def, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top
    have : Fact (volume cube2Pi3 < ⊤) := ⟨hfin⟩
    exact MemLp.of_bound hH_m.aestronglyMeasurable M (ae_of_all _ hH_bdd)
  have hint := integrable_triplePushforward_of_memLp2 hH_m hH_per hH_L2
  refine ⟨hint.2.1, ?_⟩
  rw [memLp_two_iff_integrable_sq_norm hint.1]
  refine (integrable_rhoFormula_norm_sq.const_mul (M ^ 2)).mono'
    (hint.2.1.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [norm_triplePushforward_ae_le_mul_rhoFormula hM hH_bdd] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : ‖triplePushforward H x‖ ^ 2 ≤ (M * rhoFormula ‖x‖) ^ 2 := by
    nlinarith [norm_nonneg (triplePushforward H x)]
  linarith [show (M * rhoFormula ‖x‖) ^ 2 = M ^ 2 * rhoFormula ‖x‖ ^ 2 by ring]

/-- Complex three-fold pushforward identity for bounded measurable test functions `Ψ : ℝ² → ℂ`:
`∫ x, Ψ x * T H x = ∫_{(0, 2π)³} Ψ(ω(t₁) + ω(t₂) + ω(t₃)) H(t₁, t₂, t₃) dt`. -/
theorem integral_mul_triplePushforward_eq
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hΨ_m : Measurable Ψ) (hΨ_bdd : ∀ x, ‖Ψ x‖ ≤ B)
    {H : (Fin 3 → ℝ) → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH_m : Measurable H) (hH_per : IsTwoPiPeriodic3 H) (hH_bdd : ∀ θ, ‖H θ‖ ≤ M) :
    ∫ x : EuclideanSpace ℝ (Fin 2), Ψ x * triplePushforward H x =
      ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
        ∫ t₃ in Ioo 0 (2 * Real.pi), Ψ (sumThree ![t₁, t₂, t₃]) * H ![t₁, t₂, t₃] := by
  let W : (Fin 3 → ℝ) → ℂ := fun θ ↦ Ψ (sumThree θ) * H θ
  have hsum_m : Measurable sumThree := by
    have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
      funext sumThree_def
    rw [heq]; fun_prop
  have hW_m : Measurable W := (hΨ_m.comp hsum_m).mul hH_m
  have hW_per : IsTwoPiPeriodic3 W := by
    intro θ i
    have hsum_p : sumThree (Function.update θ i (θ i + 2 * Real.pi)) = sumThree θ := by
      fin_cases i <;> simp [sumThree_def]
    simp only [W, hsum_p, hH_per θ i]
  have hW_bdd : ∀ θ, ‖W θ‖ ≤ B * M := fun θ ↦ by
    rw [norm_mul]; exact mul_le_mul (hΨ_bdd _) (hH_bdd _) (norm_nonneg _) hB
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      Ψ x * triplePushforward H x = triplePushforward W x := by
    intro x
    rw [triplePushforward_def, triplePushforward_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    split_ifs with hlt
    · set y := x - circlePoint t
      by_cases hy0' : 0 < ‖y‖
      · have hs1 : sumThree ![twoCircleAngleMinus y, twoCircleAnglePlus y, t] = x := by
          simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [circlePoint_twoCircleAngle_add hy0' hlt]
          exact sub_add_cancel x (circlePoint t)
        have hs2 : sumThree ![twoCircleAnglePlus y, twoCircleAngleMinus y, t] = x := by
          simp only [sumThree_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [add_comm (circlePoint (twoCircleAnglePlus y)),
            circlePoint_twoCircleAngle_add hy0' hlt]
          exact sub_add_cancel x (circlePoint t)
        simp only [W, hs1, hs2]; ring
      · have hy_zero : y = 0 := norm_le_zero_iff.mp (not_lt.mp hy0')
        clear_value y
        subst hy_zero
        simp [twoCircleJacobian_def]
    · simp
  simp_rw [hpt]
  let P₁ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max (W θ).re 0
  let P₂ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max (-(W θ).re) 0
  let P₃ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max (W θ).im 0
  let P₄ : (Fin 3 → ℝ) → ℝ := fun θ ↦ max (-(W θ).im) 0
  have hP1_le : ∀ θ, P₁ θ ≤ B * M := fun θ ↦
    max_le ((le_abs_self _).trans ((Complex.abs_re_le_norm (W θ)).trans (hW_bdd θ)))
      (mul_nonneg hB hM)
  have hP2_le : ∀ θ, P₂ θ ≤ B * M := fun θ ↦
    max_le (((neg_le_abs _).trans (Complex.abs_re_le_norm (W θ))).trans (hW_bdd θ))
      (mul_nonneg hB hM)
  have hP3_le : ∀ θ, P₃ θ ≤ B * M := fun θ ↦
    max_le ((le_abs_self _).trans ((Complex.abs_im_le_norm (W θ)).trans (hW_bdd θ)))
      (mul_nonneg hB hM)
  have hP4_le : ∀ θ, P₄ θ ≤ B * M := fun θ ↦
    max_le (((neg_le_abs _).trans (Complex.abs_im_le_norm (W θ))).trans (hW_bdd θ))
      (mul_nonneg hB hM)
  have hP_fin : ∀ (P : (Fin 3 → ℝ) → ℝ), (∀ θ, 0 ≤ P θ) → (∀ θ, P θ ≤ B * M) →
      ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
        ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (P ![t₁, t₂, t₃]) < ⊤ := by
    intro P hP_nn hP_le
    have hle_c : ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
        ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (P ![t₁, t₂, t₃]) ≤
        ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (B * M))) := by
      refine (setLIntegral_mono'
          (g := fun _ ↦ ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (B * M)))
          measurableSet_Ioo fun t₁ _ ↦ ?_).trans ?_
      · exact (setLIntegral_mono'
            (g := fun _ ↦ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (B * M))
            measurableSet_Ioo fun t₂ _ ↦
          (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (B * M)) measurableSet_Ioo fun t₃ _ ↦
            ENNReal.ofReal_le_ofReal (hP_le _)).trans
            (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm])).trans
          (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm])
      · rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    exact lt_of_le_of_lt hle_c (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)))
  have h1 := integrable_triplePushforward_of_nonneg
    ((Complex.measurable_re.comp hW_m).max measurable_const) (fun _ ↦ le_max_right _ _)
    (fun θ i ↦ by simp only [Function.comp_apply, hW_per θ i])
    (hP_fin P₁ (fun _ ↦ le_max_right _ _) hP1_le)
  have h2 := integrable_triplePushforward_of_nonneg
    ((Complex.measurable_re.comp hW_m).neg.max measurable_const) (fun _ ↦ le_max_right _ _)
    (fun θ i ↦ by simp only [Function.comp_apply, Pi.neg_apply, hW_per θ i])
    (hP_fin P₂ (fun _ ↦ le_max_right _ _) hP2_le)
  have h3 := integrable_triplePushforward_of_nonneg
    ((Complex.measurable_im.comp hW_m).max measurable_const) (fun _ ↦ le_max_right _ _)
    (fun θ i ↦ by simp only [Function.comp_apply, hW_per θ i])
    (hP_fin P₃ (fun _ ↦ le_max_right _ _) hP3_le)
  have h4 := integrable_triplePushforward_of_nonneg
    ((Complex.measurable_im.comp hW_m).neg.max measurable_const) (fun _ ↦ le_max_right _ _)
    (fun θ i ↦ by simp only [Function.comp_apply, Pi.neg_apply, hW_per θ i])
    (hP_fin P₄ (fun _ ↦ le_max_right _ _) hP4_le)
  change (∀ᵐ x, triplePushforward (fun θ ↦ (P₁ θ : ℂ)) x = _) ∧
      Integrable (triplePushforward (fun θ ↦ (P₁ θ : ℂ))) volume ∧
      ∫ x, triplePushforward (fun θ ↦ (P₁ θ : ℂ)) x =
        ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi), (P₁ ![t₁, t₂, t₃] : ℂ) at h1
  change (∀ᵐ x, triplePushforward (fun θ ↦ (P₂ θ : ℂ)) x = _) ∧
      Integrable (triplePushforward (fun θ ↦ (P₂ θ : ℂ))) volume ∧
      ∫ x, triplePushforward (fun θ ↦ (P₂ θ : ℂ)) x =
        ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi), (P₂ ![t₁, t₂, t₃] : ℂ) at h2
  change (∀ᵐ x, triplePushforward (fun θ ↦ (P₃ θ : ℂ)) x = _) ∧
      Integrable (triplePushforward (fun θ ↦ (P₃ θ : ℂ))) volume ∧
      ∫ x, triplePushforward (fun θ ↦ (P₃ θ : ℂ)) x =
        ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi), (P₃ ![t₁, t₂, t₃] : ℂ) at h3
  change (∀ᵐ x, triplePushforward (fun θ ↦ (P₄ θ : ℂ)) x = _) ∧
      Integrable (triplePushforward (fun θ ↦ (P₄ θ : ℂ))) volume ∧
      ∫ x, triplePushforward (fun θ ↦ (P₄ θ : ℂ)) x =
        ∫ t₁ in Ioo 0 (2 * Real.pi), ∫ t₂ in Ioo 0 (2 * Real.pi),
          ∫ t₃ in Ioo 0 (2 * Real.pi), (P₄ ![t₁, t₂, t₃] : ℂ) at h4
  have hW_ae : triplePushforward W =ᵐ[volume]
      fun x ↦ (triplePushforward (fun θ ↦ (P₁ θ : ℂ)) -
          triplePushforward (fun θ ↦ (P₂ θ : ℂ))) x +
        Complex.I * (triplePushforward (fun θ ↦ (P₃ θ : ℂ)) -
          triplePushforward (fun θ ↦ (P₄ θ : ℂ))) x := by
    have hsplit_W : W = ((fun θ ↦ (P₁ θ : ℂ)) + (fun θ ↦ -(P₂ θ : ℂ))) +
        ((Complex.I • (fun θ ↦ (P₃ θ : ℂ))) + -(Complex.I • (fun θ ↦ (P₄ θ : ℂ)))) := by
      ext θ; apply Complex.ext <;> simp [P₁, P₂, P₃, P₄, max_def] <;> split_ifs <;> linarith
    have hp_L2 : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) → (∀ θ, P θ ≤ B * M) →
        MemLp (fun θ ↦ (P θ : ℂ)) 2 (volume.restrict cube2Pi3) := by
      intro P hPm hPnn hPle
      have hfin : volume cube2Pi3 < ⊤ := by
        rw [cube2Pi3_def, volume_pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by
          rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top
      have : Fact (volume cube2Pi3 < ⊤) := ⟨hfin⟩
      exact MemLp.of_bound (Complex.measurable_ofReal.comp hPm).aestronglyMeasurable (B * M)
        (ae_of_all _ fun θ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hPnn θ)]; exact hPle θ)
    have h1L := hp_L2 P₁ ((Complex.measurable_re.comp hW_m).max measurable_const)
      (fun _ ↦ le_max_right _ _) hP1_le
    have h2L := hp_L2 P₂ ((Complex.measurable_re.comp hW_m).neg.max measurable_const)
      (fun _ ↦ le_max_right _ _) hP2_le
    have h3L := hp_L2 P₃ ((Complex.measurable_im.comp hW_m).max measurable_const)
      (fun _ ↦ le_max_right _ _) hP3_le
    have h4L := hp_L2 P₄ ((Complex.measurable_im.comp hW_m).neg.max measurable_const)
      (fun _ ↦ le_max_right _ _) hP4_le
    have hm1 : Measurable (fun θ : Fin 3 → ℝ ↦ (P₁ θ : ℂ)) :=
      Complex.measurable_ofReal.comp ((Complex.measurable_re.comp hW_m).max measurable_const)
    have hm2 : Measurable (fun θ : Fin 3 → ℝ ↦ -(P₂ θ : ℂ)) :=
      (Complex.measurable_ofReal.comp
        ((Complex.measurable_re.comp hW_m).neg.max measurable_const)).neg
    have hm3 : Measurable (fun θ : Fin 3 → ℝ ↦ Complex.I • (P₃ θ : ℂ)) :=
      (Complex.measurable_ofReal.comp
        ((Complex.measurable_im.comp hW_m).max measurable_const)).const_smul Complex.I
    have hm4 : Measurable (fun θ : Fin 3 → ℝ ↦ -(Complex.I • (P₄ θ : ℂ))) :=
      ((Complex.measurable_ofReal.comp
        ((Complex.measurable_im.comp hW_m).neg.max measurable_const)).const_smul Complex.I).neg
    have hae12 := triplePushforward_ae_add
      hm1 (fun θ i ↦ by simp only [P₁, hW_per θ i]) h1L
      hm2 (fun θ i ↦ by simp only [P₂, hW_per θ i]) h2L.neg
    have hae34 := triplePushforward_ae_add
      hm3 (fun θ i ↦ by simp only [P₃, hW_per θ i]) (h3L.const_smul Complex.I)
      hm4 (fun θ i ↦ by simp only [P₄, hW_per θ i]) (h4L.const_smul Complex.I).neg
    have hae_all := triplePushforward_ae_add
      (hm1.add hm2) (fun θ i ↦ by simp only [Pi.add_apply, P₁, P₂, hW_per θ i]) (h1L.add h2L.neg)
      (hm3.add hm4) (fun θ i ↦ by simp only [Pi.add_apply, P₃, P₄, hW_per θ i])
      ((h3L.const_smul Complex.I).add (h4L.const_smul Complex.I).neg)
    filter_upwards [hae12, hae34, hae_all] with x hx12 hx34 hxall
    conv_lhs => rw [hsplit_W]
    refine hxall.trans ?_
    rw [Pi.add_apply, hx12, hx34, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
      show (fun θ ↦ -(P₂ θ : ℂ)) = (-1 : ℂ) • (fun θ ↦ (P₂ θ : ℂ)) from funext fun _ ↦ by simp,
      show (fun θ ↦ Complex.I • (P₃ θ : ℂ)) = Complex.I • (fun θ ↦ (P₃ θ : ℂ)) from rfl,
      show (fun θ ↦ -(Complex.I • (P₄ θ : ℂ))) =
        (-1 : ℂ) • (Complex.I • fun θ ↦ (P₄ θ : ℂ)) from funext fun _ ↦ by simp,
      triplePushforward_smul, triplePushforward_smul,
      triplePushforward_smul, triplePushforward_smul]
    ring
  rw [integral_congr_ae hW_ae,
    integral_add (h1.2.1.sub h2.2.1) ((h3.2.1.sub h4.2.1).const_mul Complex.I)]
  simp only [Pi.sub_apply]
  rw [integral_sub h1.2.1 h2.2.1, integral_const_mul, integral_sub h3.2.1 h4.2.1,
    h1.2.2, h2.2.2, h3.2.2, h4.2.2]
  have hint_3 : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) → (∀ θ, P θ ≤ B * M) →
      ∀ t₁ t₂ : ℝ, IntegrableOn (fun t₃ : ℝ ↦ (P ![t₁, t₂, t₃] : ℂ))
        (Ioo 0 (2 * Real.pi)) volume := by
    intro P hPm hPnn hPle t₁ t₂
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound
      (Complex.measurable_ofReal.comp (hPm.comp (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> [exact measurable_const; exact measurable_const;
          exact measurable_id]))).aestronglyMeasurable
      (B * M) (ae_of_all _ fun t₃ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hPnn _)]; exact hPle _))
  have hint_2 : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) → (∀ θ, P θ ≤ B * M) →
      ∀ t₁ : ℝ, IntegrableOn (fun t₂ : ℝ ↦
        ∫ t₃ in Ioo 0 (2 * Real.pi), (P ![t₁, t₂, t₃] : ℂ)) (Ioo 0 (2 * Real.pi)) volume := by
    intro P hPm hPnn hPle t₁
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ ((2 * Real.pi) * (B * M))
      (ae_of_all _ fun t₂ ↦ ?_))
    · have hm3 : StronglyMeasurable (fun p : ℝ × ℝ ↦ (P ![t₁, p.1, p.2] : ℂ)) :=
        (Complex.measurable_ofReal.comp (hPm.comp (measurable_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact measurable_const; exact measurable_fst;
            exact measurable_snd]))).stronglyMeasurable
      exact (hm3.integral_prod_right'
        (ν := volume.restrict (Ioo 0 (2 * Real.pi)))).aestronglyMeasurable
    · refine (norm_setIntegral_le_of_norm_le_const (C := B * M)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        fun t₃ _ ↦ ?_).trans_eq ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hPnn _)]; exact hPle _
      · simp only [Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
        ring
  have hint_1 : ∀ (P : (Fin 3 → ℝ) → ℝ), Measurable P → (∀ θ, 0 ≤ P θ) → (∀ θ, P θ ≤ B * M) →
      IntegrableOn (fun t₁ : ℝ ↦
        ∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo 0 (2 * Real.pi), (P ![t₁, t₂, t₃] : ℂ))
        (Ioo 0 (2 * Real.pi)) volume := by
    intro P hPm hPnn hPle
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_
      ((2 * Real.pi) * ((2 * Real.pi) * (B * M))) (ae_of_all _ fun t₁ ↦ ?_))
    · have hm23 : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ (P ![q.1.1, q.1.2, q.2] : ℂ)) :=
        (Complex.measurable_ofReal.comp (hPm.comp (measurable_pi_iff.mpr fun i ↦ by
          fin_cases i <;> [exact measurable_fst.comp measurable_fst;
            exact measurable_snd.comp measurable_fst; exact measurable_snd]))).stronglyMeasurable
      exact ((hm23.integral_prod_right'
        (ν := volume.restrict (Ioo 0 (2 * Real.pi)))).integral_prod_right'
        (ν := volume.restrict (Ioo 0 (2 * Real.pi)))).aestronglyMeasurable
    · refine (norm_setIntegral_le_of_norm_le_const (C := (2 * Real.pi) * (B * M))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        fun t₂ _ ↦ ?_).trans_eq ?_
      · refine (norm_setIntegral_le_of_norm_le_const (C := B * M)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
          fun t₃ _ ↦ ?_).trans_eq ?_
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hPnn _)]; exact hPle _
        · simp only [Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
          ring
      · simp only [Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
        ring
  have hi1_0 := hint_1 P₁ ((Complex.measurable_re.comp hW_m).max measurable_const)
    (fun _ ↦ le_max_right _ _) hP1_le
  have hi2_0 := hint_1 P₂ ((Complex.measurable_re.comp hW_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hP2_le
  have hi3_0 := hint_1 P₃ ((Complex.measurable_im.comp hW_m).max measurable_const)
    (fun _ ↦ le_max_right _ _) hP3_le
  have hi4_0 := hint_1 P₄ ((Complex.measurable_im.comp hW_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hP4_le
  rw [← integral_sub hi1_0 hi2_0, ← integral_sub hi3_0 hi4_0, ← integral_const_mul Complex.I]
  have hi12_0 : IntegrableOn (fun t₁ : ℝ ↦
      (∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo 0 (2 * Real.pi), (P₁ ![t₁, t₂, t₃] : ℂ)) -
      ∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo 0 (2 * Real.pi), (P₂ ![t₁, t₂, t₃] : ℂ))
      (Ioo 0 (2 * Real.pi)) volume := hi1_0.sub hi2_0
  have hi34_0 : IntegrableOn (fun t₁ : ℝ ↦ Complex.I *
      ((∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo 0 (2 * Real.pi), (P₃ ![t₁, t₂, t₃] : ℂ)) -
       ∫ t₂ in Ioo 0 (2 * Real.pi), ∫ t₃ in Ioo 0 (2 * Real.pi), (P₄ ![t₁, t₂, t₃] : ℂ)))
      (Ioo 0 (2 * Real.pi)) volume := (hi3_0.sub hi4_0).const_mul Complex.I
  rw [← integral_add hi12_0 hi34_0]
  refine setIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
  have hi1_1 := hint_2 P₁ ((Complex.measurable_re.comp hW_m).max measurable_const)
    (fun _ ↦ le_max_right _ _) hP1_le t₁
  have hi2_1 := hint_2 P₂ ((Complex.measurable_re.comp hW_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hP2_le t₁
  have hi3_1 := hint_2 P₃ ((Complex.measurable_im.comp hW_m).max measurable_const)
    (fun _ ↦ le_max_right _ _) hP3_le t₁
  have hi4_1 := hint_2 P₄ ((Complex.measurable_im.comp hW_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hP4_le t₁
  rw [← integral_sub hi1_1 hi2_1, ← integral_sub hi3_1 hi4_1, ← integral_const_mul Complex.I]
  have hi12_1 : IntegrableOn (fun t₂ : ℝ ↦
      (∫ t₃ in Ioo 0 (2 * Real.pi), (P₁ ![t₁, t₂, t₃] : ℂ)) -
      ∫ t₃ in Ioo 0 (2 * Real.pi), (P₂ ![t₁, t₂, t₃] : ℂ))
      (Ioo 0 (2 * Real.pi)) volume := hi1_1.sub hi2_1
  have hi34_1 : IntegrableOn (fun t₂ : ℝ ↦ Complex.I *
      ((∫ t₃ in Ioo 0 (2 * Real.pi), (P₃ ![t₁, t₂, t₃] : ℂ)) -
       ∫ t₃ in Ioo 0 (2 * Real.pi), (P₄ ![t₁, t₂, t₃] : ℂ)))
      (Ioo 0 (2 * Real.pi)) volume := (hi3_1.sub hi4_1).const_mul Complex.I
  rw [← integral_add hi12_1 hi34_1]
  refine setIntegral_congr_fun measurableSet_Ioo fun t₂ _ ↦ ?_
  have hi1_2 := hint_3 P₁ ((Complex.measurable_re.comp hW_m).max measurable_const)
    (fun _ ↦ le_max_right _ _) hP1_le t₁ t₂
  have hi2_2 := hint_3 P₂ ((Complex.measurable_re.comp hW_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hP2_le t₁ t₂
  have hi3_2 := hint_3 P₃ ((Complex.measurable_im.comp hW_m).max measurable_const)
    (fun _ ↦ le_max_right _ _) hP3_le t₁ t₂
  have hi4_2 := hint_3 P₄ ((Complex.measurable_im.comp hW_m).neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hP4_le t₁ t₂
  rw [← integral_sub hi1_2 hi2_2, ← integral_sub hi3_2 hi4_2, ← integral_const_mul Complex.I]
  have hi12_2 : IntegrableOn (fun t₃ : ℝ ↦ (P₁ ![t₁, t₂, t₃] : ℂ) - (P₂ ![t₁, t₂, t₃] : ℂ))
      (Ioo 0 (2 * Real.pi)) volume := hi1_2.sub hi2_2
  have hi34_2 : IntegrableOn (fun t₃ : ℝ ↦
      Complex.I * ((P₃ ![t₁, t₂, t₃] : ℂ) - (P₄ ![t₁, t₂, t₃] : ℂ)))
      (Ioo 0 (2 * Real.pi)) volume := (hi3_2.sub hi4_2).const_mul Complex.I
  rw [← integral_add hi12_2 hi34_2]
  refine setIntegral_congr_fun measurableSet_Ioo fun t₃ _ ↦ ?_
  apply Complex.ext <;> simp [W, P₁, P₂, P₃, P₄, max_def] <;> split_ifs <;> linarith

end Papers.arxiv_2304_02345
