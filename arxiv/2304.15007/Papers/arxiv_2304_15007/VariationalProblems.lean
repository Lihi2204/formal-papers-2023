module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.VariationalDefs

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Existence, Uniqueness, and Scaling of Weighted Variational Minimizers

This module proves existence, uniqueness, and time-scaling equivalence for minimizers of the
rescaled weighted inertia-energy functional $\mathcal{J}_h$ and its physical counterpart
$\mathcal{F}_h$ (defined in `Papers.arxiv_2304_15007.VariationalDefs`):

* Lemma 2.2 (`\eqref{pb1}`): existence and uniqueness of the rescaled minimizer `ū_h` via
  Tonelli's direct method (`TauCeti.existsUnique_isMinOn_of_strictConvexOn`) in the Hilbert space
  `L²(expWeightMeasure 1)`.
* Lemma 2.3: time-scaling equivalence showing `ȳ_h(t) := ū_h(ht)` uniquely
  minimizes $\mathcal{F}_h$ over $\mathcal{A}_h$.

## Main declarations

* `Papers.arxiv_2304_15007.rescaledMinimizer`, `Papers.arxiv_2304_15007.rescaledMinimizer_zero`,
  `Papers.arxiv_2304_15007.rescaledMinimizer_mem`,
  `Papers.arxiv_2304_15007.w21Rep_rescaledMinimizer`,
  `Papers.arxiv_2304_15007.rescaledMinimizer_isMinOn`,
  `Papers.arxiv_2304_15007.rescaledMinimizer_isMinOn_ereal`,
  `Papers.arxiv_2304_15007.rescaledMinimizer_unique`,
  `Papers.arxiv_2304_15007.existsUnique_rescaledMinimizer`.
* `Papers.arxiv_2304_15007.scale_mem_physicalAdmissibleSet_iff`,
  `Papers.arxiv_2304_15007.invScale_mem_admissibleSet_of_mem`,
  `Papers.arxiv_2304_15007.physicalEnergyVal_scale`,
  `Papers.arxiv_2304_15007.physicalMinimizer`, `Papers.arxiv_2304_15007.physicalMinimizer_def`,
  `Papers.arxiv_2304_15007.physicalMinimizer_eq_scaling`,
  `Papers.arxiv_2304_15007.physicalMinimizer_mem`,
  `Papers.arxiv_2304_15007.w21Rep_physicalMinimizer`,
  `Papers.arxiv_2304_15007.physicalMinimizer_isMinOn`,
  `Papers.arxiv_2304_15007.physicalMinimizer_isMinOn_ereal`,
  `Papers.arxiv_2304_15007.physicalMinimizer_unique`.

## Source correspondence

* `main.tex` (`\eqref{pb1}`, ,
  lines 377–400, 522–596).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### Hilbert-space decomposition and Tonelli existence (Lemma 2.2) -/

section RescaledMinimization

private abbrev WeightedL2 (N : ℕ) := Lp (EuclideanSpace ℝ (Fin N)) 2 (expWeightMeasure 1)

private lemma lp_locInt {N : ℕ} (v : WeightedL2 N) (T : ℝ) :
    IntegrableOn (fun t ↦ v t) (Ioo 0 T) volume :=
  memLp_expWeightMeasure_imp_integrableOn_Ioo (Lp.memLp v) T

private lemma memLp_doublePrimitive {N : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin N))
    (hg : MemLp g 2 (expWeightMeasure 1)) :
    MemLp (w21FromSecondDeriv 0 0 g) 2 (expWeightMeasure 1) :=
  (isAdmissible_w21FromSecondDeriv 0 0 hg).memLp

private lemma lp_norm_sq_eq_integral {N : ℕ} (w : WeightedL2 N) :
    ‖w‖ ^ 2 = ∫ t in Ioi (0 : ℝ), ‖w t‖ ^ 2 * Real.exp (-t) := by
  have h2 : ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
  rw [h2, L2.inner_def, integral_expWeightMeasure_eq]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma norm_doublePrimitive_le {N : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin N))
    (hg : MemLp g 2 (expWeightMeasure 1)) :
    ‖(memLp_doublePrimitive g hg).toLp (w21FromSecondDeriv 0 0 g)‖ ≤ 4 * ‖hg.toLp g‖ := by
  have hg_loc : ∀ T : ℝ, 0 < T → IntegrableOn g (Ioo 0 T) volume :=
    fun T _ ↦ memLp_expWeightMeasure_imp_integrableOn_Ioo hg T
  have hadm := isAdmissible_w21FromSecondDeriv (0 : EuclideanSpace ℝ (Fin N)) 0 hg
  have hL : ‖(memLp_doublePrimitive g hg).toLp (w21FromSecondDeriv 0 0 g)‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ),
        ‖w21Rep (w21FromSecondDeriv (0 : EuclideanSpace ℝ (Fin N)) 0 g) t‖ ^ 2 *
          Real.exp (-t) := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ae_expWeightMeasure_iff.1 (memLp_doublePrimitive g hg).coeFn_toLp,
      ae_eq_w21Rep hadm.isW21Loc] with t ht1 ht2
    rw [ht1, ht2]
  have hR : ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv (w21FromSecondDeriv 0 0 g) t‖ ^ 2 *
      Real.exp (-t) = ‖hg.toLp g‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ae_expWeightMeasure_iff.1 hg.coeFn_toLp,
      w21SecondDeriv_ae_eq_w21FromSecondDeriv (0 : EuclideanSpace ℝ (Fin N)) 0 hg_loc]
      with t ht1 ht2
    rw [ht1, ht2]
  have hbound := hadm.integral_norm_w21Rep_sq_mul_exp_le
  rw [w21TraceZero_w21FromSecondDeriv _ _ hg_loc, w21DerivTraceZero_w21FromSecondDeriv _ _ hg_loc,
    ← hL, hR] at hbound
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hbound
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private lemma intervalIntegral_sub_mul_ae_congr {N : ℕ}
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hae : g₁ =ᵐ[volume.restrict (Ioi 0)] g₂) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (t - s) • g₁ s = ∫ s in (0 : ℝ)..t, (t - s) • g₂ s := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  refine intervalIntegral.integral_congr_ae ?_
  have hsub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioi_self (a := t) (b := 0)) hae
  rw [restrict_Ioo_eq_restrict_Ioc] at hsub
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsub] with s hs hmem
  rw [uIoc_of_le htpos.le] at hmem
  rw [hs hmem]

private lemma w21FromSecondDeriv_ae_congr_Ioi {N : ℕ}
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg₁ : ∀ T : ℝ, 0 < T → IntegrableOn g₁ (Ioo 0 T) volume)
    (hg₂ : ∀ T : ℝ, 0 < T → IntegrableOn g₂ (Ioo 0 T) volume)
    (hae : g₁ =ᵐ[volume.restrict (Ioi 0)] g₂) {t : ℝ} (ht : 0 ≤ t) :
    w21FromSecondDeriv 0 0 g₁ t = w21FromSecondDeriv 0 0 g₂ t := by
  rw [w21FromSecondDeriv_eq_taylor 0 0 hg₁ ht, w21FromSecondDeriv_eq_taylor 0 0 hg₂ ht]
  congr 1
  exact intervalIntegral_sub_mul_ae_congr hae ht

private def doubleIntegralLM (N : ℕ) : WeightedL2 N →ₗ[ℝ] WeightedL2 N where
  toFun v := (memLp_doublePrimitive (fun t ↦ v t) (Lp.memLp v)).toLp
    (w21FromSecondDeriv 0 0 (fun t ↦ v t))
  map_add' u v := by
    refine Lp.ext (ae_expWeightMeasure_iff.2 ?_)
    have h1 := ae_expWeightMeasure_iff.1 (memLp_doublePrimitive _ (Lp.memLp (u + v))).coeFn_toLp
    have h2 := ae_expWeightMeasure_iff.1 (Lp.coeFn_add
      ((memLp_doublePrimitive _ (Lp.memLp u)).toLp (w21FromSecondDeriv 0 0 (fun t ↦ u t)))
      ((memLp_doublePrimitive _ (Lp.memLp v)).toLp (w21FromSecondDeriv 0 0 (fun t ↦ v t))))
    have h3 := ae_expWeightMeasure_iff.1 (memLp_doublePrimitive _ (Lp.memLp u)).coeFn_toLp
    have h4 := ae_expWeightMeasure_iff.1 (memLp_doublePrimitive _ (Lp.memLp v)).coeFn_toLp
    have hu : ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ u t) (Ioo 0 T) volume :=
      fun T _ ↦ lp_locInt u T
    have hv : ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ v t) (Ioo 0 T) volume :=
      fun T _ ↦ lp_locInt v T
    have huv : ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ (u + v) t) (Ioo 0 T) volume :=
      fun T _ ↦ lp_locInt (u + v) T
    have huv' : ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ u t + v t) (Ioo 0 T) volume :=
      fun _ hT ↦ (hu _ hT).add (hv _ hT)
    have hae := ae_expWeightMeasure_iff.1 (Lp.coeFn_add u v)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h1, h2, h3, h4] with t ht ht1 ht2 ht3 ht4
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp only [Pi.add_apply] at ht2
    rw [ht1, ht2, ht3, ht4, w21FromSecondDeriv_ae_congr_Ioi huv huv' hae ht0]
    simpa only [zero_add] using w21FromSecondDeriv_add 0 0 0 0 hu hv ht0
  map_smul' c v := by
    rw [RingHom.id_apply]
    refine Lp.ext (ae_expWeightMeasure_iff.2 ?_)
    have h1 := ae_expWeightMeasure_iff.1 (memLp_doublePrimitive _ (Lp.memLp (c • v))).coeFn_toLp
    have h2 := ae_expWeightMeasure_iff.1 (Lp.coeFn_smul c
      ((memLp_doublePrimitive _ (Lp.memLp v)).toLp (w21FromSecondDeriv 0 0 (fun t ↦ v t))))
    have h3 := ae_expWeightMeasure_iff.1 (memLp_doublePrimitive _ (Lp.memLp v)).coeFn_toLp
    have hv : ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ v t) (Ioo 0 T) volume :=
      fun T _ ↦ lp_locInt v T
    have hcv : ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ (c • v) t) (Ioo 0 T) volume :=
      fun T _ ↦ lp_locInt (c • v) T
    have hcv' : ∀ T : ℝ, 0 < T → IntegrableOn (fun t ↦ c • v t) (Ioo 0 T) volume :=
      fun _ hT ↦ (hv _ hT).smul c
    have hae := ae_expWeightMeasure_iff.1 (Lp.coeFn_smul c v)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h1, h2, h3] with t ht ht1 ht2 ht3
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp only [Pi.smul_apply] at ht2
    rw [ht1, ht2, ht3, w21FromSecondDeriv_ae_congr_Ioi hcv hcv' hae ht0]
    simpa only [smul_zero] using w21FromSecondDeriv_smul c 0 0 hv ht0

private def doubleIntegralCLM (N : ℕ) : WeightedL2 N →L[ℝ] WeightedL2 N :=
  LinearMap.mkContinuous (doubleIntegralLM N) 4 fun v ↦ by
    have hnorm := norm_doublePrimitive_le (fun t ↦ v t) (Lp.memLp v)
    have hlhs : doubleIntegralLM N v =
        (memLp_doublePrimitive (fun t ↦ v t) (Lp.memLp v)).toLp
          (w21FromSecondDeriv 0 0 (fun t ↦ v t)) := rfl
    have hrhs : (Lp.memLp v).toLp (fun t ↦ v t) = v := Lp.toLp_coeFn v (Lp.memLp v)
    simpa only [hlhs, hrhs] using hnorm

private lemma doubleIntegralCLM_coeFn {N : ℕ} (v : WeightedL2 N) :
    doubleIntegralCLM N v =ᵐ[volume.restrict (Ioi 0)] w21FromSecondDeriv 0 0 (fun t ↦ v t) := by
  have hmem := memLp_doublePrimitive (fun t ↦ v t) (Lp.memLp v)
  change (hmem.toLp (w21FromSecondDeriv 0 0 (fun t ↦ v t))) =ᵐ[volume.restrict (Ioi 0)] _
  exact ae_expWeightMeasure_iff.1 hmem.coeFn_toLp

private lemma memLp_scaledForcing {N : ℕ} {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+) :
    MemLp (fun t ↦ f_h ((h : ℝ)⁻¹ * t)) 2 (expWeightMeasure 1) := by
  have hb : (0 : ℝ) < (h : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hcomp_m : AEStronglyMeasurable (fun t ↦ f_h ((h : ℝ)⁻¹ * t)) (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_comp_mul_left_Ioi_iff hb).2 hf_h.aestronglyMeasurable
  have hcomp_n : eLpNorm (fun t ↦ f_h ((h : ℝ)⁻¹ * t)) ∞ (volume.restrict (Ioi 0)) < ⊤ := by
    rw [eLpNorm_top_comp_mul_left_Ioi f_h hb]
    exact hf_h.eLpNorm_lt_top
  have : IsFiniteMeasure (expWeightMeasure 1) := isFiniteMeasure_expWeightMeasure zero_lt_one
  have hm1 : AEStronglyMeasurable (fun t ↦ f_h ((h : ℝ)⁻¹ * t)) (expWeightMeasure 1) :=
    (aestronglyMeasurable_expWeightMeasure_iff 1).2 hcomp_m
  have he : eLpNorm (fun t ↦ f_h ((h : ℝ)⁻¹ * t)) ∞ (expWeightMeasure 1) ≤
      eLpNorm (fun t ↦ f_h ((h : ℝ)⁻¹ * t)) ∞ (volume.restrict (Ioi 0)) := by
    rw [eLpNorm_exponent_top hm1, eLpNorm_exponent_top hcomp_m]
    exact essSup_le_of_ae_le _
      (ae_expWeightMeasure_iff.2 (ae_le_eLpNormEssSup (f := fun t ↦ ‖f_h ((h : ℝ)⁻¹ * t)‖ₑ)))
  exact (memLp_iff.mpr (he.trans_lt hcomp_n)).mono_exponent le_top

private lemma affinePart_eq_w21FromSecondDeriv {N : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    (h : ℕ+) (t : ℝ) :
    u₀ + t • ((h : ℝ)⁻¹ • v₀) =
      w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (0 : ℝ → EuclideanSpace ℝ (Fin N)) t := by
  rw [w21FromSecondDeriv_def]
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, sub_zero]

private lemma affinePart_memLp {N : ℕ} (u₀ v₀ : EuclideanSpace ℝ (Fin N)) (h : ℕ+) :
    MemLp (fun t : ℝ ↦ u₀ + t • ((h : ℝ)⁻¹ • v₀)) 2 (expWeightMeasure 1) := by
  have hadm := isAdmissible_w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀)
    (MemLp.zero : MemLp (0 : ℝ → EuclideanSpace ℝ (Fin N)) 2 (expWeightMeasure 1))
  rw [show (fun t : ℝ ↦ u₀ + t • ((h : ℝ)⁻¹ • v₀)) =
    w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) 0 from funext (affinePart_eq_w21FromSecondDeriv u₀ v₀ h)]
  exact hadm.memLp

private def forcingDual {N : ℕ} {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+) : StrongDual ℝ (WeightedL2 N) :=
  -(((h : ℝ) ^ 2)⁻¹ •
    ((InnerProductSpace.toDual ℝ (WeightedL2 N)
      ((memLp_scaledForcing hf_h h).toLp (fun t ↦ f_h ((h : ℝ)⁻¹ * t)))).comp
        (doubleIntegralCLM N)))

private def rescaledQuadObj {N : ℕ} (m : ℝ) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+) (v : WeightedL2 N) : ℝ :=
  (m / 2) * ‖v‖ ^ 2 + forcingDual hf_h h v

private lemma strictConvexOn_rescaledQuadObj {m : ℝ} (hm : 0 < m)
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    StrictConvexOn ℝ univ (rescaledQuadObj m hf_h h) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have ha' : a = 1 - b := by linarith
    have hnorm : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
        Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hnorm, norm_sub_sq_real, ha']
    ring
  have hpos_diff : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy))
  have hlin := (forcingDual hf_h h).map_add (a • x) (b • y)
  rw [(forcingDual hf_h h).map_smul, (forcingDual hf_h h).map_smul] at hlin
  simp only [rescaledQuadObj, smul_eq_mul, hlin]
  nlinarith

private lemma rescaledEnergyVal_eq_quadObj_add {N : ℕ} {m : ℝ}
    {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) {h : ℕ+}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : u ∈ admissibleSet u₀ v₀ h) :
    rescaledEnergyVal m f_h h u =
      rescaledQuadObj m hf_h h
          ((mem_admissibleSet_iff.mp hu).1.memLp_secondDeriv.toLp (w21SecondDeriv u)) -
        ((h : ℝ) ^ 2)⁻¹ * ∫ t in Ioi (0 : ℝ),
          ⟪f_h ((h : ℝ)⁻¹ * t), u₀ + t • ((h : ℝ)⁻¹ • v₀)⟫_ℝ * Real.exp (-t) := by
  obtain ⟨hu_adm, hu0, hu1⟩ := mem_admissibleSet_iff.mp hu
  set g : WeightedL2 N := hu_adm.memLp_secondDeriv.toLp (w21SecondDeriv u)
  set F : WeightedL2 N := (memLp_scaledForcing hf_h h).toLp (fun t ↦ f_h ((h : ℝ)⁻¹ * t))
  set A : WeightedL2 N := (affinePart_memLp u₀ v₀ h).toLp (fun t ↦ u₀ + t • ((h : ℝ)⁻¹ • v₀))
  have hg_ae : g =ᵐ[volume.restrict (Ioi 0)] w21SecondDeriv u :=
    ae_expWeightMeasure_iff.1 hu_adm.memLp_secondDeriv.coeFn_toLp
  have hF_ae : F =ᵐ[volume.restrict (Ioi 0)] fun t ↦ f_h ((h : ℝ)⁻¹ * t) :=
    ae_expWeightMeasure_iff.1 (memLp_scaledForcing hf_h h).coeFn_toLp
  have hA_ae : A =ᵐ[volume.restrict (Ioi 0)] fun t ↦ u₀ + t • ((h : ℝ)⁻¹ • v₀) :=
    ae_expWeightMeasure_iff.1 (affinePart_memLp u₀ v₀ h).coeFn_toLp
  have hnorm_sq : ∫ t in Ioi (0 : ℝ), ‖w21SecondDeriv u t‖ ^ 2 * Real.exp (-t) = ‖g‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae] with t ht
    rw [ht]
  have hu_decomp : w21Rep u =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ A t + (doubleIntegralCLM N g) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hA_ae, doubleIntegralCLM_coeFn g]
      with t ht htA htTg
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [w21Rep_eq_taylor_integral hu_adm.isW21Loc ht0, hu0, hu1, htA, htTg,
      w21FromSecondDeriv_eq_taylor 0 0 (fun T _ ↦ lp_locInt g T) ht0]
    simp only [zero_add, smul_zero, add_zero, add_assoc]
    congr 2
    exact (intervalIntegral_sub_mul_ae_congr hg_ae ht0).symm
  have hlin_int :
      ∫ t in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * t), w21Rep u t⟫_ℝ * Real.exp (-t) =
        ⟪F, doubleIntegralCLM N g⟫_ℝ +
          ∫ t in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * t), u₀ + t • ((h : ℝ)⁻¹ • v₀)⟫_ℝ *
            Real.exp (-t) := by
    have h1_Ioi : IntegrableOn (fun t ↦ ⟪f_h ((h : ℝ)⁻¹ * t), u₀ + t • ((h : ℝ)⁻¹ • v₀)⟫_ℝ *
        Real.exp (-t)) (Ioi 0) volume := by
      refine ((integrable_expWeightMeasure_iff 1).1 (L2.integrable_inner F A)).congr ?_
      filter_upwards [hF_ae, hA_ae] with t htF htA
      simp only [smul_eq_mul, neg_one_mul, mul_comm (Real.exp (-t)), htF, htA]
    have h2_Ioi : IntegrableOn (fun t ↦ ⟪F t, (doubleIntegralCLM N g) t⟫_ℝ * Real.exp (-t))
        (Ioi 0) volume := by
      refine ((integrable_expWeightMeasure_iff 1).1
        (L2.integrable_inner F (doubleIntegralCLM N g))).congr ?_
      filter_upwards with t
      simp only [smul_eq_mul, neg_one_mul, mul_comm (Real.exp (-t))]
    have hsum_eq :
        ∫ t in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * t), w21Rep u t⟫_ℝ * Real.exp (-t) =
          ∫ t in Ioi (0 : ℝ),
            (⟪F t, (doubleIntegralCLM N g) t⟫_ℝ * Real.exp (-t) +
              ⟪f_h ((h : ℝ)⁻¹ * t), u₀ + t • ((h : ℝ)⁻¹ • v₀)⟫_ℝ * Real.exp (-t)) := by
      refine integral_congr_ae ?_
      filter_upwards [hF_ae, hA_ae, hu_decomp] with t htF htA htu
      rw [htu, ← htF, inner_add_right, htF, htA, add_mul, add_comm]
    rw [hsum_eq, integral_add h2_Ioi h1_Ioi]
    congr 1
    rw [L2.inner_def, integral_expWeightMeasure_eq]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  rw [rescaledEnergyVal_def, hnorm_sq, hlin_int]
  simp only [rescaledQuadObj, forcingDual, neg_apply, smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  ring

private lemma existsUnique_rescaledMinSecondDeriv {N : ℕ} {m : ℝ} (hm : 0 < m)
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    ∃! g₀ : WeightedL2 N, g₀ ∈ (univ : Set (WeightedL2 N)) ∧
      IsMinOn (rescaledQuadObj m hf_h h) univ g₀ := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (WeightedL2 N)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hstrict := strictConvexOn_rescaledQuadObj hm hf_h h
  have hcont : Continuous (rescaledQuadObj m hf_h h) := by
    unfold rescaledQuadObj
    fun_prop
  have hcoerc : TauCeti.IsNormCoerciveOn (fun x ↦ (rescaledQuadObj m hf_h h x : EReal)) univ := by
    have hbase := TauCeti.isNormCoerciveOn_add_strongDual_of_rpow_norm_le
      (φ := fun x : WeightedL2 N ↦ (((m / 2) * ‖x‖ ^ 2 : ℝ) : EReal))
      (C := univ) (α := m / 2) (β := 0) (p := 2) (half_pos hm) one_lt_two
      (fun x _ ↦ by simp only [Real.rpow_two, sub_zero, le_refl]) (forcingDual hf_h h)
    refine hbase.mono fun x _ ↦ ?_
    simp [rescaledQuadObj]
  exact TauCeti.existsUnique_isMinOn_of_strictConvexOn hrefl ⟨0, mem_univ _⟩ isClosed_univ
    hstrict (hcont.lowerSemicontinuous.lowerSemicontinuousOn univ) (Or.inr hcoerc)

private def rescaledMinSecondDeriv {N : ℕ} (m : ℝ) (hm : 0 < m)
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) : WeightedL2 N :=
  (existsUnique_rescaledMinSecondDeriv hm hf_h h).choose

private lemma rescaledMinSecondDeriv_isMinOn {N : ℕ} {m : ℝ} (hm : 0 < m)
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    IsMinOn (rescaledQuadObj m hf_h h) univ (rescaledMinSecondDeriv m hm hf_h h) :=
  (existsUnique_rescaledMinSecondDeriv hm hf_h h).choose_spec.1.2

private lemma rescaledMinSecondDeriv_unique {N : ℕ} {m : ℝ} (hm : 0 < m)
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) {g : WeightedL2 N} (hg : IsMinOn (rescaledQuadObj m hf_h h) univ g) :
    g = rescaledMinSecondDeriv m hm hf_h h :=
  (existsUnique_rescaledMinSecondDeriv hm hf_h h).choose_spec.2 g ⟨mem_univ _, hg⟩

private lemma w21FromSecondDeriv_mem_admissibleSet (u₀ v₀ : EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    (w : WeightedL2 N) :
    w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (fun t ↦ w t) ∈ admissibleSet u₀ v₀ h := by
  rw [mem_admissibleSet_iff]
  exact ⟨isAdmissible_w21FromSecondDeriv _ _ (Lp.memLp w),
    w21TraceZero_w21FromSecondDeriv _ _ (fun T _ ↦ lp_locInt w T),
    w21DerivTraceZero_w21FromSecondDeriv _ _ (fun T _ ↦ lp_locInt w T)⟩

private lemma toLp_secondDeriv_w21FromSecondDeriv (u₀ v₀ : EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    (w : WeightedL2 N)
    (hadm : IsAdmissible (w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (fun t ↦ w t))) :
    hadm.memLp_secondDeriv.toLp
        (w21SecondDeriv (w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (fun t ↦ w t))) = w := by
  have h1 : hadm.memLp_secondDeriv.toLp
      (w21SecondDeriv (w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (fun t ↦ w t))) =
      (Lp.memLp w).toLp (fun t ↦ w t) := by
    rw [MemLp.toLp_eq_toLp_iff]
    exact ae_expWeightMeasure_iff.2
      (w21SecondDeriv_ae_eq_w21FromSecondDeriv _ _ (fun T _ ↦ lp_locInt w T))
  exact h1.trans (Lp.toLp_coeFn w (Lp.memLp w))

/-- Canonical `C¹([0, ∞); ℝ^N)` minimizer `ū_h` of `𝓙_h` over
`{u ∈ 𝒜 | u(0) = u₀, u'(0) = h⁻¹ v₀}` (Lemma 2.2, `\eqref{pb1}`). -/
def rescaledMinimizer (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) : ℝ → EuclideanSpace ℝ (Fin N) :=
  w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (fun t ↦ rescaledMinSecondDeriv m hm hf_h h t)

private lemma rescaledMinimizer_eq_w21FromSecondDeriv (m : ℝ) (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    rescaledMinimizer m hm u₀ v₀ hf_h h =
      w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (fun t ↦ rescaledMinSecondDeriv m hm hf_h h t) :=
  rfl

/-- Initial value of `rescaledMinimizer` at `t = 0`. -/
@[simp, grind =]
theorem rescaledMinimizer_zero (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    rescaledMinimizer m hm u₀ v₀ hf_h h 0 = u₀ := by
  rw [rescaledMinimizer_eq_w21FromSecondDeriv, w21FromSecondDeriv_zero]

/-- `rescaledMinimizer` belongs to `admissibleSet u₀ v₀ h`. -/
theorem rescaledMinimizer_mem (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    rescaledMinimizer m hm u₀ v₀ hf_h h ∈ admissibleSet u₀ v₀ h := by
  rw [rescaledMinimizer_eq_w21FromSecondDeriv]
  exact w21FromSecondDeriv_mem_admissibleSet u₀ v₀ h (rescaledMinSecondDeriv m hm hf_h h)

/-- `w21Rep` agrees with `rescaledMinimizer` everywhere on `[0, ∞)`. -/
theorem w21Rep_rescaledMinimizer (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    EqOn (w21Rep (rescaledMinimizer m hm u₀ v₀ hf_h h))
      (rescaledMinimizer m hm u₀ v₀ hf_h h) (Ici 0) :=
  w21Rep_eqOn_w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀)
    fun T _ ↦ lp_locInt (rescaledMinSecondDeriv m hm hf_h h) T

/-- `rescaledMinimizer` minimizes `rescaledEnergyVal` over `admissibleSet u₀ v₀ h`. -/
theorem rescaledMinimizer_isMinOn (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    IsMinOn (rescaledEnergyVal m f_h h) (admissibleSet u₀ v₀ h)
      (rescaledMinimizer m hm u₀ v₀ hf_h h) := by
  intro u hu
  have hmin0 := rescaledMinimizer_mem m hm u₀ v₀ hf_h h
  change rescaledEnergyVal m f_h h (rescaledMinimizer m hm u₀ v₀ hf_h h) ≤
    rescaledEnergyVal m f_h h u
  rw [rescaledEnergyVal_eq_quadObj_add hf_h hmin0, rescaledEnergyVal_eq_quadObj_add hf_h hu]
  have hmin_eq :
      (mem_admissibleSet_iff.mp hmin0).1.memLp_secondDeriv.toLp
          (w21SecondDeriv (rescaledMinimizer m hm u₀ v₀ hf_h h)) =
        rescaledMinSecondDeriv m hm hf_h h :=
    toLp_secondDeriv_w21FromSecondDeriv u₀ v₀ h (rescaledMinSecondDeriv m hm hf_h h)
      (mem_admissibleSet_iff.mp hmin0).1
  rw [hmin_eq]
  exact sub_le_sub_right ((rescaledMinSecondDeriv_isMinOn hm hf_h h) (mem_univ _)) _

/-- `rescaledMinimizer` minimizes the extended-real functional `rescaledEnergy` over
`admissibleSet u₀ v₀ h`. -/
theorem rescaledMinimizer_isMinOn_ereal (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    IsMinOn (rescaledEnergy m f_h h) (admissibleSet u₀ v₀ h)
      (rescaledMinimizer m hm u₀ v₀ hf_h h) := by
  intro u hu
  change rescaledEnergy m f_h h (rescaledMinimizer m hm u₀ v₀ hf_h h) ≤ rescaledEnergy m f_h h u
  rw [rescaledEnergy_of_isAdmissible (mem_admissibleSet_iff.mp
      (rescaledMinimizer_mem m hm u₀ v₀ hf_h h)).1,
    rescaledEnergy_of_isAdmissible (mem_admissibleSet_iff.mp hu).1, EReal.coe_le_coe_iff]
  exact rescaledMinimizer_isMinOn m hm u₀ v₀ hf_h h hu

/-- **Uniqueness in Lemma 2.2 (`\eqref{pb1}`).** Any minimizer `u ∈ admissibleSet u₀ v₀ h` of
`rescaledEnergyVal` agrees with `rescaledMinimizer` on `[0, ∞)` (via `w21Rep u`) and a.e. on
`(0, ∞)`. -/
theorem rescaledMinimizer_unique (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : u ∈ admissibleSet u₀ v₀ h)
    (hmin : IsMinOn (rescaledEnergyVal m f_h h) (admissibleSet u₀ v₀ h) u) :
    EqOn (w21Rep u) (rescaledMinimizer m hm u₀ v₀ hf_h h) (Ici 0) ∧
      u =ᵐ[volume.restrict (Ioi 0)] rescaledMinimizer m hm u₀ v₀ hf_h h := by
  obtain ⟨hu_adm, hu0, hu1⟩ := mem_admissibleSet_iff.mp hu
  set g₁ : WeightedL2 N := hu_adm.memLp_secondDeriv.toLp (w21SecondDeriv u)
  have hg₁_min : IsMinOn (rescaledQuadObj m hf_h h) univ g₁ := by
    intro w _
    let v := w21FromSecondDeriv u₀ ((h : ℝ)⁻¹ • v₀) (fun t ↦ w t)
    have hv : v ∈ admissibleSet u₀ v₀ h := w21FromSecondDeriv_mem_admissibleSet u₀ v₀ h w
    have hle : rescaledEnergyVal m f_h h u ≤ rescaledEnergyVal m f_h h v := hmin hv
    rw [rescaledEnergyVal_eq_quadObj_add hf_h hu, rescaledEnergyVal_eq_quadObj_add hf_h hv,
      toLp_secondDeriv_w21FromSecondDeriv u₀ v₀ h w (mem_admissibleSet_iff.mp hv).1] at hle
    exact (sub_le_sub_iff_right _).mp hle
  have hg₁_eq : g₁ = rescaledMinSecondDeriv m hm hf_h h :=
    rescaledMinSecondDeriv_unique hm hf_h h hg₁_min
  have hae2 : w21SecondDeriv u =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ rescaledMinSecondDeriv m hm hf_h h t := by
    have h1 := ae_expWeightMeasure_iff.1 hu_adm.memLp_secondDeriv.coeFn_toLp
    change g₁ =ᵐ[volume.restrict (Ioi 0)] w21SecondDeriv u at h1
    rw [hg₁_eq] at h1
    exact h1.symm
  have hrep_eq : EqOn (w21Rep u) (rescaledMinimizer m hm u₀ v₀ hf_h h) (Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    rw [w21Rep_eq_taylor_integral hu_adm.isW21Loc ht0, hu0, hu1,
      rescaledMinimizer_eq_w21FromSecondDeriv,
      w21FromSecondDeriv_eq_taylor _ _ (fun T _ ↦ lp_locInt _ T) ht0]
    congr 1
    exact intervalIntegral_sub_mul_ae_congr hae2 ht0
  have hae_u : u =ᵐ[volume.restrict (Ioi 0)] rescaledMinimizer m hm u₀ v₀ hf_h h := by
    refine (ae_eq_w21Rep hu_adm.isW21Loc).trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hrep_eq (mem_Ioi.mp ht).le
  exact ⟨hrep_eq, hae_u⟩

/-- **Lemma 2.2 (`\eqref{pb1}`).** For every `h ∈ ℕ+`, there exists a solution
`ū_h ∈ admissibleSet u₀ v₀ h` minimizing `𝓙_h`, unique on `[0, ∞)` (and a.e. on `(0, ∞)`). -/
theorem existsUnique_rescaledMinimizer (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin N),
      u ∈ admissibleSet u₀ v₀ h ∧
      IsMinOn (rescaledEnergy m f_h h) (admissibleSet u₀ v₀ h) u ∧
      ∀ v ∈ admissibleSet u₀ v₀ h,
        IsMinOn (rescaledEnergy m f_h h) (admissibleSet u₀ v₀ h) v →
        EqOn (w21Rep v) (w21Rep u) (Ici 0) ∧ v =ᵐ[volume.restrict (Ioi 0)] u := by
  refine ⟨rescaledMinimizer m hm u₀ v₀ hf_h h, rescaledMinimizer_mem m hm u₀ v₀ hf_h h,
    rescaledMinimizer_isMinOn_ereal m hm u₀ v₀ hf_h h, fun v hv hvmin ↦ ?_⟩
  have hval : IsMinOn (rescaledEnergyVal m f_h h) (admissibleSet u₀ v₀ h) v := fun w hw ↦ by
    have h1 : rescaledEnergy m f_h h v ≤ rescaledEnergy m f_h h w := hvmin hw
    rwa [rescaledEnergy_of_isAdmissible (mem_admissibleSet_iff.mp hv).1,
      rescaledEnergy_of_isAdmissible (mem_admissibleSet_iff.mp hw).1,
      EReal.coe_le_coe_iff] at h1
  obtain ⟨hrep, hae⟩ := rescaledMinimizer_unique m hm u₀ v₀ hf_h h hv hval
  exact ⟨fun t ht ↦ (hrep ht).trans (w21Rep_rescaledMinimizer m hm u₀ v₀ hf_h h ht).symm, hae⟩

end RescaledMinimization

/-! ### Physical scaling equivalence (Lemma 2.3) -/

section PhysicalScaling

/-- Time-scaling `u ↦ (t ↦ u (h * t))` maps `admissibleSet u₀ v₀ h` bijectively onto
`physicalAdmissibleSet u₀ v₀ h`. -/
theorem scale_mem_physicalAdmissibleSet_iff {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {h : ℕ+}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) :
    (fun t ↦ u ((h : ℝ) * t)) ∈ physicalAdmissibleSet u₀ v₀ h ↔ u ∈ admissibleSet u₀ v₀ h := by
  have hb : (0 : ℝ) < h := by positivity
  rw [mem_physicalAdmissibleSet_iff, mem_admissibleSet_iff, isAdmissibleAt_iff, isAdmissible_iff]
  have hmem : MemLp (w21SecondDeriv (fun t ↦ u ((h : ℝ) * t))) 2 (expWeightMeasure (h : ℝ)) ↔
      MemLp (w21SecondDeriv u) 2 (expWeightMeasure 1) := by
    have hae : w21SecondDeriv (fun t ↦ u ((h : ℝ) * t)) =ᵐ[expWeightMeasure (h : ℝ)]
        fun t ↦ ((h : ℝ) ^ 2) • w21SecondDeriv u ((h : ℝ) * t) :=
      ae_expWeightMeasure_iff.2 (w21SecondDeriv_ae_eq_scale hu hb)
    rw [memLp_congr_ae hae]
    have hsmul : MemLp (fun t ↦ ((h : ℝ) ^ 2) • w21SecondDeriv u ((h : ℝ) * t)) 2
          (expWeightMeasure (h : ℝ)) ↔
        MemLp (fun t ↦ w21SecondDeriv u ((h : ℝ) * t)) 2 (expWeightMeasure (h : ℝ)) := by
      refine ⟨fun h1 ↦ ?_, fun h1 ↦ h1.const_smul ((h : ℝ) ^ 2)⟩
      refine (h1.const_smul (((h : ℝ) ^ 2)⁻¹)).ae_eq (Eventually.of_forall fun t ↦ ?_)
      simp [smul_smul]
    rw [hsmul]
    simpa only [one_mul] using memLp_two_expWeightMeasure_scale_iff (w21SecondDeriv u) (a := 1) hb
  rw [w21TraceZero_scale hu hb, w21DerivTraceZero_scale hu hb]
  refine ⟨fun ⟨⟨_, hm⟩, h0, h1⟩ ↦ ⟨⟨hu, hmem.1 hm⟩, h0, ?_⟩,
    fun ⟨⟨_, hm⟩, h0, h1⟩ ↦ ⟨⟨hu.scale hb, hmem.2 hm⟩, h0, ?_⟩⟩
  · rw [← h1, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  · rw [h1, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]

/-- Inverse time-scaling `y ↦ (t ↦ y (h⁻¹ * t))` maps `physicalAdmissibleSet u₀ v₀ h` to
`admissibleSet u₀ v₀ h`. -/
theorem invScale_mem_admissibleSet_of_mem {u₀ v₀ : EuclideanSpace ℝ (Fin N)} {h : ℕ+}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : y ∈ physicalAdmissibleSet u₀ v₀ h) :
    (fun t ↦ y ((h : ℝ)⁻¹ * t)) ∈ admissibleSet u₀ v₀ h := by
  have hb : (0 : ℝ) < h := by positivity
  obtain ⟨hy_adm, hy0, hy1⟩ := mem_physicalAdmissibleSet_iff.mp hy
  rw [mem_admissibleSet_iff]
  exact ⟨hy_adm.scale_inv_isAdmissible hb,
    (w21TraceZero_scale hy_adm.isW21Loc (inv_pos.mpr hb)).trans hy0,
    (w21DerivTraceZero_scale hy_adm.isW21Loc (inv_pos.mpr hb)).trans (by rw [hy1])⟩

/-- Scaling identity relating `𝓕_h(y)` and `𝓙_h(u)` when `y(t) = u(ht)`:
`h⁻¹ 𝓕_h(y) = 𝓙_h(u)`. -/
theorem physicalEnergyVal_scale (m : ℝ) (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+)
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hu : IsW21Loc u) :
    (h : ℝ)⁻¹ * physicalEnergyVal m f_h h (fun t ↦ u ((h : ℝ) * t)) =
      rescaledEnergyVal m f_h h u := by
  have hb : (0 : ℝ) < h := by positivity
  have h1 : ∫ t in Ioi (0 : ℝ),
      ‖w21SecondDeriv (fun t ↦ u ((h : ℝ) * t)) t‖ ^ 2 * Real.exp (-(h : ℝ) * t) =
      (h : ℝ) ^ 3 * ∫ s in Ioi (0 : ℝ), ‖w21SecondDeriv u s‖ ^ 2 * Real.exp (-s) := by
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ‖w21SecondDeriv (fun t ↦ u ((h : ℝ) * t)) t‖ ^ 2 * Real.exp (-(h : ℝ) * t) =
        ∫ t in Ioi (0 : ℝ),
          ((h : ℝ) ^ 4) * (‖w21SecondDeriv u ((h : ℝ) * t)‖ ^ 2 * Real.exp (-((h : ℝ) * t))) := by
      refine integral_congr_ae ?_
      filter_upwards [w21SecondDeriv_ae_eq_scale hu hb] with t ht
      rw [ht, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_pow, neg_mul, ← mul_assoc]
      ring_nf
    rw [hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi (fun s ↦ ‖w21SecondDeriv u s‖ ^ 2 * Real.exp (-s)) 0 hb,
      mul_zero, smul_eq_mul]
    field_simp [hb.ne']
  have h2 : ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep (fun t ↦ u ((h : ℝ) * t)) t⟫_ℝ *
      Real.exp (-(h : ℝ) * t) =
      (h : ℝ)⁻¹ * ∫ s in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * s), w21Rep u s⟫_ℝ * Real.exp (-s) := by
    have hcongr : ∫ t in Ioi (0 : ℝ),
        ⟪f_h t, w21Rep (fun t ↦ u ((h : ℝ) * t)) t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
        ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep u ((h : ℝ) * t)⟫_ℝ * Real.exp (-(h : ℝ) * t) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [w21Rep_scale hu hb (mem_Ioi.mp ht).le]
    rw [hcongr]
    have hcomp := integral_comp_mul_left_Ioi
      (fun s ↦ ⟪f_h ((h : ℝ)⁻¹ * s), w21Rep u s⟫_ℝ * Real.exp (-s)) 0 hb
    rw [mul_zero, smul_eq_mul] at hcomp
    have heq : (fun t : ℝ ↦ ⟪f_h ((h : ℝ)⁻¹ * ((h : ℝ) * t)), w21Rep u ((h : ℝ) * t)⟫_ℝ *
        Real.exp (-((h : ℝ) * t))) =
        fun t ↦ ⟪f_h t, w21Rep u ((h : ℝ) * t)⟫_ℝ * Real.exp (-(h : ℝ) * t) := by
      ext t
      rw [inv_mul_cancel_left₀ hb.ne', neg_mul]
    rwa [heq] at hcomp
  rw [physicalEnergyVal_def, rescaledEnergyVal_def, h1, h2]
  field_simp [hb.ne']

private lemma physicalEnergyVal_eq_rescaled_invScale (m : ℝ)
    (f_h : ℝ → EuclideanSpace ℝ (Fin N)) (h : ℕ+) {u₀ v₀ : EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : y ∈ physicalAdmissibleSet u₀ v₀ h) :
    (h : ℝ)⁻¹ * physicalEnergyVal m f_h h y =
      rescaledEnergyVal m f_h h (fun t ↦ y ((h : ℝ)⁻¹ * t)) := by
  have hb : (0 : ℝ) < h := by positivity
  have hu_adm := (mem_admissibleSet_iff.mp (invScale_mem_admissibleSet_of_mem hy)).1
  have hsc := physicalEnergyVal_scale m f_h h hu_adm.isW21Loc
  have hy_eq : (fun t ↦ y ((h : ℝ)⁻¹ * ((h : ℝ) * t))) = y := by
    ext t; simp [hb.ne']
  rwa [hy_eq] at hsc

/-- Physical minimizer `ȳ_h(t) := ū_h(ht)` of `𝓕_h` over `𝒜_h` (Lemma 2.3, ). -/
@[expose] def physicalMinimizer (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  rescaledMinimizer m hm u₀ v₀ hf_h h ((h : ℝ) * t)

/-- Definitional expansion of `physicalMinimizer`. -/
theorem physicalMinimizer_def (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) (t : ℝ) :
    physicalMinimizer m hm u₀ v₀ hf_h h t = rescaledMinimizer m hm u₀ v₀ hf_h h ((h : ℝ) * t) :=
  rfl

/-- `physicalMinimizer` equals the rescaled minimizer composed with `t ↦ h * t`. -/
theorem physicalMinimizer_eq_scaling (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    physicalMinimizer m hm u₀ v₀ hf_h h =
      fun t ↦ rescaledMinimizer m hm u₀ v₀ hf_h h ((h : ℝ) * t) :=
  rfl

/-- `physicalMinimizer` belongs to `physicalAdmissibleSet u₀ v₀ h`. -/
theorem physicalMinimizer_mem (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    physicalMinimizer m hm u₀ v₀ hf_h h ∈ physicalAdmissibleSet u₀ v₀ h := by
  have hu := rescaledMinimizer_mem m hm u₀ v₀ hf_h h
  exact (scale_mem_physicalAdmissibleSet_iff (mem_admissibleSet_iff.mp hu).1.isW21Loc).2 hu

/-- `w21Rep` agrees with `physicalMinimizer` everywhere on `[0, ∞)`. -/
theorem w21Rep_physicalMinimizer (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    EqOn (w21Rep (physicalMinimizer m hm u₀ v₀ hf_h h))
      (physicalMinimizer m hm u₀ v₀ hf_h h) (Ici 0) := by
  have hu := rescaledMinimizer_mem m hm u₀ v₀ hf_h h
  have hb : (0 : ℝ) < h := by positivity
  intro t ht
  rw [physicalMinimizer_eq_scaling,
    w21Rep_scale (mem_admissibleSet_iff.mp hu).1.isW21Loc hb (mem_Ici.mp ht)]
  exact w21Rep_rescaledMinimizer m hm u₀ v₀ hf_h h (mul_nonneg hb.le (mem_Ici.mp ht))

/-- **Lemma 2.3 (, minimality).** `ȳ_h` minimizes `𝓕_h` over `𝒜_h`. -/
theorem physicalMinimizer_isMinOn (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    IsMinOn (physicalEnergyVal m f_h h) (physicalAdmissibleSet u₀ v₀ h)
      (physicalMinimizer m hm u₀ v₀ hf_h h) := by
  intro y hy
  have hb : (0 : ℝ) < h := by positivity
  have hF_min : (h : ℝ)⁻¹ * physicalEnergyVal m f_h h (physicalMinimizer m hm u₀ v₀ hf_h h) =
      rescaledEnergyVal m f_h h (rescaledMinimizer m hm u₀ v₀ hf_h h) :=
    physicalEnergyVal_scale m f_h h
      (mem_admissibleSet_iff.mp (rescaledMinimizer_mem m hm u₀ v₀ hf_h h)).1.isW21Loc
  have hle : rescaledEnergyVal m f_h h (rescaledMinimizer m hm u₀ v₀ hf_h h) ≤
      rescaledEnergyVal m f_h h (fun t ↦ y ((h : ℝ)⁻¹ * t)) :=
    rescaledMinimizer_isMinOn m hm u₀ v₀ hf_h h (invScale_mem_admissibleSet_of_mem hy)
  rw [← hF_min, ← physicalEnergyVal_eq_rescaled_invScale m f_h h hy] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.mpr hb)

/-- Extended-real minimality of `physicalMinimizer` for `physicalEnergy` over `𝒜_h`. -/
theorem physicalMinimizer_isMinOn_ereal (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) :
    IsMinOn (physicalEnergy m u₀ v₀ f_h h) (physicalAdmissibleSet u₀ v₀ h)
      (physicalMinimizer m hm u₀ v₀ hf_h h) := by
  intro y hy
  change physicalEnergy m u₀ v₀ f_h h (physicalMinimizer m hm u₀ v₀ hf_h h) ≤
    physicalEnergy m u₀ v₀ f_h h y
  rw [physicalEnergy_of_mem (physicalMinimizer_mem m hm u₀ v₀ hf_h h), physicalEnergy_of_mem hy,
    EReal.coe_le_coe_iff]
  exact physicalMinimizer_isMinOn m hm u₀ v₀ hf_h h hy

/-- **Lemma 2.3 (, uniqueness).** Any minimizer `y ∈ 𝒜_h` of `𝓕_h` agrees with
`ȳ_h` on `[0, ∞)` (via `w21Rep y`) and a.e. on `(0, ∞)`. -/
theorem physicalMinimizer_unique (m : ℝ) (hm : 0 < m) (u₀ v₀ : EuclideanSpace ℝ (Fin N))
    {f_h : ℝ → EuclideanSpace ℝ (Fin N)} (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0)))
    (h : ℕ+) {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : y ∈ physicalAdmissibleSet u₀ v₀ h)
    (hmin : IsMinOn (physicalEnergyVal m f_h h) (physicalAdmissibleSet u₀ v₀ h) y) :
    EqOn (w21Rep y) (physicalMinimizer m hm u₀ v₀ hf_h h) (Ici 0) ∧
      y =ᵐ[volume.restrict (Ioi 0)] physicalMinimizer m hm u₀ v₀ hf_h h := by
  have hb : (0 : ℝ) < h := by positivity
  let u : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ y ((h : ℝ)⁻¹ * t)
  have hu_mem : u ∈ admissibleSet u₀ v₀ h := invScale_mem_admissibleSet_of_mem hy
  have hu_min : IsMinOn (rescaledEnergyVal m f_h h) (admissibleSet u₀ v₀ h) u := by
    intro w hw
    change rescaledEnergyVal m f_h h u ≤ rescaledEnergyVal m f_h h w
    rw [← physicalEnergyVal_eq_rescaled_invScale m f_h h hy,
      ← physicalEnergyVal_scale m f_h h (mem_admissibleSet_iff.mp hw).1.isW21Loc]
    exact mul_le_mul_of_nonneg_left
      (hmin ((scale_mem_physicalAdmissibleSet_iff (mem_admissibleSet_iff.mp hw).1.isW21Loc).2 hw))
      (inv_nonneg.mpr hb.le)
  obtain ⟨hrep, _⟩ := rescaledMinimizer_unique m hm u₀ v₀ hf_h h hu_mem hu_min
  have hy_w21 : IsW21Loc y := (mem_physicalAdmissibleSet_iff.mp hy).1.isW21Loc
  have hrep_y : EqOn (w21Rep y) (physicalMinimizer m hm u₀ v₀ hf_h h) (Ici 0) := by
    intro t ht
    have h1 := hrep (mul_nonneg hb.le (mem_Ici.mp ht))
    rw [w21Rep_scale hy_w21 (inv_pos.mpr hb) (mul_nonneg hb.le (mem_Ici.mp ht)),
      inv_mul_cancel_left₀ hb.ne'] at h1
    exact h1
  have hae_y : y =ᵐ[volume.restrict (Ioi 0)] physicalMinimizer m hm u₀ v₀ hf_h h := by
    refine (ae_eq_w21Rep hy_w21).trans ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hrep_y (mem_Ioi.mp ht).le
  exact ⟨hrep_y, hae_y⟩

end PhysicalScaling

end Papers.arxiv_2304_15007
