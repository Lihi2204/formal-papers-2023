module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.SmoothInverse
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Convolution.Young

/-!
# Pullback Isomorphism $R_h : L^p[h(a), h(b)] \simeq_L L^p[a, b]$

Measure-theoretic absolute continuity, pullback continuous linear equivalence
$R_h : L^p[h(a), h(b)] \simeq_L L^p[a, b]$ ($R_h f = f \circ h$ a.e., $1 \le p \le \infty$),
inverse identity $R_h^{-1} = R_{h^{-1}}$, quantitative $L^p$ operator norm bounds
$\|R_h f\|_{L^p[a, b]} \le m^{-1/p} \|f\|_{L^p[h(a), h(b)]}$, and a concrete counterexample at
$p = 2$ showing the necessity of the $m^{-1/p}$ exponent vs. $m^{-1}$.

## Main declarations

* `Papers.«arxiv-2309.07148».map_restrict_Icc_le_smul_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».aemeasurable_Icc_of_contDiffOn`,
  `Papers.«arxiv-2309.07148».absolutelyContinuous_map_Icc_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».tendsto_ae_Icc_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».quasiMeasurePreserving_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».quasiMeasurePreserving_smoothStieltjesInv`,
  `Papers.«arxiv-2309.07148».memLp_comp_of_contDiffOn_derivWithin_pos`,
  `Papers.«arxiv-2309.07148».memLp_comp_smoothStieltjesInv`
* `Papers.«arxiv-2309.07148».stieltjesPullbackLpCLE`,
  `Papers.«arxiv-2309.07148».coeFn_stieltjesPullbackLpCLE`,
  `Papers.«arxiv-2309.07148».coeFn_stieltjesPullbackLpCLE_symm`,
  `Papers.«arxiv-2309.07148».stieltjesPullbackLpCLE_symm_toLp`,
  `Papers.«arxiv-2309.07148».stieltjesPullbackLpCLE_symm_eq`,
  `Papers.«arxiv-2309.07148».norm_stieltjesPullbackLpCLE_apply_le`,
  `Papers.«arxiv-2309.07148».norm_stieltjesPullbackLpCLE_one_apply_le`,
  `Papers.«arxiv-2309.07148».exists_counterexample_stieltjesPullbackLpCLE_l1_bound_at_two`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 3):
  pullback operator $R_h$, $R_h^{-1} = R_{h^{-1}}$, and norm bound for $R_h$.

## Formalization notes

See `README.md#formalization-notes` for the proof inequality in Theorem 3.1 (`\label{Theo}`,
ll. 182–183), where $\|R_h f\|_{L^p} \le m^{-1} \|f\|_{L^p}$ holds for $p = 1$ but requires
$m^{-1/p}$ for $p > 1$ (`exists_counterexample_stieltjesPullbackLpCLE_l1_bound_at_two`).
-/

public section

namespace Papers.arxiv_2309_07148

open Filter Function MeasureTheory Set
open scoped ENNReal

section PullbackLp

variable {a b : ℝ} {h : ℝ → ℝ}

/-- Pushforward measure bound for $h \in C^1([a, b])$ with $0 < m \le h'$ on $[a, b]$. -/
theorem map_restrict_Icc_le_smul_of_contDiffOn_derivWithin_pos (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {m : ℝ} (hm : 0 < m) (hm_le : ∀ t ∈ Icc a b, m ≤ derivWithin h (Icc a b) t) :
    (volume.restrict (Icc a b)).map h ≤ ENNReal.ofReal m⁻¹ • volume.restrict (Icc (h a) (h b)) := by
  let μ := volume.restrict (Icc a b); let ν := volume.restrict (Icc (h a) (h b))
  let F := smoothStieltjesExt h a b
  have hF_meas : Measurable F := (continuous_smoothStieltjesExt hab hh).measurable
  have h_ae_eq : h =ᵐ[μ] F := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      using (smoothStieltjesExt_of_mem_Icc h ht).symm
  rw [Measure.le_iff]; intro u hu
  have hmap : μ.map h u = μ (F ⁻¹' u) := by
    rw [Measure.map_congr h_ae_eq, Measure.map_apply hF_meas hu]
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun t ht ↦ hasDerivWithinAt_Icc_of_contDiffOn hab hh ht)
    (strictMonoOn_of_contDiffOn_derivWithin_pos hab hh hh').injOn (u.indicator 1)
  rw [image_Icc_of_contDiffOn_derivWithin_pos hab hh hh', lintegral_indicator_one hu] at hjac
  have hlower : ENNReal.ofReal m * μ (F ⁻¹' u) ≤ ν u := by
    rw [show ν u = volume.restrict (Icc (h a) (h b)) u from rfl, hjac,
      ← lintegral_indicator_one (hu.preimage hF_meas),
      ← lintegral_const_mul _ (measurable_one.indicator (hu.preimage hF_meas))]
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    have hind : (F ⁻¹' u).indicator (1 : ℝ → ℝ≥0∞) t = u.indicator 1 (h t) := by
      by_cases htu : h t ∈ u <;>
        simp [F, indicator, mem_preimage, smoothStieltjesExt_of_mem_Icc h ht, htu]
    rw [hind, abs_of_pos (hh' t ht)]; gcongr; exact hm_le t ht
  calc μ.map h u = (ENNReal.ofReal m⁻¹ * ENNReal.ofReal m) * μ (F ⁻¹' u) := by
        rw [hmap, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hm.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal m⁻¹ * (ENNReal.ofReal m * μ (F ⁻¹' u)) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal m⁻¹ * ν u := by gcongr
    _ = (ENNReal.ofReal m⁻¹ • ν) u := by simp

/-- Almost-everywhere measurability of $h \in C^1([a, b])$ on `volume.restrict (Set.Icc a b)`. -/
theorem aemeasurable_Icc_of_contDiffOn (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    AEMeasurable h (volume.restrict (Icc a b)) :=
  hh.continuousOn.aemeasurable measurableSet_Icc

/-- Absolute continuity of `(volume.restrict (Set.Icc a b)).map h` wrt Lebesgue measure on
$[h(a), h(b)]$. -/
theorem absolutelyContinuous_map_Icc_of_contDiffOn_derivWithin_pos (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    (volume.restrict (Icc a b)).map h ≪ volume.restrict (Icc (h a) (h b)) := by
  obtain ⟨m, hm, hm_le⟩ := exists_pos_le_derivWithin_Icc hab hh hh'
  exact Measure.absolutelyContinuous_of_le_smul
    (map_restrict_Icc_le_smul_of_contDiffOn_derivWithin_pos hab hh hh' hm hm_le)

/-- Filter `Tendsto` of `h` between the `ae` filters on `[a, b]` and `[h(a), h(b)]`. -/
theorem tendsto_ae_Icc_of_contDiffOn_derivWithin_pos (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    Tendsto h (ae (volume.restrict (Icc a b))) (ae (volume.restrict (Icc (h a) (h b)))) :=
  (Measure.tendsto_ae_map (aemeasurable_Icc_of_contDiffOn hh)).mono_right
    (absolutelyContinuous_map_Icc_of_contDiffOn_derivWithin_pos hab hh hh').ae_le

/-- Globally Borel-measurable $h \in C^1([a, b])$ with $h' > 0$ is `QuasiMeasurePreserving`. -/
theorem quasiMeasurePreserving_of_contDiffOn_derivWithin_pos (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (hm : Measurable h) :
    QuasiMeasurePreserving h (volume.restrict (Icc a b)) (volume.restrict (Icc (h a) (h b))) :=
  ⟨hm.aemeasurable, absolutelyContinuous_map_Icc_of_contDiffOn_derivWithin_pos hab hh hh'⟩

/-- `smoothStieltjesInv` is unconditionally `QuasiMeasurePreserving` from $[h(a), h(b)]$ to
$[a, b]$. -/
theorem quasiMeasurePreserving_smoothStieltjesInv (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    QuasiMeasurePreserving (smoothStieltjesInv h a b)
      (volume.restrict (Icc (h a) (h b))) (volume.restrict (Icc a b)) := by
  have hq := quasiMeasurePreserving_of_contDiffOn_derivWithin_pos
    (lt_of_contDiffOn_derivWithin_pos hab hh hh') (contDiffOn_smoothStieltjesInv hab hh hh')
    (derivWithin_smoothStieltjesInv_pos hab hh hh')
    (continuous_smoothStieltjesInv hab hh hh').measurable
  rwa [smoothStieltjesInv_apply_self hab hh hh' ⟨le_rfl, hab.le⟩,
    smoothStieltjesInv_apply_self hab hh hh' ⟨hab.le, le_rfl⟩] at hq

/-- Pullback $L^p$ membership: if $f \in L^p[h(a), h(b)]$, then $f \circ h \in L^p[a, b]$. -/
theorem memLp_comp_of_contDiffOn_derivWithin_pos {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Icc (h a) (h b)))) :
    MemLp (f ∘ h) p (volume.restrict (Icc a b)) := by
  obtain ⟨m, hm, hm_le⟩ := exists_pos_le_derivWithin_Icc hab hh hh'
  have hmap_le := map_restrict_Icc_le_smul_of_contDiffOn_derivWithin_pos hab hh hh' hm hm_le
  exact (hf.of_measure_le_smul ENNReal.ofReal_ne_top hmap_le).comp_of_map
    (aemeasurable_Icc_of_contDiffOn hh)

/-- Pushforward $L^p$ membership along `smoothStieltjesInv`. -/
theorem memLp_comp_smoothStieltjesInv {p : ℝ≥0∞} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Icc a b))) :
    MemLp (g ∘ smoothStieltjesInv h a b) p (volume.restrict (Icc (h a) (h b))) := by
  have hg' : MemLp g p (volume.restrict
      (Icc (smoothStieltjesInv h a b (h a)) (smoothStieltjesInv h a b (h b)))) := by
    rwa [smoothStieltjesInv_apply_self hab hh hh' ⟨le_rfl, hab.le⟩,
      smoothStieltjesInv_apply_self hab hh hh' ⟨hab.le, le_rfl⟩]
  exact memLp_comp_of_contDiffOn_derivWithin_pos (lt_of_contDiffOn_derivWithin_pos hab hh hh')
    (contDiffOn_smoothStieltjesInv hab hh hh') (derivWithin_smoothStieltjesInv_pos hab hh hh') hg'

private lemma eLpNorm_comp_le_of_contDiffOn_derivWithin_pos {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {m : ℝ} (hm : 0 < m)
    (hm_le : ∀ t ∈ Icc a b, m ≤ derivWithin h (Icc a b) t) {f : ℝ → E}
    (hf : MemLp f p (volume.restrict (Icc (h a) (h b)))) :
    eLpNorm (f ∘ h) p (volume.restrict (Icc a b)) ≤
      (ENNReal.ofReal m⁻¹) ^ (1 / p).toReal * eLpNorm f p (volume.restrict (Icc (h a) (h b))) := by
  have hmap_le := map_restrict_Icc_le_smul_of_contDiffOn_derivWithin_pos hab hh hh' hm hm_le
  have hf_map := hf.of_measure_le_smul ENNReal.ofReal_ne_top hmap_le
  rw [← eLpNorm_map_measure hf_map.aestronglyMeasurable (aemeasurable_Icc_of_contDiffOn hh)]
  simpa only [smul_eq_mul] using eLpNorm_le_of_measure_le_smul hmap_le

private lemma toReal_ofReal_inv_rpow_one_div (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℝ} (hm : 0 < m) :
    ((ENNReal.ofReal m⁻¹) ^ (1 / p).toReal).toReal = m ^ (-(1 / p.toReal)) := by
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (inv_nonneg.mpr hm.le)]
  rcases eq_or_ne p ∞ with rfl | _
  · simp
  · rw [ENNReal.toReal_div, ENNReal.toReal_one, Real.inv_rpow hm.le, ← Real.rpow_neg hm.le]

private noncomputable def stieltjesPullbackLpCLMOfEq (p : ℝ≥0∞) [Fact (1 ≤ p)] {c d : ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (ha : h a = c) (hb : h b = d) :
    Lp ℝ p (volume.restrict (Icc c d)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) := by
  subst ha hb
  let m := (exists_pos_le_derivWithin_Icc hab hh hh').choose
  have hm : 0 < m := (exists_pos_le_derivWithin_Icc hab hh hh').choose_spec.1
  have hm_le := (exists_pos_le_derivWithin_Icc hab hh hh').choose_spec.2
  let hmem : ∀ f : Lp ℝ p (volume.restrict (Icc (h a) (h b))),
      MemLp (f ∘ h) p (volume.restrict (Icc a b)) :=
    fun f ↦ memLp_comp_of_contDiffOn_derivWithin_pos hab hh hh' (Lp.memLp f)
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (f ∘ h)
      map_add' := fun f g ↦ by
        ext1
        have hcomp := (tendsto_ae_Icc_of_contDiffOn_derivWithin_pos hab hh hh').eventually
          (Lp.coeFn_add f g)
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp (f ∘ h)) ((hmem g).toLp (g ∘ h)), (hmem f).coeFn_toLp,
          (hmem g).coeFn_toLp, hcomp] with t ht hadd hf hg hfg
        rw [ht, hadd, Pi.add_apply, hf, hg]; exact hfg
      map_smul' := fun c f ↦ by
        ext1
        have hcomp := (tendsto_ae_Icc_of_contDiffOn_derivWithin_pos hab hh hh').eventually
          (Lp.coeFn_smul c f)
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp (f ∘ h)),
          (hmem f).coeFn_toLp, hcomp] with t ht hsmul hf hcf
        rw [RingHom.id_apply, ht, hsmul, Pi.smul_apply, hf]; exact hcf }
    (m ^ (-(1 / p.toReal))) fun f ↦ ?_
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_toLp, Lp.norm_def, ← toReal_ofReal_inv_rpow_one_div p hm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
    (Lp.eLpNorm_ne_top f)) (eLpNorm_comp_le_of_contDiffOn_derivWithin_pos hab hh hh' hm hm_le f.2)

private lemma coeFn_stieltjesPullbackLpCLMOfEq (p : ℝ≥0∞) [Fact (1 ≤ p)] {c d : ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (ha : h a = c) (hb : h b = d) (f : Lp ℝ p (volume.restrict (Icc c d))) :
    (stieltjesPullbackLpCLMOfEq p hab hh hh' ha hb f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      f ∘ h := by
  subst ha hb
  change (((memLp_comp_of_contDiffOn_derivWithin_pos hab hh hh' (Lp.memLp f)).toLp
    (f ∘ h) : Lp ℝ p (volume.restrict (Icc a b))) : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] f ∘ h
  exact (memLp_comp_of_contDiffOn_derivWithin_pos hab hh hh' (Lp.memLp f)).coeFn_toLp

/-- Pullback continuous linear equivalence $R_h : L^p[h(a), h(b)] \simeq_L L^p[a, b]$ ($R_h f =
f \circ h$ a.e.) for $p \in [1, \infty]$. -/
noncomputable def stieltjesPullbackLpCLE (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    Lp ℝ p (volume.restrict (Icc (h a) (h b))) ≃L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) :=
  let hab' := lt_of_contDiffOn_derivWithin_pos hab hh hh'
  let hh_inv := contDiffOn_smoothStieltjesInv hab hh hh'
  let hh'_inv := derivWithin_smoothStieltjesInv_pos hab hh hh'
  let ha_inv := smoothStieltjesInv_apply_self hab hh hh' ⟨le_rfl, hab.le⟩
  let hb_inv := smoothStieltjesInv_apply_self hab hh hh' ⟨hab.le, le_rfl⟩
  let fwd := stieltjesPullbackLpCLMOfEq p hab hh hh' rfl rfl
  let rev := stieltjesPullbackLpCLMOfEq p hab' hh_inv hh'_inv ha_inv hb_inv
  { toLinearMap := fwd.toLinearMap, invFun := rev
    left_inv := fun f ↦ by
      ext1
      have hcomp := (quasiMeasurePreserving_smoothStieltjesInv hab hh hh').ae_eq_comp
        (coeFn_stieltjesPullbackLpCLMOfEq p hab hh hh' rfl rfl f)
      filter_upwards [coeFn_stieltjesPullbackLpCLMOfEq p hab' hh_inv hh'_inv ha_inv hb_inv (fwd f),
        hcomp, ae_restrict_mem measurableSet_Icc] with u hu hc hu_mem
      exact hu.trans (hc.trans (congrArg f (apply_smoothStieltjesInv hab hh hh' hu_mem)))
    right_inv := fun g ↦ by
      ext1
      have hcomp := (tendsto_ae_Icc_of_contDiffOn_derivWithin_pos hab hh hh').eventually
        (coeFn_stieltjesPullbackLpCLMOfEq p hab' hh_inv hh'_inv ha_inv hb_inv g)
      filter_upwards [coeFn_stieltjesPullbackLpCLMOfEq p hab hh hh' rfl rfl (rev g), hcomp,
        ae_restrict_mem measurableSet_Icc] with t ht hc ht_mem
      exact ht.trans (hc.trans (congrArg g (smoothStieltjesInv_apply_self hab hh hh' ht_mem)))
    continuous_toFun := fwd.continuous, continuous_invFun := rev.continuous }

/-- Almost-everywhere evaluation formula: $R_h(f) = f \circ h$ a.e. on $[a, b]$. -/
theorem coeFn_stieltjesPullbackLpCLE (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (f : Lp ℝ p (volume.restrict (Icc (h a) (h b)))) :
    (stieltjesPullbackLpCLE p hab hh hh' f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)] f ∘ h :=
  coeFn_stieltjesPullbackLpCLMOfEq p hab hh hh' rfl rfl f

/-- Almost-everywhere evaluation formula: $R_h^{-1}(g) = g \circ h^{-1}$ a.e. on $[h(a), h(b)]$. -/
theorem coeFn_stieltjesPullbackLpCLE_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (g : Lp ℝ p (volume.restrict (Icc a b))) :
    ((stieltjesPullbackLpCLE p hab hh hh').symm g : ℝ → ℝ) =ᵐ[
      volume.restrict (Icc (h a) (h b))] g ∘ smoothStieltjesInv h a b :=
  coeFn_stieltjesPullbackLpCLMOfEq p (lt_of_contDiffOn_derivWithin_pos hab hh hh')
    (contDiffOn_smoothStieltjesInv hab hh hh') (derivWithin_smoothStieltjesInv_pos hab hh hh')
    (smoothStieltjesInv_apply_self hab hh hh' ⟨le_rfl, hab.le⟩)
    (smoothStieltjesInv_apply_self hab hh hh' ⟨hab.le, le_rfl⟩) g

private lemma coeFn_toLp_of_Icc_eq {p : ℝ≥0∞} {u₁ v₁ u₂ v₂ : ℝ} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {g : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Icc u₁ v₁))) :
    (hg.toLp g : ℝ → ℝ) =ᵐ[volume.restrict (Icc u₂ v₂)] g := by subst hu hv; exact hg.coeFn_toLp

private lemma cle_heq_of_Icc_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₁ v₁ u₂ v₂ c d : ℝ}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (e₁ : Lp ℝ p (volume.restrict (Icc u₁ v₁)) ≃L[ℝ] Lp ℝ p (volume.restrict (Icc c d)))
    (e₂ : Lp ℝ p (volume.restrict (Icc u₂ v₂)) ≃L[ℝ] Lp ℝ p (volume.restrict (Icc c d)))
    (hfg : ∀ (f : ℝ → ℝ) (hf₁ : MemLp f p (volume.restrict (Icc u₁ v₁)))
      (hf₂ : MemLp f p (volume.restrict (Icc u₂ v₂))), e₁ (hf₁.toLp f) = e₂ (hf₂.toLp f)) :
    e₁ ≍ e₂ := by
  subst hu hv; refine heq_of_eq (DFunLike.ext e₁ e₂ fun g ↦ ?_)
  simpa only [Lp.toLp_coeFn] using hfg g (Lp.memLp g) (Lp.memLp g)

/-- Homogeneous `MemLp.toLp` form of $R_h^{-1} = R_{h^{-1}}$ in $L^p[h(a), h(b)]$. -/
theorem stieltjesPullbackLpCLE_symm_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Icc a b))) (hg' : MemLp g p (volume.restrict
      (Icc (smoothStieltjesInv h a b (h a)) (smoothStieltjesInv h a b (h b))))) :
    (stieltjesPullbackLpCLE p hab hh hh').symm (hg.toLp g) =
      stieltjesPullbackLpCLE p (lt_of_contDiffOn_derivWithin_pos hab hh hh')
        (contDiffOn_smoothStieltjesInv hab hh hh')
        (derivWithin_smoothStieltjesInv_pos hab hh hh') (hg'.toLp g) := by
  ext1
  have h1 := coeFn_stieltjesPullbackLpCLE_symm p hab hh hh' (hg.toLp g)
  have h2 := coeFn_stieltjesPullbackLpCLE p (lt_of_contDiffOn_derivWithin_pos hab hh hh')
    (contDiffOn_smoothStieltjesInv hab hh hh')
    (derivWithin_smoothStieltjesInv_pos hab hh hh') (hg'.toLp g)
  have hq := quasiMeasurePreserving_smoothStieltjesInv hab hh hh'
  exact (h1.trans (hq.ae_eq_comp hg.coeFn_toLp)).trans (h2.trans (hq.ae_eq_comp
    (coeFn_toLp_of_Icc_eq (smoothStieltjesInv_apply_self hab hh hh' ⟨le_rfl, hab.le⟩)
      (smoothStieltjesInv_apply_self hab hh hh' ⟨hab.le, le_rfl⟩) hg'))).symm

/-- Inverse pullback operator identity $R_h^{-1} = R_{h^{-1}}$ across $h^{-1}(h(a)) = a$ and
$h^{-1}(h(b)) = b$. -/
theorem stieltjesPullbackLpCLE_symm_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) :
    (stieltjesPullbackLpCLE p hab hh hh').symm ≍
      stieltjesPullbackLpCLE p (lt_of_contDiffOn_derivWithin_pos hab hh hh')
        (contDiffOn_smoothStieltjesInv hab hh hh')
        (derivWithin_smoothStieltjesInv_pos hab hh hh') :=
  cle_heq_of_Icc_eq (smoothStieltjesInv_apply_self hab hh hh' ⟨le_rfl, hab.le⟩).symm
    (smoothStieltjesInv_apply_self hab hh hh' ⟨hab.le, le_rfl⟩).symm
    _ _ fun _ hf₁ hf₂ ↦ stieltjesPullbackLpCLE_symm_toLp p hab hh hh' hf₁ hf₂

/-- Quantitative $L^p$ norm bound: $\|R_h f\|_{L^p[a, b]} \le m^{-1/p} \|f\|_{L^p[h(a), h(b)]}$
whenever $0 < m \le h'$ on $[a, b]$. -/
theorem norm_stieltjesPullbackLpCLE_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b m : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t) (hm : 0 < m)
    (hm_le : ∀ t ∈ Icc a b, m ≤ derivWithin h (Icc a b) t)
    (f : Lp ℝ p (volume.restrict (Icc (h a) (h b)))) :
    ‖stieltjesPullbackLpCLE p hab hh hh' f‖ ≤ m ^ (-(1 / p.toReal)) * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_stieltjesPullbackLpCLE p hab hh hh' f),
    ← toReal_ofReal_inv_rpow_one_div p hm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
    (Lp.eLpNorm_ne_top f)) (eLpNorm_comp_le_of_contDiffOn_derivWithin_pos hab hh hh' hm hm_le
      (Lp.memLp f))

/-- At $p = 1$, $\|R_h f\|_{L^1[a, b]} \le m^{-1} \|f\|_{L^1[h(a), h(b)]}$ for $0 < m \le h'$. -/
theorem norm_stieltjesPullbackLpCLE_one_apply_le {a b m : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContDiffOn ℝ 1 h (Icc a b)) (hh' : ∀ t ∈ Icc a b, 0 < derivWithin h (Icc a b) t)
    (hm : 0 < m) (hm_le : ∀ t ∈ Icc a b, m ≤ derivWithin h (Icc a b) t)
    (f : Lp ℝ 1 (volume.restrict (Icc (h a) (h b)))) :
    ‖stieltjesPullbackLpCLE 1 hab hh hh' f‖ ≤ m⁻¹ * ‖f‖ := by
  simpa [Real.rpow_neg_one] using norm_stieltjesPullbackLpCLE_apply_le 1 hab hh hh' hm hm_le f

/-- Counterexample showing that for $p = 2$, $h(t) = 4t$ on $[0, 1]$ ($m = 4$), and $f = 1$,
$\|R_h f\|_{L^2[0, 1]} = 1 > m^{-1} \|f\|_{L^2[0, 4]} = 1/2$, while $m^{-1/2} \|f\| = 1$. -/
theorem exists_counterexample_stieltjesPullbackLpCLE_l1_bound_at_two :
    let h : ℝ → ℝ := fun t ↦ 4 * t
    ∃ (hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1))
      (hh' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin h (Icc 0 1) t)
      (f : Lp ℝ 2 (volume.restrict (Icc (h 0) (h 1)))),
      (4 : ℝ)⁻¹ * ‖f‖ < ‖stieltjesPullbackLpCLE 2 (zero_lt_one' ℝ) hh hh' f‖ := by
  intro h
  have hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1) :=
    contDiffOn_const.mul contDiffOn_id
  have hh' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin h (Icc 0 1) t := fun t ht ↦ by
    have hd : HasDerivWithinAt h 4 (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht)]; norm_num
  have hnorm_const (c d : ℝ) (hcd : c < d) :
      ‖Lp.const 2 (volume.restrict (Icc c d)) (1 : ℝ)‖ = (d - c) ^ (1 / 2 : ℝ) := by
    have hconst : Function.const ℝ (1 : ℝ) = fun _ : ℝ ↦ (1 : ℝ) := rfl
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_const 2 (volume.restrict (Icc c d)) (1 : ℝ)),
      hconst, eLpNorm_const (c := (1 : ℝ)) (by norm_num) (by simp [hcd])]
    simp only [eNorm_one, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le)]
  let f := Lp.const 2 (volume.restrict (Icc (h 0) (h 1))) (1 : ℝ)
  have hnorm_f : ‖f‖ = 2 := by
    rw [hnorm_const (h 0) (h 1) (by norm_num [h])]
    have : h 1 - h 0 = 4 := by norm_num [h]
    rw [this, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hRf : stieltjesPullbackLpCLE 2 (zero_lt_one' ℝ) hh hh' f =
      Lp.const 2 (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ) := by
    ext1
    filter_upwards [coeFn_stieltjesPullbackLpCLE 2 (zero_lt_one' ℝ) hh hh' f,
      (tendsto_ae_Icc_of_contDiffOn_derivWithin_pos (zero_lt_one' ℝ) hh hh').eventually
        (Lp.coeFn_const 2 (volume.restrict (Icc (h 0) (h 1))) (1 : ℝ)),
      Lp.coeFn_const 2 (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ)] with t ht1 ht2 ht3
    rw [ht1, Function.comp_apply, ht2, ht3, Function.const_apply, Function.const_apply]
  have hnorm_Rf : ‖stieltjesPullbackLpCLE 2 (zero_lt_one' ℝ) hh hh' f‖ = 1 := by
    rw [hRf, hnorm_const 0 1 zero_lt_one]
    simp
  refine ⟨hh, hh', f, ?_⟩
  rw [hnorm_f, hnorm_Rf]
  norm_num

end PullbackLp

end Papers.arxiv_2309_07148
