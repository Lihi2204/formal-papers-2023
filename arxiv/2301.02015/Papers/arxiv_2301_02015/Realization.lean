module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import PaperLib.Dynamics.ToralMixing.AnalyticSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_02015.Defs

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Fourier.Monomial

/-!
# Canonical Spectral Moving-Average Realization

Constructs a canonical stationary moving-average random field `canonicalLinearRandomField2D` on
`canonicalGaussMeasure` for every even nonnegative spectral density $f \in L^1(\Pi^2)$, yielding a
concrete probability-space realization of `LinearRandomField2D` in Donatas Surgailis, *Scaling
transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`).

## Main declarations
- `canonicalGaussMeasure`, `isProbabilityMeasure_canonicalGaussMeasure`: canonical i.i.d.
  $\mathcal{N}(0, 1)$ innovation probability measure on $\mathbb{Z}^2 \to \mathbb{R}$.
- `canonicalMACoeff`, `canonicalMAField`, `canonicalLinearRandomField2D`: concrete spectral
  moving-average realization of `LinearRandomField2D` for any even nonnegative $f \in L^1(\Pi^2)$.
- `canonicalLinearRandomField2D_f`, `map_canonicalLinearRandomField2D_eps`: definitional
  simplification for the spectral density and standard normal law of innovations.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{Xlin}`.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace Pointwise

section CanonicalRealization

/-- Canonical i.i.d. standard Gaussian innovation space measure on $\mathbb{Z}^2 \to \mathbb{R}$. -/
noncomputable def canonicalGaussMeasure : Measure ((ℤ × ℤ) → ℝ) :=
  Measure.infinitePi (fun _ : ℤ × ℤ ↦ gaussianReal 0 1)

/-- `canonicalGaussMeasure` is a probability measure. -/
theorem isProbabilityMeasure_canonicalGaussMeasure :
    IsProbabilityMeasure canonicalGaussMeasure := by
  rw [canonicalGaussMeasure]
  infer_instance

local instance instIsProbabilityMeasureCanonicalGauss :
    IsProbabilityMeasure canonicalGaussMeasure :=
  isProbabilityMeasure_canonicalGaussMeasure

private def iocHalf : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}

private noncomputable def torusToPiVec (z : UnitAddTorus (Fin 2)) : ℝ × ℝ :=
  let y := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) z
  (2 * Real.pi * y.1 0, 2 * Real.pi * y.1 1)

private lemma measurable_torusToPiVec : Measurable torusToPiVec := by
  have hm := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ))).measurable
  exact (measurable_const.mul
      ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp hm))).prodMk
    (measurable_const.mul ((measurable_pi_apply 1).comp (measurable_subtype_coe.comp hm)))

private lemma measurableSet_iocHalf : MeasurableSet iocHalf :=
  MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc

private lemma iocHalf_smul_eq :
    (2 * Real.pi) • iocHalf =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ h2pi.ne']
  simp only [iocHalf, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Set.mem_pi,
    Set.mem_univ, forall_true_left, Set.mem_Ioc]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h1 h2pi
      nlinarith [mul_inv_cancel₀ h2pi.ne']
    · have := mul_le_mul_of_nonneg_left h2 h2pi.le
      nlinarith [mul_inv_cancel₀ h2pi.ne']
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr h2pi)
      nlinarith [mul_inv_cancel₀ h2pi.ne']
    · have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr h2pi.le)
      nlinarith [mul_inv_cancel₀ h2pi.ne']

private lemma Ioc_piBox_ae_eq_vol :
    (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) =ᵐ[volume] piBox := by
  have h1 : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ -Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (-Real.pi))
  have h2 : ∀ᵐ u : ℝ × ℝ ∂volume, u.2 ≠ -Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (-Real.pi))
  filter_upwards [h1, h2] with u hu1 hu2
  simp only [Set.mem_prod, Set.mem_Ioc, piBox_def, Set.mem_Icc]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a.1.le, a.2⟩, ⟨b.1.le, b.2⟩⟩,
    fun ⟨a, b⟩ ↦ ⟨⟨lt_of_le_of_ne a.1 hu1.symm, a.2⟩, ⟨lt_of_le_of_ne b.1 hu2.symm, b.2⟩⟩⟩

private lemma integral_torus_eq_piBox_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : UnitAddTorus (Fin 2) → E) :
    ∫ z : UnitAddTorus (Fin 2), h z =
      (2 * Real.pi) ^ (-2 : ℝ) •
        ∫ u in piBox, h (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2)]
  have hpre_torus :
      ∫ z : UnitAddTorus (Fin 2), h z ∂(Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle) =
        ∫ x : Fin 2 → ℝ in iocHalf, h (fun i ↦ (x i : UnitAddCircle)) :=
    UnitAddTorus.integral_preimage h (fun _ ↦ (-1 / 2 : ℝ))
  rw [hpre_torus]
  have hsmul := Measure.setIntegral_comp_smul_of_pos
    (μ := (volume : Measure (Fin 2 → ℝ)))
    (fun y : Fin 2 → ℝ ↦ h (fun i ↦ (((y i / (2 * Real.pi) : ℝ) : UnitAddCircle))))
    iocHalf h2pi
  have hlhs : (fun x : Fin 2 → ℝ ↦
      h (fun i ↦ ((((2 * Real.pi) • x) i / (2 * Real.pi) : ℝ) : UnitAddCircle))) =
      fun x : Fin 2 → ℝ ↦ h (fun i ↦ (x i : UnitAddCircle)) := by
    ext x
    congr 1 with i
    simp [mul_div_cancel_left₀ _ h2pi.ne']
  rw [hlhs] at hsmul
  have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hsmul, hfin, iocHalf_smul_eq]
  have hpow : ((2 * Real.pi) ^ (2 : ℕ))⁻¹ = (2 * Real.pi) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg h2pi.le, Real.rpow_two]
  rw [hpow]
  congr 1
  let eFin := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp : MeasurePreserving eFin.symm volume volume := by
    simpa only [volume_pi, Measure.volume_eq_prod] using
      (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).symm
  have hpre : eFin.symm ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi) =
      Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, eFin, MeasurableEquiv.piFinTwo_symm_apply]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩
  have hset := hmp.setIntegral_preimage_emb eFin.symm.measurableEmbedding
    (fun y : Fin 2 → ℝ ↦ h (fun i ↦ ((y i / (2 * Real.pi) : ℝ) : UnitAddCircle)))
    (Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi))
  rw [hpre] at hset
  rw [← hset, Measure.restrict_congr_set Ioc_piBox_ae_eq_vol]
  rfl

private lemma map_torusToPiVec :
    Measure.map torusToPiVec (volume : Measure (UnitAddTorus (Fin 2))) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-2 : ℝ)) • volume.restrict piBox := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let eIoc := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ))
  let c : ℝˣ := Units.mk0 (2 * Real.pi) h2pi.ne'
  let T : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.smul c
  let eFin := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hcomp : torusToPiVec = eFin ∘ T ∘ Subtype.val ∘ eIoc := by
    ext z <;> simp [torusToPiVec, eIoc, T, c, eFin, Units.smul_def]
  have hmap_ioc :
      Measure.map eIoc (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle) =
        Measure.comap Subtype.val (volume : Measure (Fin 2 → ℝ)) :=
    (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ))).map_eq
  have hsub_mc : Measure.map (Subtype.val : ↥iocHalf → Fin 2 → ℝ)
      (Measure.comap Subtype.val (volume : Measure (Fin 2 → ℝ))) =
      (volume : Measure (Fin 2 → ℝ)).restrict iocHalf := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_iocHalf).map_comap,
      Subtype.range_coe_subtype]
    rfl
  have hstep1 : Measure.map (Subtype.val ∘ eIoc)
      (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle) =
      (volume : Measure (Fin 2 → ℝ)).restrict iocHalf := by
    rw [← Measure.map_map measurable_subtype_coe eIoc.measurable, hmap_ioc]
    exact hsub_mc
  have hS_pi_meas : MeasurableSet
      (Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hT_pre : T ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi) = iocHalf := by
    rw [← iocHalf_smul_eq]
    ext x
    change (2 * Real.pi) • x ∈ (2 * Real.pi) • iocHalf ↔ x ∈ iocHalf
    rw [Set.smul_mem_smul_set_iff₀ h2pi.ne']
  have hT_map_vol : Measure.map T (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-2 : ℝ)) • (volume : Measure (Fin 2 → ℝ)) := by
    have : Measure.IsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) :=
      MeasureTheory.isAddHaarMeasure_volume_pi (Fin 2)
    have hm := Measure.map_addHaar_smul (μ := (volume : Measure (Fin 2 → ℝ))) h2pi.ne'
    have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    have hpow : |((2 * Real.pi) ^ Module.finrank ℝ (Fin 2 → ℝ))⁻¹| =
        (2 * Real.pi) ^ (-2 : ℝ) := by
      rw [hfin, abs_of_pos (by positivity), Real.rpow_neg h2pi.le, Real.rpow_two]
    rw [hpow] at hm
    exact hm
  have hstep2 : Measure.map T ((volume : Measure (Fin 2 → ℝ)).restrict iocHalf) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-2 : ℝ)) •
        (volume : Measure (Fin 2 → ℝ)).restrict
          (Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi)) := by
    ext u hu
    rw [Measure.map_apply T.measurable hu, Measure.restrict_apply (T.measurable hu),
      smul_apply, Measure.restrict_apply hu, ← hT_pre, ← Set.preimage_inter,
      ← Measure.map_apply T.measurable (hu.inter hS_pi_meas), hT_map_vol, smul_apply]
  have hmp_fin : MeasurePreserving eFin volume volume := by
    simpa only [volume_pi, Measure.volume_eq_prod] using
      measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))
  have h_eFin_pre : eFin ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      eFin, MeasurableEquiv.piFinTwo_apply]
    exact ⟨fun ⟨h1, h2⟩ i ↦ by fin_cases i <;> [exact h1; exact h2], fun h ↦ ⟨h 0, h 1⟩⟩
  have h_prod_meas : MeasurableSet (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2), hcomp,
    ← Measure.map_map eFin.measurable (T.measurable.comp
      (measurable_subtype_coe.comp eIoc.measurable)),
    ← Measure.map_map T.measurable (measurable_subtype_coe.comp eIoc.measurable)]
  change Measure.map eFin (Measure.map T (Measure.map (Subtype.val ∘ eIoc)
    (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle))) = _
  rw [hstep1, hstep2, Measure.map_smul _ eFin.measurable.aemeasurable]
  congr 1
  ext u hu
  rw [Measure.map_apply eFin.measurable hu, Measure.restrict_apply (eFin.measurable hu),
    Measure.restrict_congr_set Ioc_piBox_ae_eq_vol.symm, Measure.restrict_apply hu,
    ← h_eFin_pre, ← Set.preimage_inter,
    ← Measure.map_apply eFin.measurable (hu.inter h_prod_meas), hmp_fin.map_eq]

private lemma torusToPiVec_comp_coe_ae (h2pi : (0 : ℝ) < 2 * Real.pi) :
    ∀ᵐ u : ℝ × ℝ ∂volume.restrict piBox,
      torusToPiVec (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) = u := by
  have h1 : ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ -Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (-Real.pi))
  have h2 : ∀ᵐ u : ℝ × ℝ ∂volume, u.2 ≠ -Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (-Real.pi))
  rw [piBox_def, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [h1, h2] with u hu1 hu2 hu_pi
  have hu_mem : u ∈ piBox := hu_pi
  rw [mem_piBox_iff] at hu_mem
  let eIoc := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ))
  let y : {x : Fin 2 → ℝ // ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} :=
    ⟨![u.1 / (2 * Real.pi), u.2 / (2 * Real.pi)], fun i ↦ by
      fin_cases i
      · exact ⟨(lt_div_iff₀ h2pi).mpr (by
            linarith [lt_of_le_of_ne hu_mem.1.1 hu1.symm]),
          (div_le_iff₀ h2pi).mpr (by linarith [hu_mem.1.2])⟩
      · exact ⟨(lt_div_iff₀ h2pi).mpr (by
            linarith [lt_of_le_of_ne hu_mem.2.1 hu2.symm]),
          (div_le_iff₀ h2pi).mpr (by linarith [hu_mem.2.2])⟩⟩
  have hsymm : eIoc.symm y =
      fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
    ext i; fin_cases i <;> rfl
  have happ : eIoc (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) = y := by
    rw [← hsymm, eIoc.apply_symm_apply]
  dsimp only [torusToPiVec]
  change (2 * Real.pi * (eIoc _).1 0, 2 * Real.pi * (eIoc _).1 1) = u
  rw [happ]
  ext <;> simp [y, mul_div_cancel₀ _ h2pi.ne']

private noncomputable def torusSpecFn (f : ℝ × ℝ → ℝ) (z : UnitAddTorus (Fin 2)) : ℂ :=
  ((2 * Real.pi * Real.sqrt (f (torusToPiVec z)) : ℝ) : ℂ)

private lemma memLp_torusSpecFn {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) :
    MemLp (torusSpecFn f) 2 (volume : Measure (UnitAddTorus (Fin 2))) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmeas_c : AEStronglyMeasurable (torusSpecFn f) volume := by
    have hc : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ))
        (Measure.map torusToPiVec (volume : Measure (UnitAddTorus (Fin 2)))) := by
      rw [map_torusToPiVec]
      have hbase :
          AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ))
            (volume.restrict piBox) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.mul Real.continuous_sqrt)).comp_aestronglyMeasurable
          hf_int.aestronglyMeasurable
      exact hbase.smul_measure (ENNReal.ofReal ((2 * Real.pi) ^ (-2 : ℝ)))
    exact hc.comp_measurable measurable_torusToPiVec
  have hsq_int : Integrable (fun z ↦ ‖torusSpecFn f z‖ ^ (2 : ℕ)) volume := by
    have hmap : Integrable (fun u : ℝ × ℝ ↦ ‖((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ)‖ ^ (2 : ℕ))
        (Measure.map torusToPiVec (volume : Measure (UnitAddTorus (Fin 2)))) := by
      rw [map_torusToPiVec]
      refine ((hf_int.const_mul ((2 * Real.pi) ^ 2)).congr (.of_forall fun u ↦ ?_)).smul_measure
        ENNReal.ofReal_ne_top
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (hf_nn u)]
      ring
    exact (integrable_map_measure hmap.aestronglyMeasurable
      measurable_torusToPiVec.aemeasurable).mp hmap
  exact (memLp_two_iff_integrable_sq_norm hmeas_c).mpr hsq_int

private lemma mFourierCoeff_torusSpecFn_im_eq_zero {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (k : Fin 2 → ℤ) :
    (UnitAddTorus.mFourierCoeff (torusSpecFn f) k).im = 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    integral_torus_eq_piBox_real]
  have hint_ae :
      (∫ u in piBox,
        UnitAddTorus.mFourier (-k)
            (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) •
          torusSpecFn f (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle))) =
      ∫ u in piBox,
        Complex.exp (-Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ))) *
          ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ) := by
    refine setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mp
      (torusToPiVec_comp_coe_ae h2pi)] with u hu hmem
    have hu := hu hmem
    have heq_f : torusSpecFn f
        (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ) := by
      simp [torusSpecFn, hu]
    have heq_m : UnitAddTorus.mFourier (-k)
        (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        Complex.exp (-Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ))) := by
      change UnitAddTorus.mFourier (-k) (fun i ↦ (((![u.1 / (2 * Real.pi),
        u.2 / (2 * Real.pi)] : Fin 2 → ℝ) i : ℝ) : UnitAddCircle)) = _
      rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
      congr 1
      simp only [Fin.sum_univ_two, Pi.neg_apply, Int.cast_neg, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      push_cast
      field_simp [Real.pi_pos.ne']
      ring
    rw [smul_eq_mul, heq_f, heq_m]
  have hsmul : ((2 * Real.pi) ^ (-2 : ℝ) •
      ∫ u in piBox,
        UnitAddTorus.mFourier (-k)
            (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) •
          torusSpecFn f (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle))).im =
      (2 * Real.pi) ^ (-2 : ℝ) *
        (∫ u in piBox,
          Complex.exp (-Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ))) *
            ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ)).im := by
    rw [hint_ae, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  rw [hsmul]
  have h_box_meas : MeasurableSet piBox := measurableSet_Icc.prod measurableSet_Icc
  have hint_sqrt : IntegrableOn (fun u ↦ Real.sqrt (f u)) piBox volume := by
    have hpi_fin : volume piBox < ∞ := by
      rw [piBox_def, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    refine (hf_int.norm.add (integrableOn_const hpi_fin.ne (C := (1 : ℝ)))).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem h_box_meas] with u _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply, Real.norm_of_nonneg (hf_nn u)]
    exact Real.sqrt_le_iff.mpr ⟨by linarith [hf_nn u], by nlinarith [hf_nn u]⟩
  have hexp_norm : ∀ u : ℝ × ℝ,
      ‖Complex.exp (-Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ)))‖ = 1 :=
    fun u ↦ by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.add_re]
  have hint_c : IntegrableOn (fun u : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ))) *
        ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ)) piBox volume :=
    (hint_sqrt.const_mul (2 * Real.pi)).mono'
      ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((continuous_const.mul Real.continuous_sqrt).comp_aestronglyMeasurable
            hf_int.aestronglyMeasurable)))
      (ae_restrict_of_forall_mem h_box_meas fun u _ ↦ by
        rw [norm_mul, hexp_norm u, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg h2pi.le (Real.sqrt_nonneg _))])
  change (2 * Real.pi) ^ (-2 : ℝ) * (Complex.imCLM (∫ u in piBox,
    Complex.exp (-Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ))) *
      ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ))) = 0
  rw [← Complex.imCLM.integral_comp_comm hint_c]
  have him_eq : (∫ u in piBox, Complex.imCLM
      (Complex.exp (-Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ))) *
        ((2 * Real.pi * Real.sqrt (f u) : ℝ) : ℂ))) =
      ∫ u in piBox, -Real.sin ((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2) *
        (2 * Real.pi * Real.sqrt (f u)) := by
    refine setIntegral_congr_fun h_box_meas fun u _ ↦ ?_
    let θ : ℝ := -((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2)
    have hexp_arg : -Complex.I * ((k 0 : ℂ) * (u.1 : ℂ) + (k 1 : ℂ) * (u.2 : ℂ)) =
        (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [Complex.imCLM_apply, hexp_arg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, θ, Real.sin_neg]
    ring
  rw [him_eq]
  have hmp_neg : MeasurePreserving (Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume := by
    have hmp :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    rwa [← Measure.volume_eq_prod] at hmp
  have hneg_pre : (Neg.neg : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox := by
    ext u
    simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_neg, Prod.snd_neg, Set.mem_Icc]
    constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hneg_int := hmp_neg.setIntegral_preimage_emb
    (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    (fun u : ℝ × ℝ ↦ -Real.sin ((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2) *
      (2 * Real.pi * Real.sqrt (f u))) piBox
  rw [hneg_pre] at hneg_int
  have hodd : ∫ u in piBox, -Real.sin ((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2) *
        (2 * Real.pi * Real.sqrt (f u)) =
      -∫ u in piBox, -Real.sin ((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2) *
        (2 * Real.pi * Real.sqrt (f u)) := by
    conv_lhs => rw [← hneg_int]
    rw [← integral_neg]
    refine setIntegral_congr_fun h_box_meas fun u hu ↦ ?_
    change -Real.sin ((k 0 : ℝ) * (-u.1) + (k 1 : ℝ) * (-u.2)) *
        (2 * Real.pi * Real.sqrt (f (-u.1, -u.2))) =
      -(-Real.sin ((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2) * (2 * Real.pi * Real.sqrt (f u)))
    rw [hf_even u hu, show (k 0 : ℝ) * (-u.1) + (k 1 : ℝ) * (-u.2) =
      -((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2) by ring, Real.sin_neg]
    ring
  have hzero : ∫ u in piBox, -Real.sin ((k 0 : ℝ) * u.1 + (k 1 : ℝ) * u.2) *
      (2 * Real.pi * Real.sqrt (f u)) = 0 := by linarith
  rw [hzero, mul_zero]

private lemma mFourierCoeff_torusSpecFn_eq_ofReal {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (k : Fin 2 → ℤ) :
    ((UnitAddTorus.mFourierCoeff (torusSpecFn f) k).re : ℂ) =
      UnitAddTorus.mFourierCoeff (torusSpecFn f) k :=
  Complex.ext rfl (mFourierCoeff_torusSpecFn_im_eq_zero hf_nn hf_int hf_even k).symm

private def eFin2Int : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
  ⟨fun n ↦ (n 0, n 1), fun p ↦ ![p.1, p.2], fun n ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩

/-- Canonical moving-average coefficients $a(\mathbf{s})$ defined as the real Fourier coefficients
of $(2\pi) \sqrt{f}$ on the 2-torus. -/
noncomputable def canonicalMACoeff (f : ℝ × ℝ → ℝ) (s : ℤ × ℤ) : ℝ :=
  (UnitAddTorus.mFourierCoeff (torusSpecFn f) (eFin2Int.symm s)).re

private lemma canonicalMACoeff_coeff {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff ((memLp_torusSpecFn hf_nn hf_int).toLp (torusSpecFn f) :
      UnitAddTorus (Fin 2) → ℂ) n = (canonicalMACoeff f (eFin2Int n) : ℂ) := by
  have hg_eq : UnitAddTorus.mFourierCoeff ((memLp_torusSpecFn hf_nn hf_int).toLp (torusSpecFn f) :
      UnitAddTorus (Fin 2) → ℂ) n = UnitAddTorus.mFourierCoeff (torusSpecFn f) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_torusSpecFn hf_nn hf_int).coeFn_toLp] with z hz
    rw [hz]
  dsimp only [canonicalMACoeff]
  rw [hg_eq, ← mFourierCoeff_torusSpecFn_eq_ofReal hf_nn hf_int hf_even n,
    eFin2Int.symm_apply_apply]

private lemma summable_sq_canonicalMACoeff {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u) :
    Summable (fun s : ℤ × ℤ ↦ canonicalMACoeff f s ^ 2) := by
  let gLp := (memLp_torusSpecFn hf_nn hf_int).toLp (torusSpecFn f)
  have hs := UnitAddTorus.summable_sq_mFourierCoeff_vol gLp
  have heq : (fun n : Fin 2 → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff (gLp : UnitAddTorus (Fin 2) → ℂ) n‖ ^ 2) =
      fun n ↦ canonicalMACoeff f (eFin2Int n) ^ 2 := by
    ext n
    rw [canonicalMACoeff_coeff hf_nn hf_int hf_even n, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq] at hs
  exact eFin2Int.summable_iff.mp hs

private noncomputable def canonicalEps (s : ℤ × ℤ) (ω : (ℤ × ℤ) → ℝ) : ℝ := ω s

private lemma measurePreserving_canonicalEps (s : ℤ × ℤ) :
    MeasurePreserving (canonicalEps s) canonicalGaussMeasure (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ ↦ gaussianReal 0 1) s

private lemma memLp_canonicalEps (s : ℤ × ℤ) :
    MemLp (canonicalEps s) 2 canonicalGaussMeasure :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (measurePreserving_canonicalEps s)

private lemma integral_canonicalEps (s : ℤ × ℤ) :
    ∫ ω, canonicalEps s ω ∂canonicalGaussMeasure = 0 := by
  have hm : AEMeasurable (canonicalEps s) canonicalGaussMeasure :=
    (measurable_pi_apply s).aemeasurable
  change ∫ ω, id (canonicalEps s ω) ∂canonicalGaussMeasure = 0
  rw [← integral_map hm measurable_id.aestronglyMeasurable,
    (measurePreserving_canonicalEps s).map_eq]
  exact integral_id_gaussianReal

private lemma integral_canonicalEps_sq (s : ℤ × ℤ) :
    ∫ ω, canonicalEps s ω ^ 2 ∂canonicalGaussMeasure = 1 := by
  have hm : AEMeasurable (canonicalEps s) canonicalGaussMeasure :=
    (measurable_pi_apply s).aemeasurable
  change ∫ ω, (fun x : ℝ ↦ x ^ 2) (canonicalEps s ω) ∂canonicalGaussMeasure = 1
  rw [← integral_map hm (continuous_pow 2).aestronglyMeasurable,
    (measurePreserving_canonicalEps s).map_eq]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  change Var[id; gaussianReal 0 1] = (1 : ℝ≥0) at hv
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simpa [integral_id_gaussianReal] using hv

private lemma iIndepFun_canonicalEps :
    iIndepFun canonicalEps canonicalGaussMeasure := by
  change iIndepFun (fun s ω ↦ ω s) (Measure.infinitePi fun _ : ℤ × ℤ ↦ gaussianReal 0 1)
  exact iIndepFun_infinitePi (P := fun _ : ℤ × ℤ ↦ gaussianReal 0 1) fun _ ↦ measurable_id

private lemma identDistrib_canonicalEps (s : ℤ × ℤ) :
    IdentDistrib (canonicalEps s) (canonicalEps (0, 0))
      canonicalGaussMeasure canonicalGaussMeasure :=
  ⟨(measurable_pi_apply s).aemeasurable, (measurable_pi_apply (0, 0)).aemeasurable,
    by rw [(measurePreserving_canonicalEps s).map_eq,
      (measurePreserving_canonicalEps (0, 0)).map_eq]⟩

private noncomputable def canonicalEpsLp (s : ℤ × ℤ) :
    Lp ℝ 2 canonicalGaussMeasure :=
  (memLp_canonicalEps s).toLp (canonicalEps s)

private lemma orthonormal_canonicalEpsLp : Orthonormal ℝ canonicalEpsLp := by
  rw [orthonormal_iff_ite]
  intro u v
  rw [L2.inner_def]
  have hae : (fun ω ↦ ⟪canonicalEpsLp u ω, canonicalEpsLp v ω⟫_ℝ) =ᵐ[canonicalGaussMeasure]
      fun ω ↦ canonicalEps u ω * canonicalEps v ω := by
    dsimp only [canonicalEpsLp]
    filter_upwards [(memLp_canonicalEps u).coeFn_toLp,
      (memLp_canonicalEps v).coeFn_toLp] with ω hu hv
    rw [hu, hv, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  by_cases huv : u = v
  · subst huv
    simp_rw [← sq]
    simpa using integral_canonicalEps_sq u
  · simp only [huv, ↓reduceIte]
    have hind := iIndepFun_canonicalEps.indepFun huv
    rw [hind.integral_fun_mul_eq_mul_integral
      (memLp_canonicalEps u).aestronglyMeasurable (memLp_canonicalEps v).aestronglyMeasurable,
      integral_canonicalEps u, integral_canonicalEps v, mul_zero]

private noncomputable def canonicalSpan (s : ℤ × ℤ) :
    ℝ →ₗᵢ[ℝ] Lp ℝ 2 canonicalGaussMeasure :=
  LinearIsometry.toSpanSingleton ℝ (Lp ℝ 2 canonicalGaussMeasure)
    (orthonormal_canonicalEpsLp.1 s)

private lemma orthogonalFamily_canonicalSpan :
    OrthogonalFamily ℝ (fun _ : ℤ × ℤ ↦ ℝ) canonicalSpan := by
  intro i j hij x y
  simp only [canonicalSpan, LinearIsometry.toSpanSingleton_apply, inner_smul_left,
    inner_smul_right, conj_trivial, orthonormal_canonicalEpsLp.2 hij, mul_zero]

private noncomputable def canonicalMAFieldLp (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (t : ℤ × ℤ) : Lp ℝ 2 canonicalGaussMeasure :=
  orthogonalFamily_canonicalSpan.linearIsometry
    ⟨fun s ↦ canonicalMACoeff f (t - s), memℓp_gen (by
      simpa only [Function.comp_def, Equiv.subLeft_apply, ENNReal.toReal_ofNat, Real.rpow_two,
        Real.norm_eq_abs, sq_abs] using
        (Equiv.subLeft t).summable_iff.mpr (summable_sq_canonicalMACoeff hf_nn hf_int hf_even))⟩

/-- Canonical stationary moving-average random field $X(\mathbf{t}) =
\sum_{\mathbf{s} \in \mathbb{Z}^2} a(\mathbf{t} - \mathbf{s}) \varepsilon(\mathbf{s})$ in $L^2$. -/
noncomputable def canonicalMAField (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (t : ℤ × ℤ) (ω : (ℤ × ℤ) → ℝ) : ℝ :=
  (canonicalMAFieldLp f hf_nn hf_int hf_even t : ((ℤ × ℤ) → ℝ) → ℝ) ω

private lemma canonicalMAField_hasL2Expansion (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (t : ℤ × ℤ) :
    Tendsto
      (fun N : ℕ ↦ eLpNorm (fun ω ↦ canonicalMAField f hf_nn hf_int hf_even t ω -
        ∑ s ∈ Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)),
          canonicalMACoeff f (t - s) * canonicalEps s ω) 2 canonicalGaussMeasure)
      atTop (𝓝 0) := by
  have hhasSum : HasSum (fun s : ℤ × ℤ ↦ canonicalMACoeff f (t - s) • canonicalEpsLp s)
      (canonicalMAFieldLp f hf_nn hf_int hf_even t) := by
    have h := orthogonalFamily_canonicalSpan.hasSum_linearIsometry
      ⟨fun s ↦ canonicalMACoeff f (t - s), memℓp_gen (by
        simpa only [Function.comp_def, Equiv.subLeft_apply, ENNReal.toReal_ofNat, Real.rpow_two,
          Real.norm_eq_abs, sq_abs] using
          (Equiv.subLeft t).summable_iff.mpr (summable_sq_canonicalMACoeff hf_nn hf_int hf_even))⟩
    simpa [canonicalMAFieldLp, canonicalSpan] using h
  have hsymBox_tend : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)))
      atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b.sup fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs, fun N hN p hp ↦ ?_⟩
    rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]
    have hsup : max p.1.natAbs p.2.natAbs ≤ N :=
      (Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp).trans hN
    have h1 : (p.1.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr ((le_max_left _ _).trans hsup)
    have h2 : (p.2.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr ((le_max_right _ _).trans hsup)
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have htend : Tendsto (fun N : ℕ ↦
      ∑ s ∈ Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)),
        canonicalMACoeff f (t - s) • canonicalEpsLp s)
      atTop (𝓝 (canonicalMAFieldLp f hf_nn hf_int hf_even t)) :=
    hhasSum.comp hsymBox_tend
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at htend
  refine htend.congr fun N ↦ ?_
  rw [eLpNorm_sub_comm]
  refine eLpNorm_congr_ae ?_
  have h1 : ∀ s : ℤ × ℤ, ⇑(canonicalMACoeff f (t - s) • canonicalEpsLp s) =ᵐ[canonicalGaussMeasure]
      fun ω ↦ canonicalMACoeff f (t - s) * canonicalEps s ω := fun s ↦ by
    dsimp only [canonicalEpsLp]
    filter_upwards [Lp.coeFn_smul (canonicalMACoeff f (t - s)) ((memLp_canonicalEps s).toLp
      (canonicalEps s)), (memLp_canonicalEps s).coeFn_toLp] with ω hs he
    rw [hs, Pi.smul_apply, smul_eq_mul, he]
  have hfin_ae : ∀ S : Finset (ℤ × ℤ),
      (⇑(∑ s ∈ S, canonicalMACoeff f (t - s) • canonicalEpsLp s)) =ᵐ[canonicalGaussMeasure]
        fun ω ↦ ∑ s ∈ S, canonicalMACoeff f (t - s) * canonicalEps s ω := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards with ω
      simp
    | insert a S ha ih =>
      have hadd := Lp.coeFn_add (canonicalMACoeff f (t - a) • canonicalEpsLp a)
        (∑ s ∈ S, canonicalMACoeff f (t - s) • canonicalEpsLp s)
      filter_upwards [h1 a, ih, hadd] with ω ha_ω ih_ω hadd_ω
      simp only [Finset.sum_insert ha, hadd_ω, Pi.add_apply, ha_ω, ih_ω]
  filter_upwards [hfin_ae (Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)))] with ω hω
  dsimp only [Pi.sub_apply, canonicalMAField]
  rw [hω]

private lemma canonicalMAField_integral (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (t : ℤ × ℤ) :
    ∫ ω, canonicalMAField f hf_nn hf_int hf_even t ω ∂canonicalGaussMeasure = 0 := by
  have hS_int : ∀ N : ℕ, ∫ ω,
      ∑ s ∈ Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)),
        canonicalMACoeff f (t - s) * canonicalEps s ω
        ∂canonicalGaussMeasure = 0 := fun N ↦ by
    rw [integral_finsetSum _ fun s _ ↦
      ((memLp_canonicalEps s).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [integral_const_mul, integral_canonicalEps s, mul_zero]
  have h_diff_tend : Tendsto (fun N : ℕ ↦
      (eLpNorm (fun ω ↦ canonicalMAField f hf_nn hf_int hf_even t ω -
        ∑ s ∈ Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)),
          canonicalMACoeff f (t - s) * canonicalEps s ω)
        2 canonicalGaussMeasure).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (canonicalMAField_hasL2Expansion f hf_nn hf_int hf_even t)
  have h_abs_tend : Tendsto (fun _ : ℕ ↦
      ‖∫ ω, canonicalMAField f hf_nn hf_int hf_even t ω ∂canonicalGaussMeasure‖)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_diff_tend
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    let SN : ((ℤ × ℤ) → ℝ) → ℝ := fun ω ↦
      ∑ s ∈ Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ)),
        canonicalMACoeff f (t - s) * canonicalEps s ω
    have hSN_mem : MemLp SN 2 canonicalGaussMeasure :=
      memLp_finsetSum _ fun s _ ↦ (memLp_canonicalEps s).const_mul _
    have hX_mem : MemLp (canonicalMAField f hf_nn hf_int hf_even t) 2 canonicalGaussMeasure :=
      Lp.memLp (canonicalMAFieldLp f hf_nn hf_int hf_even t)
    have hdiff_mem : MemLp
        (fun ω ↦ canonicalMAField f hf_nn hf_int hf_even t ω - SN ω)
        2 canonicalGaussMeasure :=
      hX_mem.sub hSN_mem
    have heq_int : ∫ ω, canonicalMAField f hf_nn hf_int hf_even t ω ∂canonicalGaussMeasure =
        ∫ ω, (canonicalMAField f hf_nn hf_int hf_even t ω - SN ω) ∂canonicalGaussMeasure := by
      rw [integral_sub (hX_mem.integrable one_le_two) (hSN_mem.integrable one_le_two),
        hS_int N, sub_zero]
    rw [heq_int]
    have hle_e : ENNReal.ofReal (∫ ω, ‖canonicalMAField f hf_nn hf_int hf_even t ω - SN ω‖
          ∂canonicalGaussMeasure) ≤
        eLpNorm (fun ω ↦ canonicalMAField f hf_nn hf_int hf_even t ω - SN ω)
          2 canonicalGaussMeasure := by
      rw [ofReal_integral_eq_lintegral_ofReal (hdiff_mem.integrable one_le_two).norm
        (.of_forall fun _ ↦ norm_nonneg _)]
      have hl : (∫⁻ ω, ENNReal.ofReal ‖canonicalMAField f hf_nn hf_int hf_even t ω - SN ω‖
            ∂canonicalGaussMeasure) =
          eLpNorm (fun ω ↦ canonicalMAField f hf_nn hf_int hf_even t ω - SN ω)
            1 canonicalGaussMeasure := by
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · refine lintegral_congr fun ω ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
        · exact hdiff_mem.aestronglyMeasurable
      rw [hl]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have hle_real : ∫ ω, ‖canonicalMAField f hf_nn hf_int hf_even t ω - SN ω‖
          ∂canonicalGaussMeasure ≤
        (eLpNorm (fun ω ↦ canonicalMAField f hf_nn hf_int hf_even t ω - SN ω)
          2 canonicalGaussMeasure).toReal :=
      (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)).symm.trans_le
        (ENNReal.toReal_mono hdiff_mem.eLpNorm_ne_top hle_e)
    exact (norm_integral_le_integral_norm _).trans hle_real
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h_abs_tend)

private lemma canonicalMACoeff_autocov (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (h : ℤ × ℤ) :
    ∑' s : ℤ × ℤ, canonicalMACoeff f s * canonicalMACoeff f (s + h) =
      ∫ u in piBox,
        (Complex.exp (Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) *
          (f u : ℂ)).re := by
  let gMem := memLp_torusSpecFn hf_nn hf_int
  let gLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) := gMem.toLp (torusSpecFn f)
  let kh : Fin 2 → ℤ := eFin2Int.symm h
  let gShiftFun : UnitAddTorus (Fin 2) → ℂ :=
    fun z ↦ UnitAddTorus.mFourier (-kh) z * torusSpecFn f z
  have hshift_mem : MemLp gShiftFun 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    gMem.norm.mono'
      ((UnitAddTorus.mFourier (-kh)).continuous.aestronglyMeasurable.mul gMem.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul])
  let gShiftLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) := hshift_mem.toLp gShiftFun
  have hshift_coeff : ∀ n : Fin 2 → ℤ,
      UnitAddTorus.mFourierCoeff (gShiftLp : UnitAddTorus (Fin 2) → ℂ) n =
        (canonicalMACoeff f (eFin2Int n + h) : ℂ) := fun n ↦ by
    have hg_eq : UnitAddTorus.mFourierCoeff (gShiftLp : UnitAddTorus (Fin 2) → ℂ) n =
        UnitAddTorus.mFourierCoeff gShiftFun n := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae ?_
      filter_upwards [hshift_mem.coeFn_toLp] with z hz
      rw [hz]
    rw [hg_eq, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hcongr : (fun z ↦ UnitAddTorus.mFourier (-n) z • gShiftFun z) =
        fun z ↦ UnitAddTorus.mFourier (-(n + kh)) z • torusSpecFn f z := by
      ext z
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← UnitAddTorus.mFourier_add,
        show -n + -kh = -(n + kh) by abel]
    rw [hcongr, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← mFourierCoeff_torusSpecFn_eq_ofReal hf_nn hf_int hf_even (n + kh)]
    have hk0 : kh 0 = h.1 := rfl
    have hk1 : kh 1 = h.2 := rfl
    have he2_add : eFin2Int (n + kh) = eFin2Int n + h := by
      ext
      · change n 0 + kh 0 = n 0 + h.1; rw [hk0]
      · change n 1 + kh 1 = n 1 + h.2; rw [hk1]
    dsimp only [canonicalMACoeff]
    rw [← he2_add, eFin2Int.symm_apply_apply]
  have hParseval := UnitAddTorus.hasSum_prod_mFourierCoeff_vol gLp gShiftLp
  have hre_sum := Complex.reCLM.hasSum hParseval
  have hterm : (fun n : Fin 2 → ℤ ↦
        Complex.reCLM (conj (UnitAddTorus.mFourierCoeff (gLp : UnitAddTorus (Fin 2) → ℂ) n) *
          UnitAddTorus.mFourierCoeff (gShiftLp : UnitAddTorus (Fin 2) → ℂ) n)) =
      (fun s : ℤ × ℤ ↦ canonicalMACoeff f s * canonicalMACoeff f (s + h)) ∘ eFin2Int := by
    ext n
    rw [canonicalMACoeff_coeff hf_nn hf_int hf_even n, hshift_coeff n, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
    rfl
  rw [hterm] at hre_sum
  have htsum_eq : ∑' s : ℤ × ℤ, canonicalMACoeff f s * canonicalMACoeff f (s + h) =
      (∫ z : UnitAddTorus (Fin 2), conj (gLp z) * gShiftLp z).re := by
    simpa only [Complex.reCLM_apply] using (eFin2Int.hasSum_iff.mp hre_sum).tsum_eq
  rw [htsum_eq]
  have hcongr_z : (fun z : UnitAddTorus (Fin 2) ↦ conj (gLp z) * gShiftLp z) =ᵐ[volume]
      fun z ↦ UnitAddTorus.mFourier (-kh) z *
        (((2 * Real.pi) ^ 2 * f (torusToPiVec z) : ℝ) : ℂ) := by
    filter_upwards [gMem.coeFn_toLp, hshift_mem.coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2]
    dsimp only [gShiftFun, torusSpecFn]
    rw [Complex.conj_ofReal, mul_left_comm, ← Complex.ofReal_mul]
    have hsq_eq : (2 * Real.pi * Real.sqrt (f (torusToPiVec z))) *
        (2 * Real.pi * Real.sqrt (f (torusToPiVec z))) =
        (2 * Real.pi) ^ 2 * f (torusToPiVec z) := by
      rw [show (2 * Real.pi * Real.sqrt (f (torusToPiVec z))) *
          (2 * Real.pi * Real.sqrt (f (torusToPiVec z))) =
          (2 * Real.pi) ^ 2 * (Real.sqrt (f (torusToPiVec z)) *
            Real.sqrt (f (torusToPiVec z))) by ring,
        Real.mul_self_sqrt (hf_nn _)]
    rw [hsq_eq]
  rw [integral_congr_ae hcongr_z, integral_torus_eq_piBox_real]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp_norm : ∀ u : ℝ × ℝ,
      ‖Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ)))‖ = 1 :=
    fun u ↦ by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.add_re]
  have hint_c : IntegrableOn (fun u : ℝ × ℝ ↦
      Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) *
        (f u : ℂ)) piBox volume :=
    hf_int.mono'
      ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable))
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ by
        rw [norm_mul, hexp_norm u, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hf_nn u)])
  have h_pi_int : (∫ u in piBox, UnitAddTorus.mFourier (-kh)
          (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) *
        (((2 * Real.pi) ^ 2 * f (torusToPiVec
          (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle))) : ℝ) : ℂ)) =
      (2 * Real.pi) ^ 2 • ∫ u in piBox,
        Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) *
          (f u : ℂ) := by
    have hcongr_u : ∀ᵐ u : ℝ × ℝ ∂volume,
        u ∈ Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi →
        UnitAddTorus.mFourier (-kh)
            (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) *
          (((2 * Real.pi) ^ 2 * f (torusToPiVec
            (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle))) : ℝ) : ℂ) =
        ((2 * Real.pi) ^ 2 : ℝ) •
          (Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) *
            (f u : ℂ)) := by
      filter_upwards [(ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mp
        (torusToPiVec_comp_coe_ae h2pi)] with u hu hmem
      have hu := hu hmem
      have hk0 : kh 0 = h.1 := rfl
      have hk1 : kh 1 = h.2 := rfl
      have hm : UnitAddTorus.mFourier (-kh)
          (fun i ↦ (((![u.1, u.2] i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
          Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) := by
        change UnitAddTorus.mFourier (-kh) (fun i ↦ (((![u.1 / (2 * Real.pi),
          u.2 / (2 * Real.pi)] : Fin 2 → ℝ) i : ℝ) : UnitAddCircle)) = _
        rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
        congr 1
        simp only [Fin.sum_univ_two, Pi.neg_apply, Int.cast_neg, Matrix.cons_val_zero,
          Matrix.cons_val_one, hk0, hk1]
        push_cast
        field_simp [Real.pi_pos.ne']
        ring
      rw [hm, hu, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [piBox_def, setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) hcongr_u,
      ← piBox_def, integral_smul]
  rw [h_pi_int, smul_smul, Real.rpow_neg h2pi.le, Real.rpow_two,
    inv_mul_cancel₀ (pow_pos h2pi 2).ne', one_smul]
  change Complex.reCLM (∫ u in piBox,
    Complex.exp (-Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ))) *
      (f u : ℂ)) = _
  rw [← Complex.reCLM.integral_comp_comm hint_c]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
  let θ : ℝ := (h.1 : ℝ) * u.1 + (h.2 : ℝ) * u.2
  have hexp1 : -Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ)) =
      ((-θ : ℝ) : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
  have hexp2 : Complex.I * ((h.1 : ℂ) * (u.1 : ℂ) + (h.2 : ℂ) * (u.2 : ℂ)) =
      (θ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
  rw [Complex.reCLM_apply, hexp1, hexp2, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- Canonical realization of `LinearRandomField2D` on `canonicalGaussMeasure` for any even
nonnegative spectral density $f \in L^1(\Pi^2)$. -/
noncomputable def canonicalLinearRandomField2D (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u) :
    LinearRandomField2D canonicalGaussMeasure :=
  { a := canonicalMACoeff f
    summable_a_sq := summable_sq_canonicalMACoeff hf_nn hf_int hf_even
    eps := canonicalEps
    memLp_eps := memLp_canonicalEps
    integral_eps := integral_canonicalEps
    integral_eps_sq := integral_canonicalEps_sq
    indep_eps := iIndepFun_canonicalEps
    ident_eps := identDistrib_canonicalEps
    X := canonicalMAField f hf_nn hf_int hf_even
    memLp_X := fun t ↦ Lp.memLp (canonicalMAFieldLp f hf_nn hf_int hf_even t)
    integral_X := canonicalMAField_integral f hf_nn hf_int hf_even
    hasL2Expansion := canonicalMAField_hasL2Expansion f hf_nn hf_int hf_even
    f := f
    nonneg_f := hf_nn
    integrable_f := hf_int
    spectral_cov := canonicalMACoeff_autocov f hf_nn hf_int hf_even }

/-- The spectral density field of `canonicalLinearRandomField2D` is definitionally `f`. -/
@[simp]
theorem canonicalLinearRandomField2D_f (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u) :
    (canonicalLinearRandomField2D f hf_nn hf_int hf_even).f = f := by
  unfold canonicalLinearRandomField2D
  rfl

/-- Every canonical innovation $\varepsilon(\mathbf{s})$ has standard normal distribution
$\mathcal{N}(0, 1)$. -/
theorem map_canonicalLinearRandomField2D_eps (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    (s : ℤ × ℤ) :
    canonicalGaussMeasure.map
        ((canonicalLinearRandomField2D f hf_nn hf_int hf_even).eps s) =
      gaussianReal 0 1 :=
  (measurePreserving_canonicalEps s).map_eq

end CanonicalRealization

end Papers.arxiv_2301_02015
