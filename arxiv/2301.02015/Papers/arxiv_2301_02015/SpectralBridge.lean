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

public import Papers.arxiv_2301_02015.Covariance

import PaperLib.Dynamics.ToralMixing.AnalyticSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2301_02015.DirichletKernel
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Spectral Parseval Bridge for Moving-Average Weight Sums on $\mathbb{Z}^2$

Establishes the $L^2(\mathbb{T}^2)$ Parseval identification between the squared Fourier
transform of moving-average coefficients $a(\mathbf{t})$ and the symmetrized spectral density
$\frac{1}{2}(f(\mathbf{v}) + f(-\mathbf{v}))$, yielding the $L^1(\Pi^2)$ Dirichlet-kernel
bounds for moving-average rectangular sums $\sum_{\mathbf{t} \in K} a(\mathbf{t} - \mathbf{u})$
used to verify `\eqref{LindX}` in Theorems 1–4.

## Main declarations
- `continuous_norm_dirichletSum`: continuity of $u \mapsto \|D_n(u)\|$.
- `abs_sum_rectIndexSet_a_le_spectral_symm`: sharp symmetrized spectral Parseval bound.
- `abs_sum_rectIndexSet_a_le_spectral`: spectral Parseval bound (without evenness).
- `abs_sum_rectIndexSet_a_le_spectral_of_even`: exact $(2\pi)^{-1}$ bound when $f$ is even.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Parseval bridge in proofs of
  Theorems 1–4 (`\eqref{LindX}`).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

/-- Continuity of the norm of the Dirichlet exponential sum $u \mapsto \|D_n(u)\|$. -/
theorem continuous_norm_dirichletSum (n : ℕ) :
    Continuous (fun u : ℝ ↦ ‖dirichletSum n u‖) := by
  have hD : dirichletSum n = fun u : ℝ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := funext (dirichletSum_def n)
  rw [hD]; exact Continuous.norm (by fun_prop)

private lemma measurePreserving_neg_prod2 :
    MeasurePreserving (Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume := by
  have hmp :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  rwa [← Measure.volume_eq_prod] at hmp

private noncomputable def torusToPiBoxMap (v : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  ![((v.1 / (2 * Real.pi) : ℝ) : UnitAddCircle), ((v.2 / (2 * Real.pi) : ℝ) : UnitAddCircle)]

private lemma continuous_torusToPiBoxMap : Continuous torusToPiBoxMap := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_fst.div_const (2 * Real.pi))
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_snd.div_const (2 * Real.pi))

private lemma Ioc_piBox_ae_eq :
    (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) =ᵐ[volume] piBox := by
  have h1 : ∀ᵐ v : ℝ × ℝ ∂volume, v.1 ≠ -Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (-Real.pi))
  have h2 : ∀ᵐ v : ℝ × ℝ ∂volume, v.2 ≠ -Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (-Real.pi))
  filter_upwards [h1, h2] with v hv1 hv2
  simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Icc, piBox_def]
  constructor
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    exact ⟨⟨h1a.le, h1b⟩, ⟨h2a.le, h2b⟩⟩
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    exact ⟨⟨lt_of_le_of_ne h1a hv1.symm, h1b⟩, ⟨lt_of_le_of_ne h2a hv2.symm, h2b⟩⟩

private lemma map_restrict_preimage {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f)
    {s : Set α} {t : Set β} (ht : MeasurableSet t) (hpre : f ⁻¹' t = s)
    (hmap : Measure.map f μ = ν) : Measure.map f (μ.restrict s) = ν.restrict t := by
  ext u hu
  rw [Measure.map_apply hf hu, Measure.restrict_apply (hf hu), Measure.restrict_apply hu,
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply hf (hu.inter ht), hmap]

private lemma map_torusToPiBoxMap_piBox :
    Measure.map torusToPiBoxMap (volume.restrict piBox) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) • (volume : Measure (UnitAddTorus (Fin 2))) := by
  let S_ioc : Set (ℝ × ℝ) := Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi
  let S_pi : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-Real.pi) Real.pi
  let S_fin : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Ioc (-1 / 2) (-1 / 2 + 1)}
  have hS_fin_meas : MeasurableSet S_fin := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hS_pi_meas : MeasurableSet S_pi := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  let eFin := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp_fin : MeasurePreserving eFin.symm volume volume := by
    simpa only [volume_pi, Measure.volume_eq_prod] using
      (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))).symm
  let c : ℝˣ := Units.mk0 (2 * Real.pi) (by positivity)
  let T : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.smul c⁻¹
  have hT_map : Measure.map T (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) • (volume : Measure (Fin 2 → ℝ)) := by
    have : Measure.IsAddHaarMeasure (volume : Measure (Fin 2 → ℝ)) :=
      MeasureTheory.isAddHaarMeasure_volume_pi (Fin 2)
    have hm := Measure.map_addHaar_smul (μ := (volume : Measure (Fin 2 → ℝ)))
      (r := ((c⁻¹ : ℝˣ) : ℝ)) (Units.ne_zero c⁻¹)
    have hfin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    have hc_inv_val : ((c⁻¹ : ℝˣ) : ℝ) = (2 * Real.pi)⁻¹ := by
      simp [c, Units.val_inv_eq_inv_val]
    have hpow : |(((c⁻¹ : ℝˣ) : ℝ) ^ Module.finrank ℝ (Fin 2 → ℝ))⁻¹| = (2 * Real.pi) ^ 2 := by
      rw [hfin, hc_inv_val, abs_inv, abs_pow, abs_inv,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), inv_pow, inv_inv]
    rwa [hpow] at hm
  let qFin : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun x i ↦ (x i : UnitAddCircle)
  have hqFin_meas : Measurable qFin :=
    measurable_pi_iff.mpr fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
      (measurable_pi_apply i)
  have hqFin_map : Measure.map qFin (volume.restrict S_fin) = volume := by
    have hvol1 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    simp_rw [hvol1]
    have hS_fin_eq : S_fin = Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-1 / 2) (-1 / 2 + 1) := by
      ext x; simp [S_fin]
    have hpi_res :
        (volume : Measure (Fin 2 → ℝ)).restrict S_fin =
          Measure.pi fun _ : Fin 2 ↦
            (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2) (-1 / 2 + 1)) := by
      rw [hS_fin_eq, volume_pi, ← Measure.restrict_pi_pi]
    have hmp := measurePreserving_pi
      (fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2) (-1 / 2 + 1)))
      (fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle))
      (fun _ : Fin 2 ↦ AddCircle.measurePreserving_mk 1 (-1 / 2 : ℝ))
    change Measure.map qFin ((volume : Measure (Fin 2 → ℝ)).restrict S_fin) = _
    rw [hpi_res]
    exact hmp.map_eq
  have hT_pre : T ⁻¹' S_fin = S_pi := by
    ext x
    simp only [Set.mem_preimage, T, S_fin, S_pi, Set.mem_pi, Set.mem_univ, forall_true_left,
      MeasurableEquiv.smul_apply, Set.mem_Ioc]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    refine forall_congr' fun i ↦ ?_
    have h_ev : (c⁻¹ • x) i = x i / (2 * Real.pi) := by
      simp [c, Units.smul_def, Units.val_inv_eq_inv_val, div_eq_inv_mul]
    rw [h_ev]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [(lt_div_iff₀ h2pi).mp h1],
        by nlinarith [(div_le_iff₀ h2pi).mp h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rw [lt_div_iff₀ h2pi]; linarith, by rw [div_le_iff₀ h2pi]; linarith⟩⟩
  have h_eFin_pre : eFin.symm ⁻¹' S_pi = S_ioc := by
    ext v; simp only [Set.mem_preimage, S_pi, S_ioc, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, Set.mem_Ioc, eFin, MeasurableEquiv.piFinTwo_symm_apply]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩
  have h_comp_map : torusToPiBoxMap = qFin ∘ T ∘ eFin.symm := by
    ext v i
    have hc_inv : ((c⁻¹ : ℝˣ) : ℝ) = (2 * Real.pi)⁻¹ := by
      simp [c, Units.val_inv_eq_inv_val]
    change torusToPiBoxMap v i = (((c⁻¹ : ℝˣ) : ℝ) * (eFin.symm v i) : UnitAddCircle)
    rw [hc_inv]
    fin_cases i
    · change ((v.1 / (2 * Real.pi) : ℝ) : UnitAddCircle) =
          (((2 * Real.pi)⁻¹ * v.1 : ℝ) : UnitAddCircle)
      rw [div_eq_inv_mul]
    · change ((v.2 / (2 * Real.pi) : ℝ) : UnitAddCircle) =
          (((2 * Real.pi)⁻¹ * v.2 : ℝ) : UnitAddCircle)
      rw [div_eq_inv_mul]
  rw [Measure.restrict_congr_set Ioc_piBox_ae_eq.symm, h_comp_map,
    ← Measure.map_map hqFin_meas (T.measurable.comp eFin.symm.measurable),
    ← Measure.map_map T.measurable eFin.symm.measurable,
    map_restrict_preimage eFin.symm.measurable hS_pi_meas h_eFin_pre hmp_fin.map_eq,
    map_restrict_preimage T.measurable hS_fin_meas hT_pre hT_map,
    Measure.restrict_smul, Measure.map_smul _ hqFin_meas.aemeasurable, hqFin_map]

private lemma integral_torus_eq_piBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : UnitAddTorus (Fin 2) → E} (hh : AEStronglyMeasurable h volume) :
    ∫ z : UnitAddTorus (Fin 2), h z =
      (2 * Real.pi) ^ (-2 : ℤ) • ∫ v in piBox, h (torusToPiBoxMap v) := by
  have hc0 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hmeas : AEStronglyMeasurable h (Measure.map torusToPiBoxMap (volume.restrict piBox)) := by
    rw [map_torusToPiBoxMap_piBox]; exact hh.smul_measure _
  have hmap := integral_map continuous_torusToPiBoxMap.aemeasurable hmeas
  rw [map_torusToPiBoxMap_piBox, integral_smul_measure, ENNReal.toReal_ofReal hc0.le] at hmap
  simpa [smul_smul, zpow_neg, zpow_two, inv_mul_cancel₀ hc0.ne'] using
    congrArg (((2 * Real.pi) ^ (-2 : ℤ)) • ·) hmap

private noncomputable def piBoxToTorusInv (z : UnitAddTorus (Fin 2)) : ℝ × ℝ :=
  let y := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) z
  (2 * Real.pi * y.1 0, 2 * Real.pi * y.1 1)

private lemma measurable_piBoxToTorusInv : Measurable piBoxToTorusInv := by
  have hm := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ))).measurable
  exact (measurable_const.mul
    ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp hm))).prodMk
    (measurable_const.mul ((measurable_pi_apply 1).comp (measurable_subtype_coe.comp hm)))

private lemma piBoxToTorusInv_comp_torusToPiBoxMap_ae :
    piBoxToTorusInv ∘ torusToPiBoxMap =ᵐ[volume.restrict piBox] id := by
  rw [Filter.EventuallyEq, piBox_def, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [Ioc_piBox_ae_eq] with v hv hv_pi
  have hv_ioc : v ∈ Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi :=
    hv.mpr (by simpa [piBox_def] using hv_pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let eIoc := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ (-1 / 2 : ℝ))
  let y : {x : Fin 2 → ℝ // ∀ i, x i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} :=
    ⟨![v.1 / (2 * Real.pi), v.2 / (2 * Real.pi)], fun i ↦ by
      fin_cases i
      · exact ⟨(lt_div_iff₀ h2pi).mpr (by linarith [hv_ioc.1.1]),
          (div_le_iff₀ h2pi).mpr (by linarith [hv_ioc.1.2])⟩
      · exact ⟨(lt_div_iff₀ h2pi).mpr (by linarith [hv_ioc.2.1]),
          (div_le_iff₀ h2pi).mpr (by linarith [hv_ioc.2.2])⟩⟩
  have hsymm : eIoc.symm y = torusToPiBoxMap v := by
    ext i; fin_cases i <;> rfl
  have happ : eIoc (torusToPiBoxMap v) = y := by rw [← hsymm, eIoc.apply_symm_apply]
  dsimp only [Function.comp_apply, piBoxToTorusInv, id_eq]
  change (2 * Real.pi * (eIoc (torusToPiBoxMap v)).1 0,
    2 * Real.pi * (eIoc (torusToPiBoxMap v)).1 1) = v
  rw [happ]; ext <;> simp [y, mul_div_cancel₀ _ h2pi.ne']

private lemma spectral_symmetrized_torus_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : LinearRandomField2D P) :
    ∃ gHat : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))),
      (∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff gHat n = (X.a (n 0, n 1) : ℂ)) ∧
      (∀ᵐ v ∂volume.restrict piBox,
        ‖gHat (torusToPiBoxMap v)‖ = 2 * Real.pi * Real.sqrt ((X.f v + X.f (-v)) / 2)) := by
  let e2 : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    ⟨fun n ↦ (n 0, n 1), fun p ↦ ![p.1, p.2], fun n ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
  have hc_summ : Summable fun n : Fin 2 → ℤ ↦ ‖(X.a (e2 n) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal := by
    have h1 : (fun n : Fin 2 → ℤ ↦ ‖(X.a (e2 n) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun t ↦ X.a t ^ 2) ∘ e2 := by
      ext n; simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact e2.summable_iff.mpr X.summable_a_sq
  let cℓ : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 := ⟨fun n ↦ (X.a (e2 n) : ℂ), memℓp_gen hc_summ⟩
  let gHat : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.mFourierReprVol.symm cℓ
  have hcoeff : ∀ n : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff gHat n = (X.a (n 0, n 1) : ℂ) := by
    intro n
    rw [← UnitAddTorus.mFourierReprVol_apply]
    exact congrArg (fun f : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 ↦ f n)
      (UnitAddTorus.mFourierReprVol.apply_symm_apply cℓ)
  let fSym : ℝ × ℝ → ℝ := fun v ↦ (X.f v + X.f (-v)) / 2
  let fTorus : UnitAddTorus (Fin 2) → ℝ := fun z ↦ (2 * Real.pi) ^ 2 * fSym (piBoxToTorusInv z)
  have hfSym_int : IntegrableOn fSym piBox volume := by
    have hneg_pre : (Neg.neg : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox := by
      ext v; simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_neg, Prod.snd_neg, Set.mem_Icc]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩
    have hf_neg : IntegrableOn (fun v ↦ X.f (-v)) piBox volume := by
      have hm := measurePreserving_neg_prod2.integrableOn_comp_preimage
        (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding (f := X.f) (s := piBox)
      rw [hneg_pre] at hm; exact hm.mpr X.integrable_f
    exact (X.integrable_f.add hf_neg).div_const 2
  have hmap_inv : Measure.map piBoxToTorusInv (volume : Measure (UnitAddTorus (Fin 2))) =
      (ENNReal.ofReal ((2 * Real.pi) ^ 2))⁻¹ • volume.restrict piBox := by
    have hc0 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    have hcne : ENNReal.ofReal ((2 * Real.pi) ^ 2) ≠ 0 := by positivity
    have h1 := congrArg (Measure.map piBoxToTorusInv) map_torusToPiBoxMap_piBox
    rw [Measure.map_map measurable_piBoxToTorusInv continuous_torusToPiBoxMap.measurable,
      Measure.map_congr piBoxToTorusInv_comp_torusToPiBoxMap_ae, Measure.map_id,
      Measure.map_smul _ measurable_piBoxToTorusInv.aemeasurable] at h1
    have h2 := congrArg ((ENNReal.ofReal ((2 * Real.pi) ^ 2))⁻¹ • ·) h1
    rwa [smul_smul, ENNReal.inv_mul_cancel hcne ENNReal.ofReal_ne_top, one_smul, eq_comm] at h2
  have hfTorus_int : Integrable fTorus (volume : Measure (UnitAddTorus (Fin 2))) := by
    have hcne : ENNReal.ofReal ((2 * Real.pi) ^ 2) ≠ 0 := by positivity
    have hf_map : Integrable fSym (Measure.map piBoxToTorusInv
        (volume : Measure (UnitAddTorus (Fin 2)))) := by
      rw [hmap_inv]; exact hfSym_int.smul_measure (ENNReal.inv_ne_top.mpr hcne)
    exact ((integrable_map_measure hf_map.aestronglyMeasurable
      measurable_piBoxToTorusInv.aemeasurable).mp hf_map).const_mul ((2 * Real.pi) ^ 2)
  have h_eq_fourier : ∀ h : Fin 2 → ℤ,
      ∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier h z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ) =
        ∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier h z * (fTorus z : ℂ) := by
    intro h
    have hg_mem : MemLp (fun z ↦ UnitAddTorus.mFourier (-h) z * gHat z) 2 volume :=
      (Lp.memLp gHat).norm.mono'
        ((UnitAddTorus.mFourier (-h)).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable gHat))
        (.of_forall fun z ↦ by rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul])
    let gShift := hg_mem.toLp _
    have hshift_coeff : ∀ n : Fin 2 → ℤ,
        UnitAddTorus.mFourierCoeff gShift n = (X.a (e2 (n + h)) : ℂ) := fun n ↦ by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hcongr : (fun z ↦ UnitAddTorus.mFourier (-n) z • gShift z) =ᵐ[volume]
          fun z ↦ UnitAddTorus.mFourier (-(n + h)) z • gHat z := by
        filter_upwards [hg_mem.coeFn_toLp] with z hz
        rw [smul_eq_mul, hz, ← mul_assoc, ← UnitAddTorus.mFourier_add, smul_eq_mul,
          show -n + -h = -(n + h) by abel]
      rw [integral_congr_ae hcongr, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        hcoeff (n + h)]
      rfl
    have hParseval := UnitAddTorus.hasSum_prod_mFourierCoeff_vol gHat gShift
    have hsum_lhs : (∫ z : UnitAddTorus (Fin 2),
        UnitAddTorus.mFourier (-h) z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ)) =
        ((∑' s : ℤ × ℤ, X.a s * X.a (s + e2 h) : ℝ) : ℂ) := by
      have hcongr : (fun z ↦ conj (gHat z) * gShift z) =ᵐ[volume]
          fun z ↦ UnitAddTorus.mFourier (-h) z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hg_mem.coeFn_toLp] with z hz
        rw [hz, mul_left_comm, Complex.conj_mul', Complex.ofReal_pow, mul_comm]
      have he2_add : ∀ n : Fin 2 → ℤ, e2 (n + h) = e2 n + e2 h := fun _ ↦ rfl
      have hterm : (fun n : Fin 2 → ℤ ↦ conj (UnitAddTorus.mFourierCoeff gHat n) *
            UnitAddTorus.mFourierCoeff gShift n) =
          fun n ↦ ((X.a (e2 n) * X.a (e2 n + e2 h) : ℝ) : ℂ) := by
        ext n
        rw [hcoeff n, hshift_coeff n, he2_add n, Complex.conj_ofReal, ← Complex.ofReal_mul]
        rfl
      rw [← integral_congr_ae hcongr]
      have hhas := hterm ▸ hParseval
      exact ((e2.hasSum_iff.mp hhas).tsum_eq.symm).trans
        (by rw [← Complex.ofReal_tsum (f := fun s ↦ X.a s * X.a (s + e2 h))])
    have h_lhs_conj : (∫ z : UnitAddTorus (Fin 2),
        UnitAddTorus.mFourier h z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ)) =
        ((∑' s : ℤ × ℤ, X.a s * X.a (s + e2 h) : ℝ) : ℂ) := by
      have hcongr : (fun z ↦ UnitAddTorus.mFourier h z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ)) =
          fun z ↦ conj (UnitAddTorus.mFourier (-h) z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ)) := by
        ext z; rw [map_mul, ← UnitAddTorus.mFourier_neg, neg_neg, Complex.conj_ofReal]
      rw [hcongr, integral_conj, hsum_lhs, Complex.conj_ofReal]
    have h_rhs : (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier h z * (fTorus z : ℂ)) =
        ((∑' s : ℤ × ℤ, X.a s * X.a (s + e2 h) : ℝ) : ℂ) := by
      have hm_meas : AEStronglyMeasurable
          (fun z ↦ UnitAddTorus.mFourier h z * (fTorus z : ℂ)) volume :=
        (UnitAddTorus.mFourier h).continuous.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hfTorus_int.aestronglyMeasurable)
      rw [integral_torus_eq_piBox hm_meas]
      have hcongr_pi : (fun v ↦ UnitAddTorus.mFourier h (torusToPiBoxMap v) *
            (fTorus (torusToPiBoxMap v) : ℂ)) =ᵐ[volume.restrict piBox]
          fun v ↦ (2 * Real.pi) ^ 2 •
            (Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) + (h 1 : ℂ) * (v.2 : ℂ))) *
              (fSym v : ℂ)) := by
        filter_upwards [piBoxToTorusInv_comp_torusToPiBoxMap_ae] with v hv
        have heq_f : fTorus (torusToPiBoxMap v) = (2 * Real.pi) ^ 2 * fSym v := by
          dsimp only [fTorus]; rw [show piBoxToTorusInv (torusToPiBoxMap v) = v from hv]
        have heq_m : UnitAddTorus.mFourier h (torusToPiBoxMap v) =
            Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) + (h 1 : ℂ) * (v.2 : ℂ))) := by
          change UnitAddTorus.mFourier h (fun i ↦ (((![v.1 / (2 * Real.pi),
            v.2 / (2 * Real.pi)] : Fin 2 → ℝ) i : ℝ) : UnitAddCircle)) = _
          rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
          congr 1; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast; field_simp [Real.pi_pos.ne']
        rw [heq_f, heq_m, Complex.real_smul]; push_cast; ring
      have hc0 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
      have hc_cancel : (2 * Real.pi) ^ (-2 : ℤ) * (2 * Real.pi) ^ 2 = 1 := by
        rw [zpow_neg, show (2 * Real.pi) ^ (2 : ℤ) = (2 * Real.pi) ^ 2 by norm_cast,
          inv_mul_cancel₀ hc0.ne']
      rw [integral_congr_ae hcongr_pi, integral_smul, smul_smul, hc_cancel, one_smul]
      have hint_c : IntegrableOn (fun v : ℝ × ℝ ↦
          Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) + (h 1 : ℂ) * (v.2 : ℂ))) *
            (fSym v : ℂ)) piBox volume :=
        hfSym_int.ofReal.mono' ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hfSym_int.aestronglyMeasurable))
          (.of_forall fun v ↦ by
            rw [norm_mul, Complex.norm_exp]; simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ fSym v
              from div_nonneg (add_nonneg (X.nonneg_f _) (X.nonneg_f _)) (by norm_num))])
      have hneg_pre : (Neg.neg : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox := by
        ext v; simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_neg, Prod.snd_neg, Set.mem_Icc]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩⟩
      have hmp_neg := measurePreserving_neg_prod2
      have hme_neg := (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      have hre : (∫ v in piBox, Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) +
            (h 1 : ℂ) * (v.2 : ℂ))) * (fSym v : ℂ)).re =
          ∑' s : ℤ × ℤ, X.a s * X.a (s + e2 h) := by
        have hterm_re : ∀ (f' : ℝ × ℝ → ℝ) (v : ℝ × ℝ),
            (Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) + (h 1 : ℂ) * (v.2 : ℂ))) *
              (f' v : ℂ)).re =
              Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * f' v := fun f' v ↦ by
          have hexp_arg : Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) + (h 1 : ℂ) * (v.2 : ℂ)) =
              (((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hexp_arg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        have hrhs_re : ∫ u in piBox, (Complex.exp (Complex.I * (((e2 h).1 : ℂ) * (u.1 : ℂ) +
              ((e2 h).2 : ℂ) * (u.2 : ℂ))) * (X.f u : ℂ)).re =
            ∫ v in piBox, Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * X.f v :=
          setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦
            hterm_re X.f u
        change Complex.reCLM (∫ v in piBox, Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) +
            (h 1 : ℂ) * (v.2 : ℂ))) * (fSym v : ℂ)) = _
        rw [← Complex.reCLM.integral_comp_comm hint_c, X.spectral_cov (e2 h)]
        simp only [Complex.reCLM_apply, hterm_re]
        rw [hrhs_re]
        have hf_int_cos : ∀ f' : ℝ × ℝ → ℝ, IntegrableOn f' piBox volume →
            IntegrableOn (fun v ↦ Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * f' v) piBox
              volume := fun f' hf' ↦
          hf'.norm.mono' ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.mul
            hf'.aestronglyMeasurable) (.of_forall fun v ↦ by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        have hf_neg_int : IntegrableOn (fun v ↦ X.f (-v)) piBox volume := by
          have hm := hmp_neg.integrableOn_comp_preimage hme_neg (f := X.f) (s := piBox)
          rw [hneg_pre] at hm; exact hm.mpr X.integrable_f
        have hneg_cos : ∫ v in piBox, Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * X.f (-v) =
            ∫ v in piBox, Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * X.f v := by
          have hm := hmp_neg.setIntegral_preimage_emb hme_neg
            (fun v ↦ Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * X.f v) piBox
          rw [hneg_pre] at hm
          refine (integral_congr_ae (.of_forall fun v ↦ ?_)).trans hm
          simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, Real.cos_neg]
        have hsplit : (fun v ↦ Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * fSym v) =
            fun v ↦ (1 / 2 : ℝ) * (Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * X.f v +
              Real.cos ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * X.f (-v)) := by
          ext v; dsimp only [fSym]; ring
        rw [hsplit, integral_const_mul,
          integral_add (hf_int_cos X.f X.integrable_f) (hf_int_cos _ hf_neg_int), hneg_cos]
        ring
      have him : (∫ v in piBox, Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) +
            (h 1 : ℂ) * (v.2 : ℂ))) * (fSym v : ℂ)).im = 0 := by
        change Complex.imCLM (∫ v in piBox, Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) +
            (h 1 : ℂ) * (v.2 : ℂ))) * (fSym v : ℂ)) = 0
        rw [← Complex.imCLM.integral_comp_comm hint_c]
        change ∫ v in piBox, (Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) +
            (h 1 : ℂ) * (v.2 : ℂ))) * (fSym v : ℂ)).im = 0
        have hterm_im : ∀ v : ℝ × ℝ,
            (Complex.exp (Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) + (h 1 : ℂ) * (v.2 : ℂ))) *
              (fSym v : ℂ)).im =
              Real.sin ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * fSym v := fun v ↦ by
          have hexp_arg : Complex.I * ((h 0 : ℂ) * (v.1 : ℂ) + (h 1 : ℂ) * (v.2 : ℂ)) =
              (((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hexp_arg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        simp_rw [hterm_im]
        have hm := hmp_neg.setIntegral_preimage_emb hme_neg
          (fun v ↦ Real.sin ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * fSym v) piBox
        rw [hneg_pre] at hm
        have hodd : ∫ v in piBox, Real.sin ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * fSym v =
            - ∫ v in piBox, Real.sin ((h 0 : ℝ) * v.1 + (h 1 : ℝ) * v.2) * fSym v := by
          conv_lhs => rw [← hm]
          rw [← integral_neg]
          refine integral_congr_ae (.of_forall fun v ↦ ?_)
          have hf_ev : fSym (-v) = fSym v := by dsimp only [fSym]; simp [add_comm]
          simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add, Real.sin_neg, hf_ev]; ring
        linarith
      exact Complex.ext hre him
    exact h_lhs_conj.trans h_rhs.symm
  let δ : UnitAddTorus (Fin 2) → ℝ := fun z ↦ ‖gHat z‖ ^ 2 - fTorus z
  have hδ_int : Integrable δ (volume : Measure (UnitAddTorus (Fin 2))) :=
    (Lp.memLp gHat).norm.integrable_sq.sub hfTorus_int
  have hδ_fourier : ∀ h : Fin 2 → ℤ,
      ∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier h z * (δ z : ℂ) = 0 := fun h ↦ by
    have h1 : Integrable (fun z ↦ UnitAddTorus.mFourier h z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ))
        (volume : Measure (UnitAddTorus (Fin 2))) :=
      (Lp.memLp gHat).norm.integrable_sq.mono'
        ((UnitAddTorus.mFourier h).continuous.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (Lp.memLp gHat).norm.integrable_sq.aestronglyMeasurable))
        (.of_forall fun z ↦ by
          rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)])
    have h2 : Integrable (fun z ↦ UnitAddTorus.mFourier h z * (fTorus z : ℂ))
        (volume : Measure (UnitAddTorus (Fin 2))) :=
      hfTorus_int.norm.mono' ((UnitAddTorus.mFourier h).continuous.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hfTorus_int.aestronglyMeasurable))
        (.of_forall fun z ↦ by
          rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real])
    have hsub : (fun z ↦ UnitAddTorus.mFourier h z * (δ z : ℂ)) =
        fun z ↦ UnitAddTorus.mFourier h z * ((‖gHat z‖ ^ 2 : ℝ) : ℂ) -
          UnitAddTorus.mFourier h z * (fTorus z : ℂ) := by
      ext z; dsimp only [δ]; push_cast; ring
    rw [hsub, integral_sub h1 h2, h_eq_fourier h, sub_self]
  have hδ_span : ∀ φ ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      ∫ z : UnitAddTorus (Fin 2), φ z * (δ z : ℂ) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem _ hx => obtain ⟨h, rfl⟩ := hx; exact hδ_fourier h
    | zero => simp
    | add x y _ _ hx hy =>
      have hint : ∀ ψ : C(UnitAddTorus (Fin 2), ℂ),
          Integrable (fun z ↦ ψ z * (δ z : ℂ)) volume := fun ψ ↦
        (hδ_int.norm.const_mul ‖ψ‖).mono' (ψ.continuous.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hδ_int.aestronglyMeasurable))
          (.of_forall fun z ↦ by
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm z) (norm_nonneg _))
      simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul, hx, mul_zero]
  have hδ_ae : δ =ᵐ[volume] 0 := by
    refine hδ_int.ae_eq_zero_of_forall_integral_smul_eq_zero fun ψ ↦ ?_
    let ψC : C(UnitAddTorus (Fin 2), ℂ) :=
      ⟨fun z ↦ (ψ z : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
    have h_int_C : ∀ φ : C(UnitAddTorus (Fin 2), ℂ),
        Integrable (fun z ↦ φ z * (δ z : ℂ)) (volume : Measure (UnitAddTorus (Fin 2))) :=
      fun φ ↦ (hδ_int.norm.const_mul ‖φ‖).mono' (φ.continuous.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hδ_int.aestronglyMeasurable))
        (.of_forall fun z ↦ by
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _))
    have hψ_norm0 : ‖∫ z : UnitAddTorus (Fin 2), ψC z * (δ z : ℂ)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hδ_int_nn : 0 ≤ ∫ z : UnitAddTorus (Fin 2), ‖δ z‖ :=
        integral_nonneg (μ := (volume : Measure (UnitAddTorus (Fin 2))))
          (show (0 : UnitAddTorus (Fin 2) → ℝ) ≤ fun z ↦ ‖δ z‖ from fun z ↦ norm_nonneg (δ z))
      have hC_pos : 0 < (∫ z : UnitAddTorus (Fin 2), ‖δ z‖) + 1 := by linarith
      have htop : ψC ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))) :
          Set C(UnitAddTorus (Fin 2), ℂ)) := by
        have h1 := congrArg SetLike.coe (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 2))
        rw [Submodule.topologicalClosure_coe] at h1
        rw [h1]; trivial
      obtain ⟨φ, hφ_mem, hdist⟩ := Metric.mem_closure_iff.mp htop (ε / ((∫ z, ‖δ z‖) + 1))
        (div_pos hε hC_pos)
      have hsub_int : ∫ z : UnitAddTorus (Fin 2), ψC z * (δ z : ℂ) =
          ∫ z : UnitAddTorus (Fin 2), (ψC z - φ z) * (δ z : ℂ) := by
        have h0 : (fun z ↦ (ψC z - φ z) * (δ z : ℂ)) =
            fun z ↦ ψC z * (δ z : ℂ) - φ z * (δ z : ℂ) := by ext z; ring
        rw [h0, integral_sub (h_int_C ψC) (h_int_C φ), hδ_span φ hφ_mem, sub_zero]
      rw [hsub_int]
      have hpt : ∀ z : UnitAddTorus (Fin 2), ‖(ψC z - φ z) * (δ z : ℂ)‖ ≤
          dist ψC φ * ‖δ z‖ := fun z ↦ by
        rw [norm_mul, Complex.norm_real, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right
          ((ContinuousMap.dist_le dist_nonneg).mp le_rfl z) (norm_nonneg _)
      calc ‖∫ z : UnitAddTorus (Fin 2), (ψC z - φ z) * (δ z : ℂ)‖
          ≤ ∫ z : UnitAddTorus (Fin 2), ‖(ψC z - φ z) * (δ z : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z : UnitAddTorus (Fin 2), dist ψC φ * ‖δ z‖ :=
            integral_mono ((h_int_C ψC).sub (h_int_C φ) |>.congr
              (.of_forall fun z ↦ by simp [sub_mul])).norm (hδ_int.norm.const_mul _) hpt
        _ = dist ψC φ * ∫ z : UnitAddTorus (Fin 2), ‖δ z‖ := integral_const_mul _ _
        _ ≤ (ε / ((∫ z : UnitAddTorus (Fin 2), ‖δ z‖) + 1)) *
              ((∫ z : UnitAddTorus (Fin 2), ‖δ z‖) + 1) := by
            refine mul_le_mul hdist.le (by linarith) hδ_int_nn (div_pos hε hC_pos).le
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    have hψ_zero : ∫ z : UnitAddTorus (Fin 2), ψC z * (δ z : ℂ) = 0 := norm_eq_zero.mp hψ_norm0
    have hre := congrArg Complex.reCLM hψ_zero
    rw [← Complex.reCLM.integral_comp_comm (h_int_C ψC)] at hre
    simpa [ψC, smul_eq_mul] using hre
  have hsq_ae : (fun z : UnitAddTorus (Fin 2) ↦ ‖gHat z‖ ^ 2) =ᵐ[volume] fTorus :=
    hδ_ae.mono fun z hz ↦ sub_eq_zero.mp hz
  have hpi_ae : (fun v ↦ ‖gHat (torusToPiBoxMap v)‖ ^ 2) =ᵐ[volume.restrict piBox]
      fun v ↦ fTorus (torusToPiBoxMap v) := by
    rw [Filter.EventuallyEq]
    refine ae_of_ae_map (p := fun z ↦ ‖gHat z‖ ^ 2 = fTorus z)
      continuous_torusToPiBoxMap.aemeasurable ?_
    rw [map_torusToPiBoxMap_piBox, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    exact Or.inr (ae_iff.mp hsq_ae)
  refine ⟨gHat, hcoeff, ?_⟩
  filter_upwards [hpi_ae, piBoxToTorusInv_comp_torusToPiBoxMap_ae] with v hv1 hv2
  have hv_sq : ‖gHat (torusToPiBoxMap v)‖ ^ 2 = (2 * Real.pi) ^ 2 * fSym v := by
    refine hv1.trans ?_
    dsimp only [fTorus]; rw [show piBoxToTorusInv (torusToPiBoxMap v) = v from hv2]
  have hf_nn : 0 ≤ fSym v := div_nonneg (add_nonneg (X.nonneg_f _) (X.nonneg_f _)) (by norm_num)
  calc ‖gHat (torusToPiBoxMap v)‖ = Real.sqrt (‖gHat (torusToPiBoxMap v)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((2 * Real.pi) ^ 2 * fSym v) := by rw [hv_sq]
    _ = 2 * Real.pi * Real.sqrt (fSym v) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Integrability of $\sqrt{f}$ on $\Pi^2$ for any nonnegative $f \in L^1(\Pi^2)$. -/
theorem integrableOn_sqrt_piBox {f : ℝ × ℝ → ℝ} (hf_nn : ∀ v, 0 ≤ f v)
    (hf_int : IntegrableOn f piBox volume) :
    IntegrableOn (fun v : ℝ × ℝ ↦ Real.sqrt (f v)) piBox volume := by
  have hpi_fin : volume piBox < ⊤ := by
    rw [piBox_def, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  refine ((integrableOn_const (C := (1 : ℝ)) hpi_fin.ne).add hf_int).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
    (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
  have h1f : (0 : ℝ) ≤ (1 : ℝ) + f v := by linarith [hf_nn v]
  refine ⟨h1f, ?_⟩
  have hsq : f v ≤ 1 + 2 * f v + f v ^ 2 := by nlinarith [hf_nn v]
  simpa [Pi.add_apply] using show f v ≤ (1 + f v) ^ 2 by linarith

/-- Integrability of $\|D_{n_1}(v_1)\| \|D_{n_2}(v_2)\| \sqrt{f(v)}$ on $\Pi^2$. -/
theorem integrableOn_dirichlet_prod_sqrt {f : ℝ × ℝ → ℝ} (hf_nn : ∀ v, 0 ≤ f v)
    (hf_int : IntegrableOn f piBox volume) (n₁ n₂ : ℕ) :
    IntegrableOn (fun v : ℝ × ℝ ↦
      ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (f v)) piBox volume := by
  have hcont : Continuous (fun v : ℝ × ℝ ↦ ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖) :=
    ((continuous_norm_dirichletSum n₁).comp continuous_fst).mul
      ((continuous_norm_dirichletSum n₂).comp continuous_snd)
  have hbdd : IntegrableOn (fun v : ℝ × ℝ ↦
      (‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖) * Real.sqrt (f v)) piBox volume :=
    (integrableOn_sqrt_piBox hf_nn hf_int).bdd_mul hcont.aestronglyMeasurable (.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (norm_dirichletSum_le_nat n₁ v.1) (norm_dirichletSum_le_nat n₂ v.2)
        (norm_nonneg _) (Nat.cast_nonneg _))
  exact hbdd

private lemma integrableOn_fSym_piBox {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : LinearRandomField2D P) :
    IntegrableOn (fun v : ℝ × ℝ ↦ (X.f v + X.f (-v)) / 2) piBox volume := by
  have hneg_pre : (Neg.neg : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox := by
    ext v; simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_neg, Prod.snd_neg, Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hf_neg : IntegrableOn (fun v ↦ X.f (-v)) piBox volume := by
    have hm := measurePreserving_neg_prod2.integrableOn_comp_preimage
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding (f := X.f) (s := piBox)
    rw [hneg_pre] at hm; exact hm.mpr X.integrable_f
  exact (X.integrable_f.add hf_neg).div_const 2

/-- Sharp symmetrized spectral Parseval bound on moving-average rectangular sums. -/
theorem abs_sum_rectIndexSet_a_le_spectral_symm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : LinearRandomField2D P) (b₁ b₂ : ℝ) (u : ℤ × ℤ) :
    |∑ t ∈ rectIndexSet b₁ b₂, X.a (t - u)| ≤
      (2 * Real.pi)⁻¹ * ∫ v in piBox,
        ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
          Real.sqrt ((X.f v + X.f (-v)) / 2) := by
  have h_nn_int : 0 ≤ (2 * Real.pi)⁻¹ * ∫ v in piBox,
      ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
        Real.sqrt ((X.f v + X.f (-v)) / 2) :=
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ by positivity)
  by_cases hb : 0 ≤ b₁ ∧ 0 ≤ b₂
  · obtain ⟨hb₁, hb₂⟩ := hb
    obtain ⟨gHat, hcoeff, hnorm_ae⟩ := spectral_symmetrized_torus_sq X
    let K := rectIndexSet b₁ b₂
    let S : UnitAddTorus (Fin 2) → ℂ := fun z ↦
      ∑ t ∈ K, UnitAddTorus.mFourier (-![t.1 - u.1, t.2 - u.2]) z
    have hS_cont : Continuous S := by
      dsimp only [S]
      fun_prop
    have hint_prod : ∀ t ∈ K, Integrable (fun z : UnitAddTorus (Fin 2) ↦
        UnitAddTorus.mFourier (-![t.1 - u.1, t.2 - u.2]) z • gHat z)
        (volume : Measure (UnitAddTorus (Fin 2))) := fun t _ ↦ by
      simpa only [smul_eq_mul, mul_comm (UnitAddTorus.mFourier _ _)] using
        ((Lp.memLp gHat).integrable one_le_two).bdd_mul
          (UnitAddTorus.mFourier _).continuous.aestronglyMeasurable
          (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
    have hsum_eq : ((∑ t ∈ K, X.a (t - u) : ℝ) : ℂ) =
        ∫ z : UnitAddTorus (Fin 2), S z * gHat z := by
      push_cast
      have hterm : ∀ t ∈ K, (X.a (t - u) : ℂ) =
          ∫ z : UnitAddTorus (Fin 2),
            UnitAddTorus.mFourier (-![t.1 - u.1, t.2 - u.2]) z • gHat z := fun t _ ↦ by
        rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hcoeff]
        rfl
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum K hint_prod]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [S, smul_eq_mul, Finset.sum_mul]
    have h_int_Sg : Integrable (fun z : UnitAddTorus (Fin 2) ↦ S z * gHat z) volume := by
      simp_rw [S, Finset.sum_mul]
      exact integrable_finsetSum K fun t ht ↦ hint_prod t ht
    rw [integral_torus_eq_piBox h_int_Sg.aestronglyMeasurable] at hsum_eq
    have hqmp : QuasiMeasurePreserving torusToPiBoxMap (volume.restrict piBox) volume := by
      refine ⟨continuous_torusToPiBoxMap.aemeasurable, ?_⟩
      rw [map_torusToPiBoxMap_piBox]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    have hpi_meas : AEStronglyMeasurable (fun v : ℝ × ℝ ↦
        S (torusToPiBoxMap v) * gHat (torusToPiBoxMap v)) (volume.restrict piBox) :=
      (hS_cont.comp continuous_torusToPiBoxMap).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable gHat).comp_quasiMeasurePreserving hqmp)
    have hnorm_S : ∀ v : ℝ × ℝ, ‖S (torusToPiBoxMap v)‖ =
        ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ := fun v ↦ by
      have hK_eq : K = Finset.Icc (1 : ℤ) (⌊b₁⌋.toNat : ℤ) ×ˢ
          Finset.Icc (1 : ℤ) (⌊b₂⌋.toNat : ℤ) := by
        simp only [K, rectIndexSet_def, intInterval1To_def,
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr hb₁),
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr hb₂)]
      have hfac : S (torusToPiBoxMap v) =
          Complex.exp (Complex.I * ((u.1 : ℂ) * (v.1 : ℂ) + (u.2 : ℂ) * (v.2 : ℂ))) *
            (starRingEnd ℂ (dirichletSum ⌊b₁⌋.toNat v.1) *
              starRingEnd ℂ (dirichletSum ⌊b₂⌋.toNat v.2)) := by
        have hm_eq : ∀ t : ℤ × ℤ, UnitAddTorus.mFourier (-![t.1 - u.1, t.2 - u.2])
            (torusToPiBoxMap v) =
            Complex.exp (Complex.I * ((u.1 : ℂ) * (v.1 : ℂ) + (u.2 : ℂ) * (v.2 : ℂ))) *
              (starRingEnd ℂ (Complex.exp (Complex.I * (t.1 : ℂ) * (v.1 : ℂ))) *
                starRingEnd ℂ (Complex.exp (Complex.I * (t.2 : ℂ) * (v.2 : ℂ)))) := fun t ↦ by
          change UnitAddTorus.mFourier (-![t.1 - u.1, t.2 - u.2]) (fun i ↦ (((![v.1 / (2 * Real.pi),
            v.2 / (2 * Real.pi)] : Fin 2 → ℝ) i : ℝ) : UnitAddCircle)) = _
          rw [TauCeti.UnitAddTorus.mFourier_coe_apply, ← Complex.exp_conj, ← Complex.exp_conj,
            ← Complex.exp_add, ← Complex.exp_add]
          congr 1; simp [Fin.sum_univ_two]; field_simp [Real.pi_pos.ne']; ring
        simp_rw [S, hm_eq, ← Finset.mul_sum, hK_eq, Finset.sum_product,
          dirichletSum_def, map_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfac, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_conj, Complex.norm_conj]
      simp [one_mul]
    have hnorm_eq : |∑ t ∈ K, X.a (t - u)| =
        ‖(2 * Real.pi) ^ (-2 : ℤ) • ∫ v in piBox,
          S (torusToPiBoxMap v) * gHat (torusToPiBoxMap v)‖ := by
      rw [← hsum_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h_rhs_int : IntegrableOn (fun v : ℝ × ℝ ↦
        ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
          (2 * Real.pi * Real.sqrt ((X.f v + X.f (-v)) / 2))) piBox volume := by
      have h0 : IntegrableOn (fun v : ℝ × ℝ ↦
          ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
            Real.sqrt ((X.f v + X.f (-v)) / 2)) piBox volume :=
        integrableOn_dirichlet_prod_sqrt
          (fun v ↦ div_nonneg (add_nonneg (X.nonneg_f _) (X.nonneg_f _)) (by norm_num))
          (integrableOn_fSym_piBox X) ⌊b₁⌋.toNat ⌊b₂⌋.toNat
      have h1 : IntegrableOn (fun v : ℝ × ℝ ↦ (2 * Real.pi) *
          (‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
            Real.sqrt ((X.f v + X.f (-v)) / 2))) piBox volume := h0.const_mul (2 * Real.pi)
      simpa only [mul_left_comm (2 * Real.pi), ← mul_assoc] using h1
    have h_le_int : ‖∫ v in piBox, S (torusToPiBoxMap v) * gHat (torusToPiBoxMap v)‖ ≤
        ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
          (2 * Real.pi * Real.sqrt ((X.f v + X.f (-v)) / 2)) := by
      have hint_norm : IntegrableOn (fun v : ℝ × ℝ ↦
          ‖S (torusToPiBoxMap v) * gHat (torusToPiBoxMap v)‖) piBox volume :=
        h_rhs_int.mono' hpi_meas.norm (by
          filter_upwards [hnorm_ae] with v hv
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, hnorm_S v, hv])
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_norm h_rhs_int ?_)
      filter_upwards [hnorm_ae] with v hv
      rw [norm_mul, hnorm_S v, hv]
    calc (2 * Real.pi) ^ (-2 : ℤ) * ‖∫ v in piBox, S (torusToPiBoxMap v) * gHat (torusToPiBoxMap v)‖
        ≤ (2 * Real.pi) ^ (-2 : ℤ) * ∫ v in piBox,
            ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
              (2 * Real.pi * Real.sqrt ((X.f v + X.f (-v)) / 2)) :=
          mul_le_mul_of_nonneg_left h_le_int (by positivity)
      _ = (2 * Real.pi)⁻¹ * ∫ v in piBox,
            ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
              Real.sqrt ((X.f v + X.f (-v)) / 2) := by
          have hpull : (fun v : ℝ × ℝ ↦
              ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
                (2 * Real.pi * Real.sqrt ((X.f v + X.f (-v)) / 2))) =
              fun v ↦ (2 * Real.pi) * (‖dirichletSum ⌊b₁⌋.toNat v.1‖ *
                ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt ((X.f v + X.f (-v)) / 2)) := by
            ext v; ring
          rw [hpull, integral_const_mul, ← mul_assoc, zpow_neg, zpow_two]
          congr 1; field_simp [Real.pi_pos.ne']
  · have hempty : rectIndexSet b₁ b₂ = ∅ := by
      rcases not_and_or.mp hb with h1 | h2
      · have hfl : ⌊b₁⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith [not_le.mp h1])
        have hI : intInterval1To b₁ = ∅ := by
          rw [intInterval1To_def, Finset.Icc_eq_empty_iff]; omega
        simp [rectIndexSet_def, hI]
      · have hfl : ⌊b₂⌋ < 1 := Int.floor_lt.mpr (by norm_num; linarith [not_le.mp h2])
        have hI : intInterval1To b₂ = ∅ := by
          rw [intInterval1To_def, Finset.Icc_eq_empty_iff]; omega
        simp [rectIndexSet_def, hI]
    simpa [hempty] using h_nn_int

/-- Spectral Parseval bound on moving-average rectangular sums (valid without assuming $f$ is
even). -/
theorem abs_sum_rectIndexSet_a_le_spectral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : LinearRandomField2D P) (b₁ b₂ : ℝ) (u : ℤ × ℤ) :
    |∑ t ∈ rectIndexSet b₁ b₂, X.a (t - u)| ≤
      (Real.sqrt 2 * Real.pi)⁻¹ * ∫ v in piBox,
        ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v) := by
  have h1 := abs_sum_rectIndexSet_a_le_spectral_symm X b₁ b₂ u
  have hint_pos := integrableOn_dirichlet_prod_sqrt X.nonneg_f X.integrable_f ⌊b₁⌋.toNat ⌊b₂⌋.toNat
  have hneg_pre : (Neg.neg : ℝ × ℝ → ℝ × ℝ) ⁻¹' piBox = piBox := by
    ext v; simp only [Set.mem_preimage, mem_piBox_iff, Prod.fst_neg, Prod.snd_neg, Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hint_neg : IntegrableOn (fun v : ℝ × ℝ ↦
      ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f (-v)))
      piBox volume := by
    have hm := measurePreserving_neg_prod2.integrableOn_comp_preimage
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (f := fun v ↦ ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
        Real.sqrt (X.f v)) (s := piBox)
    rw [hneg_pre] at hm
    refine (hm.mpr hint_pos).congr_fun (fun v _ ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
    simp [← dirichletSum_conj]
  have h_eq_neg : ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
        Real.sqrt (X.f (-v)) =
      ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
        Real.sqrt (X.f v) := by
    have hm := measurePreserving_neg_prod2.setIntegral_preimage_emb
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun v ↦ ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
        Real.sqrt (X.f v)) piBox
    rw [hneg_pre] at hm
    refine (integral_congr_ae (.of_forall fun v ↦ ?_)).trans hm
    simp [← dirichletSum_conj]
  have hsqrt_ineq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.sqrt ((a + b) / 2) ≤ (Real.sqrt a + Real.sqrt b) / Real.sqrt 2 := fun a b ha hb ↦ by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hnn : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  have hsym_int := integrableOn_dirichlet_prod_sqrt
    (fun v ↦ div_nonneg (add_nonneg (X.nonneg_f _) (X.nonneg_f _)) (by norm_num))
    (integrableOn_fSym_piBox X) ⌊b₁⌋.toNat ⌊b₂⌋.toNat
  have hint_le : ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
        Real.sqrt ((X.f v + X.f (-v)) / 2) ≤
      (2 / Real.sqrt 2) * ∫ v in piBox,
        ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v) := by
    have hmono : ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
          Real.sqrt ((X.f v + X.f (-v)) / 2) ≤
        ∫ v in piBox, (Real.sqrt 2)⁻¹ *
          (‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v) +
            ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
              Real.sqrt (X.f (-v))) := by
      refine integral_mono hsym_int ((hint_pos.add hint_neg).const_mul _) fun v ↦ ?_
      have hle := mul_le_mul_of_nonneg_left
        (hsqrt_ineq (X.f v) (X.f (-v)) (X.nonneg_f _) (X.nonneg_f _))
        (mul_nonneg (norm_nonneg (dirichletSum ⌊b₁⌋.toNat v.1))
          (norm_nonneg (dirichletSum ⌊b₂⌋.toNat v.2)))
      linarith [show ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
          ((Real.sqrt (X.f v) + Real.sqrt (X.f (-v))) / Real.sqrt 2) =
          (Real.sqrt 2)⁻¹ * (‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
            Real.sqrt (X.f v) + ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ *
              Real.sqrt (X.f (-v))) by ring]
    rw [integral_const_mul, integral_add hint_pos hint_neg, h_eq_neg, ← two_mul] at hmono
    linarith [show (Real.sqrt 2)⁻¹ * (2 * ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ *
        ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v)) =
        (2 / Real.sqrt 2) * ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ *
          ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v) by ring]
  calc |∑ t ∈ rectIndexSet b₁ b₂, X.a (t - u)|
      ≤ (2 * Real.pi)⁻¹ * ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ *
          ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt ((X.f v + X.f (-v)) / 2) := h1
    _ ≤ (2 * Real.pi)⁻¹ * ((2 / Real.sqrt 2) * ∫ v in piBox, ‖dirichletSum ⌊b₁⌋.toNat v.1‖ *
          ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity))
    _ = (Real.sqrt 2 * Real.pi)⁻¹ * ∫ v in piBox,
          ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v) := by
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Exact $(2\pi)^{-1}$ spectral Parseval bound when the spectral density is even on $\Pi^2$. -/
theorem abs_sum_rectIndexSet_a_le_spectral_of_even {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : LinearRandomField2D P)
    (hf_even : ∀ v ∈ piBox, X.f (-v) = X.f v) (b₁ b₂ : ℝ) (u : ℤ × ℤ) :
    |∑ t ∈ rectIndexSet b₁ b₂, X.a (t - u)| ≤
      (2 * Real.pi)⁻¹ * ∫ v in piBox,
        ‖dirichletSum ⌊b₁⌋.toNat v.1‖ * ‖dirichletSum ⌊b₂⌋.toNat v.2‖ * Real.sqrt (X.f v) := by
  refine (abs_sum_rectIndexSet_a_le_spectral_symm X b₁ b₂ u).trans_eq ?_
  congr 1
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun v hv ↦ ?_
  rw [hf_even v hv, add_self_div_two]

end Papers.arxiv_2301_02015
