module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Abkar, "Polyanalytic Besov spaces and
   approximation by dilatations", arXiv:2303.08688, https://arxiv.org/abs/2303.08688. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08688.UnitDisk
public import Papers.arxiv_2303_08688.UpperHalfPlane
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Angular and Radial-Angular Weights for Polyanalytic Spaces

This module formalizes Section 4 of Ali Abkar, *Polyanalytic Besov spaces and approximation by
dilatations* (`arXiv:2303.08688`, `main.tex`, lines 383–467), under standard Lean axioms:

- Polar-coordinate integrability lemmas on the unit disk $\mathbb{D}$ and on bounded balls and
  local compact subsets of the upper half-plane $\mathbb{C}^+$.
- `theorem_4_1_angular_dilatation_besovDisk` and `theorem_4_1_angular_poly_dense_besovDisk`:
  dilatation convergence and density of $q$-analytic polynomials in $\mathcal{B}^p_{q,w}$
  ($2 \le p < \infty$) for integrable angular weights on $\mathbb{D}$ (Theorem 4.1).
- `theorem_4_2_radial_angular_dilatation_besovDisk` and
  `theorem_4_2_radial_angular_poly_dense_besovDisk`: dilatation convergence and density of
  $q$-analytic polynomials in $\mathcal{B}^p_{q,w}$ ($2 \le p < \infty$) for radial-angular
  weights $w(s e^{i\theta}) = \omega(s) v(\theta)$ on $\mathbb{D}$ (Theorem 4.2).
- `theorem_4_3_angular_dilatation_dirichletUHP`: dilatation convergence in
  $\mathcal{D}^p_{q,w}(\mathbb{C}^+)$ ($0 < p < \infty$) for integrable angular weights on
  $\mathbb{C}^+$ (Theorem 4.3).
- `theorem_4_4_radial_angular_dilatation_besovUHP`: dilatation convergence in
  $\mathcal{B}^p_{q,w}(\mathbb{C}^+)$ ($2 \le p < \infty$) for radial-angular weights
  $w(s e^{i\theta}) = \omega(s) v(\theta)$ on $\mathbb{C}^+$ (Theorem 4.4).
- `example_4_0_angular_weight_disk`, `nonvacuity_disk_polyanalytic`, and
  `nonvacuity_uhp_polyanalytic`: the Section 4 angular weight example and genuine $2$-analytic
  non-holomorphic witnesses on $\mathbb{D}$ and $\mathbb{C}^+$.
-/

public section

namespace Papers.arxiv_2303_08688

open Complex Filter MeasureTheory Metric Topology
open scoped ENNReal

/-! ### Polar-coordinate measurability and integrability helpers -/

/-- Shifted polar angle sending $(-\pi, \pi)$ onto $[0, 2\pi) \setminus \{\pi\}$. -/
private noncomputable def shiftAngle (θ : ℝ) : ℝ :=
  if 0 ≤ θ then θ else θ + 2 * Real.pi

private theorem shiftAngle_arg (z : ℂ) : shiftAngle (Complex.arg z) = angle2Pi z := by
  rw [shiftAngle, angle2Pi_def]

private theorem shiftAngle_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    shiftAngle θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  rw [shiftAngle]
  split_ifs with h
  · exact ⟨h, by linarith [hθ.2, Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩

private theorem arg_mem_Ioo_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Complex.arg z ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have him : 0 < z.im := mem_upperHalfPlane_iff.mp hz
  have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr him.le
  have hne : Complex.arg z ≠ 0 := by
    intro h0
    have := (Complex.arg_eq_zero_iff.mp h0).2
    linarith
  have hlt : Complex.arg z < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  exact ⟨lt_of_le_of_ne hnn (Ne.symm hne), hlt⟩

private theorem arg_div_real {z : ℂ} {r : ℝ} (hr : 0 < r) :
    Complex.arg (z / (r : ℂ)) = Complex.arg z := by
  have h : z / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * z := by
    rw [div_eq_inv_mul, Complex.ofReal_inv]
  rw [h, Complex.arg_real_mul z (inv_pos.mpr hr)]

private theorem div_real_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane)
    {r : ℝ} (hr : 0 < r) : z / (r : ℂ) ∈ upperHalfPlane := by
  rw [mem_upperHalfPlane_iff] at hz ⊢
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simpa using mul_pos hz (inv_pos.mpr hr)

private theorem slitPlane_ae_eq_univ : (Complex.slitPlane : Set ℂ) =ᵐ[volume] Set.univ := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' polarCoord.source = Complex.slitPlane := by
    ext z
    simp [Complex.mem_slitPlane_iff, polarCoord_source]
  have hcompl : Complex.slitPlaneᶜ = Complex.measurableEquivRealProd ⁻¹' polarCoord.sourceᶜ := by
    rw [← hpre, Set.preimage_compl]
  rw [ae_eq_univ, hcompl]
  have hmeas : MeasurableSet (polarCoord.sourceᶜ : Set (ℝ × ℝ)) :=
    polarCoord.open_source.measurableSet.compl
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet]
  exact ae_eq_univ.mp polarCoord_source_ae_eq_univ

private theorem measurable_complex_polarCoord : Measurable Complex.polarCoord := by
  have hfn : (Complex.polarCoord : ℂ → ℝ × ℝ) = fun z => (‖z‖, Complex.arg z) :=
    funext Complex.polarCoord_apply
  rw [hfn]
  exact continuous_norm.measurable.prodMk Complex.measurable_arg

private theorem continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm :=
  Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm

private theorem quasiMeasurePreserving_complex_polarCoord :
    QuasiMeasurePreserving Complex.polarCoord
      (volume.restrict Complex.slitPlane) (volume.restrict Complex.polarCoord.target) := by
  refine ⟨measurable_complex_polarCoord.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply measurable_complex_polarCoord hs,
    Measure.restrict_apply (measurable_complex_polarCoord hs)]
  have hmeas_inter : MeasurableSet (Complex.polarCoord ⁻¹' s ∩ Complex.slitPlane) :=
    (measurable_complex_polarCoord hs).inter Complex.polarCoord.open_source.measurableSet
  rw [← lintegral_indicator_one hmeas_inter, ← Complex.lintegral_comp_polarCoord_symm]
  have htarget_eq : polarCoord.target = Complex.polarCoord.target := rfl
  rw [htarget_eq]
  have hnot_mem : ∀ᵐ p ∂(volume.restrict Complex.polarCoord.target), p ∉ s := by
    rw [ae_iff]
    simpa [not_not] using h0
  refine (lintegral_eq_zero_iff' ?_).mpr ?_
  · exact (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.smul
      (((measurable_const.indicator hmeas_inter).comp
        continuous_complex_polarCoord_symm.measurable).aemeasurable)
  · filter_upwards [ae_restrict_mem Complex.polarCoord.open_target.measurableSet, hnot_mem] with
      p hp hp_not
    have hnot : Complex.polarCoord.symm p ∉ Complex.polarCoord ⁻¹' s ∩ Complex.slitPlane := by
      intro hmem
      have h1 : Complex.polarCoord (Complex.polarCoord.symm p) ∈ s := hmem.1
      rw [Complex.polarCoord.right_inv hp] at h1
      exact hp_not h1
    rw [Set.indicator_of_notMem hnot, smul_zero]
    rfl

/-- General polar-coordinate integrability for a nonnegative product $\omega(r)\psi(\theta)$ on a
polar rectangle $(0, R) \times T \subseteq (0, \infty) \times (-\pi, \pi)$. -/
private theorem integrableOn_polar_rect {R : ℝ} {T : Set ℝ}
    (hT_meas : MeasurableSet T) (hT_sub : T ⊆ Set.Ioo (-Real.pi) Real.pi)
    {U : Set ℂ} (hU_meas : MeasurableSet U)
    (hU_polar : ∀ p ∈ Complex.polarCoord.target,
      Complex.polarCoord.symm p ∈ U ↔ p.1 ∈ Set.Ioo 0 R ∧ p.2 ∈ T)
    (hU_fwd : ∀ z ∈ U ∩ Complex.slitPlane, Complex.polarCoord z ∈ Set.Ioo 0 R ×ˢ T)
    {ω ψ : ℝ → ℝ}
    (hω_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) R, 0 ≤ ω s)
    (hψ_nonneg : ∀ θ ∈ T, 0 ≤ ψ θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 R) volume)
    (hψ_int : IntegrableOn ψ T volume) :
    IntegrableOn (fun z : ℂ => ω ‖z‖ * ψ (Complex.arg z)) U volume := by
  have hω_meas : AEStronglyMeasurable ω (volume.restrict (Set.Ioo 0 R)) := by
    have hinv_cont : ContinuousOn (fun s : ℝ => s⁻¹) (Set.Ioo 0 R) :=
      continuousOn_inv₀.mono fun s (hs : s ∈ Set.Ioo (0 : ℝ) R) => hs.1.ne'
    have hinv : AEStronglyMeasurable (fun s : ℝ => s⁻¹) (volume.restrict (Set.Ioo 0 R)) :=
      hinv_cont.aestronglyMeasurable measurableSet_Ioo
    refine (hinv.mul hω_int.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [Pi.mul_apply, inv_mul_cancel_left₀ hs.1.ne']
  have hrect_meas : MeasurableSet (Set.Ioo (0 : ℝ) R ×ˢ T) := measurableSet_Ioo.prod hT_meas
  have hG_meas_rect :
      AEStronglyMeasurable (fun p : ℝ × ℝ => ω p.1 * ψ p.2)
        (volume.restrict (Set.Ioo (0 : ℝ) R ×ˢ T)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hω_meas.comp_fst.mul hψ_int.aestronglyMeasurable.comp_snd
  have hG_meas_target :
      AEStronglyMeasurable ((Set.Ioo (0 : ℝ) R ×ˢ T).indicator fun p : ℝ × ℝ => ω p.1 * ψ p.2)
        (volume.restrict Complex.polarCoord.target) :=
    ((aestronglyMeasurable_indicator_iff hrect_meas).mpr hG_meas_rect).restrict
  have hcomp_slit :
      AEStronglyMeasurable
        (fun z : ℂ =>
          (Set.Ioo (0 : ℝ) R ×ˢ T).indicator (fun p : ℝ × ℝ => ω p.1 * ψ p.2)
            (Complex.polarCoord z))
        (volume.restrict Complex.slitPlane) :=
    hG_meas_target.comp_quasiMeasurePreserving quasiMeasurePreserving_complex_polarCoord
  have hcomp_univ :
      AEStronglyMeasurable
        (fun z : ℂ =>
          (Set.Ioo (0 : ℝ) R ×ˢ T).indicator (fun p : ℝ × ℝ => ω p.1 * ψ p.2)
            (Complex.polarCoord z))
        volume := by
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_eq_univ.mp slitPlane_ae_eq_univ)] at hcomp_slit
  have hF_meas :
      AEStronglyMeasurable (fun z : ℂ => ω ‖z‖ * ψ (Complex.arg z)) (volume.restrict U) := by
    refine hcomp_univ.restrict.congr ?_
    filter_upwards [ae_restrict_mem hU_meas,
      ae_restrict_of_ae (ae_eq_univ.mp slitPlane_ae_eq_univ)] with z hzU hzS
    have hp := hU_fwd z ⟨hzU, hzS⟩
    rw [Set.indicator_of_mem hp, Complex.polarCoord_apply]
  refine ⟨hF_meas, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator hU_meas, ← Complex.lintegral_comp_polarCoord_symm]
  have htarget_eq : polarCoord.target = Complex.polarCoord.target := rfl
  rw [htarget_eq]
  have hsub_target : Set.Ioo (0 : ℝ) R ×ˢ T ⊆ Complex.polarCoord.target :=
    Set.prod_mono (fun s hs => hs.1) hT_sub
  have hlint_eq :
      ∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 •
            U.indicator (fun z : ℂ => ‖ω ‖z‖ * ψ (Complex.arg z)‖ₑ) (Complex.polarCoord.symm p) =
        ∫⁻ p in Set.Ioo (0 : ℝ) R ×ˢ T, ‖p.1 * ω p.1‖ₑ * ‖ψ p.2‖ₑ := by
    calc
      ∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 •
            U.indicator (fun z : ℂ => ‖ω ‖z‖ * ψ (Complex.arg z)‖ₑ) (Complex.polarCoord.symm p)
        = ∫⁻ p in Complex.polarCoord.target,
            (Set.Ioo (0 : ℝ) R ×ˢ T).indicator
              (fun p : ℝ × ℝ => ‖p.1 * ω p.1‖ₑ * ‖ψ p.2‖ₑ) p := by
          refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
            fun p hp => ?_
          have hright := Complex.polarCoord.right_inv hp
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            have := congrArg Prod.fst hright
            simpa [Complex.polarCoord_apply] using this
          have harg : Complex.arg (Complex.polarCoord.symm p) = p.2 := by
            have := congrArg Prod.snd hright
            simpa [Complex.polarCoord_apply] using this
          by_cases hmem : p ∈ Set.Ioo (0 : ℝ) R ×ˢ T
          · have hsymm : Complex.polarCoord.symm p ∈ U := (hU_polar p hp).mpr hmem
            rw [Set.indicator_of_mem hsymm, Set.indicator_of_mem hmem, hnorm, harg, smul_eq_mul]
            have hr_nn : 0 ≤ p.1 := hmem.1.1.le
            have hω_nn : 0 ≤ ω p.1 := hω_nonneg p.1 hmem.1
            have hψ_nn : 0 ≤ ψ p.2 := hψ_nonneg p.2 hmem.2
            rw [Real.eNorm_eq_ofReal (mul_nonneg hω_nn hψ_nn),
              Real.eNorm_eq_ofReal (mul_nonneg hr_nn hω_nn),
              Real.eNorm_eq_ofReal hψ_nn,
              ← ENNReal.ofReal_mul hr_nn,
              ← ENNReal.ofReal_mul (mul_nonneg hr_nn hω_nn), mul_assoc]
          · have hnsymm : Complex.polarCoord.symm p ∉ U := fun h => hmem ((hU_polar p hp).mp h)
            rw [Set.indicator_of_notMem hnsymm, Set.indicator_of_notMem hmem, smul_zero]
      _ = ∫⁻ p in Set.Ioo (0 : ℝ) R ×ˢ T, ‖p.1 * ω p.1‖ₑ * ‖ψ p.2‖ₑ := by
          rw [setLIntegral_indicator hrect_meas, Set.inter_eq_left.mpr hsub_target]
  rw [hlint_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hω_int.aestronglyMeasurable.eNorm hψ_int.aestronglyMeasurable.eNorm]
  exact ENNReal.mul_lt_top hω_int.2 hψ_int.2

private theorem integrableOn_shiftAngle {v : ℝ → ℝ}
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume) :
    IntegrableOn (fun θ : ℝ => v (shiftAngle θ)) (Set.Ioo (-Real.pi) Real.pi) volume := by
  have hunion : Set.Ioo (-Real.pi) Real.pi = Set.Ioo (-Real.pi) 0 ∪ Set.Ico 0 Real.pi := by
    ext θ
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro h
      by_cases h0 : θ < 0
      · exact Or.inl ⟨h.1, h0⟩
      · push Not at h0
        exact Or.inr ⟨h0, h.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans Real.pi_pos⟩
      · exact ⟨by linarith [Real.pi_pos], h2⟩
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hv_hi : IntegrableOn v (Set.Ioo Real.pi (2 * Real.pi)) volume :=
      hv_int.mono_set fun θ hθ => ⟨(Real.pi_pos.trans hθ.1).le, hθ.2⟩
    have hv_ind : Integrable ((Set.Ioo Real.pi (2 * Real.pi)).indicator v) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hv_hi
    have hv_shift :
        Integrable (fun θ : ℝ => (Set.Ioo Real.pi (2 * Real.pi)).indicator v (θ + 2 * Real.pi))
          volume :=
      hv_ind.comp_add_right (2 * Real.pi)
    have hEq :
        (fun θ : ℝ => (Set.Ioo Real.pi (2 * Real.pi)).indicator v (θ + 2 * Real.pi)) =
          (Set.Ioo (-Real.pi) 0).indicator (fun θ : ℝ => v (shiftAngle θ)) := by
      ext θ
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) 0
      · have hmem : θ + 2 * Real.pi ∈ Set.Ioo Real.pi (2 * Real.pi) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hθ, shiftAngle]
        split_ifs with h0
        · linarith [hθ.2]
        · rfl
      · have hnot : θ + 2 * Real.pi ∉ Set.Ioo Real.pi (2 * Real.pi) := by
          intro hmem
          exact hθ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hθ]
    rw [hEq] at hv_shift
    exact (integrable_indicator_iff measurableSet_Ioo).mp hv_shift
  · have hv_lo : IntegrableOn v (Set.Ico 0 Real.pi) volume :=
      hv_int.mono_set fun θ hθ => ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    refine hv_lo.congr_fun (fun θ hθ => ?_) measurableSet_Ico
    rw [shiftAngle]
    split_ifs with h0
    · rfl
    · exact (h0 hθ.1).elim

/-! ### Public polar-coordinate integrability theorems -/

/-- Polar-coordinate integrability of a radial-angular product $\omega(|z|) v(\arg_{[0,2\pi)}(z))$
on the unit disk $\mathbb{D}$. -/
theorem integrableOn_radial_angular_disk {ω v : ℝ → ℝ}
    (hω_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ω s)
    (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 1) volume)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume) :
    IntegrableOn (fun z : ℂ => ω ‖z‖ * v (angle2Pi z)) unitDisk volume := by
  have hψ_nonneg : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, 0 ≤ v (shiftAngle θ) := fun θ hθ =>
    hv_nonneg _ (shiftAngle_mem_Ico hθ)
  have hrect := integrableOn_polar_rect (R := 1) measurableSet_Ioo Set.Subset.rfl
    measurableSet_unitDisk
    (fun p hp => by
      have hp1 : 0 < p.1 := hp.1
      have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
      simp only [mem_unitDisk_iff, Complex.norm_polarCoord_symm, abs_of_pos hp1, Set.mem_Ioo,
        hp1, hp2, true_and, and_true])
    (fun z hz => by
      have hzD : ‖z‖ < 1 := mem_unitDisk_iff.mp hz.1
      have hsrc : z ∈ Complex.polarCoord.source := hz.2
      have htar : Complex.polarCoord z ∈ Complex.polarCoord.target :=
        Complex.polarCoord.map_source hsrc
      rw [Complex.polarCoord_apply] at htar ⊢
      exact ⟨⟨htar.1, hzD⟩, htar.2⟩)
    hω_nonneg hψ_nonneg hω_int (integrableOn_shiftAngle hv_int)
  refine hrect.congr_fun (fun z _ => ?_) measurableSet_unitDisk
  dsimp only
  rw [shiftAngle_arg]

/-- Polar-coordinate integrability of an angular weight $v(\arg_{[0,2\pi)}(z))$ on the unit disk
$\mathbb{D}$. -/
theorem integrableOn_angular_disk {v : ℝ → ℝ}
    (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume) :
    IntegrableOn (fun z : ℂ => v (angle2Pi z)) unitDisk volume := by
  have hω_int : IntegrableOn (fun s : ℝ => s * 1) (Set.Ioo 0 1) volume := by
    have hcont : Continuous (fun s : ℝ => s * (1 : ℝ)) := continuous_id.mul continuous_const
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have h := integrableOn_radial_angular_disk (ω := fun _ => 1) (fun _ _ => zero_le_one)
    hv_nonneg hω_int hv_int
  simpa only [one_mul] using h

/-- Polar-coordinate integrability of a radial-angular product $\omega(|z|) v(\arg z)$ on the
bounded upper half-disk $\mathbb{C}^+ \cap B(0, R)$. -/
theorem integrableOn_radial_angular_uhp_ball {R : ℝ} {ω v : ℝ → ℝ}
    (hω_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) R, 0 ≤ ω s)
    (hv_nonneg : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 ≤ v θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 R) volume)
    (hv_int : IntegrableOn v (Set.Ioo 0 Real.pi) volume) :
    IntegrableOn (fun z : ℂ => ω ‖z‖ * v (Complex.arg z))
      (upperHalfPlane ∩ Metric.ball 0 R) volume := by
  refine integrableOn_polar_rect measurableSet_Ioo
    (fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    (measurableSet_upperHalfPlane.inter measurableSet_ball)
    (fun p hp => ?_)
    (fun z hz => ?_)
    hω_nonneg hv_nonneg hω_int hv_int
  · have hp1 : 0 < p.1 := hp.1
    have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
    simp only [Set.mem_inter_iff, mem_upperHalfPlane_iff, Metric.mem_ball, dist_zero_right,
      Complex.norm_polarCoord_symm, abs_of_pos hp1, Set.mem_Ioo, hp1, true_and]
    have him : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := by
      simp only [Complex.polarCoord_symm_apply, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [him, mul_pos_iff_of_pos_left hp1]
    constructor
    · rintro ⟨hsin, hltR⟩
      refine ⟨hltR, ?_, hp2.2⟩
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hneg
      · rw [h0, Real.sin_zero] at hsin
        exact lt_irrefl 0 hsin
      · have hpos : 0 < Real.sin (-p.2) :=
          Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hp2.1])
        rw [Real.sin_neg] at hpos
        linarith
    · rintro ⟨hltR, hθ0, hθpi⟩
      exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi, hltR⟩
  · have hzU : z ∈ upperHalfPlane := hz.1.1
    have hzB : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.1.2
    have hnorm_pos : 0 < ‖z‖ := by
      have him : 0 < z.im := mem_upperHalfPlane_iff.mp hzU
      exact norm_pos_iff.mpr fun h0 => by simp [h0] at him
    rw [Complex.polarCoord_apply]
    exact ⟨⟨hnorm_pos, hzB⟩, arg_mem_Ioo_of_mem_upperHalfPlane hzU⟩

/-- Under the radial upper half-plane condition `SatisfiesRadialUHPCond ω`, integrability of
$s \omega(s)$ on $(0, 1)$ propagates to $(0, R)$ for every $R > 0$, yielding local integrability
of $z \mapsto \omega(|z|) v(\arg z)$ on $\mathbb{C}^+$. -/
theorem locallyIntegrableOn_radial_angular_uhp_of_cond {ω v : ℝ → ℝ}
    (hω_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ ω s)
    (hω_meas : AEStronglyMeasurable ω (volume.restrict (Set.Ioi 0)))
    (hv_nonneg : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 ≤ v θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 1) volume)
    (hv_int : IntegrableOn v (Set.Ioo 0 Real.pi) volume)
    (hω_cond : SatisfiesRadialUHPCond ω) :
    LocallyIntegrableOn (fun z : ℂ => ω ‖z‖ * v (Complex.arg z)) upperHalfPlane volume := by
  obtain ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, hcond⟩ := satisfiesRadialUHPCond_iff.mp hω_cond
  have hstep : ∀ m : ℕ, IntegrableOn (fun s : ℝ => s * ω s) (Set.Ioo 0 (r₀⁻¹ ^ m)) volume := by
    intro m
    induction m with
    | zero => simpa using hω_int
    | succ m ih =>
      have hind : Integrable ((Set.Ioo (0 : ℝ) (r₀⁻¹ ^ m)).indicator fun s => s * ω s) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr ih
      have hcomp :
          Integrable
            (fun t : ℝ => (Set.Ioo (0 : ℝ) (r₀⁻¹ ^ m)).indicator (fun s => s * ω s) (r₀ * t))
            volume :=
        hind.comp_mul_left' hr₀_pos.ne'
      have hEq :
          (fun t : ℝ => (Set.Ioo (0 : ℝ) (r₀⁻¹ ^ m)).indicator (fun s => s * ω s) (r₀ * t)) =
            (Set.Ioo (0 : ℝ) (r₀⁻¹ ^ (m + 1))).indicator (fun t => (r₀ * t) * ω (r₀ * t)) := by
        ext t
        have hiff :
            r₀ * t ∈ Set.Ioo (0 : ℝ) (r₀⁻¹ ^ m) ↔ t ∈ Set.Ioo (0 : ℝ) (r₀⁻¹ ^ (m + 1)) := by
          simp only [Set.mem_Ioo, mul_pos_iff_of_pos_left hr₀_pos, pow_succ']
          constructor
          · rintro ⟨ht0, hlt⟩
            refine ⟨ht0, ?_⟩
            have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hr₀_pos)
            rwa [inv_mul_cancel_left₀ hr₀_pos.ne'] at this
          · rintro ⟨ht0, hlt⟩
            refine ⟨ht0, ?_⟩
            have := mul_lt_mul_of_pos_left hlt hr₀_pos
            rwa [mul_inv_cancel_left₀ hr₀_pos.ne'] at this
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) (r₀⁻¹ ^ (m + 1))
        · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (fun h => ht (hiff.mp h)), Set.indicator_of_notMem ht]
      rw [hEq] at hcomp
      have hscaled_int :
          IntegrableOn (fun t : ℝ => (r₀ * t) * ω (r₀ * t)) (Set.Ioo 0 (r₀⁻¹ ^ (m + 1))) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mp hcomp
      have hmeas_sub :
          AEStronglyMeasurable (fun t : ℝ => t * ω t)
            (volume.restrict (Set.Ioo 0 (r₀⁻¹ ^ (m + 1)))) :=
        (continuous_id.aestronglyMeasurable).mul
          (hω_meas.mono_measure
            (Measure.restrict_mono (s := Set.Ioo (0 : ℝ) (r₀⁻¹ ^ (m + 1))) (s' := Set.Ioi 0)
              (fun _ ht => ht.1) le_rfl))
      refine (hscaled_int.const_mul (C / r₀ ^ (k + 1))).mono' hmeas_sub ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have hnn : 0 ≤ t * ω t := mul_nonneg ht0.le (hω_nonneg t ht0)
      rw [Real.norm_of_nonneg hnn]
      have hineq := hcond r₀ le_rfl hr₀_lt1 (r₀ * t) (mul_pos hr₀_pos ht0)
      rw [mul_div_cancel_left₀ t hr₀_pos.ne'] at hineq
      have hrk1 : 0 < r₀ ^ (k + 1) := pow_pos hr₀_pos (k + 1)
      rw [div_mul_eq_mul_div, le_div_iff₀ hrk1]
      calc t * ω t * r₀ ^ (k + 1) = (r₀ ^ k * ω t) * (r₀ * t) := by rw [pow_succ]; ring
        _ ≤ (C * ω (r₀ * t)) * (r₀ * t) :=
            mul_le_mul_of_nonneg_right hineq (mul_pos hr₀_pos ht0).le
        _ = C * (r₀ * t * ω (r₀ * t)) := by ring
  have hω_all : ∀ R : ℝ, 0 < R → IntegrableOn (fun s : ℝ => s * ω s) (Set.Ioo 0 R) volume := by
    intro R _
    have hgt1 : (1 : ℝ) < r₀⁻¹ := one_lt_inv₀ hr₀_pos |>.mpr hr₀_lt1
    have htend : Tendsto (fun m : ℕ => r₀⁻¹ ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt1
    obtain ⟨m, hm⟩ := (htend.eventually (Filter.eventually_ge_atTop R)).exists
    exact (hstep m).mono_set fun s hs => ⟨hs.1, hs.2.trans_le hm⟩
  rw [locallyIntegrableOn_iff isOpen_upperHalfPlane.isLocallyClosed]
  intro K hK_sub hK_compact
  obtain ⟨R₀, hR₀⟩ := hK_compact.isBounded.subset_ball (0 : ℂ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK_ball : K ⊆ upperHalfPlane ∩ Metric.ball 0 R := fun z hz =>
    ⟨hK_sub hz, Metric.ball_subset_ball (le_max_left _ _) (hR₀ hz)⟩
  exact (integrableOn_radial_angular_uhp_ball (fun s hs => hω_nonneg s hs.1) hv_nonneg
    (hω_all R hR_pos) hv_int).mono_set hK_ball

/-! ### Theorem 4.1: Angular weights in $\mathcal{B}^p_{q,w}$ on the unit disk -/

private theorem angular_disk_weight_props {v : ℝ → ℝ}
    (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume)
    {w : ℂ → ℝ} (hw : ∀ z ∈ unitDisk, w z = v (angle2Pi z)) :
    (∀ z ∈ unitDisk, 0 ≤ w z) ∧ IntegrableOn w unitDisk volume ∧ SatisfiesDiskWeightCond w := by
  have hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z := fun z hz => by
    rw [hw z hz]
    exact hv_nonneg _ ⟨angle2Pi_nonneg z, angle2Pi_lt_two_pi z⟩
  have hw_int : IntegrableOn w unitDisk volume :=
    (integrableOn_angular_disk hv_nonneg hv_int).congr_fun
      (fun z hz => (hw z hz).symm) measurableSet_unitDisk
  have hw_cond : SatisfiesDiskWeightCond w := by
    rw [satisfiesDiskWeightCond_iff]
    refine ⟨1, 0, 1 / 2, one_pos, by norm_num, by norm_num, fun r hr0 hr1 z hzr => ?_⟩
    have hr_pos : 0 < r := by linarith
    have hzD : z ∈ unitDisk := mem_unitDisk_iff.mpr (hzr.trans hr1)
    have hzrD : z / (r : ℂ) ∈ unitDisk := by
      rw [mem_unitDisk_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_lt_one hr_pos]
      exact hzr
    simp only [pow_zero, one_mul, hw _ hzrD, hw _ hzD, angle2Pi_div_real hr_pos, le_refl]
  exact ⟨hw_nonneg, hw_int, hw_cond⟩

/-- For $2 \le p < \infty$ and a nonnegative angular weight $w(z) = v(\arg_{[0, 2\pi)}(z))$ on
$\mathbb{D}$ with $\int_0^{2\pi} v(\theta)\,d\theta < \infty$, the dilatations $f_r$ converge to
$f$ in $\mathcal{B}^p_{q,w}$ as $r \to 1^-$. -/
theorem theorem_4_1_angular_dilatation_besovDisk {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {v : ℝ → ℝ} (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume)
    {w : ℂ → ℝ} (hw : ∀ z ∈ unitDisk, w z = v (angle2Pi z))
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) :
    Tendsto (fun r => polyBesovDiskNorm p w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hw_nonneg, hw_int, hw_cond⟩ := angular_disk_weight_props hv_nonneg hv_int hw
  exact tendsto_polyBesovDiskNorm_dilatation hp hw_nonneg hw_int hw_cond hf

/-- For $2 \le p < \infty$ and a nonnegative angular weight $w(z) = v(\arg_{[0, 2\pi)}(z))$ on
$\mathbb{D}$ with $\int_0^{2\pi} v(\theta)\,d\theta < \infty$, the $q$-analytic polynomials are
dense in $\mathcal{B}^p_{q,w}$. -/
theorem theorem_4_1_angular_poly_dense_besovDisk {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {v : ℝ → ℝ} (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume)
    {w : ℂ → ℝ} (hw : ∀ z ∈ unitDisk, w z = v (angle2Pi z))
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) :
    ∀ ε > 0, ∃ P : ℂ → ℂ, IsPolyanalyticPoly q P ∧ MemPolyBesovDisk p q w P ∧
      polyBesovDiskNorm p w (P - f) < ε := by
  obtain ⟨hw_nonneg, hw_int, hw_cond⟩ := angular_disk_weight_props hv_nonneg hv_int hw
  intro ε hε
  exact theorem_2_2_polyanalytic_poly_dense_besovDisk hp hw_nonneg hw_int hw_cond hf hε

/-! ### Theorem 4.2: Radial-angular weights in $\mathcal{B}^p_{q,w}$ on the unit disk -/

private theorem radial_angular_disk_weight_props {ω v : ℝ → ℝ}
    (hω_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ω s)
    (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 1) volume)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume)
    (hω_cond : SatisfiesRadialDiskCond ω)
    {w : ℂ → ℝ} (hw : ∀ z ∈ unitDisk, z ≠ 0 → w z = ω ‖z‖ * v (angle2Pi z)) :
    IntegrableOn w unitDisk volume ∧ PuncturedDiskWeightCond w := by
  have hw_int : IntegrableOn w unitDisk volume := by
    have hprod := integrableOn_radial_angular_disk hω_nonneg hv_nonneg hω_int hv_int
    refine hprod.congr_fun_ae ?_
    have hne0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_unitDisk, ae_restrict_of_ae hne0] with z hzD hz0
    exact (hw z hzD hz0).symm
  have hw_cond : PuncturedDiskWeightCond w := by
    obtain ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, hcond⟩ := satisfiesRadialDiskCond_iff.mp hω_cond
    rw [puncturedDiskWeightCond_iff]
    refine ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, fun r hr0 hr1 z hz_pos hzr => ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr0
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hzD : z ∈ unitDisk := mem_unitDisk_iff.mpr (hzr.trans hr1)
    have hnorm_div : ‖z / (r : ℂ)‖ = ‖z‖ / r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hzrD : z / (r : ℂ) ∈ unitDisk := by
      rw [mem_unitDisk_iff, hnorm_div, div_lt_one hr_pos]
      exact hzr
    have hzr0 : z / (r : ℂ) ≠ 0 := div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    rw [hw _ hzrD hzr0, hw _ hzD hz0, hnorm_div, angle2Pi_div_real hr_pos]
    have hv_nn : 0 ≤ v (angle2Pi z) := hv_nonneg _ ⟨angle2Pi_nonneg z, angle2Pi_lt_two_pi z⟩
    have hω_le := hcond r hr0 hr1 ‖z‖ hz_pos hzr
    calc r ^ k * (ω (‖z‖ / r) * v (angle2Pi z))
        = (r ^ k * ω (‖z‖ / r)) * v (angle2Pi z) := by ring
      _ ≤ (C * ω ‖z‖) * v (angle2Pi z) := mul_le_mul_of_nonneg_right hω_le hv_nn
      _ = C * (ω ‖z‖ * v (angle2Pi z)) := by ring
  exact ⟨hw_int, hw_cond⟩

/-- For $2 \le p < \infty$ and a nonnegative radial-angular weight
$w(s e^{i\theta}) = \omega(s) v(\theta)$ on $\mathbb{D}$ satisfying
$\int_0^1 s\omega(s)\,ds < \infty$, $\int_0^{2\pi} v(\theta)\,d\theta < \infty$, and the radial
disk weight condition, the dilatations $f_r$ converge to $f$ in $\mathcal{B}^p_{q,w}$ as
$r \to 1^-$. -/
theorem theorem_4_2_radial_angular_dilatation_besovDisk {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {ω v : ℝ → ℝ}
    (hω_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ω s)
    (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 1) volume)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume)
    (hω_cond : SatisfiesRadialDiskCond ω)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw : ∀ z ∈ unitDisk, z ≠ 0 → w z = ω ‖z‖ * v (angle2Pi z))
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) :
    Tendsto (fun r => polyBesovDiskNorm p w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨hw_int, hw_cond⟩ :=
    radial_angular_disk_weight_props hω_nonneg hv_nonneg hω_int hv_int hω_cond hw
  exact tendsto_polyBesovDiskNorm_dilatation_of_punctured hp hw_nonneg hw_int hw_cond hf

/-- For $2 \le p < \infty$ and a nonnegative radial-angular weight
$w(s e^{i\theta}) = \omega(s) v(\theta)$ on $\mathbb{D}$ satisfying
$\int_0^1 s\omega(s)\,ds < \infty$, $\int_0^{2\pi} v(\theta)\,d\theta < \infty$, and the radial
disk weight condition, the $q$-analytic polynomials are dense in $\mathcal{B}^p_{q,w}$. -/
theorem theorem_4_2_radial_angular_poly_dense_besovDisk {p : ℝ} (hp : 2 ≤ p) {q : ℕ}
    {ω v : ℝ → ℝ}
    (hω_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ω s)
    (hv_nonneg : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ v θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 1) volume)
    (hv_int : IntegrableOn v (Set.Ico 0 (2 * Real.pi)) volume)
    (hω_cond : SatisfiesRadialDiskCond ω)
    {w : ℂ → ℝ} (hw_nonneg : ∀ z ∈ unitDisk, 0 ≤ w z)
    (hw : ∀ z ∈ unitDisk, z ≠ 0 → w z = ω ‖z‖ * v (angle2Pi z))
    {f : ℂ → ℂ} (hf : MemPolyBesovDisk p q w f) :
    ∀ ε > 0, ∃ P : ℂ → ℂ, IsPolyanalyticPoly q P ∧ MemPolyBesovDisk p q w P ∧
      polyBesovDiskNorm p w (P - f) < ε := by
  obtain ⟨hw_int, hw_cond⟩ :=
    radial_angular_disk_weight_props hω_nonneg hv_nonneg hω_int hv_int hω_cond hw
  intro ε hε
  exact polyanalytic_poly_dense_besovDisk_of_punctured hp hw_nonneg hw_int hw_cond hf hε

/-! ### Theorem 4.3: Angular weights in $\mathcal{D}^p_{q,w}(\mathbb{C}^+)$ -/

/-- For $0 < p < \infty$, $\alpha, \beta \ge 0$, and a nonnegative angular weight
$w(z) = v(\arg z)$ on $\mathbb{C}^+$ with $\int_0^\pi v(\theta)\,d\theta < \infty$, the
dilatations $f_r$ converge to $f$ in $\mathcal{D}^p_{q,w}(\mathbb{C}^+)$ as $r \to 1^-$. -/
theorem theorem_4_3_angular_dilatation_dirichletUHP {p α β : ℝ} {q : ℕ}
    (hp : 0 < p) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {v : ℝ → ℝ} (hv_nonneg : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 ≤ v θ)
    (hv_int : IntegrableOn v (Set.Ioo 0 Real.pi) volume)
    {w : ℂ → ℝ} (hw : ∀ z ∈ upperHalfPlane, w z = v (Complex.arg z))
    {f : ℂ → ℂ} (hf : MemPolyDirichletUHP p α β q w f) :
    Tendsto (fun r => polyDirichletUHPNorm p α β w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  have hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z := fun z hz => by
    rw [hw z hz]
    exact hv_nonneg _ (arg_mem_Ioo_of_mem_upperHalfPlane hz)
  have hw_cond : SatisfiesUHPWeightCond w := by
    rw [satisfiesUHPWeightCond_iff]
    refine ⟨1, 0, 1 / 2, one_pos, by norm_num, by norm_num, fun r hr0 _ z hz => ?_⟩
    have hr_pos : 0 < r := by linarith
    have hzr : z / (r : ℂ) ∈ upperHalfPlane := div_real_mem_upperHalfPlane hz hr_pos
    simp only [pow_zero, one_mul, hw _ hzr, hw _ hz, arg_div_real hr_pos, le_refl]
  have hw_locInt : LocallyIntegrableOn w upperHalfPlane volume := by
    rw [locallyIntegrableOn_iff isOpen_upperHalfPlane.isLocallyClosed]
    intro K hK_sub hK_compact
    obtain ⟨R₀, hR₀⟩ := hK_compact.isBounded.subset_ball (0 : ℂ)
    set R : ℝ := max R₀ 1
    have hK_ball : K ⊆ upperHalfPlane ∩ Metric.ball 0 R := fun z hz =>
      ⟨hK_sub hz, Metric.ball_subset_ball (le_max_left _ _) (hR₀ hz)⟩
    have hω_int : IntegrableOn (fun s : ℝ => s * 1) (Set.Ioo 0 R) volume := by
      have hcont : Continuous (fun s : ℝ => s * (1 : ℝ)) := continuous_id.mul continuous_const
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hball := integrableOn_radial_angular_uhp_ball (ω := fun _ => 1)
      (fun _ _ => zero_le_one) hv_nonneg hω_int hv_int
    refine (hball.mono_set hK_ball).congr_fun (fun z hz => ?_) hK_compact.measurableSet
    simpa only [one_mul] using (hw z (hK_sub hz)).symm
  exact theorem_3_1_dilatation_dirichletUHP hp hα hβ hw_nonneg hw_locInt hw_cond hf

/-! ### Theorem 4.4: Radial-angular weights in $\mathcal{B}^p_{q,w}(\mathbb{C}^+)$ -/

/-- For $2 \le p < \infty$, $\alpha, \beta \ge 0$, and a nonnegative radial-angular weight
$w(s e^{i\theta}) = \omega(s) v(\theta)$ on $\mathbb{C}^+$ satisfying
$\int_0^1 s\omega(s)\,ds < \infty$, $\int_0^\pi v(\theta)\,d\theta < \infty$, and the radial
upper half-plane weight condition, the dilatations $f_r$ converge to $f$ in
$\mathcal{B}^p_{q,w}(\mathbb{C}^+)$ as $r \to 1^-$. -/
theorem theorem_4_4_radial_angular_dilatation_besovUHP {p α β : ℝ} {q : ℕ}
    (hp : 2 ≤ p) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {ω v : ℝ → ℝ}
    (hω_nonneg : ∀ s : ℝ, 0 < s → 0 ≤ ω s)
    (hω_meas : AEStronglyMeasurable ω (volume.restrict (Set.Ioi 0)))
    (hv_nonneg : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 ≤ v θ)
    (hω_int : IntegrableOn (fun s => s * ω s) (Set.Ioo 0 1) volume)
    (hv_int : IntegrableOn v (Set.Ioo 0 Real.pi) volume)
    (hω_cond : SatisfiesRadialUHPCond ω)
    {w : ℂ → ℝ} (hw : ∀ z ∈ upperHalfPlane, w z = ω ‖z‖ * v (Complex.arg z))
    {f : ℂ → ℂ} (hf : MemPolyBesovUHP p α β q w f) :
    Tendsto (fun r => polyBesovUHPNorm p α β w (dilatation r f - f)) (𝓝[<] 1) (𝓝 0) := by
  have hw_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ w z := fun z hz => by
    rw [hw z hz]
    have hnorm_pos : 0 < ‖z‖ := by
      have him : 0 < z.im := mem_upperHalfPlane_iff.mp hz
      exact norm_pos_iff.mpr fun h0 => by simp [h0] at him
    exact mul_nonneg (hω_nonneg ‖z‖ hnorm_pos)
      (hv_nonneg _ (arg_mem_Ioo_of_mem_upperHalfPlane hz))
  have hw_locInt : LocallyIntegrableOn w upperHalfPlane volume := by
    have hprod := locallyIntegrableOn_radial_angular_uhp_of_cond hω_nonneg hω_meas hv_nonneg
      hω_int hv_int hω_cond
    rw [locallyIntegrableOn_iff isOpen_upperHalfPlane.isLocallyClosed] at hprod ⊢
    intro K hK_sub hK_compact
    exact (hprod K hK_sub hK_compact).congr_fun
      (fun z hz => (hw z (hK_sub hz)).symm) hK_compact.measurableSet
  have hw_cond : SatisfiesUHPWeightCond w := by
    obtain ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, hcond⟩ := satisfiesRadialUHPCond_iff.mp hω_cond
    rw [satisfiesUHPWeightCond_iff]
    refine ⟨C, k, r₀, hC, hr₀_pos, hr₀_lt1, fun r hr0 hr1 z hz => ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr0
    have hnorm_pos : 0 < ‖z‖ := by
      have him : 0 < z.im := mem_upperHalfPlane_iff.mp hz
      exact norm_pos_iff.mpr fun h0 => by simp [h0] at him
    have hzr : z / (r : ℂ) ∈ upperHalfPlane := div_real_mem_upperHalfPlane hz hr_pos
    have hnorm_div : ‖z / (r : ℂ)‖ = ‖z‖ / r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    rw [hw _ hzr, hw _ hz, hnorm_div, arg_div_real hr_pos]
    have hv_nn : 0 ≤ v (Complex.arg z) := hv_nonneg _ (arg_mem_Ioo_of_mem_upperHalfPlane hz)
    have hω_le := hcond r hr0 hr1 ‖z‖ hnorm_pos
    calc r ^ k * (ω (‖z‖ / r) * v (Complex.arg z))
        = (r ^ k * ω (‖z‖ / r)) * v (Complex.arg z) := by ring
      _ ≤ (C * ω ‖z‖) * v (Complex.arg z) := mul_le_mul_of_nonneg_right hω_le hv_nn
      _ = C * (ω ‖z‖ * v (Complex.arg z)) := by ring
  exact theorem_3_3_dilatation_besovUHP hp hα hβ hw_nonneg hw_locInt hw_cond hf

/-! ### Section 4 example and genuine non-vacuity witnesses -/

/-- The angular weight $v(\theta) = (4\pi^2 - \theta^2)^\alpha$ ($\alpha > 0$) is nonnegative and
integrable on $[0, 2\pi)$. -/
theorem example_4_0_angular_weight_disk {α : ℝ} (hα : 0 < α) :
    (∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ (4 * Real.pi ^ 2 - θ ^ 2) ^ α) ∧
      IntegrableOn (fun θ : ℝ => (4 * Real.pi ^ 2 - θ ^ 2) ^ α)
        (Set.Ico 0 (2 * Real.pi)) volume := by
  refine ⟨fun θ hθ => Real.rpow_nonneg (by nlinarith [hθ.1, hθ.2, Real.pi_pos]) α, ?_⟩
  have hcont : Continuous (fun θ : ℝ => (4 * Real.pi ^ 2 - θ ^ 2) ^ α) :=
    (continuous_const.sub (continuous_id.pow 2)).rpow_const fun _ => Or.inr hα.le
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self

/-- Gaussian integrability on $\mathbb{C}$: $z \mapsto e^{-c |z|^2}$ is integrable for $c > 0$. -/
private theorem integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2)) volume := by
  have h1d : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc
  have hprod :
      Integrable (fun p : ℝ × ℝ => Real.exp (-c * p.1 ^ 2) * Real.exp (-c * p.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact h1d.mul_prod h1d
  have hcomp :
      Integrable
        (fun z : ℂ =>
          Real.exp (-c * (Complex.equivRealProd z).1 ^ 2) *
            Real.exp (-c * (Complex.equivRealProd z).2 ^ 2))
        volume :=
    Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding |>.mpr hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← Real.exp_add]
  congr 1
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [Complex.equivRealProd_apply, hsq]
  ring

/-- Genuine non-vacuity witness on the unit disk: $f(z) = \bar{z} z$ is $2$-analytic and
non-holomorphic on $\mathbb{D}$, and belongs to both $\mathcal{D}^2_{2,w}$ and
$\mathcal{B}^2_{2,w}$ for the non-radial angular weight $w(z) = 4\pi^2 - \arg_{[0,2\pi)}(z)^2$,
which is integrable on $\mathbb{D}$ and satisfies the unit-disk weight condition. -/
theorem nonvacuity_disk_polyanalytic :
    let f : ℂ → ℂ := fun z => starRingEnd ℂ z * z
    let w : ℂ → ℝ := fun z => 4 * Real.pi ^ 2 - angle2Pi z ^ 2
    IsPolyanalyticOn 2 f unitDisk ∧ ¬ DifferentiableOn ℂ f unitDisk ∧
      MemPolyDirichletDisk 2 2 w f ∧ MemPolyBesovDisk 2 2 w f ∧
      SatisfiesDiskWeightCond w ∧ IntegrableOn w unitDisk volume := by
  intro f w
  have hf_poly : IsPolyanalyticPoly 2 f := by
    rw [isPolyanalyticPoly_iff]
    refine ⟨fun k => if k.val = 1 then Polynomial.X else 0, fun z => ?_⟩
    simp [f, Fin.sum_univ_two]
  have hf_an : IsPolyanalyticOn 2 f unitDisk := hf_poly.isPolyanalyticOn isOpen_unitDisk
  have hf_not_holo : ¬ DifferentiableOn ℂ f unitDisk := by
    intro hdiff
    have hz₀ : (1 / 2 : ℂ) ∈ unitDisk := by
      rw [mem_unitDisk_iff]
      norm_num
    have hdiffAt : DifferentiableAt ℂ f (1 / 2 : ℂ) :=
      (hdiff _ hz₀).differentiableAt (isOpen_unitDisk.mem_nhds hz₀)
    have h0 : delBar f (1 / 2 : ℂ) = 0 := delBar_of_differentiableAt hdiffAt
    have h1 : delBar f (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      have hfn : f = fun z : ℂ => (starRingEnd ℂ z) ^ 1 * z := by
        ext z; simp [f]
      rw [hfn, delBar_conj_pow_mul (m := 1) (g := fun w : ℂ => w) differentiableAt_id]
      simp
    rw [h1] at h0
    norm_num at h0
  obtain ⟨hv_nn1, hv_int1⟩ := example_4_0_angular_weight_disk (α := 1) one_pos
  have hv_nn : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), 0 ≤ 4 * Real.pi ^ 2 - θ ^ 2 := fun θ hθ => by
    simpa [Real.rpow_one] using hv_nn1 θ hθ
  have hv_int : IntegrableOn (fun θ : ℝ => 4 * Real.pi ^ 2 - θ ^ 2)
      (Set.Ico 0 (2 * Real.pi)) volume := by
    simpa [Real.rpow_one] using hv_int1
  obtain ⟨hw_nonneg, hw_int, hw_cond⟩ :=
    angular_disk_weight_props hv_nn hv_int (w := w) (fun _ _ => rfl)
  have hf_dir : MemPolyDirichletDisk 2 2 w f :=
    memPolyDirichletDisk_of_isPolyanalyticPoly two_pos hw_nonneg hw_int hf_poly
  have hf_besov : MemPolyBesovDisk 2 2 w f :=
    (memPolyBesovDisk_two_iff 2 w f).mpr hf_dir
  exact ⟨hf_an, hf_not_holo, hf_dir, hf_besov, hw_cond, hw_int⟩

/-- Genuine non-vacuity witness on the upper half-plane: $f(z) = \bar{z}$ is $2$-analytic and
non-holomorphic on $\mathbb{C}^+$, and belongs to $\mathcal{D}^2_{2,w}(\mathbb{C}^+)$,
$\mathcal{B}^2_{2,w}(\mathbb{C}^+)$, and $\mathcal{A}^2_{2,w}(\mathbb{C}^+)$ for $\alpha = 0$,
$\beta = 1$, and the non-radial weight $w(z) = e^{-|\mathrm{Re}(z)|}$, which is locally integrable
on $\mathbb{C}^+$ and satisfies the upper half-plane weight condition. -/
theorem nonvacuity_uhp_polyanalytic :
    let f : ℂ → ℂ := fun z => starRingEnd ℂ z
    let w : ℂ → ℝ := fun z => Real.exp (-|z.re|)
    IsPolyanalyticOn 2 f upperHalfPlane ∧ ¬ DifferentiableOn ℂ f upperHalfPlane ∧
      MemPolyDirichletUHP 2 0 1 2 w f ∧ MemPolyBesovUHP 2 0 1 2 w f ∧
      MemPolyBergmanUHP 2 0 1 2 w f ∧ SatisfiesUHPWeightCond w ∧
      LocallyIntegrableOn w upperHalfPlane volume := by
  intro f w
  have hf_poly : IsPolyanalyticPoly 2 f := by
    rw [isPolyanalyticPoly_iff]
    refine ⟨fun k => if k.val = 1 then 1 else 0, fun z => ?_⟩
    simp [f, Fin.sum_univ_two]
  have hf_an : IsPolyanalyticOn 2 f upperHalfPlane :=
    hf_poly.isPolyanalyticOn isOpen_upperHalfPlane
  have hf_not_holo : ¬ DifferentiableOn ℂ f upperHalfPlane := by
    intro hdiff
    have hI : Complex.I ∈ upperHalfPlane := by simp [mem_upperHalfPlane_iff]
    have hdiffAt : DifferentiableAt ℂ f Complex.I :=
      (hdiff _ hI).differentiableAt (isOpen_upperHalfPlane.mem_nhds hI)
    have h0 : delBar f Complex.I = 0 := delBar_of_differentiableAt hdiffAt
    have h1 : delBar f Complex.I = 1 := delBar_conj Complex.I
    rw [h1] at h0
    exact one_ne_zero h0
  have hw_eq : w = fun z : ℂ => Real.exp (-(1 : ℝ) * |z.re| ^ (1 : ℕ)) := by
    ext z; simp [w]
  have hw_cond : SatisfiesUHPWeightCond w := by
    rw [hw_eq]
    exact example_3_4_b_uhp_cond one_pos le_rfl
  have hw_locInt : LocallyIntegrableOn w upperHalfPlane volume := by
    rw [hw_eq]
    exact example_3_4_b_locallyIntegrableOn_uhp 1 1
  have hw_le1 : ∀ z : ℂ, w z ≤ 1 := fun z =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hw_nn : ∀ z : ℂ, 0 ≤ w z := fun z => Real.exp_nonneg _
  have hgauss1 :
      IntegrableOn (fun z : ℂ => Real.exp (-(1 : ℝ) * ‖z‖ ^ 2)) upperHalfPlane volume :=
    (integrable_exp_neg_mul_norm_sq one_pos).integrableOn
  have hgaussHalf :
      IntegrableOn (fun z : ℂ => Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) upperHalfPlane volume :=
    (integrable_exp_neg_mul_norm_sq (by norm_num)).integrableOn
  have hf_dir : MemPolyDirichletUHP 2 0 1 2 w f := by
    rw [memPolyDirichletUHP_iff]
    refine ⟨hf_an, ?_⟩
    have hcont :
        Continuous (fun z : ℂ =>
          (‖delZ f z‖ ^ (2 : ℝ) + ‖delBar f z‖ ^ (2 : ℝ)) * w z * uhpFactor 0 1 z) := by
      have hEq :
          (fun z : ℂ =>
            (‖delZ f z‖ ^ (2 : ℝ) + ‖delBar f z‖ ^ (2 : ℝ)) * w z * uhpFactor 0 1 z) =
            fun z : ℂ => Real.exp (-|z.re|) * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) := by
        ext z
        simp only [f, w, delZ_conj, delBar_conj, norm_zero, norm_one, uhpFactor_def,
          Real.rpow_zero, one_mul, Real.zero_rpow two_ne_zero, Real.one_rpow, zero_add]
      rw [hEq]
      exact (Real.continuous_exp.comp (Complex.continuous_re.abs.neg)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
    refine hgauss1.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with z
    have hEq :
        (‖delZ f z‖ ^ (2 : ℝ) + ‖delBar f z‖ ^ (2 : ℝ)) * w z * uhpFactor 0 1 z =
          w z * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) := by
      simp only [f, delZ_conj, delBar_conj, norm_zero, norm_one, uhpFactor_def,
        Real.rpow_zero, one_mul, Real.zero_rpow two_ne_zero, Real.one_rpow, zero_add]
    rw [hEq, Real.norm_of_nonneg (mul_nonneg (hw_nn z) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (hw_le1 z)
  have hf_besov : MemPolyBesovUHP 2 0 1 2 w f :=
    (memPolyBesovUHP_two_iff 0 1 2 w f).mpr hf_dir
  have hf_berg : MemPolyBergmanUHP 2 0 1 2 w f := by
    rw [memPolyBergmanUHP_iff]
    refine ⟨hf_an, ?_⟩
    have hcont :
        Continuous (fun z : ℂ => ‖f z‖ ^ (2 : ℝ) * w z * uhpFactor 0 1 z) := by
      have hEq :
          (fun z : ℂ => ‖f z‖ ^ (2 : ℝ) * w z * uhpFactor 0 1 z) =
            fun z : ℂ => ‖z‖ ^ 2 * Real.exp (-|z.re|) * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) := by
        ext z
        simp only [f, w, Complex.norm_conj, uhpFactor_def, Real.rpow_zero, one_mul,
          Real.rpow_two]
      rw [hEq]
      exact ((continuous_norm.pow 2).mul
        (Real.continuous_exp.comp (Complex.continuous_re.abs.neg))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
    refine (hgaussHalf.const_mul (2 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with z
    have hEq :
        ‖f z‖ ^ (2 : ℝ) * w z * uhpFactor 0 1 z =
          ‖z‖ ^ 2 * w z * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) := by
      simp only [f, Complex.norm_conj, uhpFactor_def, Real.rpow_zero, one_mul, Real.rpow_two]
    rw [hEq, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nn z))
      (Real.exp_nonneg _))]
    have hexp_bound : ‖z‖ ^ 2 * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) ≤
        2 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
      have hlin : ‖z‖ ^ 2 / 2 ≤ Real.exp (‖z‖ ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (‖z‖ ^ 2 / 2)]
      have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-(1 : ℝ) * ‖z‖ ^ 2))
      have hexp_eq :
          Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) =
            Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_eq] at hmul
      linarith
    calc ‖z‖ ^ 2 * w z * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2)
        = w z * (‖z‖ ^ 2 * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2)) := by ring
      _ ≤ 1 * (‖z‖ ^ 2 * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (hw_le1 z) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      _ = ‖z‖ ^ 2 * Real.exp (-(1 : ℝ) * ‖z‖ ^ 2) := one_mul _
      _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := hexp_bound
  exact ⟨hf_an, hf_not_holo, hf_dir, hf_besov, hf_berg, hw_cond, hw_locInt⟩

end Papers.arxiv_2303_08688
