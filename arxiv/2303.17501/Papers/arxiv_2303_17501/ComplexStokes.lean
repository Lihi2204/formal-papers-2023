module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Brown, "An estimate arising in
   scattering theory", arXiv:2303.17501, https://arxiv.org/abs/2303.17501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.Geometry.MeasureTheory.EssentialBoundary
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
public import TauCeti.Analysis.Complex.Euclidean.Plane
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Complex Stokes Theorem and Conjugate Cauchy Transform on Planar Lipschitz Domains

This module formalizes the planar Lipschitz domain boundary geometry, the complex Stokes theorem,
the oscillatory integration-by-parts formula, and the smoothness, fundamental-solution Wirtinger
derivative, and supercritical $L^4$ bounds of the inner conjugate Cauchy transform in Lean with
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_17501.domainOuterNormal`,
  `Papers.arxiv_2303_17501.boundaryIntegralDBar`: measure-theoretic Borel outer unit normal and
  complex boundary integral $\int_{\partial\Omega} G(\zeta)\,d\bar\zeta$.
* `Papers.arxiv_2303_17501.complex_stokes_isLipschitzDomain`,
  `Papers.arxiv_2303_17501.complex_stokes_oscillatory_ibp`: complex Stokes theorem and
  oscillatory integration-by-parts identity on bounded planar Lipschitz domains.
* `Papers.arxiv_2303_17501.scatteringPhase`, `Papers.arxiv_2303_17501.abOperator`,
  `Papers.arxiv_2303_17501.innerConjCauchy`: scattering phase, planar integral operator $AB$,
  and inner conjugate Cauchy integral.
* `Papers.arxiv_2303_17501.wirtingerDeriv_integral_div_conj_sub`,
  `Papers.arxiv_2303_17501.wirtingerDeriv_innerConjCauchy_of_tsupport_subset`,
  `Papers.arxiv_2303_17501.norm_innerConjCauchy_le_of_memLp_four`: Wirtinger $\partial_\zeta$
  derivative and uniform $L^4$ bound for the conjugate Cauchy integral.

## Source correspondence

* `main.tex` (`arXiv:2303.17501`):
  * Operator definition (`ABu`): `abOperator`, `neg_eight_I_pi_sq_mul_abOperator_eq`.
  * Oscillatory Stokes formula: `complex_stokes_isLipschitzDomain`,
    `complex_stokes_oscillatory_ibp`.
  * Conjugate Cauchy fundamental solution: `wirtingerDeriv_integral_div_conj_sub`,
    `wirtingerDeriv_innerConjCauchy_of_tsupport_subset`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

/-- Compatibility alias for `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
abbrev HasLocallyFinitePerimeterOn :=
  @PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn

end TauCeti

namespace Papers.arxiv_2303_17501

/-! ### 1. Planar Lipschitz Domain Geometry, Frontier Nullity, and Complex Stokes Theorem -/

private lemma exists_isLipschitzDomainWith_image_equivRealProdL2 {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) :
    ∃ L : ℝ≥0, (Complex.equivRealProdL2 '' Ω).IsLipschitzDomainWith L ∧
      Bornology.IsBounded (Complex.equivRealProdL2 '' Ω) := by
  let g := Complex.equivRealProdL2.toAffineIsometryEquiv
  have himg_lip : (g '' Ω).IsLipschitzDomain ℝ := hΩ_lip.image g
  have himg_bdd : Bornology.IsBounded (g '' Ω) :=
    g.isometry.lipschitzWith.isBounded_image hΩ_bdd
  have hc : IsCompact (frontier (g '' Ω)) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (himg_bdd.closure.subset frontier_subset_closure)
  obtain ⟨L, hL⟩ := himg_lip.exists_isLipschitzDomainWith hc
  exact ⟨L, hL, himg_bdd⟩

/-- Every bounded Lipschitz domain in `ℂ` has finite one-dimensional Euclidean Hausdorff
frontier measure. -/
theorem euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomain_complex {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) :
    (μHE[1] : Measure ℂ) (frontier Ω) < ⊤ := by
  obtain ⟨L, hL, hbdd⟩ := exists_isLipschitzDomainWith_image_equivRealProdL2 hΩ_bdd hΩ_lip
  have hlt := hL.euclideanHausdorffMeasure_frontier_lt_top hbdd
  have hdim : finrank ℝ (WithLp 2 (ℝ × ℝ)) - 1 = 1 := by
    rw [← Complex.equivRealProdL2.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  rw [hdim] at hlt
  have hfr : Complex.equivRealProdL2 '' frontier Ω = frontier (Complex.equivRealProdL2 '' Ω) :=
    Complex.equivRealProdL2.toHomeomorph.image_frontier Ω
  rwa [← hfr, Complex.equivRealProdL2.isometry.euclideanHausdorffMeasure_image] at hlt

/-- Every bounded Lipschitz domain in `ℂ` has Lebesgue-null topological frontier. -/
theorem volume_frontier_eq_zero_of_isLipschitzDomain {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) :
    volume (frontier Ω) = 0 := by
  have hlt1 : (μHE[1] : Measure ℂ) (frontier Ω) < ⊤ :=
    euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomain_complex hΩ_bdd hΩ_lip
  have hlt_h : μH[(1 : ℝ)] (frontier Ω) < ⊤ := by
    simpa using (Measure.euclideanHausdorffMeasure_lt_top_iff (d := 1) (s := frontier Ω)).mp hlt1
  have h0_h : μH[(2 : ℝ)] (frontier Ω) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2)
      (frontier Ω)).resolve_right hlt_h.ne
  have h0_e : (μHE[2] : Measure ℂ) (frontier Ω) = 0 :=
    (Measure.euclideanHausdorffMeasure_eq_zero_iff (d := 2) (s := frontier Ω)).mpr
      (by simpa using h0_h)
  have hvol : (μHE[finrank ℝ ℂ] : Measure ℂ) = volume :=
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [Complex.finrank_real_complex] at hvol
  rwa [← hvol]

/-- Every bounded Lipschitz domain in `ℂ` has locally finite De Giorgi perimeter on `ℂ`. -/
theorem hasLocallyFinitePerimeterOn_of_isLipschitzDomain_complex {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) :
    TauCeti.HasLocallyFinitePerimeterOn volume (⊤ : Opens ℂ) Ω := by
  obtain ⟨L, hL, hbdd⟩ := exists_isLipschitzDomainWith_image_equivRealProdL2 hΩ_bdd hΩ_lip
  have hper_img := hL.perimeter_lt_top hbdd
  have hper_eq : TauCeti.perimeter volume (⊤ : Opens ℂ) Ω =
      TauCeti.perimeter volume (⊤ : Opens (WithLp 2 (ℝ × ℝ))) (Complex.equivRealProdL2 '' Ω) :=
    (Complex.equivRealProdL2.perimeter_image Complex.equivRealProdL2.measurePreserving
      (mapsTo_univ _ _) (mapsTo_univ _ _)).symm
  refine PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    hΩ_lip.isOpen.measurableSet.nullMeasurableSet ?_
  rw [hper_eq]
  exact hper_img.ne

private lemma abs_fst_and_snd_lt_of_norm_sub_lt {w : WithLp 2 (ℝ × ℝ)} {t ρ : ℝ} (hρ : 0 < ρ)
    (hw : ‖w - WithLp.toLp 2 (t, (0 : ℝ))‖ < ρ) :
    |w.fst - t| < ρ ∧ |w.snd| < ρ := by
  have hsq : (w.fst - t) ^ 2 + w.snd ^ 2 < ρ ^ 2 := by
    have h1 := (sq_lt_sq₀ (norm_nonneg _) hρ.le).mpr hw
    rw [WithLp.prod_norm_sq_eq_of_L2] at h1
    change ‖w.fst - t‖ ^ 2 + ‖w.snd - (0 : ℝ)‖ ^ 2 < ρ ^ 2 at h1
    rwa [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  refine ⟨?_, ?_⟩
  · rw [← sq_lt_sq₀ (abs_nonneg _) hρ.le, sq_abs]; nlinarith [sq_nonneg w.snd]
  · rw [← sq_lt_sq₀ (abs_nonneg _) hρ.le, sq_abs]; nlinarith [sq_nonneg (w.fst - t)]

private lemma lower_volume_cone_of_lipschitzChart {Ω : Set ℂ} {x : ℂ}
    {e : ℂ ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ)} {γ : ℝ → ℝ} {K : ℝ≥0} {h r₀ : ℝ}
    (hc : Ω.IsLipschitzChart e γ K h r₀) (hex : e x = 0) (hx : x ∈ frontier Ω) :
    (∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ finrank ℝ ℂ) ≤
      ENNReal.ofReal ((2 * (K : ℝ) + 2) ^ 2 * 4 / Real.pi) * volume (Ω ∩ ball x r)) ∧
    (∀ᶠ r in 𝓝[>] 0, ENNReal.ofReal (r ^ finrank ℝ ℂ) ≤
      ENNReal.ofReal ((2 * (K : ℝ) + 2) ^ 2 * 4 / Real.pi) * volume (Ωᶜ ∩ ball x r)) := by
  have hγ0 : γ 0 = 0 := by
    have heq := hc.fst_apply_eq_of_mem_frontier hx
      (hex ▸ TauCeti.zero_mem_normalCylinder hc.height_pos hc.radius_pos)
    simpa [hex] using heq.symm
  set M : ℝ := 2 * (K : ℝ) + 2
  have hM_pos : 0 < M := by positivity
  have hK_nn : (0 : ℝ) ≤ K := K.coe_nonneg
  let δ₀ : ℝ := min h r₀
  have hδ₀_pos : 0 < δ₀ := lt_min hc.height_pos hc.radius_pos
  have he_mp : MeasurePreserving e.symm volume volume := by
    have hfun : (e.symm : WithLp 2 (ℝ × ℝ) → ℂ) =
        (· + e.symm 0) ∘ e.symm.linearIsometryEquiv := funext fun z ↦ by
      simpa [vadd_eq_add] using e.symm.map_vadd 0 z
    rw [hfun]
    exact (measurePreserving_add_right volume (e.symm 0)).comp
      e.symm.linearIsometryEquiv.measurePreserving
  have hcone : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Real.pi * (r / (2 * M)) ^ 2) ≤ volume (Ω ∩ ball x r) ∧
      ENNReal.ofReal (Real.pi * (r / (2 * M)) ^ 2) ≤ volume (Ωᶜ ∩ ball x r) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with r hr
    have hr_pos : 0 < r := hr.1
    have hr_h : r < h := hr.2.trans_le (min_le_left _ _)
    have hr_r₀ : r < r₀ := hr.2.trans_le (min_le_right _ _)
    set ρ : ℝ := r / (2 * M)
    have hρ_pos : 0 < ρ := div_pos hr_pos (by positivity)
    have hρ_lt_qtr : ρ ≤ r / 4 :=
      div_le_div_of_nonneg_left hr_pos.le (by positivity) (by dsimp [M]; linarith)
    have hKρ : (K : ℝ) * ρ < r / 4 := by
      dsimp only [ρ, M]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hr_pos, hK_nn]
    set c_up : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (r / 2, (0 : ℝ))
    set c_dn : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-(r / 2), (0 : ℝ))
    have hsub_up : e.symm '' ball c_up ρ ⊆ Ω ∩ ball x r := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball, dist_eq_norm] at hw
      obtain ⟨hfst_abs, hsnd_abs⟩ := abs_fst_and_snd_lt_of_norm_sub_lt hρ_pos hw
      have hw_fst_gt : r / 4 < w.fst := by rw [abs_lt] at hfst_abs; linarith
      have hw_fst_lt : w.fst < 3 * r / 4 := by rw [abs_lt] at hfst_abs; linarith
      have hw_cyl : w ∈ TauCeti.normalCylinder h r₀ := by
        rw [TauCeti.mem_normalCylinder, Real.norm_eq_abs]
        exact ⟨by linarith, by linarith, hsnd_abs.trans_le (hρ_lt_qtr.trans (by linarith))⟩
      have hγw : |γ w.snd| ≤ (K : ℝ) * ρ := by
        have hl := hc.lipschitzWith.dist_le_mul w.snd 0
        rw [hγ0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left hsnd_abs.le hK_nn)
      have hmemΩ : e.symm w ∈ Ω := by
        rw [hc.mem_iff (by simpa using hw_cyl), e.apply_symm_apply]
        linarith [(abs_le.mp hγw).2]
      have hmemB : e.symm w ∈ ball x r := by
        rw [mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply, hex, dist_zero_right,
          ← sq_lt_sq₀ (norm_nonneg _) hr_pos.le, WithLp.prod_norm_sq_eq_of_L2]
        change ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 < r ^ 2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have h1 : w.fst ^ 2 < (3 * r / 4) ^ 2 := sq_lt_sq' (by linarith) hw_fst_lt
        have hs' : |w.snd| < r / 4 := hsnd_abs.trans_le hρ_lt_qtr
        have h2 : w.snd ^ 2 < (r / 4) ^ 2 := by
          rw [← sq_abs w.snd]; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).2 hs'
        nlinarith
      exact ⟨hmemΩ, hmemB⟩
    have hsub_dn : e.symm '' ball c_dn ρ ⊆ Ωᶜ ∩ ball x r := by
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_ball, dist_eq_norm] at hw
      obtain ⟨hfst_abs, hsnd_abs⟩ := abs_fst_and_snd_lt_of_norm_sub_lt hρ_pos hw
      rw [sub_neg_eq_add] at hfst_abs
      have hw_fst_lt : w.fst < -(r / 4) := by rw [abs_lt] at hfst_abs; linarith
      have hw_fst_gt : -(3 * r / 4) < w.fst := by rw [abs_lt] at hfst_abs; linarith
      have hw_cyl : w ∈ TauCeti.normalCylinder h r₀ := by
        rw [TauCeti.mem_normalCylinder, Real.norm_eq_abs]
        exact ⟨by linarith, by linarith, hsnd_abs.trans_le (hρ_lt_qtr.trans (by linarith))⟩
      have hγw : |γ w.snd| ≤ (K : ℝ) * ρ := by
        have hl := hc.lipschitzWith.dist_le_mul w.snd 0
        rw [hγ0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left hsnd_abs.le hK_nn)
      have hmemΩc : e.symm w ∈ Ωᶜ := by
        intro hmemΩ
        rw [hc.mem_iff (by simpa using hw_cyl), e.apply_symm_apply] at hmemΩ
        linarith [(abs_le.mp hγw).1]
      have hmemB : e.symm w ∈ ball x r := by
        rw [mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply, hex, dist_zero_right,
          ← sq_lt_sq₀ (norm_nonneg _) hr_pos.le, WithLp.prod_norm_sq_eq_of_L2]
        change ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 < r ^ 2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have h1 : w.fst ^ 2 < (3 * r / 4) ^ 2 := sq_lt_sq' hw_fst_gt (by linarith)
        have hs' : |w.snd| < r / 4 := hsnd_abs.trans_le hρ_lt_qtr
        have h2 : w.snd ^ 2 < (r / 4) ^ 2 := by
          rw [← sq_abs w.snd]; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).2 hs'
        nlinarith
      exact ⟨hmemΩc, hmemB⟩
    have hvol_ball (c : WithLp 2 (ℝ × ℝ)) :
        volume (e.symm '' ball c ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
      have hemb := e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      have hmeas_img : MeasurableSet (e.symm '' ball c ρ) := by
        change MeasurableSet (e.symm.toHomeomorph.toMeasurableEquiv '' ball c ρ)
        exact hemb.measurableSet_image.mpr measurableSet_ball
      have hmp_img : volume (e.symm '' ball c ρ) = volume (ball c ρ) := by
        rw [← he_mp.measure_preimage hmeas_img.nullMeasurableSet,
          preimage_image_eq _ e.symm.injective]
      have hvolC : volume (ball c ρ) = volume (ball (0 : ℂ) ρ) := by
        rw [Measure.addHaar_ball_center,
          ← Complex.equivRealProdL2.measurePreserving.measure_preimage
            measurableSet_ball.nullMeasurableSet]
        congr 1; ext z
        simp only [mem_preimage, mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      rw [hmp_img, hvolC, Complex.volume_ball, ← ENNReal.ofReal_pow hρ_pos.le,
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le 2), mul_comm]
    exact ⟨(hvol_ball c_up).symm.trans_le (measure_mono hsub_up),
      (hvol_ball c_dn).symm.trans_le (measure_mono hsub_dn)⟩
  have halg (r : ℝ) (hr : 0 < r) (s : Set ℂ)
      (hle : ENNReal.ofReal (Real.pi * (r / (2 * M)) ^ 2) ≤ volume (s ∩ ball x r)) :
      ENNReal.ofReal (r ^ finrank ℝ ℂ) ≤
        ENNReal.ofReal (M ^ 2 * 4 / Real.pi) * volume (s ∩ ball x r) := by
    rw [Complex.finrank_real_complex]
    have hid : r ^ 2 = (M ^ 2 * 4 / Real.pi) * (Real.pi * (r / (2 * M)) ^ 2) := by
      field_simp [Real.pi_pos.ne', hM_pos.ne']; ring
    rw [hid, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hle _
  exact ⟨(hcone.and self_mem_nhdsWithin).mono fun r ⟨h1, hr⟩ ↦ halg r hr Ω h1.1,
    (hcone.and self_mem_nhdsWithin).mono fun r ⟨h1, hr⟩ ↦ halg r hr Ωᶜ h1.2⟩

/-- On any bounded planar Lipschitz domain `Ω ⊆ ℂ`, the topological frontier `frontier Ω` agrees
`μHE[1]`-almost everywhere with De Giorgi's reduced boundary
`TauCeti.reducedBoundary volume ⊤ Ω`. -/
theorem frontier_ae_eq_reducedBoundary_of_isLipschitzDomain_complex {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) :
    frontier Ω =ᵐ[μHE[1]] TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω := by
  have hper := hasLocallyFinitePerimeterOn_of_isLipschitzDomain_complex hΩ_bdd hΩ_lip
  have hfr_eq_eb : frontier Ω = TauCeti.essentialBoundary volume Ω := by
    refine Subset.antisymm (fun x hx ↦ ?_) TauCeti.essentialBoundary_subset_frontier
    obtain ⟨L, hchart_at⟩ :=
      Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hΩ_lip x hx
    obtain ⟨e, γ, h, r₀, hex, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hchart_at
    obtain ⟨hc1, hc2⟩ := lower_volume_cone_of_lipschitzChart hc.toIsLipschitzChart hex hx
    have hnot0 : ¬ TauCeti.HasDensityAt volume Ω x 0 :=
      TauCeti.not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball
        ENNReal.ofReal_ne_top hc1
    have hnot0_compl : ¬ TauCeti.HasDensityAt volume Ωᶜ x 0 :=
      TauCeti.not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball
        ENNReal.ofReal_ne_top hc2
    have hnot1 : ¬ TauCeti.HasDensityAt volume Ω x 1 := fun h1 ↦ by
      have hc0 := h1.compl hΩ_lip.isOpen.measurableSet.nullMeasurableSet
        (eventually_measure_closedBall_ne_zero_ne_top volume x)
      rw [tsub_self] at hc0
      exact hnot0_compl hc0
    exact TauCeti.mem_essentialBoundary.mpr
      ⟨mt TauCeti.mem_essentialInterior.mp hnot1, mt TauCeti.mem_essentialExterior.mp hnot0⟩
  have h2 : 2 ≤ finrank ℝ ℂ := by rw [Complex.finrank_real_complex]
  have hae := hper.essentialBoundary_inter_ae_eq_reducedBoundary h2
  have hdim1 : finrank ℝ ℂ - 1 = 1 := by rw [Complex.finrank_real_complex]
  rw [hdim1, Opens.coe_top, inter_univ, ← hfr_eq_eb] at hae
  exact hae

/-! ### 1B. Outer Unit Normal, `dζ̄` Boundary Integral, and Complex Stokes Theorem -/

/-- Measure-theoretic Borel outer unit normal along the boundary of a planar set `Ω ⊆ ℂ`. -/
def domainOuterNormal (Ω : Set ℂ) : ℂ → ℂ :=
  TauCeti.outerNormalBorel volume (⊤ : Opens ℂ) Ω

theorem domainOuterNormal_def (Ω : Set ℂ) :
    domainOuterNormal Ω = TauCeti.outerNormalBorel volume (⊤ : Opens ℂ) Ω := by rfl

@[simp, grind =] theorem domainOuterNormal_apply (Ω : Set ℂ) (ζ : ℂ) :
    domainOuterNormal Ω ζ = TauCeti.outerNormalBorel volume (⊤ : Opens ℂ) Ω ζ := by rfl

/-- `domainOuterNormal Ω` is Borel measurable on `ℂ`. -/
@[fun_prop] theorem measurable_domainOuterNormal (Ω : Set ℂ) :
    Measurable (domainOuterNormal Ω) :=
  TauCeti.measurable_outerNormalBorel

/-- On a bounded planar Lipschitz domain `Ω`, `‖domainOuterNormal Ω ζ‖ = 1` at `μHE[1]`-almost
every frontier point `ζ ∈ frontier Ω`. -/
theorem ae_norm_domainOuterNormal_eq_one {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ) :
    ∀ᵐ ζ ∂(μHE[1] : Measure ℂ).restrict (frontier Ω), ‖domainOuterNormal Ω ζ‖ = 1 := by
  have hae := frontier_ae_eq_reducedBoundary_of_isLipschitzDomain_complex hΩ_bdd hΩ_lip
  rw [Measure.restrict_congr_set hae]
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with ζ hζ
  rw [domainOuterNormal_apply, TauCeti.outerNormalBorel_of_mem hζ, TauCeti.norm_outerNormal hζ]

/-- Complex boundary integral $\int_{\partial\Omega} G(\zeta)\,d\bar\zeta$ with respect to
one-dimensional Euclidean Hausdorff measure `μHE[1]`, where $d\bar\zeta = -i\,\overline{\nu(\zeta)}
\,d\mathcal{H}^1(\zeta)$ for the outward unit normal $\nu = \mathrm{domainOuterNormal}(\Omega)$. -/
def boundaryIntegralDBar (Ω : Set ℂ) (G : ℂ → ℂ) : ℂ :=
  ∫ ζ in frontier Ω, G ζ * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) ∂μHE[1]

theorem boundaryIntegralDBar_def (Ω : Set ℂ) (G : ℂ → ℂ) :
    boundaryIntegralDBar Ω G =
      ∫ ζ in frontier Ω,
        G ζ * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) ∂μHE[1] := by rfl

@[simp] theorem boundaryIntegralDBar_zero (Ω : Set ℂ) :
    boundaryIntegralDBar Ω 0 = 0 := by simp [boundaryIntegralDBar_def]

/-- Triangle-inequality norm bound for `boundaryIntegralDBar Ω G`. -/
theorem norm_boundaryIntegralDBar_le {Ω : Set ℂ} {G : ℂ → ℂ}
    (hG : IntegrableOn (fun ζ ↦ ‖G ζ‖) (frontier Ω) μHE[1]) :
    ‖boundaryIntegralDBar Ω G‖ ≤ ∫ ζ in frontier Ω, ‖G ζ‖ ∂μHE[1] := by
  rw [boundaryIntegralDBar_def]
  refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun ζ ↦ ?_)
  have hν : ‖domainOuterNormal Ω ζ‖ ≤ 1 := by
    rw [domainOuterNormal_apply]
    by_cases hζ : ζ ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω
    · rw [TauCeti.outerNormalBorel_of_mem hζ, TauCeti.norm_outerNormal hζ]
    · rw [TauCeti.outerNormalBorel_of_notMem hζ, norm_zero]; exact zero_le_one
  calc ‖G ζ * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))‖
      = ‖G ζ‖ * ‖domainOuterNormal Ω ζ‖ := by simp
    _ ≤ ‖G ζ‖ * 1 := mul_le_mul_of_nonneg_left hν (norm_nonneg _)
    _ = ‖G ζ‖ := mul_one _

private lemma trace_fderiv_smul_complex {g : ℂ → ℝ} (hg : Differentiable ℝ g) (w : ℂ) (z : ℂ) :
    LinearMap.trace ℝ ℂ (fderiv ℝ (fun ζ : ℂ ↦ g ζ • w) z : ℂ →ₗ[ℝ] ℂ) =
      fderiv ℝ g z 1 * w.re + fderiv ℝ g z Complex.I * w.im := by
  have hf : HasFDerivAt (fun ζ : ℂ ↦ g ζ • w) ((fderiv ℝ g z).smulRight w) z :=
    (hg z).hasFDerivAt.smul_const w
  rw [LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI, Fin.sum_univ_two, hf.fderiv]
  have hB0 : Complex.orthonormalBasisOneI 0 = 1 := by simp [Complex.coe_orthonormalBasisOneI]
  have hB1 : Complex.orthonormalBasisOneI 1 = Complex.I := by
    simp [Complex.coe_orthonormalBasisOneI]
  rw [hB0, hB1]
  simp [Complex.inner]

private lemma complex_stokes_scalar_hasCompactSupport {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫ ζ in Ω, ((-Complex.I) * (fderiv ℝ g ζ 1 : ℂ) - (fderiv ℝ g ζ Complex.I : ℂ)) =
      boundaryIntegralDBar Ω (fun ζ ↦ (g ζ : ℂ)) := by
  have hper := hasLocallyFinitePerimeterOn_of_isLipschitzDomain_complex hΩ_bdd hΩ_lip
  have hdim1 : finrank ℝ ℂ - 1 = 1 := by rw [Complex.finrank_real_complex]
  have hae := frontier_ae_eq_reducedBoundary_of_isLipschitzDomain_complex hΩ_bdd hΩ_lip
  let φ₁ : ℂ → ℂ := fun ζ ↦ g ζ • (1 : ℂ)
  let φ₂ : ℂ → ℂ := fun ζ ↦ g ζ • Complex.I
  have hGG₁ := hper.integral_trace_fderiv_eq_integral_inner_outerNormal
    (φ := φ₁) (hg.smul contDiff_const) hgc.smul_right (subset_univ _)
  have hGG₂ := hper.integral_trace_fderiv_eq_integral_inner_outerNormal
    (φ := φ₂) (hg.smul contDiff_const) hgc.smul_right (subset_univ _)
  rw [hdim1] at hGG₁ hGG₂
  have htr₁ : ∀ ζ : ℂ, LinearMap.trace ℝ ℂ (fderiv ℝ φ₁ ζ : ℂ →ₗ[ℝ] ℂ) = fderiv ℝ g ζ 1 := by
    intro ζ; simpa [φ₁] using trace_fderiv_smul_complex (hg.differentiable one_ne_zero) 1 ζ
  have htr₂ : ∀ ζ : ℂ,
      LinearMap.trace ℝ ℂ (fderiv ℝ φ₂ ζ : ℂ →ₗ[ℝ] ℂ) = fderiv ℝ g ζ Complex.I := by
    intro ζ; simpa [φ₂] using trace_fderiv_smul_complex (hg.differentiable one_ne_zero) Complex.I ζ
  simp_rw [htr₁] at hGG₁
  simp_rw [htr₂] at hGG₂
  have hint₁ : IntegrableOn (fun ζ ↦ fderiv ℝ g ζ 1) Ω volume :=
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hgc.fderiv_apply (𝕜 := ℝ) 1)).integrableOn
  have hint₂ : IntegrableOn (fun ζ ↦ fderiv ℝ g ζ Complex.I) Ω volume :=
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hgc.fderiv_apply (𝕜 := ℝ) Complex.I)).integrableOn
  have hlhs : ∫ ζ in Ω, ((-Complex.I) * (fderiv ℝ g ζ 1 : ℂ) - (fderiv ℝ g ζ Complex.I : ℂ)) =
      (-Complex.I) * ↑(∫ ζ in Ω, fderiv ℝ g ζ 1) - ↑(∫ ζ in Ω, fderiv ℝ g ζ Complex.I) := by
    have hc1 : IntegrableOn (fun ζ ↦ (-Complex.I) * (fderiv ℝ g ζ 1 : ℂ)) Ω volume :=
      (Complex.ofRealCLM.integrable_comp hint₁).const_mul (-Complex.I)
    have hc2 : IntegrableOn (fun ζ ↦ (fderiv ℝ g ζ Complex.I : ℂ)) Ω volume :=
      Complex.ofRealCLM.integrable_comp hint₂
    rw [integral_sub hc1 hc2, integral_const_mul,
      ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm hint₁,
      ← Complex.ofRealCLM.integral_comp_comm hint₂]
    rfl
  rw [hlhs, hGG₁, hGG₂]
  set R := TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω
  have hfinR : μHE[1] R < ⊤ := by
    rw [← measure_congr hae]
    exact euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomain_complex hΩ_bdd hΩ_lip
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hintR : ∀ w : ℂ, ‖w‖ = 1 →
      IntegrableOn
        (fun y ↦ ⟪g y • w, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫) R μHE[1] := by
    intro w hw
    rw [← integrable_indicator_iff TauCeti.measurableSet_reducedBoundary_measurability]
    have heq_ind : R.indicator (fun y ↦ ⟪g y • w, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫) =
        fun y ↦ ⟪g y • w, domainOuterNormal Ω y⟫ := by
      ext y; by_cases hy : y ∈ R <;> simp [R, hy, domainOuterNormal_apply]
    rw [heq_ind]
    have hm : Measurable (fun y : ℂ ↦ ⟪g y • w, domainOuterNormal Ω y⟫) :=
      continuous_inner.measurable.comp
        ((hg.continuous.smul (continuous_const (y := w))).measurable.prodMk
          (measurable_domainOuterNormal Ω))
    rw [show (fun y : ℂ ↦ ⟪g y • w, domainOuterNormal Ω y⟫) =
        R.indicator (fun y ↦ ⟪g y • w, domainOuterNormal Ω y⟫) by
      ext y; by_cases hy : y ∈ R <;>
        simp [R, hy, domainOuterNormal_apply, TauCeti.outerNormalBorel_of_notMem]]
    rw [integrable_indicator_iff TauCeti.measurableSet_reducedBoundary_measurability]
    refine Measure.integrableOn_of_bounded hfinR.ne hm.aestronglyMeasurable (M := max M 0) ?_
    filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with y hy
    calc ‖⟪g y • w, domainOuterNormal Ω y⟫‖
        ≤ ‖g y • w‖ * ‖domainOuterNormal Ω y‖ := norm_inner_le_norm _ _
      _ = ‖g y‖ := by
          simp [hw, domainOuterNormal_apply, TauCeti.outerNormalBorel_of_mem hy,
            TauCeti.norm_outerNormal hy]
      _ ≤ max M 0 := (hM y).trans (le_max_left _ _)
  have hintR₁ : IntegrableOn (fun y ↦ ⟪φ₁ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫)
      R μHE[1] := hintR 1 norm_one
  have hintR₂ : IntegrableOn (fun y ↦ ⟪φ₂ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫)
      R μHE[1] := hintR Complex.I Complex.norm_I
  have hoR₁ : ↑(∫ y in R, ⟪φ₁ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫ ∂μHE[1]) =
      ∫ y in R, (↑⟪φ₁ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫ : ℂ) ∂μHE[1] := by
    simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hintR₁).symm
  have hoR₂ : ↑(∫ y in R, ⟪φ₂ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫ ∂μHE[1]) =
      ∫ y in R, (↑⟪φ₂ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫ : ℂ) ∂μHE[1] := by
    simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hintR₂).symm
  have hcR₁ : IntegrableOn
      (fun y ↦ (↑⟪φ₁ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫ : ℂ)) R μHE[1] :=
    Complex.ofRealCLM.integrable_comp hintR₁
  have hcR₂ : IntegrableOn
      (fun y ↦ (↑⟪φ₂ y, TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω y⟫ : ℂ)) R μHE[1] :=
    Complex.ofRealCLM.integrable_comp hintR₂
  rw [hoR₁, hoR₂, ← integral_const_mul, ← integral_sub (hcR₁.const_mul (-Complex.I)) hcR₂,
    boundaryIntegralDBar_def, Measure.restrict_congr_set hae]
  refine setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun ζ hζ ↦ ?_
  rw [domainOuterNormal_apply, TauCeti.outerNormalBorel_of_mem hζ]
  set ν := TauCeti.outerNormal volume (⊤ : Opens ℂ) Ω ζ
  have hin1 : ⟪φ₁ ζ, ν⟫ = g ζ * ν.re := by simp [φ₁, Complex.inner, mul_comm]
  have hin2 : ⟪φ₂ ζ, ν⟫ = g ζ * ν.im := by simp [φ₂, Complex.inner, mul_comm]
  rw [hin1, hin2]
  apply Complex.ext <;> simp

/-- **Complex Stokes theorem on bounded planar Lipschitz domains.** For any bounded Lipschitz
domain `Ω ⊆ ℂ` and `C¹` map `G : ℂ → ℂ`,
`∫ ζ in Ω, (-2 * I) * ∂_ζ G(ζ) = ∫_{∂Ω} G(ζ) dζ̄`. -/
theorem complex_stokes_isLipschitzDomain {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) :
    ∫ ζ in Ω, (-2 * Complex.I) * TauCeti.wirtingerDeriv G ζ 1 = boundaryIntegralDBar Ω G := by
  have hK : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  obtain ⟨χ, -, hχ1, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ω := (⊤ : Opens ℂ)) hK isOpen_univ (subset_univ _) (subset_univ _)
  let H : ℂ → ℂ := fun ζ ↦ (χ ζ : ℂ) * G ζ
  have hH_cd : ContDiff ℝ 1 H :=
    ((Complex.ofRealCLM.contDiff.comp χ.contDiff).of_le (by simp)).mul hG
  have hH_cpt : HasCompactSupport H :=
    HasCompactSupport.mul_right (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hH_eq_cl : EqOn H G (closure Ω) := fun ζ hζ ↦ by simp [H, hχ1.self_of_nhdsSet _ hζ]
  have hlhs_eq : ∫ ζ in Ω, (-2 * Complex.I) * TauCeti.wirtingerDeriv G ζ 1 =
      ∫ ζ in Ω, (-2 * Complex.I) * TauCeti.wirtingerDeriv H ζ 1 := by
    refine setIntegral_congr_fun hΩ_lip.isOpen.measurableSet fun ζ hζ ↦ ?_
    have hev : H =ᶠ[𝓝 ζ] G := by
      filter_upwards [hΩ_lip.isOpen.mem_nhds hζ] with w hw
      exact hH_eq_cl (subset_closure hw)
    rw [hev.wirtingerDeriv_eq]
  have hrhs_eq : boundaryIntegralDBar Ω G = boundaryIntegralDBar Ω H := by
    rw [boundaryIntegralDBar_def, boundaryIntegralDBar_def]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun ζ hζ ↦ ?_
    rw [hH_eq_cl (frontier_subset_closure hζ)]
  rw [hlhs_eq, hrhs_eq]
  let g₁ : ℂ → ℝ := Complex.reCLM ∘ H
  let g₂ : ℂ → ℝ := Complex.imCLM ∘ H
  have hg₁_cd : ContDiff ℝ 1 g₁ := Complex.reCLM.contDiff.comp hH_cd
  have hg₂_cd : ContDiff ℝ 1 g₂ := Complex.imCLM.contDiff.comp hH_cd
  have hg₁_cpt : HasCompactSupport g₁ := hH_cpt.comp_left (map_zero Complex.reCLM)
  have hg₂_cpt : HasCompactSupport g₂ := hH_cpt.comp_left (map_zero Complex.imCLM)
  have hst₁ := complex_stokes_scalar_hasCompactSupport hΩ_bdd hΩ_lip hg₁_cd hg₁_cpt
  have hst₂ := complex_stokes_scalar_hasCompactSupport hΩ_bdd hΩ_lip hg₂_cd hg₂_cpt
  have hpt : ∀ ζ : ℂ, (-2 * Complex.I) * TauCeti.wirtingerDeriv H ζ 1 =
      ((-Complex.I) * (fderiv ℝ g₁ ζ 1 : ℂ) - (fderiv ℝ g₁ ζ Complex.I : ℂ)) +
        Complex.I * ((-Complex.I) * (fderiv ℝ g₂ ζ 1 : ℂ) - (fderiv ℝ g₂ ζ Complex.I : ℂ)) := by
    intro ζ
    have hdH := hH_cd.differentiable one_ne_zero ζ
    have hf_re : ∀ v : ℂ, (fderiv ℝ H ζ v).re = fderiv ℝ g₁ ζ v := fun v ↦
      (DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp ζ hdH.hasFDerivAt).fderiv v).symm
    have hf_im : ∀ v : ℂ, (fderiv ℝ H ζ v).im = fderiv ℝ g₂ ζ v := fun v ↦
      (DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp ζ hdH.hasFDerivAt).fderiv v).symm
    rw [TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one]
    apply Complex.ext <;> simp [hf_re, hf_im] <;> ring
  have hint_s (g : ℂ → ℝ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
      IntegrableOn (fun ζ ↦ (-Complex.I) * (fderiv ℝ g ζ 1 : ℂ) - (fderiv ℝ g ζ Complex.I : ℂ))
        Ω volume := by
    have hi (v : ℂ) : IntegrableOn (fun ζ ↦ (fderiv ℝ g ζ v : ℂ)) Ω volume :=
      Complex.ofRealCLM.integrable_comp
        ((((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          |>.integrable_of_hasCompactSupport (hgc.fderiv_apply (𝕜 := ℝ) v)).integrableOn)
    exact ((hi 1).const_mul (-Complex.I)).sub (hi Complex.I)
  simp_rw [hpt]
  rw [integral_add (hint_s g₁ hg₁_cd hg₁_cpt) ((hint_s g₂ hg₂_cd hg₂_cpt).const_mul Complex.I),
    integral_const_mul, hst₁, hst₂]
  have hfin_fr := euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomain_complex
    hΩ_bdd hΩ_lip
  obtain ⟨M, hM⟩ := hH_cpt.exists_bound_of_continuous hH_cd.continuous
  have hint_b (g : ℂ → ℝ) (hg : ContDiff ℝ 1 g) (hgb : ∀ ζ, ‖g ζ‖ ≤ M) :
      IntegrableOn (fun ζ ↦ (g ζ : ℂ) * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)))
        (frontier Ω) μHE[1] := by
    refine Measure.integrableOn_of_bounded hfin_fr.ne ?_ (M := max M 0) ?_
    · exact ((Complex.continuous_ofReal.comp hg.continuous).measurable.mul
        (measurable_const.mul ((Complex.continuous_conj.measurable).comp
          (measurable_domainOuterNormal Ω)))).aestronglyMeasurable
    · refine Eventually.of_forall fun ζ ↦ ?_
      have hν : ‖domainOuterNormal Ω ζ‖ ≤ 1 := by
        rw [domainOuterNormal_apply]
        by_cases hζ : ζ ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℂ) Ω
        · rw [TauCeti.outerNormalBorel_of_mem hζ, TauCeti.norm_outerNormal hζ]
        · rw [TauCeti.outerNormalBorel_of_notMem hζ, norm_zero]; exact zero_le_one
      calc ‖(g ζ : ℂ) * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ))‖
          = ‖g ζ‖ * ‖domainOuterNormal Ω ζ‖ := by simp
        _ ≤ ‖g ζ‖ * 1 := mul_le_mul_of_nonneg_left hν (norm_nonneg _)
        _ ≤ max M 0 := by rw [mul_one]; exact (hgb ζ).trans (le_max_left _ _)
  rw [boundaryIntegralDBar_def, boundaryIntegralDBar_def, boundaryIntegralDBar_def,
    ← integral_const_mul,
    ← integral_add (hint_b g₁ hg₁_cd fun ζ ↦ (Complex.abs_re_le_norm (H ζ)).trans (hM ζ))
      ((hint_b g₂ hg₂_cd fun ζ ↦ (Complex.abs_im_le_norm (H ζ)).trans (hM ζ)).const_mul Complex.I)]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun ζ _ ↦ ?_
  have hre_im : (g₁ ζ : ℂ) + Complex.I * (g₂ ζ : ℂ) = H ζ := by simp [g₁, g₂, mul_comm Complex.I]
  calc (g₁ ζ : ℂ) * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) +
        Complex.I * ((g₂ ζ : ℂ) * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)))
      = ((g₁ ζ : ℂ) + Complex.I * (g₂ ζ : ℂ)) *
          (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) := by ring
    _ = H ζ * (-Complex.I * starRingEnd ℂ (domainOuterNormal Ω ζ)) := by rw [hre_im]

private lemma wirtingerDeriv_exp_phase_apply_one (k ζ : ℂ) :
    TauCeti.wirtingerDeriv
      (fun w : ℂ ↦ Complex.exp (-k * w + starRingEnd ℂ k * starRingEnd ℂ w)) ζ 1 =
      -k * Complex.exp (-k * ζ + starRingEnd ℂ k * starRingEnd ℂ ζ) := by
  let L₁ : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ (-k) 1
  let L₂ : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mulLeftRight ℝ ℂ (starRingEnd ℂ k) 1).comp
      Complex.conjCLE.toContinuousLinearMap
  let Φ : ℂ →L[ℝ] ℂ := L₁ + L₂
  have hexp : HasDerivAt Complex.exp (Complex.exp (Φ ζ)) (Φ ζ) := Complex.hasDerivAt_exp (Φ ζ)
  have hcomp := (hexp.hasFDerivAt.restrictScalars ℝ).comp ζ Φ.hasFDerivAt
  have heq_fn : (fun w : ℂ ↦ Complex.exp (-k * w + starRingEnd ℂ k * starRingEnd ℂ w)) =
      Complex.exp ∘ Φ := by ext w; simp [Φ, L₁, L₂]
  rw [heq_fn, TauCeti.wirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, Φ, L₁, L₂, add_apply,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Oscillatory complex Stokes integration by parts.** On any bounded Lipschitz domain `Ω ⊆ ℂ`,
for `k ≠ 0` and any `C¹` map `F : ℂ → ℂ`,
`∫_Ω (-2i) F(ζ) e^{-kζ + k̄ζ̄} dm(ζ) = k⁻¹ (∫_Ω (-2i) e^{-kζ + k̄ζ̄} ∂_ζ F(ζ) dm(ζ) -
∫_{∂Ω} e^{-kζ + k̄ζ̄} F(ζ) dζ̄)`. -/
theorem complex_stokes_oscillatory_ibp {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_lip : Ω.IsLipschitzDomain ℝ)
    {k : ℂ} (hk : k ≠ 0) {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) :
    ∫ ζ in Ω, (-2 * Complex.I) *
        (F ζ * Complex.exp (-k * ζ + starRingEnd ℂ k * starRingEnd ℂ ζ)) =
      k⁻¹ * ((∫ ζ in Ω, (-2 * Complex.I) *
          (Complex.exp (-k * ζ + starRingEnd ℂ k * starRingEnd ℂ ζ) *
            TauCeti.wirtingerDeriv F ζ 1)) -
        boundaryIntegralDBar Ω (fun ζ ↦
          Complex.exp (-k * ζ + starRingEnd ℂ k * starRingEnd ℂ ζ) * F ζ)) := by
  let E : ℂ → ℂ := fun ζ ↦ Complex.exp (-k * ζ + starRingEnd ℂ k * starRingEnd ℂ ζ)
  have hE_cd : ContDiff ℝ 1 E := by
    refine Complex.contDiff_exp.comp ?_
    exact (contDiff_const.mul (contDiff_id (n := 1))).add
      (contDiff_const.mul (Complex.conjCLE.contDiff (n := 1)))
  have hEF_cd : ContDiff ℝ 1 (fun ζ ↦ E ζ * F ζ) := hE_cd.mul hF
  have hstokes := complex_stokes_isLipschitzDomain hΩ_bdd hΩ_lip hEF_cd
  have hprod : ∀ ζ : ℂ, (-2 * Complex.I) * TauCeti.wirtingerDeriv (fun w ↦ E w * F w) ζ 1 =
      (-2 * Complex.I) * (E ζ * TauCeti.wirtingerDeriv F ζ 1) -
        k * ((-2 * Complex.I) * (F ζ * E ζ)) := by
    intro ζ
    have hd := TauCeti.wirtingerDeriv_smul_apply
      (hE_cd.differentiable one_ne_zero ζ) (hF.differentiable one_ne_zero ζ) 1
    simp only [smul_eq_mul] at hd
    rw [hd, wirtingerDeriv_exp_phase_apply_one k ζ]; dsimp [E]; ring
  have hK : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  have hint1 : IntegrableOn (fun ζ ↦ (-2 * Complex.I) * (E ζ * TauCeti.wirtingerDeriv F ζ 1))
      Ω volume := by
    have hcont : Continuous (fun ζ ↦ (-2 * Complex.I) * (E ζ * TauCeti.wirtingerDeriv F ζ 1)) := by
      simp only [TauCeti.wirtingerDeriv_apply]
      have hdf : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hint2 : IntegrableOn (fun ζ ↦ (-2 * Complex.I) * (F ζ * E ζ)) Ω volume := by
    have hcont : Continuous (fun ζ ↦ (-2 * Complex.I) * (F ζ * E ζ)) := by
      have hcF := hF.continuous
      have hcE := hE_cd.continuous
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact hK).mono_set subset_closure
  simp_rw [hprod] at hstokes
  rw [integral_sub hint1 (hint2.const_mul k), integral_const_mul k] at hstokes
  set I1 := ∫ ζ in Ω, (-2 * Complex.I) * (E ζ * TauCeti.wirtingerDeriv F ζ 1)
  set I0 := ∫ ζ in Ω, (-2 * Complex.I) * (F ζ * E ζ)
  set B := boundaryIntegralDBar Ω (fun ζ ↦ E ζ * F ζ)
  have h_eq : k * I0 = I1 - B := by linear_combination -hstokes
  calc I0 = k⁻¹ * (k * I0) := by rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    _ = k⁻¹ * (I1 - B) := by rw [h_eq]

/-! ### 2. Conjugate Cauchy Transform, Scattering Phase, and Operator `AB` -/

/-- Purely imaginary scattering phase $e^{kz - \bar k \bar z}$. -/
def scatteringPhase (k z : ℂ) : ℂ :=
  Complex.exp (k * z - starRingEnd ℂ k * starRingEnd ℂ z)

theorem scatteringPhase_def (k z : ℂ) :
    scatteringPhase k z = Complex.exp (k * z - starRingEnd ℂ k * starRingEnd ℂ z) := by rfl

@[grind =] theorem scatteringPhase_apply (k z : ℂ) :
    scatteringPhase k z = Complex.exp (k * z - starRingEnd ℂ k * starRingEnd ℂ z) := by rfl

@[simp] theorem scatteringPhase_zero_left (z : ℂ) : scatteringPhase 0 z = 1 := by
  simp [scatteringPhase_def]

@[simp] theorem scatteringPhase_zero_right (k : ℂ) : scatteringPhase k 0 = 1 := by
  simp [scatteringPhase_def]

/-- `scatteringPhase k z` has unit modulus for all `k, z : ℂ` because $kz - \bar k \bar z$ is
purely imaginary. -/
@[simp] theorem norm_scatteringPhase (k z : ℂ) : ‖scatteringPhase k z‖ = 1 := by
  rw [scatteringPhase_def, Complex.norm_exp]
  have hre : (k * z - starRingEnd ℂ k * starRingEnd ℂ z).re = 0 := by
    rw [← map_mul (starRingEnd ℂ) k z]; simp
  rw [hre, Real.exp_zero]

/-- Reversing the frequency sign gives the reciprocal phase:
`scatteringPhase (-k) z = Complex.exp (-k * z + k̄ * z̄)`. -/
theorem scatteringPhase_neg (k z : ℂ) :
    scatteringPhase (-k) z = Complex.exp (-k * z + starRingEnd ℂ k * starRingEnd ℂ z) := by
  rw [scatteringPhase_def]; congr 1; simp [sub_eq_add_neg]

/-- `z ↦ scatteringPhase k z` is smooth (`C^∞`) over `ℝ`. -/
theorem contDiff_scatteringPhase (k : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scatteringPhase k) := by
  refine Complex.contDiff_exp.comp ?_
  exact (contDiff_const.mul contDiff_id).sub (contDiff_const.mul Complex.conjCLE.contDiff)

/-- Wirtinger derivative of `scatteringPhase (-k)`:
`∂_ζ (scatteringPhase (-k)) ζ 1 = -k * scatteringPhase (-k) ζ`. -/
theorem wirtingerDeriv_scatteringPhase_neg (k ζ : ℂ) :
    TauCeti.wirtingerDeriv (scatteringPhase (-k)) ζ 1 = -k * scatteringPhase (-k) ζ := by
  have heq : scatteringPhase (-k) =
      fun w ↦ Complex.exp (-k * w + starRingEnd ℂ k * starRingEnd ℂ w) :=
    funext (scatteringPhase_neg k)
  rw [heq, wirtingerDeriv_exp_phase_apply_one]

/-- Planar scattering composition operator $AB$ defined on a domain $\Omega \subseteq \mathbb{C}$ by
$$AB u(z) = \frac{1}{4\pi^2} \int_\Omega \frac{e^{-k\zeta + \bar k \bar\zeta}}{z - \zeta}
  \left(\int_\Omega \frac{e^{kw - \bar k \bar w}}{\bar\zeta - \bar w} u(w)\,dm(w)\right)
  dm(\zeta).$$
-/
def abOperator (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
    ∫ ζ in Ω, (z - ζ)⁻¹ * scatteringPhase (-k) ζ *
      (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * u w)

theorem abOperator_def (Ω : Set ℂ) (k : ℂ) (u : ℂ → ℂ) (z : ℂ) :
    abOperator Ω k u z =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ ζ in Ω, (z - ζ)⁻¹ * scatteringPhase (-k) ζ *
          (∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * u w) := by rfl

/-- Inner conjugate Cauchy integral
$J(\zeta) = \int_\Omega \frac{u(w) e^{kw - \bar k \bar w}}{\bar\zeta - \bar w}\,dm(w)$,
written more generally for any global source `v : ℂ → ℂ` as
`∫ w, (ζ̄ - w̄)⁻¹ * scatteringPhase k w * v w`. -/
def innerConjCauchy (k : ℂ) (v : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ w, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w

theorem innerConjCauchy_def (k : ℂ) (v : ℂ → ℂ) (ζ : ℂ) :
    innerConjCauchy k v ζ =
      ∫ w, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * v w := by rfl

/-- When `v = Ω.indicator u`, `innerConjCauchy k (Ω.indicator u) ζ` equals the inner set integral
in `abOperator Ω k u z`. -/
theorem innerConjCauchy_indicator_eq (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (k : ℂ) (u : ℂ → ℂ)
    (ζ : ℂ) :
    innerConjCauchy k (Ω.indicator u) ζ =
      ∫ w in Ω, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * scatteringPhase k w * u w := by
  rw [innerConjCauchy_def, ← integral_indicator hΩ]
  congr 1; ext w
  by_cases hw : w ∈ Ω <;> simp [hw]

/-- Normalization rescaling:
`-8 * I * π^2 * abOperator Ω k u z = ∫_Ω (-2i) ((z - ζ)⁻¹ J(ζ)) e^{-kζ + k̄ζ̄} dm(ζ)`. -/
theorem neg_eight_I_pi_sq_mul_abOperator_eq (Ω : Set ℂ) (hΩ : MeasurableSet Ω) (k : ℂ)
    (u : ℂ → ℂ) (z : ℂ) :
    (-8 * Complex.I * (Real.pi : ℂ) ^ 2) * abOperator Ω k u z =
      ∫ ζ in Ω, (-2 * Complex.I) *
        (((z - ζ)⁻¹ * innerConjCauchy k (Ω.indicator u) ζ) * scatteringPhase (-k) ζ) := by
  rw [abOperator_def, ← mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc : (-8 * Complex.I * (Real.pi : ℂ) ^ 2) * (4 * (Real.pi : ℂ) ^ 2)⁻¹ =
      -2 * Complex.I := by field_simp [hpi]; ring
  rw [hc, ← integral_const_mul]
  refine setIntegral_congr_fun hΩ fun ζ _ ↦ ?_
  rw [innerConjCauchy_indicator_eq Ω hΩ k u ζ]
  ring

/-- Relation between the conjugate Cauchy integral `∫ w, (ζ̄ - w̄)⁻¹ * g w` and the complex
conjugate of the standard Cauchy integral:
`∫ w, (ζ̄ - w̄)⁻¹ * g w = conj (∫ w, (ζ - w)⁻¹ * conj (g w))`. -/
theorem integral_conj_sub_inv_mul_eq_conj_cauchy (g : ℂ → ℂ) (ζ : ℂ) :
    (∫ w, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * g w) =
      starRingEnd ℂ (∫ w, (ζ - w)⁻¹ * starRingEnd ℂ (g w)) := by
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp

/-- Smoothness of the conjugate Cauchy integral `ζ ↦ ∫ w, (ζ̄ - w̄)⁻¹ * g w` for compactly supported
`C^n` data `g`. -/
theorem contDiff_integral_conj_sub_inv_mul {n : ℕ∞} {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun ζ : ℂ ↦ ∫ w, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * g w) := by
  let g_bar : ℂ → ℂ := Complex.conjCLE ∘ g
  have hg_bar_cd : ContDiff ℝ n g_bar := Complex.conjCLE.contDiff.comp hg
  have hg_bar_cpt : HasCompactSupport g_bar := hgc.comp_left (map_zero Complex.conjCLE)
  have hT_cd : ContDiff ℝ n (fun ζ ↦ ∫ w, (ζ - w)⁻¹ * g_bar w) := by
    have hc := hg_bar_cpt.contDiff_cauchyTransform hg_bar_cd
    have heq : (fun ζ ↦ ∫ w, (ζ - w)⁻¹ * g_bar w) =
        fun ζ ↦ (Real.pi : ℂ) • TauCeti.cauchyTransform g_bar ζ := by
      ext ζ; rw [TauCeti.cauchyTransform_apply, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_smul]
      rfl
    rw [heq]
    exact hc.const_smul (Real.pi : ℂ)
  have heq_main : (fun ζ : ℂ ↦ ∫ w, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * g w) =
      Complex.conjCLE ∘ fun ζ ↦ ∫ w, (ζ - w)⁻¹ * g_bar w := by
    ext ζ; exact integral_conj_sub_inv_mul_eq_conj_cauchy g ζ
  rw [heq_main]
  exact Complex.conjCLE.contDiff.comp hT_cd

/-- **Fundamental solution for `∂/∂ζ` of the conjugate Cauchy kernel.** For every compactly
supported `C¹` map `g : ℂ → ℂ`,
`∂_ζ (∫ w, (ζ̄ - w̄)⁻¹ * g w) = +π * g(ζ)` (with positive sign `+π`). -/
theorem wirtingerDeriv_integral_div_conj_sub {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ 1 g) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ ↦ ∫ w, (starRingEnd ℂ z - starRingEnd ℂ w)⁻¹ * g w) ζ 1 =
      (Real.pi : ℂ) * g ζ := by
  let g_bar : ℂ → ℂ := Complex.conjCLE ∘ g
  have hg_bar_cd : ContDiff ℝ 1 g_bar := Complex.conjCLE.contDiff.comp hg
  have hg_bar_cpt : HasCompactSupport g_bar := hgc.comp_left (map_zero Complex.conjCLE)
  let T : ℂ → ℂ := fun z ↦ ∫ w, (z - w)⁻¹ * g_bar w
  have hT_diff : DifferentiableAt ℝ T ζ :=
    (hg_bar_cpt.hasFDerivAt_integral_sub_inv_smul hg_bar_cd ζ).differentiableAt
  have hT_dbar : TauCeti.conjWirtingerDeriv T ζ 1 = (Real.pi : ℂ) * g_bar ζ := by
    simpa [T, smul_eq_mul] using
      hg_bar_cpt.conjWirtingerDeriv_integral_sub_inv_smul_apply_one hg_bar_cd ζ
  have heq_main : (fun z : ℂ ↦ ∫ w, (starRingEnd ℂ z - starRingEnd ℂ w)⁻¹ * g w) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ T := by
    ext z; exact integral_conj_sub_inv_mul_eq_conj_cauchy g z
  have hcomp := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp ζ hT_diff.hasFDerivAt
  rw [heq_main, TauCeti.wirtingerDeriv_apply, hcomp.fderiv]
  have hdbar := TauCeti.conjWirtingerDeriv_apply T ζ 1
  have halg : (2 : ℂ)⁻¹ • (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ T ζ)) 1 -
      Complex.I • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ T ζ)) (Complex.I • 1)) =
      starRingEnd ℂ ((2 : ℂ)⁻¹ • (fderiv ℝ T ζ 1 + Complex.I • fderiv ℝ T ζ (Complex.I • 1))) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul, map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_I]
    ring
  rw [halg, ← hdbar, hT_dbar]
  simp [g_bar, Complex.conj_ofReal]

/-- Smoothness of `innerConjCauchy k v` when `v` is compactly supported and `C^n`. -/
theorem contDiff_innerConjCauchy {n : ℕ∞} (k : ℂ) {v : ℂ → ℂ}
    (hvc : HasCompactSupport v) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (innerConjCauchy k v) := by
  have heq : innerConjCauchy k v =
      fun ζ ↦ ∫ w, (starRingEnd ℂ ζ - starRingEnd ℂ w)⁻¹ * (scatteringPhase k w * v w) := by
    ext ζ; simp [innerConjCauchy_def, mul_assoc]
  rw [heq]
  exact contDiff_integral_conj_sub_inv_mul (HasCompactSupport.mul_left hvc)
    ((contDiff_scatteringPhase k).mul hv)

/-- Pointwise Wirtinger derivative of `innerConjCauchy k v` for compactly supported `C¹` source `v`:
`∂_ζ (innerConjCauchy k v) ζ 1 = +π * scatteringPhase k ζ * v ζ`. -/
theorem wirtingerDeriv_innerConjCauchy (k : ℂ) {v : ℂ → ℂ}
    (hvc : HasCompactSupport v) (hv : ContDiff ℝ 1 v) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (innerConjCauchy k v) ζ 1 =
      (Real.pi : ℂ) * scatteringPhase k ζ * v ζ := by
  let g : ℂ → ℂ := fun w ↦ scatteringPhase k w * v w
  have hg_cpt : HasCompactSupport g := HasCompactSupport.mul_left hvc
  have hg_cd : ContDiff ℝ 1 g := (contDiff_scatteringPhase k).mul hv
  have heq : innerConjCauchy k v =
      fun z ↦ ∫ w, (starRingEnd ℂ z - starRingEnd ℂ w)⁻¹ * g w := by
    ext z; simp [innerConjCauchy_def, g, mul_assoc]
  rw [heq, wirtingerDeriv_integral_div_conj_sub hg_cpt hg_cd ζ]
  dsimp [g]; ring

/-- On an open bounded domain `Ω ⊆ ℂ`, if `u : ℂ → ℂ` is `C¹` with `tsupport u ⊆ Ω`, then
`∂_ζ (innerConjCauchy k (Ω.indicator u)) ζ 1 = +π * Ω.indicator u ζ * scatteringPhase k ζ`
for all `ζ : ℂ`. -/
theorem wirtingerDeriv_innerConjCauchy_of_tsupport_subset {Ω : Set ℂ}
    (hΩ_bdd : Bornology.IsBounded Ω) {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hsupp : tsupport u ⊆ Ω) (k ζ : ℂ) :
    TauCeti.wirtingerDeriv (innerConjCauchy k (Ω.indicator u)) ζ 1 =
      (Real.pi : ℂ) * Ω.indicator u ζ * scatteringPhase k ζ := by
  have hind : Ω.indicator u = u := by
    ext w
    by_cases hw : w ∈ Ω
    · exact indicator_of_mem hw u
    · have h0 : u w = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hsupp h))
      rw [indicator_of_notMem hw, h0]
  have huc : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
      ((subset_tsupport u).trans (hsupp.trans subset_closure))
  rw [hind, wirtingerDeriv_innerConjCauchy k huc hu ζ]
  ring

theorem holderConjugate_four_fourThirds :
    (4 : ℝ≥0∞).HolderConjugate ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
  have hnn : (4 / 3 : ℝ≥0).HolderConjugate 4 := by
    rw [← NNReal.holderConjugate_coe_iff, Real.holderConjugate_iff]
    norm_num
  have he : (((4 / 3 : ℝ≥0) : ℝ≥0∞)).HolderConjugate ((4 : ℝ≥0) : ℝ≥0∞) := hnn.coe_ennreal
  simpa using he.symm

/-- Pointwise bound on `innerConjCauchy k v ζ` on any closed disc `closedBall c R` when `v ∈ L⁴(ℂ)`
is supported in `closedBall c r`, obtained from Hölder's inequality against the truncated Cauchy
kernel in `L^{4/3}`. -/
theorem norm_innerConjCauchy_le_of_memLp_four {v : ℂ → ℂ} {c ζ : ℂ} {r R : ℝ}
    (hv : MemLp v 4 volume) (hs : Function.support v ⊆ closedBall c r)
    (hζ : ζ ∈ closedBall c R) (k : ℂ) :
    ‖innerConjCauchy k v ζ‖ ≤
      (eLpNorm (TauCeti.truncatedCauchyKernel (r + R)) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal *
        (eLpNorm v 4 volume).toReal := by
  have : (4 : ℝ≥0∞).HolderConjugate ((4 / 3 : ℝ≥0) : ℝ≥0∞) := holderConjugate_four_fourThirds
  have hq_lt_two : ((4 / 3 : ℝ≥0) : ℝ≥0∞) < 2 := by
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_lt_coe]
    norm_num
  let g_bar : ℂ → ℂ := fun w ↦ starRingEnd ℂ (scatteringPhase k w * v w)
  have hg_eq : innerConjCauchy k v ζ =
      starRingEnd ℂ ((Real.pi : ℂ) * TauCeti.cauchyTransform g_bar ζ) := by
    have hc : (Real.pi : ℂ) * TauCeti.cauchyTransform g_bar ζ =
        ∫ w, (ζ - w)⁻¹ * g_bar w := by
      rw [TauCeti.cauchyTransform_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
      rfl
    rw [hc, innerConjCauchy_def]
    simpa [g_bar, mul_assoc] using
      integral_conj_sub_inv_mul_eq_conj_cauchy (fun w ↦ scatteringPhase k w * v w) ζ
  have hg_asm : AEStronglyMeasurable g_bar volume :=
    Complex.continuous_conj.measurable.comp_aemeasurable
      (((contDiff_scatteringPhase k (n := 0)).continuous.aestronglyMeasurable.mul
        hv.aestronglyMeasurable).aemeasurable) |>.aestronglyMeasurable
  have hg_norm : ∀ w, ‖g_bar w‖ = ‖v w‖ := fun w ↦ by
    dsimp only [g_bar]
    rw [Complex.norm_conj, norm_mul, norm_scatteringPhase, one_mul]
  have hg_memLp : MemLp g_bar 4 volume :=
    MemLp.of_le_mul hv hg_asm (c := 1) (Eventually.of_forall fun w ↦ by simp [hg_norm])
  have hg_supp : Function.support g_bar ⊆ closedBall c r := by
    intro w hw; apply hs
    rw [Function.mem_support] at hw ⊢
    intro h0; apply hw; simp [g_bar, h0]
  have hb := TauCeti.norm_cauchyTransform_le (p := 4) (q := ((4 / 3 : ℝ≥0) : ℝ≥0∞)) hq_lt_two
    hg_memLp hg_supp hζ
  have heLp_eq : eLpNorm g_bar 4 volume = eLpNorm v 4 volume :=
    eLpNorm_congr_norm_ae hg_asm hv.aestronglyMeasurable (Eventually.of_forall hg_norm)
  rw [hg_eq, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi * ‖TauCeti.cauchyTransform g_bar ζ‖
      ≤ Real.pi * (Real.pi⁻¹ *
          (eLpNorm (TauCeti.truncatedCauchyKernel (r + R)) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal *
          (eLpNorm g_bar 4 volume).toReal) :=
        mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    _ = (eLpNorm (TauCeti.truncatedCauchyKernel (r + R)) ((4 / 3 : ℝ≥0) : ℝ≥0∞) volume).toReal *
          (eLpNorm v 4 volume).toReal := by
        rw [heLp_eq]; field_simp [Real.pi_pos.ne']


end Papers.arxiv_2303_17501

end
