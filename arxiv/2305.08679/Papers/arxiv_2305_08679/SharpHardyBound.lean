module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongci Hang, Wenfeng Liu, Xiang Li, Dunyan
   Yan, "Sharp bounds on higher-dimensional product spaces for Hardy-type operators on
   Heisenberg group", arXiv:2305.08679, https://arxiv.org/abs/2305.08679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Sharp bounds on higher-dimensional product spaces for Hardy-type operators on
  Heisenberg group
- Authors: Zhongci Hang, Wenfeng Liu, Xiang Li, Dunyan Yan
- Copyright: Copyright © 2023 The Author(s) (Zhongci Hang, Wenfeng Liu, Xiang Li, Dunyan Yan)
- Source: https://arxiv.org/abs/2305.08679 (arXiv:2305.08679v1)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Warranty disclaimer: Provided "as is" without warranty of any kind (see CC BY 4.0 Section 5).
- Adaptation notice: AI-generated Lean 4 formalization and mathematical documentation adapted
  from the arXiv preprint above.
- Non-endorsement: The original authors and licensors do not endorse this adaptation.
-/

public import Papers.arxiv_2305_08679.Defs
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
public import TauCeti.MeasureTheory.Integral.Pi
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Section 2: Sharp Bound for Hardy-Type Operator $\mathcal{P}_m$ (`main.tex:189-297`)

This module formalizes Section 2 of Zhongci Hang, Wenfeng Liu, Xiang Li, and Dunyan Yan,
*"Sharp bounds on higher-dimensional product spaces for Hardy-type operators on Heisenberg group"*
(`arXiv:2305.08679v1`):

1. **Product Korányi polar coordinates and radialization $g_f$ (`main.tex:199-234`)**:
   - Product Korányi unit sphere `ProductKoranyiSphere n` with surface measure
     `productSphereMeasure n` and product radial space `ProductRadii m` with radial measure
     `productRadialMeasure n`, together with `measurePreserving_productPolarMap`.
   - Radialization $g_f$ (`eProductRadialization`, `productRadialization`, `main.tex:199-201`),
     its coordinatewise radial symmetry (`eProductRadialization_eq_of_koranyiNorm_eq`,
     `eProductRadialization_productDilation_comm`), invariance under $\mathcal{P}_m$
     (`eHeisenbergProductHardyOp_eProductRadialization`, `main.tex:203-215`), and
     $L^p$-contraction $\|g_f\|_{L^p} \le \|f\|_{L^p}$
     (`eLpNorm_eProductRadialization_le`, `main.tex:217-228`).
2. **Upper bound via Minkowski's integral inequality (`main.tex:235-254`)**:
   - Single-factor unit-ball power integral `setLIntegral_unitBall_koranyiNorm_rpow`
     ($\Omega_Q^{-1} \int_{|z|_h < 1} |z|_h^{-Q/p}\,dz = \frac{p}{p-1}$, `main.tex:248-252`).
   - Product upper bound $\|\mathcal{P}_m(f)\|_{L^p} \le \left(\frac{p}{p-1}\right)^m \|f\|_{L^p}$
     (`eLpNorm_eHeisenbergProductHardyOp_le`).
3. **Extremal power family $f_\varepsilon$ and Theorem 1 (`main.tex:191-196, 255-296`)**:
   - Truncated power test functions `eHardyExtremalWitness` and `hardyExtremalWitness`
     ($f_\varepsilon(x) = \prod_{i=1}^m |x_i|_h^{-Q_i/p + \varepsilon}
     \mathbf{1}_{\{0<|x_i|_h<1\}}$),
   - Exact $L^p$ norm $\|f_\varepsilon\|_{L^p}^p = \prod_{i=1}^m \frac{\omega_{Q_i}}{\varepsilon p}$
     (`lintegral_eHardyExtremalWitness_rpow`, `main.tex:264-266`),
   - Pointwise evaluation of $\mathcal{P}_m(f_\varepsilon)$ on the product unit ball and lower
     bound (`eHeisenbergProductHardyOp_eHardyExtremalWitness_eq_on_unitBall`,
     `lintegral_eHeisenbergProductHardyOp_eHardyExtremalWitness_rpow_ge`, `main.tex:267-285`),
   - **Theorem 1 (`main.tex:191-196`)**: $L^p$-boundedness of $\mathcal{P}_m$ and
     sharp constant $\left(\frac{p}{p-1}\right)^m$ (`sharp_eHeisenbergProductHardyOp_bound`).
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2305_08679

attribute [local instance] instSigmaFiniteVolumeHeisenbergGroupN
  instSigmaFiniteVolumeHeisenbergProduct

/-! ### 1. Product Korányi Polar Coordinates on $\prod_{i=1}^m \mathbb{H}^{n_i}$ -/

section ProductPolarCoordinates

/-- The product of Korányi unit spheres $\prod_{i=1}^m S^{Q_i - 1}$ in
$\mathbb{H}^{n_1} \times \cdots \times \mathbb{H}^{n_m}$. -/
abbrev ProductKoranyiSphere {m : ℕ} (n : Fin m → ℕ) : Type :=
  (i : Fin m) → Metric.sphere (1 : HeisenbergGroupN (n i)) 1

/-- The product of positive radial rays $(0, \infty)^m$. -/
abbrev ProductRadii (m : ℕ) : Type :=
  Fin m → Set.Ioi (0 : ℝ)

/-- The product surface measure $\bigotimes_{i=1}^m \sigma_{n_i}$ on `ProductKoranyiSphere n`. -/
noncomputable def productSphereMeasure {m : ℕ} (n : Fin m → ℕ) :
    Measure (ProductKoranyiSphere n) :=
  Measure.pi fun i ↦ HeisenbergGroupN.koranyiSurfaceMeasure (n i)

theorem productSphereMeasure_def {m : ℕ} (n : Fin m → ℕ) :
    productSphereMeasure n =
      Measure.pi fun i ↦ HeisenbergGroupN.koranyiSurfaceMeasure (n i) := by rfl

instance instIsFiniteMeasureProductSphereMeasure {m : ℕ} (n : Fin m → ℕ) :
    IsFiniteMeasure (productSphereMeasure n) := by
  rw [productSphereMeasure_def]
  infer_instance

instance instSigmaFiniteProductSphereMeasure {m : ℕ} (n : Fin m → ℕ) :
    SigmaFinite (productSphereMeasure n) :=
  inferInstance

/-- Total mass of `productSphereMeasure n`:
$\prod_{i=1}^m \omega_{Q_i} = \prod_{i=1}^m Q_i \Omega_{Q_i}$. -/
theorem productSphereMeasure_univ {m : ℕ} (n : Fin m → ℕ) :
    productSphereMeasure n Set.univ =
      ∏ i : Fin m,
        (HeisenbergGroupN.homDimNat (n i) : ℝ≥0∞) *
          HeisenbergGroupN.unitKoranyiBallVol (n i) := by
  have huniv : (Set.univ : Set (ProductKoranyiSphere n)) =
      Set.pi Set.univ (fun _ ↦ Set.univ) := by
    ext; simp
  rw [productSphereMeasure_def, huniv, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact HeisenbergGroupN.koranyiSurfaceMeasure_univ (n i)

theorem productSphereMeasure_univ_ne_zero {m : ℕ} (n : Fin m → ℕ) :
    productSphereMeasure n Set.univ ≠ 0 := by
  have huniv : (Set.univ : Set (ProductKoranyiSphere n)) =
      Set.pi Set.univ (fun _ ↦ Set.univ) := by
    ext; simp
  rw [productSphereMeasure_def, huniv, Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (HeisenbergGroupN.koranyiSurfaceMeasure_pos (n i)).ne'

theorem productSphereMeasure_univ_pos {m : ℕ} (n : Fin m → ℕ) :
    0 < productSphereMeasure n Set.univ :=
  pos_iff_ne_zero.mpr (productSphereMeasure_univ_ne_zero n)

theorem productSphereMeasure_univ_lt_top {m : ℕ} (n : Fin m → ℕ) :
    productSphereMeasure n Set.univ < ∞ :=
  measure_lt_top (productSphereMeasure n) Set.univ

theorem productSphereMeasure_univ_ne_top {m : ℕ} (n : Fin m → ℕ) :
    productSphereMeasure n Set.univ ≠ ∞ :=
  (productSphereMeasure_univ_lt_top n).ne

/-- Real total mass of `productSphereMeasure n` equals $\prod_{i=1}^m \omega_{Q_i}$. -/
theorem productSphereMeasure_real_univ {m : ℕ} (n : Fin m → ℕ) :
    (productSphereMeasure n).real Set.univ =
      ∏ i : Fin m, HeisenbergGroupN.koranyiSphereArea (n i) := by
  have huniv : (Set.univ : Set (ProductKoranyiSphere n)) =
      Set.pi Set.univ (fun _ ↦ Set.univ) := by
    ext; simp
  rw [Measure.real, productSphereMeasure_def, huniv, Measure.pi_pi,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [HeisenbergGroupN.koranyiSphereArea_def, Measure.real]

/-- The product radial measure $\bigotimes_{i=1}^m r_i^{2 n_i + 1}\,dr_i$ on `ProductRadii m`. -/
noncomputable def productRadialMeasure {m : ℕ} (n : Fin m → ℕ) :
    Measure (ProductRadii m) :=
  Measure.pi fun i ↦ Measure.volumeIoiPow (2 * n i + 1)

theorem productRadialMeasure_def {m : ℕ} (n : Fin m → ℕ) :
    productRadialMeasure n =
      Measure.pi fun i ↦ Measure.volumeIoiPow (2 * n i + 1) := by rfl

private local instance instSigmaFiniteVolumeIoiPow (k : ℕ) :
    SigmaFinite (Measure.volumeIoiPow k) :=
  (Measure.finiteSpanningSetsIn_volumeIoiPow_range_Iio k).sigmaFinite

instance instSigmaFiniteProductRadialMeasure {m : ℕ} (n : Fin m → ℕ) :
    SigmaFinite (productRadialMeasure n) := by
  rw [productRadialMeasure_def]
  infer_instance

/-- The product Korányi polar coordinate map
$(\xi, r) \mapsto (\delta_{r_1} \xi_1, \dots, \delta_{r_m} \xi_m)$. -/
def productPolarMap {m : ℕ} (n : Fin m → ℕ)
    (p : ProductKoranyiSphere n × ProductRadii m) : HeisenbergProduct n :=
  fun i ↦ HeisenbergGroupN.dilation (p.2 i : ℝ) (p.1 i : HeisenbergGroupN (n i))

@[simp, grind =]
theorem productPolarMap_apply {m : ℕ} (n : Fin m → ℕ)
    (p : ProductKoranyiSphere n × ProductRadii m) (i : Fin m) :
    productPolarMap n p i =
      HeisenbergGroupN.dilation (p.2 i : ℝ) (p.1 i : HeisenbergGroupN (n i)) := by rfl

theorem continuous_productPolarMap {m : ℕ} (n : Fin m → ℕ) :
    Continuous (productPolarMap n) := by
  rw [show productPolarMap n =
      fun (p : ProductKoranyiSphere n × ProductRadii m) (i : Fin m) ↦
        HeisenbergGroupN.dilation (p.2 i : ℝ) (p.1 i : HeisenbergGroupN (n i)) from rfl]
  refine continuous_pi fun i ↦ ?_
  have hr : Continuous (fun p : ProductKoranyiSphere n × ProductRadii m ↦ (p.2 i : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hξ : Continuous (fun p : ProductKoranyiSphere n × ProductRadii m ↦
      (p.1 i : HeisenbergGroupN (n i))) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  exact HeisenbergGroupN.continuous_dilation_prod.comp (hr.prodMk hξ)

theorem measurable_productPolarMap {m : ℕ} (n : Fin m → ℕ) :
    Measurable (productPolarMap n) :=
  (continuous_productPolarMap n).measurable

theorem koranyiNorm_productPolarMap {m : ℕ} (n : Fin m → ℕ)
    (p : ProductKoranyiSphere n × ProductRadii m) (i : Fin m) :
    HeisenbergGroupN.koranyiNorm (productPolarMap n p i) = (p.2 i : ℝ) := by
  have hnorm1 : HeisenbergGroupN.koranyiNorm (p.1 i : HeisenbergGroupN (n i)) = 1 := by
    have hmem := mem_sphere.mp (p.1 i).2
    simp only [HeisenbergGroupN.dist_eq, inv_one, one_mul] at hmem
    exact hmem
  rw [productPolarMap_apply, HeisenbergGroupN.koranyiNorm_dilation,
    abs_of_pos (p.2 i).2, hnorm1, mul_one]

theorem productPolarMap_ne_one {m : ℕ} (n : Fin m → ℕ)
    (p : ProductKoranyiSphere n × ProductRadii m) (i : Fin m) :
    productPolarMap n p i ≠ 1 := by
  intro h
  have h0 : HeisenbergGroupN.koranyiNorm (productPolarMap n p i) = 0 := by
    rw [h, HeisenbergGroupN.koranyiNorm_one]
  rw [koranyiNorm_productPolarMap] at h0
  exact (p.2 i).2.ne' h0

/-- **Product Korányi polar measure preservation**:
`productPolarMap n` pushes `(productSphereMeasure n).prod (productRadialMeasure n)` forward to
the product Haar measure `volume` on `HeisenbergProduct n`. -/
theorem measurePreserving_productPolarMap {m : ℕ} (n : Fin m → ℕ) :
    MeasurePreserving (productPolarMap n)
      ((productSphereMeasure n).prod (productRadialMeasure n))
      (volume : Measure (HeisenbergProduct n)) := by
  refine ⟨measurable_productPolarMap n, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_productPolarMap n) (MeasurableSet.univ_pi hs),
    ← lintegral_indicator_one ((MeasurableSet.univ_pi hs).preimage (measurable_productPolarMap n))]
  have hind : ((productPolarMap n ⁻¹' Set.pi Set.univ s).indicator
      (1 : ProductKoranyiSphere n × ProductRadii m → ℝ≥0∞)) =
      fun p ↦ ∏ i : Fin m, (s i).indicator 1
        (HeisenbergGroupN.dilation (p.2 i : ℝ) (p.1 i : HeisenbergGroupN (n i))) := by
    ext p
    by_cases hp : ∀ i : Fin m,
        HeisenbergGroupN.dilation (p.2 i : ℝ) (p.1 i : HeisenbergGroupN (n i)) ∈ s i
    · have hmem : p ∈ productPolarMap n ⁻¹' Set.pi Set.univ s := by
        simpa [productPolarMap_apply] using hp
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (hp i), Pi.one_apply]
    · have hnmem : p ∉ productPolarMap n ⁻¹' Set.pi Set.univ s := by
        simpa [productPolarMap_apply] using hp
      rw [Set.indicator_of_notMem hnmem]
      push Not at hp
      rcases hp with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi 1)
  have hm_prod : Measurable (fun p : ProductKoranyiSphere n × ProductRadii m ↦
      ∏ i : Fin m, (s i).indicator (1 : HeisenbergGroupN (n i) → ℝ≥0∞)
        (HeisenbergGroupN.dilation (p.2 i : ℝ) (p.1 i : HeisenbergGroupN (n i)))) := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    exact (measurable_one.indicator (hs i)).comp
      ((continuous_apply i).comp (continuous_productPolarMap n)).measurable
  rw [hind, lintegral_prod_symm _ hm_prod.aemeasurable]
  have hinner : ∀ r : ProductRadii m,
      (∫⁻ ξ : ProductKoranyiSphere n,
        ∏ i : Fin m, (s i).indicator 1
          (HeisenbergGroupN.dilation (r i : ℝ) (ξ i : HeisenbergGroupN (n i)))
        ∂productSphereMeasure n) =
      ∏ i : Fin m, ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN (n i)) 1,
        (s i).indicator 1 (HeisenbergGroupN.dilation (r i : ℝ) (ω : HeisenbergGroupN (n i)))
        ∂HeisenbergGroupN.koranyiSurfaceMeasure (n i) := fun r ↦ by
    rw [productSphereMeasure_def]
    refine TauCeti.lintegral_fintype_prod_eq_prod
      (fun i ↦ HeisenbergGroupN.koranyiSurfaceMeasure (n i))
      (f := fun i (ω : Metric.sphere (1 : HeisenbergGroupN (n i)) 1) ↦
        (s i).indicator 1 (HeisenbergGroupN.dilation (r i : ℝ) (ω : HeisenbergGroupN (n i))))
      fun i ↦ ?_
    exact (measurable_one.indicator (hs i)).comp
      (HeisenbergGroupN.continuous_dilation_prod.measurable.comp
        (measurable_const.prodMk measurable_subtype_coe))
  simp_rw [hinner]
  rw [productRadialMeasure_def, TauCeti.lintegral_fintype_prod_eq_prod
    (fun i ↦ Measure.volumeIoiPow (2 * n i + 1))
    (f := fun i (ri : Set.Ioi (0 : ℝ)) ↦
      ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN (n i)) 1,
        (s i).indicator 1 (HeisenbergGroupN.dilation (ri : ℝ) (ω : HeisenbergGroupN (n i)))
        ∂HeisenbergGroupN.koranyiSurfaceMeasure (n i)) ?_]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.lintegral_volumeIoiPow (2 * n i + 1) (fun r ↦
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN (n i)) 1,
          (s i).indicator 1 (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN (n i)))
          ∂HeisenbergGroupN.koranyiSurfaceMeasure (n i)),
      ← HeisenbergGroupN.lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface
        (measurable_one.indicator (hs i)),
      lintegral_indicator_one (hs i)]
  · intro i
    have hm_i : Measurable (fun p : Set.Ioi (0 : ℝ) ×
        Metric.sphere (1 : HeisenbergGroupN (n i)) 1 ↦
        (s i).indicator (1 : HeisenbergGroupN (n i) → ℝ≥0∞)
          (HeisenbergGroupN.dilation (p.1 : ℝ) (p.2 : HeisenbergGroupN (n i)))) :=
      (measurable_one.indicator (hs i)).comp
        (HeisenbergGroupN.continuous_dilation_prod.measurable.comp
          ((measurable_subtype_coe.comp measurable_fst).prodMk
            (measurable_subtype_coe.comp measurable_snd)))
    exact hm_i.lintegral_prod_right'

/-- Almost every point $x \in \prod_{i=1}^m \mathbb{H}^{n_i}$ has $x_i \neq 1$ in every factor. -/
theorem ae_forall_ne_one {m : ℕ} (n : Fin m → ℕ) :
    ∀ᵐ x : HeisenbergProduct n ∂volume, ∀ i : Fin m, x i ≠ 1 := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : HeisenbergProduct n | ¬ ∀ i : Fin m, x i ≠ 1} := by
    have heq : {x : HeisenbergProduct n | ¬ ∀ i : Fin m, x i ≠ 1} =
        ⋃ i : Fin m, (fun x : HeisenbergProduct n ↦ x i) ⁻¹' {1} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton 1).preimage (measurable_pi_apply i)
  rw [← (measurePreserving_productPolarMap n).measure_preimage hmeas.nullMeasurableSet]
  have hempty : productPolarMap n ⁻¹' {x : HeisenbergProduct n | ¬ ∀ i : Fin m, x i ≠ 1} = ∅ := by
    ext p
    simp only [mem_preimage, Set.mem_ofPred, not_forall, not_not, mem_empty_iff_false, iff_false,
      not_exists]
    exact productPolarMap_ne_one n p
  rw [hempty, measure_empty]

/-- **Product Korányi polar Tonelli formula**:
for any measurable $f : \prod_{i=1}^m \mathbb{H}^{n_i} \to [0, \infty]$,
$$\int_{\prod \mathbb{H}^{n_i}}^- f(x)\,dx =
  \int_{r \in (0, \infty)^m}^- \left(\int_{\xi \in \prod S^{Q_i-1}}^-
    f(\delta_{r_1}\xi_1, \dots, \delta_{r_m}\xi_m)\,d\sigma(\xi)\right) d\nu(r).$$ -/
theorem lintegral_eq_lintegral_productRadii_lintegral_productSphere
    {m : ℕ} {n : Fin m → ℕ} {f : HeisenbergProduct n → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x : HeisenbergProduct n, f x =
      ∫⁻ r : ProductRadii m,
        (∫⁻ ξ : ProductKoranyiSphere n,
          f (productPolarMap n (ξ, r)) ∂productSphereMeasure n)
        ∂productRadialMeasure n := by
  rw [← (measurePreserving_productPolarMap n).lintegral_comp hf]
  exact lintegral_prod_symm (fun p ↦ f (productPolarMap n p))
    (hf.comp (measurable_productPolarMap n)).aemeasurable

/-- Continuity of the Korányi norm on `HeisenbergGroupN d`. -/
theorem continuous_koranyiNorm_heisenberg (d : ℕ) :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN d → ℝ) := by
  have h : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN d → ℝ) =
      fun η ↦ dist η 1 := by
    ext η
    simp [HeisenbergGroupN.dist_eq]
  rw [h]
  exact continuous_id.dist continuous_const

/-- Measurability of the Korányi norm on `HeisenbergGroupN d`. -/
theorem measurable_koranyiNorm_heisenberg (d : ℕ) :
    Measurable (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN d → ℝ) :=
  (continuous_koranyiNorm_heisenberg d).measurable

/-- Product Tonelli factorization on `HeisenbergProduct n`. -/
theorem lintegral_heisenbergProduct_prod_eq_prod {m : ℕ} {n : Fin m → ℕ}
    {f : ∀ i : Fin m, HeisenbergGroupN (n i) → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : HeisenbergProduct n, ∏ i : Fin m, f i (x i) =
      ∏ i : Fin m, ∫⁻ x : HeisenbergGroupN (n i), f i x :=
  TauCeti.lintegral_fintype_prod_eq_prod
    (α := fun i ↦ HeisenbergGroupN (n i))
    (fun i ↦ (volume : Measure (HeisenbergGroupN (n i)))) hf

end ProductPolarCoordinates

/-! ### 2. Product Radialization $g_f$ (`main.tex:199-234`) -/

section ProductRadialization

/-- **Product radialization $g_f$ (`main.tex:199-201`, extended-nonnegative form)**:
$$g_f(x) = \left(\prod_{i=1}^m \frac{1}{\omega_{Q_i}}\right)
  \int_{|\xi_1|_h = 1} \cdots \int_{|\xi_m|_h = 1}
    f(\delta_{|x_1|_h} \xi_1, \dots, \delta_{|x_m|_h} \xi_m)\,d\xi_1\cdots d\xi_m.$$ -/
noncomputable def eProductRadialization {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) : ℝ≥0∞ :=
  (productSphereMeasure n Set.univ)⁻¹ *
    ∫⁻ ξ : ProductKoranyiSphere n,
      f (fun i ↦ HeisenbergGroupN.dilation
        (HeisenbergGroupN.koranyiNorm (x i)) (ξ i : HeisenbergGroupN (n i)))
      ∂productSphereMeasure n

theorem eProductRadialization_def {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) (x : HeisenbergProduct n) :
    eProductRadialization f x =
      (productSphereMeasure n Set.univ)⁻¹ *
        ∫⁻ ξ : ProductKoranyiSphere n,
          f (fun i ↦ HeisenbergGroupN.dilation
            (HeisenbergGroupN.koranyiNorm (x i)) (ξ i : HeisenbergGroupN (n i)))
          ∂productSphereMeasure n := by rfl

/-- **Product radialization $g_f$ (`main.tex:199-201`, real-valued Bochner form)**. -/
noncomputable def productRadialization {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) : ℝ :=
  (∏ i : Fin m, (HeisenbergGroupN.koranyiSphereArea (n i))⁻¹) *
    ∫ ξ : ProductKoranyiSphere n,
      f (fun i ↦ HeisenbergGroupN.dilation
        (HeisenbergGroupN.koranyiNorm (x i)) (ξ i : HeisenbergGroupN (n i)))
      ∂productSphereMeasure n

theorem productRadialization_def {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ) (x : HeisenbergProduct n) :
    productRadialization f x =
      (∏ i : Fin m, (HeisenbergGroupN.koranyiSphereArea (n i))⁻¹) *
        ∫ ξ : ProductKoranyiSphere n,
          f (fun i ↦ HeisenbergGroupN.dilation
            (HeisenbergGroupN.koranyiNorm (x i)) (ξ i : HeisenbergGroupN (n i)))
          ∂productSphereMeasure n := by rfl

/-- Coordinatewise radiality of `eProductRadialization f` (`main.tex:201-202`):
$g_f(x)$ depends only on $(|x_1|_h, \dots, |x_m|_h)$. -/
theorem eProductRadialization_eq_of_koranyiNorm_eq {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) {x y : HeisenbergProduct n}
    (hxy : ∀ i : Fin m,
      HeisenbergGroupN.koranyiNorm (x i) = HeisenbergGroupN.koranyiNorm (y i)) :
    eProductRadialization f x = eProductRadialization f y := by
  simp only [eProductRadialization_def, hxy]

/-- Coordinatewise radiality of `productRadialization f` (`main.tex:201-202`). -/
theorem productRadialization_eq_of_koranyiNorm_eq {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ) {x y : HeisenbergProduct n}
    (hxy : ∀ i : Fin m,
      HeisenbergGroupN.koranyiNorm (x i) = HeisenbergGroupN.koranyiNorm (y i)) :
    productRadialization f x = productRadialization f y := by
  simp only [productRadialization_def, hxy]

/-- **Dilation-norm symmetry of $g_f$ (`main.tex:241-243`)**:
for all $x, z \in \prod_{i=1}^m \mathbb{H}^{n_i}$,
$$g_f(\delta_{|x_1|_h} z_1, \dots, \delta_{|x_m|_h} z_m) =
  g_f(\delta_{|z_1|_h} x_1, \dots, \delta_{|z_m|_h} x_m).$$ -/
theorem eProductRadialization_productDilation_comm {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) (x z : HeisenbergProduct n) :
    eProductRadialization f
      (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (x i)) z) =
    eProductRadialization f
      (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) := by
  refine eProductRadialization_eq_of_koranyiNorm_eq f fun i ↦ ?_
  simp only [productDilation_apply, HeisenbergGroupN.koranyiNorm_dilation,
    abs_of_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _), mul_comm]

/-- Evaluate `eProductRadialization f` at polar coordinates `productPolarMap n (ξ, r)`. -/
@[simp, grind =]
theorem eProductRadialization_productPolarMap {m : ℕ} {n : Fin m → ℕ}
    (f : HeisenbergProduct n → ℝ≥0∞) (ξ : ProductKoranyiSphere n) (r : ProductRadii m) :
    eProductRadialization f (productPolarMap n (ξ, r)) =
      (productSphereMeasure n Set.univ)⁻¹ *
        ∫⁻ ω : ProductKoranyiSphere n,
          f (productPolarMap n (ω, r)) ∂productSphereMeasure n := by
  rw [eProductRadialization_def]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  congr 1
  funext i
  rw [koranyiNorm_productPolarMap, productPolarMap_apply]

/-- Measurability of `eProductRadialization f` for measurable $f$. -/
theorem measurable_eProductRadialization {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f) :
    Measurable (eProductRadialization f) := by
  rw [show eProductRadialization f = fun x ↦
      (productSphereMeasure n Set.univ)⁻¹ *
        ∫⁻ ξ : ProductKoranyiSphere n,
          f (fun i ↦ HeisenbergGroupN.dilation
            (HeisenbergGroupN.koranyiNorm (x i)) (ξ i : HeisenbergGroupN (n i)))
          ∂productSphereMeasure n from rfl]
  refine measurable_const.mul ?_
  have hm_joint : Measurable (fun p : HeisenbergProduct n × ProductKoranyiSphere n ↦
      f (fun i ↦ HeisenbergGroupN.dilation
        (HeisenbergGroupN.koranyiNorm (p.1 i)) (p.2 i : HeisenbergGroupN (n i)))) := by
    refine hf.comp (Measurable.of_eval fun i ↦ ?_)
    have hr : Measurable (fun p : HeisenbergProduct n × ProductKoranyiSphere n ↦
        HeisenbergGroupN.koranyiNorm (p.1 i)) :=
      (measurable_koranyiNorm_heisenberg (n i)).comp
        ((measurable_pi_apply i).comp measurable_fst)
    have hξ : Measurable (fun p : HeisenbergProduct n × ProductKoranyiSphere n ↦
        (p.2 i : HeisenbergGroupN (n i))) :=
      measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)
    exact HeisenbergGroupN.continuous_dilation_prod.measurable.comp (hr.prodMk hξ)
  exact hm_joint.lintegral_prod_right'

/-- **Ball integral invariance under product radialization (`main.tex:203-214`)**:
$$\int_{y \in \prod_{i=1}^m B(1, |x_i|_h)}^- g_f(y)\,dy =
  \int_{y \in \prod_{i=1}^m B(1, |x_i|_h)}^- f(y)\,dy.$$ -/
theorem setLIntegral_heisenbergProductBall_eProductRadialization {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f) (x : HeisenbergProduct n) :
    ∫⁻ y in heisenbergProductBall n x, eProductRadialization f y =
      ∫⁻ y in heisenbergProductBall n x, f y := by
  have hm_ind_g : Measurable
      ((heisenbergProductBall n x).indicator (eProductRadialization f)) :=
    (measurable_eProductRadialization hf).indicator (measurableSet_heisenbergProductBall n x)
  have hm_ind_f : Measurable ((heisenbergProductBall n x).indicator f) :=
    hf.indicator (measurableSet_heisenbergProductBall n x)
  rw [← lintegral_indicator (measurableSet_heisenbergProductBall n x),
    ← lintegral_indicator (measurableSet_heisenbergProductBall n x),
    ← (measurePreserving_productPolarMap n).lintegral_comp hm_ind_g,
    ← (measurePreserving_productPolarMap n).lintegral_comp hm_ind_f,
    lintegral_prod_symm
      (fun p ↦ (heisenbergProductBall n x).indicator (eProductRadialization f)
        (productPolarMap n p))
      (hm_ind_g.comp (measurable_productPolarMap n)).aemeasurable,
    lintegral_prod_symm
      (fun p ↦ (heisenbergProductBall n x).indicator f (productPolarMap n p))
      (hm_ind_f.comp (measurable_productPolarMap n)).aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : ∀ i : Fin m, (r i : ℝ) < HeisenbergGroupN.koranyiNorm (x i)
  · have hmem : ∀ ξ : ProductKoranyiSphere n,
        productPolarMap n (ξ, r) ∈ heisenbergProductBall n x := fun ξ ↦ by
      rw [mem_heisenbergProductBall_iff]
      intro i
      rw [koranyiNorm_productPolarMap]
      exact hr i
    have hL : (∫⁻ ξ : ProductKoranyiSphere n,
        (heisenbergProductBall n x).indicator (eProductRadialization f)
          (productPolarMap n (ξ, r)) ∂productSphereMeasure n) =
        ∫⁻ ξ : ProductKoranyiSphere n,
          ((productSphereMeasure n Set.univ)⁻¹ *
            ∫⁻ ω : ProductKoranyiSphere n,
              f (productPolarMap n (ω, r)) ∂productSphereMeasure n)
          ∂productSphereMeasure n := by
      refine lintegral_congr fun ξ ↦ ?_
      rw [Set.indicator_of_mem (hmem ξ), eProductRadialization_productPolarMap]
    have hR : (∫⁻ ξ : ProductKoranyiSphere n,
        (heisenbergProductBall n x).indicator f
          (productPolarMap n (ξ, r)) ∂productSphereMeasure n) =
        ∫⁻ ω : ProductKoranyiSphere n,
          f (productPolarMap n (ω, r)) ∂productSphereMeasure n := by
      refine lintegral_congr fun ω ↦ Set.indicator_of_mem (hmem ω) f
    rw [hL, hR, lintegral_const,
      mul_comm ((productSphereMeasure n Set.univ)⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel (productSphereMeasure_univ_ne_zero n)
        (productSphereMeasure_univ_ne_top n),
      mul_one]
  · have hnmem : ∀ ξ : ProductKoranyiSphere n,
        productPolarMap n (ξ, r) ∉ heisenbergProductBall n x := fun ξ h ↦
      hr fun i ↦ by
        have hi := (mem_heisenbergProductBall_iff.mp h) i
        rwa [koranyiNorm_productPolarMap] at hi
    simp [Set.indicator_of_notMem (hnmem _)]

/-- **Invariance of $\mathcal{P}_m$ under radialization (`main.tex:203-215`)**:
$$\mathcal{P}_m(g_f)(x) = \mathcal{P}_m(f)(x).$$ -/
theorem eHeisenbergProductHardyOp_eProductRadialization {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f) (x : HeisenbergProduct n) :
    eHeisenbergProductHardyOp (eProductRadialization f) x =
      eHeisenbergProductHardyOp f x := by
  rw [eHeisenbergProductHardyOp_def, eHeisenbergProductHardyOp_def,
    setLIntegral_heisenbergProductBall_eProductRadialization hf x]

/-- **$L^p$ power integral contraction of radialization (`main.tex:217-227`)**:
for $1 \le p < \infty$,
$$\int_{\prod \mathbb{H}^{n_i}}^- g_f(x)^p\,dx \le \int_{\prod \mathbb{H}^{n_i}}^- f(x)^p\,dx.$$ -/
theorem lintegral_eProductRadialization_rpow_le {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x : HeisenbergProduct n, (eProductRadialization f x) ^ p ≤
      ∫⁻ x : HeisenbergProduct n, (f x) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hm_g : Measurable (fun x : HeisenbergProduct n ↦ (eProductRadialization f x) ^ p) :=
    (measurable_eProductRadialization hf).pow_const p
  have hm_f : Measurable (fun x : HeisenbergProduct n ↦ (f x) ^ p) :=
    hf.pow_const p
  rw [← (measurePreserving_productPolarMap n).lintegral_comp hm_g,
    ← (measurePreserving_productPolarMap n).lintegral_comp hm_f,
    lintegral_prod_symm
      (fun q ↦ (eProductRadialization f (productPolarMap n q)) ^ p)
      (hm_g.comp (measurable_productPolarMap n)).aemeasurable,
    lintegral_prod_symm
      (fun q ↦ (f (productPolarMap n q)) ^ p)
      (hm_f.comp (measurable_productPolarMap n)).aemeasurable]
  refine lintegral_mono fun r ↦ ?_
  let S : ℝ≥0∞ := productSphereMeasure n Set.univ
  have hS0 : S ≠ 0 := productSphereMeasure_univ_ne_zero n
  have hStop : S ≠ ∞ := productSphereMeasure_univ_ne_top n
  have hconst : (∫⁻ ξ : ProductKoranyiSphere n,
      (eProductRadialization f (productPolarMap n (ξ, r))) ^ p ∂productSphereMeasure n) =
      (S⁻¹ * ∫⁻ ω : ProductKoranyiSphere n,
        f (productPolarMap n (ω, r)) ∂productSphereMeasure n) ^ p * S := by
    simp only [eProductRadialization_productPolarMap]
    rw [lintegral_const]
  rw [hconst, ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_right_comm]
  have hholder := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := productSphereMeasure n) (u := fun ω ↦ f (productPolarMap n (ω, r))) hp
  calc (S⁻¹) ^ p * S *
        (∫⁻ ω : ProductKoranyiSphere n,
          f (productPolarMap n (ω, r)) ∂productSphereMeasure n) ^ p
      ≤ (S⁻¹) ^ p * S *
          (S ^ (p - 1) * ∫⁻ ω : ProductKoranyiSphere n,
            (f (productPolarMap n (ω, r))) ^ p ∂productSphereMeasure n) :=
        mul_le_mul' le_rfl hholder
    _ = ((S⁻¹) ^ p * (S * S ^ (p - 1))) *
          ∫⁻ ω : ProductKoranyiSphere n,
            (f (productPolarMap n (ω, r))) ^ p ∂productSphereMeasure n := by
        ring
    _ = ∫⁻ ω : ProductKoranyiSphere n,
          (f (productPolarMap n (ω, r))) ^ p ∂productSphereMeasure n := by
        have hSp : S * S ^ (p - 1) = S ^ p := by
          have h1 : p = 1 + (p - 1) := by ring
          conv_rhs => rw [h1, ENNReal.rpow_add 1 (p - 1) hS0 hStop, ENNReal.rpow_one]
        rw [hSp, ← ENNReal.mul_rpow_of_nonneg _ _ hp0,
          ENNReal.inv_mul_cancel hS0 hStop, ENNReal.one_rpow, one_mul]

/-- **$L^p$ norm contraction of radialization (`main.tex:217-228`)**:
for $1 \le p < \infty$, $\|g_f\|_{L^p} \le \|f\|_{L^p}$. -/
theorem eLpNorm_eProductRadialization_le {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (eProductRadialization f) p volume ≤ eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_real : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hptop hp1
  have hmg : AEMeasurable (eProductRadialization f) volume :=
    (measurable_eProductRadialization hf).aemeasurable
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hmg,
    TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hf.aemeasurable]
  exact ENNReal.rpow_le_rpow
    (lintegral_eProductRadialization_rpow_le hf hp_real) (by positivity)

/-- **Reduction inequality (`main.tex:229-234`)**:
$$\|\mathcal{P}_m(g_f)\|_{L^p} = \|\mathcal{P}_m(f)\|_{L^p} \quad \text{and} \quad
  \|g_f\|_{L^p} \le \|f\|_{L^p}.$$ -/
theorem eLpNorm_eHeisenbergProductHardyOp_eProductRadialization {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (eHeisenbergProductHardyOp (eProductRadialization f)) p volume =
      eLpNorm (eHeisenbergProductHardyOp f) p volume := by
  congr 1
  ext x
  exact eHeisenbergProductHardyOp_eProductRadialization hf x

end ProductRadialization

/-! ### 3. Upper Bound via Minkowski's Integral Inequality (`main.tex:235-254`) -/

section UpperBound

/-- **Single-factor Korányi unit-ball power integral (`main.tex:248-252`)**:
for $d \in \mathbb{N}$ with $Q = 2d + 2$ and $1 < p$,
$$\int_{|z|_h < 1}^- |z|_h^{-Q / p}\,dz = \Omega_Q \cdot \frac{p}{p - 1}.$$ -/
theorem setLIntegral_unitBall_koranyiNorm_rpow (d : ℕ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ z in Metric.ball (1 : HeisenbergGroupN d) 1,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm z ^ (-(2 * (d : ℝ) + 2) / p)) =
      HeisenbergGroupN.unitKoranyiBallVol d * ENNReal.ofReal (p / (p - 1)) := by
  have hm : Measurable (fun z : HeisenbergGroupN d ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm z ^ (-(2 * (d : ℝ) + 2) / p))) :=
    ((measurable_koranyiNorm_heisenberg d).pow_const _).ennreal_ofReal
  rw [HeisenbergGroupN.setLIntegral_ball_eq_lintegral_Ioo hm 1]
  have hQ_pos : 0 < 2 * (d : ℝ) + 2 := by positivity
  have hp_pos : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r ^ (2 * d + 1)) *
        (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN d) 1,
          ENNReal.ofReal
            (HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d)) ^
              (-(2 * (d : ℝ) + 2) / p))
          ∂HeisenbergGroupN.koranyiSurfaceMeasure d) =
      ((HeisenbergGroupN.homDimNat d : ℝ≥0∞) * HeisenbergGroupN.unitKoranyiBallVol d) *
        ENNReal.ofReal (r ^ ((2 * (d : ℝ) + 1) + (-(2 * (d : ℝ) + 2) / p))) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hcongr : (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN d) 1,
        ENNReal.ofReal
          (HeisenbergGroupN.koranyiNorm (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d)) ^
            (-(2 * (d : ℝ) + 2) / p))
        ∂HeisenbergGroupN.koranyiSurfaceMeasure d) =
        ENNReal.ofReal (r ^ (-(2 * (d : ℝ) + 2) / p)) *
          ((HeisenbergGroupN.homDimNat d : ℝ≥0∞) * HeisenbergGroupN.unitKoranyiBallVol d) := by
      have hω : ∀ ω : Metric.sphere (1 : HeisenbergGroupN d) 1,
          HeisenbergGroupN.koranyiNorm
            (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d)) = r := by
        intro ω
        have h1 : HeisenbergGroupN.koranyiNorm (ω : HeisenbergGroupN d) = 1 := by
          have hmem := mem_sphere.mp ω.2
          simp only [HeisenbergGroupN.dist_eq, inv_one, one_mul] at hmem
          exact hmem
        rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr0, h1, mul_one]
      simp_rw [hω, lintegral_const, HeisenbergGroupN.koranyiSurfaceMeasure_univ]
    rw [hcongr, ← mul_assoc, mul_comm (_ * _),
      ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    congr 1
    congr 1
    rw [← Real.rpow_natCast r (2 * d + 1), ← Real.rpow_add hr0]
    push_cast
    ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul _ ((measurable_id'.pow_const _).ennreal_ofReal)]
  have hs : -1 < (2 * (d : ℝ) + 1) + -(2 * (d : ℝ) + 2) / p := by
    have h1 : -(2 * (d : ℝ) + 2) < -(2 * (d : ℝ) + 2) / p := by
      rw [lt_div_iff₀ hp_pos]
      nlinarith
    linarith
  rw [TauCeti.lintegral_ofReal_rpow_Ioo hs zero_le_one, Real.one_rpow]
  have hcast : (HeisenbergGroupN.homDimNat d : ℝ≥0∞) =
      ENNReal.ofReal (2 * (d : ℝ) + 2) := by
    change ((2 * d + 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (d : ℝ) + 2)
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [hcast, mul_comm (ENNReal.ofReal (2 * (d : ℝ) + 2)), mul_assoc,
    ← ENNReal.ofReal_mul hQ_pos.le]
  congr 2
  have hden : (2 * (d : ℝ) + 1) + -(2 * (d : ℝ) + 2) / p + 1 =
      (2 * (d : ℝ) + 2) * (p - 1) / p := by
    field_simp [hp_pos.ne']
    ring
  rw [hden]
  field_simp [hQ_pos.ne', hp_pos.ne', hp_sub.ne']

/-- Normalized single-factor unit-ball power integral (`main.tex:248-252`):
$$\Omega_Q^{-1} \int_{|z|_h < 1}^- |z|_h^{-Q/p}\,dz = \frac{p}{p - 1}.$$ -/
theorem inv_unitKoranyiBallVol_mul_setLIntegral_unitBall_rpow (d : ℕ) {p : ℝ} (hp : 1 < p) :
    (HeisenbergGroupN.unitKoranyiBallVol d)⁻¹ *
      (∫⁻ z in Metric.ball (1 : HeisenbergGroupN d) 1,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm z ^ (-(2 * (d : ℝ) + 2) / p))) =
      ENNReal.ofReal (p / (p - 1)) := by
  rw [setLIntegral_unitBall_koranyiNorm_rpow d hp, ← mul_assoc,
    ENNReal.inv_mul_cancel (HeisenbergGroupN.unitKoranyiBallVol_pos d).ne'
      (HeisenbergGroupN.unitKoranyiBallVol_lt_top d).ne,
    one_mul]

/-- **Product unit-ball power integral (`main.tex:247-253`)**:
$$\left(\prod_{i=1}^m \frac{1}{\Omega_{Q_i}}\right)
  \int_{|z_1|_h < 1} \cdots \int_{|z_m|_h < 1}
    \left(\prod_{i=1}^m |z_i|_h^{-Q_i/p}\right) dz_1\cdots dz_m =
  \left(\frac{p}{p - 1}\right)^m.$$ -/
theorem setLIntegral_heisenbergUnitProductBall_koranyiNorm_rpow
    {m : ℕ} (n : Fin m → ℕ) {p : ℝ} (hp : 1 < p) :
    (∏ i : Fin m, (HeisenbergGroupN.unitKoranyiBallVol (n i))⁻¹) *
      (∫⁻ z in heisenbergUnitProductBall n,
        ∏ i : Fin m,
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (z i) ^ (-homDimAt n i / p))) =
      ENNReal.ofReal ((p / (p - 1)) ^ m) := by
  rw [← lintegral_indicator (measurableSet_heisenbergUnitProductBall n)]
  have hind : (heisenbergUnitProductBall n).indicator
      (fun z : HeisenbergProduct n ↦
        ∏ i : Fin m,
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (z i) ^ (-homDimAt n i / p))) =
      fun z : HeisenbergProduct n ↦
        ∏ i : Fin m,
          (Metric.ball (1 : HeisenbergGroupN (n i)) 1).indicator
            (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p)))
            (z i) := by
    ext z
    by_cases hz : ∀ i : Fin m, HeisenbergGroupN.koranyiNorm (z i) < 1
    · have hmem : z ∈ heisenbergUnitProductBall n := mem_heisenbergUnitProductBall_iff.mpr hz
      rw [Set.indicator_of_mem hmem]
      symm
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : z i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 := by simpa using hz i
      exact Set.indicator_of_mem hi _
    · have hnmem : z ∉ heisenbergUnitProductBall n := by
        simpa [mem_heisenbergUnitProductBall_iff] using hz
      rw [Set.indicator_of_notMem hnmem]
      push Not at hz
      rcases hz with ⟨i, hi⟩
      have hni : z i ∉ Metric.ball (1 : HeisenbergGroupN (n i)) 1 := by simpa using hi
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hni _)
  rw [hind, lintegral_heisenbergProduct_prod_eq_prod]
  · rw [← Finset.prod_mul_distrib]
    have hfac : ∀ i : Fin m,
        (HeisenbergGroupN.unitKoranyiBallVol (n i))⁻¹ *
          (∫⁻ a : HeisenbergGroupN (n i),
            (Metric.ball (1 : HeisenbergGroupN (n i)) 1).indicator
              (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p))) a) =
        ENNReal.ofReal (p / (p - 1)) := fun i ↦ by
      rw [lintegral_indicator measurableSet_ball, homDimAt_def]
      exact inv_unitKoranyiBallVol_mul_setLIntegral_unitBall_rpow (n i) hp
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpos : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
    rw [ENNReal.ofReal_pow hpos]
  · intro i
    exact (((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
      measurableSet_ball

/-- **Upper bound for $\mathcal{P}_m$ (`main.tex:235-254`, extended-nonnegative form)**:
for $1 < p < \infty$ and measurable $f : \prod_{i=1}^m \mathbb{H}^{n_i} \to [0, \infty]$,
$$\|\mathcal{P}_m(f)\|_{L^p} \le \left(\frac{p}{p - 1}\right)^m \|f\|_{L^p}.$$ -/
theorem eLpNorm_eHeisenbergProductHardyOp_le {m : ℕ} {n : Fin m → ℕ}
    {f : HeisenbergProduct n → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞) :
    eLpNorm (eHeisenbergProductHardyOp f) p volume ≤
      ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ m) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp
  have hp_pos : 0 < p.toReal := by linarith
  let gf := eProductRadialization f
  have hgf_meas : Measurable gf := measurable_eProductRadialization hf
  rw [← eLpNorm_eHeisenbergProductHardyOp_eProductRadialization hf p]
  let C : ℝ≥0∞ := ∏ i : Fin m, (HeisenbergGroupN.unitKoranyiBallVol (n i))⁻¹
  let μz : Measure (HeisenbergProduct n) := volume.restrict (heisenbergUnitProductBall n)
  have hae_eq : eHeisenbergProductHardyOp gf =ᵐ[volume]
      fun x : HeisenbergProduct n ↦
        C * ∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (x i)) z) ∂μz := by
    filter_upwards [ae_forall_ne_one n] with x hx
    exact eHeisenbergProductHardyOp_eq_unitBall gf hx
  have hae_comm : (fun x : HeisenbergProduct n ↦
      C * ∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (x i)) z) ∂μz) =
      fun x : HeisenbergProduct n ↦
        C * ∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ∂μz := by
    ext x
    congr 1
    refine lintegral_congr fun z ↦ ?_
    exact eProductRadialization_productDilation_comm f x z
  rw [hae_comm] at hae_eq
  rw [eLpNorm_congr_ae hae_eq]
  have hm_kernel : Measurable (fun q : HeisenbergProduct n × HeisenbergProduct n ↦
      gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (q.2 i)) q.1)) := by
    refine hgf_meas.comp (Measurable.of_eval fun i ↦ ?_)
    simp only [productDilation_apply]
    have ht : Measurable (fun q : HeisenbergProduct n × HeisenbergProduct n ↦
        HeisenbergGroupN.koranyiNorm (q.2 i)) :=
      (measurable_koranyiNorm_heisenberg (n i)).comp
        ((measurable_pi_apply i).comp measurable_snd)
    have hx : Measurable (fun q : HeisenbergProduct n × HeisenbergProduct n ↦ q.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact HeisenbergGroupN.continuous_dilation_prod.measurable.comp (ht.prodMk hx)
  have hm_int : Measurable (fun x : HeisenbergProduct n ↦
      ∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ∂μz) :=
    hm_kernel.lintegral_prod_right'
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop (hm_int.const_mul C).aemeasurable]
  have hpull : (∫⁻ x : HeisenbergProduct n,
      (C * ∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ∂μz) ^
        p.toReal) ^ (1 / p.toReal) =
      C * (∫⁻ x : HeisenbergProduct n,
        (∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ∂μz) ^
          p.toReal) ^ (1 / p.toReal) := by
    have hmul : (fun x : HeisenbergProduct n ↦
        (C * ∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ∂μz) ^
          p.toReal) =
        fun x ↦ C ^ p.toReal *
          (∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ∂μz) ^
            p.toReal := by
      ext x
      exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    rw [hmul, lintegral_const_mul _ (hm_int.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  rw [hpull]
  have hmink := TauCeti.lintegral_Lp_lintegral_le
    (μ := (volume : Measure (HeisenbergProduct n))) (ν := μz)
    (f := fun x z ↦ gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x))
    hm_kernel.aemeasurable hp_real.le
  have hz_ae : ∀ᵐ z : HeisenbergProduct n ∂μz,
      (∫⁻ x : HeisenbergProduct n,
        gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ^ p.toReal) ^
        (1 / p.toReal) =
      (∏ i : Fin m,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (z i) ^ (-homDimAt n i / p.toReal))) *
        eLpNorm gf p volume := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_forall_ne_one n] with z hz
    have hpos : ∀ i : Fin m, 0 < HeisenbergGroupN.koranyiNorm (z i) :=
      fun i ↦ HeisenbergGroupN.koranyiNorm_pos_of_ne_one (hz i)
    have hm_dil : Measurable (fun x : HeisenbergProduct n ↦
        gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x)) :=
      hgf_meas.comp (measurable_productDilation _)
    rw [← TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hm_dil.aemeasurable,
      eLpNorm_comp_productDilation hpos gf p]
    simp_rw [ENNReal.toReal_inv, ← div_eq_mul_inv]
  calc C * (∫⁻ x : HeisenbergProduct n,
        (∫⁻ z, gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ∂μz) ^
          p.toReal) ^ (1 / p.toReal)
      ≤ C * ∫⁻ z, (∫⁻ x : HeisenbergProduct n,
          gf (productDilation (fun i ↦ HeisenbergGroupN.koranyiNorm (z i)) x) ^ p.toReal) ^
          (1 / p.toReal) ∂μz :=
        mul_le_mul' le_rfl hmink
    _ = C * ∫⁻ z in heisenbergUnitProductBall n,
          ((∏ i : Fin m,
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (z i) ^ (-homDimAt n i / p.toReal))) *
            eLpNorm gf p volume) := by
        congr 1
        exact lintegral_congr_ae hz_ae
    _ = (C * ∫⁻ z in heisenbergUnitProductBall n,
          ∏ i : Fin m,
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (z i) ^ (-homDimAt n i / p.toReal))) *
          eLpNorm gf p volume := by
        have hm_prod : Measurable (fun z : HeisenbergProduct n ↦
            ∏ i : Fin m,
              ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (z i) ^ (-homDimAt n i / p.toReal))) :=
          Finset.measurable_prod Finset.univ fun i _ ↦
            (((measurable_koranyiNorm_heisenberg (n i)).comp
              (measurable_pi_apply i)).pow_const _).ennreal_ofReal
        rw [lintegral_mul_const _ hm_prod, mul_assoc]
    _ = ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ m) * eLpNorm gf p volume := by
        rw [setLIntegral_heisenbergUnitProductBall_koranyiNorm_rpow n hp_real]
    _ ≤ ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ m) * eLpNorm f p volume :=
        mul_le_mul' le_rfl (eLpNorm_eProductRadialization_le hf hp.le hptop)

end UpperBound

/-! ### 4. Extremal Family $f_\varepsilon$ and Theorem 1 (`main.tex:191-196, 255-296`) -/

section ExtremalFamilyAndTheorem1

/-- **Extremal power family $f_\varepsilon$ (`main.tex:258-262`, extended-nonnegative form)**:
$$f_\varepsilon(x) = \prod_{i=1}^m |x_i|_h^{-Q_i/p + \varepsilon}
  \mathbf{1}_{\{0 < |x_i|_h < 1\}}(x_i).$$ -/
noncomputable def eHardyExtremalWitness {m : ℕ} (n : Fin m → ℕ)
    (p ε : ℝ) (x : HeisenbergProduct n) : ℝ≥0∞ :=
  ∏ i : Fin m,
    (Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}).indicator
      (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p + ε)))
      (x i)

theorem eHardyExtremalWitness_def {m : ℕ} (n : Fin m → ℕ)
    (p ε : ℝ) (x : HeisenbergProduct n) :
    eHardyExtremalWitness n p ε x =
      ∏ i : Fin m,
        (Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}).indicator
          (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p + ε)))
          (x i) := by rfl

theorem measurable_eHardyExtremalWitness {m : ℕ} (n : Fin m → ℕ) (p ε : ℝ) :
    Measurable (eHardyExtremalWitness n p ε) := by
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hm : Measurable (fun η : HeisenbergGroupN (n i) ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p + ε))) :=
    ((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal
  exact (hm.indicator (measurableSet_ball.diff (measurableSet_singleton 1))).comp
    (measurable_pi_apply i)

/-- **Single-factor truncated power integral (`main.tex:264-266`)**:
for $s > -Q$,
$$\int_{\eta \in B(1, R) \setminus \{1\}}^- |\eta|_h^s\,d\eta =
  \frac{\omega_Q}{Q + s} R^{Q + s}.$$ -/
theorem setLIntegral_ball_diff_one_koranyiNorm_rpow (d : ℕ)
    {s R : ℝ} (hs : -(2 * (d : ℝ) + 2) < s) (hR : 0 ≤ R) :
    ∫⁻ η in Metric.ball (1 : HeisenbergGroupN d) R \ {1},
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ s) =
      ENNReal.ofReal
        (HeisenbergGroupN.koranyiSphereArea d * R ^ (2 * (d : ℝ) + 2 + s) /
          (2 * (d : ℝ) + 2 + s)) := by
  have hae : (Metric.ball (1 : HeisenbergGroupN d) R \ {1} : Set (HeisenbergGroupN d)) =ᵐ[volume]
      Metric.ball (1 : HeisenbergGroupN d) R :=
    sdiff_ae_eq_self.mpr
      (measure_mono_null Set.inter_subset_right (measure_singleton (1 : HeisenbergGroupN d)))
  rw [setLIntegral_congr hae]
  have hm : Measurable (fun η : HeisenbergGroupN d ↦
      ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ s)) :=
    ((measurable_koranyiNorm_heisenberg d).pow_const s).ennreal_ofReal
  rw [HeisenbergGroupN.setLIntegral_ball_eq_lintegral_Ioo hm R]
  have hQ_pos : 0 < 2 * (d : ℝ) + 2 := by positivity
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      ENNReal.ofReal (r ^ (2 * d + 1)) *
        (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN d) 1,
          ENNReal.ofReal
            (HeisenbergGroupN.koranyiNorm
              (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d)) ^ s)
          ∂HeisenbergGroupN.koranyiSurfaceMeasure d) =
      ENNReal.ofReal (HeisenbergGroupN.koranyiSphereArea d) *
        ENNReal.ofReal (r ^ (2 * (d : ℝ) + 1 + s)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hω : ∀ ω : Metric.sphere (1 : HeisenbergGroupN d) 1,
        HeisenbergGroupN.koranyiNorm
          (HeisenbergGroupN.dilation r (ω : HeisenbergGroupN d)) = r := by
      intro ω
      have h1 : HeisenbergGroupN.koranyiNorm (ω : HeisenbergGroupN d) = 1 := by
        have hmem := mem_sphere.mp ω.2
        simp only [HeisenbergGroupN.dist_eq, inv_one, one_mul] at hmem
        exact hmem
      rw [HeisenbergGroupN.koranyiNorm_dilation, abs_of_pos hr0, h1, mul_one]
    have hsurf : HeisenbergGroupN.koranyiSurfaceMeasure d Set.univ =
        ENNReal.ofReal (HeisenbergGroupN.koranyiSphereArea d) := by
      rw [HeisenbergGroupN.koranyiSphereArea_def, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hω, lintegral_const, hsurf]
    rw [← mul_assoc, mul_comm _ (ENNReal.ofReal (HeisenbergGroupN.koranyiSphereArea d)),
      ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    congr 2
    rw [← Real.rpow_natCast r (2 * d + 1), ← Real.rpow_add hr0]
    push_cast
    ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
    lintegral_const_mul _ ((measurable_id'.pow_const _).ennreal_ofReal)]
  have hs' : -1 < 2 * (d : ℝ) + 1 + s := by linarith
  rw [TauCeti.lintegral_ofReal_rpow_Ioo hs' hR,
    ← ENNReal.ofReal_mul (HeisenbergGroupN.koranyiSphereArea_pos d).le]
  congr 1
  have hexp : 2 * (d : ℝ) + 1 + s + 1 = 2 * (d : ℝ) + 2 + s := by ring
  rw [hexp, mul_div_assoc]

/-- **Exact $L^p$ power integral of the extremal witness $f_\varepsilon$ (`main.tex:264-266`)**:
for $p > 0$ and $\varepsilon > 0$,
$$\|f_\varepsilon\|_{L^p}^p = \int_{\prod \mathbb{H}^{n_i}}^- f_\varepsilon(x)^p\,dx =
  \prod_{i=1}^m \frac{\omega_{Q_i}}{\varepsilon p}.$$ -/
theorem lintegral_eHardyExtremalWitness_rpow {m : ℕ} (n : Fin m → ℕ)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∫⁻ x : HeisenbergProduct n, (eHardyExtremalWitness n p ε x) ^ p =
      ∏ i : Fin m, ENNReal.ofReal (HeisenbergGroupN.koranyiSphereArea (n i) / (ε * p)) := by
  have hfun : (fun x : HeisenbergProduct n ↦ (eHardyExtremalWitness n p ε x) ^ p) =
      fun x : HeisenbergProduct n ↦
        ∏ i : Fin m,
          (Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}).indicator
            (fun η ↦ ENNReal.ofReal
              (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i + ε * p)))
            (x i) := by
    ext x
    rw [eHardyExtremalWitness_def, ← ENNReal.prod_rpow_of_nonneg hp.le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}
    · have hpos : 0 < HeisenbergGroupN.koranyiNorm (x i) :=
        HeisenbergGroupN.koranyiNorm_pos_of_ne_one hxi.2
      rw [Set.indicator_of_mem hxi, Set.indicator_of_mem hxi,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos _),
        ← Real.rpow_mul hpos.le]
      congr 2
      field_simp [hp.ne']
    · rw [Set.indicator_of_notMem hxi, Set.indicator_of_notMem hxi,
        ENNReal.zero_rpow_of_pos hp]
  rw [hfun, lintegral_heisenbergProduct_prod_eq_prod]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (measurableSet_ball.diff (measurableSet_singleton 1)),
      homDimAt_def]
    have hs : -(2 * (n i : ℝ) + 2) < -(2 * (n i : ℝ) + 2) + ε * p := by
      linarith [mul_pos hε hp]
    rw [setLIntegral_ball_diff_one_koranyiNorm_rpow (n i) hs zero_le_one]
    congr 1
    have hsum : 2 * (n i : ℝ) + 2 + (-(2 * (n i : ℝ) + 2) + ε * p) = ε * p := by ring
    rw [hsum, Real.one_rpow, mul_one]
  · intro i
    exact (((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
      (measurableSet_ball.diff (measurableSet_singleton 1))

theorem lintegral_eHardyExtremalWitness_rpow_pos {m : ℕ} (n : Fin m → ℕ)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    0 < ∫⁻ x : HeisenbergProduct n, (eHardyExtremalWitness n p ε x) ^ p := by
  rw [lintegral_eHardyExtremalWitness_rpow n hp hε, pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ENNReal.ofReal_pos.mpr ?_).ne'
  exact div_pos (HeisenbergGroupN.koranyiSphereArea_pos (n i)) (mul_pos hε hp)

theorem lintegral_eHardyExtremalWitness_rpow_ne_top {m : ℕ} (n : Fin m → ℕ)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∫⁻ x : HeisenbergProduct n, (eHardyExtremalWitness n p ε x) ^ p ≠ ∞ := by
  rw [lintegral_eHardyExtremalWitness_rpow n hp hε]
  exact (ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top).ne

/-- **Pointwise formula for $\mathcal{P}_m(f_\varepsilon)(x)$ on
$\prod_{i=1}^m (B(1,1)\setminus\{1\})$ (`main.tex:267-274`)**:
for every $x$ with $0 < |x_i|_h < 1$ for all $1 \le i \le m$,
$$\mathcal{P}_m(f_\varepsilon)(x) =
  \left(\prod_{i=1}^m \frac{p}{p - 1 + \varepsilon p / Q_i}\right) f_\varepsilon(x).$$ -/
theorem eHeisenbergProductHardyOp_eHardyExtremalWitness_eq_on_unitBall
    {m : ℕ} (n : Fin m → ℕ) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {x : HeisenbergProduct n}
    (hx : ∀ i : Fin m, x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}) :
    eHeisenbergProductHardyOp (eHardyExtremalWitness n p ε) x =
      (∏ i : Fin m, ENNReal.ofReal (p / (p - 1 + ε * p / homDimAt n i))) *
        eHardyExtremalWitness n p ε x := by
  have hp_pos : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  rw [eHeisenbergProductHardyOp_def,
    ← lintegral_indicator (measurableSet_heisenbergProductBall n x)]
  have hind : (heisenbergProductBall n x).indicator (eHardyExtremalWitness n p ε) =
      fun y : HeisenbergProduct n ↦
        ∏ i : Fin m,
          (Metric.ball (1 : HeisenbergGroupN (n i))
            (HeisenbergGroupN.koranyiNorm (x i)) \ {1}).indicator
            (fun η ↦ ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p + ε)))
            (y i) := by
    ext y
    by_cases hy : ∀ i : Fin m,
        y i ∈ Metric.ball (1 : HeisenbergGroupN (n i))
          (HeisenbergGroupN.koranyiNorm (x i)) \ {1}
    · have hmem : y ∈ heisenbergProductBall n x := by
        rw [mem_heisenbergProductBall_iff]
        intro i
        simpa using (hy i).1
      rw [Set.indicator_of_mem hmem, eHardyExtremalWitness_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hy1 : y i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1} := by
        refine ⟨?_, (hy i).2⟩
        have hlt1 : HeisenbergGroupN.koranyiNorm (x i) < 1 := by simpa using (hx i).1
        have hltx : HeisenbergGroupN.koranyiNorm (y i) < HeisenbergGroupN.koranyiNorm (x i) := by
          simpa using (hy i).1
        simpa using hltx.trans hlt1
      rw [Set.indicator_of_mem hy1, Set.indicator_of_mem (hy i)]
    · push Not at hy
      rcases hy with ⟨i, hyi⟩
      symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hyi _)]
      by_cases hmem : y ∈ heisenbergProductBall n x
      · rw [Set.indicator_of_mem hmem, eHardyExtremalWitness_def]
        have hyi_ball : y i ∈ Metric.ball (1 : HeisenbergGroupN (n i))
            (HeisenbergGroupN.koranyiNorm (x i)) := by
          simpa using (mem_heisenbergProductBall_iff.mp hmem) i
        have hyi_one : y i = 1 := by
          by_contra hne
          exact hyi ⟨hyi_ball, hne⟩
        have hnot1 : y i ∉ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1} := by
          simp [hyi_one]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hnot1 _)).symm
      · exact (Set.indicator_of_notMem hmem _).symm
  rw [hind, lintegral_heisenbergProduct_prod_eq_prod]
  · rw [eHardyExtremalWitness_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Set.indicator_of_mem (hx i),
      lintegral_indicator (measurableSet_ball.diff (measurableSet_singleton 1))]
    have hxi_pos : 0 < HeisenbergGroupN.koranyiNorm (x i) :=
      HeisenbergGroupN.koranyiNorm_pos_of_ne_one (hx i).2
    have hQi_pos : 0 < homDimAt n i := homDimAt_pos n i
    have hs : -(2 * (n i : ℝ) + 2) < -homDimAt n i / p + ε := by
      rw [← homDimAt_def]
      have h1 : -homDimAt n i < -homDimAt n i / p := by
        rw [lt_div_iff₀ hp_pos]
        nlinarith
      linarith
    rw [setLIntegral_ball_diff_one_koranyiNorm_rpow (n i) hs hxi_pos.le,
      volume_ball_heisenbergGroupN (n i) 1 hxi_pos.le]
    have hvol_pos : 0 < (HeisenbergGroupN.unitKoranyiBallVol (n i)).toReal :=
      ENNReal.toReal_pos (HeisenbergGroupN.unitKoranyiBallVol_pos (n i)).ne'
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top (n i)).ne
    have hvol_eq : HeisenbergGroupN.unitKoranyiBallVol (n i) =
        ENNReal.ofReal (HeisenbergGroupN.unitKoranyiBallVol (n i)).toReal :=
      (ENNReal.ofReal_toReal (HeisenbergGroupN.unitKoranyiBallVol_lt_top (n i)).ne).symm
    rw [hvol_eq, ← ENNReal.ofReal_mul hvol_pos.le,
      ← ENNReal.ofReal_inv_of_pos (mul_pos hvol_pos (pow_pos hxi_pos _)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hvol_pos.le (pow_nonneg hxi_pos.le _))),
      ← ENNReal.ofReal_mul (div_nonneg hp_pos.le (by positivity))]
    congr 1
    rw [HeisenbergGroupN.koranyiSphereArea_eq, ← homDimAt_def,
      ← Real.rpow_natCast (HeisenbergGroupN.koranyiNorm (x i)) (2 * n i + 2),
      show ((2 * n i + 2 : ℕ) : ℝ) = homDimAt n i by rw [homDimAt_def]; push_cast; ring]
    have hpow_split : HeisenbergGroupN.koranyiNorm (x i) ^
        (homDimAt n i + (-homDimAt n i / p + ε)) =
        HeisenbergGroupN.koranyiNorm (x i) ^ (homDimAt n i) *
          HeisenbergGroupN.koranyiNorm (x i) ^ (-homDimAt n i / p + ε) :=
      Real.rpow_add hxi_pos _ _
    rw [hpow_split]
    have hpow_ne : HeisenbergGroupN.koranyiNorm (x i) ^ (homDimAt n i) ≠ 0 :=
      (Real.rpow_pos_of_pos hxi_pos _).ne'
    have hden1 : homDimAt n i + (-homDimAt n i / p + ε) ≠ 0 := by
      have : 0 < homDimAt n i + (-homDimAt n i / p + ε) := by
        rw [homDimAt_def] at *; linarith
      exact this.ne'
    have hden2 : p - 1 + ε * p / homDimAt n i ≠ 0 := by
      have : 0 < p - 1 + ε * p / homDimAt n i := add_pos hp_sub (by positivity)
      exact this.ne'
    have hden3 : homDimAt n i * p + (-homDimAt n i + p * ε) ≠ 0 := by
      have : 0 < homDimAt n i * p + (-homDimAt n i + p * ε) := by nlinarith
      exact this.ne'
    field_simp [hvol_pos.ne', hpow_ne, hQi_pos.ne', hp_pos.ne', hden1, hden2]
    ring
  · intro i
    exact (((measurable_koranyiNorm_heisenberg (n i)).pow_const _).ennreal_ofReal).indicator
      (measurableSet_ball.diff (measurableSet_singleton 1))

/-- **Pointwise lower bound on the whole product Heisenberg group (`main.tex:267-274`)**:
for all $x \in \prod_{i=1}^m \mathbb{H}^{n_i}$,
$$\left(\prod_{i=1}^m \frac{p}{p - 1 + \varepsilon p / Q_i}\right) f_\varepsilon(x) \le
  \mathcal{P}_m(f_\varepsilon)(x).$$ -/
theorem eHardyExtremalWitness_mul_le_eHeisenbergProductHardyOp
    {m : ℕ} (n : Fin m → ℕ) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (x : HeisenbergProduct n) :
    (∏ i : Fin m, ENNReal.ofReal (p / (p - 1 + ε * p / homDimAt n i))) *
      eHardyExtremalWitness n p ε x ≤
      eHeisenbergProductHardyOp (eHardyExtremalWitness n p ε) x := by
  by_cases hx : ∀ i : Fin m, x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}
  · exact (eHeisenbergProductHardyOp_eHardyExtremalWitness_eq_on_unitBall n hp hε hx).ge
  · push Not at hx
    rcases hx with ⟨i, hxi⟩
    have hzero : eHardyExtremalWitness n p ε x = 0 := by
      rw [eHardyExtremalWitness_def]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hxi _)
    simp [hzero]

/-- **Lower bound for $\|\mathcal{P}_m(f_\varepsilon)\|_{L^p}^p$ (`main.tex:275-285`)**:
$$\int_{\prod \mathbb{H}^{n_i}}^- \mathcal{P}_m(f_\varepsilon)(x)^p\,dx \ge
  \left(\prod_{i=1}^m \frac{p}{p - 1 + \varepsilon p / Q_i}\right)^p
  \prod_{i=1}^m \frac{\omega_{Q_i}}{\varepsilon p}.$$ -/
theorem lintegral_eHeisenbergProductHardyOp_eHardyExtremalWitness_rpow_ge
    {m : ℕ} (n : Fin m → ℕ) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    (∏ i : Fin m, ENNReal.ofReal (p / (p - 1 + ε * p / homDimAt n i))) ^ p *
      (∏ i : Fin m, ENNReal.ofReal (HeisenbergGroupN.koranyiSphereArea (n i) / (ε * p))) ≤
      ∫⁻ x : HeisenbergProduct n,
        (eHeisenbergProductHardyOp (eHardyExtremalWitness n p ε) x) ^ p := by
  have hp_pos : 0 < p := by linarith
  rw [← lintegral_eHardyExtremalWitness_rpow n hp_pos hε,
    ← lintegral_const_mul _ ((measurable_eHardyExtremalWitness n p ε).pow_const p)]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
  exact ENNReal.rpow_le_rpow
    (eHardyExtremalWitness_mul_le_eHeisenbergProductHardyOp n hp hε x) hp_pos.le

/-- **Lower bound for `eLpNorm (eHeisenbergProductHardyOp (eHardyExtremalWitness n p ε))`
(`main.tex:286-291`)**. -/
theorem eLpNorm_eHeisenbergProductHardyOp_eHardyExtremalWitness_ge
    {m : ℕ} (n : Fin m → ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    (∏ i : Fin m,
        ENNReal.ofReal (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i))) *
      eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume ≤
      eLpNorm (eHeisenbergProductHardyOp (eHardyExtremalWitness n p.toReal ε)) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp
  have hp_pos : 0 < p.toReal := by linarith
  let c : ℝ≥0∞ := ∏ i : Fin m,
    ENNReal.ofReal (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i))
  have hm_w : Measurable (eHardyExtremalWitness n p.toReal ε) :=
    measurable_eHardyExtremalWitness n p.toReal ε
  have hmul_eq : c * eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume =
      eLpNorm (fun x ↦ c * eHardyExtremalWitness n p.toReal ε x) p volume := by
    rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop hm_w.aemeasurable,
      TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop (hm_w.const_mul c).aemeasurable]
    have hpow : (fun x ↦ (c * eHardyExtremalWitness n p.toReal ε x) ^ p.toReal) =
        fun x ↦ c ^ p.toReal * (eHardyExtremalWitness n p.toReal ε x) ^ p.toReal := by
      ext x
      exact ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
    rw [hpow, lintegral_const_mul _ (hm_w.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  rw [hmul_eq]
  refine eLpNorm_mono_eNorm (hm_w.const_mul c).aestronglyMeasurable fun x ↦ ?_
  rw [eNorm_eq_self, eNorm_eq_self]
  exact eHardyExtremalWitness_mul_le_eHeisenbergProductHardyOp n hp_real hε x

/-- Non-zeroness and finiteness of `eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume`. -/
theorem eLpNorm_eHardyExtremalWitness_pos {m : ℕ} (n : Fin m → ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    0 < eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop
    (measurable_eHardyExtremalWitness n p.toReal ε).aemeasurable]
  exact ENNReal.rpow_pos
    (lintegral_eHardyExtremalWitness_rpow_pos n hp_real hε)
    (lintegral_eHardyExtremalWitness_rpow_ne_top n hp_real hε)

theorem eLpNorm_eHardyExtremalWitness_ne_top {m : ℕ} (n : Fin m → ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume ≠ ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp0 hptop
    (measurable_eHardyExtremalWitness n p.toReal ε).aemeasurable]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (lintegral_eHardyExtremalWitness_rpow_ne_top n hp_real hε)

/-- **Theorem 1 (`main.tex:191-196`, extended-nonnegative sharpness form)**:
For $1 < p < \infty$, the Hardy-type operator $\mathcal{P}_m$ satisfies
$$\|\mathcal{P}_m(f)\|_{L^p} \le \left(\frac{p}{p - 1}\right)^m \|f\|_{L^p}$$
for all measurable $f : \prod_{i=1}^m \mathbb{H}^{n_i} \to [0, \infty]$, and the constant
$\left(\frac{p}{p - 1}\right)^m$ is best possible: any $C \in [0, \infty]$ satisfying
$\|\mathcal{P}_m(f)\|_{L^p} \le C \|f\|_{L^p}$ for all measurable $f$ satisfies
$\left(\frac{p}{p - 1}\right)^m \le C$. -/
theorem sharp_eHeisenbergProductHardyOp_bound {m : ℕ} (n : Fin m → ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞) :
    (∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
      eLpNorm (eHeisenbergProductHardyOp f) p volume ≤
        ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ m) * eLpNorm f p volume) ∧
    (∀ C : ℝ≥0∞,
      (∀ f : HeisenbergProduct n → ℝ≥0∞, Measurable f →
        eLpNorm (eHeisenbergProductHardyOp f) p volume ≤ C * eLpNorm f p volume) →
      ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ m) ≤ C) := by
  refine ⟨fun f hf ↦ eLpNorm_eHeisenbergProductHardyOp_le hf hp hptop, fun C hC ↦ ?_⟩
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp
  have hp_pos : 0 < p.toReal := by linarith
  have hp_sub : 0 < p.toReal - 1 := sub_pos.mpr hp_real
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal
        (∏ i : Fin m, (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i))) ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hle := (eLpNorm_eHeisenbergProductHardyOp_eHardyExtremalWitness_ge n hp hptop hε).trans
      (hC (eHardyExtremalWitness n p.toReal ε) (measurable_eHardyExtremalWitness n p.toReal ε))
    have hprod_ofReal : ENNReal.ofReal
        (∏ i : Fin m, (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i))) =
        ∏ i : Fin m,
          ENNReal.ofReal (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i)) := by
      refine ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_
      have hQi : 0 < homDimAt n i := homDimAt_pos n i
      exact div_nonneg hp_pos.le (add_nonneg hp_sub.le (by positivity))
    rw [hprod_ofReal]
    have hnorm0 := (eLpNorm_eHardyExtremalWitness_pos n hp hptop hε).ne'
    have hnorm_top := eLpNorm_eHardyExtremalWitness_ne_top n hp hptop hε
    calc (∏ i : Fin m,
          ENNReal.ofReal (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i)))
        = (∏ i : Fin m,
            ENNReal.ofReal (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i))) *
            eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume *
            (eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hnorm0 hnorm_top, mul_one]
      _ ≤ (C * eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume) *
            (eLpNorm (eHardyExtremalWitness n p.toReal ε) p volume)⁻¹ :=
          mul_le_mul' hle le_rfl
      _ = C := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hnorm0 hnorm_top, mul_one]
  have htend : Tendsto
      (fun ε : ℝ ↦ ENNReal.ofReal
        (∏ i : Fin m, (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ m))) := by
    have htarget : (p.toReal / (p.toReal - 1)) ^ m =
        ∏ _i : Fin m, (p.toReal / (p.toReal - 1)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [htarget]
    refine tendsto_nhdsWithin_of_tendsto_nhds
      (ENNReal.continuous_ofReal.tendsto _ |>.comp ?_)
    have hcont : ∀ s : Finset (Fin m), ContinuousAt
        (fun ε : ℝ ↦ ∏ i ∈ s,
          (p.toReal / (p.toReal - 1 + ε * p.toReal / homDimAt n i))) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuousAt_const]
      | insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        refine ContinuousAt.mul ?_ ih
        refine ContinuousAt.div continuousAt_const ?_ (by simp [hp_sub.ne'])
        exact continuousAt_const.add
          ((continuousAt_id.mul continuousAt_const).div_const (homDimAt n i))
    simpa using (hcont Finset.univ).tendsto
  exact le_of_tendsto htend hbound

/-- Real-valued extremal witness $f_\varepsilon : \prod_{i=1}^m \mathbb{H}^{n_i} \to \mathbb{R}$
(`main.tex:258-262`). -/
noncomputable def hardyExtremalWitness {m : ℕ} (n : Fin m → ℕ)
    (p ε : ℝ) (x : HeisenbergProduct n) : ℝ :=
  ∏ i : Fin m,
    (Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}).indicator
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ (-homDimAt n i / p + ε))
      (x i)

theorem hardyExtremalWitness_nonneg {m : ℕ} (n : Fin m → ℕ)
    (p ε : ℝ) (x : HeisenbergProduct n) :
    0 ≤ hardyExtremalWitness n p ε x := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  by_cases hxi : x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}
  · rw [Set.indicator_of_mem hxi]
    exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
  · rw [Set.indicator_of_notMem hxi]

theorem ofReal_hardyExtremalWitness {m : ℕ} (n : Fin m → ℕ)
    (p ε : ℝ) (x : HeisenbergProduct n) :
    ENNReal.ofReal (hardyExtremalWitness n p ε x) =
      eHardyExtremalWitness n p ε x := by
  rw [hardyExtremalWitness, eHardyExtremalWitness_def,
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1} <;>
      simp [hxi]
  · intro i _
    by_cases hxi : x i ∈ Metric.ball (1 : HeisenbergGroupN (n i)) 1 \ {1}
    · rw [Set.indicator_of_mem hxi]
      exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
    · rw [Set.indicator_of_notMem hxi]

theorem measurable_hardyExtremalWitness {m : ℕ} (n : Fin m → ℕ) (p ε : ℝ) :
    Measurable (hardyExtremalWitness n p ε) := by
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact (((measurable_koranyiNorm_heisenberg (n i)).pow_const _).indicator
    (measurableSet_ball.diff (measurableSet_singleton 1))).comp (measurable_pi_apply i)

theorem eLpNorm_hardyExtremalWitness_eq {m : ℕ} (n : Fin m → ℕ)
    (p : ℝ≥0∞) (q ε : ℝ) :
    eLpNorm (hardyExtremalWitness n q ε) p volume =
      eLpNorm (eHardyExtremalWitness n q ε) p volume := by
  refine eLpNorm_congr_eNorm_ae
    (measurable_hardyExtremalWitness n q ε).aestronglyMeasurable
    (measurable_eHardyExtremalWitness n q ε).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.eNorm_eq_ofReal (hardyExtremalWitness_nonneg n q ε x),
    ofReal_hardyExtremalWitness, eNorm_eq_self]

theorem memLp_hardyExtremalWitness {m : ℕ} (n : Fin m → ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hptop : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    MemLp (hardyExtremalWitness n p.toReal ε) p volume := by
  rw [memLp_iff, eLpNorm_hardyExtremalWitness_eq]
  exact (eLpNorm_eHardyExtremalWitness_ne_top n hp hptop hε).lt_top

end ExtremalFamilyAndTheorem1

end Papers.arxiv_2305_08679

end
