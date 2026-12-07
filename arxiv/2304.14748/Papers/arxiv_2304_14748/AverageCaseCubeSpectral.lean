module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.AverageCaseGaussian
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import PaperLib.Probability.Distributions.HilbertGaussian

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Probability.StochasticProcess.ContinuousGaussianMoments
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Real Fourier Basis and Pushforward Covariance on $L_2([0,1]^d, \mathbb{R})$

Constructs the measure-preserving identification between $[0,1]^d$ and $\mathbb{T}^d$, the real
trigonometric `HilbertBasis` of $L_2([0,1]^d, \mathbb{R})$ ordered by `periodicModeEquiv`, and
identifies the covariance operator and eigenvalues of the $L_2([0,1]^d, \mathbb{R})$ pushforward of
any centered Gaussian measure on $C([0,1]^d, \mathbb{R})$ with covariance kernel
`periodicRealKernelOnCube`.

## Main declarations

* `Papers.arxiv_2304_14748.secondCountable_l2Cube`: second countability of
  $L_2([0,1]^d, \mathbb{R})$.
* `Papers.arxiv_2304_14748.periodicRealCubeBasis`: real Fourier `HilbertBasis` of
  $L_2([0,1]^d, \mathbb{R})$ ordered by `periodicModeEquiv`.
* `Papers.arxiv_2304_14748.centeredCovarianceOperator_cube_pushforward`: spectral eigenpairs,
  trace, and covariance bilinear form of the $L_2([0,1]^d, \mathbb{R})$ pushforward.

## Source correspondence

Supports Section 5 (`main.tex:1278-1344`) of `arXiv:2304.14748v1`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate ProbabilityTheory unitInterval

namespace Papers.arxiv_2304_14748

/-! ### 1. Real Fourier Orthonormal Basis of $L_2([0,1]^d, \mathbb{R})$ -/

section RealFourierBasis

private noncomputable abbrev L2Cube (d : ℕ) :=
  Lp ℝ 2 (volume : Measure (UnitCube d))

private noncomputable abbrev L2RealTorus (d : ℕ) :=
  Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))

private noncomputable def cubeToTorus1 (x : I) : UnitAddCircle :=
  ((x : ℝ) : UnitAddCircle)

private lemma continuous_cubeToTorus1 : Continuous cubeToTorus1 :=
  (AddCircle.continuous_mk' 1).comp continuous_subtype_val

private lemma ioc_ae_eq_icc_unit :
    (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Icc 0 1 := by
  have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton 0
  filter_upwards [h0] with x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  exact ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩⟩

private lemma measurePreserving_cubeToTorus1 :
    MeasurePreserving cubeToTorus1 (volume : Measure I) (volume : Measure UnitAddCircle) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have hmp := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)
  refine ⟨continuous_cubeToTorus1.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_cubeToTorus1.measurable hs, unitInterval.volume_apply]
  have hpre : (Subtype.val '' (cubeToTorus1 ⁻¹' s)) =
      Set.Icc (0 : ℝ) 1 ∩ ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' s) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
      cubeToTorus1, Set.mem_inter_iff]
    exact ⟨fun ⟨hx, hs⟩ ↦ ⟨hx, hs⟩, fun ⟨hx, hs⟩ ↦ ⟨hx, hs⟩⟩
  have hpre_ae : (Set.Icc (0 : ℝ) 1 ∩ ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' s) : Set ℝ) =ᵐ[volume]
      Set.Ioc (0 : ℝ) (0 + 1) ∩ ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' s) := by
    rw [zero_add]
    exact ioc_ae_eq_icc_unit.symm.inter (by rfl)
  rw [hpre, measure_congr hpre_ae]
  have hs_sub : MeasurableSet (Subtype.val ⁻¹' (Set.Ioc (0 : ℝ) (0 + 1) ∩
      ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' s)) : Set (Set.Ioc (0 : ℝ) (0 + 1))) :=
    (measurableSet_Ioc.inter (hs.preimage (AddCircle.continuous_mk' 1).measurable)).preimage
      measurable_subtype_coe
  have hpre2 := hmp.measure_preimage
    (hs_sub.nullMeasurableSet (μ := Measure.comap Subtype.val (volume : Measure ℝ)))
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun _ ↦ measurableSet_Ioc.subtype_image) _ hs_sub] at hpre2
  have him : Subtype.val '' (Subtype.val ⁻¹' (Set.Ioc (0 : ℝ) (0 + 1) ∩
      ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' s)) : Set (Set.Ioc (0 : ℝ) (0 + 1))) =
      Set.Ioc (0 : ℝ) (0 + 1) ∩ ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' s) := by
    ext x; simp
  rw [him] at hpre2
  have hpre_set : (AddCircle.equivIoc (1 : ℝ) 0 ⁻¹'
      (Subtype.val ⁻¹' (Set.Ioc (0 : ℝ) (0 + 1) ∩
        ((fun x : ℝ ↦ (x : UnitAddCircle)) ⁻¹' s)))) = s := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hu⟩; simpa using hu
    · intro hu; refine ⟨(AddCircle.equivIoc (1 : ℝ) 0 u).2, ?_⟩; simpa using hu
  rw [hpre_set] at hpre2
  exact hpre2.symm

private noncomputable def cubeToTorus (d : ℕ) (x : UnitCube d) : UnitAddTorus (Fin d) :=
  fun j ↦ cubeToTorus1 (x j)

private lemma measurePreserving_cubeToTorus (d : ℕ) :
    MeasurePreserving (cubeToTorus d) (volume : Measure (UnitCube d))
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : (volume : Measure (UnitAddTorus (Fin d))) = Measure.pi fun _ ↦ volume := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    refine congrArg Measure.pi (funext fun _ ↦ ?_)
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [h1]
  refine ⟨measurable_pi_iff.2 fun j ↦
    continuous_cubeToTorus1.measurable.comp (measurable_pi_apply j), ?_⟩
  have hsf : ∀ _ : Fin d, SigmaFinite ((volume : Measure I).map cubeToTorus1) := fun _ ↦
    inferInstance
  change Measure.map (fun (x : UnitCube d) (j : Fin d) ↦ cubeToTorus1 (x j))
      (Measure.pi fun _ ↦ volume) = _
  rw [Measure.pi_map_pi fun _ ↦ continuous_cubeToTorus1.measurable.aemeasurable]
  exact congrArg Measure.pi (funext fun _ ↦ measurePreserving_cubeToTorus1.map_eq)

private noncomputable def torus1ToCube (u : UnitAddCircle) : I :=
  let v := AddCircle.equivIoc (1 : ℝ) 0 u
  ⟨v.1, Set.Ioc_subset_Icc_self (by simpa using v.2)⟩

private lemma measurable_torus1ToCube : Measurable torus1ToCube := by
  refine Measurable.subtype_mk ?_
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable

private lemma measurePreserving_torus1ToCube :
    MeasurePreserving torus1ToCube (volume : Measure UnitAddCircle) (volume : Measure I) := by
  have hmp := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)
  refine ⟨measurable_torus1ToCube, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_torus1ToCube hs, unitInterval.volume_apply]
  have hs' : MeasurableSet ((fun v : Set.Ioc (0 : ℝ) (0 + 1) ↦
      (⟨v.1, Set.Ioc_subset_Icc_self (by simpa [zero_add] using v.2)⟩ : I)) ⁻¹' s) :=
    hs.preimage (Measurable.subtype_mk measurable_subtype_coe)
  have hpre2 := hmp.measure_preimage
    (hs'.nullMeasurableSet (μ := Measure.comap Subtype.val (volume : Measure ℝ)))
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun _ ↦ measurableSet_Ioc.subtype_image) _ hs'] at hpre2
  have hpre_eq : ((AddCircle.equivIoc (1 : ℝ) 0) ⁻¹'
      ((fun v : Set.Ioc (0 : ℝ) (0 + 1) ↦
        (⟨v.1, Set.Ioc_subset_Icc_self (by simpa [zero_add] using v.2)⟩ : I)) ⁻¹' s)) =
      torus1ToCube ⁻¹' s := rfl
  rw [hpre_eq] at hpre2
  rw [hpre2]
  have him : (Subtype.val '' ((fun v : Set.Ioc (0 : ℝ) (0 + 1) ↦
      (⟨v.1, Set.Ioc_subset_Icc_self (by simpa [zero_add] using v.2)⟩ : I)) ⁻¹' s)) =
      Set.Ioc (0 : ℝ) (0 + 1) ∩ (Subtype.val '' s) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hx, hx_s⟩
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := by simpa [zero_add] using hx
      exact ⟨hx, ⟨hx'.1.le, hx'.2⟩, hx_s⟩
    · rintro ⟨hx, _, hx_s⟩; exact ⟨hx, hx_s⟩
  have hae : (Set.Ioc (0 : ℝ) (0 + 1) ∩ (Subtype.val '' s) : Set ℝ) =ᵐ[volume]
      (Subtype.val '' s) := by
    have hsub : Subtype.val '' s ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    have h1 : (Set.Ioc (0 : ℝ) (0 + 1) ∩ (Subtype.val '' s) : Set ℝ) =ᵐ[volume]
        (Set.Icc (0 : ℝ) 1 ∩ (Subtype.val '' s)) := by
      rw [zero_add]
      exact ioc_ae_eq_icc_unit.inter (by rfl)
    rwa [Set.inter_eq_right.2 hsub] at h1
  rw [him, measure_congr hae]

private noncomputable def torusToCube (d : ℕ) (u : UnitAddTorus (Fin d)) : UnitCube d :=
  fun j ↦ torus1ToCube (u j)

private lemma measurePreserving_torusToCube (d : ℕ) :
    MeasurePreserving (torusToCube d) (volume : Measure (UnitAddTorus (Fin d)))
      (volume : Measure (UnitCube d)) := by
  have h1 : (volume : Measure (UnitAddTorus (Fin d))) = Measure.pi fun _ ↦ volume := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    refine congrArg Measure.pi (funext fun _ ↦ ?_)
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [h1]
  refine ⟨measurable_pi_iff.2 fun j ↦
    measurable_torus1ToCube.comp (measurable_pi_apply j), ?_⟩
  have hsf : ∀ _ : Fin d, SigmaFinite ((volume : Measure UnitAddCircle).map torus1ToCube) :=
    fun _ ↦ inferInstance
  change Measure.map (fun (u : UnitAddTorus (Fin d)) (j : Fin d) ↦ torus1ToCube (u j))
      (Measure.pi fun _ ↦ volume) = Measure.pi fun _ ↦ volume
  rw [Measure.pi_map_pi fun _ ↦ measurable_torus1ToCube.aemeasurable]
  exact congrArg Measure.pi (funext fun _ ↦ measurePreserving_torus1ToCube.map_eq)

private lemma torusToCube_cubeToTorus_ae (d : ℕ) :
    (fun x : UnitCube d ↦ torusToCube d (cubeToTorus d x)) =ᵐ[volume] id := by
  have hcoord (j : Fin d) : ∀ᵐ x : UnitCube d ∂volume,
      torus1ToCube (cubeToTorus1 (x j)) = x j := by
    have hvol1 : ∀ᵐ t : I ∂volume, torus1ToCube (cubeToTorus1 t) = t := by
      rw [ae_iff]
      have hsub : {t : I | ¬ torus1ToCube (cubeToTorus1 t) = t} ⊆ {(0 : I)} := by
        intro t ht
        by_contra h0
        simp only [Set.mem_singleton_iff] at h0
        have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ h0 (Subtype.ext h.symm))
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        apply ht
        ext
        simp only [torus1ToCube, cubeToTorus1]
        have heq := AddCircle.equivIoc_coe_eq (show (t : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) by
          simpa using ⟨ht0, ht1⟩)
        exact congrArg Subtype.val heq
      exact measure_mono_null hsub (measure_singleton 0)
    have hproj : MeasurePreserving (fun x : UnitCube d ↦ x j) volume volume :=
      measurePreserving_eval (fun _ : Fin d ↦ (volume : Measure I)) j
    exact hproj.quasiMeasurePreserving.ae hvol1
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with x hx
  ext j
  exact congrArg Subtype.val (hx j)

private lemma cubeToTorus_torusToCube (d : ℕ) (u : UnitAddTorus (Fin d)) :
    cubeToTorus d (torusToCube d u) = u := by
  ext j
  simp only [cubeToTorus, torusToCube, cubeToTorus1, torus1ToCube]
  exact AddCircle.coe_equivIoc

private noncomputable def torusL2EquivCubeL2 (d : ℕ) : L2RealTorus d ≃ₗᵢ[ℝ] L2Cube d :=
  let T₁ := Lp.compMeasurePreservingₗ ℝ (cubeToTorus d) (measurePreserving_cubeToTorus d)
  let T₂ := Lp.compMeasurePreservingₗ ℝ (torusToCube d) (measurePreserving_torusToCube d)
  { toFun := T₁
    invFun := T₂
    map_add' := T₁.map_add
    map_smul' := T₁.map_smul
    left_inv := fun f ↦ by
      have h1 : (T₁ f : UnitCube d → ℝ) =ᵐ[volume] f ∘ cubeToTorus d :=
        Lp.coeFn_compMeasurePreserving f (measurePreserving_cubeToTorus d)
      have h2 : (T₂ (T₁ f) : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume]
          (T₁ f) ∘ (torusToCube d) :=
        Lp.coeFn_compMeasurePreserving (T₁ f) (measurePreserving_torusToCube d)
      have h1' : (T₁ f) ∘ (torusToCube d) =ᵐ[volume] f ∘ (cubeToTorus d) ∘ (torusToCube d) :=
        (measurePreserving_torusToCube d).quasiMeasurePreserving.ae h1
      rw [Lp.ext_iff]
      filter_upwards [h2, h1'] with u hu1 hu2
      rw [hu1, hu2, Function.comp_apply, Function.comp_apply, cubeToTorus_torusToCube d u]
    right_inv := fun g ↦ by
      have h2 : (T₂ g : UnitAddTorus (Fin d) → ℝ) =ᵐ[volume] g ∘ torusToCube d :=
        Lp.coeFn_compMeasurePreserving g (measurePreserving_torusToCube d)
      have h1 : (T₁ (T₂ g) : UnitCube d → ℝ) =ᵐ[volume] (T₂ g) ∘ (cubeToTorus d) :=
        Lp.coeFn_compMeasurePreserving (T₂ g) (measurePreserving_cubeToTorus d)
      have h2' : (T₂ g) ∘ (cubeToTorus d) =ᵐ[volume] g ∘ (torusToCube d) ∘ (cubeToTorus d) :=
        (measurePreserving_cubeToTorus d).quasiMeasurePreserving.ae h2
      rw [Lp.ext_iff]
      filter_upwards [h1, h2', torusToCube_cubeToTorus_ae d] with x hx1 hx2 hx3
      rw [hx1, hx2, Function.comp_apply, Function.comp_apply, hx3, id_eq]
    norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f (measurePreserving_cubeToTorus d) }

private noncomputable def isPosRep {d : ℕ} (h : Fin d → ℤ) : Bool :=
  let s := Finset.univ.filter fun j : Fin d ↦ h j ≠ 0
  if hs : s.Nonempty then decide (0 < h (s.min' hs)) else false

private lemma isPosRep_neg {d : ℕ} {h : Fin d → ℤ} (hh : h ≠ 0) :
    isPosRep (-h) = !isPosRep h := by
  let s1 := Finset.univ.filter fun j : Fin d ↦ h j ≠ 0
  let s2 := Finset.univ.filter fun j : Fin d ↦ (-h) j ≠ 0
  have hs_eq : s2 = s1 := by ext j; simp [s1, s2]
  have hs1 : s1.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hh
    ext j
    have hj : j ∉ s1 := hne ▸ Finset.notMem_empty j
    simpa [s1] using hj
  have hs2 : s2.Nonempty := hs_eq ▸ hs1
  change (if hs : s2.Nonempty then decide (0 < (-h) (s2.min' hs)) else false) =
      !if hs : s1.Nonempty then decide (0 < h (s1.min' hs)) else false
  simp only [hs2, hs1, ↓reduceDIte]
  have hmin : s2.min' hs2 = s1.min' hs1 :=
    le_antisymm (Finset.min'_le _ _ (by rw [hs_eq]; exact Finset.min'_mem s1 hs1))
      (Finset.min'_le _ _ (by rw [← hs_eq]; exact Finset.min'_mem s2 hs2))
  have hne : h (s1.min' hs1) ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem s1 hs1)).2
  simp only [hmin, Pi.neg_apply, Left.neg_pos_iff]
  rcases lt_trichotomy (h (s1.min' hs1)) 0 with hlt | heq | hgt
  · simp [hlt, hlt.le]
  · exact (hne heq).elim
  · simp [hgt, not_lt.2 hgt.le]

private noncomputable def realFourierFun (d : ℕ) (h : Fin d → ℤ) : C(UnitAddTorus (Fin d), ℝ) :=
  if h = 0 then 1
  else if isPosRep h then
    ⟨fun x ↦ Real.sqrt 2 * (UnitAddTorus.mFourier h x).re,
      continuous_const.mul (Complex.continuous_re.comp (UnitAddTorus.mFourier h).continuous)⟩
  else
    ⟨fun x ↦ Real.sqrt 2 * (UnitAddTorus.mFourier (-h) x).im,
      continuous_const.mul (Complex.continuous_im.comp (UnitAddTorus.mFourier (-h)).continuous)⟩

private noncomputable def realFourierTorusLp (d : ℕ) (h : Fin d → ℤ) : L2RealTorus d :=
  ContinuousMap.toLp (E := ℝ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ (realFourierFun d h)

private lemma l2Torus_real_inner_eq_re (d : ℕ) (u v : L2RealTorus d) :
    ⟪u, v⟫_ℝ = ⟪Complex.ofRealCLM.compLp u, Complex.ofRealCLM.compLp v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hae : (fun a : UnitAddTorus (Fin d) ↦ ⟪(Complex.ofRealCLM.compLp u : _ → ℂ) a,
      (Complex.ofRealCLM.compLp v : _ → ℂ) a⟫_ℂ) =ᵐ[volume]
      fun a ↦ Complex.ofRealCLM ⟪(u : _ → ℝ) a, (v : _ → ℝ) a⟫_ℝ := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u, Complex.ofRealCLM.coeFn_compLp v] with
      a hu hv
    rw [hu, hv]
    simp [Complex.ofRealCLM_apply, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae,
    Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℝ) u v)]
  rfl

private noncomputable def l2TorusComplexMode (d : ℕ) (h : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
    (UnitAddTorus.mFourier h)

private lemma ofReal_realFourierTorusLp (d : ℕ) (h : Fin d → ℤ) :
    Complex.ofRealCLM.compLp (realFourierTorusLp d h) =
      if h = 0 then l2TorusComplexMode d 0
      else if isPosRep h then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • (l2TorusComplexMode d h + l2TorusComplexMode d (-h))
      else
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I)) •
          (l2TorusComplexMode d (-h) - l2TorusComplexMode d h) := by
  rw [Lp.ext_iff]
  have h1 := Complex.ofRealCLM.coeFn_compLp (realFourierTorusLp d h)
  have h2 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (volume : Measure (UnitAddTorus (Fin d))) (realFourierFun d h)
  have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier (0 : Fin d → ℤ))
  have h4 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier h)
  have h5 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier (-h))
  split_ifs with h0 hpos
  · subst h0
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    dsimp only [l2TorusComplexMode, realFourierTorusLp] at hx1 ⊢
    rw [hx1, hx2, hx3]
    simp [realFourierFun, Complex.ofRealCLM_apply, UnitAddTorus.mFourier_zero]
  · have hsm := Lp.coeFn_smul ((1 / Real.sqrt 2 : ℝ) : ℂ)
      (l2TorusComplexMode d h + l2TorusComplexMode d (-h))
    have hadd := Lp.coeFn_add (l2TorusComplexMode d h) (l2TorusComplexMode d (-h))
    filter_upwards [h1, h2, hsm, hadd, h4, h5] with x hx1 hx2 hsmx haddx hx4 hx5
    dsimp only [l2TorusComplexMode, realFourierTorusLp] at *
    rw [hx1, hx2, hsmx, Pi.smul_apply, haddx, Pi.add_apply, hx4, hx5]
    simp only [realFourierFun, h0, hpos, ↓reduceIte, ContinuousMap.coe_mk,
      Complex.ofRealCLM_apply, smul_eq_mul, UnitAddTorus.mFourier_neg]
    have hconj : UnitAddTorus.mFourier h x + starRingEnd ℂ (UnitAddTorus.mFourier h x) =
        ((2 * (UnitAddTorus.mFourier h x).re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    rw [hconj]
    apply Complex.ext <;> simp
    field_simp [Real.sqrt_ne_zero'.2 zero_lt_two]
  · have hsm := Lp.coeFn_smul (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I))
      (l2TorusComplexMode d (-h) - l2TorusComplexMode d h)
    have hsub := Lp.coeFn_sub (l2TorusComplexMode d (-h)) (l2TorusComplexMode d h)
    filter_upwards [h1, h2, hsm, hsub, h4, h5] with x hx1 hx2 hsmx hsubx hx4 hx5
    dsimp only [l2TorusComplexMode, realFourierTorusLp] at *
    rw [hx1, hx2, hsmx, Pi.smul_apply, hsubx, Pi.sub_apply, hx4, hx5]
    simp only [realFourierFun, h0, hpos, ↓reduceIte, Complex.ofRealCLM_apply, smul_eq_mul]
    have hconj : UnitAddTorus.mFourier (-h) x - UnitAddTorus.mFourier h x =
        ((2 * (UnitAddTorus.mFourier (-h) x).im : ℝ) : ℂ) * Complex.I := by
      have hneg : UnitAddTorus.mFourier h x = starRingEnd ℂ (UnitAddTorus.mFourier (-h) x) := by
        simpa using UnitAddTorus.mFourier_neg (n := -h) (x := x)
      rw [hneg, Complex.sub_conj]
    rw [hconj]
    apply Complex.ext <;> simp
    field_simp [Real.sqrt_ne_zero'.2 zero_lt_two]

private noncomputable def torusComplexVolEquiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) :=
  let μV : Measure (UnitAddTorus (Fin d)) := volume
  let μP : Measure (UnitAddTorus (Fin d)) :=
    Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)
  let h12 : MeasurePreserving (id : UnitAddTorus (Fin d) → _) μP μV :=
    ⟨measurable_id, by simp [μV, μP, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]⟩
  let h21 : MeasurePreserving (id : UnitAddTorus (Fin d) → _) μV μP :=
    ⟨measurable_id, by simp [μV, μP, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]⟩
  let T₁ := Lp.compMeasurePreservingₗ ℂ id h12
  let T₂ := Lp.compMeasurePreservingₗ ℂ id h21
  { toFun := T₁
    invFun := T₂
    map_add' := T₁.map_add
    map_smul' := T₁.map_smul
    left_inv := fun f ↦ by
      have h1 : (T₁ f : UnitAddTorus (Fin d) → ℂ) =ᵐ[μP] f := Lp.coeFn_compMeasurePreserving f h12
      have h2 : (T₂ (T₁ f) : UnitAddTorus (Fin d) → ℂ) =ᵐ[μV] T₁ f :=
        Lp.coeFn_compMeasurePreserving (T₁ f) h21
      have h1' : (T₁ f : UnitAddTorus (Fin d) → ℂ) =ᵐ[μV] f :=
        h21.quasiMeasurePreserving.ae h1
      rw [Lp.ext_iff]
      filter_upwards [h2, h1'] with u hu1 hu2
      rw [hu1, hu2]
    right_inv := fun g ↦ by
      have h2 : (T₂ g : UnitAddTorus (Fin d) → ℂ) =ᵐ[μV] g := Lp.coeFn_compMeasurePreserving g h21
      have h1 : (T₁ (T₂ g) : UnitAddTorus (Fin d) → ℂ) =ᵐ[μP] T₂ g :=
        Lp.coeFn_compMeasurePreserving (T₂ g) h12
      have h2' : (T₂ g : UnitAddTorus (Fin d) → ℂ) =ᵐ[μP] g :=
        h12.quasiMeasurePreserving.ae h2
      rw [Lp.ext_iff]
      filter_upwards [h1, h2'] with u hu1 hu2
      rw [hu1, hu2]
    norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f h12 }

private lemma torusComplexVolEquiv_apply_mode (d : ℕ) (k : Fin d → ℤ) :
    torusComplexVolEquiv d (l2TorusComplexMode d k) = UnitAddTorus.mFourierLp 2 k := by
  rw [Lp.ext_iff]
  have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier k)
  have h1' : (l2TorusComplexMode d k : _ → ℂ) =ᵐ[
      Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)]
      UnitAddTorus.mFourier k := by
    dsimp only [l2TorusComplexMode]
    simpa [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] using h1
  have h2 := Lp.coeFn_compMeasurePreserving (l2TorusComplexMode d k)
    (⟨measurable_id, by simp [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]⟩ :
      MeasurePreserving id
        (Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) volume)
  exact (h2.trans h1').trans (UnitAddTorus.coeFn_mFourierLp 2 k).symm

private lemma orthonormal_l2TorusComplexMode (d : ℕ) :
    Orthonormal ℂ (l2TorusComplexMode d) := by
  let e := torusComplexVolEquiv d
  rw [orthonormal_iff_ite]
  intro m n
  rw [← e.inner_map_map, torusComplexVolEquiv_apply_mode, torusComplexVolEquiv_apply_mode]
  exact (orthonormal_iff_ite.1 UnitAddTorus.orthonormal_mFourier) m n

private lemma orthonormal_realFourierTorusLp (d : ℕ) :
    Orthonormal ℝ (realFourierTorusLp d) := by
  have ho := orthonormal_iff_ite.1 (orthonormal_l2TorusComplexMode d)
  rw [orthonormal_iff_ite]
  intro h k
  have hin : (⟪realFourierTorusLp d h, realFourierTorusLp d k⟫_ℝ : ℂ) =
      ⟪Complex.ofRealCLM.compLp (realFourierTorusLp d h),
        Complex.ofRealCLM.compLp (realFourierTorusLp d k)⟫_ℂ :=
    l2Torus_real_inner_eq_re d _ _
  apply Complex.ofReal_injective
  rw [hin, ofReal_realFourierTorusLp, ofReal_realFourierTorusLp]
  have hinv_half : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
    push_cast; rfl
  by_cases h0 : h = 0 <;> by_cases k0 : k = 0
  · subst h0; subst k0
    simp only [↓reduceIte, ho 0 0, Complex.ofReal_one]
  · subst h0
    have hk_ne : (0 : Fin d → ℤ) ≠ k := Ne.symm k0
    have hnk_ne : (0 : Fin d → ℤ) ≠ -k := fun h1 ↦ k0 (neg_eq_zero.1 h1.symm)
    simp only [↓reduceIte, k0]
    split_ifs <;> simp [inner_add_right, inner_sub_right, inner_smul_right, ho 0 k, ho 0 (-k),
      hk_ne, hnk_ne]
  · subst k0
    have hh_ne : h ≠ 0 := h0
    have hnh_ne : -h ≠ 0 := neg_ne_zero.2 h0
    simp only [↓reduceIte, h0]
    split_ifs <;> simp [inner_add_left, inner_sub_left, inner_smul_left, ho h 0, ho (-h) 0,
      hh_ne, hnh_ne]
  · have h_ne_neg : h ≠ -h := fun h1 ↦ h0 (by
      ext j
      have h2 := congrFun h1 j
      simp only [Pi.neg_apply] at h2
      change h j = (0 : ℤ)
      omega)
    by_cases hk_eq : k = h
    · rw [hk_eq]
      simp only [h0, ↓reduceIte, Complex.ofReal_one]
      split_ifs with hpos
      · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          ho h h, ho h (-h), ho (-h) h, ho (-h) (-h), h_ne_neg, h_ne_neg.symm, ↓reduceIte,
          Complex.conj_ofReal]
        calc ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + 0) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * (0 + 1))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * 2 := by ring
          _ = (1 / 2 : ℂ) * 2 := by rw [hinv_half]
          _ = 1 := by norm_num
      · simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
          ho (-h) (-h), ho (-h) h, ho h (-h), ho h h, h_ne_neg, h_ne_neg.symm, ↓reduceIte,
          map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I)) *
              ((((1 / Real.sqrt 2 : ℝ) : ℂ) * (- -Complex.I)) * (1 - 0) -
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * (- -Complex.I)) * (0 - 1))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                ((-Complex.I) * (- -Complex.I)) * 2 := by ring
          _ = (1 / 2 : ℂ) * 1 * 2 := by rw [hinv_half]; simp
          _ = 1 := by norm_num
    · by_cases hk_neg : k = -h
      · rw [hk_neg]
        have hpos_iff : isPosRep (-h) = !isPosRep h := isPosRep_neg h0
        have hk0' : -h ≠ 0 := neg_ne_zero.2 h0
        simp only [h0, hk0', neg_neg, ↓reduceIte]
        split_ifs with hpos1 hpos2
        · simp_all
        · simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
            ho h h, ho h (-h), ho (-h) h, ho (-h) (-h), h_ne_neg, h_ne_neg.symm, ↓reduceIte,
            Complex.conj_ofReal, Complex.ofReal_zero]
          ring
        · simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
            ho (-h) (-h), ho (-h) h, ho h (-h), ho h h, h_ne_neg, h_ne_neg.symm, ↓reduceIte,
            map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_zero]
          ring
        · simp_all
      · have hdisj : h ≠ k ∧ h ≠ -k ∧ -h ≠ k ∧ -h ≠ -k :=
          ⟨Ne.symm hk_eq, fun h1 ↦ hk_neg (neg_eq_iff_eq_neg.1 h1.symm),
            Ne.symm hk_neg, fun h1 ↦ hk_eq (neg_inj.1 h1.symm)⟩
        simp only [h0, k0, hdisj.1, ↓reduceIte]
        split_ifs <;> simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, ho h k, ho h (-k), ho (-h) k, ho (-h) (-k),
          hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2]

private lemma orthogonal_span_realFourierTorusLp_eq_bot (d : ℕ) :
    (Submodule.span ℝ (Set.range (realFourierTorusLp d)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  let fℂ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := Complex.ofRealCLM.compLp f
  have hmode (h : Fin d → ℤ) : ⟪l2TorusComplexMode d h, fℂ⟫_ℂ = 0 := by
    have h0 := hf (realFourierTorusLp d h) (Submodule.subset_span ⟨h, rfl⟩)
    have hn := hf (realFourierTorusLp d (-h)) (Submodule.subset_span ⟨-h, rfl⟩)
    have h0C : ⟪Complex.ofRealCLM.compLp (realFourierTorusLp d h), fℂ⟫_ℂ = 0 := by
      rw [← l2Torus_real_inner_eq_re, h0, Complex.ofReal_zero]
    have hnC : ⟪Complex.ofRealCLM.compLp (realFourierTorusLp d (-h)), fℂ⟫_ℂ = 0 := by
      rw [← l2Torus_real_inner_eq_re, hn, Complex.ofReal_zero]
    by_cases hh0 : h = 0
    · subst hh0
      simpa [ofReal_realFourierTorusLp] using h0C
    · rw [ofReal_realFourierTorusLp] at h0C hnC
      simp only [hh0, neg_eq_zero, ↓reduceIte, isPosRep_neg hh0] at h0C hnC
      by_cases hpos : isPosRep h
      · simp only [hpos, ↓reduceIte] at h0C
        simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, neg_neg] at hnC
        rw [inner_smul_left, inner_add_left] at h0C
        rw [inner_smul_left, inner_sub_left] at hnC
        have hsum : ⟪l2TorusComplexMode d h, fℂ⟫_ℂ + ⟪l2TorusComplexMode d (-h), fℂ⟫_ℂ = 0 := by
          have hc : (((1 / Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
            exact_mod_cast (div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.2 zero_lt_two))
          have h0C' : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (⟪l2TorusComplexMode d h, fℂ⟫_ℂ + ⟪l2TorusComplexMode d (-h), fℂ⟫_ℂ) = 0 := h0C
          exact (mul_eq_zero.1 h0C').resolve_left (star_ne_zero.2 hc)
        have hdiff : ⟪l2TorusComplexMode d h, fℂ⟫_ℂ - ⟪l2TorusComplexMode d (-h), fℂ⟫_ℂ = 0 := by
          have hc : star (((1 / Real.sqrt 2 : ℝ) : ℂ) * -Complex.I) ≠ 0 := by
            simp [Real.sqrt_ne_zero'.2 zero_lt_two]
          exact (mul_eq_zero.1 hnC).resolve_left hc
        linear_combination (hsum + hdiff) / 2
      · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h0C
        simp only [hpos, Bool.not_false, ↓reduceIte, neg_neg] at hnC
        rw [inner_smul_left, inner_sub_left] at h0C
        rw [inner_smul_left, inner_add_left] at hnC
        have hsum : ⟪l2TorusComplexMode d (-h), fℂ⟫_ℂ + ⟪l2TorusComplexMode d h, fℂ⟫_ℂ = 0 := by
          have hc : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
            simp [Real.sqrt_ne_zero'.2 zero_lt_two]
          exact (mul_eq_zero.1 hnC).resolve_left hc
        have hdiff : ⟪l2TorusComplexMode d (-h), fℂ⟫_ℂ - ⟪l2TorusComplexMode d h, fℂ⟫_ℂ = 0 := by
          have hc : star (((1 / Real.sqrt 2 : ℝ) : ℂ) * -Complex.I) ≠ 0 := by
            simp [Real.sqrt_ne_zero'.2 zero_lt_two]
          exact (mul_eq_zero.1 h0C).resolve_left hc
        linear_combination (hsum - hdiff) / 2
  have hfℂ : fℂ = 0 := by
    let e := torusComplexVolEquiv d
    apply e.injective
    rw [map_zero]
    apply (UnitAddTorus.mFourierBasis (d := Fin d)).repr.injective
    ext h
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
      UnitAddTorus.coe_mFourierBasis, ← torusComplexVolEquiv_apply_mode, e.inner_map_map, hmode h]
  have hinner0 : (⟪f, f⟫_ℝ : ℂ) = 0 := by
    rw [l2Torus_real_inner_eq_re]
    change ⟪fℂ, fℂ⟫_ℂ = 0
    rw [hfℂ, inner_zero_left]
  exact inner_self_eq_zero.1 (Complex.ofReal_injective hinner0)

/-- Second countability of $L_2([0, 1]^d, \mathbb{R})$. -/
theorem secondCountable_l2Cube (d : ℕ) :
    SecondCountableTopology (Lp ℝ 2 (volume : Measure (UnitCube d))) := by
  let bT : HilbertBasis (Fin d → ℤ) ℝ (L2RealTorus d) :=
    HilbertBasis.mkOfOrthogonalEqBot (orthonormal_realFourierTorusLp d)
      (orthogonal_span_realFourierTorusLp_eq_bot d)
  let bC : HilbertBasis (Fin d → ℤ) ℝ (L2Cube d) :=
    HilbertBasis.ofRepr ((torusL2EquivCubeL2 d).symm.trans bT.repr)
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have : TopologicalSpace.SeparableSpace (L2Cube d) :=
    bC.repr.symm.surjective.denseRange.separableSpace bC.repr.symm.continuous
  exact UniformSpace.secondCountable_of_separable (L2Cube d)

private lemma orthonormal_periodicRealCubeVec (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Orthonormal ℝ (fun k : ℕ ↦
      torusL2EquivCubeL2 d (realFourierTorusLp d (periodicModeEquiv d hd ω k))) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [(torusL2EquivCubeL2 d).inner_map_map,
    orthonormal_iff_ite.1 (orthonormal_realFourierTorusLp d)]
  simp only [(periodicModeEquiv d hd ω).injective.eq_iff]

private lemma orthogonal_span_periodicRealCubeVec_eq_bot (d : ℕ) (hd : 1 ≤ d)
    (ω : (Fin d → ℤ) → ℝ) [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦
      torusL2EquivCubeL2 d (realFourierTorusLp d (periodicModeEquiv d hd ω k))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  apply (torusL2EquivCubeL2 d).symm.injective
  rw [map_zero]
  have hbot := orthogonal_span_realFourierTorusLp_eq_bot d
  rw [Submodule.eq_bot_iff] at hbot
  refine hbot _ ((Submodule.mem_orthogonal _ _).2 fun g hg ↦ ?_)
  have hmem : torusL2EquivCubeL2 d g ∈ Submodule.span ℝ (Set.range fun k : ℕ ↦
      torusL2EquivCubeL2 d (realFourierTorusLp d (periodicModeEquiv d hd ω k))) := by
    have hr : Set.range (realFourierTorusLp d) =
        (fun k ↦ realFourierTorusLp d (periodicModeEquiv d hd ω k)) '' Set.univ := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨(periodicModeEquiv d hd ω).symm y, by simpa using hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨_, hy⟩⟩
    have hspan : Submodule.span ℝ (Set.range (realFourierTorusLp d)) =
        Submodule.span ℝ (Set.range fun k ↦
          realFourierTorusLp d (periodicModeEquiv d hd ω k)) := by
      congr 1; simpa using hr
    rw [hspan] at hg
    have him : Submodule.map (torusL2EquivCubeL2 d : L2RealTorus d →ₗ[ℝ] L2Cube d)
        (Submodule.span ℝ (Set.range fun k ↦
          realFourierTorusLp d (periodicModeEquiv d hd ω k))) =
        Submodule.span ℝ (Set.range fun k ↦
          torusL2EquivCubeL2 d (realFourierTorusLp d (periodicModeEquiv d hd ω k))) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← him]
    exact Submodule.mem_map_of_mem hg
  have h0 := hf (torusL2EquivCubeL2 d g) hmem
  rwa [← (torusL2EquivCubeL2 d).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply] at h0

/-- Real Fourier orthonormal basis of $L_2([0, 1]^d, \mathbb{R})$ ordered by `periodicModeEquiv`,
so that the $k$-th basis vector corresponds to eigenvalue `periodicEigenvalue d hd ω k`. -/
noncomputable def periodicRealCubeBasis (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure (UnitCube d))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_periodicRealCubeVec d hd ω)
    (orthogonal_span_periodicRealCubeVec_eq_bot d hd ω)

private lemma periodicRealCubeBasis_apply (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) :
    periodicRealCubeBasis d hd ω k =
      torusL2EquivCubeL2 d (realFourierTorusLp d (periodicModeEquiv d hd ω k)) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_periodicRealCubeVec d hd ω)
    (orthogonal_span_periodicRealCubeVec_eq_bot d hd ω)) k

end RealFourierBasis

/-! ### 2. Pushforward Covariance Operator and Eigenpairs -/

section PushforwardCovariance

private lemma inner_torusL2EquivCubeL2_realFourier (d : ℕ) (h : Fin d → ℤ) (φ : L2Cube d) :
    ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ =
      ∫ x : UnitCube d, realFourierFun d h (cubeToTorus d x) * (φ : UnitCube d → ℝ) x := by
  rw [L2.inner_def]
  have hae1 := Lp.coeFn_compMeasurePreserving (realFourierTorusLp d h)
    (measurePreserving_cubeToTorus d)
  have hae2 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (volume : Measure (UnitAddTorus (Fin d))) (realFourierFun d h)
  have hae2' : (realFourierTorusLp d h : UnitAddTorus (Fin d) → ℝ) ∘ cubeToTorus d =ᵐ[volume]
      fun x : UnitCube d ↦ realFourierFun d h (cubeToTorus d x) :=
    (measurePreserving_cubeToTorus d).quasiMeasurePreserving.ae hae2
  refine integral_congr_ae ?_
  filter_upwards [hae1, hae2'] with x hx1 hx2
  rw [RCLike.inner_apply, conj_trivial]
  have hx1' : (torusL2EquivCubeL2 d (realFourierTorusLp d h) : UnitCube d → ℝ) x =
      (realFourierTorusLp d h : UnitAddTorus (Fin d) → ℝ) (cubeToTorus d x) := hx1
  have hx2' : (realFourierTorusLp d h : UnitAddTorus (Fin d) → ℝ) (cubeToTorus d x) =
      realFourierFun d h (cubeToTorus d x) := hx2
  rw [hx1', hx2', mul_comm]

private lemma inner_cos_sin_pair_eq (d : ℕ) (h : Fin d → ℤ) (φ ψ : L2Cube d) :
    (∫ x : UnitCube d,
        Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) * (φ : UnitCube d → ℝ) x) *
      (∫ y : UnitCube d,
        Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (y j : ℝ)) * (ψ : UnitCube d → ℝ) y) +
      (∫ x : UnitCube d,
        Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) * (φ : UnitCube d → ℝ) x) *
      (∫ y : UnitCube d,
        Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (y j : ℝ)) * (ψ : UnitCube d → ℝ) y) =
      (1 / 2 : ℝ) *
        (⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
          ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ +
        ⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), φ⟫_ℝ *
          ⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), ψ⟫_ℝ) := by
  rw [inner_torusL2EquivCubeL2_realFourier d h φ, inner_torusL2EquivCubeL2_realFourier d h ψ,
    inner_torusL2EquivCubeL2_realFourier d (-h) φ,
    inner_torusL2EquivCubeL2_realFourier d (-h) ψ]
  have hcos_eq (k : Fin d → ℤ) (x : UnitCube d) :
      (UnitAddTorus.mFourier k (cubeToTorus d x)).re =
        Real.cos (2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * (x j : ℝ)) := by
    have hprod : UnitAddTorus.mFourier k (cubeToTorus d x) =
        Complex.exp (((2 * Real.pi * ∑ j : Fin d,
          (k j : ℝ) * (x j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      change (∏ j : Fin d, fourier (k j) (cubeToTorus d x j)) = _
      simp only [cubeToTorus, cubeToTorus1, fourier_coe_apply]
      rw [← Complex.exp_sum]
      refine congrArg Complex.exp ?_
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hprod, Complex.exp_ofReal_mul_I_re]
  have hsin_eq (k : Fin d → ℤ) (x : UnitCube d) :
      (UnitAddTorus.mFourier k (cubeToTorus d x)).im =
        Real.sin (2 * Real.pi * ∑ j : Fin d, (k j : ℝ) * (x j : ℝ)) := by
    have hprod : UnitAddTorus.mFourier k (cubeToTorus d x) =
        Complex.exp (((2 * Real.pi * ∑ j : Fin d,
          (k j : ℝ) * (x j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      change (∏ j : Fin d, fourier (k j) (cubeToTorus d x j)) = _
      simp only [cubeToTorus, cubeToTorus1, fourier_coe_apply]
      rw [← Complex.exp_sum]
      refine congrArg Complex.exp ?_
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hprod, Complex.exp_ofReal_mul_I_im]
  by_cases h0 : h = 0
  · subst h0
    simp [realFourierFun]
    ring
  · have hn0 : -h ≠ 0 := neg_ne_zero.2 h0
    have hneg_rep := isPosRep_neg h0
    by_cases hpos : isPosRep h
    · have hpos_neg : ¬ isPosRep (-h) := by simp [hneg_rep, hpos]
      have hrf1 (x : UnitCube d) : realFourierFun d h (cubeToTorus d x) =
          Real.sqrt 2 * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) := by
        simp only [realFourierFun, h0, hpos, ↓reduceIte, ContinuousMap.coe_mk, hcos_eq]
      have hrf2 (x : UnitCube d) : realFourierFun d (-h) (cubeToTorus d x) =
          Real.sqrt 2 * Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) := by
        simp only [realFourierFun, hn0, hpos_neg, neg_neg, ↓reduceIte, Bool.false_eq_true,
          ContinuousMap.coe_mk, hsin_eq]
      simp_rw [hrf1, hrf2, mul_assoc, integral_const_mul]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      ring_nf
      rw [hsq]
      ring
    · have hpos_neg : isPosRep (-h) := by simp [hneg_rep, hpos]
      have hrf1 (x : UnitCube d) : realFourierFun d h (cubeToTorus d x) =
          -Real.sqrt 2 * Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) := by
        simp only [realFourierFun, h0, hpos, ↓reduceIte, Bool.false_eq_true,
          ContinuousMap.coe_mk, hsin_eq]
        have hsin_neg : Real.sin (2 * Real.pi * ∑ j : Fin d, ((-h) j : ℝ) * (x j : ℝ)) =
            -Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) := by
          rw [← Real.sin_neg]
          congr 1
          simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
        rw [hsin_neg]
        ring
      have hrf2 (x : UnitCube d) : realFourierFun d (-h) (cubeToTorus d x) =
          Real.sqrt 2 * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) := by
        simp only [realFourierFun, hn0, hpos_neg, ↓reduceIte, ContinuousMap.coe_mk, hcos_eq]
        have hcos_neg : Real.cos (2 * Real.pi * ∑ j : Fin d, ((-h) j : ℝ) * (x j : ℝ)) =
            Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) := by
          rw [← Real.cos_neg]
          congr 1
          simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
        rw [hcos_neg]
      simp_rw [hrf1, hrf2, mul_assoc, integral_const_mul]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      ring_nf
      rw [hsq]
      ring

private lemma summable_periodicRealKernel_terms_cube (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (x y : UnitCube d) :
    Summable fun h : Fin d → ℤ ↦
      (ω h ^ 2)⁻¹ * Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * ((x j : ℝ) - (y j : ℝ))) := by
  refine Summable.of_norm_bounded hω_sum.1 fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
  exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (Real.abs_cos_le_one _)

private lemma continuous_trig_cube (d : ℕ) (h : Fin d → ℤ) :
    Continuous (fun x : UnitCube d ↦
      Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ))) ∧
    Continuous (fun x : UnitCube d ↦
      Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ))) := by
  have hlin : Continuous fun x : UnitCube d ↦
      2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_subtype_val.comp (continuous_apply j)))
  exact ⟨Real.continuous_cos.comp hlin, Real.continuous_sin.comp hlin⟩

/-- **Pushforward covariance spectral theorem on $L_2([0,1]^d, \mathbb{R})$**: for any centered
Gaussian Borel probability measure $\mu$ on $C([0,1]^d, \mathbb{R})$ with covariance kernel
`periodicRealKernelOnCube d ω` (and symmetric `ω`), both `μ` and its pushforward
`ν := μ.map (ContinuousMap.toLp 2 volume ℝ)` are `IsGaussian`, `ν` has mean `0`, total trace
`∑' k, periodicEigenvalue d hd ω k`, and exact eigenpairs
`centeredCovarianceOperator ν (eb k) = periodicEigenvalue d hd ω k • eb k` along the real Fourier
basis `eb := periodicRealCubeBasis d hd ω`. -/
theorem centeredCovarianceOperator_cube_pushforward (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [hω_sum : Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0
      (periodicRealKernelOnCube d ω) μ) :
    let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := borel _
    have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := ⟨rfl⟩
    let ι : C(UnitCube d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (UnitCube d)) :=
      ContinuousMap.toLp 2 volume ℝ
    let ν := μ.map ι
    let eb := periodicRealCubeBasis d hd ω
    ProbabilityTheory.IsGaussian μ ∧
      ProbabilityTheory.IsGaussian ν ∧
      ν[id] = 0 ∧
      (∀ k : ℕ,
        ProbabilityTheory.centeredCovarianceOperator ν (eb k) =
          periodicEigenvalue d hd ω k • eb k) ∧
      (∫ z : Lp ℝ 2 (volume : Measure (UnitCube d)), ‖z‖ ^ 2 ∂ν) =
        ∑' k : ℕ, periodicEigenvalue d hd ω k ∧
      (∀ φ ψ : Lp ℝ 2 (volume : Measure (UnitCube d)),
        (∫ f : C(UnitCube d, ℝ), ⟪φ, ι f⟫_ℝ * ⟪ψ, ι f⟫_ℝ ∂μ) =
          ∑' k : ℕ, periodicEigenvalue d hd ω k * ⟪eb k, φ⟫_ℝ * ⟪eb k, ψ⟫_ℝ) := by
  let _ : MeasurableSpace (L2Cube d) := borel (L2Cube d)
  have : BorelSpace (L2Cube d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Cube d) := secondCountable_l2Cube d
  let ι : C(UnitCube d, ℝ) →L[ℝ] L2Cube d := ContinuousMap.toLp 2 volume ℝ
  let ν := μ.map ι
  let eb := periodicRealCubeBasis d hd ω
  have hGμ : ProbabilityTheory.IsGaussian μ := isGaussian_of_isMeanCovGaussianProcess hμ
  have hGν : ProbabilityTheory.IsGaussian ν := ProbabilityTheory.isGaussian_map ι
  have hmean_μ : (∫ f : C(UnitCube d, ℝ), f ∂μ) = 0 := by
    ext x
    change (∫ f : C(UnitCube d, ℝ), id f ∂μ) x = 0
    rw [hμ.isGaussianProcess.integral_continuousMap_apply (f := id) x]
    change (∫ f : C(UnitCube d, ℝ), f x ∂μ) = 0
    rw [hμ.integral_eq x]
    rfl
  have hmean_ν : ν[id] = 0 := by
    rw [integral_map ι.continuous.aemeasurable aestronglyMeasurable_id]
    have h1 := ι.integral_comp_comm (hμ.isGaussianProcess.integrable_continuousMap (f := id))
    change (∫ x : C(UnitCube d, ℝ), ι x ∂μ) = ι (∫ x : C(UnitCube d, ℝ), x ∂μ) at h1
    change (∫ x : C(UnitCube d, ℝ), ι x ∂μ) = 0
    rw [h1, hmean_μ, map_zero]
  have hcov_pair (φ ψ : L2Cube d) :
      (∫ f : C(UnitCube d, ℝ), ⟪φ, ι f⟫_ℝ * ⟪ψ, ι f⟫_ℝ ∂μ) =
        ∑' k : ℕ, periodicEigenvalue d hd ω k * ⟪eb k, φ⟫_ℝ * ⟪eb k, ψ⟫_ℝ := by
    have hmem_φ : Integrable (fun x : UnitCube d ↦ |(φ : UnitCube d → ℝ) x|) volume :=
      (Lp.memLp φ).abs.integrable one_le_two
    have hmem_ψ : Integrable (fun y : UnitCube d ↦ |(ψ : UnitCube d → ℝ) y|) volume :=
      (Lp.memLp ψ).abs.integrable one_le_two
    have hnorm_sq_int : Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖f‖ ^ 2) μ :=
      hμ.isGaussianProcess.integrable_norm_pow_continuousMap (f := id) 2
    have hinner_eq (g : L2Cube d) (f : C(UnitCube d, ℝ)) :
        ⟪g, ι f⟫_ℝ = ∫ x : UnitCube d, f x * (g : UnitCube d → ℝ) x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards
        [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (volume : Measure (UnitCube d)) f] with x hx
      rw [hx]; simp [mul_comm]
    have hint_K : Integrable
        (fun q : UnitCube d × UnitCube d ↦
          periodicRealKernelOnCube d ω q.1 q.2 * (φ : UnitCube d → ℝ) q.1 *
            (ψ : UnitCube d → ℝ) q.2)
        (volume.prod volume) := by
      have hK_bdd : ∀ q : UnitCube d × UnitCube d,
          ‖periodicRealKernelOnCube d ω q.1 q.2 * (φ : UnitCube d → ℝ) q.1 *
              (ψ : UnitCube d → ℝ) q.2‖ ≤
            (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹) *
              (|(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2|) := by
        intro q
        have hK_abs : |periodicRealKernelOnCube d ω q.1 q.2| ≤ ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ := by
          rw [periodicRealKernelOnCube_def]
          calc |∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ * Real.cos
                  (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * ((q.1 j : ℝ) - (q.2 j : ℝ)))|
              ≤ ∑' h : Fin d → ℤ, ‖(ω h ^ 2)⁻¹ * Real.cos
                  (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * ((q.1 j : ℝ) - (q.2 j : ℝ)))‖ :=
                norm_tsum_le_tsum_norm (summable_periodicRealKernel_terms_cube d ω q.1 q.2).norm
            _ ≤ ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ := by
                refine (summable_periodicRealKernel_terms_cube d ω q.1 q.2).norm.tsum_le_tsum
                  (fun h ↦ ?_) hω_sum.1
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
                exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (Real.abs_cos_le_one _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |periodicRealKernelOnCube d ω q.1 q.2| * |(φ : UnitCube d → ℝ) q.1| *
              |(ψ : UnitCube d → ℝ) q.2|
            ≤ (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹) * |(φ : UnitCube d → ℝ) q.1| *
              |(ψ : UnitCube d → ℝ) q.2| := by gcongr
          _ = (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹) *
              (|(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2|) := by ring
      have haesm_K : AEStronglyMeasurable
          (fun q : UnitCube d × UnitCube d ↦
            periodicRealKernelOnCube d ω q.1 q.2 * (φ : UnitCube d → ℝ) q.1 *
              (ψ : UnitCube d → ℝ) q.2)
          (volume.prod volume) := by
        have hK_cont : Continuous fun q : UnitCube d × UnitCube d ↦
            periodicRealKernelOnCube d ω q.1 q.2 := by
          have hsub (j : Fin d) :
              Continuous fun q : UnitCube d × UnitCube d ↦ (q.1 j : ℝ) - (q.2 j : ℝ) :=
            (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).sub
              (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))
          simp_rw [periodicRealKernelOnCube_def]
          refine continuous_tsum (fun h ↦ continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
              continuous_const.mul (hsub j)))))
            hω_sum.1 fun h q ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
          exact mul_le_of_le_one_right (inv_nonneg.2 (sq_nonneg _)) (Real.abs_cos_le_one _)
        have hφ_m := (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (UnitCube d)))
            (ν := (volume : Measure (UnitCube d))))
        have hψ_m := (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (UnitCube d)))
            (ν := (volume : Measure (UnitCube d))))
        exact (hK_cont.aestronglyMeasurable.mul hφ_m).mul hψ_m
      exact ((hmem_φ.mul_prod hmem_ψ).const_mul _).mono' haesm_K (ae_of_all _ hK_bdd)
    have hLHS_fubini :
        (∫ f : C(UnitCube d, ℝ), ⟪φ, ι f⟫_ℝ * ⟪ψ, ι f⟫_ℝ ∂μ) =
          ∫ x : UnitCube d, ∫ y : UnitCube d,
            periodicRealKernelOnCube d ω x y * (φ : UnitCube d → ℝ) x *
              (ψ : UnitCube d → ℝ) y := by
      have haesm_f : AEStronglyMeasurable
          (fun p : C(UnitCube d, ℝ) × (UnitCube d × UnitCube d) ↦
            p.1 p.2.1 * (φ : UnitCube d → ℝ) p.2.1 * (p.1 p.2.2 * (ψ : UnitCube d → ℝ) p.2.2))
          (μ.prod (volume.prod volume)) := by
        have h1 :
            Measurable (fun p : C(UnitCube d, ℝ) × (UnitCube d × UnitCube d) ↦ p.1 p.2.1) :=
          (continuous_eval.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable
        have h2 :
            Measurable (fun p : C(UnitCube d, ℝ) × (UnitCube d × UnitCube d) ↦ p.1 p.2.2) :=
          (continuous_eval.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).measurable
        have h3 : AEStronglyMeasurable
            (fun p : C(UnitCube d, ℝ) × (UnitCube d × UnitCube d) ↦ (φ : UnitCube d → ℝ) p.2.1)
            (μ.prod (volume.prod volume)) :=
          ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        have h4 : AEStronglyMeasurable
            (fun p : C(UnitCube d, ℝ) × (UnitCube d × UnitCube d) ↦ (ψ : UnitCube d → ℝ) p.2.2)
            (μ.prod (volume.prod volume)) :=
          ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
        exact ((h1.aestronglyMeasurable.mul h3).mul (h2.aestronglyMeasurable.mul h4))
      have hint_prod : Integrable
          (fun p : C(UnitCube d, ℝ) × (UnitCube d × UnitCube d) ↦
            p.1 p.2.1 * (φ : UnitCube d → ℝ) p.2.1 * (p.1 p.2.2 * (ψ : UnitCube d → ℝ) p.2.2))
          (μ.prod (volume.prod volume)) := by
        have hdom : Integrable
            (fun p : C(UnitCube d, ℝ) × (UnitCube d × UnitCube d) ↦
              ‖p.1‖ ^ 2 * (|(φ : UnitCube d → ℝ) p.2.1| * |(ψ : UnitCube d → ℝ) p.2.2|))
            (μ.prod (volume.prod volume)) :=
          hnorm_sq_int.mul_prod (hmem_φ.mul_prod hmem_ψ)
        refine hdom.mono' haesm_f (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have hfx : |p.1 p.2.1| ≤ ‖p.1‖ := ContinuousMap.norm_coe_le_norm p.1 p.2.1
        have hfy : |p.1 p.2.2| ≤ ‖p.1‖ := ContinuousMap.norm_coe_le_norm p.1 p.2.2
        calc |p.1 p.2.1| * |(φ : UnitCube d → ℝ) p.2.1| *
              (|p.1 p.2.2| * |(ψ : UnitCube d → ℝ) p.2.2|)
            ≤ ‖p.1‖ * |(φ : UnitCube d → ℝ) p.2.1| *
                (‖p.1‖ * |(ψ : UnitCube d → ℝ) p.2.2|) := by gcongr
          _ = ‖p.1‖ ^ 2 * (|(φ : UnitCube d → ℝ) p.2.1| * |(ψ : UnitCube d → ℝ) p.2.2|) := by
              ring
      have h1 : (∫ f : C(UnitCube d, ℝ), ⟪φ, ι f⟫_ℝ * ⟪ψ, ι f⟫_ℝ ∂μ) =
          ∫ f : C(UnitCube d, ℝ), ∫ q : UnitCube d × UnitCube d,
            f q.1 * (φ : UnitCube d → ℝ) q.1 * (f q.2 * (ψ : UnitCube d → ℝ) q.2)
            ∂(volume.prod volume) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
        dsimp only
        rw [hinner_eq φ f, hinner_eq ψ f,
          ← integral_prod_mul (fun x : UnitCube d ↦ f x * (φ : UnitCube d → ℝ) x)
            (fun y : UnitCube d ↦ f y * (ψ : UnitCube d → ℝ) y)]
      rw [h1, integral_integral_swap hint_prod]
      have h2 : (∫ q : UnitCube d × UnitCube d, ∫ f : C(UnitCube d, ℝ),
            f q.1 * (φ : UnitCube d → ℝ) q.1 * (f q.2 * (ψ : UnitCube d → ℝ) q.2) ∂μ
            ∂(volume.prod volume)) =
          ∫ q : UnitCube d × UnitCube d,
            periodicRealKernelOnCube d ω q.1 q.2 * (φ : UnitCube d → ℝ) q.1 *
              (ψ : UnitCube d → ℝ) q.2 ∂(volume.prod volume) := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only
        have hf_int : Integrable (fun f : C(UnitCube d, ℝ) ↦ f q.1 * f q.2) μ := by
          have := hμ.isGaussianProcess.integrable_prod_continuousMap (f := id)
          exact ((ContinuousMap.evalCLM ℝ (q.1, q.2)).integrable_comp this).congr
            (ae_of_all _ fun f ↦ by simp [ContinuousMap.prodMul_apply])
        have hrew : (fun f : C(UnitCube d, ℝ) ↦
              f q.1 * (φ : UnitCube d → ℝ) q.1 * (f q.2 * (ψ : UnitCube d → ℝ) q.2)) =
            fun f ↦ ((φ : UnitCube d → ℝ) q.1 * (ψ : UnitCube d → ℝ) q.2) * (f q.1 * f q.2) := by
          ext f; ring
        rw [hrew, integral_const_mul]
        have hcov := hμ.covariance_eq q.1 q.2
        rw [ProbabilityTheory.covariance_eq_sub
            ((hμ.isGaussianProcess.hasGaussianLaw_eval q.1).memLp_two)
            ((hμ.isGaussianProcess.hasGaussianLaw_eval q.2).memLp_two),
          hμ.integral_eq q.1, hμ.integral_eq q.2] at hcov
        simp only [Pi.zero_apply, mul_zero, sub_zero, Pi.mul_apply] at hcov
        rw [hcov]
        ring
      rw [h2]
      exact integral_prod _ hint_K
    have hRHS_expand :
        (∫ x : UnitCube d, ∫ y : UnitCube d,
            periodicRealKernelOnCube d ω x y * (φ : UnitCube d → ℝ) x * (ψ : UnitCube d → ℝ) y) =
          ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ *
            ((∫ x : UnitCube d, Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) *
                (φ : UnitCube d → ℝ) x) *
              (∫ y : UnitCube d, Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (y j : ℝ)) *
                (ψ : UnitCube d → ℝ) y) +
            (∫ x : UnitCube d, Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) *
                (φ : UnitCube d → ℝ) x) *
              (∫ y : UnitCube d, Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (y j : ℝ)) *
                (ψ : UnitCube d → ℝ) y)) := by
      let F : (Fin d → ℤ) → UnitCube d × UnitCube d → ℝ := fun h q ↦
        (ω h ^ 2)⁻¹ * Real.cos
          (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * ((q.1 j : ℝ) - (q.2 j : ℝ))) *
          (φ : UnitCube d → ℝ) q.1 * (ψ : UnitCube d → ℝ) q.2
      have hF_meas (h : Fin d → ℤ) : AEStronglyMeasurable (F h) (volume.prod volume) := by
        have hsub (j : Fin d) :
            Continuous fun q : UnitCube d × UnitCube d ↦ (q.1 j : ℝ) - (q.2 j : ℝ) :=
          (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).sub
            (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))
        have hc : Continuous fun q : UnitCube d × UnitCube d ↦
            (ω h ^ 2)⁻¹ * Real.cos (2 * Real.pi * ∑ j : Fin d,
              (h j : ℝ) * ((q.1 j : ℝ) - (q.2 j : ℝ))) :=
          continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
            (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hsub j))))
        have hφ_m := (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (UnitCube d)))
            (ν := (volume : Measure (UnitCube d))))
        have hψ_m := (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (UnitCube d)))
            (ν := (volume : Measure (UnitCube d))))
        exact (hc.aestronglyMeasurable.mul hφ_m).mul hψ_m
      have hF_int (h : Fin d → ℤ) : Integrable (F h) (volume.prod volume) := by
        refine ((hmem_φ.mul_prod hmem_ψ).const_mul (ω h ^ 2)⁻¹).mono' (hF_meas h)
          (ae_of_all _ fun q ↦ ?_)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
        calc (ω h ^ 2)⁻¹ * |Real.cos _| * |(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2|
            ≤ (ω h ^ 2)⁻¹ * 1 * |(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2| := by
              gcongr; exact Real.abs_cos_le_one _
          _ = (ω h ^ 2)⁻¹ * (|(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2|) := by ring
      have hF_sum : Summable fun h : Fin d → ℤ ↦
          ∫ q : UnitCube d × UnitCube d, ‖F h q‖ ∂(volume.prod volume) := by
        let cInt : ℝ := ∫ q : UnitCube d × UnitCube d,
          |(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2| ∂(volume.prod volume)
        refine (hω_sum.1.mul_right cInt).of_nonneg_of_le
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun h ↦ ?_
        calc (∫ q : UnitCube d × UnitCube d, ‖F h q‖ ∂(volume.prod volume))
            ≤ ∫ q : UnitCube d × UnitCube d,
                (ω h ^ 2)⁻¹ * (|(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2|)
                ∂(volume.prod volume) := by
              refine integral_mono (hF_int h).norm ((hmem_φ.mul_prod hmem_ψ).const_mul _) fun q ↦ ?_
              dsimp only [F]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
              calc (ω h ^ 2)⁻¹ * |Real.cos _| *
                    |(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2|
                  ≤ (ω h ^ 2)⁻¹ * 1 * |(φ : UnitCube d → ℝ) q.1| *
                      |(ψ : UnitCube d → ℝ) q.2| := by gcongr; exact Real.abs_cos_le_one _
                _ = (ω h ^ 2)⁻¹ *
                      (|(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2|) := by ring
          _ = (ω h ^ 2)⁻¹ * ∫ q : UnitCube d × UnitCube d,
                |(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2| ∂(volume.prod volume) :=
              integral_const_mul _ _
      have htsum_eq : (fun q : UnitCube d × UnitCube d ↦
            periodicRealKernelOnCube d ω q.1 q.2 * (φ : UnitCube d → ℝ) q.1 *
              (ψ : UnitCube d → ℝ) q.2) =
          fun q ↦ ∑' h : Fin d → ℤ, F h q := by
        ext q
        rw [periodicRealKernelOnCube_def, ← tsum_mul_right, ← tsum_mul_right]
      have hint_tsum := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
      have hprod_eq : (∫ x : UnitCube d, ∫ y : UnitCube d,
            periodicRealKernelOnCube d ω x y * (φ : UnitCube d → ℝ) x * (ψ : UnitCube d → ℝ) y) =
          ∫ q : UnitCube d × UnitCube d,
            periodicRealKernelOnCube d ω q.1 q.2 * (φ : UnitCube d → ℝ) q.1 *
              (ψ : UnitCube d → ℝ) q.2 ∂(volume.prod volume) :=
        (integral_prod _ hint_K).symm
      rw [hprod_eq, htsum_eq, hint_tsum]
      refine tsum_congr fun h ↦ ?_
      rw [integral_prod _ (hF_int h)]
      let cs : UnitCube d → ℝ := fun x ↦
        Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ))
      let sn : UnitCube d → ℝ := fun x ↦
        Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ))
      have hcos_sub (x y : UnitCube d) :
          F h (x, y) = (ω h ^ 2)⁻¹ *
            ((cs x * (φ : UnitCube d → ℝ) x) * (cs y * (ψ : UnitCube d → ℝ) y) +
              (sn x * (φ : UnitCube d → ℝ) x) * (sn y * (ψ : UnitCube d → ℝ) y)) := by
        dsimp only [F, cs, sn]
        have htrig : Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * ((x j : ℝ) - (y j : ℝ))) =
            Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) *
              Real.cos (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (y j : ℝ)) +
            Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (x j : ℝ)) *
              Real.sin (2 * Real.pi * ∑ j : Fin d, (h j : ℝ) * (y j : ℝ)) := by
          rw [← Real.cos_sub]
          congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
        rw [htrig]; ring
      have hprod_mul_eq : (∫ x : UnitCube d, ∫ y : UnitCube d, F h (x, y)) =
          (ω h ^ 2)⁻¹ * ∫ q : UnitCube d × UnitCube d,
            ((cs q.1 * (φ : UnitCube d → ℝ) q.1) * (cs q.2 * (ψ : UnitCube d → ℝ) q.2) +
              (sn q.1 * (φ : UnitCube d → ℝ) q.1) * (sn q.2 * (ψ : UnitCube d → ℝ) q.2))
            ∂(volume.prod volume) := by
        rw [← integral_prod _ (hF_int h)]
        have hrew : (fun q : UnitCube d × UnitCube d ↦ F h q) = fun q ↦
            (ω h ^ 2)⁻¹ *
              ((cs q.1 * (φ : UnitCube d → ℝ) q.1) * (cs q.2 * (ψ : UnitCube d → ℝ) q.2) +
                (sn q.1 * (φ : UnitCube d → ℝ) q.1) * (sn q.2 * (ψ : UnitCube d → ℝ) q.2)) :=
          funext fun q ↦ hcos_sub q.1 q.2
        rw [hrew, integral_const_mul]
      have hIntCos1 : Integrable (fun q : UnitCube d × UnitCube d ↦
          (cs q.1 * (φ : UnitCube d → ℝ) q.1) * (cs q.2 * (ψ : UnitCube d → ℝ) q.2))
          (volume.prod volume) := by
        refine (hmem_φ.mul_prod hmem_ψ).mono' ?_ (ae_of_all _ fun q ↦ ?_)
        · have hc1 : AEStronglyMeasurable cs (volume : Measure (UnitCube d)) :=
            (continuous_trig_cube d h).1.aestronglyMeasurable
          exact ((hc1.mul (Lp.aestronglyMeasurable φ)).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (UnitCube d)))
              (ν := (volume : Measure (UnitCube d))))).mul
            ((hc1.mul (Lp.aestronglyMeasurable ψ)).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (UnitCube d)))
              (ν := (volume : Measure (UnitCube d)))))
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          calc |cs q.1| * |(φ : UnitCube d → ℝ) q.1| * (|cs q.2| * |(ψ : UnitCube d → ℝ) q.2|)
              ≤ 1 * |(φ : UnitCube d → ℝ) q.1| * (1 * |(ψ : UnitCube d → ℝ) q.2|) := by
                gcongr <;> exact Real.abs_cos_le_one _
            _ = |(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2| := by ring
      have hIntSin1 : Integrable (fun q : UnitCube d × UnitCube d ↦
          (sn q.1 * (φ : UnitCube d → ℝ) q.1) * (sn q.2 * (ψ : UnitCube d → ℝ) q.2))
          (volume.prod volume) := by
        refine (hmem_φ.mul_prod hmem_ψ).mono' ?_ (ae_of_all _ fun q ↦ ?_)
        · have hs1 : AEStronglyMeasurable sn (volume : Measure (UnitCube d)) :=
            (continuous_trig_cube d h).2.aestronglyMeasurable
          exact ((hs1.mul (Lp.aestronglyMeasurable φ)).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (UnitCube d)))
              (ν := (volume : Measure (UnitCube d))))).mul
            ((hs1.mul (Lp.aestronglyMeasurable ψ)).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (UnitCube d)))
              (ν := (volume : Measure (UnitCube d)))))
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          calc |sn q.1| * |(φ : UnitCube d → ℝ) q.1| * (|sn q.2| * |(ψ : UnitCube d → ℝ) q.2|)
              ≤ 1 * |(φ : UnitCube d → ℝ) q.1| * (1 * |(ψ : UnitCube d → ℝ) q.2|) := by
                gcongr <;> exact Real.abs_sin_le_one _
            _ = |(φ : UnitCube d → ℝ) q.1| * |(ψ : UnitCube d → ℝ) q.2| := by ring
      rw [hprod_mul_eq, integral_add hIntCos1 hIntSin1,
        integral_prod_mul (fun x : UnitCube d ↦ cs x * (φ : UnitCube d → ℝ) x)
          (fun y : UnitCube d ↦ cs y * (ψ : UnitCube d → ℝ) y),
        integral_prod_mul (fun x : UnitCube d ↦ sn x * (φ : UnitCube d → ℝ) x)
          (fun y : UnitCube d ↦ sn y * (ψ : UnitCube d → ℝ) y)]
    rw [hLHS_fubini, hRHS_expand]
    simp_rw [inner_cos_sin_pair_eq]
    have hsum1 : Summable fun h : Fin d → ℤ ↦
        (ω h ^ 2)⁻¹ * (1 / 2) *
          (⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ) := by
      refine (hω_sum.1.mul_right ((1 / 2 : ℝ) * (‖φ‖ * ‖ψ‖))).of_norm_bounded fun h ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.2 (sq_nonneg _)), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 : |⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ| ≤ ‖φ‖ := by
        simpa [(orthonormal_realFourierTorusLp d).1 h, (torusL2EquivCubeL2 d).norm_map _] using
          abs_real_inner_le_norm (torusL2EquivCubeL2 d (realFourierTorusLp d h)) φ
      have h2 : |⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ| ≤ ‖ψ‖ := by
        simpa [(orthonormal_realFourierTorusLp d).1 h, (torusL2EquivCubeL2 d).norm_map _] using
          abs_real_inner_le_norm (torusL2EquivCubeL2 d (realFourierTorusLp d h)) ψ
      calc (ω h ^ 2)⁻¹ * (1 / 2) *
            (|⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ| *
              |⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ|)
          ≤ (ω h ^ 2)⁻¹ * (1 / 2) * (‖φ‖ * ‖ψ‖) := by gcongr
        _ = (ω h ^ 2)⁻¹ * ((1 / 2 : ℝ) * (‖φ‖ * ‖ψ‖)) := by ring
    have hsum2 : Summable fun h : Fin d → ℤ ↦
        (ω h ^ 2)⁻¹ * (1 / 2) *
          (⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), ψ⟫_ℝ) := by
      rw [← (Equiv.neg (Fin d → ℤ)).summable_iff]
      refine hsum1.congr fun h ↦ ?_
      simp [hω_sym h]
    have hsplit_eq : (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ * ((1 / 2 : ℝ) *
          (⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ +
          ⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), ψ⟫_ℝ))) =
        (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ * (1 / 2) *
          (⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ)) +
        (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ * (1 / 2) *
          (⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), ψ⟫_ℝ)) := by
      rw [← hsum1.tsum_add hsum2]
      exact tsum_congr fun h ↦ by ring
    have hneg_tsum : (∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ * (1 / 2) *
          (⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d (-h)), ψ⟫_ℝ)) =
        ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ * (1 / 2) *
          (⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
            ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ) := by
      rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
      exact tsum_congr fun h ↦ by simp [hω_sym h]
    rw [hsplit_eq, hneg_tsum, ← hsum1.tsum_add hsum1]
    have hZ : (∑' h : Fin d → ℤ,
          ((ω h ^ 2)⁻¹ * (1 / 2) *
            (⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
              ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ) +
          (ω h ^ 2)⁻¹ * (1 / 2) *
            (⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
              ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ))) =
        ∑' h : Fin d → ℤ, (ω h ^ 2)⁻¹ *
          ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), φ⟫_ℝ *
          ⟪torusL2EquivCubeL2 d (realFourierTorusLp d h), ψ⟫_ℝ :=
      tsum_congr fun h ↦ by ring
    rw [hZ, ← (periodicModeEquiv d hd ω).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [periodicRealCubeBasis_apply, periodicEigenvalue_def]
  have heig (k : ℕ) :
      ProbabilityTheory.centeredCovarianceOperator ν (eb k) =
        periodicEigenvalue d hd ω k • eb k := by
    refine ext_inner_right ℝ fun ψ ↦ ?_
    have hLp : MemLp id 2 ν := ProbabilityTheory.IsGaussian.memLp_id ν 2 (by simp)
    rw [ProbabilityTheory.inner_centeredCovarianceOperator_eq_integral hLp (eb k) ψ,
      integral_map ι.continuous.aemeasurable (by fun_prop)]
    have hrew : (fun f : C(UnitCube d, ℝ) ↦ ⟪ι f - ν[id], eb k⟫_ℝ * ⟪ι f - ν[id], ψ⟫_ℝ) =
        fun f ↦ ⟪eb k, ι f⟫_ℝ * ⟪ψ, ι f⟫_ℝ := funext fun f ↦ by
      rw [hmean_ν, sub_zero, real_inner_comm (ι f) (eb k), real_inner_comm (ι f) ψ]
    rw [hrew, hcov_pair (eb k) ψ, tsum_eq_single k]
    · rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 k, one_pow, mul_one, inner_smul_left,
        RCLike.conj_to_real]
    · intro m hm
      rw [eb.orthonormal.2 hm, mul_zero, zero_mul]
  have htr : (∫ z : L2Cube d, ‖z‖ ^ 2 ∂ν) = ∑' k : ℕ, periodicEigenvalue d hd ω k := by
    have hLp : MemLp id 2 ν := ProbabilityTheory.IsGaussian.memLp_id ν 2 (by simp)
    have hparse :=
      ProbabilityTheory.tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq hLp eb
    simp_rw [hmean_ν, sub_zero] at hparse
    rw [← hparse]
    refine tsum_congr fun k ↦ ?_
    rw [heig k, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      eb.orthonormal.1 k, one_pow, mul_one]
  exact ⟨hGμ, hGν, hmean_ν, heig, htr, hcov_pair⟩

end PushforwardCovariance

end Papers.arxiv_2304_14748
