module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.WeightedSchur
public import Papers.arxiv_2305_09461.SphericalPolar

/-!
# Spherical slice symmetry, reduced radial kernel, and `L^p(∏ᵢ S^{nᵢ - 1})` bound

This module formalizes the spherical reduction of Section 3 of Li–Fu–Hang (*Sharp constants for a
class of linear integral operators on higher-dimensional product spaces*, `arXiv:2305.09461`):

* `SphericalSliceSymmetric`: invariance of left and right spherical slice integrals of a radial
  kernel on `S^{d-1}`, established both under full orthogonal group `O(d)` invariance for all
  `d ≥ 1` (`sphericalSliceSymmetric_of_orthogonalGroup`) and under special orthogonal group `SO(d)`
  invariance for all `d ≥ 2` (`sphericalSliceSymmetric_of_specialOrthogonalGroup`).
* `reducedRadialKernel` (`H(t_1, …, t_m)`, eq. `(main_18)`): the reduced multiplicative convolution
  kernel on `(0, ∞)^m` obtained by integrating the homogeneous kernel against the unit vector
  `e_i = (1, 0, …, 0)` over `∏ᵢ S^{nᵢ - 1}`.
* `productSteinWeissConst` (`C`, eq. `(94)`): the multi-factor Stein–Weiss sharp constant
  `∫_{∏ᵢ ℝ^{nᵢ}} (∏ᵢ K_i(e_i, y_i) |y_i|^{-n_i / p}) dy`.
* `integrable_reducedRadialKernel_and_integral_eq`: equality
  `‖H‖_{L^1((0, ∞)^m, multHaarPi m)} = C` via multi-factor polar coordinates.
* `eLpNorm_sphericalSliceENNReal_le`: boundedness of the spherical slice operator on
  `L^p(∏ᵢ S^{nᵢ - 1})` with bound `H(r)` (`1 < p < ∞`) via weighted Schur's test.

## Source correspondence

* Section 3, eqs. `(12)`–`(16)`, `(main_27)`, `(main_18)`, `(304)`: spherical slice reduction,
  `L^p(∏ᵢ S^{nᵢ - 1})` operator bound, and `L^1((0, ∞)^m)` norm identity for `H`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2305_09461

section SingleSphereSymmetry

/-- A function on a normed space that is continuous on `{p | p ≠ 0}` is Borel measurable. -/
theorem measurable_of_continuousOn_compl_zero {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : ContinuousOn g {p : E | p ≠ 0}) :
    Measurable g := by
  classical
  intro s hs
  have hpre : g ⁻¹' s =
      (if g 0 ∈ s then ({0} : Set E) else ∅) ∪ ({p : E | p ≠ 0} ∩ g ⁻¹' s) := by
    ext p
    by_cases hp : p = 0
    · subst hp
      by_cases h0 : g 0 ∈ s <;> simp [h0]
    · simp [hp]
  have himg : (Subtype.val : {p : E | p ≠ 0} → E) '' ((fun x : {p : E | p ≠ 0} => g x.1) ⁻¹' s) =
      {p : E | p ≠ 0} ∩ g ⁻¹' s := by
    ext p
    simp [and_comm]
  rw [hpre, ← himg]
  refine MeasurableSet.union ?_
    ((MeasurableEmbedding.subtype_coe isOpen_ne.measurableSet).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hg).measurable hs))
  split_ifs
  · exact measurableSet_singleton 0
  · exact MeasurableSet.empty

/-- For a kernel `K₀` continuous away from `(0, 0)` on `ℝ^d × ℝ^d` (`d ≥ 1`), every spherical
slice `v ↦ K₀ (r • u) (s • v)` with `r ≠ 0 ∨ s ≠ 0` is continuous on `S^{d-1}`, hence
`volume.toSphere`-integrable. -/
theorem continuous_sphere_slice_right {d : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K₀) {p | p ≠ 0})
    {r s : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      K₀ (r • u.1) (s • v.1) := by
  refine hK_cont.comp_continuous (continuous_const.prodMk
    ((continuous_const (y := s)).smul continuous_subtype_val)) fun v => ?_
  simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and_or]
  rcases hrs with hr | hs
  · left
    intro hru
    have h0 : r = 0 ∨ u.1 = 0 := smul_eq_zero.mp hru
    rcases h0 with rfl | hu0
    · exact hr rfl
    · have h1 := norm_eq_of_mem_sphere u
      rw [hu0, norm_zero] at h1
      exact zero_ne_one h1
  · right
    intro hsv
    have h0 : s = 0 ∨ v.1 = 0 := smul_eq_zero.mp hsv
    rcases h0 with rfl | hv0
    · exact hs rfl
    · have h1 := norm_eq_of_mem_sphere v
      rw [hv0, norm_zero] at h1
      exact zero_ne_one h1

theorem continuous_sphere_slice_left {d : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K₀) {p | p ≠ 0})
    {r s : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0) (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      K₀ (r • u.1) (s • v.1) := by
  refine hK_cont.comp_continuous (((continuous_const (y := r)).smul continuous_subtype_val).prodMk
    continuous_const) fun u => ?_
  simp only [Set.mem_ofPred_eq, ne_eq, Prod.mk_eq_zero, not_and_or]
  rcases hrs with hr | hs
  · left
    intro hru
    have h0 : r = 0 ∨ u.1 = 0 := smul_eq_zero.mp hru
    rcases h0 with rfl | hu0
    · exact hr rfl
    · have h1 := norm_eq_of_mem_sphere u
      rw [hu0, norm_zero] at h1
      exact zero_ne_one h1
  · right
    intro hsv
    have h0 : s = 0 ∨ v.1 = 0 := smul_eq_zero.mp hsv
    rcases h0 with rfl | hv0
    · exact hs rfl
    · have h1 := norm_eq_of_mem_sphere v
      rw [hv0, norm_zero] at h1
      exact zero_ne_one h1

theorem integrable_sphere_slice_right {d : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K₀) {p | p ≠ 0})
    {r s : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => K₀ (r • u.1) (s • v.1))
      volume.toSphere :=
  (continuous_sphere_slice_right hK_cont hrs u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_sphere_slice_left {d : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_cont : ContinuousOn (Function.uncurry K₀) {p | p ≠ 0})
    {r s : ℝ} (hrs : r ≠ 0 ∨ s ≠ 0) (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => K₀ (r • u.1) (s • v.1))
      volume.toSphere :=
  (continuous_sphere_slice_left hK_cont hrs v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Spherical radial-slice symmetry of a nonnegative measurable kernel
`K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ` on `S^{d-1}` (`d ≥ 1`): for all
radii `r, s : ℝ` and unit vectors `u, v ∈ S^{d-1}`, both the left slice integral
`∫ w ∈ S^{d-1}, K₀(r • u, s • w) dσ(w)` and the right slice integral
`∫ w ∈ S^{d-1}, K₀(r • w, s • v) dσ(w)` equal the canonical slice integral at
`e₁ = unitBasisZero hd`. -/
def SphericalSliceSymmetric {d : ℕ} (hd : 1 ≤ d)
    (K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (r s : ℝ) (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
    (∫ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        K₀ (r • u.1) (s • w.1) ∂volume.toSphere) =
      (∫ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        K₀ (r • (unitBasisZero hd).1) (s • w.1) ∂volume.toSphere) ∧
    (∫ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        K₀ (r • w.1) (s • v.1) ∂volume.toSphere) =
      (∫ w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        K₀ (r • (unitBasisZero hd).1) (s • w.1) ∂volume.toSphere)

/-- Helper: if a nonnegative measurable kernel on `S^{d-1} × S^{d-1}` has constant left slices
`∫⁻ v, F(u, v) = A` and constant right slices `∫⁻ u, F(u, v) = B`, then `A = B` by Tonelli's
theorem and finiteness/positivity of `volume.toSphere univ`. -/
private theorem lintegral_sphere_left_eq_right {d : ℕ} (hd : 1 ≤ d)
    {F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞}
    (hF_meas : Measurable (Function.uncurry F))
    {A B : ℝ≥0∞}
    (hleft : ∀ u, ∫⁻ v, F u v ∂volume.toSphere = A)
    (hright : ∀ v, ∫⁻ u, F u v ∂volume.toSphere = B) :
    A = B := by
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  have hσ_pos : 0 < σ univ := by
    have hreal := toSphere_univ_euclidean_pos hd
    rw [Measure.real, ENNReal.toReal_pos_iff] at hreal
    exact hreal.1
  have hσ_top : σ univ ≠ ∞ := measure_ne_top σ univ
  have htonelli : A * σ univ = B * σ univ := by
    calc A * σ univ
        = ∫⁻ _ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, A ∂σ := by
          rw [lintegral_const]
      _ = ∫⁻ u, ∫⁻ v, F u v ∂σ ∂σ := lintegral_congr fun u => (hleft u).symm
      _ = ∫⁻ v, ∫⁻ u, F u v ∂σ ∂σ := lintegral_lintegral_swap hF_meas.aemeasurable
      _ = ∫⁻ _ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, B ∂σ := lintegral_congr hright
      _ = B * σ univ := by rw [lintegral_const]
  exact (ENNReal.mul_left_inj hσ_pos.ne' hσ_top).mp htonelli

/-- **Full orthogonal invariance implies `SphericalSliceSymmetric` for all `d ≥ 1`**: if
`K₀ : ℝ^d × ℝ^d → ℝ` is nonnegative, measurable, and invariant under `O(d)`, then its spherical
slice integrals are independent of the basepoint on `S^{d-1}` and agree in both arguments. -/
theorem sphericalSliceSymmetric_of_orthogonalGroup {d : ℕ} (hd : 1 ≤ d)
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K₀ x y)
    (hK_meas : Measurable (Function.uncurry K₀))
    (hK_orth : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      K₀ (orthLinearIsometryEquiv R x) (orthLinearIsometryEquiv R y) = K₀ x y) :
    SphericalSliceSymmetric hd K₀ := by
  intro r s u v
  let e := unitBasisZero hd
  let F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ :=
    fun w₁ w₂ => ENNReal.ofReal (K₀ (r • w₁.1) (s • w₂.1))
  have hF_meas : Measurable (Function.uncurry F) :=
    (hK_meas.comp
      (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (r • p.1.1, s • p.2.1))
      (((measurable_const_smul r).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        ((measurable_const_smul s).comp
          (measurable_subtype_coe.comp measurable_snd)))).ennreal_ofReal
  have hF_orth : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) w₁ w₂,
      F (orthSphereEquiv R w₁) (orthSphereEquiv R w₂) = F w₁ w₂ := by
    intro R w₁ w₂
    simp only [F, coe_orthSphereEquiv_apply, ← map_smul]
    rw [hK_orth]
  have hleft_lint : ∀ w₁, ∫⁻ w₂, F w₁ w₂ ∂volume.toSphere = ∫⁻ w₂, F e w₂ ∂volume.toSphere := by
    intro w₁
    obtain ⟨R, hR⟩ := exists_orthogonalGroup_sphere_eq hd e w₁
    have hRe : orthSphereEquiv R e = w₁ := Subtype.ext hR
    rw [← hRe, ← lintegral_toSphere_orth_comp R]
    refine lintegral_congr fun (w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) => ?_
    exact hF_orth R e w₂
  have hright_lint : ∀ w₂, ∫⁻ w₁, F w₁ w₂ ∂volume.toSphere = ∫⁻ w₁, F w₁ e ∂volume.toSphere := by
    intro w₂
    obtain ⟨R, hR⟩ := exists_orthogonalGroup_sphere_eq hd e w₂
    have hRe : orthSphereEquiv R e = w₂ := Subtype.ext hR
    rw [← hRe, ← lintegral_toSphere_orth_comp R]
    refine lintegral_congr fun (w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) => ?_
    exact hF_orth R w₁ e
  have hAB : (∫⁻ w₂, F e w₂ ∂volume.toSphere) = ∫⁻ w₁, F w₁ e ∂volume.toSphere :=
    lintegral_sphere_left_eq_right hd hF_meas hleft_lint hright_lint
  have hint_eq : ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ),
      Measurable g → (∀ w, 0 ≤ g w) →
      (∫ w, g w ∂volume.toSphere) = (∫⁻ w, ENNReal.ofReal (g w) ∂volume.toSphere).toReal := by
    intro g hg_meas hg_nn
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable
  have hm_left : ∀ w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Measurable fun w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      K₀ (r • w₁.1) (s • w₂.1) := fun w₁ =>
    hK_meas.comp (f := fun w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (r • w₁.1, s • w₂.1))
      (measurable_const.prodMk ((measurable_const_smul s).comp measurable_subtype_coe))
  have hm_right : ∀ w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Measurable fun w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      K₀ (r • w₁.1) (s • w₂.1) := fun w₂ =>
    hK_meas.comp (f := fun w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (r • w₁.1, s • w₂.1))
      (((measurable_const_smul r).comp measurable_subtype_coe).prodMk measurable_const)
  refine ⟨?_, ?_⟩
  · rw [hint_eq _ (hm_left u) (fun w => hK_nonneg _ _),
      hint_eq _ (hm_left e) (fun w => hK_nonneg _ _)]
    exact congrArg ENNReal.toReal (hleft_lint u)
  · rw [hint_eq _ (hm_right v) (fun w => hK_nonneg _ _),
      hint_eq _ (hm_left e) (fun w => hK_nonneg _ _)]
    exact congrArg ENNReal.toReal ((hright_lint v).trans hAB.symm)

/-- **Special orthogonal invariance implies `SphericalSliceSymmetric` for all `d ≥ 2`**: if
`K₀ : ℝ^d × ℝ^d → ℝ` is nonnegative, measurable, and invariant under `SO(d)` (`d ≥ 2`), then its
spherical slice integrals are independent of the basepoint on `S^{d-1}` and agree in both
arguments. -/
theorem sphericalSliceSymmetric_of_specialOrthogonalGroup {d : ℕ} (hd : 2 ≤ d)
    {K₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_nonneg : ∀ x y, 0 ≤ K₀ x y)
    (hK_meas : Measurable (Function.uncurry K₀))
    (hK_so : ∀ (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      K₀ (specialOrthLinearIsometryEquiv R x) (specialOrthLinearIsometryEquiv R y) = K₀ x y) :
    SphericalSliceSymmetric (le_trans (by norm_num) hd) K₀ := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  intro r s u v
  let e := unitBasisZero hd1
  let F : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ :=
    fun w₁ w₂ => ENNReal.ofReal (K₀ (r • w₁.1) (s • w₂.1))
  have hF_meas : Measurable (Function.uncurry F) :=
    (hK_meas.comp
      (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (r • p.1.1, s • p.2.1))
      (((measurable_const_smul r).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        ((measurable_const_smul s).comp
          (measurable_subtype_coe.comp measurable_snd)))).ennreal_ofReal
  have hF_so : ∀ (R : Matrix.specialOrthogonalGroup (Fin d) ℝ) w₁ w₂,
      F (orthSphereEquiv ⟨R.1, R.2.1⟩ w₁) (orthSphereEquiv ⟨R.1, R.2.1⟩ w₂) = F w₁ w₂ := by
    intro R w₁ w₂
    simp only [F, coe_orthSphereEquiv_apply, ← map_smul]
    exact congrArg ENNReal.ofReal (hK_so R (r • w₁.1) (s • w₂.1))
  have hleft_lint : ∀ w₁, ∫⁻ w₂, F w₁ w₂ ∂volume.toSphere = ∫⁻ w₂, F e w₂ ∂volume.toSphere := by
    intro w₁
    obtain ⟨R, hR⟩ := exists_specialOrthogonalGroup_sphere_eq hd e w₁
    have hRe : orthSphereEquiv ⟨R.1, R.2.1⟩ e = w₁ := Subtype.ext hR
    rw [← hRe, ← lintegral_toSphere_orth_comp ⟨R.1, R.2.1⟩]
    refine lintegral_congr fun (w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) => ?_
    exact hF_so R e w₂
  have hright_lint : ∀ w₂, ∫⁻ w₁, F w₁ w₂ ∂volume.toSphere = ∫⁻ w₁, F w₁ e ∂volume.toSphere := by
    intro w₂
    obtain ⟨R, hR⟩ := exists_specialOrthogonalGroup_sphere_eq hd e w₂
    have hRe : orthSphereEquiv ⟨R.1, R.2.1⟩ e = w₂ := Subtype.ext hR
    rw [← hRe, ← lintegral_toSphere_orth_comp ⟨R.1, R.2.1⟩]
    refine lintegral_congr fun (w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) => ?_
    exact hF_so R w₁ e
  have hAB : (∫⁻ w₂, F e w₂ ∂volume.toSphere) = ∫⁻ w₁, F w₁ e ∂volume.toSphere :=
    lintegral_sphere_left_eq_right hd1 hF_meas hleft_lint hright_lint
  have hint_eq : ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ),
      Measurable g → (∀ w, 0 ≤ g w) →
      (∫ w, g w ∂volume.toSphere) = (∫⁻ w, ENNReal.ofReal (g w) ∂volume.toSphere).toReal := by
    intro g hg_meas hg_nn
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable
  have hm_left : ∀ w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Measurable fun w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      K₀ (r • w₁.1) (s • w₂.1) := fun w₁ =>
    hK_meas.comp (f := fun w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (r • w₁.1, s • w₂.1))
      (measurable_const.prodMk ((measurable_const_smul s).comp measurable_subtype_coe))
  have hm_right : ∀ w₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Measurable fun w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      K₀ (r • w₁.1) (s • w₂.1) := fun w₂ =>
    hK_meas.comp (f := fun w₁ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (r • w₁.1, s • w₂.1))
      (((measurable_const_smul r).comp measurable_subtype_coe).prodMk measurable_const)
  refine ⟨?_, ?_⟩
  · rw [hint_eq _ (hm_left u) (fun w => hK_nonneg _ _),
      hint_eq _ (hm_left e) (fun w => hK_nonneg _ _)]
    exact congrArg ENNReal.toReal (hleft_lint u)
  · rw [hint_eq _ (hm_right v) (fun w => hK_nonneg _ _),
      hint_eq _ (hm_left e) (fun w => hK_nonneg _ _)]
    exact congrArg ENNReal.toReal ((hright_lint v).trans hAB.symm)

end SingleSphereSymmetry

section ReducedRadialKernel

/-- Fubini/Tonelli factorization for a product of measurable nonnegative functions over
`prodSphereMeasure n`. -/
theorem lintegral_prodSphereMeasure_prod {m : ℕ} {n : Fin m → ℕ}
    {f : ∀ i : Fin m, sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ u : ProdSphere n, ∏ i : Fin m, f i (u i) ∂prodSphereMeasure n) =
      ∏ i : Fin m, ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
        f i v ∂volume.toSphere := by
  induction m with
  | zero =>
    rw [lintegral_unique]
    simp [prodSphereMeasure_def]
  | succ k ih =>
    let n' : Fin k → ℕ := fun i => n i.succ
    let e_sph : ProdSphere n ≃ᵐ
        sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1 × ProdSphere n' :=
      MeasurableEquiv.piFinSuccAbove (fun i => sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1) 0
    have hmp : MeasurePreserving e_sph (prodSphereMeasure n)
        (volume.toSphere.prod (prodSphereMeasure n')) :=
      measurePreserving_piFinSuccAbove
        (fun i => (volume : Measure (EuclideanSpace ℝ (Fin (n i)))).toSphere) 0
    rw [← hmp.symm.lintegral_comp_emb e_sph.symm.measurableEmbedding]
    have hm_pair : Measurable fun a : sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1 × ProdSphere n' =>
        ∏ i : Fin (k + 1), f i (e_sph.symm a i) :=
      Finset.measurable_prod _ fun i _ =>
        (hf i).comp ((measurable_pi_apply i).comp e_sph.symm.measurable)
    rw [lintegral_prod _ hm_pair.aemeasurable]
    have h_inner : ∀ u0 : sphere (0 : EuclideanSpace ℝ (Fin (n 0))) 1,
        (∫⁻ u' : ProdSphere n', ∏ i : Fin (k + 1), f i (e_sph.symm (u0, u') i)
          ∂prodSphereMeasure n') =
          f 0 u0 * ∏ i : Fin k, ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (n' i))) 1,
            f i.succ v ∂volume.toSphere := by
      intro u0
      have hsplit : (fun u' : ProdSphere n' =>
          ∏ i : Fin (k + 1), f i (e_sph.symm (u0, u') i)) =
          fun u' : ProdSphere n' => f 0 u0 * ∏ i : Fin k, f i.succ (u' i) := by
        funext u'
        rw [Fin.prod_univ_succ]
        rfl
      rw [hsplit, lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
        (hf i.succ).comp (measurable_pi_apply i)), ih (fun i => hf i.succ)]
    simp_rw [h_inner]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- **Reduced multiplicative convolution kernel (`main_18`)** on `(0, ∞)^m` (`Fin m → PosReal`):
`H(t₁, …, t_m) = ∏_{i=1}^m t_i^{n_i / p'} ∫_{S^{n_i - 1}} K_i(e_i, t_i y'_i) dσ(y'_i)`,
where `p' = Real.conjExponent p`. -/
def reducedRadialKernel {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (t : Fin m → PosReal) : ℝ :=
  ∏ i : Fin m, (t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
    ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
      K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1) ∂volume.toSphere

/-- Unfolding lemma for `reducedRadialKernel`. -/
theorem reducedRadialKernel_def {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ) :
    reducedRadialKernel hn p K = fun t : Fin m → PosReal =>
      ∏ i : Fin m, (t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
        ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
          K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1) ∂volume.toSphere :=
  rfl

/-- Pointwise evaluation of `reducedRadialKernel`. -/
@[simp]
theorem reducedRadialKernel_apply {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (t : Fin m → PosReal) :
    reducedRadialKernel hn p K t =
      ∏ i : Fin m, (t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
        ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
          K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1) ∂volume.toSphere :=
  rfl

theorem reducedRadialKernel_nonneg {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y) (t : Fin m → PosReal) :
    0 ≤ reducedRadialKernel hn p K t := by
  refine Finset.prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (t i).2.le _) ?_
  exact integral_nonneg fun v => hK_nonneg i _ _

theorem measurable_reducedRadialKernel {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_meas : ∀ i, Measurable (Function.uncurry (K i))) :
    Measurable (reducedRadialKernel hn p K) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  have h1 : Measurable fun t : Fin m → PosReal =>
      (t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) :=
    (measurable_subtype_coe.comp (measurable_pi_apply i)).pow_const _
  have h2 : Measurable fun t : Fin m → PosReal =>
      ∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
        K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1) ∂volume.toSphere := by
    have hm_pair : Measurable (Function.uncurry fun (t : Fin m → PosReal)
        (v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1) =>
        K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1)) := by
      refine (hK_meas i).comp
        (f := fun q : (Fin m → PosReal) × sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ((unitBasisZero (hn i)).1, (q.1 i : ℝ) • q.2.1))
        (measurable_const.prodMk ?_)
      have ht_i : Measurable fun q : (Fin m → PosReal) ×
          sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 => (q.1 i : ℝ) :=
        measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)
      exact ht_i.smul (measurable_subtype_coe.comp measurable_snd)
    exact hm_pair.stronglyMeasurable.integral_prod_right'.measurable
  exact h1.mul h2

/-- **Multi-factor Stein–Weiss sharp constant (`thm:main_2`, eq. `(94)`)**:
`C = ∫_{∏ᵢ ℝ^{nᵢ}} (∏ᵢ K_i(e_i, y_i)) (∏ᵢ |y_i|^{-n_i / p}) dy`. -/
def productSteinWeissConst {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ) : ℝ :=
  ∫ y : ProdSpace n,
    (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
      (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p)) ∂prodVolume n

theorem productSteinWeissConst_def {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ) :
    productSteinWeissConst hn p K =
      ∫ y : ProdSpace n,
        (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
          (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p)) ∂prodVolume n :=
  rfl

theorem productSteinWeissConst_nonneg {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (p : ℝ)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y) :
    0 ≤ productSteinWeissConst hn p K := by
  refine integral_nonneg fun y => mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i _ => hK_nonneg i _ _
  · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _

/-- **`L^1((0, ∞)^m, multHaarPi m)` norm identity for `reducedRadialKernel` (eq. `(304)`)**:
for `1 < p < ∞`, if the kernels `K_i` are nonnegative and continuous away from `(0, 0)`, and the
weighted kernel `(∏ᵢ K_i(e_i, y_i)) (∏ᵢ |y_i|^{-n_i / p})` is `prodVolume n`-integrable, then
`reducedRadialKernel hn p K` is `multHaarPi m`-integrable and
`∫ t, reducedRadialKernel hn p K t ∂multHaarPi m = productSteinWeissConst hn p K`. -/
theorem integrable_reducedRadialKernel_and_integral_eq {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y)
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hC_int : Integrable (fun y : ProdSpace n =>
      (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
        (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))) (prodVolume n)) :
    Integrable (reducedRadialKernel hn p K) (multHaarPi m) ∧
      (∫ t, reducedRadialKernel hn p K t ∂multHaarPi m) = productSteinWeissConst hn p K := by
  have hK_meas : ∀ i, Measurable (Function.uncurry (K i)) := fun i =>
    measurable_of_continuousOn_compl_zero (hK_cont i)
  let g : ProdSpace n → ℝ := fun y =>
    (∏ i : Fin m, K i (unitBasisZero (hn i)).1 (y i)) *
      (∏ i : Fin m, ‖y i‖ ^ (-(n i : ℝ) / p))
  have hg_nn : ∀ y, 0 ≤ g y := fun y => mul_nonneg
    (Finset.prod_nonneg fun i _ => hK_nonneg i _ _)
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hg_meas : Measurable g := by
    refine (Finset.measurable_prod _ fun i _ =>
      (hK_meas i).comp (f := fun y : ProdSpace n => ((unitBasisZero (hn i)).1, y i))
        (measurable_const.prodMk (measurable_pi_apply i))).mul ?_
    exact Finset.measurable_prod _ fun i _ =>
      (continuous_norm.measurable.comp (measurable_pi_apply i)).pow_const _
  have hpolar := lintegral_prodVolume_eq_multHaarPi_prodSphere hn hg_meas.ennreal_ofReal
  have hpoint : ∀ t : Fin m → PosReal,
      ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) *
          ∫⁻ u : ProdSphere n, ENNReal.ofReal (g (radialSphereScale t u)) ∂prodSphereMeasure n =
        ENNReal.ofReal (reducedRadialKernel hn p K t) := by
    intro t
    have hp_conj : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
    have hexp_eq : ∀ i : Fin m,
        (t i : ℝ) ^ n i * (t i : ℝ) ^ (-(n i : ℝ) / p) =
          (t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) := by
      intro i
      rw [← Real.rpow_natCast, ← Real.rpow_add (t i).2]
      congr 1
      have hconj_sub : 1 - 1 / p = 1 / Real.conjExponent p := by
        have hinv := hp_conj.inv_add_inv_eq_one
        rw [one_div, one_div]
        linarith
      calc (n i : ℝ) + -(n i : ℝ) / p
          = (n i : ℝ) * (1 - 1 / p) := by ring
        _ = (n i : ℝ) * (1 / Real.conjExponent p) := by rw [hconj_sub]
        _ = (n i : ℝ) / Real.conjExponent p := by ring
    have h_inner_eq : ∀ u : ProdSphere n,
        ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i) * ENNReal.ofReal (g (radialSphereScale t u)) =
          ∏ i : Fin m, ENNReal.ofReal
            ((t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
              K i (unitBasisZero (hn i)).1 ((t i : ℝ) • (u i).1)) := by
      intro u
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => pow_nonneg (t i).2.le _),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
          mul_nonneg (Real.rpow_nonneg (t i).2.le _) (hK_nonneg i _ _))]
      congr 1
      simp only [g, radialSphereScale_apply, norm_smul, norm_eq_of_mem_sphere, mul_one]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.norm_of_nonneg (t i).2.le, ← hexp_eq i]
      ring
    rw [← lintegral_const_mul (ENNReal.ofReal (∏ i : Fin m, (t i : ℝ) ^ n i))
      (f := fun u : ProdSphere n => ENNReal.ofReal (g (radialSphereScale t u)))
      (hg_meas.ennreal_ofReal.comp
        ((measurable_radialSphereScale n).comp (measurable_const.prodMk measurable_id)))]
    simp_rw [h_inner_eq]
    have hm_factor : ∀ i : Fin m,
        Measurable fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ENNReal.ofReal
            (K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1)) := fun i =>
      ((hK_meas i).comp
        (f := fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ((unitBasisZero (hn i)).1, (t i : ℝ) • v.1))
        (measurable_const.prodMk
          ((measurable_const_smul (t i : ℝ)).comp measurable_subtype_coe))).ennreal_ofReal
    rw [lintegral_prodSphereMeasure_prod
      (f := fun i (v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1) =>
        ENNReal.ofReal ((t i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
          K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1)))
      (fun i => (measurable_const.mul ((hK_meas i).comp
        (f := fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ((unitBasisZero (hn i)).1, (t i : ℝ) • v.1))
        (measurable_const.prodMk
          ((measurable_const_smul (t i : ℝ)).comp measurable_subtype_coe)))).ennreal_ofReal)]
    rw [reducedRadialKernel, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      mul_nonneg (Real.rpow_nonneg (t i).2.le _) (integral_nonneg fun v => hK_nonneg i _ _))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (t i).2.le _)]
    rw [lintegral_const_mul _ (hm_factor i)]
    congr 1
    have hslice_int : Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
        K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1)) volume.toSphere := by
      simpa only [one_smul] using
        integrable_sphere_slice_right (hK_cont i) (Or.inl one_ne_zero) (unitBasisZero (hn i))
    have hint_sphere : (∫ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
        K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1) ∂volume.toSphere) =
        (∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1,
          ENNReal.ofReal (K i (unitBasisZero (hn i)).1 ((t i : ℝ) • v.1))
          ∂volume.toSphere).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => hK_nonneg i _ _)
        hslice_int.aestronglyMeasurable
    rw [hint_sphere, ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hslice_int.aestronglyMeasurable
      (ae_of_all _ fun v => hK_nonneg i _ _)).mpr hslice_int
  simp_rw [hpoint] at hpolar
  have hH_meas := measurable_reducedRadialKernel hn p hK_meas
  have hH_nn := reducedRadialKernel_nonneg hn p hK_nonneg
  have hg_lint_ne_top : (∫⁻ y : ProdSpace n, ENNReal.ofReal (g y) ∂prodVolume n) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hC_int.aestronglyMeasurable
      (ae_of_all _ hg_nn)).mpr hC_int
  have hH_lint_ne_top :
      (∫⁻ t : Fin m → PosReal, ENNReal.ofReal (reducedRadialKernel hn p K t) ∂multHaarPi m) ≠
        ∞ := by
    rw [← hpolar]
    exact hg_lint_ne_top
  have hH_int : Integrable (reducedRadialKernel hn p K) (multHaarPi m) :=
    (lintegral_ofReal_ne_top_iff_integrable hH_meas.aestronglyMeasurable
      (ae_of_all _ hH_nn)).mp hH_lint_ne_top
  refine ⟨hH_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hH_nn) hH_meas.aestronglyMeasurable,
    ← hpolar, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable]
  rfl

/-- Extended-real spherical slice operator at radial ratio `r : Fin m → PosReal` on
`ProdSphere n`. -/
def sphericalSliceENNReal {m : ℕ} {n : Fin m → ℕ} (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (r : Fin m → PosReal) (g : ProdSphere n → ℝ≥0∞) (u : ProdSphere n) : ℝ≥0∞ :=
  ∫⁻ v : ProdSphere n,
    ENNReal.ofReal (∏ i : Fin m,
      (r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) * K i (u i).1 ((r i : ℝ) • (v i).1)) *
      g v ∂prodSphereMeasure n

/-- Unfolding lemma for `sphericalSliceENNReal`. -/
theorem sphericalSliceENNReal_def {m : ℕ} {n : Fin m → ℕ} (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (r : Fin m → PosReal) (g : ProdSphere n → ℝ≥0∞) :
    sphericalSliceENNReal p K r g = fun u : ProdSphere n =>
      ∫⁻ v : ProdSphere n,
        ENNReal.ofReal (∏ i : Fin m,
          (r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) * K i (u i).1 ((r i : ℝ) • (v i).1)) *
          g v ∂prodSphereMeasure n :=
  rfl

/-- Pointwise evaluation of `sphericalSliceENNReal`. -/
@[simp]
theorem sphericalSliceENNReal_apply {m : ℕ} {n : Fin m → ℕ} (p : ℝ)
    (K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (r : Fin m → PosReal) (g : ProdSphere n → ℝ≥0∞) (u : ProdSphere n) :
    sphericalSliceENNReal p K r g u =
      ∫⁻ v : ProdSphere n,
        ENNReal.ofReal (∏ i : Fin m,
          (r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) * K i (u i).1 ((r i : ℝ) • (v i).1)) *
          g v ∂prodSphereMeasure n :=
  rfl

/-- **`L^p(∏ᵢ S^{nᵢ - 1})` operator bound for `sphericalSliceENNReal` (eq. `(16)`)**: for
`1 < p < ∞`, `‖S_r g‖_{L^p(∏ᵢ S^{nᵢ - 1})} ≤ H(r) ‖g‖_{L^p(∏ᵢ S^{nᵢ - 1})}`. -/
theorem eLpNorm_sphericalSliceENNReal_le {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) {p : ℝ} (hp1 : 1 < p)
    {K : ∀ i : Fin m, EuclideanSpace ℝ (Fin (n i)) → EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hK_nonneg : ∀ i x y, 0 ≤ K i x y)
    (hK_cont : ∀ i, ContinuousOn (Function.uncurry (K i)) {q | q ≠ 0})
    (hK_symm : ∀ i, SphericalSliceSymmetric (hn i) (K i))
    (r : Fin m → PosReal) {g : ProdSphere n → ℝ≥0∞} (hg : AEMeasurable g (prodSphereMeasure n)) :
    (∫⁻ u : ProdSphere n, (sphericalSliceENNReal p K r g u) ^ p ∂prodSphereMeasure n) ^ (1 / p) ≤
      ENNReal.ofReal (reducedRadialKernel hn p K r) *
        (∫⁻ v : ProdSphere n, g v ^ p ∂prodSphereMeasure n) ^ (1 / p) := by
  have hK_meas : ∀ i, Measurable (Function.uncurry (K i)) := fun i =>
    measurable_of_continuousOn_compl_zero (hK_cont i)
  have hp_conj : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp'0 : 0 < Real.conjExponent p := hp_conj.symm.pos
  have hinv_sum : 1 / Real.conjExponent p + 1 / p = 1 := by
    have hinv := hp_conj.inv_add_inv_eq_one
    rw [one_div, one_div]
    linarith
  let K_sph : ProdSphere n → ProdSphere n → ℝ≥0∞ := fun u v =>
    ENNReal.ofReal (∏ i : Fin m,
      (r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) * K i (u i).1 ((r i : ℝ) • (v i).1))
  have hK_sph_meas : Measurable (Function.uncurry K_sph) := by
    refine (Finset.measurable_prod _ fun i _ => ?_).ennreal_ofReal
    refine measurable_const.mul ((hK_meas i).comp
      (f := fun q : ProdSphere n × ProdSphere n => ((q.1 i).1, (r i : ℝ) • (q.2 i).1)) ?_)
    exact (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_const_smul (r i : ℝ)).comp
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)))
  have hrow : ∀ u : ProdSphere n,
      ∫⁻ v : ProdSphere n, K_sph u v ^ ((1 / Real.conjExponent p) * Real.conjExponent p) *
          (1 : ℝ≥0∞) ^ Real.conjExponent p ∂prodSphereMeasure n ≤
        ENNReal.ofReal (reducedRadialKernel hn p K r) * (1 : ℝ≥0∞) ^ Real.conjExponent p := by
    intro u
    simp only [one_div_mul_cancel hp'0.ne', ENNReal.rpow_one, ENNReal.one_rpow, mul_one]
    have hprod_eq : ∀ v : ProdSphere n,
        K_sph u v = ∏ i : Fin m, ENNReal.ofReal
          ((r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) * K i (u i).1 ((r i : ℝ) • (v i).1)) :=
      fun v => ENNReal.ofReal_prod_of_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (r i).2.le _) (hK_nonneg i _ _)
    simp_rw [hprod_eq]
    have hm_right : ∀ i : Fin m,
        Measurable fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ENNReal.ofReal (K i (u i).1 ((r i : ℝ) • v.1)) := fun i =>
      ((hK_meas i).comp
        (f := fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ((u i).1, (r i : ℝ) • v.1))
        (measurable_const.prodMk
          ((measurable_const_smul (r i : ℝ)).comp measurable_subtype_coe))).ennreal_ofReal
    rw [lintegral_prodSphereMeasure_prod
      (f := fun i (v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1) =>
        ENNReal.ofReal ((r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
          K i (u i).1 ((r i : ℝ) • v.1)))
      (fun i => (measurable_const.mul ((hK_meas i).comp
        (f := fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ((u i).1, (r i : ℝ) • v.1))
        (measurable_const.prodMk
          ((measurable_const_smul (r i : ℝ)).comp measurable_subtype_coe)))).ennreal_ofReal),
      reducedRadialKernel, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        mul_nonneg (Real.rpow_nonneg (r i).2.le _) (integral_nonneg fun v => hK_nonneg i _ _))]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (r i).2.le _)]
    rw [lintegral_const_mul _ (hm_right i)]
    congr 1
    have hslice_u : Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
        K i (u i).1 ((r i : ℝ) • v.1)) volume.toSphere := by
      simpa only [one_smul] using
        integrable_sphere_slice_right (hK_cont i) (Or.inl one_ne_zero) (u i)
    have hsymm := (hK_symm i 1 (r i : ℝ) (u i) (u i)).1
    simp only [one_smul] at hsymm
    rw [← hsymm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => hK_nonneg i _ _)
      hslice_u.aestronglyMeasurable, ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hslice_u.aestronglyMeasurable
      (ae_of_all _ fun v => hK_nonneg i _ _)).mpr hslice_u
  have hcol : ∀ v : ProdSphere n,
      ∫⁻ u : ProdSphere n, K_sph u v ^ ((1 / p) * p) *
          (1 : ℝ≥0∞) ^ p ∂prodSphereMeasure n ≤
        ENNReal.ofReal (reducedRadialKernel hn p K r) * (1 : ℝ≥0∞) ^ p := by
    intro v
    simp only [one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.one_rpow, mul_one]
    have hprod_eq : ∀ u : ProdSphere n,
        K_sph u v = ∏ i : Fin m, ENNReal.ofReal
          ((r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) * K i (u i).1 ((r i : ℝ) • (v i).1)) :=
      fun u => ENNReal.ofReal_prod_of_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (r i).2.le _) (hK_nonneg i _ _)
    simp_rw [hprod_eq]
    have hm_left : ∀ i : Fin m,
        Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          ENNReal.ofReal (K i u.1 ((r i : ℝ) • (v i).1)) := fun i =>
      ((hK_meas i).comp
        (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          (u.1, (r i : ℝ) • (v i).1))
        (measurable_subtype_coe.prodMk measurable_const)).ennreal_ofReal
    rw [lintegral_prodSphereMeasure_prod
      (f := fun i (u : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1) =>
        ENNReal.ofReal ((r i : ℝ) ^ ((n i : ℝ) / Real.conjExponent p) *
          K i u.1 ((r i : ℝ) • (v i).1)))
      (fun i => (measurable_const.mul ((hK_meas i).comp
        (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
          (u.1, (r i : ℝ) • (v i).1))
        (measurable_subtype_coe.prodMk measurable_const))).ennreal_ofReal),
      reducedRadialKernel, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        mul_nonneg (Real.rpow_nonneg (r i).2.le _) (integral_nonneg fun u => hK_nonneg i _ _))]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (r i).2.le _)]
    rw [lintegral_const_mul _ (hm_left i)]
    congr 1
    have hslice_v : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n i))) 1 =>
        K i u.1 ((r i : ℝ) • (v i).1)) volume.toSphere := by
      simpa only [one_smul] using
        integrable_sphere_slice_left (hK_cont i) (Or.inl one_ne_zero) (v i)
    have hsymm := (hK_symm i 1 (r i : ℝ) (v i) (v i)).2
    simp only [one_smul] at hsymm
    rw [← hsymm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => hK_nonneg i _ _)
      hslice_v.aestronglyMeasurable, ENNReal.ofReal_toReal]
    exact (lintegral_ofReal_ne_top_iff_integrable hslice_v.aestronglyMeasurable
      (ae_of_all _ fun u => hK_nonneg i _ _)).mpr hslice_v
  have hschur := MeasureTheory.lintegral_rpow_lintegral_mul_le_weighted
    (μ := prodSphereMeasure n) (ν := prodSphereMeasure n) (K := K_sph)
    hK_sph_meas.aemeasurable hp1 hp_conj le_rfl
    (δ₁ := 1 / Real.conjExponent p) (δ₂ := 1 / p)
    (by positivity) (by positivity) hinv_sum
    (h₁ := fun _ => 1) aemeasurable_const (ae_of_all _ fun _ => zero_lt_one)
    (ae_of_all _ fun _ => ENNReal.one_ne_top)
    (h₂ := fun _ => 1) aemeasurable_const
    (C₁ := ENNReal.ofReal (reducedRadialKernel hn p K r))
    (C₂ := ENNReal.ofReal (reducedRadialKernel hn p K r))
    (ae_of_all _ hrow) (ae_of_all _ hcol) hg
  have hconst : ENNReal.ofReal (reducedRadialKernel hn p K r) ^ (1 / Real.conjExponent p) *
      ENNReal.ofReal (reducedRadialKernel hn p K r) ^ (1 / p) =
      ENNReal.ofReal (reducedRadialKernel hn p K r) := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / Real.conjExponent p) (1 / p)
      (by positivity) (by positivity), hinv_sum, ENNReal.rpow_one]
  simpa only [sphericalSliceENNReal, K_sph, hconst] using hschur

end ReducedRadialKernel

end Papers.arxiv_2305_09461
