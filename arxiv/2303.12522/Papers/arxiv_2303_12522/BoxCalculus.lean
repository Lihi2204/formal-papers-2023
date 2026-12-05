module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.FisherIdentity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Periodic Hyperrectangle Calculus and Directional Integration by Parts (`arXiv:2303.12522`)

This module provides the hyperrectangle geometry, face periodicity predicates, directional
integration by parts, Schwarz partial-derivative commutation, and parametric box differentiation
used in the higher-dimensional Fisher-information identity of Section 6 (`\label{eq_dim}`) in
Bies and Cieślak (`arXiv:2303.12522`).

## Main declarations

* `Papers.«arxiv-2303.12522».boxSet`: closed hyperrectangle $\prod_{i=1}^d [a_i, b_i]$.
* `Papers.«arxiv-2303.12522».IsPeriodicOnBox`: face periodicity across $x_i = a_i$ and $x_i = b_i$.
* `Papers.«arxiv-2303.12522».coordDeriv`: coordinate directional derivative $\partial_{x_i} f(x)$.
* `Papers.«arxiv-2303.12522».integral_box_mul_fderiv_eq_neg`: periodic integration by parts along
  coordinate `i` on `boxSet a b`.
* `Papers.«arxiv-2303.12522».hasDerivAt_integral_box_param`: parametric differentiation under the
  hyperrectangle integral.
* `Papers.«arxiv-2303.12522».coordDeriv_comm`: symmetry of second coordinate partial derivatives.

## Source correspondence

* `main.tex`:
  * Section 6 (`\label{eq_dim}`): supporting periodic box calculus.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

/-! ### Box Geometry, Periodicity, and Coordinate Partial Derivatives -/

/-- Closed hyperrectangle `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def boxSet {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (a i) (b i)}

/-- Unfolding lemma for `boxSet`. -/
theorem boxSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Icc (a i) (b i)} :=
  rfl

/-- Periodicity of `f : EuclideanSpace ℝ (Fin d) → ℝ` across opposite faces `x_i = a_i` and
`x_i = b_i` of `boxSet a b`. -/
@[expose] def IsPeriodicOnBox {d : ℕ} (a b : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    f (WithLp.toLp 2 (Function.update x.ofLp i (a i))) =
      f (WithLp.toLp 2 (Function.update x.ofLp i (b i)))

/-- Unfolding lemma for `IsPeriodicOnBox`. -/
theorem isPeriodicOnBox_def {d : ℕ} (a b : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPeriodicOnBox a b f =
      ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        f (WithLp.toLp 2 (Function.update x.ofLp i (a i))) =
          f (WithLp.toLp 2 (Function.update x.ofLp i (b i))) :=
  rfl

/-- Coordinate partial derivative `∂_{x_i} f(x) = D f(x)(e_i)`. -/
@[expose] def coordDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Unfolding lemma for `coordDeriv`. -/
theorem coordDeriv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv f i x = fderiv ℝ f x (EuclideanSpace.single i 1) :=
  rfl

/-- `boxSet a b` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_boxSet {d : ℕ} (a b : Fin d → ℝ) : IsCompact (boxSet a b) := by
  have hbox_eq : boxSet a b =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi univ (fun j ↦ Icc (a j) (b j)) := by
    ext x
    simp only [boxSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  rw [hbox_eq]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isClosedEmbedding.isCompact_preimage
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- `volume.restrict (boxSet a b)` is a finite measure. -/
theorem isFiniteMeasure_boxSet {d : ℕ} (a b : Fin d → ℝ) :
    IsFiniteMeasure (volume.restrict (boxSet a b)) :=
  isFiniteMeasure_restrict.mpr (isCompact_boxSet a b).measure_lt_top.ne

/-- Coordinate projection `x ↦ x i` on `EuclideanSpace ℝ (Fin d)` as a continuous linear map. -/
def euclidCoordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

@[simp] theorem euclidCoordCLM_apply {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    euclidCoordCLM i v = v i := by
  simp [euclidCoordCLM]

/-- Coordinate projection preserves `ContDiff ℝ n`. -/
theorem contDiff_euclid_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {g : E → EuclideanSpace ℝ (Fin d)} (hg : ContDiff ℝ n g) (i : Fin d) :
    ContDiff ℝ n (fun p ↦ g p i) :=
  (euclidCoordCLM i).contDiff.comp hg

/-- Coordinate projection preserves `HasDerivAt`. -/
theorem hasDerivAt_euclid_apply {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {g' : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hg : HasDerivAt g g' t) (i : Fin d) :
    HasDerivAt (fun r ↦ g r i) (g' i) t :=
  (euclidCoordCLM i).hasFDerivAt.comp_hasDerivAt t hg

/-! ### Line Slices, Periodic Integration by Parts, and Parametric Differentiation -/

private lemma toLp_update_eq_add_single {d : ℕ} (z : Fin d → ℝ) (i : Fin d) (r : ℝ) :
    WithLp.toLp 2 (Function.update z i r) =
      WithLp.toLp 2 z + (r - z i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hj]

/-- Line-slice derivative along coordinate `i` when `f` has Fréchet derivative `f' x` at all
points `x ∈ boxSet a b`. -/
theorem hasDerivAt_coord_slice_on {d : ℕ} {a b : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hf : ∀ x ∈ boxSet a b, HasFDerivAt f (f' x) x)
    (i : Fin d) {z : Fin d → ℝ} (hz : ∀ j : Fin d, z j ∈ Icc (a j) (b j))
    {y : ℝ} (hy : y ∈ Icc (a i) (b i)) :
    HasDerivAt (fun r : ℝ ↦ f (WithLp.toLp 2 (Function.update z i r)))
      (f' (WithLp.toLp 2 (Function.update z i y)) (EuclideanSpace.single i 1)) y := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ WithLp.toLp 2 (Function.update z i r)
  have hγ_mem : γ y ∈ boxSet a b := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [γ, Function.update_self] using hy
    · simpa [γ, Function.update_of_ne hj] using hz j
  have hγ_eq : γ = fun r : ℝ ↦ WithLp.toLp 2 z + (r - z i) • EuclideanSpace.single i (1 : ℝ) :=
    funext (toLp_update_eq_add_single z i)
  have hγ : HasDerivAt γ (EuclideanSpace.single i 1) y := by
    rw [hγ_eq]
    have h1 := (((hasDerivAt_id' y).sub_const (z i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2 z)
    simpa only [one_smul] using h1
  exact (hf (γ y) hγ_mem).comp_hasDerivAt y hγ

/-- If `f` has Fréchet derivative `f'` on `boxSet a b` with `x ↦ f' x (e_i)` continuous on
`boxSet a b` and `f` periodic on `boxSet a b`, then `∫ x in boxSet a b, f' x (e_i) = 0`. -/
theorem integral_box_fderiv_eq_zero {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hf : ∀ x ∈ boxSet a b, HasFDerivAt f (f' x) x) (i : Fin d)
    (hf'_cont : ContinuousOn (fun x ↦ f' x (EuclideanSpace.single i 1)) (boxSet a b))
    (hper : IsPeriodicOnBox a b f) :
    ∫ x in boxSet a b, f' x (EuclideanSpace.single i 1) = 0 := by
  have hbox_eq : boxSet a b =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.pi univ (fun j ↦ Icc (a j) (b j)) := by
    ext x
    simp only [boxSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin d)
  have hemb : MeasurableEmbedding (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).toMeasurableEquiv.measurableEmbedding
  have hpi_meas : MeasurableSet (Set.pi (univ : Set (Fin d)) (fun j ↦ Icc (a j) (b j))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hint_box : IntegrableOn (fun x ↦ f' x (EuclideanSpace.single i 1)) (boxSet a b) volume :=
    hf'_cont.integrableOn_compact (isCompact_boxSet a b)
  have hcongr_lp : (fun x : EuclideanSpace ℝ (Fin d) ↦ f' x (EuclideanSpace.single i 1)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        f' (WithLp.toLp 2 (WithLp.ofLp x)) (EuclideanSpace.single i 1) := by
    ext x; rw [WithLp.toLp_ofLp]
  rw [hbox_eq, hcongr_lp, hmp.setIntegral_preimage_emb hemb
    (fun z : Fin d → ℝ ↦ f' (WithLp.toLp 2 z) (EuclideanSpace.single i 1))
    (Set.pi univ fun j ↦ Icc (a j) (b j))]
  have hpi_vol : (volume : Measure (Fin d → ℝ)).restrict
      (Set.pi univ (fun j ↦ Icc (a j) (b j))) =
      Measure.pi (fun j : Fin d ↦ volume.restrict (Icc (a j) (b j))) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [hpi_vol]
  let c : ℝ := ∏ j : Fin d, (b j - a j)
  let μ : Fin d → Measure ℝ := fun j ↦
    (ENNReal.ofReal (b j - a j))⁻¹ • volume.restrict (Icc (a j) (b j))
  have hprob : ∀ j : Fin d, IsProbabilityMeasure (μ j) := fun j ↦ by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    have hpos : 0 < b j - a j := sub_pos.mpr (hab j)
    rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
  have hpi_scale : Measure.pi (fun j : Fin d ↦ volume.restrict (Icc (a j) (b j))) =
      ENNReal.ofReal c • Measure.pi μ := by
    refine Measure.pi_eq (μ := fun j : Fin d ↦ volume.restrict (Icc (a j) (b j))) fun s _ ↦ ?_
    simp only [Measure.pi_pi, smul_apply, smul_eq_mul, μ]
    rw [Finset.prod_mul_distrib, ← mul_assoc,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (sub_pos.mpr (hab j)).le),
      ← Finset.prod_mul_distrib]
    have h1 : (∏ x : Fin d, ENNReal.ofReal (b x - a x) * (ENNReal.ofReal (b x - a x))⁻¹) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        have hpos : 0 < b j - a j := sub_pos.mpr (hab j)
        exact ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top
    rw [h1, one_mul]
  have hint_pi : Integrable (fun z : Fin d → ℝ ↦
      f' (WithLp.toLp 2 z) (EuclideanSpace.single i 1)) (Measure.pi μ) := by
    have h1_base : Integrable (fun z : Fin d → ℝ ↦
        f' (WithLp.toLp 2 z) (EuclideanSpace.single i 1))
        (Measure.pi (fun j : Fin d ↦ volume.restrict (Icc (a j) (b j)))) := by
      rw [← hpi_vol]
      have h1_on : IntegrableOn (fun z : Fin d → ℝ ↦
          f' (WithLp.toLp 2 z) (EuclideanSpace.single i 1))
          (Set.pi univ fun j ↦ Icc (a j) (b j)) volume := by
        rw [← hmp.integrableOn_comp_preimage hemb, ← hbox_eq]
        exact hint_box.congr_fun (fun x _ ↦ congrFun hcongr_lp x)
          (isCompact_boxSet a b).measurableSet
      exact h1_on
    have hpi_inv : Measure.pi μ =
        (ENNReal.ofReal c)⁻¹ • Measure.pi (fun j : Fin d ↦ volume.restrict (Icc (a j) (b j))) := by
      have hc_pos : 0 < c := Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab j)
      rw [hpi_scale, smul_smul, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,
        one_smul]
    have hc_pos : 0 < c := Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab j)
    rw [hpi_inv]
    exact h1_base.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))
  rw [hpi_scale, integral_smul_measure, ENNReal.toReal_ofReal
    (Finset.prod_nonneg fun j _ ↦ (sub_pos.mpr (hab j)).le)]
  rw [← TauCeti.integral_integral_update_pi μ i hint_pi]
  have hae_box : ∀ᵐ z ∂Measure.pi μ, ∀ j : Fin d, z j ∈ Icc (a j) (b j) := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have hcompl : {z : Fin d → ℝ | ¬ z j ∈ Icc (a j) (b j)} =
        (fun z : Fin d → ℝ ↦ z j) ⁻¹' (Icc (a j) (b j))ᶜ := rfl
    rw [hcompl, ← Measure.map_apply (measurable_pi_apply j) measurableSet_Icc.compl,
      (measurePreserving_eval μ j).map_eq]
    simp [μ, smul_apply]
  rw [integral_eq_zero_of_ae (hae_box.mono fun z hz ↦ ?_), smul_zero]
  simp only [μ, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr (hab i)).le, smul_eq_mul, Pi.zero_apply]
  have hmaps : MapsTo (fun y : ℝ ↦ WithLp.toLp 2 (Function.update z i y))
      (Icc (a i) (b i)) (boxSet a b) := by
    intro y hy j
    by_cases hj : j = i
    · subst hj; simpa [Function.update_self] using hy
    · simpa [Function.update_of_ne hj] using hz j
  have hslice_cont : ContinuousOn (fun y : ℝ ↦
      f' (WithLp.toLp 2 (Function.update z i y)) (EuclideanSpace.single i 1))
      (Icc (a i) (b i)) :=
    hf'_cont.comp ((PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
      ((continuous_update i).comp (continuous_const.prodMk continuous_id))).continuousOn hmaps
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab i).le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hasDerivAt_coord_slice_on hf i hz (uIcc_of_le (hab i).le ▸ hy))
      (hslice_cont.intervalIntegrable_of_Icc (hab i).le)]
  have hp := hper i (WithLp.toLp 2 z)
  have hof : (WithLp.toLp 2 z).ofLp = z := rfl
  rw [hof] at hp
  rw [hp, sub_self, mul_zero]

/-- Integration by parts along coordinate `i` on `boxSet a b` for functions differentiable on
`boxSet a b` with continuous directional derivatives and periodic boundary values. -/
theorem integral_box_mul_fderiv_eq_neg {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hf : ∀ x ∈ boxSet a b, HasFDerivAt f (f' x) x)
    (hg : ∀ x ∈ boxSet a b, HasFDerivAt g (g' x) x)
    (hf_cont : ContinuousOn f (boxSet a b)) (hg_cont : ContinuousOn g (boxSet a b))
    (i : Fin d)
    (hf'_cont : ContinuousOn (fun x ↦ f' x (EuclideanSpace.single i 1)) (boxSet a b))
    (hg'_cont : ContinuousOn (fun x ↦ g' x (EuclideanSpace.single i 1)) (boxSet a b))
    (hper_f : IsPeriodicOnBox a b f) (hper_g : IsPeriodicOnBox a b g) :
    (∫ x in boxSet a b, f x * g' x (EuclideanSpace.single i 1)) =
      -(∫ x in boxSet a b, f' x (EuclideanSpace.single i 1) * g x) := by
  have hper_fg : IsPeriodicOnBox a b (fun x ↦ f x * g x) := fun j x ↦ by
    dsimp only; rw [hper_f j x, hper_g j x]
  let fg' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x ↦ f x • g' x + g x • f' x
  have h0 := integral_box_fderiv_eq_zero hab (f := fun x ↦ f x * g x) (f' := fg')
    (fun x hx ↦ (hf x hx).mul (hg x hx)) i
    ((hf_cont.mul hg'_cont).add (hg_cont.mul hf'_cont)) hper_fg
  have hi1 : IntegrableOn (fun x ↦ f x * g' x (EuclideanSpace.single i 1)) (boxSet a b) volume :=
    (hf_cont.mul hg'_cont).integrableOn_compact (isCompact_boxSet a b)
  have hi2 : IntegrableOn (fun x ↦ f' x (EuclideanSpace.single i 1) * g x) (boxSet a b) volume :=
    (hf'_cont.mul hg_cont).integrableOn_compact (isCompact_boxSet a b)
  have hcongr : EqOn (fun x ↦ fg' x (EuclideanSpace.single i 1))
      (fun x ↦ f x * g' x (EuclideanSpace.single i 1) +
        f' x (EuclideanSpace.single i 1) * g x) (boxSet a b) := fun x _ ↦ by
    simp only [fg', add_apply, smul_apply, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr,
    integral_add hi1 hi2] at h0
  linarith

/-- Parametric differentiation of `s ↦ ∫ x in boxSet a b, G (s, x)` at `t` when `G` and `∂_s G`
are continuous on `[t - δ, t + δ] ×ˢ boxSet a b`. -/
theorem hasDerivAt_integral_box_param {d : ℕ} {a b : Fin d → ℝ}
    {G G' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hG_cont : ContinuousOn G (Icc (t - δ) (t + δ) ×ˢ boxSet a b))
    (hG'_cont : ContinuousOn G' (Icc (t - δ) (t + δ) ×ˢ boxSet a b))
    (hderiv : ∀ s ∈ Ioo (t - δ) (t + δ), ∀ x ∈ boxSet a b,
      HasDerivAt (fun r ↦ G (r, x)) (G' (s, x)) s) :
    HasDerivAt (fun s ↦ ∫ x in boxSet a b, G (s, x)) (∫ x in boxSet a b, G' (t, x)) t := by
  have : IsFiniteMeasure (volume.restrict (boxSet a b)) := isFiniteMeasure_boxSet a b
  have hcomp_box : IsCompact (Icc (t - δ) (t + δ) ×ˢ boxSet a b) :=
    isCompact_Icc.prod (isCompact_boxSet a b)
  obtain ⟨C, hC⟩ := hcomp_box.exists_bound_of_continuousOn hG'_cont
  have ht_mem : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hball : Metric.ball t δ ⊆ Ioo (t - δ) (t + δ) := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith, by linarith⟩
  have hG_slice : ∀ s ∈ Metric.ball t δ, ContinuousOn (fun x ↦ G (s, x)) (boxSet a b) :=
    fun s hs ↦ hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨Ioo_subset_Icc_self (hball hs), hx⟩)
  have hG'_slice : ContinuousOn (fun x ↦ G' (t, x)) (boxSet a b) :=
    hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨Ioo_subset_Icc_self ht_mem, hx⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs ↦
      (hG_slice s hs).aestronglyMeasurable (isCompact_boxSet a b).measurableSet)
    ((hG_slice t (Metric.mem_ball_self hδ)).integrableOn_compact (isCompact_boxSet a b))
    (hG'_slice.aestronglyMeasurable (isCompact_boxSet a b).measurableSet)
    (ae_restrict_of_forall_mem (isCompact_boxSet a b).measurableSet fun x hx s hs ↦
      hC (s, x) ⟨Ioo_subset_Icc_self (hball hs), hx⟩)
    (integrableOn_const (hs := (isCompact_boxSet a b).measure_lt_top.ne))
    (ae_restrict_of_forall_mem (isCompact_boxSet a b).measurableSet fun x hx s hs ↦
      hderiv s (hball hs) x hx)).2

/-- Symmetry of second coordinate partial derivatives for `C²` scalar functions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem coordDeriv_comm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv (coordDeriv f i) j x = coordDeriv (coordDeriv f j) i x := by
  have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1))
      (fderiv ℝ f x ∘SL 0 + (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single i 1)) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const _ _)
  have hd2 : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1))
      (fderiv ℝ f x ∘SL 0 + (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const _ _)
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)
  rw [hd1.fderiv, hd2.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact ((hf.contDiffAt : ContDiffAt ℝ 2 f x).isSymmSndFDerivAt (by norm_num)).eq _ _

end Papers.arxiv_2303_12522
