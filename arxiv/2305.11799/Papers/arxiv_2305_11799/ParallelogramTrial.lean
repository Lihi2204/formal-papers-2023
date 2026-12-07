module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v4), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.NeumannSpectrum.DiffeomorphismPullback
public import Papers.arxiv_2305_11799.ParallelogramBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Pullback of Parallelograms onto the Unit Square and Trial-Function Calculus

Establishes the affine diffeomorphism mapping a parallelogram `P` onto `Q = (0, 1)²`, evaluates
its pullback matrix `\eqref{eq:Aparallelogram}` and weight `f = |P|⁻¹`, and computes the weighted
Dirichlet and `L²` forms on cosinoidal (`\eqref{eq:cosTest}`) and affine trial functions, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.paraToSquare`, `squareToPara`: affine diffeomorphism between `P` and
  `Q = (0, 1)²`.
* `Papers.arxiv_2305_11799.cosTrial`, `affineTrial`: cosinoidal and affine trial functions in
  `W^{1,2}(Q)`.

## Source correspondence

Corresponds to Section 3 (`main.tex:473-540`) of `main.tex`
(`arXiv:2305.11799v4`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

/-! ### Integration on the Unit Square, Affine Pullback, and Trial Functions -/

section TrialCalculus

private def euclid2EquivProd : E2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun y ↦ WithLp.toLp 2 (y 0, y 1)
      invFun := fun p ↦ !₂[p.ofLp.1, p.ofLp.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun y ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
    (fun y ↦ by rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl)
    (fun p ↦ by rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl)

private def euclid2MeasEquivProd : E2 ≃ᵐ ℝ × ℝ where
  toFun y := (y 0, y 1)
  invFun p := !₂[p.1, p.2]
  left_inv y := by apply WithLp.ofLp_injective; ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurable
  measurable_invFun := by
    change Measurable (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : E2))
    have heq : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : E2)) =
        fun p ↦ p.1 • (!₂[1, 0] : E2) + p.2 • (!₂[0, 1] : E2) := by
      ext p i; fin_cases i <;> simp
    rw [heq]; fun_prop

private theorem euclid2MeasEquivProd_apply (y : E2) :
    euclid2MeasEquivProd y = (y 0, y 1) := rfl

private theorem measurePreserving_euclid2MeasEquivProd :
    MeasurePreserving euclid2MeasEquivProd volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp ℝ ℝ).comp euclid2EquivProd.measurePreserving

/-- Fubini evaluation of the Lebesgue integral of a continuous function over `Q = (0, 1)²`. -/
theorem integral_unitSquareOpen {g : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) :
    (∫ y in (unitSquareOpen : Set E2), g (y 0) (y 1)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g s t := by
  have hpre : (unitSquareOpen : Set E2) =
      euclid2MeasEquivProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, euclid2MeasEquivProd_apply,
      squareOpen_def, Set.mem_ofPred_eq]
    tauto
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hmp := measurePreserving_euclid2MeasEquivProd.setIntegral_preimage_emb
    euclid2MeasEquivProd.measurableEmbedding (fun p : ℝ × ℝ ↦ g p.1 p.2)
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  rw [hpre]
  exact hmp.trans ((setIntegral_prod _ hint).trans (by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]))

/-- `∫_0^1 cos(π s) ds = 0`. -/
theorem integral_cos_pi : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero, integral_cos,
    mul_zero, mul_one, Real.sin_zero, Real.sin_pi, sub_self, smul_zero]

/-- `∫_0^1 cos(2π s) ds = 0`. -/
theorem integral_cos_two_pi : ∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s) = 0 := by
  have hne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hne, integral_cos,
    mul_zero, mul_one, Real.sin_zero, Real.sin_two_pi, sub_self, smul_zero]

/-- `∫_0^1 sin(π s) ds = 2 / π`. -/
theorem integral_sin_pi : ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) = 2 / Real.pi := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero, integral_sin,
    mul_zero, mul_one, Real.cos_zero, Real.cos_pi, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring

private theorem integral_sin_three_pi :
    ∫ s in (0 : ℝ)..1, Real.sin (3 * Real.pi * s) = 2 / (3 * Real.pi) := by
  have hne : (3 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.sin hne, integral_sin, mul_zero, mul_one,
    Real.cos_zero, show Real.cos (3 * Real.pi) = -1 by
      rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_pi], smul_eq_mul]
  field_simp [hne]; ring

/-- `∫_0^1 cos²(π s) ds = 1 / 2`. -/
theorem integral_cos_pi_sq : ∫ s in (0 : ℝ)..1, Real.cos (Real.pi * s) ^ 2 = 1 / 2 := by
  have hrew : (fun s : ℝ ↦ Real.cos (Real.pi * s) ^ 2) =
      fun s ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * s) := by
    ext s; have h2 := Real.cos_two_mul (Real.pi * s)
    rw [show 2 * (Real.pi * s) = 2 * Real.pi * s by ring] at h2; linarith
  rw [hrew, intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun _ : ℝ ↦ _).intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos_two_pi]
  simp

private theorem intervalIntegral_add_of_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, (f x + g x) = (∫ x in (0 : ℝ)..1, f x) + ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private theorem intervalIntegral_sub_of_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0 : ℝ)..1, (f x - g x) = (∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

/-- `∫_0^1 sin²(π s) ds = 1 / 2`. -/
theorem integral_sin_pi_sq : ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) ^ 2 = 1 / 2 := by
  have hrew : (fun s : ℝ ↦ Real.sin (Real.pi * s) ^ 2) =
      fun s ↦ (1 : ℝ) - Real.cos (Real.pi * s) ^ 2 := by
    ext s; linarith [Real.sin_sq_add_cos_sq (Real.pi * s)]
  rw [hrew, intervalIntegral_sub_of_cont continuous_const (by fun_prop),
    intervalIntegral.integral_const, integral_cos_pi_sq]
  norm_num

/-- `∫_0^1 (s - 1 / 2) ds = 0`. -/
theorem integral_sub_half : ∫ s in (0 : ℝ)..1, (s - 1 / 2) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 2 / 2) (s - 1 / 2) s := fun s _ ↦ by
    refine (((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).pow 2).div_const (2 : ℝ) |>.congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun _ : ℝ ↦ _).intervalIntegrable 0 1)]
  norm_num

/-- `∫_0^1 (s - 1 / 2)² ds = 1 / 12`. -/
theorem integral_sub_half_sq : ∫ s in (0 : ℝ)..1, (s - 1 / 2) ^ 2 = 1 / 12 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x - 1 / 2) ^ 3 / 3) ((s - 1 / 2) ^ 2) s := fun s _ ↦ by
    refine (((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).pow 3).div_const (3 : ℝ) |>.congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun _ : ℝ ↦ _).intervalIntegrable 0 1)]
  norm_num

/-- `∫_0^1 sin(π s) cos(π s) ds = 0`. -/
theorem integral_sin_pi_mul_cos_pi :
    ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) * Real.cos (Real.pi * s) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x) ^ 2 / (2 * Real.pi))
        (Real.sin (Real.pi * s) * Real.cos (Real.pi * s)) s := fun s _ ↦ by
    have h1 := ((Real.hasDerivAt_sin (Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul Real.pi)).pow 2
    refine (h1.div_const (2 * Real.pi)).congr_deriv ?_
    norm_num; field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun _ : ℝ ↦ _).intervalIntegrable 0 1)]
  simp [Real.sin_pi]

/-- `∫_0^1 (sin(π s) cos(2π s) + c cos(π s) sin(2π s)) ds = (-2 + 4 c) / (3π)`. -/
theorem integral_sin_cos_two_pi (c : ℝ) :
    ∫ s in (0 : ℝ)..1, (Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) +
      c * (Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s))) =
      (-2 + 4 * c) / (3 * Real.pi) := by
  have hrew : (fun s : ℝ ↦ Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) +
      c * (Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s))) =
      fun s ↦ ((1 + c) / 2) * Real.sin (3 * Real.pi * s) +
        ((c - 1) / 2) * Real.sin (Real.pi * s) := by
    ext s; have h3 := Real.sin_add (Real.pi * s) (2 * Real.pi * s)
    have h1 := Real.sin_sub (2 * Real.pi * s) (Real.pi * s)
    rw [show Real.pi * s + 2 * Real.pi * s = 3 * Real.pi * s by ring] at h3
    rw [show 2 * Real.pi * s - Real.pi * s = Real.pi * s by ring] at h1
    calc Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) +
            c * (Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s))
        = ((1 + c) / 2) * (Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * s) +
            Real.cos (Real.pi * s) * Real.sin (2 * Real.pi * s)) +
          ((c - 1) / 2) * (Real.sin (2 * Real.pi * s) * Real.cos (Real.pi * s) -
            Real.cos (2 * Real.pi * s) * Real.sin (Real.pi * s)) := by ring
      _ = ((1 + c) / 2) * Real.sin (3 * Real.pi * s) +
            ((c - 1) / 2) * Real.sin (Real.pi * s) := by rw [← h3, ← h1]
  rw [hrew, intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_three_pi, integral_sin_pi]
  field_simp [Real.pi_ne_zero]; ring

/-- `∫_0^1 sin(π s) sin(2π s) ds = 0`. -/
theorem integral_sin_pi_mul_sin_two_pi :
    ∫ s in (0 : ℝ)..1, Real.sin (Real.pi * s) * Real.sin (2 * Real.pi * s) = 0 := by
  have hrew : (fun s : ℝ ↦ Real.sin (Real.pi * s) * Real.sin (2 * Real.pi * s)) =
      fun s ↦ (1 / 2 : ℝ) * Real.cos (Real.pi * s) - (1 / 2 : ℝ) * Real.cos (3 * Real.pi * s) := by
    ext s; have h3 := Real.cos_add (Real.pi * s) (2 * Real.pi * s)
    have h1 := Real.cos_sub (2 * Real.pi * s) (Real.pi * s)
    rw [show Real.pi * s + 2 * Real.pi * s = 3 * Real.pi * s by ring] at h3
    rw [show 2 * Real.pi * s - Real.pi * s = Real.pi * s by ring] at h1
    linarith [mul_comm (Real.sin (2 * Real.pi * s)) (Real.sin (Real.pi * s)),
      mul_comm (Real.cos (2 * Real.pi * s)) (Real.cos (Real.pi * s))]
  have h3ne : (3 : ℝ) * Real.pi ≠ 0 := by positivity
  have hint3 : ∫ s in (0 : ℝ)..1, Real.cos (3 * Real.pi * s) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos h3ne, integral_cos, mul_zero, mul_one,
      Real.sin_zero, show Real.sin (3 * Real.pi) = 0 by
        rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
          Real.sin_pi], sub_self, smul_zero]
  rw [hrew, intervalIntegral_sub_of_cont (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_pi, hint3]
  ring

/-- `∫_0^1 (s - 1 / 2) sin(π s) ds = 0`. -/
theorem integral_sub_half_mul_sin_pi :
    ∫ s in (0 : ℝ)..1, (s - 1 / 2) * Real.sin (Real.pi * s) = 0 := by
  have hsym := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun x : ℝ ↦ (x - 1 / 2) * Real.sin (Real.pi * x)) (1 : ℝ)
  simp only [sub_self, sub_zero] at hsym
  have heq : (fun x : ℝ ↦ (1 - x - 1 / 2) * Real.sin (Real.pi * (1 - x))) =
      fun x ↦ -((x - 1 / 2) * Real.sin (Real.pi * x)) := by
    ext x
    have hsin : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [hsin]; ring
  rw [heq, intervalIntegral.integral_neg] at hsym; linarith

/-- Positivity `∫_0^1 (s - 1 / 2)² sin(π s) ds > 0`. -/
theorem integral_sub_half_sq_mul_sin_pi_pos :
    0 < ∫ s in (0 : ℝ)..1, (s - 1 / 2) ^ 2 * Real.sin (Real.pi * s) := by
  refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun s hs ↦ ?_)
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact mul_nonneg (sq_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1, Real.pi_pos])
        (by nlinarith [hs.2, Real.pi_pos]))
  · have hsin : 0 < Real.sin (Real.pi * (1 / 4)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact mul_pos (by norm_num) hsin

/-- Unit Lebesgue measure `volume (unitSquareOpen : Set E2) = 1`. -/
theorem volume_unitSquareOpen_eq_one : volume (unitSquareOpen : Set E2) = 1 := by
  have hpre : (unitSquareOpen : Set E2) =
      euclid2MeasEquivProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, euclid2MeasEquivProd_apply,
      squareOpen_def, Set.mem_ofPred_eq]
    tauto
  rw [hpre, measurePreserving_euclid2MeasEquivProd.measure_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]

/-- Construct a Sobolev `W^{1,2}(Q)` element on `Q = (0, 1)²` from continuous `u` and `g` with
`HasFDerivAt u (innerSL ℝ (g y)) y` on `Q`. -/
def mkUnitSquareW1p (u : E2 → ℝ) (g : E2 → E2) (hu : Continuous u) (hg : Continuous g)
    (hderiv : ∀ y ∈ (unitSquareOpen : Set E2), HasFDerivAt u (innerSL ℝ (g y)) y) :
    W1p volume unitSquareOpen 2 :=
  have hfin : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set E2)) := by
    rw [isFiniteMeasure_restrict, volume_unitSquareOpen_eq_one]; exact ENNReal.one_ne_top
  have hcomp : IsCompact (closure (unitSquareOpen : Set E2)) := by
    have hsub : closure (unitSquareOpen : Set E2) ⊆ Metric.closedBall (0 : E2) 2 :=
      isClosed_closedBall.closure_subset_iff.mpr fun y hy ↦ by
        rw [mem_closedBall, dist_zero_right]
        have hsq : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, squareOpen_def] at *
          simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    exact (ProperSpace.isCompact_closedBall (0 : E2) 2).of_isClosed_subset isClosed_closure hsub
  have hu_mem : MemLp u 2 (volume.restrict (unitSquareOpen : Set E2)) := by
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hu.continuousOn
    refine MemLp.of_bound hu.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with y hy
    exact hC y (subset_closure hy)
  have hg_mem : MemLp g 2 (volume.restrict (unitSquareOpen : Set E2)) := by
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
    refine MemLp.of_bound hg.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with y hy
    exact hC y (subset_closure hy)
  have hw : HasWeakFDerivOn volume unitSquareOpen (hu_mem.toLp u)
      (fun y ↦ innerSL ℝ (hg_mem.toLp g y)) := by
    have hcont_fd : ContinuousOn (fderiv ℝ u) (unitSquareOpen : Set E2) :=
      ((innerSL ℝ (E := E2)).continuous.comp hg).continuousOn.congr
        (fun y hy ↦ (hderiv y hy).fderiv)
    have hloc : LocallyIntegrableOn (fderiv ℝ u) (unitSquareOpen : Set E2) volume :=
      hcont_fd.locallyIntegrableOn unitSquareOpen.isOpen.measurableSet
    have hfd : HasWeakFDerivOn volume unitSquareOpen u (fderiv ℝ u) :=
      hasWeakFDerivOn_of_differentiableOn hloc (fun y hy ↦ (hderiv y hy).differentiableAt)
    refine (hfd.congr_ae hu_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet, hg_mem.coeFn_toLp]
      with y hy hgy
    rw [(hderiv y hy).fderiv, hgy]
  W1p.mk (hu_mem.toLp u) (hg_mem.toLp g) hw

/-- Almost-everywhere value representation for `mkUnitSquareW1p`. -/
theorem value_mkUnitSquareW1p_ae {u : E2 → ℝ} {g : E2 → E2} {hu : Continuous u}
    {hg : Continuous g}
    {hderiv : ∀ y ∈ (unitSquareOpen : Set E2), HasFDerivAt u (innerSL ℝ (g y)) y} :
    W1p.value (mkUnitSquareW1p u g hu hg hderiv) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      u := by
  dsimp only [mkUnitSquareW1p]; rw [W1p.value_mk]; exact MemLp.coeFn_toLp _

/-- Almost-everywhere weak-gradient representation for `mkUnitSquareW1p`. -/
theorem gradient_mkUnitSquareW1p_ae {u : E2 → ℝ} {g : E2 → E2} {hu : Continuous u}
    {hg : Continuous g}
    {hderiv : ∀ y ∈ (unitSquareOpen : Set E2), HasFDerivAt u (innerSL ℝ (g y)) y} :
    W1p.gradient (mkUnitSquareW1p u g hu hg hderiv) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      g := by
  dsimp only [mkUnitSquareW1p]; rw [W1p.gradient_mk]; exact MemLp.coeFn_toLp _

/-- Assemble Fréchet derivative on `E2` from coordinate partial derivatives. -/
theorem hasFDerivAt_unitSquare_of_partials {u u₀ u₁ : E2 → ℝ}
    (hu : ∀ y : E2, HasFDerivAt u (u₀ y • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      u₁ y • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y) (y : E2) :
    HasFDerivAt u (innerSL ℝ (!₂[u₀ y, u₁ y] : E2)) y := by
  refine (hu y).congr_fderiv ?_; ext v
  simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
    smul_apply, smul_eq_mul]
  change u₀ y * v.ofLp 0 + u₁ y * v.ofLp 1 = v.ofLp 0 * u₀ y + v.ofLp 1 * u₁ y; ring

/-- Fréchet derivative of the first Euclidean coordinate projection on `E2`. -/
theorem hasFDerivAt_coord0 (y : E2) :
    HasFDerivAt (fun z : E2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt

/-- Fréchet derivative of the second Euclidean coordinate projection on `E2`. -/
theorem hasFDerivAt_coord1 (y : E2) :
    HasFDerivAt (fun z : E2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) z)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt

/-- Fréchet derivative of `w ↦ sin(a w₀)` on `E2`. -/
theorem hasFDerivAt_sin_coord0 (a : ℝ) (z : E2) :
    HasFDerivAt (fun w : E2 ↦ Real.sin (a * w 0))
      ((a * Real.cos (a * z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
  have h := (Real.hasDerivAt_sin (a * z 0)).comp_hasFDerivAt z ((hasFDerivAt_coord0 z).const_mul a)
  exact h.congr_fderiv (by ext v; simp; ring)

/-- Fréchet derivative of `w ↦ sin(b w₁)` on `E2`. -/
theorem hasFDerivAt_sin_coord1 (b : ℝ) (z : E2) :
    HasFDerivAt (fun w : E2 ↦ Real.sin (b * w 1))
      ((b * Real.cos (b * z 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
  have h := (Real.hasDerivAt_sin (b * z 1)).comp_hasFDerivAt z ((hasFDerivAt_coord1 z).const_mul b)
  exact h.congr_fderiv (by ext v; simp; ring)

/-- Cosinoidal trial function `u(s, t) = α cos(π s) + β cos(π t)` in `W^{1,2}(Q)`
(`\eqref{eq:cosTest}`). -/
def cosTrial (α β : ℝ) : W1p volume unitSquareOpen 2 :=
  mkUnitSquareW1p (fun y ↦ α * Real.cos (Real.pi * y 0) + β * Real.cos (Real.pi * y 1))
    (fun y ↦ !₂[-Real.pi * α * Real.sin (Real.pi * y 0), -Real.pi * β * Real.sin (Real.pi * y 1)])
    (by fun_prop) (by fun_prop)
    (fun y _ ↦ hasFDerivAt_unitSquare_of_partials (fun z ↦ by
      have hd0 : HasFDerivAt (fun w : E2 ↦ α * Real.cos (Real.pi * w 0))
          ((-Real.pi * α * Real.sin (Real.pi * z 0)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z := by
        have h := ((Real.hasDerivAt_cos (Real.pi * z 0)).comp_hasFDerivAt z
          ((hasFDerivAt_coord0 z).const_mul Real.pi)).const_mul α
        exact h.congr_fderiv (by ext v; simp; ring)
      have hd1 : HasFDerivAt (fun w : E2 ↦ β * Real.cos (Real.pi * w 1))
          ((-Real.pi * β * Real.sin (Real.pi * z 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z := by
        have h := ((Real.hasDerivAt_cos (Real.pi * z 1)).comp_hasFDerivAt z
          ((hasFDerivAt_coord1 z).const_mul Real.pi)).const_mul β
        exact h.congr_fderiv (by ext v; simp; ring)
      exact hd0.add hd1) y)

/-- Almost-everywhere value of `cosTrial α β` on `Q`. -/
theorem value_cosTrial_ae (α β : ℝ) :
    W1p.value (cosTrial α β) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ α * Real.cos (Real.pi * y 0) + β * Real.cos (Real.pi * y 1) :=
  value_mkUnitSquareW1p_ae

/-- Almost-everywhere weak gradient of `cosTrial α β` on `Q`. -/
theorem gradient_cosTrial_ae (α β : ℝ) :
    W1p.gradient (cosTrial α β) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ !₂[-Real.pi * α * Real.sin (Real.pi * y 0),
        -Real.pi * β * Real.sin (Real.pi * y 1)] :=
  gradient_mkUnitSquareW1p_ae

/-- Affine linear trial function `u(s, t) = α (s - 1/2) + β (t - 1/2)` in `W^{1,2}(Q)`. -/
def affineTrial (α β : ℝ) : W1p volume unitSquareOpen 2 :=
  mkUnitSquareW1p (fun y ↦ α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) (fun _ ↦ !₂[α, β])
    (by fun_prop) (by fun_prop)
    (fun y _ ↦ hasFDerivAt_unitSquare_of_partials (fun z ↦
      ((hasFDerivAt_coord0 z).sub_const (1 / 2 : ℝ)).const_mul α |>.add
        (((hasFDerivAt_coord1 z).sub_const (1 / 2 : ℝ)).const_mul β)) y)

/-- Almost-everywhere value of `affineTrial α β` on `Q`. -/
theorem value_affineTrial_ae (α β : ℝ) :
    W1p.value (affineTrial α β) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2) :=
  value_mkUnitSquareW1p_ae

/-- Almost-everywhere weak gradient of `affineTrial α β` on `Q`. -/
theorem gradient_affineTrial_ae (α β : ℝ) :
    W1p.gradient (affineTrial α β) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun _ ↦ !₂[α, β] :=
  gradient_mkUnitSquareW1p_ae

private def paraToSquareLin (P : Parallelogram) : E2 →L[ℝ] E2 :=
  let D : ℝ := P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0
  { toFun := fun x ↦ !₂[D⁻¹ * (P.v₂ 1 * x 0 - P.v₂ 0 * x 1),
      D⁻¹ * (-P.v₁ 1 * x 0 + P.v₁ 0 * x 1)]
    map_add' := fun x y ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp <;> ring
    cont := by fun_prop }

private def squareToParaLin (P : Parallelogram) : E2 →L[ℝ] E2 :=
  { toFun := fun y ↦ y 0 • P.v₁ + y 1 • P.v₂
    map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
    map_smul' := fun c x ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    cont := by fun_prop }

private theorem paraToSquareLin_apply (P : Parallelogram) (x : E2) :
    paraToSquareLin P x =
      !₂[(P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * (P.v₂ 1 * x 0 - P.v₂ 0 * x 1),
        (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * (-P.v₁ 1 * x 0 + P.v₁ 0 * x 1)] := rfl

private theorem squareToParaLin_apply (P : Parallelogram) (y : E2) :
    squareToParaLin P y = y 0 • P.v₁ + y 1 • P.v₂ := rfl

/-- Affine diffeomorphism `Φ : P → Q = (0, 1)²` mapping `P` onto the unit square. -/
def paraToSquare (P : Parallelogram) (x : E2) : E2 := paraToSquareLin P (x - P.origin)

/-- Inverse affine diffeomorphism `Ψ = Φ⁻¹ : Q → P`. -/
def squareToPara (P : Parallelogram) (y : E2) : E2 := P.origin + squareToParaLin P y

/-- Right inverse `Φ(Ψ(y)) = y` on `E2`. -/
theorem paraToSquare_squareToPara (P : Parallelogram) (y : E2) :
    paraToSquare P (squareToPara P y) = y := by
  have hD := P.det_ne_zero
  apply WithLp.ofLp_injective; ext i; fin_cases i
  · simp only [paraToSquare, squareToPara, add_sub_cancel_left, paraToSquareLin_apply,
      squareToParaLin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
      Matrix.cons_val_zero]; field_simp [hD]; ring
  · simp only [paraToSquare, squareToPara, add_sub_cancel_left, paraToSquareLin_apply,
      squareToParaLin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hD]; ring

/-- Left inverse `Ψ(Φ(x)) = x` on `E2`. -/
theorem squareToPara_paraToSquare (P : Parallelogram) (x : E2) :
    squareToPara P (paraToSquare P x) = x := by
  have hD := P.det_ne_zero
  apply WithLp.ofLp_injective; ext i; fin_cases i
  · simp only [paraToSquare, squareToPara, paraToSquareLin_apply, squareToParaLin_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hD]; ring
  · simp only [paraToSquare, squareToPara, paraToSquareLin_apply, squareToParaLin_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hD]; ring

private theorem fderiv_paraToSquare (P : Parallelogram) (x : E2) :
    fderiv ℝ (paraToSquare P) x = paraToSquareLin P :=
  ((paraToSquareLin P).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const P.origin)).fderiv

private theorem fderiv_squareToPara (P : Parallelogram) (y : E2) :
    fderiv ℝ (squareToPara P) y = squareToParaLin P :=
  ((squareToParaLin P).hasFDerivAt.const_add P.origin).fderiv

private theorem det_paraToSquareLin (P : Parallelogram) :
    (paraToSquareLin P).det = (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : (paraToSquareLin P).toLinearMap (b 0) =
      !₂[(P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * P.v₂ 1,
        (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * (-P.v₁ 1)] := by
    apply WithLp.ofLp_injective; ext i; fin_cases i <;>
      simp [b, paraToSquareLin_apply, EuclideanSpace.basisFun_apply]
  have hb1 : (paraToSquareLin P).toLinearMap (b 1) =
      !₂[(P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * (-P.v₂ 0),
        (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * P.v₁ 0] := by
    apply WithLp.ofLp_injective; ext i; fin_cases i <;>
      simp [b, paraToSquareLin_apply, EuclideanSpace.basisFun_apply]
  change LinearMap.det (paraToSquareLin P).toLinearMap = _
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    b.coe_toBasis, hb0, hb1]
  simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hD := P.det_ne_zero; field_simp [hD]

private theorem abs_det_fderiv_paraToSquare (P : Parallelogram) (x : E2) :
    |(fderiv ℝ (paraToSquare P) x).det| = P.area⁻¹ := by
  rw [fderiv_paraToSquare, det_paraToSquareLin, abs_inv, P.area_apply]

/-- Constant pullback diffusion matrix `A = |P|⁻¹ [[ℓ₂², -ℓ₁ ℓ₂ cos φ], [-ℓ₁ ℓ₂ cos φ, ℓ₁²]]`
(`\eqref{eq:Aparallelogram}`). -/
def paraPullbackMat (P : Parallelogram) : Matrix (Fin 2) (Fin 2) ℝ :=
  P.area⁻¹ •
    !![P.side2 ^ 2, -P.side1 * P.side2 * Real.cos P.angle;
       -P.side1 * P.side2 * Real.cos P.angle, P.side1 ^ 2]

/-- Constant pullback weight `f(y) = |P|⁻¹` on `Q`. -/
theorem pullbackWeight_paraToSquare (P : Parallelogram) (y : E2) :
    pullbackWeight (paraToSquare P) (squareToPara P) y = P.area⁻¹ := by
  rw [pullbackWeight_apply, abs_det_fderiv_paraToSquare]

/-- Evaluation `pullbackMatrix (paraToSquare P) (squareToPara P) y = paraPullbackMat P`. -/
theorem pullbackMatrix_paraToSquare (P : Parallelogram) (y : E2) :
    pullbackMatrix (paraToSquare P) (squareToPara P) y = paraPullbackMat P := by
  rw [pullbackMatrix_apply, abs_det_fderiv_paraToSquare, inv_inv, fderiv_paraToSquare]
  dsimp only
  have hentry (i j : Fin 2) :
      LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
        (paraToSquareLin P).toLinearMap) i j =
        (paraToSquareLin P (WithLp.toLp 2 (Pi.single j 1))).ofLp i := by
    have h := congrFun
      (Matrix.toLin'_apply (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
        (paraToSquareLin P).toLinearMap)) (Pi.single j 1)) i
    rw [Matrix.toLin'_toMatrix'] at h
    exact (show LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
      (paraToSquareLin P).toLinearMap) i j =
      (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
        (paraToSquareLin P).toLinearMap) *ᵥ Pi.single j 1) i by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]).trans h.symm
  generalize hM_def : LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
    (paraToSquareLin P).toLinearMap) = M at hentry ⊢
  have hM00 : M 0 0 = (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * P.v₂ 1 := by
    rw [hentry]; simp [paraToSquareLin_apply]
  have hM01 : M 0 1 = (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * (-P.v₂ 0) := by
    rw [hentry]; simp [paraToSquareLin_apply]
  have hM10 : M 1 0 = (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * (-P.v₁ 1) := by
    rw [hentry]; simp [paraToSquareLin_apply]
  have hM11 : M 1 1 = (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹ * P.v₁ 0 := by
    rw [hentry]; simp [paraToSquareLin_apply]
  have hn1 : P.side1 ^ 2 = P.v₁ 0 ^ 2 + P.v₁ 1 ^ 2 := by
    rw [P.side1_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hn2 : P.side2 ^ 2 = P.v₂ 0 ^ 2 + P.v₂ 1 ^ 2 := by
    rw [P.side2_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hin : P.side1 * P.side2 * Real.cos P.angle = P.v₁ 0 * P.v₂ 0 + P.v₁ 1 * P.v₂ 1 := by
    rw [← P.inner_eq_mul_cos_angle, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hscale : P.area * ((P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹) ^ 2 = P.area⁻¹ := by
    have hD_sq : (P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0) ^ 2 = P.area ^ 2 := by
      rw [P.area_apply, sq_abs]
    have hA := P.area_pos.ne'; rw [inv_pow, hD_sq]; field_simp [hA]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [paraPullbackMat, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, smul_eq_mul, hM00, hM01, hM10, hM11]
  · calc P.area * (_ * _ + _ * _) = P.area * ((P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹) ^ 2 *
              (P.v₂ 0 ^ 2 + P.v₂ 1 ^ 2) := by ring
      _ = P.area⁻¹ * P.side2 ^ 2 := by rw [hscale, hn2]
  · calc P.area * (_ * _ + _ * _) = P.area * ((P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹) ^ 2 *
              (-(P.v₁ 0 * P.v₂ 0 + P.v₁ 1 * P.v₂ 1)) := by ring
      _ = P.area⁻¹ * (-P.side1 * P.side2 * Real.cos P.angle) := by rw [hscale, ← hin]; ring
  · calc P.area * (_ * _ + _ * _) = P.area * ((P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹) ^ 2 *
              (-(P.v₁ 0 * P.v₂ 0 + P.v₁ 1 * P.v₂ 1)) := by ring
      _ = P.area⁻¹ * (-P.side1 * P.side2 * Real.cos P.angle) := by rw [hscale, ← hin]; ring
  · calc P.area * (_ * _ + _ * _) = P.area * ((P.v₁ 0 * P.v₂ 1 - P.v₁ 1 * P.v₂ 0)⁻¹) ^ 2 *
              (P.v₁ 0 ^ 2 + P.v₁ 1 ^ 2) := by ring
      _ = P.area⁻¹ * P.side1 ^ 2 := by rw [hscale, hn1]

/-- `squareToPara P` maps `unitSquareOpen` into `P.toOpens`. -/
theorem mapsTo_squareToPara (P : Parallelogram) :
    MapsTo (squareToPara P) (unitSquareOpen : Set E2) (P.toOpens : Set E2) := by
  intro y hy; rw [squareOpen_def] at hy; rw [P.coe_toOpens, P.mem_set_iff]
  exact ⟨y 0, y 1, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, by
    simp [squareToPara, squareToParaLin_apply, add_assoc]⟩

/-- `paraToSquare P` maps `P.toOpens` into `unitSquareOpen`. -/
theorem mapsTo_paraToSquare (P : Parallelogram) :
    MapsTo (paraToSquare P) (P.toOpens : Set E2) (unitSquareOpen : Set E2) := by
  intro x hx; rw [P.coe_toOpens, P.mem_set_iff] at hx
  obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := hx
  have hx_eq : P.origin + s • P.v₁ + t • P.v₂ = squareToPara P !₂[s, t] := by
    simp [squareToPara, squareToParaLin_apply, add_assoc]
  rw [hx_eq, paraToSquare_squareToPara, squareOpen_def]; simpa using ⟨hs0, hs1, ht0, ht1⟩

/-- `paraToSquare P` is `C¹` on `P.toOpens`. -/
theorem contDiffOn_paraToSquare (P : Parallelogram) :
    ContDiffOn ℝ 1 (paraToSquare P) (P.toOpens : Set E2) :=
  ((paraToSquareLin P).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- `squareToPara P` is `C¹` on `unitSquareOpen`. -/
theorem contDiffOn_squareToPara (P : Parallelogram) :
    ContDiffOn ℝ 1 (squareToPara P) (unitSquareOpen : Set E2) :=
  (contDiff_const.add (squareToParaLin P).contDiff).contDiffOn

private theorem fderiv_paraToSquare_bound (P : Parallelogram) :
    ∀ x ∈ (P.toOpens : Set E2), ‖fderiv ℝ (paraToSquare P) x‖ ≤ ‖paraToSquareLin P‖ := fun x _ ↦ by
  rw [fderiv_paraToSquare]

private theorem fderiv_squareToPara_bound (P : Parallelogram) :
    ∀ y ∈ (unitSquareOpen : Set E2), ‖fderiv ℝ (squareToPara P) y‖ ≤ ‖squareToParaLin P‖ :=
  fun y _ ↦ by rw [fderiv_squareToPara]

private theorem det_paraToSquare_bound (P : Parallelogram) :
    ∀ x ∈ (P.toOpens : Set E2), P.area⁻¹ ≤ |(fderiv ℝ (paraToSquare P) x).det| := fun x _ ↦ by
  rw [abs_det_fderiv_paraToSquare]

/-- Uniform ellipticity witness for the pullback matrix of `paraToSquare P` on `Q`. -/
theorem paraPullbackElliptic (P : Parallelogram) :
    IsUniformlyEllipticMatrix unitSquareOpen (pullbackMatrix (paraToSquare P) (squareToPara P)) :=
  isUniformlyEllipticMatrix_pullbackMatrix (contDiffOn_paraToSquare P)
    (contDiffOn_squareToPara P) (mapsTo_squareToPara P)
    (fun y _ ↦ paraToSquare_squareToPara P y)
    (fderiv_paraToSquare_bound P) (fderiv_squareToPara_bound P)
    (inv_pos.mpr P.area_pos) (det_paraToSquare_bound P)

/-- Uniform positive weight witness for the pullback weight of `paraToSquare P` on `Q`. -/
theorem paraPullbackPosWeight (P : Parallelogram) :
    IsUniformlyBoundedPosWeight unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P)) :=
  isUniformlyBoundedPosWeight_pullbackWeight (contDiffOn_paraToSquare P)
    (contDiffOn_squareToPara P) (mapsTo_squareToPara P) (fderiv_paraToSquare_bound P)
    (inv_pos.mpr P.area_pos) (det_paraToSquare_bound P)

/-- Pullback identity `neumannEigenvalue P.toOpens k = weightedEigenvalue unitSquareOpen ... k`. -/
theorem neumannEigenvalue_para_eq_weighted (P : Parallelogram) (k : ℕ) :
    neumannEigenvalue P.toOpens k =
      weightedEigenvalue unitSquareOpen (pullbackMatrix (paraToSquare P) (squareToPara P))
        (pullbackWeight (paraToSquare P) (squareToPara P))
        (paraPullbackElliptic P) (paraPullbackPosWeight P) k :=
  neumannEigenvalue_eq_weightedEigenvalue (contDiffOn_paraToSquare P)
    (contDiffOn_squareToPara P) (mapsTo_paraToSquare P) (mapsTo_squareToPara P)
    (fun x _ ↦ squareToPara_paraToSquare P x) (fun y _ ↦ paraToSquare_squareToPara P y)
    (fderiv_paraToSquare_bound P) (fderiv_squareToPara_bound P)
    (inv_pos.mpr P.area_pos) (det_paraToSquare_bound P) k

/-- Upper bound on `μ₂(P)` from a single mean-zero pullback Rayleigh quotient on `Q`. -/
theorem neumannEigenvalue_one_le_para_rayleigh (P : Parallelogram)
    {u : W1p volume unitSquareOpen 2} (hu : u ≠ 0)
    (horth : ∫ y in (unitSquareOpen : Set E2),
      (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ * W1p.value u y = 0) :
    neumannEigenvalue P.toOpens 1 ≤
      weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P)) (paraPullbackElliptic P) u u /
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P)) (paraPullbackPosWeight P) u u := by
  have hvol_pos : 0 < volume (unitSquareOpen : Set E2) := by
    rw [volume_unitSquareOpen_eq_one]; exact zero_lt_one
  have hvol_lt : volume (unitSquareOpen : Set E2) < ⊤ := by
    rw [volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top
  exact neumannEigenvalue_one_le_pullback_rayleigh (contDiffOn_paraToSquare P)
    (contDiffOn_squareToPara P) (mapsTo_paraToSquare P) (mapsTo_squareToPara P)
    (fun x _ ↦ squareToPara_paraToSquare P x) (fun y _ ↦ paraToSquare_squareToPara P y)
    (fderiv_paraToSquare_bound P) (fderiv_squareToPara_bound P)
    (inv_pos.mpr P.area_pos) (det_paraToSquare_bound P) hvol_pos hvol_lt hu horth

/-- Upper bounds on `μ₂(P)` and `μ₃(P)` from an `A`- and `1/f`-orthogonal mean-zero pair on `Q`. -/
theorem neumannEigenvalue_one_two_le_para_ortho_pair (P : Parallelogram)
    {u₁ u₂ : W1p volume unitSquareOpen 2} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (horth₁ : ∫ y in (unitSquareOpen : Set E2),
      (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ * W1p.value u₁ y = 0)
    (horth₂ : ∫ y in (unitSquareOpen : Set E2),
      (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ * W1p.value u₂ y = 0)
    (ha12 : weightedDirichletBilin unitSquareOpen
      (pullbackMatrix (paraToSquare P) (squareToPara P)) (paraPullbackElliptic P) u₁ u₂ = 0)
    (hb12 : weightedL2Bilin unitSquareOpen
      (pullbackWeight (paraToSquare P) (squareToPara P)) (paraPullbackPosWeight P) u₁ u₂ = 0)
    (hr : weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P)) (paraPullbackElliptic P) u₁ u₁ /
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P)) (paraPullbackPosWeight P) u₁ u₁ ≤
      weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P)) (paraPullbackElliptic P) u₂ u₂ /
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P)) (paraPullbackPosWeight P) u₂ u₂) :
    neumannEigenvalue P.toOpens 1 ≤
      weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P)) (paraPullbackElliptic P) u₁ u₁ /
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P)) (paraPullbackPosWeight P) u₁ u₁ ∧
    neumannEigenvalue P.toOpens 2 ≤
      weightedDirichletBilin unitSquareOpen
        (pullbackMatrix (paraToSquare P) (squareToPara P)) (paraPullbackElliptic P) u₂ u₂ /
      weightedL2Bilin unitSquareOpen
        (pullbackWeight (paraToSquare P) (squareToPara P)) (paraPullbackPosWeight P) u₂ u₂ := by
  have hvol_pos : 0 < volume (unitSquareOpen : Set E2) := by
    rw [volume_unitSquareOpen_eq_one]; exact zero_lt_one
  have hvol_lt : volume (unitSquareOpen : Set E2) < ⊤ := by
    rw [volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top
  exact neumannEigenvalue_one_two_le_of_pullback_ortho_pair (contDiffOn_paraToSquare P)
    (contDiffOn_squareToPara P) (mapsTo_paraToSquare P) (mapsTo_squareToPara P)
    (fun x _ ↦ squareToPara_paraToSquare P x) (fun y _ ↦ paraToSquare_squareToPara P y)
    (fderiv_paraToSquare_bound P) (fderiv_squareToPara_bound P)
    (inv_pos.mpr P.area_pos) (det_paraToSquare_bound P) hvol_pos hvol_lt
    hu₁ hu₂ horth₁ horth₂ ha12 hb12 hr

/-- Quadratic form expansion `⟪A u, v⟫` for `A = paraPullbackMat P`. -/
theorem inner_paraPullbackMat (P : Parallelogram) (u v : E2) :
    ⟪WithLp.toLp 2 (paraPullbackMat P *ᵥ u.ofLp), v⟫_ℝ =
      P.area⁻¹ * (P.side2 ^ 2 * u 0 * v 0 -
        P.side1 * P.side2 * Real.cos P.angle * (u 0 * v 1 + u 1 * v 0) +
        P.side1 ^ 2 * u 1 * v 1) := by
  simp only [paraPullbackMat, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- Weighted zero-mean orthogonality `∫_Q (1 / f) cosTrial α β = 0`. -/
theorem cosTrial_ortho_const (P : Parallelogram) (α β : ℝ) :
    ∫ y in (unitSquareOpen : Set E2),
      (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ * W1p.value (cosTrial α β) y = 0 := by
  have hae : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
      W1p.value (cosTrial α β) y) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ P.area * (α * Real.cos (Real.pi * y 0) + β * Real.cos (Real.pi * y 1)) := by
    filter_upwards [value_cosTrial_ae α β] with y hy
    rw [pullbackWeight_paraToSquare, inv_inv, hy]
  have h_in (s : ℝ) :
      ∫ t in (0 : ℝ)..1, (α * Real.cos (Real.pi * s) + β * Real.cos (Real.pi * t)) =
        α * Real.cos (Real.pi * s) := by
    rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos_pi]
    simp
  rw [integral_congr_ae hae, integral_unitSquareOpen
    (g := fun s t ↦ P.area * (α * Real.cos (Real.pi * s) + β * Real.cos (Real.pi * t)))
    (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, h_in]
  rw [intervalIntegral.integral_const_mul, integral_cos_pi]; ring

/-- Weighted `L²` inner product of two cosinoidal trial functions on `Q`. -/
theorem weightedL2Bilin_cosTrial (P : Parallelogram) (α₁ β₁ α₂ β₂ : ℝ) :
    weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) (cosTrial α₁ β₁) (cosTrial α₂ β₂) =
      (P.area / 2) * (α₁ * α₂ + β₁ * β₂) := by
  rw [weightedL2Bilin_apply]
  have hae : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
      (W1p.value (cosTrial α₁ β₁) y * W1p.value (cosTrial α₂ β₂) y)) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ P.area * (α₁ * α₂ * Real.cos (Real.pi * y 0) ^ 2 +
        (α₁ * β₂ + β₁ * α₂) * Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1) +
        β₁ * β₂ * Real.cos (Real.pi * y 1) ^ 2) := by
    filter_upwards [value_cosTrial_ae α₁ β₁, value_cosTrial_ae α₂ β₂] with y hy₁ hy₂
    rw [pullbackWeight_paraToSquare, inv_inv, hy₁, hy₂]; ring
  have h_in (s : ℝ) :
      ∫ t in (0 : ℝ)..1, (α₁ * α₂ * Real.cos (Real.pi * s) ^ 2 +
        (α₁ * β₂ + β₁ * α₂) * Real.cos (Real.pi * s) * Real.cos (Real.pi * t) +
        β₁ * β₂ * Real.cos (Real.pi * t) ^ 2) =
        α₁ * α₂ * Real.cos (Real.pi * s) ^ 2 + (1 / 2 : ℝ) * (β₁ * β₂) := by
    rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_pi, integral_cos_pi_sq]
    simp only [smul_eq_mul, sub_zero]; ring
  rw [integral_congr_ae hae, integral_unitSquareOpen
    (g := fun s t ↦ P.area * (α₁ * α₂ * Real.cos (Real.pi * s) ^ 2 +
      (α₁ * β₂ + β₁ * α₂) * Real.cos (Real.pi * s) * Real.cos (Real.pi * t) +
      β₁ * β₂ * Real.cos (Real.pi * t) ^ 2)) (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, h_in]
  rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_cos_pi_sq]
  simp only [smul_eq_mul, sub_zero]; ring

/-- Non-vanishing of `cosTrial α β` when `(α, β) ≠ (0, 0)`. -/
theorem cosTrial_ne_zero {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    cosTrial α β ≠ 0 := by
  let Q : Parallelogram := ⟨0, !₂[1, 0], !₂[0, 1], by norm_num⟩
  intro h0; have hb := weightedL2Bilin_cosTrial Q α β α β
  simp only [h0, map_zero] at hb
  have hsq : 0 < α * α + β * β := by
    rcases h with ha | hb'
    · linarith [mul_self_pos.mpr ha, mul_self_nonneg β]
    · linarith [mul_self_nonneg α, mul_self_pos.mpr hb']
  linarith [mul_pos (half_pos Q.area_pos) hsq]

/-- Weighted Dirichlet form of two cosinoidal trial functions (`\eqref{eq:formComp}`). -/
theorem weightedDirichletBilin_cosTrial (P : Parallelogram) (α₁ β₁ α₂ β₂ : ℝ) :
    weightedDirichletBilin unitSquareOpen (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (cosTrial α₁ β₁) (cosTrial α₂ β₂) =
      (Real.pi ^ 2 / (2 * P.area)) *
        (P.side2 ^ 2 * α₁ * α₂ -
          (8 / Real.pi ^ 2) * P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) +
          P.side1 ^ 2 * β₁ * β₂) := by
  rw [weightedDirichletBilin_apply]
  have hae : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (paraToSquare P) (squareToPara P) y *ᵥ
      (W1p.gradient (cosTrial α₁ β₁) y).ofLp), W1p.gradient (cosTrial α₂ β₂) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ P.area⁻¹ * Real.pi ^ 2 *
        (P.side2 ^ 2 * α₁ * α₂ * Real.sin (Real.pi * y 0) ^ 2 -
          P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) *
            Real.sin (Real.pi * y 0) * Real.sin (Real.pi * y 1) +
          P.side1 ^ 2 * β₁ * β₂ * Real.sin (Real.pi * y 1) ^ 2) := by
    filter_upwards [gradient_cosTrial_ae α₁ β₁, gradient_cosTrial_ae α₂ β₂] with y hg₁ hg₂
    rw [pullbackMatrix_paraToSquare, hg₁, hg₂, inner_paraPullbackMat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have h_in (s : ℝ) :
      ∫ t in (0 : ℝ)..1, (P.side2 ^ 2 * α₁ * α₂ * Real.sin (Real.pi * s) ^ 2 -
        P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) *
          Real.sin (Real.pi * s) * Real.sin (Real.pi * t) +
        P.side1 ^ 2 * β₁ * β₂ * Real.sin (Real.pi * t) ^ 2) =
        P.side2 ^ 2 * α₁ * α₂ * Real.sin (Real.pi * s) ^ 2 -
          (2 / Real.pi) * P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) *
            Real.sin (Real.pi * s) +
          (1 / 2 : ℝ) * P.side1 ^ 2 * β₁ * β₂ := by
    rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral_sub_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sin_pi, integral_sin_pi_sq]
    simp only [smul_eq_mul, sub_zero]; ring
  rw [integral_congr_ae hae, integral_unitSquareOpen
    (g := fun s t ↦ P.area⁻¹ * Real.pi ^ 2 *
      (P.side2 ^ 2 * α₁ * α₂ * Real.sin (Real.pi * s) ^ 2 -
        P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) *
          Real.sin (Real.pi * s) * Real.sin (Real.pi * t) +
        P.side1 ^ 2 * β₁ * β₂ * Real.sin (Real.pi * t) ^ 2)) (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, h_in]
  rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
    intervalIntegral_sub_of_cont (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_sin_pi_sq, integral_sin_pi]
  simp only [smul_eq_mul, sub_zero]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hA : P.area ≠ 0 := P.area_pos.ne'
  field_simp [hA, hpi]; ring

/-- Weighted zero-mean orthogonality `∫_Q (1 / f) affineTrial α β = 0`. -/
theorem affineTrial_ortho_const (P : Parallelogram) (α β : ℝ) :
    ∫ y in (unitSquareOpen : Set E2),
      (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
        W1p.value (affineTrial α β) y = 0 := by
  have hae : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
      W1p.value (affineTrial α β) y) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ P.area * (α * (y 0 - 1 / 2) + β * (y 1 - 1 / 2)) := by
    filter_upwards [value_affineTrial_ae α β] with y hy
    rw [pullbackWeight_paraToSquare, inv_inv, hy]
  have h_in (s : ℝ) : ∫ t in (0 : ℝ)..1, (α * (s - 1 / 2) + β * (t - 1 / 2)) = α * (s - 1 / 2) := by
    rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sub_half]
    simp
  rw [integral_congr_ae hae, integral_unitSquareOpen
    (g := fun s t ↦ P.area * (α * (s - 1 / 2) + β * (t - 1 / 2))) (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, h_in]
  rw [intervalIntegral.integral_const_mul, integral_sub_half]; ring

/-- Weighted `L²` inner product of two affine trial functions on `Q`. -/
theorem weightedL2Bilin_affineTrial_pair (P : Parallelogram) (α₁ β₁ α₂ β₂ : ℝ) :
    weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) (affineTrial α₁ β₁) (affineTrial α₂ β₂) =
      (P.area / 12) * (α₁ * α₂ + β₁ * β₂) := by
  rw [weightedL2Bilin_apply]
  have hae : (fun y : E2 ↦ (pullbackWeight (paraToSquare P) (squareToPara P) y)⁻¹ *
      (W1p.value (affineTrial α₁ β₁) y * W1p.value (affineTrial α₂ β₂) y)) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ P.area * (α₁ * α₂ * (y 0 - 1 / 2) ^ 2 +
        (α₁ * β₂ + β₁ * α₂) * (y 0 - 1 / 2) * (y 1 - 1 / 2) + β₁ * β₂ * (y 1 - 1 / 2) ^ 2) := by
    filter_upwards [value_affineTrial_ae α₁ β₁, value_affineTrial_ae α₂ β₂] with y hy₁ hy₂
    rw [pullbackWeight_paraToSquare, inv_inv, hy₁, hy₂]; ring
  have h_in (s : ℝ) :
      ∫ t in (0 : ℝ)..1, (α₁ * α₂ * (s - 1 / 2) ^ 2 +
        (α₁ * β₂ + β₁ * α₂) * (s - 1 / 2) * (t - 1 / 2) + β₁ * β₂ * (t - 1 / 2) ^ 2) =
        α₁ * α₂ * (s - 1 / 2) ^ 2 + (1 / 12 : ℝ) * (β₁ * β₂) := by
    rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sub_half, integral_sub_half_sq]
    simp only [smul_eq_mul, sub_zero]; ring
  rw [integral_congr_ae hae, integral_unitSquareOpen
    (g := fun s t ↦ P.area * (α₁ * α₂ * (s - 1 / 2) ^ 2 +
      (α₁ * β₂ + β₁ * α₂) * (s - 1 / 2) * (t - 1 / 2) + β₁ * β₂ * (t - 1 / 2) ^ 2)) (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, h_in]
  rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_sub_half_sq]
  simp only [smul_eq_mul, sub_zero]; ring

/-- Diagonal weighted `L²` norm squared of `affineTrial α β` on `Q`. -/
theorem weightedL2Bilin_affineTrial (P : Parallelogram) (α β : ℝ) :
    weightedL2Bilin unitSquareOpen (pullbackWeight (paraToSquare P) (squareToPara P))
      (paraPullbackPosWeight P) (affineTrial α β) (affineTrial α β) =
      (P.area / 12) * (α ^ 2 + β ^ 2) := by
  rw [weightedL2Bilin_affineTrial_pair]; ring

/-- Non-vanishing of `affineTrial α β` when `(α, β) ≠ (0, 0)`. -/
theorem affineTrial_ne_zero {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    affineTrial α β ≠ 0 := by
  let Q : Parallelogram := ⟨0, !₂[1, 0], !₂[0, 1], by norm_num⟩
  intro h0; have hb := weightedL2Bilin_affineTrial Q α β
  simp only [h0, map_zero] at hb
  have hsq : 0 < α ^ 2 + β ^ 2 := by
    rcases h with ha | hb'
    · linarith [sq_pos_of_ne_zero ha, sq_nonneg β]
    · linarith [sq_nonneg α, sq_pos_of_ne_zero hb']
  linarith [mul_pos (div_pos Q.area_pos (by norm_num : (0 : ℝ) < 12)) hsq]

/-- Weighted Dirichlet form of two affine trial functions on `Q`. -/
theorem weightedDirichletBilin_affineTrial_pair (P : Parallelogram) (α₁ β₁ α₂ β₂ : ℝ) :
    weightedDirichletBilin unitSquareOpen (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (affineTrial α₁ β₁) (affineTrial α₂ β₂) =
      P.area⁻¹ * (P.side2 ^ 2 * α₁ * α₂ -
        P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) + P.side1 ^ 2 * β₁ * β₂) := by
  rw [weightedDirichletBilin_apply]
  have hae : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (paraToSquare P) (squareToPara P) y *ᵥ
      (W1p.gradient (affineTrial α₁ β₁) y).ofLp), W1p.gradient (affineTrial α₂ β₂) y⟫_ℝ) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
      fun _ ↦ P.area⁻¹ * (P.side2 ^ 2 * α₁ * α₂ -
        P.side1 * P.side2 * Real.cos P.angle * (α₁ * β₂ + α₂ * β₁) + P.side1 ^ 2 * β₁ * β₂) := by
    filter_upwards [gradient_affineTrial_ae α₁ β₁, gradient_affineTrial_ae α₂ β₂] with y hg₁ hg₂
    rw [pullbackMatrix_paraToSquare, hg₁, hg₂, inner_paraPullbackMat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [integral_congr_ae hae, setIntegral_const, Measure.real, volume_unitSquareOpen_eq_one]; simp

/-- Diagonal weighted Dirichlet form of `affineTrial α β` on `Q`. -/
theorem weightedDirichletBilin_affineTrial (P : Parallelogram) (α β : ℝ) :
    weightedDirichletBilin unitSquareOpen (pullbackMatrix (paraToSquare P) (squareToPara P))
      (paraPullbackElliptic P) (affineTrial α β) (affineTrial α β) =
      P.area⁻¹ * (P.side2 ^ 2 * α ^ 2 -
        2 * P.side1 * P.side2 * Real.cos P.angle * α * β + P.side1 ^ 2 * β ^ 2) := by
  rw [weightedDirichletBilin_affineTrial_pair]; ring

/-- Existence of mutually orthogonal eigenvectors `(α₁, β₁)` and `(α₂, β₂)` of a real symmetric
`2 × 2` matrix `[[p, r], [r, q]]` corresponding to its ordered eigenvalues
`(p + q ± √((p - q)² + 4 r²)) / 2`. -/
theorem exists_ortho_eigenvectors_symm2 (p q r : ℝ) :
    ∃ α₁ β₁ α₂ β₂ : ℝ,
      (α₁ ≠ 0 ∨ β₁ ≠ 0) ∧ (α₂ ≠ 0 ∨ β₂ ≠ 0) ∧
      α₁ * α₂ + β₁ * β₂ = 0 ∧
      p * α₁ + r * β₁ = ((p + q - Real.sqrt ((p - q) ^ 2 + 4 * r ^ 2)) / 2) * α₁ ∧
      r * α₁ + q * β₁ = ((p + q - Real.sqrt ((p - q) ^ 2 + 4 * r ^ 2)) / 2) * β₁ ∧
      p * α₂ + r * β₂ = ((p + q + Real.sqrt ((p - q) ^ 2 + 4 * r ^ 2)) / 2) * α₂ ∧
      r * α₂ + q * β₂ = ((p + q + Real.sqrt ((p - q) ^ 2 + 4 * r ^ 2)) / 2) * β₂ := by
  by_cases hr : r = 0
  · subst hr; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total q p with hqp | hpq
    · rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
      exact ⟨0, 1, 1, 0, Or.inr one_ne_zero, Or.inl one_ne_zero, by ring,
        by ring, by ring, by ring, by ring⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hpq)]
      exact ⟨1, 0, 0, 1, Or.inl one_ne_zero, Or.inr one_ne_zero, by ring,
        by ring, by ring, by ring, by ring⟩
  · let Δ := Real.sqrt ((p - q) ^ 2 + 4 * r ^ 2); let μ₁ := (p + q - Δ) / 2
    have hΔsq : Δ ^ 2 = (p - q) ^ 2 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
    have hquad : (p - μ₁) * (q - μ₁) = r ^ 2 := by dsimp only [μ₁]; nlinarith
    refine ⟨r, μ₁ - p, p - μ₁, r, Or.inl hr, Or.inr hr, by ring, ?_, ?_, ?_, ?_⟩
    · dsimp only [μ₁]; ring
    · calc r * r + q * (μ₁ - p) = r ^ 2 + q * (μ₁ - p) := by ring
        _ = (p - μ₁) * (q - μ₁) + q * (μ₁ - p) := by rw [← hquad]
        _ = μ₁ * (μ₁ - p) := by ring
    · calc p * (p - μ₁) + r * r = p * (p - μ₁) + r ^ 2 := by ring
        _ = p * (p - μ₁) + (p - μ₁) * (q - μ₁) := by rw [← hquad]
        _ = ((p + q + Δ) / 2) * (p - μ₁) := by dsimp only [μ₁]; ring
    · dsimp only [μ₁]; ring

end TrialCalculus

end Papers.arxiv_2305_11799
