module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, James Jackaman, Davide
   Murari, Brynjulf Owren, "Predictions Based on Pixel Data: Insights from PDEs and Finite
   Differences", arXiv:2305.00723, https://arxiv.org/abs/2305.00723. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00723.PeriodicHatBasis

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity, Partition of Unity, and Unit-Square Integration for Doubly Periodic `Q₁` Functions

This module establishes joint continuity of the doubly periodic `Q₁` finite element interpolant,
iterated-integral separation over `[0, 1]²` for products of separable `Q₁` tensor expansions,
fourfold sum / unit-square linearity helpers, gradient-integral vanishing identities, and the
partition-of-unity properties for the periodic 1D hat and 2D `Q₁` bases.

## Main declarations

- `periodicQ1Eval_continuous`
- `squareIntegral_separable_q1`
- `intervalIntegrable_sum4`, `integral_sum4`
- `squareIntegral_add_of_integrable`, `squareIntegral_sub_of_continuous`,
  `squareIntegral_const_mul`
- `periodicQ1Eval_half_apply`
- `intervalIntegrable_q1_product_y`, `intervalIntegrable_q1_product_x`
- `squareIntegral_periodicQ1GradX_eq_zero`, `squareIntegral_periodicQ1GradY_eq_zero`
- `squareIntegral_periodicQ1GradY_mul_self_eq_zero`,
  `squareIntegral_periodicQ1GradX_mul_self_eq_zero`
- `sum_periodicHat1D_eq_one`, `periodicQ1Eval_const_one`, `sum_periodicHatDeriv1D_ae_zero`,
  `squareIntegral_periodicQ1GradX_const_one_mul_eq_zero`
-/

public section

namespace Papers.arxiv_2305_00723

private lemma intervalIntegrable_finset_sum_q1 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  have h := IntervalIntegrable.sum s hf
  convert h using 1
  ext x
  simp

/-- Joint continuity of the doubly periodic `Q₁` interpolant `U_h : ℝ × ℝ → ℝ`. -/
lemma periodicQ1Eval_continuous {p : ℕ} (hp : 2 ≤ p) (U : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (Function.uncurry (periodicQ1Eval U)) := by
  have heq :
      Function.uncurry (periodicQ1Eval U) =
        fun q : ℝ × ℝ ↦ ∑ i : Fin p, ∑ j : Fin p,
          U i j * periodicHat1D p i q.1 * periodicHat1D p j q.2 := by
    ext ⟨x, y⟩
    simp [Function.uncurry, periodicQ1Eval_def]
  rw [heq]
  refine continuous_finset_sum Finset.univ _ fun i _ ↦ ?_
  refine continuous_finset_sum Finset.univ _ fun j _ ↦ ?_
  exact (continuous_const.mul ((periodicHat1D_continuous hp i).comp continuous_fst)).mul
    ((periodicHat1D_continuous hp j).comp continuous_snd)

/-- Separation of the iterated unit-square integral `∫₀¹ ∫₀¹ (...) dy dx` for a product of
two doubly periodic `Q₁` tensor-product expansions into a fourfold finite sum of products of `1D`
interval integrals. -/
lemma squareIntegral_separable_q1 {p : ℕ}
    (A B : Matrix (Fin p) (Fin p) ℝ) (fx gx fy gy : Fin p → ℝ → ℝ)
    (hfx : ∀ i i' : Fin p, IntervalIntegrable (fun x ↦ fx i x * gx i' x) MeasureTheory.volume 0 1)
    (hfy : ∀ j j' : Fin p, IntervalIntegrable (fun y ↦ fy j y * gy j' y) MeasureTheory.volume 0 1) :
    squareIntegral (fun x y ↦
      (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
        (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y)) =
    ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
      (A i j * B i' j') *
        (∫ x in (0 : ℝ)..1, fx i x * gx i' x) *
        (∫ y in (0 : ℝ)..1, fy j y * gy j' y) := by
  simp only [squareIntegral_def]
  have hexp (x y : ℝ) :
      (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
        (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((A i j * B i' j') * (fx i x * gx i' x)) * (fy j y * gy j' y) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    ring
  have hy_int (x : ℝ) :
      (∫ y in (0 : ℝ)..1,
        (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
          (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y)) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        ((A i j * B i' j') * ∫ y in (0 : ℝ)..1, fy j y * gy j' y) * (fx i x * gx i' x) := by
    simp_rw [hexp x]
    rw [intervalIntegral_finset_sum Finset.univ fun i _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun j _ ↦
        intervalIntegrable_finset_sum_q1 Finset.univ fun i' _ ↦
          intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ (hfy j j').const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun i' _ ↦
        intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ (hfy j j').const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ fun i' _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ (hfy j j').const_mul _]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ fun j' _ ↦ (hfy j j').const_mul _]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hy_int]
  rw [intervalIntegral_finset_sum Finset.univ fun i _ ↦
    intervalIntegrable_finset_sum_q1 Finset.univ fun j _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun i' _ ↦
        intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ (hfx i i').const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦
    intervalIntegrable_finset_sum_q1 Finset.univ fun i' _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ (hfx i i').const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun i' _ ↦
    intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ (hfx i i').const_mul _]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun j' _ ↦ (hfx i i').const_mul _]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Interval integrability on `[0, 1]` for a fourfold finite sum over `Fin p`. -/
lemma intervalIntegrable_sum4 {p : ℕ} (f : Fin p → Fin p → Fin p → Fin p → ℝ → ℝ)
    (hf : ∀ i j i' j' : Fin p, IntervalIntegrable (f i j i' j') MeasureTheory.volume 0 1) :
    IntervalIntegrable
      (fun x ↦ ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p, f i j i' j' x)
      MeasureTheory.volume 0 1 :=
  intervalIntegrable_finset_sum_q1 Finset.univ fun i _ ↦
    intervalIntegrable_finset_sum_q1 Finset.univ fun j _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun i' _ ↦
        intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ hf i j i' j'

/-- Linearity of the `[0, 1]` interval integral over a fourfold finite sum on `Fin p`. -/
lemma integral_sum4 {p : ℕ} (f : Fin p → Fin p → Fin p → Fin p → ℝ → ℝ)
    (hf : ∀ i j i' j' : Fin p, IntervalIntegrable (f i j i' j') MeasureTheory.volume 0 1) :
    (∫ x in (0 : ℝ)..1,
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p, f i j i' j' x) =
    ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
      ∫ x in (0 : ℝ)..1, f i j i' j' x := by
  rw [intervalIntegral_finset_sum Finset.univ fun i _ ↦
    intervalIntegrable_finset_sum_q1 Finset.univ fun j _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun i' _ ↦
        intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ hf i j i' j']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun j _ ↦
    intervalIntegrable_finset_sum_q1 Finset.univ fun i' _ ↦
      intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ hf i j i' j']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral_finset_sum Finset.univ fun i' _ ↦
    intervalIntegrable_finset_sum_q1 Finset.univ fun j' _ ↦ hf i j i' j']
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  exact intervalIntegral_finset_sum Finset.univ fun j' _ ↦ hf i j i' j'

/-- Additivity of `squareIntegral` for functions integrable in `y` and in the `y`-integral. -/
lemma squareIntegral_add_of_integrable {f g : ℝ → ℝ → ℝ}
    (hyf : ∀ x, IntervalIntegrable (f x) MeasureTheory.volume 0 1)
    (hyg : ∀ x, IntervalIntegrable (g x) MeasureTheory.volume 0 1)
    (hxf : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, f x y) MeasureTheory.volume 0 1)
    (hxg : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, g x y) MeasureTheory.volume 0 1) :
    squareIntegral (fun x y ↦ f x y + g x y) = squareIntegral f + squareIntegral g := by
  simp only [squareIntegral_def]
  have hinner (x : ℝ) :
      (∫ y in (0 : ℝ)..1, f x y + g x y) =
        (∫ y in (0 : ℝ)..1, f x y) + ∫ y in (0 : ℝ)..1, g x y :=
    intervalIntegral.integral_add (hyf x) (hyg x)
  simp_rw [hinner]
  exact intervalIntegral.integral_add hxf hxg

/-- Subtraction linearity of `squareIntegral` for jointly continuous functions. -/
lemma squareIntegral_sub_of_continuous {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    squareIntegral (fun x y ↦ f x y - g x y) = squareIntegral f - squareIntegral g := by
  simp only [squareIntegral_def]
  have hinner (x : ℝ) :
      (∫ y in (0 : ℝ)..1, f x y - g x y) =
        (∫ y in (0 : ℝ)..1, f x y) - ∫ y in (0 : ℝ)..1, g x y :=
    intervalIntegral.integral_sub
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  simp_rw [hinner]
  have hf_int : Continuous (fun x ↦ ∫ y in (0 : ℝ)..1, f x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  have hg_int : Continuous (fun x ↦ ∫ y in (0 : ℝ)..1, g x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  exact intervalIntegral.integral_sub
    (hf_int.intervalIntegrable 0 1) (hg_int.intervalIntegrable 0 1)

/-- Scalar multiplication pulls out of `squareIntegral`. -/
lemma squareIntegral_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) :
    squareIntegral (fun x y ↦ c * f x y) = c * squareIntegral f := by
  simp only [squareIntegral_def, intervalIntegral.integral_const_mul]

/-- Pointwise midpoint evaluation for `periodicQ1Eval ((1 / 2) • (U₀ + U₁))`. -/
lemma periodicQ1Eval_half_apply {p : ℕ}
    (U₀ U₁ : Matrix (Fin p) (Fin p) ℝ) (x y : ℝ) :
    periodicQ1Eval ((1 / 2 : ℝ) • (U₀ + U₁)) x y =
      (1 / 2 : ℝ) * (periodicQ1Eval U₀ x y + periodicQ1Eval U₁ x y) := by
  have hpt (i j : Fin p) :
      ((1 / 2 : ℝ) • (U₀ + U₁)) i j * periodicHat1D p i x * periodicHat1D p j y =
      (1 / 2 : ℝ) *
        (U₀ i j * periodicHat1D p i x * periodicHat1D p j y +
          U₁ i j * periodicHat1D p i x * periodicHat1D p j y) := by
    change ((1 / 2 : ℝ) * (U₀ i j + U₁ i j)) * _ * _ = _
    ring
  simp only [periodicQ1Eval_def, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Interval integrability in `y` on `[0, 1]` for products of two separable `Q₁` expansions. -/
lemma intervalIntegrable_q1_product_y {p : ℕ}
    (A B : Matrix (Fin p) (Fin p) ℝ) (fx gx fy gy : Fin p → ℝ → ℝ)
    (hfy : ∀ j j' : Fin p,
      IntervalIntegrable (fun y ↦ fy j y * gy j' y) MeasureTheory.volume 0 1) (x : ℝ) :
    IntervalIntegrable (fun y ↦
      (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
        (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y))
      MeasureTheory.volume 0 1 := by
  have hexp (y : ℝ) :
      (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
        (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        (A i j * B i' j' * (fx i x * gx i' x)) * (fy j y * gy j' y) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    ring
  simp_rw [hexp]
  exact intervalIntegrable_sum4 _ fun _ j _ j' ↦ (hfy j j').const_mul _

/-- Interval integrability in `x` on `[0, 1]` for the `y`-integral of products of two separable
`Q₁` expansions. -/
lemma intervalIntegrable_q1_product_x {p : ℕ}
    (A B : Matrix (Fin p) (Fin p) ℝ) (fx gx fy gy : Fin p → ℝ → ℝ)
    (hfx : ∀ i i' : Fin p,
      IntervalIntegrable (fun x ↦ fx i x * gx i' x) MeasureTheory.volume 0 1)
    (hfy : ∀ j j' : Fin p,
      IntervalIntegrable (fun y ↦ fy j y * gy j' y) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1,
      (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
        (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y))
      MeasureTheory.volume 0 1 := by
  have heq :
      (fun x ↦ ∫ y in (0 : ℝ)..1,
        (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
          (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y)) =
      fun x ↦ ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
        (A i j * B i' j' * ∫ y in (0 : ℝ)..1, fy j y * gy j' y) *
          (fx i x * gx i' x) := by
    ext x
    have hexp (y : ℝ) :
        (∑ i : Fin p, ∑ j : Fin p, A i j * fx i x * fy j y) *
          (∑ i' : Fin p, ∑ j' : Fin p, B i' j' * gx i' x * gy j' y) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          (A i j * B i' j' * (fx i x * gx i' x)) * (fy j y * gy j' y) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      ring
    simp_rw [hexp]
    rw [integral_sum4 _ fun _ j _ j' ↦ (hfy j j').const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [heq]
  exact intervalIntegrable_sum4 _ fun i _ i' _ ↦ (hfx i i').const_mul _

/-- The integral of `∂ₓ U_h` over `[0, 1]²` vanishes for every doubly periodic `Q₁` state. -/
lemma squareIntegral_periodicQ1GradX_eq_zero {p : ℕ} (hp : 2 ≤ p)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    squareIntegral (periodicQ1GradX U) = 0 := by
  have : NeZero p := ⟨by omega⟩
  have heq :
      squareIntegral (periodicQ1GradX U) =
        squareIntegral (fun x y ↦
          (∑ i : Fin p, ∑ j : Fin p, U i j * periodicHatDeriv1D p i x * periodicHat1D p j y) *
            (∑ i' : Fin p, ∑ j' : Fin p,
              ((if i' = (0 : Fin p) then (1 : ℝ) else 0) *
                (if j' = (0 : Fin p) then (1 : ℝ) else 0)) *
                (fun _ _ ↦ (1 : ℝ)) i' x * (fun _ _ ↦ (1 : ℝ)) j' y)) := by
    congr 1; ext x y
    have h1 :
        (∑ i' : Fin p, ∑ j' : Fin p,
          ((if i' = (0 : Fin p) then (1 : ℝ) else 0) *
            (if j' = (0 : Fin p) then (1 : ℝ) else 0)) *
            (fun _ _ ↦ (1 : ℝ)) i' x * (fun _ _ ↦ (1 : ℝ)) j' y) = 1 := by
      simp [Finset.sum_ite_eq']
    rw [periodicQ1GradX_def, h1, mul_one]
  rw [heq]
  refine (squareIntegral_separable_q1 U
    (fun i' j' ↦ (if i' = (0 : Fin p) then (1 : ℝ) else 0) *
      (if j' = (0 : Fin p) then (1 : ℝ) else 0))
    (periodicHatDeriv1D p) (fun _ _ ↦ (1 : ℝ))
    (periodicHat1D p) (fun _ _ ↦ (1 : ℝ))
    (fun i _ ↦ by simpa using intervalIntegrable_periodicHatDeriv1D hp i)
    (fun j _ ↦ by simpa using (periodicHat1D_continuous hp j).intervalIntegrable 0 1)).trans ?_
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  simp [integral_periodicHatDeriv1D_eq_zero hp i]

/-- The integral of `∂ᵧ U_h` over `[0, 1]²` vanishes for every doubly periodic `Q₁` state. -/
lemma squareIntegral_periodicQ1GradY_eq_zero {p : ℕ} (hp : 2 ≤ p)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    squareIntegral (periodicQ1GradY U) = 0 := by
  have : NeZero p := ⟨by omega⟩
  have heq :
      squareIntegral (periodicQ1GradY U) =
        squareIntegral (fun x y ↦
          (∑ i : Fin p, ∑ j : Fin p, U i j * periodicHat1D p i x * periodicHatDeriv1D p j y) *
            (∑ i' : Fin p, ∑ j' : Fin p,
              ((if i' = (0 : Fin p) then (1 : ℝ) else 0) *
                (if j' = (0 : Fin p) then (1 : ℝ) else 0)) *
                (fun _ _ ↦ (1 : ℝ)) i' x * (fun _ _ ↦ (1 : ℝ)) j' y)) := by
    congr 1; ext x y
    have h1 :
        (∑ i' : Fin p, ∑ j' : Fin p,
          ((if i' = (0 : Fin p) then (1 : ℝ) else 0) *
            (if j' = (0 : Fin p) then (1 : ℝ) else 0)) *
            (fun _ _ ↦ (1 : ℝ)) i' x * (fun _ _ ↦ (1 : ℝ)) j' y) = 1 := by
      simp [Finset.sum_ite_eq']
    rw [periodicQ1GradY_def, h1, mul_one]
  rw [heq]
  refine (squareIntegral_separable_q1 U
    (fun i' j' ↦ (if i' = (0 : Fin p) then (1 : ℝ) else 0) *
      (if j' = (0 : Fin p) then (1 : ℝ) else 0))
    (periodicHat1D p) (fun _ _ ↦ (1 : ℝ))
    (periodicHatDeriv1D p) (fun _ _ ↦ (1 : ℝ))
    (fun i _ ↦ by simpa using (periodicHat1D_continuous hp i).intervalIntegrable 0 1)
    (fun j _ ↦ by simpa using intervalIntegrable_periodicHatDeriv1D hp j)).trans ?_
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  simp [integral_periodicHatDeriv1D_eq_zero hp j]

/-- Skew-symmetry of `∂ᵧ` on doubly periodic `Q₁` states: `∫_{[0,1]²} (∂ᵧ U_h) U_h = 0`. -/
lemma squareIntegral_periodicQ1GradY_mul_self_eq_zero {p : ℕ} (hp : 2 ≤ p)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    squareIntegral (fun x y ↦ periodicQ1GradY U x y * periodicQ1Eval U x y) = 0 := by
  have hinner (x : ℝ) : (∫ y in (0 : ℝ)..1, periodicQ1GradY U x y * periodicQ1Eval U x y) = 0 := by
    have heq (y : ℝ) :
        periodicQ1GradY U x y * periodicQ1Eval U x y =
          (∑ j : Fin p,
              (∑ i : Fin p, U i j * periodicHat1D p i x) * periodicHatDeriv1D p j y) *
            (∑ j' : Fin p,
              (∑ i' : Fin p, U i' j' * periodicHat1D p i' x) * periodicHat1D p j' y) := by
      simp only [periodicQ1GradY_def, periodicQ1Eval_def]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j' _ ↦ by rw [Finset.sum_mul]
    simp_rw [heq]
    exact integral_q1_deriv_mul_self_eq_zero hp (fun j ↦ ∑ i : Fin p, U i j * periodicHat1D p i x)
  simp [squareIntegral_def, hinner]

/-- Skew-symmetry of `∂ₓ` on doubly periodic `Q₁` states: `∫_{[0,1]²} (∂ₓ U_h) U_h = 0`. -/
lemma squareIntegral_periodicQ1GradX_mul_self_eq_zero {p : ℕ} (hp : 2 ≤ p)
    (U : Matrix (Fin p) (Fin p) ℝ) :
    squareIntegral (fun x y ↦ periodicQ1GradX U x y * periodicQ1Eval U x y) = 0 := by
  have hfx (i i' : Fin p) :
      IntervalIntegrable (fun x ↦ periodicHatDeriv1D p i x * periodicHat1D p i' x)
        MeasureTheory.volume 0 1 :=
    (intervalIntegrable_periodicHatDeriv1D hp i).mul_continuousOn
      (periodicHat1D_continuous hp i').continuousOn
  have hfy (j j' : Fin p) :
      IntervalIntegrable (fun y ↦ periodicHat1D p j y * periodicHat1D p j' y)
        MeasureTheory.volume 0 1 :=
    ((periodicHat1D_continuous hp j).mul (periodicHat1D_continuous hp j')).intervalIntegrable 0 1
  have h1 :
      squareIntegral (fun x y ↦ periodicQ1GradX U x y * periodicQ1Eval U x y) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          (U i j * U i' j') *
            (∫ x in (0 : ℝ)..1, periodicHatDeriv1D p i x * periodicHat1D p i' x) *
            (∫ y in (0 : ℝ)..1, periodicHat1D p j y * periodicHat1D p j' y) := by
    simp only [periodicQ1GradX_def, periodicQ1Eval_def]
    exact squareIntegral_separable_q1 U U (periodicHatDeriv1D p) (periodicHat1D p)
      (periodicHat1D p) (periodicHat1D p) hfx hfy
  have h2 :
      squareIntegral (fun x y ↦ periodicQ1GradY U.transpose x y * periodicQ1Eval U.transpose x y) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ i' : Fin p, ∑ j' : Fin p,
          (U i j * U i' j') *
            (∫ x in (0 : ℝ)..1, periodicHatDeriv1D p i x * periodicHat1D p i' x) *
            (∫ y in (0 : ℝ)..1, periodicHat1D p j y * periodicHat1D p j' y) := by
    simp only [periodicQ1GradY_def, periodicQ1Eval_def]
    rw [squareIntegral_separable_q1 U.transpose U.transpose (periodicHat1D p) (periodicHat1D p)
      (periodicHatDeriv1D p) (periodicHat1D p) hfy hfx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    simp only [Matrix.transpose_apply]; ring
  rw [h1, ← h2, squareIntegral_periodicQ1GradY_mul_self_eq_zero hp U.transpose]

private lemma sum_periodicHat1D_node_eq_one {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (hk : k ≤ p) :
    (∑ i : Fin p, periodicHat1D p i ((k : ℝ) * (1 / (p : ℝ)))) = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rcases eq_or_lt_of_le hk with hk_eq | hlt
  · rw [hk_eq]
    have h1 : (p : ℝ) * (1 / (p : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
    rw [h1]
    calc
      (∑ i : Fin p, periodicHat1D p i 1) = ∑ i : Fin p, periodicHat1D p i 0 :=
        Finset.sum_congr rfl fun i _ ↦ periodicHat1D_unit_endpoints i
      _ = ∑ i : Fin p, if i = (⟨0, by omega⟩ : Fin p) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simpa using periodicHat1D_node_eq hp i ⟨0, by omega⟩
      _ = 1 := by simp
  · calc
      (∑ i : Fin p, periodicHat1D p i ((k : ℝ) * (1 / (p : ℝ)))) =
          ∑ i : Fin p, if i = (⟨k, hlt⟩ : Fin p) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ periodicHat1D_node_eq hp i ⟨k, hlt⟩
      _ = 1 := by simp

private lemma sum_periodicHatDeriv1D_cell_zero {p : ℕ} (hp : 2 ≤ p) (k : Fin p) :
    let h : ℝ := 1 / (p : ℝ)
    (∀ x ∈ Set.Ioo ((k.1 : ℝ) * h) (((k.1 + 1 : ℕ) : ℝ) * h),
      HasDerivAt (fun z ↦ ∑ i : Fin p, periodicHat1D p i z) 0 x) ∧
    (∀ x ∈ Set.Ioo ((k.1 : ℝ) * h) (((k.1 + 1 : ℕ) : ℝ) * h),
      (∑ i : Fin p, periodicHatDeriv1D p i x) = 0) := by
  intro h
  set a : ℝ := (k.1 : ℝ) * h
  set b : ℝ := ((k.1 + 1 : ℕ) : ℝ) * h
  set f : ℝ → ℝ := fun z ↦ ∑ i : Fin p, periodicHat1D p i z
  set C : ℝ := ∑ i : Fin p, periodicHatDeriv1D p i ((a + b) / 2)
  have hh_pos : 0 < h := one_div_pos.mpr (by positivity)
  have hab_lt : a < b := by dsimp [a, b]; gcongr; omega
  have hf_cont : Continuous f :=
    continuous_finset_sum Finset.univ (fun i x ↦ periodicHat1D p i x) fun i _ ↦
      periodicHat1D_continuous hp i
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f C x := fun x hx ↦
    HasDerivAt.fun_sum fun i _ ↦ (periodicHat1D_cell_deriv hp i k).1 x hx
  have hC_zero : C = 0 := by
    rcases exists_hasDerivAt_eq_slope f (fun _ ↦ C) hab_lt hf_cont.continuousOn
      (fun x hx ↦ hderiv x hx) with ⟨_, _, hslope⟩
    have hfa : f a = 1 := sum_periodicHat1D_node_eq_one hp k.1 (le_of_lt k.2)
    have hfb : f b = 1 := sum_periodicHat1D_node_eq_one hp (k.1 + 1) k.2
    rw [hfa, hfb, sub_self, zero_div] at hslope
    exact hslope
  refine ⟨fun x hx ↦ hC_zero ▸ hderiv x hx, fun x hx ↦ ?_⟩
  rw [← hC_zero]
  exact Finset.sum_congr rfl fun i _ ↦ (periodicHat1D_cell_deriv hp i k).2 x hx

/-- Partition of unity for the periodic 1D hat basis: for `2 ≤ p` and all `x : ℝ`,
`∑ i : Fin p, periodicHat1D p i x = 1`. -/
lemma sum_periodicHat1D_eq_one {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    (∑ i : Fin p, periodicHat1D p i x) = 1 := by
  let h : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hh_pos : 0 < h := one_div_pos.mpr hp_pos
  let y : ℝ := x - (Int.floor x : ℝ)
  have hy_nonneg : 0 ≤ y := sub_nonneg.mpr (Int.floor_le x)
  have hy_lt : y < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hshift (i : Fin p) : periodicHat1D p i x = periodicHat1D p i y := by
    simp only [periodicHat1D_def]
    have hfl :
        (y - (i.1 : ℝ) * (1 / (p : ℝ))) -
          (Int.floor (y - (i.1 : ℝ) * (1 / (p : ℝ))) : ℝ) =
        (x - (i.1 : ℝ) * (1 / (p : ℝ))) -
          (Int.floor (x - (i.1 : ℝ) * (1 / (p : ℝ))) : ℝ) := by
      have heq :
          y - (i.1 : ℝ) * (1 / (p : ℝ)) =
            (x - (i.1 : ℝ) * (1 / (p : ℝ))) - (Int.floor x : ℝ) := by
        change (x - (Int.floor x : ℝ)) - (i.1 : ℝ) * (1 / (p : ℝ)) = _
        ring
      rw [heq, Int.floor_sub_intCast]
      push_cast; ring
    simp only [hfl]
  rw [Finset.sum_congr rfl fun i _ ↦ hshift i]
  let k : ℕ := Nat.floor (y * (p : ℝ))
  have hk_lt : k < p := by
    rw [Nat.floor_lt (mul_nonneg hy_nonneg (le_of_lt hp_pos))]
    nlinarith
  let a : ℝ := (k : ℝ) * h
  let b : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hay : a ≤ y := by
    have hk_le : (k : ℝ) ≤ y * (p : ℝ) := Nat.floor_le (mul_nonneg hy_nonneg (le_of_lt hp_pos))
    have hmul : (k : ℝ) * h ≤ (y * (p : ℝ)) * h :=
      mul_le_mul_of_nonneg_right hk_le (le_of_lt hh_pos)
    have hph : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
    dsimp [a]; linarith [show (y * (p : ℝ)) * h = y by rw [mul_assoc, hph, mul_one]]
  have hyb : y < b := by
    have hk_gt : y * (p : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (y * (p : ℝ))
    have hmul : (y * (p : ℝ)) * h < ((k + 1 : ℕ) : ℝ) * h :=
      mul_lt_mul_of_pos_right hk_gt hh_pos
    have hph : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
    dsimp [b]; linarith [show (y * (p : ℝ)) * h = y by rw [mul_assoc, hph, mul_one]]
  rcases eq_or_lt_of_le hay with hay_eq | hay_lt
  · rw [← hay_eq]
    exact sum_periodicHat1D_node_eq_one hp k (le_of_lt hk_lt)
  · set f : ℝ → ℝ := fun z ↦ ∑ i : Fin p, periodicHat1D p i z
    have hf_cont : Continuous f :=
      continuous_finset_sum Finset.univ (fun i z ↦ periodicHat1D p i z) fun i _ ↦
        periodicHat1D_continuous hp i
    rcases sum_periodicHatDeriv1D_cell_zero hp ⟨k, hk_lt⟩ with ⟨hderiv, _⟩
    rcases exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hay_lt hf_cont.continuousOn
      (fun z hz ↦ hderiv z ⟨hz.1, lt_trans hz.2 hyb⟩) with ⟨_, _, hslope⟩
    have hfa : f a = 1 := sum_periodicHat1D_node_eq_one hp k (le_of_lt hk_lt)
    have hsub : f y - f a = 0 := by
      have hne : y - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hay_lt)
      exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    linarith

/-- Partition of unity for the doubly periodic `Q₁` interpolant: the constant-one nodal matrix
evaluates identically to `1` everywhere on `ℝ²`. -/
lemma periodicQ1Eval_const_one {p : ℕ} (hp : 2 ≤ p) (x y : ℝ) :
    periodicQ1Eval (Matrix.of fun (_ _ : Fin p) ↦ (1 : ℝ)) x y = 1 := by
  simp only [periodicQ1Eval_def, Matrix.of_apply, one_mul, ← Finset.mul_sum,
    sum_periodicHat1D_eq_one hp, mul_one]

/-- The sum of the periodic 1D hat derivatives vanishes almost everywhere on `[0, 1]`. -/
lemma sum_periodicHatDeriv1D_ae_zero {p : ℕ} (hp : 2 ≤ p) :
    ∀ᵐ y, y ∈ Set.uIoc (0 : ℝ) 1 → (∑ i : Fin p, periodicHatDeriv1D p i y) = 0 := by
  let h : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hh_pos : 0 < h := one_div_pos.mpr hp_pos
  let S : Finset ℝ := (Finset.range (p + 1)).image (fun k : ℕ ↦ (k : ℝ) * h)
  have hS_null : MeasureTheory.volume (S : Set ℝ) = 0 := S.finite_toSet.measure_zero _
  filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hS_null] with y hyS hy_mem
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy_mem
  have hy_lt1 : y < 1 := by
    refine lt_of_le_of_ne hy_mem.2 fun hy1 ↦ hyS ?_
    rw [hy1, Finset.mem_coe, Finset.mem_image]
    exact ⟨p, Finset.mem_range.mpr (Nat.lt_succ_self p), mul_one_div_cancel (ne_of_gt hp_pos)⟩
  let k : ℕ := Nat.floor (y * (p : ℝ))
  have hk_lt : k < p := by
    rw [Nat.floor_lt (mul_nonneg (le_of_lt hy_mem.1) (le_of_lt hp_pos))]
    nlinarith
  have hay : (k : ℝ) * h ≤ y := by
    have hk_le : (k : ℝ) ≤ y * (p : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt hy_mem.1) (le_of_lt hp_pos))
    have hmul : (k : ℝ) * h ≤ (y * (p : ℝ)) * h :=
      mul_le_mul_of_nonneg_right hk_le (le_of_lt hh_pos)
    have hph : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
    linarith [show (y * (p : ℝ)) * h = y by rw [mul_assoc, hph, mul_one]]
  have hy_ne : y ≠ (k : ℝ) * h := fun heq ↦ hyS <| by
    rw [heq, Finset.mem_coe, Finset.mem_image]
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt), rfl⟩
  have hyb : y < ((k + 1 : ℕ) : ℝ) * h := by
    have hk_gt : y * (p : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (y * (p : ℝ))
    have hmul : (y * (p : ℝ)) * h < ((k + 1 : ℕ) : ℝ) * h :=
      mul_lt_mul_of_pos_right hk_gt hh_pos
    have hph : (p : ℝ) * h = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
    linarith [show (y * (p : ℝ)) * h = y by rw [mul_assoc, hph, mul_one]]
  exact (sum_periodicHatDeriv1D_cell_zero hp ⟨k, hk_lt⟩).2 y ⟨lt_of_le_of_ne hay hy_ne.symm, hyb⟩

/-- For any test function `φ`, integrating the `x`-derivative of the constant-one `Q₁` state
against `φ` over `[0, 1]²` vanishes identically. -/
lemma squareIntegral_periodicQ1GradX_const_one_mul_eq_zero {p : ℕ} (hp : 2 ≤ p)
    (φ : ℝ → ℝ → ℝ) :
    squareIntegral
      (fun x y ↦ periodicQ1GradX (Matrix.of fun (_ _ : Fin p) ↦ (1 : ℝ)) x y * φ x y) = 0 := by
  simp only [squareIntegral_def]
  have hae :
      ∀ᵐ x, x ∈ Set.uIoc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..1,
          periodicQ1GradX (Matrix.of fun (_ _ : Fin p) ↦ (1 : ℝ)) x y * φ x y) = 0 := by
    filter_upwards [sum_periodicHatDeriv1D_ae_zero hp] with x hx hx_mem
    have hgx (y : ℝ) : periodicQ1GradX (Matrix.of fun (_ _ : Fin p) ↦ (1 : ℝ)) x y = 0 := by
      simp only [periodicQ1GradX_def, Matrix.of_apply, one_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        hx hx_mem, zero_mul]
    simp [hgx]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

end Papers.arxiv_2305_00723
