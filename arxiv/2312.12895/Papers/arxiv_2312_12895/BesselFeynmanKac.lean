module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.BesselProcess

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Bessel Feynman–Kac Formula and Path-Space Convergence

Formalization of the discrete-time and continuous-path Bessel Feynman–Kac formula
(`\eqref{BesselFK}`) from Appendix A of Georg Junker, *"On the Path Integral Formulation of
Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `besselFKStepKernel`, `besselFKIterKernel`, `besselFKKernelN`, `besselFKExpectationN`,
  `besselFKExpectationN_eq_integral`: discrete-time Bessel Feynman–Kac kernel and Ionescu–Tulcea
  expectation identity (`\eqref{BesselFK}`).
* `besselPathFKExpectation`, `tendsto_besselPathFK_trapezoid`,
  `besselPathLaw_trapezoid_eq_integral`: continuous-path Bessel Feynman–Kac expectation on
  `C(ℝ≥0, ℝ)` and dominated convergence of trapezoidal Riemann sums.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2312_12895

/-! ### 1. Discrete-Time Bessel Feynman–Kac Kernel and Expectation (`\eqref{BesselFK}`) -/

/-- One-step symmetric-midpoint Bessel Feynman–Kac kernel for step size `ε` and potential `V`. -/
def besselFKStepKernel (α ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-(ε / 2) * (V x + V y)) * besselTransitionDensity α ε x y

/-- Definitional unfolding of `besselFKStepKernel`. -/
theorem besselFKStepKernel_def (α ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    besselFKStepKernel α ε V x y =
      Real.exp (-(ε / 2) * (V x + V y)) * besselTransitionDensity α ε x y := by rfl

/-- Symmetry of `besselFKStepKernel` in `x` and `y`. -/
theorem besselFKStepKernel_comm (α ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    besselFKStepKernel α ε V x y = besselFKStepKernel α ε V y x := by
  rw [besselFKStepKernel_def, besselFKStepKernel_def, add_comm (V x), besselTransitionDensity_comm]

/-- Nonnegativity of `besselFKStepKernel` for `-1 < α`. -/
theorem besselFKStepKernel_nonneg {α : ℝ} (hα : -1 < α) (ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    0 ≤ besselFKStepKernel α ε V x y :=
  mul_nonneg (Real.exp_pos _).le (besselTransitionDensity_nonneg hα ε x y)

/-- Upper bound for `besselFKStepKernel` when `V` is bounded below by `C`. -/
theorem besselFKStepKernel_le {α ε C : ℝ} (hα : -1 < α) (hε : 0 ≤ ε) {V : ℝ → ℝ}
    (hV : ∀ z, C ≤ V z) (x y : ℝ) :
    besselFKStepKernel α ε V x y ≤ Real.exp (-ε * C) * besselTransitionDensity α ε x y := by
  rw [besselFKStepKernel_def]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hV x, hV y]))
    (besselTransitionDensity_nonneg hα ε x y)

/-- `n`-step iterated Bessel Feynman–Kac kernel with step `ε` under `besselSpeedMeasure α`. -/
def besselFKIterKernel (α ε : ℝ) (V : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ _ ↦ 0
  | 1 => besselFKStepKernel α ε V
  | n + 2 => fun x y ↦
      ∫ z, besselFKStepKernel α ε V x z * besselFKIterKernel α ε V (n + 1) z y
        ∂(besselSpeedMeasure α)

/-- Zero-step evaluation of `besselFKIterKernel`. -/
@[simp]
theorem besselFKIterKernel_zero (α ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    besselFKIterKernel α ε V 0 x y = 0 := by rfl

/-- One-step evaluation of `besselFKIterKernel`. -/
@[simp]
theorem besselFKIterKernel_one (α ε : ℝ) (V : ℝ → ℝ) (x y : ℝ) :
    besselFKIterKernel α ε V 1 x y = besselFKStepKernel α ε V x y := by rfl

/-- Recursive step evaluation of `besselFKIterKernel` for `1 ≤ n`. -/
theorem besselFKIterKernel_succ (α ε : ℝ) (V : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    besselFKIterKernel α ε V (n + 1) x y =
      ∫ z, besselFKStepKernel α ε V x z * besselFKIterKernel α ε V n z y
        ∂(besselSpeedMeasure α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- `N`-step discrete-time Bessel Feynman–Kac kernel on `[0, τ]` with step `ε = τ / N`
(`\eqref{BesselFK}`). -/
def besselFKKernelN (α τ : ℝ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  besselFKIterKernel α (τ / N) V N x y

/-- Definitional unfolding of `besselFKKernelN`. -/
theorem besselFKKernelN_def (α τ : ℝ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    besselFKKernelN α τ V N x y = besselFKIterKernel α (τ / N) V N x y := by rfl

private lemma integrable_besselTransitionDensity_speedMeasure {α τ : ℝ} (hα : -1 < α)
    (hτ : 0 < τ) (x : ℝ) :
    Integrable (fun y ↦ besselTransitionDensity α τ x y) (besselSpeedMeasure α) := by
  have h1 := integral_besselTransitionDensity_speedMeasure hα hτ x
  by_contra hnot; rw [integral_undef hnot] at h1; exact zero_ne_one h1

private lemma integrable_besselTransitionDensity_mul_speedMeasure {α τ₁ τ₂ : ℝ} (hα : -1 < α)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x y : ℝ) :
    Integrable (fun z ↦ besselTransitionDensity α τ₂ x z * besselTransitionDensity α τ₁ z y)
      (besselSpeedMeasure α) := by
  have hck := besselTransitionDensity_add_speedMeasure hα hτ₁ hτ₂ x y
  by_contra hnot; rw [integral_undef hnot] at hck
  exact (besselTransitionDensity_pos hα (add_pos hτ₁ hτ₂) x y).ne' hck

/-- Nonnegativity of `besselFKIterKernel` for `-1 < α`. -/
theorem besselFKIterKernel_nonneg {α : ℝ} (hα : -1 < α) (ε : ℝ) (V : ℝ → ℝ) :
    ∀ n x y, 0 ≤ besselFKIterKernel α ε V n x y
  | 0, _, _ => le_rfl
  | 1, x, y => besselFKStepKernel_nonneg hα ε V x y
  | n + 2, x, y => integral_nonneg fun z ↦
      mul_nonneg (besselFKStepKernel_nonneg hα ε V x z)
        (besselFKIterKernel_nonneg hα ε V (n + 1) z y)

/-- Joint measurability of `besselFKIterKernel` when `V` is measurable (`-1 < α`, `0 < ε`). -/
theorem measurable_besselFKIterKernel {α ε : ℝ} (hα : -1 < α) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV : Measurable V) :
    ∀ n : ℕ, Measurable (Function.uncurry (besselFKIterKernel α ε V n))
  | 0 => measurable_const
  | 1 => by
      have hstep : Function.uncurry (besselFKIterKernel α ε V 1) = fun p : ℝ × ℝ ↦
          Real.exp (-(ε / 2) * (V p.1 + V p.2)) * besselTransitionDensity α ε p.1 p.2 :=
        funext fun p ↦ besselFKStepKernel_def α ε V p.1 p.2
      rw [hstep]
      exact (Real.measurable_exp.comp (measurable_const.mul
        ((hV.comp measurable_fst).add (hV.comp measurable_snd)))).mul
        (continuous_besselTransitionDensity hε).measurable
  | n + 2 => by
      have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
      have h1 := measurable_besselFKIterKernel hα hε hV 1
      have hn := measurable_besselFKIterKernel hα hε hV (n + 1)
      have hprod : Measurable fun p : (ℝ × ℝ) × ℝ ↦
          besselFKStepKernel α ε V p.1.1 p.2 * besselFKIterKernel α ε V (n + 1) p.2 p.1.2 :=
        (h1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hn.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact hprod.stronglyMeasurable.integral_prod_right.measurable

/-- Gaussian-kernel domination for `besselFKIterKernel` when `V` is bounded below by `C`. -/
theorem besselFKIterKernel_le {α ε C : ℝ} (hα : -1 < α) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ x y : ℝ,
      besselFKIterKernel α ε V n x y ≤
        Real.exp (-(n : ℝ) * ε * C) * besselTransitionDensity α ((n : ℝ) * ε) x y
  | 0, hn, _, _ => absurd hn (by decide)
  | 1, _, x, y => by simpa [besselFKIterKernel_one] using besselFKStepKernel_le hα hε.le hV x y
  | n + 2, _, x, y => by
      have ih := besselFKIterKernel_le hα hε hV_meas hV (n := n + 1) (Nat.succ_le_succ n.zero_le)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr n.succ_pos) hε
      have hdom : Integrable (fun z ↦ Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) *
          (besselTransitionDensity α ε x z *
            besselTransitionDensity α (((n + 1 : ℕ) : ℝ) * ε) z y)) (besselSpeedMeasure α) :=
        (integrable_besselTransitionDensity_mul_speedMeasure hα hn1_pos hε x y).const_mul _
      have hpt : ∀ z : ℝ,
          besselFKStepKernel α ε V x z * besselFKIterKernel α ε V (n + 1) z y ≤
            Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) *
              (besselTransitionDensity α ε x z *
                besselTransitionDensity α (((n + 1 : ℕ) : ℝ) * ε) z y) := fun z ↦ by
        calc _ ≤ (Real.exp (-ε * C) * besselTransitionDensity α ε x z) *
                (Real.exp (-((n + 1 : ℕ) : ℝ) * ε * C) *
                  besselTransitionDensity α (((n + 1 : ℕ) : ℝ) * ε) z y) :=
              mul_le_mul (besselFKStepKernel_le hα hε.le hV x z) (ih z y)
                (besselFKIterKernel_nonneg hα ε V (n + 1) z y)
                (mul_nonneg (Real.exp_pos _).le (besselTransitionDensity_nonneg hα ε x z))
          _ = (Real.exp (-ε * C) * Real.exp (-((n + 1 : ℕ) : ℝ) * ε * C)) *
                (besselTransitionDensity α ε x z *
                  besselTransitionDensity α (((n + 1 : ℕ) : ℝ) * ε) z y) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; push_cast; ring
      have hmeas : Measurable fun z : ℝ ↦
          besselFKStepKernel α ε V x z * besselFKIterKernel α ε V (n + 1) z y :=
        ((measurable_besselFKIterKernel hα hε hV_meas 1).comp
          (measurable_const.prodMk measurable_id)).mul
          ((measurable_besselFKIterKernel hα hε hV_meas (n + 1)).comp
            (measurable_id.prodMk measurable_const))
      have hint : Integrable (fun z ↦
          besselFKStepKernel α ε V x z * besselFKIterKernel α ε V (n + 1) z y)
          (besselSpeedMeasure α) :=
        hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (besselFKStepKernel_nonneg hα ε V x z)
            (besselFKIterKernel_nonneg hα ε V (n + 1) z y))]
          exact hpt z)
      calc besselFKIterKernel α ε V (n + 2) x y
          ≤ ∫ z, Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) *
              (besselTransitionDensity α ε x z *
                besselTransitionDensity α (((n + 1 : ℕ) : ℝ) * ε) z y)
              ∂(besselSpeedMeasure α) := integral_mono hint hdom hpt
        _ = Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) *
              besselTransitionDensity α (((n + 1 : ℕ) : ℝ) * ε + ε) x y := by
            rw [integral_const_mul, besselTransitionDensity_add_speedMeasure hα hn1_pos hε x y]
        _ = _ := by congr 2; push_cast; ring

/-- Upper bound for `besselFKKernelN` when `V` is bounded below by `C`. -/
theorem besselFKKernelN_le {α τ C : ℝ} (hα : -1 < α) (hτ : 0 < τ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    besselFKKernelN α τ V N x y ≤ Real.exp (-τ * C) * besselTransitionDensity α τ x y := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have h := besselFKIterKernel_le hα (div_pos hτ hN_pos) hV_meas hV hN x y
  rwa [show -(N : ℝ) * (τ / (N : ℝ)) * C = -τ * C by field_simp [hN_pos.ne'],
    mul_div_cancel₀ _ hN_pos.ne'] at h

/-- Semigroup composition `besselFKIterKernel` under `besselSpeedMeasure α`. -/
theorem besselFKIterKernel_add {α ε : ℝ} (hα : -1 < α) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ x y : ℝ,
      ∫ z, besselFKIterKernel α ε V m x z * besselFKIterKernel α ε V n z y
          ∂(besselSpeedMeasure α) =
        besselFKIterKernel α ε V (m + n) x y
  | 0, _, hm, _, _, _ => absurd hm (by decide)
  | 1, n, _, hn, x, y => by
      simp_rw [besselFKIterKernel_one]
      rw [add_comm 1 n, besselFKIterKernel_succ α ε V hn x y]
  | m + 2, n, _, hn, x, y => by
      obtain ⟨C, hC⟩ := hV_lb
      have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ m.zero_le
      have hmn1 : 1 ≤ m + 1 + n := Nat.le_add_right_of_le hm1
      have ih := besselFKIterKernel_add hα hε hV_meas ⟨C, hC⟩ hm1 hn
      have h1 := measurable_besselFKIterKernel hα hε hV_meas 1
      have hm := measurable_besselFKIterKernel hα hε hV_meas (m + 1)
      have hn_m := measurable_besselFKIterKernel hα hε hV_meas n
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr m.succ_pos) hε
      have hn_pos : (0 : ℝ) < (n : ℝ) * ε :=
        mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) hε
      have hmn_pos : (0 : ℝ) < ((m + 1 + n : ℕ) : ℝ) * ε :=
        mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hmn1)) hε
      have hprod_meas : Measurable fun p : ℝ × ℝ ↦
          besselFKStepKernel α ε V x p.2 * besselFKIterKernel α ε V (m + 1) p.2 p.1 *
            besselFKIterKernel α ε V n p.1 y :=
        ((h1.comp (measurable_const.prodMk measurable_snd)).mul
          (hm.comp (measurable_snd.prodMk measurable_fst))).mul
          (hn_m.comp (measurable_fst.prodMk measurable_const))
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦
          besselFKStepKernel α ε V x p.2 * besselFKIterKernel α ε V (m + 1) p.2 p.1 *
            besselFKIterKernel α ε V n p.1 y)
          ((besselSpeedMeasure α).prod (besselSpeedMeasure α)) := by
        rw [integrable_prod_iff' hprod_meas.aestronglyMeasurable]
        refine ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
        · refine ((integrable_besselTransitionDensity_mul_speedMeasure hα hn_pos hm_pos w y
            ).const_mul (besselFKStepKernel α ε V x w *
              Real.exp (-((m + 1 : ℕ) : ℝ) * ε * C) * Real.exp (-(n : ℝ) * ε * C))).mono'
            (hprod_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (besselFKStepKernel_nonneg hα ε V x w)
            (besselFKIterKernel_nonneg hα ε V (m + 1) w z))
            (besselFKIterKernel_nonneg hα ε V n z y))]
          have hnn1 : 0 ≤ besselFKStepKernel α ε V x w *
              (Real.exp (-((m + 1 : ℕ) : ℝ) * ε * C) *
                besselTransitionDensity α (((m + 1 : ℕ) : ℝ) * ε) w z) :=
            mul_nonneg (besselFKStepKernel_nonneg hα ε V x w)
              (mul_nonneg (Real.exp_pos _).le (besselTransitionDensity_nonneg hα _ w z))
          calc _ ≤ besselFKStepKernel α ε V x w *
                  (Real.exp (-((m + 1 : ℕ) : ℝ) * ε * C) *
                    besselTransitionDensity α (((m + 1 : ℕ) : ℝ) * ε) w z) *
                  (Real.exp (-(n : ℝ) * ε * C) *
                    besselTransitionDensity α ((n : ℝ) * ε) z y) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                    (besselFKIterKernel_le hα hε hV_meas hC hm1 w z)
                    (besselFKStepKernel_nonneg hα ε V x w))
                  (besselFKIterKernel_le hα hε hV_meas hC hn z y)
                  (besselFKIterKernel_nonneg hα ε V n z y) hnn1
            _ = _ := by ring
        · have heq : (fun w ↦ ∫ z, ‖besselFKStepKernel α ε V x w *
              besselFKIterKernel α ε V (m + 1) w z * besselFKIterKernel α ε V n z y‖
              ∂(besselSpeedMeasure α)) = fun w ↦
              besselFKStepKernel α ε V x w * besselFKIterKernel α ε V (m + 1 + n) w y := by
            ext w
            have hnn : ∀ z, ‖besselFKStepKernel α ε V x w *
                besselFKIterKernel α ε V (m + 1) w z * besselFKIterKernel α ε V n z y‖ =
                besselFKStepKernel α ε V x w *
                  (besselFKIterKernel α ε V (m + 1) w z * besselFKIterKernel α ε V n z y) :=
              fun z ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
                  (besselFKStepKernel_nonneg hα ε V x w)
                  (besselFKIterKernel_nonneg hα ε V (m + 1) w z))
                  (besselFKIterKernel_nonneg hα ε V n z y)), mul_assoc]
            simp_rw [hnn, integral_const_mul, ih w y]
          rw [heq]
          have hmn_meas := measurable_besselFKIterKernel hα hε hV_meas (m + 1 + n)
          refine ((integrable_besselTransitionDensity_mul_speedMeasure hα hmn_pos hε x y).const_mul
            (Real.exp (-ε * C) * Real.exp (-((m + 1 + n : ℕ) : ℝ) * ε * C))).mono'
            (((h1.comp (measurable_const.prodMk measurable_id)).mul
              (hmn_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
            (ae_of_all _ fun w ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (besselFKStepKernel_nonneg hα ε V x w)
            (besselFKIterKernel_nonneg hα ε V (m + 1 + n) w y))]
          calc _ ≤ (Real.exp (-ε * C) * besselTransitionDensity α ε x w) *
                  (Real.exp (-((m + 1 + n : ℕ) : ℝ) * ε * C) *
                    besselTransitionDensity α (((m + 1 + n : ℕ) : ℝ) * ε) w y) :=
                mul_le_mul (besselFKStepKernel_le hα hε.le hC x w)
                  (besselFKIterKernel_le hα hε hV_meas hC hmn1 w y)
                  (besselFKIterKernel_nonneg hα ε V (m + 1 + n) w y)
                  (mul_nonneg (Real.exp_pos _).le (besselTransitionDensity_nonneg hα ε x w))
            _ = _ := by ring
      calc ∫ z, besselFKIterKernel α ε V (m + 2) x z * besselFKIterKernel α ε V n z y
              ∂(besselSpeedMeasure α)
          = ∫ z, ∫ w, besselFKStepKernel α ε V x w * besselFKIterKernel α ε V (m + 1) w z *
              besselFKIterKernel α ε V n z y ∂(besselSpeedMeasure α) ∂(besselSpeedMeasure α) := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
            rw [besselFKIterKernel_succ α ε V hm1 x z, ← integral_mul_const]
        _ = ∫ w, ∫ z, besselFKStepKernel α ε V x w * besselFKIterKernel α ε V (m + 1) w z *
              besselFKIterKernel α ε V n z y ∂(besselSpeedMeasure α) ∂(besselSpeedMeasure α) :=
            integral_integral_swap hprod_int
        _ = ∫ w, besselFKStepKernel α ε V x w * besselFKIterKernel α ε V (m + 1 + n) w y
              ∂(besselSpeedMeasure α) := by
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
            simp_rw [mul_assoc, integral_const_mul, ih w y]
        _ = besselFKIterKernel α ε V (m + 2 + n) x y := by
            rw [show m + 2 + n = (m + 1 + n) + 1 by omega,
              besselFKIterKernel_succ α ε V hmn1 x y]

/-- Symmetry of `besselFKIterKernel` in `x` and `y` (`-1 < α`, `0 < ε`). -/
theorem besselFKIterKernel_comm {α ε : ℝ} (hα : -1 < α) (hε : 0 < ε) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ (n : ℕ) (x y : ℝ), besselFKIterKernel α ε V n x y = besselFKIterKernel α ε V n y x
  | 0, _, _ => rfl
  | 1, x, y => besselFKStepKernel_comm α ε V x y
  | n + 2, x, y => by
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ n.zero_le
      rw [← besselFKIterKernel_add hα hε hV_meas hV_lb hn1 le_rfl x y,
        besselFKIterKernel_succ α ε V hn1 y x]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
      rw [besselFKIterKernel_one, besselFKStepKernel_comm α ε V z y,
        besselFKIterKernel_comm hα hε hV_meas hV_lb (n + 1) x z, mul_comm]

/-- Symmetry of `besselFKKernelN` in `x` and `y` (`-1 < α`, `0 < τ`, `1 ≤ N`). -/
theorem besselFKKernelN_comm {α τ : ℝ} (hα : -1 < α) (hτ : 0 < τ) {V : ℝ → ℝ}
    (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    besselFKKernelN α τ V N x y = besselFKKernelN α τ V N y x :=
  besselFKIterKernel_comm hα
    (div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))) hV_meas hV_lb N x y

/-- Trapezoidal Riemann sum of `V` along `ω : ℕ → ℝ` over `n` steps of size `ε`. -/
def trapezoidSeqSum (ε : ℝ) (V : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (ε / 2) * (V (ω k) + V (ω (k + 1)))

/-- Definitional unfolding of `trapezoidSeqSum`. -/
theorem trapezoidSeqSum_def (ε : ℝ) (V : ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    trapezoidSeqSum ε V n ω = ∑ k ∈ Finset.range n, (ε / 2) * (V (ω k) + V (ω (k + 1))) := by rfl

/-- `N`-step discrete-time Bessel Feynman–Kac expectation under `besselTrajMeasure`
(`\eqref{BesselFK}`). -/
def besselFKExpectationN (α : ℝ) (hα : -1 < α) (τ : ℝ) (V f : ℝ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∫ ω, f (ω N) * Real.exp (-trapezoidSeqSum (τ / N) V N ω)
    ∂(besselTrajMeasure α hα (fun k ↦ (k : ℝ) * (τ / N)) y)

/-- Definitional unfolding of `besselFKExpectationN`. -/
theorem besselFKExpectationN_def (α : ℝ) (hα : -1 < α) (τ : ℝ) (V f : ℝ → ℝ) (N : ℕ) (y : ℝ) :
    besselFKExpectationN α hα τ V f N y =
      ∫ ω, f (ω N) * Real.exp (-trapezoidSeqSum (τ / N) V N ω)
        ∂(besselTrajMeasure α hα (fun k ↦ (k : ℝ) * (τ / N)) y) := by rfl

private lemma besselFKStepKernel_integral_bdd {α ε C : ℝ} (hα : -1 < α) (hε : 0 < ε)
    {V g : ℝ → ℝ} (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z)
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ z, |g z| ≤ M) :
    Measurable (fun z ↦ ∫ x, besselFKStepKernel α ε V x z * g x ∂(besselSpeedMeasure α)) ∧
      ∀ z, |∫ x, besselFKStepKernel α ε V x z * g x ∂(besselSpeedMeasure α)| ≤
        Real.exp (-ε * C) * M := by
  have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
  have h1 := measurable_besselFKIterKernel hα hε hV_meas 1
  have hm : Measurable fun p : ℝ × ℝ ↦ besselFKStepKernel α ε V p.2 p.1 * g p.2 :=
    (h1.comp (measurable_snd.prodMk measurable_fst)).mul (hg_meas.comp measurable_snd)
  refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable, fun z ↦ ?_⟩
  have hpt : ∀ x : ℝ, |besselFKStepKernel α ε V x z * g x| ≤
      (Real.exp (-ε * C) * M) * besselTransitionDensity α ε z x := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (besselFKStepKernel_nonneg hα ε V x z)]
    calc _ ≤ (Real.exp (-ε * C) * besselTransitionDensity α ε x z) * M :=
          mul_le_mul (besselFKStepKernel_le hα hε.le hV x z) (hg_bd x) (abs_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (besselTransitionDensity_nonneg hα ε x z))
      _ = _ := by rw [besselTransitionDensity_comm]; ring
  have hdom : Integrable (fun x ↦ (Real.exp (-ε * C) * M) * besselTransitionDensity α ε z x)
      (besselSpeedMeasure α) :=
    (integrable_besselTransitionDensity_speedMeasure hα hε z).const_mul _
  have hint : Integrable (fun x ↦ |besselFKStepKernel α ε V x z * g x|) (besselSpeedMeasure α) :=
    hdom.mono' (hm.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt x)
  calc |∫ x, besselFKStepKernel α ε V x z * g x ∂(besselSpeedMeasure α)|
      ≤ ∫ x, |besselFKStepKernel α ε V x z * g x| ∂(besselSpeedMeasure α) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (Real.exp (-ε * C) * M) * besselTransitionDensity α ε z x ∂(besselSpeedMeasure α) :=
        integral_mono hint hdom hpt
    _ = Real.exp (-ε * C) * M := by
        rw [integral_const_mul, integral_besselTransitionDensity_speedMeasure hα hε z, mul_one]

private lemma besselFKIterKernel_swap_mul {α ε C : ℝ} (hα : -1 < α) (hε : 0 < ε)
    {V g : ℝ → ℝ} (hV_meas : Measurable V) (hV : ∀ z, C ≤ V z)
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ z, |g z| ≤ M) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ∫ z, besselFKIterKernel α ε V n z y *
        (∫ x, besselFKStepKernel α ε V x z * g x ∂(besselSpeedMeasure α))
        ∂(besselSpeedMeasure α) =
      ∫ x, besselFKIterKernel α ε V (n + 1) x y * g x ∂(besselSpeedMeasure α) := by
  have : SigmaFinite (besselSpeedMeasure α) := sigmaFinite_besselSpeedMeasure hα
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bd 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) * ε :=
    mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) hε
  have h1 := measurable_besselFKIterKernel hα hε hV_meas 1
  have hm := measurable_besselFKIterKernel hα hε hV_meas n
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦
      besselFKIterKernel α ε V n p.1 y * (besselFKStepKernel α ε V p.2 p.1 * g p.2) :=
    (hm.comp (measurable_fst.prodMk measurable_const)).mul
      ((h1.comp (measurable_snd.prodMk measurable_fst)).mul (hg_meas.comp measurable_snd))
  have hpt_x : ∀ z x : ℝ, ‖besselFKIterKernel α ε V n z y *
      (besselFKStepKernel α ε V x z * g x)‖ ≤
      (besselFKIterKernel α ε V n z y * (Real.exp (-ε * C) * M)) *
        besselTransitionDensity α ε z x := fun z x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselFKIterKernel_nonneg hα ε V n z y),
      abs_of_nonneg (besselFKStepKernel_nonneg hα ε V x z)]
    calc _ ≤ besselFKIterKernel α ε V n z y *
            ((Real.exp (-ε * C) * besselTransitionDensity α ε x z) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (besselFKStepKernel_le hα hε.le hV x z) (hg_bd x)
            (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le
              (besselTransitionDensity_nonneg hα ε x z)))
            (besselFKIterKernel_nonneg hα ε V n z y)
      _ = _ := by rw [besselTransitionDensity_comm]; ring
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      besselFKIterKernel α ε V n p.1 y * (besselFKStepKernel α ε V p.2 p.1 * g p.2))
      ((besselSpeedMeasure α).prod (besselSpeedMeasure α)) := by
    rw [integrable_prod_iff hprod_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ ((integrable_besselTransitionDensity_speedMeasure hα hε z).const_mul
      _).mono' (hprod_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hpt_x z)), ?_⟩
    refine ((integrable_besselTransitionDensity_speedMeasure hα hn_pos y).const_mul
      (Real.exp (-(n : ℝ) * ε * C) * (Real.exp (-ε * C) * M))).mono'
      (hprod_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom_x := (integrable_besselTransitionDensity_speedMeasure hα hε z).const_mul
      (besselFKIterKernel α ε V n z y * (Real.exp (-ε * C) * M))
    have hint_x : Integrable (fun x ↦ ‖besselFKIterKernel α ε V n z y *
        (besselFKStepKernel α ε V x z * g x)‖) (besselSpeedMeasure α) :=
      hdom_x.mono'
        (hprod_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [norm_norm]; exact hpt_x z x)
    calc ∫ x, ‖besselFKIterKernel α ε V n z y * (besselFKStepKernel α ε V x z * g x)‖
            ∂(besselSpeedMeasure α)
        ≤ ∫ x, (besselFKIterKernel α ε V n z y * (Real.exp (-ε * C) * M)) *
            besselTransitionDensity α ε z x ∂(besselSpeedMeasure α) :=
          integral_mono hint_x hdom_x (hpt_x z)
      _ = besselFKIterKernel α ε V n z y * (Real.exp (-ε * C) * M) := by
          rw [integral_const_mul, integral_besselTransitionDensity_speedMeasure hα hε z, mul_one]
      _ ≤ (Real.exp (-(n : ℝ) * ε * C) * besselTransitionDensity α ((n : ℝ) * ε) z y) *
            (Real.exp (-ε * C) * M) :=
          mul_le_mul_of_nonneg_right (besselFKIterKernel_le hα hε hV_meas hV hn z y)
            (mul_nonneg (Real.exp_pos _).le hM0)
      _ = _ := by rw [besselTransitionDensity_comm]; ring
  calc ∫ z, besselFKIterKernel α ε V n z y *
          (∫ x, besselFKStepKernel α ε V x z * g x ∂(besselSpeedMeasure α))
          ∂(besselSpeedMeasure α)
      = ∫ z, ∫ x, besselFKIterKernel α ε V n z y * (besselFKStepKernel α ε V x z * g x)
          ∂(besselSpeedMeasure α) ∂(besselSpeedMeasure α) :=
        integral_congr_ae (ae_of_all _ fun z ↦ (integral_const_mul _ _).symm)
    _ = ∫ x, ∫ z, besselFKIterKernel α ε V n z y * (besselFKStepKernel α ε V x z * g x)
          ∂(besselSpeedMeasure α) ∂(besselSpeedMeasure α) := integral_integral_swap hprod_int
    _ = ∫ x, besselFKIterKernel α ε V (n + 1) x y * g x ∂(besselSpeedMeasure α) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
        rw [besselFKIterKernel_succ α ε V hn x y, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)

private theorem besselTrajMeasure_fk_iter (α : ℝ) (hα : -1 < α) {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (g : ℝ → ℝ), Measurable g → (∃ M, ∀ z, |g z| ≤ M) → ∀ y : ℝ,
      ∫ ω, g (ω n) * Real.exp (-trapezoidSeqSum ε V n ω)
          ∂(besselTrajMeasure α hα (fun k ↦ (k : ℝ) * ε) y) =
        ∫ x, besselFKIterKernel α ε V n x y * g x ∂(besselSpeedMeasure α)
  | 0, hn, _, _, _, _ => absurd hn (by decide)
  | 1, _, g, hg_meas, _, y => by
      have hae := besselTrajMeasure_ae_eval_zero α hα (fun k ↦ (k : ℝ) * ε) y
      let φ : ℝ → ℝ := fun x ↦ g x * Real.exp (-(ε / 2) * (V y + V x))
      have hφ_meas : Measurable φ :=
        hg_meas.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add hV_meas)))
      have hcongr : ∫ ω, g (ω 1) * Real.exp (-trapezoidSeqSum ε V 1 ω)
            ∂(besselTrajMeasure α hα (fun k ↦ (k : ℝ) * ε) y) =
          ∫ ω, φ (ω 1) ∂(besselTrajMeasure α hα (fun k ↦ (k : ℝ) * ε) y) := by
        refine integral_congr_ae (hae.mono fun ω hω ↦ ?_); dsimp only [φ]
        rw [trapezoidSeqSum_def, Finset.range_one, Finset.sum_singleton, hω, neg_mul]
      rw [hcongr, ← integral_map (measurable_pi_apply 1).aemeasurable hφ_meas.aestronglyMeasurable,
        besselTrajMeasure_map_eval_one, show ((1 : ℕ) : ℝ) * ε - ((0 : ℕ) : ℝ) * ε = ε by simp,
        integral_besselTransitionKernel_speedMeasure hα hε y]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [φ]
      rw [smul_eq_mul, besselFKIterKernel_one, besselFKStepKernel_def,
        besselTransitionDensity_comm α ε y x, add_comm (V y) (V x)]; ring
  | n + 2, _, g, hg_meas, ⟨M, hg_bd⟩, y => by
      obtain ⟨C, hC⟩ := hV_lb
      let t : ℕ → ℝ := fun k ↦ (k : ℝ) * ε
      let μ := besselTrajMeasure α hα t y
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ n.zero_le
      let S : (Π _ : Finset.Iic (n + 1), ℝ) → ℝ := fun u ↦
        ∑ k : Fin (n + 1), (ε / 2) *
          (V (u ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt k.2)⟩) +
            V (u ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩))
      have hS_meas : Measurable S := Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        ((hV_meas.comp (measurable_pi_apply _)).add (hV_meas.comp (measurable_pi_apply _)))
      let F : (Π _ : Finset.Iic (n + 1), ℝ) × ℝ → ℝ := fun p ↦
        Real.exp (-S p.1) *
          (g p.2 * Real.exp (-(ε / 2) * (V (p.1 ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) + V p.2)))
      have hF_meas : Measurable F :=
        (Real.measurable_exp.comp (hS_meas.comp measurable_fst).neg).mul
          ((hg_meas.comp measurable_snd).mul (Real.measurable_exp.comp (measurable_const.mul
            ((hV_meas.comp ((measurable_pi_apply _).comp measurable_fst)).add
              (hV_meas.comp measurable_snd)))))
      have hcomp_eq : μ.map (fun ω ↦ (Preorder.frestrictLe (n + 1) ω, ω (n + 2))) =
          (μ.map (Preorder.frestrictLe (n + 1))) ⊗ₘ besselStepKernel α hα t (n + 1) := by
        simpa [μ, besselTrajMeasure_def] using
          (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ ↦ ℝ) (μ₀ := Measure.dirac y) (κ := besselStepKernel α hα t)
            (a := n + 1)).symm
      have : IsProbabilityMeasure (μ.map (Preorder.frestrictLe (n + 1))) :=
        (Measure.isProbabilityMeasure_map_iff
          (Preorder.measurable_frestrictLe (n + 1)).aemeasurable).mpr inferInstance
      have hF_int : Integrable F
          ((μ.map (Preorder.frestrictLe (n + 1))) ⊗ₘ besselStepKernel α hα t (n + 1)) := by
        refine Integrable.of_bound hF_meas.aestronglyMeasurable
          (Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) * max M 0) (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp only [F]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          mul_left_comm, ← Real.exp_add, mul_comm]
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) ((hg_bd p.2).trans (le_max_left M 0))
          (abs_nonneg _) (Real.exp_pos _).le
        have hS_ge : ((n + 1 : ℕ) : ℝ) * ε * C ≤ S p.1 := by
          calc ((n + 1 : ℕ) : ℝ) * ε * C = ∑ _k : Fin (n + 1), (ε * C) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            _ ≤ S p.1 := Finset.sum_le_sum fun k _ ↦ by
                have h1 := hC (p.1 ⟨k.1, Finset.mem_Iic.mpr (Nat.le_of_lt k.2)⟩)
                have h2 := hC (p.1 ⟨k.1 + 1, Finset.mem_Iic.mpr k.2⟩)
                nlinarith
        have hlast := hC (p.1 ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
        have hp2 := hC p.2
        push_cast at hS_ge ⊢; nlinarith
      let g' : ℝ → ℝ := fun z ↦ ∫ x, besselFKStepKernel α ε V x z * g x ∂(besselSpeedMeasure α)
      obtain ⟨hg'_meas, hg'_bd⟩ := besselFKStepKernel_integral_bdd hα hε hV_meas hC hg_meas hg_bd
      have hS_eq : ∀ ω : ℕ →
        ℝ, S (Preorder.frestrictLe (n + 1) ω) = trapezoidSeqSum ε V (n + 1) ω :=
        fun ω ↦ by
          simp only [S, Preorder.frestrictLe_apply]
          rw [trapezoidSeqSum_def, Fin.sum_univ_eq_sum_range
            (fun k ↦ (ε / 2) * (V (ω k) + V (ω (k + 1)))) (n + 1)]
      have hrew : (fun ω : ℕ → ℝ ↦ g (ω (n + 2)) * Real.exp (-trapezoidSeqSum ε V (n + 2) ω)) =
          fun ω ↦ F (Preorder.frestrictLe (n + 1) ω, ω (n + 2)) := by
        ext ω; dsimp only [F]; rw [hS_eq, trapezoidSeqSum_def, trapezoidSeqSum_def,
          Finset.sum_range_succ, neg_add, Real.exp_add, neg_mul]
        simp only [Preorder.frestrictLe_apply]; ring
      have hstep_int : ∀ u : Π _ : Finset.Iic (n + 1), ℝ,
          ∫ x, F (u, x) ∂(besselStepKernel α hα t (n + 1) u) =
            Real.exp (-S u) * g' (u ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) := fun u ↦ by
        rw [besselStepKernel_apply,
          show t (n + 1 + 1) - t (n + 1) = ε by dsimp [t]; push_cast; ring,
          integral_besselTransitionKernel_speedMeasure hα hε]
        dsimp only [F, g']; rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
        rw [smul_eq_mul, besselFKStepKernel_def, besselTransitionDensity_comm α ε _ x,
          add_comm (V x)]; ring
      have hm_pair : Measurable fun ω : ℕ → ℝ ↦ (Preorder.frestrictLe (n + 1) ω, ω (n + 2)) :=
        (Preorder.measurable_frestrictLe (n + 1)).prodMk (measurable_pi_apply (n + 2))
      calc ∫ ω, g (ω (n + 2)) * Real.exp (-trapezoidSeqSum ε V (n + 2) ω) ∂μ
          = ∫ p, F p ∂(μ.map (fun ω ↦ (Preorder.frestrictLe (n + 1) ω, ω (n + 2)))) := by
            rw [hrew, integral_map hm_pair.aemeasurable hF_meas.aestronglyMeasurable]
        _ = ∫ u, ∫ x, F (u, x) ∂(besselStepKernel α hα t (n + 1) u)
              ∂(μ.map (Preorder.frestrictLe (n + 1))) := by
            rw [hcomp_eq, MeasureTheory.Measure.integral_compProd hF_int]
        _ = ∫ ω, g' (ω (n + 1)) * Real.exp (-trapezoidSeqSum ε V (n + 1) ω) ∂μ := by
            simp_rw [hstep_int]
            rw [integral_map (Preorder.measurable_frestrictLe (n + 1)).aemeasurable
              ((Real.measurable_exp.comp hS_meas.neg).mul
                (hg'_meas.comp (measurable_pi_apply _))).aestronglyMeasurable]
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
            rw [hS_eq, Preorder.frestrictLe_apply, mul_comm]
        _ = ∫ z, besselFKIterKernel α ε V (n + 1) z y * g' z ∂(besselSpeedMeasure α) :=
            besselTrajMeasure_fk_iter α hα hε hV_meas ⟨C, hC⟩ hn1 g' hg'_meas ⟨_, hg'_bd⟩ y
        _ = ∫ x, besselFKIterKernel α ε V (n + 2) x y * g x ∂(besselSpeedMeasure α) :=
            besselFKIterKernel_swap_mul hα hε hV_meas hC hg_meas hg_bd hn1 y

/-- **Discrete-time Bessel Feynman–Kac expectation identity (`\eqref{BesselFK}`)**: for `-1 < α`,
`0 < τ`, `1 ≤ N`, measurable bounded-below `V`, and measurable bounded `f`, the `N`-step
expectation under `besselTrajMeasure` equals integration against `besselFKKernelN`. -/
theorem besselFKExpectationN_eq_integral (α : ℝ) (hα : -1 < α) {τ : ℝ} (hτ : 0 < τ)
    {V f : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M) {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    besselFKExpectationN α hα τ V f N y =
      ∫ x, besselFKKernelN α τ V N x y * f x ∂(besselSpeedMeasure α) :=
  besselTrajMeasure_fk_iter α hα
    (div_pos hτ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)))
    hV_meas hV_lb hN f hf_meas hf_bd y

/-! ### 2. Continuous-Path Bessel Feynman–Kac Expectation on `C(ℝ≥0, ℝ)` -/

/-- Continuous-path Bessel Feynman–Kac expectation on `C(ℝ≥0, ℝ)` for integer dimension `d`
(`\eqref{BesselFK}`). -/
def besselPathFKExpectation (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (hτ : 0 ≤ τ)
    (V f : ℝ → ℝ) : ℝ :=
  ∫ γ, f (γ ⟨τ, hτ⟩) * Real.exp (-∫ s in (0 : ℝ)..τ, V (γ (Real.toNNReal s)))
    ∂(besselPathLaw d y)

/-- Definitional unfolding of `besselPathFKExpectation`. -/
theorem besselPathFKExpectation_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (hτ : 0 ≤ τ)
    (V f : ℝ → ℝ) :
    besselPathFKExpectation d y τ hτ V f =
      ∫ γ, f (γ ⟨τ, hτ⟩) * Real.exp (-∫ s in (0 : ℝ)..τ, V (γ (Real.toNNReal s)))
        ∂(besselPathLaw d y) := by rfl

/-- `N`-step trapezoidal Riemann sum of `V` along `γ : C(ℝ≥0, ℝ)` on `[0, τ]`. -/
def trapezoidPathSum (τ : ℝ) (V : ℝ → ℝ) (N : ℕ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
  ∑ k ∈ Finset.range N, ((τ / N) / 2) *
    (V (γ (Real.toNNReal ((k : ℝ) * (τ / N)))) + V (γ (Real.toNNReal (((k : ℝ) + 1) * (τ / N)))))

/-- Definitional unfolding of `trapezoidPathSum`. -/
theorem trapezoidPathSum_def (τ : ℝ) (V : ℝ → ℝ) (N : ℕ) (γ : C(ℝ≥0, ℝ)) :
    trapezoidPathSum τ V N γ =
      ∑ k ∈ Finset.range N, ((τ / N) / 2) *
        (V (γ (Real.toNNReal ((k : ℝ) * (τ / N)))) +
          V (γ (Real.toNNReal (((k : ℝ) + 1) * (τ / N))))) := by rfl

private lemma tendsto_trapezoid_sum {g : ℝ → ℝ} (hg : Continuous g) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((τ / N) / 2) *
        (g ((k : ℝ) * (τ / N)) + g (((k : ℝ) + 1) * (τ / N))))
      atTop (𝓝 (∫ s in (0 : ℝ)..τ, g s)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / (2 * τ)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (τ / η)
  refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  let ε : ℝ := τ / (N : ℝ)
  have hε_pos : 0 < ε := div_pos hτ hN_pos
  have hε_lt : ε < η := (div_lt_iff₀ hN_pos).mpr <| by
    have h1 : τ / η < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
    rwa [div_lt_iff₀ hη, mul_comm] at h1
  have hsplit : ∫ s in (0 : ℝ)..τ, g s =
      ∑ k ∈ Finset.range N, ∫ s in ((k : ℝ) * ε)..(((k : ℝ) + 1) * ε), g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) * ε) (n := N) (f := g) fun k _ ↦ hg.intervalIntegrable _ _
    simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at h
    have hNε : (N : ℝ) * ε = τ := by dsimp [ε]; exact mul_div_cancel₀ τ hN_pos.ne'
    rw [hNε] at h
    exact h.symm
  rw [Real.dist_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |(ε / 2) * (g ((k : ℝ) * ε) + g (((k : ℝ) + 1) * ε)) -
          ∫ s in ((k : ℝ) * ε)..(((k : ℝ) + 1) * ε), g s| ≤
        (δ / (2 * τ)) * ε := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    let a : ℝ := (k : ℝ) * ε; let b : ℝ := ((k : ℝ) + 1) * ε
    have hba : b - a = ε := by dsimp [a, b]; ring
    have ha_mem : a ∈ Set.Icc (0 : ℝ) τ := ⟨by dsimp [a]; positivity, by
      dsimp [a, ε]; rw [mul_div_assoc', div_le_iff₀ hN_pos, mul_comm τ]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN.le) hτ.le⟩
    have hb_mem : b ∈ Set.Icc (0 : ℝ) τ := ⟨by dsimp [b]; positivity, by
      dsimp [b, ε]; rw [mul_div_assoc', div_le_iff₀ hN_pos, mul_comm τ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN : (k : ℝ) + 1 ≤ N) hτ.le⟩
    rw [show (ε / 2) * (g a + g b) - ∫ s in a..b, g s =
        ∫ s in a..b, ((g a + g b) / 2 - g s) by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, hba]; ring]
    have hbd : ∀ s ∈ Set.uIoc a b, ‖(g a + g b) / 2 - g s‖ ≤ δ / (2 * τ) := fun s hs ↦ by
      rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hs
      have hs_mem : s ∈ Set.Icc (0 : ℝ) τ := ⟨ha_mem.1.trans hs.1.le, hs.2.trans hb_mem.2⟩
      have h1 := hη_uc a ha_mem s hs_mem (by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1]), neg_sub]; linarith [hs.2, hba])
      have h2 := hη_uc b hb_mem s hs_mem (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1, hba])
      rw [Real.dist_eq] at h1 h2
      rw [Real.norm_eq_abs, show (g a + g b) / 2 - g s = ((g a - g s) + (g b - g s)) / 2 by ring,
        abs_div, abs_two]
      linarith [abs_add_le (g a - g s) (g b - g s)]
    simpa [Real.norm_eq_abs, hba, abs_of_pos hε_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc _ ≤ ∑ k ∈ Finset.range N, |(ε / 2) * (g ((k : ℝ) * ε) + g (((k : ℝ) + 1) * ε)) -
            ∫ s in ((k : ℝ) * ε)..(((k : ℝ) + 1) * ε), g s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, ((δ / (2 * τ)) * ε) := Finset.sum_le_sum hterm
    _ = δ / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [ε]
                    field_simp [hN_pos.ne', hτ.ne']
    _ < δ := half_lt_self hδ

/-- Dominated convergence of trapezoidal Riemann-sum expectations to `besselPathFKExpectation` on
`C(ℝ≥0, ℝ)`. -/
theorem tendsto_besselPathFK_trapezoid (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 < τ)
    {V f : ℝ → ℝ} (hV_cont : Continuous V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_cont : Continuous f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M) :
    Tendsto (fun N : ℕ ↦
        ∫ γ, f (γ ⟨τ, hτ.le⟩) * Real.exp (-trapezoidPathSum τ V N γ) ∂(besselPathLaw d y))
      atTop (𝓝 (besselPathFKExpectation d y τ hτ.le V f)) := by
  obtain ⟨C, hC⟩ := hV_lb; obtain ⟨M, hM⟩ := hf_bd
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  let B : ℝ := M * max 1 (Real.exp (-τ * C))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B)
    ?_ ?_
  · intro N
    have hc : Continuous fun γ : C(ℝ≥0, ℝ) ↦
        f (γ ⟨τ, hτ.le⟩) * Real.exp (-trapezoidPathSum τ V N γ) := by
      refine (hf_cont.comp (continuous_eval_const (⟨τ, hτ.le⟩ : ℝ≥0))).mul
        (Real.continuous_exp.comp ?_)
      simp only [trapezoidPathSum_def]
      fun_prop
    exact hc.measurable.aestronglyMeasurable
  · intro N; refine ae_of_all _ fun γ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (hM _) ?_ (Real.exp_pos _).le hM0
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [trapezoidPathSum_def, Finset.range_zero, Finset.sum_empty, neg_zero,
        Real.exp_zero]; exact le_max_left _ _
    · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hsum : τ * C ≤ trapezoidPathSum τ V N γ := by
        rw [trapezoidPathSum_def]
        calc τ * C = ∑ _k ∈ Finset.range N, ((τ / (N : ℝ)) * C) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
          _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
              have hε : 0 ≤ τ / (N : ℝ) := (div_pos hτ hN_pos).le
              have h1 := hC (γ (Real.toNNReal ((k : ℝ) * (τ / (N : ℝ)))))
              have h2 := hC (γ (Real.toNNReal (((k : ℝ) + 1) * (τ / (N : ℝ)))))
              nlinarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans (le_max_right 1 _)
  · refine ae_of_all _ fun γ ↦ tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_trapezoid_sum (hV_cont.comp (γ.continuous.comp continuous_real_toNNReal)) hτ).neg)

private lemma piGluedWiener_increment_law_eq {d : ℕ} (hd : 1 ≤ d) {s t : ℝ≥0} (hst : s ≤ t)
    (hpos : 0 < (t - s : ℝ≥0)) (v : Fin d → ℝ) :
    ((piGluedWienerMeasure (Fin d)).map
        (fun ω (i : Fin d) ↦ piGluedWienerProcess (Fin d) i t ω -
          piGluedWienerProcess (Fin d) i s ω)).map
        (fun δ : Fin d → ℝ ↦ Real.sqrt (∑ i : Fin d, (v i + δ i) ^ 2)) =
      besselTransitionKernel ((d : ℝ) / 2 - 1)
        (by have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith)
        ((t - s : ℝ≥0) : ℝ) (Real.sqrt (∑ i : Fin d, (v i) ^ 2)) := by
  let P := piGluedWienerMeasure (Fin d); let W := piGluedWienerProcess (Fin d)
  have hF := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
  have hIB := isIndepPreBrownian_piGluedWienerProcess (Fin d)
  let Δ : (Fin d → ℕ → C(unitInterval, ℝ)) → (Fin d → ℝ) := fun ω i ↦ W i t ω - W i s ω
  let W0 : (Fin d → ℕ → C(unitInterval, ℝ)) → (Fin d → ℝ) := fun ω i ↦ W i (t - s) ω
  have hΔ_law : P.map Δ = Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s) := by
    have hm : ∀ i : Fin d, AEMeasurable (fun ω ↦ W i t ω - W i s ω) P := fun i ↦
      (((measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).sub
        ((measurable_gluedWienerProcess s).comp (measurable_pi_apply i))).aemeasurable
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp (hF.2.2.2 hst).1]
    congr 1; funext i; exact ((hIB.coord i).hasLaw_sub_of_le hst).map_eq
  have hW0_law : P.map W0 = Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s) := by
    have hm : ∀ i : Fin d, AEMeasurable (fun ω ↦ W i (t - s) ω) P := fun i ↦
      ((measurable_gluedWienerProcess (t - s)).comp (measurable_pi_apply i)).aemeasurable
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp (hIB.iIndepFun_eval (t - s))]
    congr 1; funext i
    have hsub := ((hIB.coord i).hasLaw_sub_of_le (s := 0) (t := t - s) bot_le).map_eq
    rw [tsub_zero] at hsub
    have hae : (fun ω ↦ W i (t - s) ω - W i 0 ω) =ᵐ[P] fun ω ↦ W i (t - s) ω :=
      ((hIB.coord i).eval_zero_ae_eq_zero).mono fun ω hω ↦ by dsimp only [W]; rw [hω, sub_zero]
    rw [← Measure.map_congr hae]
    exact hsub
  have hW0_meas : Measurable W0 :=
    Measurable.of_eval fun i ↦ (measurable_gluedWienerProcess (t - s)).comp (measurable_pi_apply i)
  have hnorm_meas : Measurable fun δ : Fin d → ℝ ↦ Real.sqrt (∑ i : Fin d, (v i + δ i) ^ 2) :=
    Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.add (measurable_pi_apply i)).pow_const 2)
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hz_norm : ‖z‖ = Real.sqrt (∑ i : Fin d, (v i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [z]
  rw [hΔ_law, ← hW0_law, Measure.map_map hnorm_meas hW0_meas, ← hz_norm]
  have hcongr : (fun δ : Fin d → ℝ ↦ Real.sqrt (∑ i : Fin d, (v i + δ i) ^ 2)) ∘ W0 =
      fun ω ↦ besselProcess z W (t - s) ω :=
    funext fun ω ↦ by
      rw [Function.comp_apply, besselProcess_apply, squaredBesselProcess_apply]
  rw [hcongr]
  exact (hasLaw_besselProcess_eq_besselTransitionKernel hd hIB z hpos).map_eq

private theorem piGluedWiener_bessel_fk_iter {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (g : ℝ → ℝ), Measurable g → (∃ M, ∀ z, |g z| ≤ M) →
      ∀ y : EuclideanSpace ℝ (Fin d),
        ∫ ω, g (besselSamplePath d y ω (Real.toNNReal ((n : ℝ) * ε))) *
            Real.exp (-∑ k ∈ Finset.range n, (ε / 2) *
              (V (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε))) +
                V (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε)))))
            ∂(piGluedWienerMeasure (Fin d)) =
          ∫ x, besselFKIterKernel ((d : ℝ) / 2 - 1) ε V n x ‖y‖ * g x
            ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1))
  | 0, hn, _, _, _, _ => absurd hn (by decide)
  | 1, _, g, hg_meas, _, y => by
      have hα : -1 < (d : ℝ) / 2 - 1 := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
      have hlaw := hasLaw_besselProcess_eq_besselTransitionKernel hd
        (isIndepPreBrownian_piGluedWienerProcess (Fin d)) y hε
      let φ : ℝ → ℝ := fun x ↦ g x * Real.exp (-(ε / 2) * (V ‖y‖ + V x))
      have hφ_meas : Measurable φ :=
        hg_meas.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add hV_meas)))
      let t₁ : ℝ≥0 := ⟨ε, hε.le⟩
      have hrew : (fun ω ↦ g (besselSamplePath d y ω (Real.toNNReal ((1 : ℕ) * ε))) *
            Real.exp (-∑ k ∈ Finset.range 1, (ε / 2) *
              (V (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε))) +
                V (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε)))))) =
          fun ω ↦ φ (besselProcess y (piGluedWienerProcess (Fin d)) t₁ ω) := by
        ext ω; dsimp only [φ]
        have h0 : besselProcess y (piGluedWienerProcess (Fin d)) 0 ω = ‖y‖ := by
          rw [← norm_euclideanDisplacedProcess]; congr 1; ext i; simp [gluedWienerProcess_zero]
        have h1t : Real.toNNReal ε = t₁ := NNReal.eq (Real.coe_toNNReal ε hε.le)
        simp only [Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
          zero_mul, zero_add, Real.toNNReal_zero, h1t]
        rw [besselSamplePath_apply, besselSamplePath_apply, h0, neg_mul]
      rw [hrew, ← integral_map hlaw.aemeasurable hφ_meas.aestronglyMeasurable, hlaw.map_eq,
        integral_besselTransitionKernel_speedMeasure hα hε]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [φ]
      rw [smul_eq_mul, besselFKIterKernel_one, besselFKStepKernel_def,
        besselTransitionDensity_comm _ ε ‖y‖ x, add_comm (V ‖y‖) (V x)]; ring
  | n + 2, _, g, hg_meas, ⟨M, hg_bd⟩, y => by
      obtain ⟨C, hC⟩ := hV_lb
      have hα : -1 < (d : ℝ) / 2 - 1 := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
      have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ n.zero_le
      let P := piGluedWienerMeasure (Fin d); let W := piGluedWienerProcess (Fin d)
      let ℱ := Filtration.natural (fun u ω (i : Fin d) ↦ W i u ω) fun u ↦
        (Measurable.of_eval fun i ↦
          (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
      have hF : IsFilteredIndepPreBrownian ℱ W P :=
        isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
      let s : ℝ≥0 := Real.toNNReal (((n + 1 : ℕ) : ℝ) * ε)
      let t : ℝ≥0 := Real.toNNReal (((n + 2 : ℕ) : ℝ) * ε)
      have hst : s ≤ t := Real.toNNReal_le_toNNReal (by push_cast; nlinarith)
      have hts : ((t - s : ℝ≥0) : ℝ) = ε := by
        rw [NNReal.coe_sub hst, Real.coe_toNNReal _ (by positivity),
          Real.coe_toNNReal _ (by positivity)]; push_cast; ring
      have hts_pos : (0 : ℝ≥0) < t - s := by exact_mod_cast (hts ▸ hε)
      let U : (Fin d → ℕ → C(unitInterval, ℝ)) → ℝ × (Fin d → ℝ) := fun ω ↦
        (Real.exp (-∑ k ∈ Finset.range (n + 1), (ε / 2) *
          (V (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε))) +
            V (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε))))),
          fun i ↦ y i + W i s ω)
      let Δ : (Fin d → ℕ → C(unitInterval, ℝ)) → (Fin d → ℝ) := fun ω i ↦ W i t ω - W i s ω
      have hW_Fs : ∀ u : ℝ≥0, u ≤ s →
          Measurable[ℱ s] (fun ω (i : Fin d) ↦ y i + W i u ω) := fun u hu ↦
        @Measurable.of_eval _ _ _ (ℱ s) _ (fun ω i ↦ y i + W i u ω) fun i ↦
          measurable_const.add ((hF.2.2.1 i u).mono (ℱ.mono hu) le_rfl)
      have hb_Fs : ∀ u : ℝ≥0, u ≤ s →
          Measurable[ℱ s] (fun ω ↦ besselSamplePath d y ω u) := fun u hu ↦ by
        have : (fun ω ↦ besselSamplePath d y ω u) =
            fun ω ↦ Real.sqrt (∑ i : Fin d, (y i + W i u ω) ^ 2) :=
          funext fun ω ↦ by rw [besselSamplePath_apply, besselProcess_apply,
            squaredBesselProcess_apply]
        rw [this]
        exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp (hW_Fs u hu)).pow_const 2)
      have hU_Fs : Measurable[ℱ s] U := by
        refine Measurable.prodMk (Real.measurable_exp.comp
          (Finset.measurable_sum _ fun k hk ↦ ?_).neg) (hW_Fs s le_rfl)
        have hk_le : k < n + 1 := Finset.mem_range.mp hk
        exact measurable_const.mul ((hV_meas.comp (hb_Fs _ (Real.toNNReal_le_toNNReal
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le.le) hε.le)))).add
          (hV_meas.comp (hb_Fs _ (Real.toNNReal_le_toNNReal
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hε.le)))))
      have hU_meas : Measurable U := hU_Fs.mono (ℱ.le s) le_rfl
      have hΔ_meas : Measurable Δ := Measurable.of_eval fun i ↦
        ((measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).sub
          ((measurable_gluedWienerProcess s).comp (measurable_pi_apply i))
      have hind_UΔ : IndepFun U Δ P :=
        (IndepFun_iff_Indep U Δ P).mpr
          (indep_of_indep_of_le_right (hF.2.2.2 hst).2 hU_Fs.comap_le).symm
      let rNorm : (Fin d → ℝ) → ℝ := fun v ↦ Real.sqrt (∑ i : Fin d, (v i) ^ 2)
      let rAdd : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
        fun v δ ↦ Real.sqrt (∑ i : Fin d, (v i + δ i) ^ 2)
      let Φ : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) → ℝ := fun q ↦
        q.1.1 * (g (rAdd q.1.2 q.2) * Real.exp (-(ε / 2) * (V (rNorm q.1.2) + V (rAdd q.1.2 q.2))))
      have hΦ_meas : Measurable Φ := by
        have hnm : Measurable fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ rNorm q.1.2 :=
          Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
            ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).pow_const 2)
        have hadd : Measurable fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦ rAdd q.1.2 q.2 :=
          Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
            (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).add
              ((measurable_pi_apply i).comp measurable_snd)).pow_const 2)
        exact (measurable_fst.comp measurable_fst).mul ((hg_meas.comp hadd).mul
          (Real.measurable_exp.comp (measurable_const.mul
            ((hV_meas.comp hnm).add (hV_meas.comp hadd)))))
      have hrew : (fun ω ↦ g (besselSamplePath d y ω t) *
            Real.exp (-∑ k ∈ Finset.range (n + 2), (ε / 2) *
              (V (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε))) +
                V (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε)))))) =
          fun ω ↦ Φ (U ω, Δ ω) := by
        ext ω; dsimp only [Φ, U, Δ, rNorm, rAdd]
        have ht_eq : Real.sqrt (∑ i : Fin d, (y i + W i s ω + (W i t ω - W i s ω)) ^ 2) =
            besselSamplePath d y ω t := by
          rw [besselSamplePath_apply, besselProcess_apply, squaredBesselProcess_apply]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hs_eq : Real.sqrt (∑ i : Fin d, (y i + W i s ω) ^ 2) = besselSamplePath d y ω s := by
          rw [besselSamplePath_apply, besselProcess_apply, squaredBesselProcess_apply]
        rw [ht_eq, hs_eq, Finset.sum_range_succ, neg_add, Real.exp_add, neg_mul]
        simp only [s, t, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring_nf
      have hΦ_int : Integrable Φ ((P.map U).prod (P.map Δ)) := by
        rw [← (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable
            hΔ_meas.aemeasurable).mp hind_UΔ,
          integrable_map_measure hΦ_meas.aestronglyMeasurable (hU_meas.prodMk hΔ_meas).aemeasurable]
        refine Integrable.of_bound (hΦ_meas.comp (hU_meas.prodMk hΔ_meas)).aestronglyMeasurable
          (Real.exp (-((n + 2 : ℕ) : ℝ) * ε * C) * max M 0) (ae_of_all _ fun ω ↦ ?_)
        change |Φ (U ω, Δ ω)| ≤ _
        rw [← congrFun hrew ω, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        have hsum_le : ((n + 2 : ℕ) : ℝ) * ε * C ≤ ∑ k ∈ Finset.range (n + 2), (ε / 2) *
            (V (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε))) +
              V (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε)))) := by
          calc ((n + 2 : ℕ) : ℝ) * ε * C = ∑ _k ∈ Finset.range (n + 2), (ε * C) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
                have h1 := hC (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε)))
                have h2 := hC (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε)))
                nlinarith
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ((hg_bd _).trans (le_max_left M 0))
          (abs_nonneg _) (Real.exp_pos _).le
      let g' : ℝ → ℝ := fun z ↦
        ∫ x, besselFKStepKernel ((d : ℝ) / 2 - 1) ε V x z * g x
          ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1))
      obtain ⟨hg'_meas, hg'_bd⟩ := besselFKStepKernel_integral_bdd hα hε hV_meas hC hg_meas hg_bd
      have hinner : ∀ p : ℝ × (Fin d → ℝ),
          ∫ δ, Φ (p, δ) ∂(P.map Δ) = p.1 * g' (rNorm p.2) := fun p ↦ by
        dsimp only [Φ]; rw [integral_const_mul]; congr 1
        let ψ : ℝ → ℝ := fun x ↦ g x * Real.exp (-(ε / 2) * (V (rNorm p.2) + V x))
        have hψ : Measurable ψ := hg_meas.mul (Real.measurable_exp.comp
          (measurable_const.mul (measurable_const.add hV_meas)))
        have hnm : Measurable (rAdd p.2) := Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦
            (measurable_const.add (measurable_pi_apply i)).pow_const 2)
        change ∫ δ, ψ (rAdd p.2 δ) ∂(P.map Δ) = g' (rNorm p.2)
        rw [← integral_map hnm.aemeasurable hψ.aestronglyMeasurable,
          piGluedWiener_increment_law_eq hd hst hts_pos p.2, hts,
          integral_besselTransitionKernel_speedMeasure hα hε]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [ψ]
        rw [smul_eq_mul, besselFKStepKernel_def, besselTransitionDensity_comm _ ε (rNorm p.2) x,
          add_comm (V (rNorm p.2)) (V x)]; ring
      have houter_meas : Measurable fun p : ℝ × (Fin d → ℝ) ↦ p.1 * g' (rNorm p.2) :=
        measurable_fst.mul (hg'_meas.comp (Real.continuous_sqrt.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦
            ((measurable_pi_apply i).comp measurable_snd).pow_const 2)))
      calc ∫ ω, g (besselSamplePath d y ω t) *
              Real.exp (-∑ k ∈ Finset.range (n + 2), (ε / 2) *
                (V (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε))) +
                  V (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε))))) ∂P
          = ∫ q, Φ q ∂(P.map (fun ω ↦ (U ω, Δ ω))) := by
            rw [hrew,
              integral_map (hU_meas.prodMk hΔ_meas).aemeasurable hΦ_meas.aestronglyMeasurable]
        _ = ∫ p, ∫ δ, Φ (p, δ) ∂(P.map Δ) ∂(P.map U) := by
            rw [(indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable
              hΔ_meas.aemeasurable).mp hind_UΔ, MeasureTheory.integral_prod Φ hΦ_int]
        _ = ∫ ω, g' (besselSamplePath d y ω s) *
              Real.exp (-∑ k ∈ Finset.range (n + 1), (ε / 2) *
                (V (besselSamplePath d y ω (Real.toNNReal ((k : ℝ) * ε))) +
                  V (besselSamplePath d y ω (Real.toNNReal (((k : ℝ) + 1) * ε))))) ∂P := by
            simp_rw [hinner]
            rw [integral_map hU_meas.aemeasurable houter_meas.aestronglyMeasurable]
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [U, rNorm]
            rw [besselSamplePath_apply, besselProcess_apply, squaredBesselProcess_apply, mul_comm]
        _ = ∫ z, besselFKIterKernel ((d : ℝ) / 2 - 1) ε V (n + 1) z ‖y‖ * g' z
              ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1)) :=
            piGluedWiener_bessel_fk_iter hd hε hV_meas ⟨C, hC⟩ hn1 g' hg'_meas ⟨_, hg'_bd⟩ y
        _ = ∫ x, besselFKIterKernel ((d : ℝ) / 2 - 1) ε V (n + 2) x ‖y‖ * g x
              ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1)) :=
            besselFKIterKernel_swap_mul hα hε hV_meas hC hg_meas hg_bd hn1 ‖y‖

/-- **Exact finite-step bridge between `besselPathLaw d y` and `besselFKKernelN`**: for every
`d ≥ 1`, `0 < τ`, `1 ≤ N`, measurable bounded-below `V`, and measurable bounded `f`, the `N`-step
trapezoidal expectation on `C(ℝ≥0, ℝ)` equals integration against `besselFKKernelN`. -/
theorem besselPathLaw_trapezoid_eq_integral {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d))
    {τ : ℝ} (hτ : 0 < τ) {V f : ℝ → ℝ} (hV_meas : Measurable V) (hV_lb : ∃ C, ∀ z, C ≤ V z)
    (hf_meas : Measurable f) (hf_bd : ∃ M, ∀ z, |f z| ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    ∫ γ, f (γ ⟨τ, hτ.le⟩) * Real.exp (-trapezoidPathSum τ V N γ) ∂(besselPathLaw d y) =
      ∫ x, besselFKKernelN ((d : ℝ) / 2 - 1) τ V N x ‖y‖ * f x
        ∂(besselSpeedMeasure ((d : ℝ) / 2 - 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hε : 0 < τ / (N : ℝ) := div_pos hτ hN_pos
  have hmeas_int : Measurable fun γ : C(ℝ≥0, ℝ) ↦
      f (γ ⟨τ, hτ.le⟩) * Real.exp (-trapezoidPathSum τ V N γ) := by
    refine (hf_meas.comp (ContinuousMap.measurable_eval _)).mul (Real.measurable_exp.comp ?_)
    simp only [trapezoidPathSum_def]
    exact (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
      ((hV_meas.comp (ContinuousMap.measurable_eval _)).add
        (hV_meas.comp (ContinuousMap.measurable_eval _)))).neg
  rw [besselPathLaw_def, integral_map (measurable_besselSamplePath d y).aemeasurable
    hmeas_int.aestronglyMeasurable]
  have hτ_eq : (⟨τ, hτ.le⟩ : ℝ≥0) = Real.toNNReal ((N : ℝ) * (τ / (N : ℝ))) :=
    NNReal.eq (by rw [mul_div_cancel₀ _ hN_pos.ne', Real.coe_toNNReal _ hτ.le]; rfl)
  simp_rw [hτ_eq, trapezoidPathSum_def]
  exact piGluedWiener_bessel_fk_iter hd hε hV_meas hV_lb hN f hf_meas hf_bd y

end Papers.arxiv_2312_12895

end
