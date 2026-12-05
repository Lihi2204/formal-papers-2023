module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import Papers.arxiv_2305_17112.OptimalControl
public import Papers.arxiv_2305_17112.OverdampedLangevin
public import Papers.arxiv_2305_17112.ReactiveCurrent
public import Papers.arxiv_2305_17112.TransitionRate
public import Papers.arxiv_2305_17112.UnderdampedLangevin
public import Papers.arxiv_2305_17112.WienerWitnessAndErrata

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2305_17112.WienerBridgeHelpers
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Bessel Realization, Langevin Transition Rate, and Non-Vacuity Witnesses (`arXiv:2305.17112v1`)

This module provides concrete realizations, transition-rate specialization, and erratum verification
for Yuan, Shah, Bentz, and Cameron, *Optimal control for sampling the transition path process and
estimating rates* (`arXiv:2305.17112v1`), proved entirely under standard Lean axioms:

* **Zero-assumption 3D Bessel realization of Theorem 3.1 (`bessel3DProcess`,
  `theorem_3_1_bessel3D_witness`)**:
  On canonical product Wiener space `MultiWienerSpace (Fin 3)`, the 3D Bessel radial process
  `Y_t = √((x₀ + W⁰_t)² + (W¹_t)² + (W²_t)²)` satisfies all hypotheses of
  `theorem_3_1_optimalControl` unconditionally for every `x₀ ∈ (0, 1)`, yielding the full three-part
  optimal control conclusion with minimum cost `ENNReal.ofReal (-Real.log x₀)`.
* **Full underdamped Langevin transition rate (`transitionRate_langevin_eq`)**:
  Specialization of the general transition-rate integral to phase-space underdamped Langevin
  dynamics (`Eq. nu5`).
* **FEM missing-gradient erratum (`erratum_fem1_missing_grad`)**:
  Counterexample on `(0, 1)` disproving the literal specialization of `Eq. FEM1` (which omits `∇`
  on the test function `w`) while confirming the repaired weak form with `∇w`.
* **1D overdamped Langevin non-vacuity witness (`overdamped1D_bvp_and_reactiveCurrent_witness`)**:
  Joint inhabitation of the overdamped generator, forward/backward committor BVP, and
  divergence-free reactive current hypotheses on the quadratic potential `V₀(x) = x² / 2` over
  `(-1, 1)` at `β = 1`.

## Main declarations

* `bessel3DProcess`, `theorem_3_1_bessel3D_witness`.
* `transitionRate_langevin_eq`.
* `erratum_fem1_missing_grad`.
* `overdamped1D_bvp_and_reactiveCurrent_witness`.

## Source correspondence

* `main_arXiv.tex` (`arXiv:2305.17112v1`):
  * `\label{thm:T1}` (`main_arXiv.tex:687-707`): `theorem_3_1_bessel3D_witness`.
  * `\label{nu5}` (`main_arXiv.tex:521-525`): `transitionRate_langevin_eq`.
  * `\label{FEM1}` (`main_arXiv.tex:2226-2229`): `erratum_fem1_missing_grad`.
  * Section 2.1–2.2 (`main_arXiv.tex:370-520`): `overdamped1D_bvp_and_reactiveCurrent_witness`.

## Formalization Notes

* In `arXiv:2305.17112v1`, Appendix F (`main_arXiv.tex:2228`, Eq. `FEM1`), integration by parts
  writes `∫ e^{-β F} wᵀ M ∇q₀ = -∫ e^{-β F} wᵀ M ∇q₁` with bare `w` instead of `∇w`. In 1D on
  `(0, 1)` with `F = 0`, `M = 1`, `β = 1`, `q₀(x) = x (1 - x)`, `q₁(x) = x²`, and
  `w(x) = x (1 - x)`, the literal equation fails (`0 ≠ -1 / 6`), while the repaired weak form with
  `∇w` holds (`1 / 3 = 1 / 3`; `erratum_fem1_missing_grad`,
  `reversible_fem_decomposition_weak_form`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory PaperLib.Analysis.PDE ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Zero-Assumption 3D Bessel Realization of Theorem 3.1 -/

section Bessel3DWitness

/-- Three-dimensional Bessel radial process
`Y_t(ω) = √((x₀ + W⁰_{max t 0}(ω))² + (W¹_{max t 0}(ω))² + (W²_{max t 0}(ω))²) e₀` on
`MultiWienerSpace (Fin 3)`, clamped to `|x₀| e₀` for `t < 0`. -/
def bessel3DProcess (x₀ : ℝ) (t : ℝ) (ω : MultiWienerSpace (Fin 3)) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (Real.sqrt
    ((x₀ + multiWienerCoord 0 (Real.toNNReal t) ω) ^ 2 +
      (multiWienerCoord 1 (Real.toNNReal t) ω) ^ 2 +
      (multiWienerCoord 2 (Real.toNNReal t) ω) ^ 2))

theorem bessel3DProcess_def (x₀ : ℝ) :
    bessel3DProcess x₀ = fun t ω ↦
      EuclideanSpace.single 0 (Real.sqrt
        ((x₀ + multiWienerCoord 0 (Real.toNNReal t) ω) ^ 2 +
          (multiWienerCoord 1 (Real.toNNReal t) ω) ^ 2 +
          (multiWienerCoord 2 (Real.toNNReal t) ω) ^ 2)) := by
  ext t ω i; rw [bessel3DProcess]

@[simp, grind =]
theorem bessel3DProcess_apply (x₀ : ℝ) (t : ℝ) (ω : MultiWienerSpace (Fin 3)) :
    bessel3DProcess x₀ t ω =
      EuclideanSpace.single 0 (Real.sqrt
        ((x₀ + multiWienerCoord 0 (Real.toNNReal t) ω) ^ 2 +
          (multiWienerCoord 1 (Real.toNNReal t) ω) ^ 2 +
          (multiWienerCoord 2 (Real.toNNReal t) ω) ^ 2)) := by
  rw [bessel3DProcess]

private def bessel3DSqNorm (x₀ : ℝ) (r : ℝ≥0) (ω : MultiWienerSpace (Fin 3)) : ℝ :=
  (x₀ + multiWienerCoord 0 r ω) ^ 2 + (multiWienerCoord 1 r ω) ^ 2 + (multiWienerCoord 2 r ω) ^ 2

private lemma isExitDiffusion_mono_action {d d' : ℕ} {A Ω : Type*} [MeasurableSpace Ω]
    {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ}
    {f : EuclideanSpace ℝ (Fin d) → A → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {U U' : Set A} (hUU' : U ⊆ U')
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {P : Measure Ω} {x₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ → Ω → A} {τ : Ω → ℝ≥0∞}
    (h : IsExitDiffusion b Φ f g γ D U Q P x₀ X α τ) :
    IsExitDiffusion b Φ f g γ D U' Q P x₀ X α τ := by
  rw [isExitDiffusion_iff] at h ⊢
  exact ⟨h.1, h.2.1.mono fun ω hω s hs ↦ ⟨(hω s hs).1, hUU' (hω s hs).2⟩, h.2.2⟩

private lemma continuous_single0 :
    Continuous (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) := by
  have heq : (fun u : ℝ ↦ EuclideanSpace.single (0 : Fin 1) u) =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ∘ fun u : ℝ ↦ Pi.single (0 : Fin 1) u := by
    ext u i; fin_cases i; simp
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by
      fin_cases i
      have hfun : (fun u : ℝ ↦ Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 u 0) = id :=
        funext fun u ↦ by simp
      change Continuous (fun u : ℝ ↦ Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 u 0)
      rw [hfun]; exact continuous_id)

private lemma single0_proj0 (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (x 0) = x := by
  ext i; fin_cases i; simp

private lemma measurable_of_eq_on_ne_zero {β : Type*} [MeasurableSpace β]
    {f g : EuclideanSpace ℝ (Fin 1) → β} (hg : Measurable g)
    (heq : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≠ 0 → f x = g x) :
    Measurable f := by
  have hfun : f = fun x ↦ if x 0 = 0 then f 0 else g x := by
    ext x; by_cases hx : x 0 = 0
    · have hx0 : x = 0 := by ext i; fin_cases i; exact hx
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, hx0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, heq x hx]
  rw [hfun]
  exact Measurable.ite
    (measurableSet_eq_fun (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
      measurable_const) measurable_const hg

private lemma optimalControl_coord0_eq_of_ne {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) :
    optimalControl coord0Committor x = EuclideanSpace.single 0 (x 0)⁻¹ := by
  rw [optimalControl_apply, coord0Committor_def]
  exact gradient_single1D (Real.hasDerivAt_log hx)

private lemma homEllipticOp_inv_coord0 {y w : EuclideanSpace ℝ (Fin 1)} (hy : y 0 ≠ 0) :
    homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
        (diffTensor unitDiff1D z).toEuclideanLin v)
      (fun z _ ↦ unitDiff1D z) 0 w (fun z ↦ (coord0Committor z)⁻¹) y =
      -(w 0) * (y 0 ^ 2)⁻¹ + (y 0 ^ 3)⁻¹ := by
  have h1 : ∀ u : ℝ, u ≠ 0 → HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(u ^ 2)⁻¹) u :=
    fun u hu ↦ by simpa [neg_div, one_div] using hasDerivAt_inv hu
  have h2 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 * (y 0 ^ 3)⁻¹) (y 0) := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y 0) (y 0) := by
      simpa using hasDerivAt_pow 2 (y 0)
    have hinv := (hpow.inv (pow_ne_zero 2 hy)).fun_neg
    convert hinv using 1; field_simp [hy]
  have hev : ∀ᶠ u in 𝓝 (y 0), HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(u ^ 2)⁻¹) u :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hy) fun u hu ↦ h1 u hu
  have hgrad : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ (coord0Committor z)⁻¹) y =
      EuclideanSpace.single 0 (-(y 0 ^ 2)⁻¹) := by
    simp_rw [coord0Committor_apply]; exact gradient_single1D (h1 (y 0) hy)
  have hhess : hessianMatrix (fun z : EuclideanSpace ℝ (Fin 1) ↦ (coord0Committor z)⁻¹) y 0 0 =
      2 * (y 0 ^ 3)⁻¹ := by
    simp_rw [coord0Committor_apply]; exact hessianMatrix_single1D_zero hev h2
  have hone_lin : (diffTensor unitDiff1D y).toEuclideanLin w = w := by
    ext i; fin_cases i; simp [diffTensor_apply, unitDiff1D_apply, Matrix.toEuclideanLin]
  rw [homEllipticOp_apply, zero_add, hone_lin, hgrad, EuclideanSpace.inner_single_right]
  simp only [zero_mul, sub_zero, starRingEnd_apply, star_trivial]
  rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
  have hdt : (unitDiff1D y * (unitDiff1D y)ᵀ) 0 0 = 1 := by simp [unitDiff1D_apply]
  rw [hdt, one_mul, hhess]; ring

private lemma homEllipticOp_neg_log_coord0 {y w : EuclideanSpace ℝ (Fin 1)} (hy : y 0 ≠ 0) :
    homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
        (diffTensor unitDiff1D z).toEuclideanLin v)
      (fun z _ ↦ unitDiff1D z) 0 w (fun z ↦ -Real.log (coord0Committor z)) y =
      -(w 0) * (y 0)⁻¹ + (1 / 2 : ℝ) * (y 0 ^ 2)⁻¹ := by
  have h1 : ∀ u : ℝ, u ≠ 0 → HasDerivAt (fun t : ℝ ↦ -Real.log t) (-(u⁻¹)) u :=
    fun u hu ↦ (Real.hasDerivAt_log hu).fun_neg
  have h2 : HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) ((y 0 ^ 2)⁻¹) (y 0) := by
    convert (hasDerivAt_inv hy).fun_neg using 1; ring
  have hev : ∀ᶠ u in 𝓝 (y 0), HasDerivAt (fun t : ℝ ↦ -Real.log t) (-(u⁻¹)) u :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hy) fun u hu ↦ h1 u hu
  have hgrad : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (coord0Committor z)) y =
      EuclideanSpace.single 0 (-(y 0)⁻¹) := by
    simp_rw [coord0Committor_apply]; exact gradient_single1D (h1 (y 0) hy)
  have hhess : hessianMatrix (fun z : EuclideanSpace ℝ (Fin 1) ↦ -Real.log (coord0Committor z))
      y 0 0 = (y 0 ^ 2)⁻¹ := by
    simp_rw [coord0Committor_apply]; exact hessianMatrix_single1D_zero hev h2
  have hone_lin : (diffTensor unitDiff1D y).toEuclideanLin w = w := by
    ext i; fin_cases i; simp [diffTensor_apply, unitDiff1D_apply, Matrix.toEuclideanLin]
  rw [homEllipticOp_apply, zero_add, hone_lin, hgrad, EuclideanSpace.inner_single_right]
  simp only [zero_mul, sub_zero, starRingEnd_apply, star_trivial]
  rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
  have hdt : (unitDiff1D y * (unitDiff1D y)ᵀ) 0 0 = 1 := by simp [unitDiff1D_apply]
  rw [hdt, one_mul, hhess]; ring

private lemma measurable_homEllipticOp_unitDiff (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
    (g : ℝ → ℝ → ℝ) (hg : Measurable fun p : ℝ × ℝ ↦ g p.1 p.2)
    (heq : ∀ y w : EuclideanSpace ℝ (Fin 1), y 0 ≠ 0 →
      homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
          (diffTensor unitDiff1D z).toEuclideanLin v)
        (fun z _ ↦ unitDiff1D z) 0 w Q y = g (y 0) (w 0)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
          (diffTensor unitDiff1D z).toEuclideanLin v)
        (fun z _ ↦ unitDiff1D z) 0 p.2 Q p.1) := by
  have hp0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have h0_meas : Measurable fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
          (diffTensor unitDiff1D z).toEuclideanLin v)
        (fun z _ ↦ unitDiff1D z) 0 p.2 Q 0 := by
    have hrew : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
            (diffTensor unitDiff1D z).toEuclideanLin v)
          (fun z _ ↦ unitDiff1D z) 0 p.2 Q 0) =
        fun p ↦ ⟪p.2, gradient Q 0⟫_ℝ + (1 / 2 : ℝ) *
          Matrix.trace (unitDiff1D 0 * (unitDiff1D 0)ᵀ * hessianMatrix Q 0) := by
      ext ⟨_, w⟩
      rw [homEllipticOp_apply, zero_add]
      have hone : (diffTensor unitDiff1D 0).toEuclideanLin w = w := by
        ext i; fin_cases i; simp [diffTensor_apply, unitDiff1D_apply, Matrix.toEuclideanLin]
      rw [hone]; simp
    rw [hrew]; exact (continuous_snd.inner continuous_const).measurable.add measurable_const
  have hfun : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
          (diffTensor unitDiff1D z).toEuclideanLin v)
        (fun z _ ↦ unitDiff1D z) 0 p.2 Q p.1) =
      fun p ↦ if p.1 0 = 0 then
        homEllipticOp (fun z v ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
            (diffTensor unitDiff1D z).toEuclideanLin v)
          (fun z _ ↦ unitDiff1D z) 0 p.2 Q 0
      else g (p.1 0) (p.2 0) := by
    ext ⟨y, w⟩
    by_cases hy : y 0 = 0
    · have hy0 : y = 0 := by ext i; fin_cases i; exact hy
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, hy0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, heq y w hy]
  rw [hfun]
  exact Measurable.ite (measurableSet_eq_fun (hp0.comp measurable_fst) measurable_const)
    h0_meas (hg.comp ((hp0.comp measurable_fst).prodMk (hp0.comp measurable_snd)))

private lemma bessel3DSqNorm_ito (x₀ : ℝ) :
    IsMultiLocalItoProcess (bessel3DSqNorm x₀) (fun _ ↦ x₀ ^ 2) (fun _ _ ↦ 3)
      (fun k r ω ↦ 2 * if k = 0 then x₀ + multiWienerCoord 0 r ω else multiWienerCoord k r ω) := by
  have hX0 : IsMultiLocalItoProcess (fun r ω ↦ x₀ + multiWienerCoord (κ := Fin 3) 0 r ω)
      (fun _ ↦ x₀) (fun _ _ ↦ 0) (fun k _ _ ↦ if k = 0 then 1 else 0) := by
    have h := (IsMultiLocalItoProcess.const (κ := Fin 3) (ξ := fun _ ↦ x₀)
      stronglyMeasurable_const).add (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 3) 0)
    exact h.congr_ae h.isStronglyPredictable_X stronglyMeasurable_const
      (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ by simp) (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
      (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k <;> simp)
  have hX1 := IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 3) 1
  have hX2 := IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 3) 2
  have hsum := ((isMultiLocalItoProcess_sq hX0).add (isMultiLocalItoProcess_sq hX1)).add
    (isMultiLocalItoProcess_sq hX2)
  refine hsum.congr_ae hsum.isStronglyPredictable_X stronglyMeasurable_const
    (fun k ↦ by
      fin_cases k
      · exact hX0.isStronglyPredictable_X.const_mul 2
      · exact hX1.isStronglyPredictable_X.const_mul 2
      · exact hX2.isStronglyPredictable_X.const_mul 2)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply, mul_zero, zero_add, Fin.sum_univ_three]; norm_num)
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k <;> simp)

private lemma measurable_bessel3DProcess_uncurry (x₀ : ℝ) :
    Measurable (Function.uncurry (bessel3DProcess x₀)) := by
  have hcoord : ∀ k : Fin 3, Measurable (fun p : ℝ × MultiWienerSpace (Fin 3) ↦
      multiWienerCoord k (Real.toNNReal p.1) p.2) := fun k ↦ by
    have hm_nn : Measurable (Function.uncurry (multiWienerCoord (κ := Fin 3) k)) :=
      ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 3) k).isStronglyPredictable_X.mono
        (multiWienerFiltration (Fin 3)).predictable_le_prod).measurable
    exact hm_nn.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
      measurable_snd)
  have heq : Function.uncurry (bessel3DProcess x₀) = fun p : ℝ × MultiWienerSpace (Fin 3) ↦
      EuclideanSpace.single 0 (Real.sqrt
        ((x₀ + multiWienerCoord 0 (Real.toNNReal p.1) p.2) ^ 2 +
          (multiWienerCoord 1 (Real.toNNReal p.1) p.2) ^ 2 +
          (multiWienerCoord 2 (Real.toNNReal p.1) p.2) ^ 2)) := by
    ext ⟨t, ω⟩ i; simp [bessel3DProcess_apply]
  rw [heq]
  exact continuous_single0.measurable.comp (Real.continuous_sqrt.measurable.comp
    ((((measurable_const.add (hcoord 0)).pow_const 2).add
      ((hcoord 1).pow_const 2)).add ((hcoord 2).pow_const 2)))

private lemma deriv_inv_sqrt_on_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (-(1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * s⁻¹) s ∧
      HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * (Real.sqrt u)⁻¹ * u⁻¹)
        ((3 / 4 : ℝ) * (Real.sqrt s)⁻¹ * (s ^ 2)⁻¹) s := by
  have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (-(1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * s⁻¹) s := by
    have hd := (Real.hasDerivAt_sqrt hs.ne').inv hsq_ne
    convert hd using 1; field_simp [hsq_ne, hs.ne']; rw [Real.sq_sqrt hs.le]
  refine ⟨h1, ?_⟩
  have h2 := (h1.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_inv hs.ne')
  convert h2 using 1; field_simp [hsq_ne, hs.ne']; norm_num

private lemma contDiffOn_inv_sqrt_Ioi {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ 2 (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (Ioi c) :=
  (ContDiffOn.rpow_const_of_ne (p := -(1 / 2 : ℝ)) contDiffOn_id
    (fun _ hu ↦ (lt_trans hc hu).ne')).congr
    fun _ hu ↦ by simp only [id_eq]; rw [Real.rpow_neg (lt_trans hc hu).le, Real.sqrt_eq_rpow]

private lemma contDiffOn_neg_half_log_Ioi {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ 2 (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u) (Ioi c) :=
  contDiffOn_const.mul (ContDiffOn.log contDiffOn_id fun _ hu ↦ (lt_trans hc hu).ne')

private lemma deriv_neg_half_log_on_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u) (-(1 / 2 : ℝ) * s⁻¹) s ∧
      HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * u⁻¹) ((1 / 2 : ℝ) * (s ^ 2)⁻¹) s := by
  refine ⟨(Real.hasDerivAt_log hs.ne').const_mul (-(1 / 2 : ℝ)), ?_⟩
  convert (hasDerivAt_inv hs.ne').const_mul (-(1 / 2 : ℝ)) using 1; ring

private lemma measurableSet_exit_coord0_eq {Ω : Type*} [MeasurableSpace Ω]
    {D₀ : Set (EuclideanSpace ℝ (Fin 1))} {Y : ℝ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hY : Measurable (Function.uncurry Y)) (hτ : Measurable (firstExitTime D₀ Y)) (c : ℝ) :
    MeasurableSet {ω | coord0Committor (Y (firstExitTime D₀ Y ω).toReal ω) = c} := by
  have hq : Measurable coord0Committor := by
    rw [coord0Committor_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  exact measurableSet_eq_fun
    (hq.comp (hY.comp ((ENNReal.measurable_toReal.comp hτ).prodMk measurable_id)))
    measurable_const

private lemma bessel3D_level_properties {x₀ δ₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < 1)
    (hδ_pos : 0 < δ₀) (hδ_lt_x₀ : δ₀ < x₀) :
    let D₀ : Set (EuclideanSpace ℝ (Fin 1)) := {x ∈ unitIntervalDomain | δ₀ < coord0Committor x}
    let Y := bessel3DProcess x₀
    let P := multiWienerMeasure (Fin 3)
    (∀ᵐ ω ∂P, firstExitTime D₀ Y ω ≠ ⊤) ∧
    MeasurableSet {ω | coord0Committor (Y (firstExitTime D₀ Y ω).toReal ω) = δ₀} ∧
    IsExitDiffusion
      (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) + (diffTensor unitDiff1D y).toEuclideanLin w)
      (fun y _ ↦ unitDiff1D y) (fun _ _ ↦ (0 : ℝ)) (fun y ↦ (coord0Committor y)⁻¹) 0
      D₀ Set.univ (fun y ↦ (coord0Committor y)⁻¹) P (EuclideanSpace.single 0 x₀) Y
      (fun s ω ↦ optimalControl coord0Committor (Y s ω)) (firstExitTime D₀ Y) ∧
    IsExitDiffusion
      (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) + (diffTensor unitDiff1D y).toEuclideanLin w)
      (fun y _ ↦ unitDiff1D y) (controlRunningCost unitDiff1D)
      (fun y ↦ -Real.log (coord0Committor y)) 0
      D₀ Set.univ (fun y ↦ -Real.log (coord0Committor y)) P (EuclideanSpace.single 0 x₀) Y
      (fun s ω ↦ optimalControl coord0Committor (Y s ω)) (firstExitTime D₀ Y) := by
  intro D₀ Y P
  let ℱ := multiWienerFiltration (Fin 3)
  let S := bessel3DSqNorm x₀
  have hδ_lt : δ₀ < 1 := hδ_lt_x₀.trans hx₀_lt
  have hS_nn : ∀ r ω, 0 ≤ S r ω := fun r ω ↦ by dsimp [S, bessel3DSqNorm]; positivity
  have hS0 : ∀ ω, S 0 ω = x₀ ^ 2 := fun ω ↦ by
    simp [S, bessel3DSqNorm, multiWienerCoord_zero (κ := Fin 3)]
  have hS_cont : ∀ ω, Continuous fun r : ℝ≥0 ↦ S r ω := fun ω ↦
    (((continuous_const.add (continuous_multiWienerCoord 0 ω)).pow 2).add
      ((continuous_multiWienerCoord 1 ω).pow 2)).add
      ((continuous_multiWienerCoord 2 ω).pow 2)
  have hS_adp : Adapted ℱ S := fun r ↦
    (((measurable_const.add (adapted_multiWienerCoord 0 r)).pow_const 2).add
      ((adapted_multiWienerCoord 1 r).pow_const 2)).add
      ((adapted_multiWienerCoord 2 r).pow_const 2)
  have hS_ito := bessel3DSqNorm_ito x₀
  have hY_eq_S : ∀ (r : ℝ≥0) ω, Y (r : ℝ) ω = EuclideanSpace.single 0 (Real.sqrt (S r ω)) :=
    fun r ω ↦ by simp [Y, S, bessel3DSqNorm, bessel3DProcess_apply]
  have hY0_all : ∀ ω, Y 0 ω = EuclideanSpace.single 0 x₀ := fun ω ↦ by
    have h := hY_eq_S 0 ω; rwa [NNReal.coe_zero, hS0 ω, Real.sqrt_sq hx₀_pos.le] at h
  have hY_neg : ∀ ω, ∀ t < 0, Y t ω = Y 0 ω := fun ω t ht ↦ by
    simp [Y, bessel3DProcess_apply, Real.toNNReal_of_nonpos ht.le]
  have hY_cont_nn : ∀ ω, Continuous fun r : ℝ≥0 ↦ Y (r : ℝ) ω := fun ω ↦ by
    have heq : (fun r : ℝ≥0 ↦ Y (r : ℝ) ω) =
        fun r : ℝ≥0 ↦ EuclideanSpace.single 0 (Real.sqrt (S r ω)) := funext fun r ↦ hY_eq_S r ω
    rw [heq]; exact continuous_single0.comp (hS_cont ω).sqrt
  have hY_adp : Adapted ℱ (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω) := fun r ↦ by
    have heq : (fun ω ↦ Y (r : ℝ) ω) =
        fun ω ↦ EuclideanSpace.single 0 (Real.sqrt (S r ω)) := funext fun ω ↦ hY_eq_S r ω
    change Measurable[ℱ r] (fun ω ↦ Y (r : ℝ) ω)
    rw [heq]
    exact continuous_single0.measurable.comp (Real.continuous_sqrt.measurable.comp (hS_adp r))
  have hq_cont : Continuous coord0Committor := by
    rw [coord0Committor_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hD0_iff : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ D₀ ↔ δ₀ < x 0 ∧ x 0 < 1 := fun x ↦ by
    simp only [D₀, mem_unitIntervalDomain_iff, coord0Committor_apply]
    exact ⟨fun ⟨⟨_, h1⟩, hd⟩ ↦ ⟨hd, h1⟩, fun ⟨hd, h1⟩ ↦ ⟨⟨hδ_pos.trans hd, h1⟩, hd⟩⟩
  have hD0_open : IsOpen D₀ := by
    have hD_open : IsOpen unitIntervalDomain := by
      rw [unitIntervalDomain_def]
      exact (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
    exact hD_open.inter (isOpen_lt continuous_const hq_cont)
  have hx₀_D0 : EuclideanSpace.single (0 : Fin 1) x₀ ∈ D₀ := by
    rw [hD0_iff]; simp [hδ_lt_x₀, hx₀_lt]
  have hcl_D0 : closure D₀ = {x : EuclideanSpace ℝ (Fin 1) | δ₀ ≤ x 0 ∧ x 0 ≤ 1} := by
    refine subset_antisymm ?_ ?_
    · exact closure_minimal (fun x hx ↦ by rw [hD0_iff] at hx; exact ⟨hx.1.le, hx.2.le⟩)
        ((isClosed_le continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const))
    · intro x hx
      have hmem_cl : x 0 ∈ closure (Ioo δ₀ 1) := by rw [closure_Ioo hδ_lt.ne]; exact hx
      have himg := image_closure_subset_closure_image continuous_single0
        ⟨x 0, hmem_cl, single0_proj0 x⟩
      refine closure_mono (fun y hy ↦ ?_) himg
      rcases hy with ⟨u, hu, rfl⟩; rw [hD0_iff]; simpa using hu
  obtain ⟨hτW_st, hτ_meas⟩ := measurable_firstExitTime_of_adapted hD0_open hY_adp hY_cont_nn
  let τW := hittingAfter (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω) D₀ᶜ 0
  have hhit_eq : τW = hittingAfter S (Ioo (δ₀ ^ 2) 1)ᶜ 0 := by
    classical
    funext ω
    have hmem : ∀ r : ℝ≥0, Y (r : ℝ) ω ∈ D₀ᶜ ↔ S r ω ∈ (Ioo (δ₀ ^ 2) 1)ᶜ := fun r ↦ by
      simp only [mem_compl_iff, hD0_iff, hY_eq_S, PiLp.single_apply, ite_true, mem_Ioo]
      rw [Real.lt_sqrt hδ_pos.le, Real.sqrt_lt' zero_lt_one, one_pow]
    have h1 : (∃ j : ℝ≥0, 0 ≤ j ∧ Y (j : ℝ) ω ∈ D₀ᶜ) ↔
        ∃ j : ℝ≥0, 0 ≤ j ∧ S j ω ∈ (Ioo (δ₀ ^ 2) 1)ᶜ :=
      exists_congr fun j ↦ and_congr_right fun _ ↦ hmem j
    have h2 : {j : ℝ≥0 | 0 ≤ j ∧ Y (j : ℝ) ω ∈ D₀ᶜ} =
        {j : ℝ≥0 | 0 ≤ j ∧ S j ω ∈ (Ioo (δ₀ ^ 2) 1)ᶜ} := by ext j; simp [hmem]
    dsimp only [τW]; rw [hittingAfter_def, hittingAfter_def]; dsimp only; rw [h2]
    by_cases hex : ∃ j : ℝ≥0, 0 ≤ j ∧ S j ω ∈ (Ioo (δ₀ ^ 2) 1)ᶜ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h1.mpr hex) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hex h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (h1.mp h) hex,
        ite_eq_right_iff.mpr fun h ↦ absurd h hex]
  have hS_Icc : ∀ r : ℝ≥0, ∀ ω, (r : WithTop ℝ≥0) ≤ τW ω → S r ω ∈ Icc (δ₀ ^ 2) 1 := by
    intro r ω hr; rw [hhit_eq] at hr
    refine mem_Icc_of_le_hittingAfter_Ioo (hS_cont ω) ?_ hr
    rw [hS0]
    exact ⟨pow_lt_pow_left₀ hδ_lt_x₀ hδ_pos.le two_ne_zero, by nlinarith [hx₀_pos, hx₀_lt]⟩
  have hY_cl : ∀ r : ℝ≥0, ∀ ω, (r : WithTop ℝ≥0) ≤ τW ω → Y (r : ℝ) ω ∈ closure D₀ := by
    intro r ω hr; have hs := hS_Icc r ω hr
    rw [hcl_D0, hY_eq_S]; simp only [mem_ofPred_eq, PiLp.single_apply, ite_true]
    exact ⟨by rw [Real.le_sqrt hδ_pos.le (hS_nn r ω)]; exact hs.1,
      by rw [Real.sqrt_le_one]; exact hs.2⟩
  obtain ⟨hτ_fin, hτ_int⟩ := ae_stoppingTime_ne_top_and_integrable_toReal hS_ito hτW_st
    (firstExitTime_eq_hittingAfter_toENNReal Y) (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) ≤ 3) (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by norm_num)
    (fun r ω ↦ by
      by_cases hle : (r : WithTop ℝ≥0) ≤ τW ω
      · rw [stoppedProcess_eq_of_le hle, abs_of_nonneg (hS_nn r ω)]
        exact (hS_Icc r ω hle).2.trans (by norm_num)
      · rw [stoppedProcess_eq_of_ge (le_of_not_ge hle), abs_of_nonneg (hS_nn _ ω)]
        have hs := hS_Icc (τW ω).untopA ω (by
          cases htw : τW ω with
          | top => exact absurd (htw ▸ le_top) hle
          | coe u => exact le_rfl)
        exact hs.2.trans (by norm_num))
  have hY_joint : Measurable (Function.uncurry Y) := measurable_bessel3DProcess_uncurry x₀
  have hopt_meas : Measurable (optimalControl coord0Committor) :=
    measurable_of_eq_on_ne_zero
      (continuous_single0.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.inv)
      fun x hx ↦ optimalControl_coord0_eq_of_ne hx
  have hα_joint : Measurable (Function.uncurry fun s ω ↦ optimalControl coord0Committor (Y s ω)) :=
    hopt_meas.comp hY_joint
  have hE_m : MeasurableSet {ω | coord0Committor (Y (firstExitTime D₀ Y ω).toReal ω) = δ₀} :=
    measurableSet_exit_coord0_eq hY_joint hτ_meas δ₀
  let U₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 δ₀⁻¹
  have hα_U0 : ∀ s : ℝ, ∀ ω, Y s ω ∈ closure D₀ →
      optimalControl coord0Committor (Y s ω) ∈ U₀ := by
    intro s ω hy; rw [hcl_D0] at hy
    have hy_pos : 0 < Y s ω 0 := lt_of_lt_of_le hδ_pos hy.1
    rw [optimalControl_coord0_eq_of_ne hy_pos.ne', Metric.mem_closedBall, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [PiLp.single_apply, ite_true, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_of_pos (inv_pos.mpr hy_pos)]
    exact inv_anti₀ hδ_pos hy.1
  have hS_open : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ τW ω → S r ω ∈ Ioi (δ₀ ^ 2 / 2) :=
    Filter.Eventually.of_forall fun ω r hr ↦ mem_Ioi.mpr (by
      have hpos : 0 < δ₀ ^ 2 := sq_pos_of_pos hδ_pos; linarith [(hS_Icc r ω hr).1])
  have hhalf_pos : 0 < δ₀ ^ 2 / 2 := by positivity
  have hsum_sq : ∀ r ω,
      ∑ k : Fin 3, (2 * if k = 0 then x₀ + multiWienerCoord 0 r ω else
          multiWienerCoord k r ω) ^ 2 = 4 * S r ω := fun r ω ↦ by
    rw [Fin.sum_univ_three]; dsimp [S, bessel3DSqNorm]; ring
  have ha_bd_U0 : ∀ a ∈ U₀, |a 0| ≤ δ₀⁻¹ := fun a ha ↦ by
    have h1 := Metric.mem_closedBall.mp ha; rw [dist_zero_right] at h1
    have h2 : |a 0| = ‖a‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    linarith
  -- Admissibility for `Q(y) = (q y)⁻¹`
  have hadm_inv_U0 : IsExitDiffusion
      (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) + (diffTensor unitDiff1D y).toEuclideanLin w)
      (fun y _ ↦ unitDiff1D y) (fun _ _ ↦ (0 : ℝ)) (fun y ↦ (coord0Committor y)⁻¹) 0
      D₀ U₀ (fun y ↦ (coord0Committor y)⁻¹) P (EuclideanSpace.single 0 x₀) Y
      (fun s ω ↦ optimalControl coord0Committor (Y s ω)) (firstExitTime D₀ Y) := by
    have hf_ito := hS_ito.stoppedProcess_comp_contDiffOn hτW_st isOpen_Ioi
      (contDiffOn_inv_sqrt_Ioi hhalf_pos) Real.continuous_sqrt.measurable.inv hS_open
    have hX_eq : MeasureTheory.stoppedProcess
        (fun (r : ℝ≥0) ω ↦ (coord0Committor (Y (r : ℝ) ω))⁻¹) τW =
        MeasureTheory.stoppedProcess (fun (t : ℝ≥0) ω ↦ (Real.sqrt (S t ω))⁻¹) τW := by
      ext r ω
      by_cases hle : (r : WithTop ℝ≥0) ≤ τW ω
      · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle, hY_eq_S]; simp
      · rw [stoppedProcess_eq_of_ge (le_of_not_ge hle),
          stoppedProcess_eq_of_ge (le_of_not_ge hle), hY_eq_S]; simp
    have hQ_ito : IsMultiLocalItoProcess
        (MeasureTheory.stoppedProcess (fun (r : ℝ≥0) ω ↦ (coord0Committor (Y (r : ℝ) ω))⁻¹) τW)
        (fun _ ↦ (coord0Committor (EuclideanSpace.single 0 x₀))⁻¹)
        (fun r ω ↦ if (r : WithTop ℝ≥0) ≤ τW ω then
          homEllipticOp (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
              (diffTensor unitDiff1D y).toEuclideanLin w)
            (fun y _ ↦ unitDiff1D y) 0 (optimalControl coord0Committor (Y (r : ℝ) ω))
            (fun y ↦ (coord0Committor y)⁻¹) (Y (r : ℝ) ω) else 0)
        (fun k r ω ↦ if (r : WithTop ℝ≥0) ≤ τW ω then
          deriv (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (S r ω) *
            (2 * if k = 0 then x₀ + multiWienerCoord 0 r ω else multiWienerCoord k r ω)
          else 0) := by
      refine hf_ito.congr_ae (hX_eq ▸ hf_ito.isStronglyPredictable_X)
        (by
          have hzero : (fun (r : ℝ≥0) (ω : MultiWienerSpace (Fin 3)) ↦
              if (r : WithTop ℝ≥0) ≤ τW ω then
                homEllipticOp (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
                    (diffTensor unitDiff1D y).toEuclideanLin w)
                  (fun y _ ↦ unitDiff1D y) 0 (optimalControl coord0Committor (Y (r : ℝ) ω))
                  (fun y ↦ (coord0Committor y)⁻¹) (Y (r : ℝ) ω) else 0) = fun _ _ ↦ 0 := by
            ext r ω; split_ifs with hle
            · have hy := hY_cl r ω hle; rw [hcl_D0] at hy
              have hy_pos : 0 < Y (r : ℝ) ω 0 := lt_of_lt_of_le hδ_pos hy.1
              rw [homEllipticOp_inv_coord0 hy_pos.ne', optimalControl_coord0_eq_of_ne hy_pos.ne']
              simp only [PiLp.single_apply, ite_true]; field_simp [hy_pos.ne']; ring
            · rfl
          rw [hzero]; exact stronglyMeasurable_const)
        (fun k ↦ (hf_ito.locallyBrownianIntegrable_diff k).isStronglyPredictable)
        (.of_forall fun ω r ↦ (congrFun (congrFun hX_eq r) ω).symm)
        (.of_forall fun _ ↦ by simp [Real.sqrt_sq hx₀_pos.le])
        (fun _ ↦ .of_forall fun ω ↦ .of_forall fun r ↦ by
          split_ifs with hle
          · have hs_pos : 0 < S r ω := lt_of_lt_of_le (sq_pos_of_pos hδ_pos) (hS_Icc r ω hle).1
            have hd := deriv_inv_sqrt_on_pos hs_pos
            have hd2 : deriv (deriv (fun u : ℝ ↦ (Real.sqrt u)⁻¹)) (S r ω) =
                (3 / 4 : ℝ) * (Real.sqrt (S r ω))⁻¹ * (S r ω ^ 2)⁻¹ := by
              have hev : deriv (fun u : ℝ ↦ (Real.sqrt u)⁻¹) =ᶠ[𝓝 (S r ω)]
                  fun u ↦ -(1 / 2 : ℝ) * (Real.sqrt u)⁻¹ * u⁻¹ :=
                Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs_pos) fun u hu ↦
                  (deriv_inv_sqrt_on_pos hu).1.deriv
              rw [hev.deriv_eq, hd.2.deriv]
            have hy := hY_cl r ω hle; rw [hcl_D0] at hy
            have hy_pos : 0 < Y (r : ℝ) ω 0 := lt_of_lt_of_le hδ_pos hy.1
            rw [hd.1.deriv, hd2, hsum_sq, homEllipticOp_inv_coord0 hy_pos.ne',
              optimalControl_coord0_eq_of_ne hy_pos.ne']
            simp only [PiLp.single_apply, ite_true]
            field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne', hy_pos.ne']; ring
          · rfl)
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
    have hL_meas := measurable_homEllipticOp_unitDiff (fun y ↦ (coord0Committor y)⁻¹)
      (fun u v ↦ -v * (u ^ 2)⁻¹ + (u ^ 3)⁻¹)
      ((measurable_snd.neg.mul (measurable_fst.pow_const 2).inv).add
        (measurable_fst.pow_const 3).inv)
      fun _ _ hy ↦ homEllipticOp_inv_coord0 hy
    refine isExitDiffusion_zeroDiscount_of_stoppedMultiIto hD0_open hx₀_D0 hY0_all hY_neg
      hY_cont_nn hY_joint hα_joint hα_U0 (fun _ _ ↦ rfl) hq_cont.measurable.inv
      hq_cont.measurable.inv measurable_const hL_meas
      (inv_nonneg.mpr hδ_pos.le) le_rfl (by positivity : (0 : ℝ) ≤ 2 * δ₀⁻¹ ^ 3)
      (fun y hy ↦ by
        rw [hcl_D0] at hy
        rw [coord0Committor_apply, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hδ_pos hy.1))]
        exact inv_anti₀ hδ_pos hy.1)
      (fun _ _ _ _ ↦ by simp)
      (fun y hy a ha ↦ by
        rw [hcl_D0] at hy
        have hy_pos : 0 < y 0 := lt_of_lt_of_le hδ_pos hy.1
        have ha_bd := ha_bd_U0 a ha
        have hinv1 : (y 0)⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ_pos hy.1
        rw [homEllipticOp_inv_coord0 hy_pos.ne']
        calc |-(a 0) * (y 0 ^ 2)⁻¹ + (y 0 ^ 3)⁻¹|
            ≤ |-(a 0) * (y 0 ^ 2)⁻¹| + |(y 0 ^ 3)⁻¹| := abs_add_le _ _
          _ = |a 0| * (y 0)⁻¹ ^ 2 + (y 0)⁻¹ ^ 3 := by
              rw [abs_mul, abs_neg, inv_pow, inv_pow,
                abs_of_pos (inv_pos.mpr (pow_pos hy_pos 2)),
                abs_of_pos (inv_pos.mpr (pow_pos hy_pos 3))]
          _ ≤ δ₀⁻¹ * δ₀⁻¹ ^ 2 + δ₀⁻¹ ^ 3 := by gcongr
          _ = 2 * δ₀⁻¹ ^ 3 := by ring)
      (firstExitTime_eq_hittingAfter_toENNReal Y) hτ_meas hτ_fin hτ_int hY_cl hQ_ito
  -- Admissibility for `Q(y) = -Real.log (q y)`
  have hadm_log_U0 : IsExitDiffusion
      (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) + (diffTensor unitDiff1D y).toEuclideanLin w)
      (fun y _ ↦ unitDiff1D y) (controlRunningCost unitDiff1D)
      (fun y ↦ -Real.log (coord0Committor y)) 0
      D₀ U₀ (fun y ↦ -Real.log (coord0Committor y)) P (EuclideanSpace.single 0 x₀) Y
      (fun s ω ↦ optimalControl coord0Committor (Y s ω)) (firstExitTime D₀ Y) := by
    have hf_ito := hS_ito.stoppedProcess_comp_contDiffOn hτW_st isOpen_Ioi
      (contDiffOn_neg_half_log_Ioi hhalf_pos) (measurable_const.mul Real.measurable_log) hS_open
    have hX_eq : MeasureTheory.stoppedProcess
        (fun (r : ℝ≥0) ω ↦ -Real.log (coord0Committor (Y (r : ℝ) ω))) τW =
        MeasureTheory.stoppedProcess (fun (t : ℝ≥0) ω ↦ -(1 / 2 : ℝ) * Real.log (S t ω)) τW := by
      ext r ω
      by_cases hle : (r : WithTop ℝ≥0) ≤ τW ω
      · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle, hY_eq_S]
        simp only [coord0Committor_apply, PiLp.single_apply, ite_true,
          Real.log_sqrt (hS_nn r ω)]; ring
      · rw [stoppedProcess_eq_of_ge (le_of_not_ge hle),
          stoppedProcess_eq_of_ge (le_of_not_ge hle), hY_eq_S]
        simp only [coord0Committor_apply, PiLp.single_apply, ite_true,
          Real.log_sqrt (hS_nn _ ω)]; ring
    have hQ_ito : IsMultiLocalItoProcess
        (MeasureTheory.stoppedProcess
          (fun (r : ℝ≥0) ω ↦ -Real.log (coord0Committor (Y (r : ℝ) ω))) τW)
        (fun _ ↦ -Real.log (coord0Committor (EuclideanSpace.single 0 x₀)))
        (fun r ω ↦ if (r : WithTop ℝ≥0) ≤ τW ω then
          homEllipticOp (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
              (diffTensor unitDiff1D y).toEuclideanLin w)
            (fun y _ ↦ unitDiff1D y) 0 (optimalControl coord0Committor (Y (r : ℝ) ω))
            (fun y ↦ -Real.log (coord0Committor y)) (Y (r : ℝ) ω) else 0)
        (fun k r ω ↦ if (r : WithTop ℝ≥0) ≤ τW ω then
          deriv (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u) (S r ω) *
            (2 * if k = 0 then x₀ + multiWienerCoord 0 r ω else multiWienerCoord k r ω)
          else 0) := by
      refine hf_ito.congr_ae (hX_eq ▸ hf_ito.isStronglyPredictable_X)
        (by
          have hpred : IsStronglyPredictable ℱ (fun (r : ℝ≥0) (ω : MultiWienerSpace (Fin 3)) ↦
              -(1 / 2 : ℝ) * (S r ω)⁻¹) :=
            (hS_ito.isStronglyPredictable_X.measurable.inv.const_mul
              (-(1 / 2 : ℝ))).stronglyMeasurable
          have heq : (fun (r : ℝ≥0) (ω : MultiWienerSpace (Fin 3)) ↦
              if (r : WithTop ℝ≥0) ≤ τW ω then
                homEllipticOp (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
                    (diffTensor unitDiff1D y).toEuclideanLin w)
                  (fun y _ ↦ unitDiff1D y) 0 (optimalControl coord0Committor (Y (r : ℝ) ω))
                  (fun y ↦ -Real.log (coord0Committor y)) (Y (r : ℝ) ω) else 0) =
              fun (r : ℝ≥0) (ω : MultiWienerSpace (Fin 3)) ↦
                if (r : WithTop ℝ≥0) ≤ τW ω then -(1 / 2 : ℝ) * (S r ω)⁻¹ else 0 := by
            ext r ω; split_ifs with hle
            · have hs_pos : 0 < S r ω := lt_of_lt_of_le (sq_pos_of_pos hδ_pos) (hS_Icc r ω hle).1
              have hy := hY_cl r ω hle; rw [hcl_D0] at hy
              have hy_pos : 0 < Y (r : ℝ) ω 0 := lt_of_lt_of_le hδ_pos hy.1
              rw [homEllipticOp_neg_log_coord0 hy_pos.ne',
                optimalControl_coord0_eq_of_ne hy_pos.ne']
              simp only [PiLp.single_apply, ite_true, hY_eq_S, Real.sq_sqrt hs_pos.le]
              have hsq : Real.sqrt (S r ω) * Real.sqrt (S r ω) = S r ω :=
                Real.mul_self_sqrt hs_pos.le
              field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']; linarith [hsq]
            · rfl
          rw [heq]; exact hpred.ite_le hτW_st)
        (fun k ↦ (hf_ito.locallyBrownianIntegrable_diff k).isStronglyPredictable)
        (.of_forall fun ω r ↦ (congrFun (congrFun hX_eq r) ω).symm)
        (.of_forall fun _ ↦ by
          simp only [coord0Committor_apply, PiLp.single_apply, ite_true,
            Real.log_pow, Nat.cast_ofNat]; ring)
        (fun _ ↦ .of_forall fun ω ↦ .of_forall fun r ↦ by
          split_ifs with hle
          · have hs_pos : 0 < S r ω := lt_of_lt_of_le (sq_pos_of_pos hδ_pos) (hS_Icc r ω hle).1
            have hd := deriv_neg_half_log_on_pos hs_pos
            have hd2 : deriv (deriv (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u)) (S r ω) =
                (1 / 2 : ℝ) * (S r ω ^ 2)⁻¹ := by
              have hev : deriv (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.log u) =ᶠ[𝓝 (S r ω)]
                  fun u ↦ -(1 / 2 : ℝ) * u⁻¹ :=
                Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs_pos) fun u hu ↦
                  (deriv_neg_half_log_on_pos hu).1.deriv
              rw [hev.deriv_eq, hd.2.deriv]
            have hy := hY_cl r ω hle; rw [hcl_D0] at hy
            have hy_pos : 0 < Y (r : ℝ) ω 0 := lt_of_lt_of_le hδ_pos hy.1
            rw [hd.1.deriv, hd2, hsum_sq, homEllipticOp_neg_log_coord0 hy_pos.ne',
              optimalControl_coord0_eq_of_ne hy_pos.ne']
            simp only [PiLp.single_apply, ite_true, hY_eq_S, Real.sq_sqrt hs_pos.le]
            have hsq : Real.sqrt (S r ω) * Real.sqrt (S r ω) = S r ω :=
              Real.mul_self_sqrt hs_pos.le
            field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']; linarith [hsq]
          · rfl)
        (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
    have hf_meas : Measurable (Function.uncurry (controlRunningCost unitDiff1D)) := by
      have heq : Function.uncurry (controlRunningCost unitDiff1D) =
          fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by
        ext ⟨y, v⟩
        rw [Function.uncurry_apply_pair, controlRunningCost_apply]
        have hone : (unitDiff1D y)ᵀ.toEuclideanLin v = v := by
          ext i; fin_cases i; simp [unitDiff1D_apply, Matrix.toEuclideanLin]
        rw [hone]
      rw [heq]; exact measurable_const.mul ((measurable_norm.comp measurable_snd).pow_const 2)
    have hL_meas := measurable_homEllipticOp_unitDiff (fun y ↦ -Real.log (coord0Committor y))
      (fun u v ↦ -v * u⁻¹ + (1 / 2 : ℝ) * (u ^ 2)⁻¹)
      ((measurable_snd.neg.mul measurable_fst.inv).add
        (measurable_const.mul (measurable_fst.pow_const 2).inv))
      fun _ _ hy ↦ homEllipticOp_neg_log_coord0 hy
    have hB_log : 0 ≤ -Real.log δ₀ := neg_nonneg.mpr (Real.log_nonpos hδ_pos.le hδ_lt.le)
    refine isExitDiffusion_zeroDiscount_of_stoppedMultiIto hD0_open hx₀_D0 hY0_all hY_neg
      hY_cont_nn hY_joint hα_joint hα_U0 (fun _ _ ↦ rfl)
      (Real.measurable_log.comp hq_cont.measurable).neg
      (Real.measurable_log.comp hq_cont.measurable).neg hf_meas hL_meas
      hB_log (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * δ₀⁻¹ ^ 2)
      (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * δ₀⁻¹ ^ 2)
      (fun y hy ↦ by
        rw [hcl_D0] at hy
        have hy_pos : 0 < y 0 := lt_of_lt_of_le hδ_pos hy.1
        rw [coord0Committor_apply, abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hy_pos.le hy.2))]
        exact neg_le_neg (Real.log_le_log hδ_pos hy.1))
      (fun y _ a ha ↦ by
        rw [controlRunningCost_apply]
        have hone : (unitDiff1D y)ᵀ.toEuclideanLin a = a := by
          ext i; fin_cases i; simp [unitDiff1D_apply, Matrix.toEuclideanLin]
        rw [hone, abs_of_nonneg (by positivity)]
        have h1 : ‖a‖ ≤ δ₀⁻¹ := by simpa [U₀] using ha
        gcongr)
      (fun y hy a ha ↦ by
        rw [hcl_D0] at hy
        have hy_pos : 0 < y 0 := lt_of_lt_of_le hδ_pos hy.1
        have ha_bd := ha_bd_U0 a ha
        have hinv1 : (y 0)⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ_pos hy.1
        rw [homEllipticOp_neg_log_coord0 hy_pos.ne']
        calc |-(a 0) * (y 0)⁻¹ + (1 / 2 : ℝ) * (y 0 ^ 2)⁻¹|
            ≤ |-(a 0) * (y 0)⁻¹| + |(1 / 2 : ℝ) * (y 0 ^ 2)⁻¹| := abs_add_le _ _
          _ = |a 0| * (y 0)⁻¹ + (1 / 2 : ℝ) * (y 0)⁻¹ ^ 2 := by
              rw [abs_mul, abs_neg, abs_mul, inv_pow,
                abs_of_pos (inv_pos.mpr hy_pos), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                abs_of_pos (inv_pos.mpr (pow_pos hy_pos 2))]
          _ ≤ δ₀⁻¹ * δ₀⁻¹ + (1 / 2 : ℝ) * δ₀⁻¹ ^ 2 := by gcongr
          _ = (3 / 2 : ℝ) * δ₀⁻¹ ^ 2 := by ring)
      (firstExitTime_eq_hittingAfter_toENNReal Y) hτ_meas hτ_fin hτ_int hY_cl hQ_ito
  exact ⟨hτ_fin, hE_m, isExitDiffusion_mono_action (subset_univ _) hadm_inv_U0,
    isExitDiffusion_mono_action (subset_univ _) hadm_log_U0⟩

/-- **Zero-assumption 3D Bessel realization of Theorem 3.1**: on canonical product Wiener space
`MultiWienerSpace (Fin 3)`, the three-dimensional Bessel radial process `bessel3DProcess x₀`
unconditionally realizes all three parts of `theorem_3_1_optimalControl` on `unitIntervalDomain`
with `b = 0`, `σ = 1`, `q(x) = x₀`, and minimum cost `ENNReal.ofReal (-Real.log x₀)`. -/
theorem theorem_3_1_bessel3D_witness {x₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < 1) :
    sInf {J : ℝ≥0∞ |
        (∃ (Y' v' : ℝ → MultiWienerSpace (Fin 3) → EuclideanSpace ℝ (Fin 1))
          (τ' : MultiWienerSpace (Fin 3) → ℝ≥0∞),
          (∀ᶠ N : ℝ in atTop,
            IsExitDiffusion
              (fun y w ↦ (0 : EuclideanSpace ℝ (Fin 1)) +
                (diffTensor unitDiff1D y).toEuclideanLin w)
              (fun y _ ↦ unitDiff1D y)
              (controlRunningCost unitDiff1D) (regExitCost leftHalfLineSet N) 0
              unitIntervalDomain Set.univ
              (fun y ↦ -Real.log (regCommittor coord0Committor N y))
              (multiWienerMeasure (Fin 3)) (EuclideanSpace.single 0 x₀) Y' v' τ') ∧
          J = expectedCostENN (multiWienerMeasure (Fin 3)) unitDiff1D leftHalfLineSet Y' v' τ') ∨
        J = expectedCostENN (multiWienerMeasure (Fin 3)) unitDiff1D leftHalfLineSet
          (bessel3DProcess x₀)
          (fun s ω ↦ optimalControl coord0Committor (bessel3DProcess x₀ s ω))
          (firstExitTime unitIntervalDomain (bessel3DProcess x₀))} =
      ENNReal.ofReal (-Real.log x₀) ∧
    expectedCostENN (multiWienerMeasure (Fin 3)) unitDiff1D leftHalfLineSet
      (bessel3DProcess x₀)
      (fun s ω ↦ optimalControl coord0Committor (bessel3DProcess x₀ s ω))
      (firstExitTime unitIntervalDomain (bessel3DProcess x₀)) =
      ENNReal.ofReal (-Real.log x₀) ∧
    (∀ x ∈ unitIntervalDomain, ∀ v : EuclideanSpace ℝ (Fin 1),
      controlledHamiltonian (fun _ ↦ 0) unitDiff1D x v (fun y ↦ -Real.log (coord0Committor y)) =
          0 ↔
        (unitDiff1D x)ᵀ.toEuclideanLin v =
          (unitDiff1D x)ᵀ.toEuclideanLin (optimalControl coord0Committor x)) := by
  let δ : ℕ → ℝ := fun n ↦ x₀ / ((n : ℝ) + 2)
  have hD_open : IsOpen unitIntervalDomain := by
    rw [unitIntervalDomain_def]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
  have hx₀_mem : EuclideanSpace.single (0 : Fin 1) x₀ ∈ unitIntervalDomain := by
    rw [mem_unitIntervalDomain_iff]; simp [hx₀_pos, hx₀_lt]
  have hq_cont : Continuous coord0Committor := by
    rw [coord0Committor_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hq_c2 : ∀ x ∈ unitIntervalDomain, ContDiffAt ℝ 2 coord0Committor x := fun x _ ↦ by
    rw [coord0Committor_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt
  have hpde : ∀ x ∈ unitIntervalDomain,
      itoGenerator (fun _ ↦ 0) unitDiff1D coord0Committor x = 0 := fun x _ ↦ by
    have hhess : hessianMatrix coord0Committor x 0 0 = 0 := by
      rw [coord0Committor_def]
      exact hessianMatrix_single1D_zero (Filter.Eventually.of_forall fun u ↦ hasDerivAt_id u)
        (hasDerivAt_const (x 0) (1 : ℝ))
    rw [itoGenerator_apply, inner_zero_left, zero_add, Matrix.trace, Fin.sum_univ_one,
      Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one, hhess, mul_zero, mul_zero]
  have hbdy : ∀ x ∈ frontier unitIntervalDomain,
      (x ∈ closure leftHalfLineSet → coord0Committor x = 0) ∧
        (x ∉ closure leftHalfLineSet → coord0Committor x = 1) := by
    intro x hx
    have hcl_sub : closure unitIntervalDomain ⊆
        {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0 ∧ y 0 ≤ 1} :=
      closure_minimal (fun y hy ↦ by
        rw [mem_unitIntervalDomain_iff] at hy; exact ⟨hy.1.le, hy.2.le⟩)
        ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const))
    have h01 : 0 ≤ x 0 ∧ x 0 ≤ 1 := hcl_sub hx.1
    have hnot : ¬ (0 < x 0 ∧ x 0 < 1) := by
      have h := hx.2; rwa [hD_open.interior_eq, mem_unitIntervalDomain_iff] at h
    have hA_cl : closure leftHalfLineSet = leftHalfLineSet :=
      IsClosed.closure_eq (by
        rw [leftHalfLineSet_def]
        exact isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const)
    rw [hA_cl, mem_leftHalfLineSet_iff, coord0Committor_apply]
    refine ⟨fun hle ↦ le_antisymm hle h01.1, fun hgt ↦ ?_⟩
    push Not at hgt
    have hge1 : 1 ≤ x 0 := by by_contra hlt1; push Not at hlt1; exact hnot ⟨hgt, hlt1⟩
    exact le_antisymm h01.2 hge1
  have hδ_anti : Antitone δ := fun m n hmn ↦
    div_le_div_of_nonneg_left hx₀_pos.le (by positivity) (by gcongr)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_lt_x₀ : ∀ n, δ n < x₀ := fun n ↦ by
    dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_lt : ∀ n, δ n < 1 := fun n ↦ (hδ_lt_x₀ n).trans hx₀_lt
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_def]; push_cast; ring
    simpa [δ, div_eq_mul_inv] using h1.const_mul x₀
  have hY0 : ∀ ω, bessel3DProcess x₀ 0 ω = EuclideanSpace.single 0 x₀ := fun ω ↦ by
    simp [bessel3DProcess_apply, multiWienerCoord_zero (κ := Fin 3), Real.sqrt_sq hx₀_pos.le]
  have hY_cont : ∀ ω, Continuous fun t : ℝ ↦ bessel3DProcess x₀ t ω := fun ω ↦
    continuous_real_of_nnreal
      (fun t ht ↦ by simp [bessel3DProcess_apply, Real.toNNReal_of_nonpos ht.le])
      (by
        have heq : (fun r : ℝ≥0 ↦ bessel3DProcess x₀ (r : ℝ) ω) =
            fun r : ℝ≥0 ↦ EuclideanSpace.single 0 (Real.sqrt (bessel3DSqNorm x₀ r ω)) :=
          funext fun r ↦ by simp [bessel3DProcess_apply, bessel3DSqNorm]
        rw [heq]
        exact continuous_single0.comp ((((continuous_const.add
          (continuous_multiWienerCoord 0 ω)).pow 2).add
          ((continuous_multiWienerCoord 1 ω).pow 2)).add
          ((continuous_multiWienerCoord 2 ω).pow 2)).sqrt)
  have hlevel : ∀ n : ℕ, _ := fun n ↦
    bessel3D_level_properties hx₀_pos hx₀_lt (hδ_pos n) (hδ_lt_x₀ n)
  have hmain := theorem_3_1_optimalControl (P := multiWienerMeasure (Fin 3)) (b := fun _ ↦ 0)
    (σ := unitDiff1D) (D := unitIntervalDomain) (A := leftHalfLineSet) (q := coord0Committor)
    (x₀ := EuclideanSpace.single 0 x₀) (Y := bessel3DProcess x₀) (δ := δ)
    hD_open hx₀_mem hq_cont hq_c2
    (fun x hx ↦ by rw [coord0Committor_apply]; exact ((mem_unitIntervalDomain_iff x).mp hx).1)
    hpde hbdy hδ_anti hδ_pos hδ_lt hδ_lim
    (Filter.Eventually.of_forall hY_cont) (Filter.Eventually.of_forall hY0)
    (Filter.Eventually.of_forall fun n ↦ (hlevel n).1)
    (Filter.Eventually.of_forall fun n ↦ (hlevel n).2.1)
    (Filter.Eventually.of_forall fun n ↦ (hlevel n).2.2.1)
    (Filter.Eventually.of_forall fun n ↦ (hlevel n).2.2.2)
  simpa [coord0Committor_apply] using hmain

end Bessel3DWitness

/-! ### 2. Full Underdamped Langevin Transition Rate Formula (`nu5`) -/

section LangevinTransitionRate

/-- Full underdamped Langevin transition rate formula (`Eq. nu5`): specializing the general
transition-rate integral `(1 / 2) ∫_{Ω_AB} μ ⟪∇q, (σ σᵀ) ∇q⟫` to the Boltzmann–Gibbs density
`langevinGibbsDensity m ε Z V` and degenerate momentum diffusion `langevinSigma m γ ε` yields
`ε γ Z⁻¹ ∫_{Ω_AB} m ‖∇_p q‖² exp(-H / ε)`. -/
theorem transitionRate_langevin_eq {d : ℕ} {m γ ε Z : ℝ} (hnonneg : 0 ≤ 2 * γ * ε * m)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin (d + d)) → ℝ)
    (ΩAB : Set (EuclideanSpace ℝ (Fin (d + d)))) :
    (1 / 2 : ℝ) * ∫ z in ΩAB, langevinGibbsDensity m ε Z V z *
        ⟪gradient q z, (diffTensor (langevinSigma m γ ε) z).toEuclideanLin (gradient q z)⟫_ℝ =
      ε * γ * Z⁻¹ * ∫ z in ΩAB, m * ‖momPart (gradient q z)‖ ^ 2 *
        Real.exp (-langevinHamiltonian m V z / ε) := by
  have hint : (fun z ↦ langevinGibbsDensity m ε Z V z *
      ⟪gradient q z, (diffTensor (langevinSigma m γ ε) z).toEuclideanLin (gradient q z)⟫_ℝ) =
      fun z ↦ (2 * ε * γ * Z⁻¹) *
        (m * ‖momPart (gradient q z)‖ ^ 2 * Real.exp (-langevinHamiltonian m V z / ε)) := by
    ext z
    rw [langevinGibbsDensity_apply, diffTensor_apply, inner_diffTensor_self,
      langevinSigma_transpose_toEuclideanLin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt hnonneg]
    ring
  rw [hint, integral_const_mul]
  ring

end LangevinTransitionRate

/-! ### 3. Erratum #4: Missing Gradient on `w` in `Eq. FEM1` -/

section Fem1Erratum

/-- **Erratum #4 (`Eq. FEM1`, `main_arXiv.tex:2228`)**: in 1D on `(0, 1)` with `F = 0`, `M = 1`,
`β = 1`, `q₀(x) = x (1 - x)`, `q₁(x) = x²`, and `w(x) = x (1 - x)`, `q = q₀ + q₁ = x` satisfies
`ℒ q = 0` and all Dirichlet boundary conditions (`q₀ = w = 0` on `{0, 1}`, `q₁(0) = 0`,
`q₁(1) = 1`), yet the literal `Eq. FEM1` without `∇` on `w` fails (`∫₀¹ w q₀' = 0 ≠ -1 / 6 =
-∫₀¹ w q₁'`, with sum `1 / 6 ≠ 0`), whereas the repaired weak form with `∇w` holds
(`1 / 3 = 1 / 3`). -/
theorem erratum_fem1_missing_grad :
    let q₀ : ℝ → ℝ := fun x ↦ x * (1 - x)
    let q₁ : ℝ → ℝ := fun x ↦ x ^ 2
    let w : ℝ → ℝ := fun x ↦ x * (1 - x)
    (∀ x : EuclideanSpace ℝ (Fin 1),
      itoGenerator (overdampedCVDrift 1 (fun _ ↦ 1) (fun _ ↦ 0))
        (fun _ ↦ Real.sqrt 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun y ↦ q₀ (y 0) + q₁ (y 0)) x = 0) ∧
    (q₀ 0 = 0 ∧ q₀ 1 = 0 ∧ q₁ 0 = 0 ∧ q₁ 1 = 1 ∧ w 0 = 0 ∧ w 1 = 0) ∧
    (∫ x in (0 : ℝ)..1, Real.exp 0 * w x * (deriv q₀ x + deriv q₁ x)) = 1 / 6 ∧
    (∫ x in (0 : ℝ)..1, Real.exp 0 * w x * deriv q₀ x) ≠
      -(∫ x in (0 : ℝ)..1, Real.exp 0 * w x * deriv q₁ x) ∧
    (∫ x in (0 : ℝ)..1, Real.exp 0 * deriv w x * deriv q₀ x) =
      -(∫ x in (0 : ℝ)..1, Real.exp 0 * deriv w x * deriv q₁ x) := by
  intro q₀ q₁ w
  have hq0_d : ∀ x : ℝ, HasDerivAt q₀ (1 - 2 * x) x := fun x ↦ by
    have h := (hasDerivAt_id' x).fun_mul ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x))
    convert h using 1; ring
  have hq1_d : ∀ x : ℝ, HasDerivAt q₁ (2 * x) x := fun x ↦ by
    simpa using hasDerivAt_pow 2 x
  have hq0_deriv : deriv q₀ = fun x ↦ 1 - 2 * x := funext fun x ↦ (hq0_d x).deriv
  have hq1_deriv : deriv q₁ = fun x ↦ 2 * x := funext fun x ↦ (hq1_d x).deriv
  have hw_deriv : deriv w = fun x ↦ 1 - 2 * x := hq0_deriv
  have hgen : ∀ x : EuclideanSpace ℝ (Fin 1),
      itoGenerator (overdampedCVDrift 1 (fun _ ↦ 1) (fun _ ↦ 0))
        (fun _ ↦ Real.sqrt 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun y ↦ q₀ (y 0) + q₁ (y 0)) x = 0 := by
    intro x
    have hsum : (fun y : EuclideanSpace ℝ (Fin 1) ↦ q₀ (y 0) + q₁ (y 0)) = fun y ↦ y 0 := by
      ext y; dsimp [q₀, q₁]; ring
    have hdrift : overdampedCVDrift 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ 0) x = 0 := by
      rw [overdampedCVDrift_apply]
      have hgrad0 : gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x = 0 := by simp
      have hdiv0 : divMatrix (fun _ : EuclideanSpace ℝ (Fin 1) ↦
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) x = 0 := by
        ext i; rw [divMatrix_apply]; simp [partialDeriv_const]
      rw [hgrad0, hdiv0, map_zero, neg_zero, smul_zero, add_zero]
    have hhess : hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x 0 0 = 0 :=
      hessianMatrix_single1D_zero (Filter.Eventually.of_forall fun u ↦ hasDerivAt_id u)
        (hasDerivAt_const (x 0) (1 : ℝ))
    rw [hsum, itoGenerator_apply, hdrift, inner_zero_left, zero_add, Matrix.trace, Fin.sum_univ_one,
      Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_one, hhess, mul_zero, mul_zero]
  have hI_sum : (∫ x in (0 : ℝ)..1, Real.exp 0 * w x * (deriv q₀ x + deriv q₁ x)) = 1 / 6 := by
    have hfn : (fun x : ℝ ↦ Real.exp 0 * w x * (deriv q₀ x + deriv q₁ x)) =
        fun x ↦ x - x ^ 2 := by
      ext x; rw [hq0_deriv, hq1_deriv, Real.exp_zero]; dsimp [w]; ring
    rw [hfn]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 3) (f' := fun x : ℝ ↦ x - x ^ 2)
      (fun x _ ↦ by
        convert ((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_pow 3 x).div_const 3)
          using 1; ring)
      ((continuous_id.sub (continuous_pow 2)).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hI_q0 : (∫ x in (0 : ℝ)..1, Real.exp 0 * w x * deriv q₀ x) = 0 := by
    have hfn : (fun x : ℝ ↦ Real.exp 0 * w x * deriv q₀ x) =
        fun x ↦ x - 3 * x ^ 2 + 2 * x ^ 3 := by
      ext x; rw [hq0_deriv, Real.exp_zero]; dsimp [w]; ring
    rw [hfn]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 + x ^ 4 / 2)
      (f' := fun x : ℝ ↦ x - 3 * x ^ 2 + 2 * x ^ 3)
      (fun x _ ↦ by
        convert (((hasDerivAt_pow 2 x).div_const 2).fun_sub (hasDerivAt_pow 3 x)).fun_add
          ((hasDerivAt_pow 4 x).div_const 2) using 1; ring)
      (((continuous_id.sub (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul (continuous_pow 3))).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hI_q1 : (∫ x in (0 : ℝ)..1, Real.exp 0 * w x * deriv q₁ x) = 1 / 6 := by
    have hfn : (fun x : ℝ ↦ Real.exp 0 * w x * deriv q₁ x) =
        fun x ↦ 2 * x ^ 2 - 2 * x ^ 3 := by
      ext x; rw [hq1_deriv, Real.exp_zero]; dsimp [w]; ring
    rw [hfn]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ 2 * x ^ 3 / 3 - x ^ 4 / 2)
      (f' := fun x : ℝ ↦ 2 * x ^ 2 - 2 * x ^ 3)
      (fun x _ ↦ by
        convert (((hasDerivAt_pow 3 x).const_mul 2).div_const 3).fun_sub
          ((hasDerivAt_pow 4 x).div_const 2) using 1; ring)
      (((continuous_const.mul (continuous_pow 2)).sub
        (continuous_const.mul (continuous_pow 3))).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hI_rep0 : (∫ x in (0 : ℝ)..1, Real.exp 0 * deriv w x * deriv q₀ x) = 1 / 3 := by
    have hfn : (fun x : ℝ ↦ Real.exp 0 * deriv w x * deriv q₀ x) =
        fun x ↦ 1 - 4 * x + 4 * x ^ 2 := by
      ext x; rw [hw_deriv, Real.exp_zero]; ring
    rw [hfn]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x - 2 * x ^ 2 + 4 * x ^ 3 / 3)
      (f' := fun x : ℝ ↦ 1 - 4 * x + 4 * x ^ 2)
      (fun x _ ↦ by
        convert ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).const_mul 2)).fun_add
          (((hasDerivAt_pow 3 x).const_mul 4).div_const 3) using 1; ring)
      (((continuous_const.sub (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hI_rep1 : (∫ x in (0 : ℝ)..1, Real.exp 0 * deriv w x * deriv q₁ x) = -(1 / 3) := by
    have hfn : (fun x : ℝ ↦ Real.exp 0 * deriv w x * deriv q₁ x) =
        fun x ↦ 2 * x - 4 * x ^ 2 := by
      ext x; rw [hw_deriv, hq1_deriv, Real.exp_zero]; ring
    rw [hfn]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 2 - 4 * x ^ 3 / 3)
      (f' := fun x : ℝ ↦ 2 * x - 4 * x ^ 2)
      (fun x _ ↦ by
        convert (hasDerivAt_pow 2 x).fun_sub (((hasDerivAt_pow 3 x).const_mul 4).div_const 3)
          using 1; ring)
      (((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  refine ⟨hgen, ⟨by simp [q₀], by simp [q₀], by simp [q₁], by simp [q₁],
    by simp [w], by simp [w]⟩, hI_sum, ?_, ?_⟩
  · rw [hI_q0, hI_q1]; norm_num
  · rw [hI_rep0, hI_rep1]; norm_num

end Fem1Erratum

/-! ### 4. Concrete 1D Overdamped Langevin Non-Vacuity Witness -/

section Overdamped1DWitness

/-- **Concrete 1D overdamped Langevin non-vacuity witness**: on `EuclideanSpace ℝ (Fin 1)` with
quadratic potential `V₀(u) = u² / 2`, `β = 1`, `Z = 1`, reactant `A = {x | x₀ ≤ -1}`, and product
`B = {x | 1 ≤ x₀}`, the exact committor `q⁺(x) = exactCommittor1D V₀ 1 (-1) 1 (x₀)` and backward
committor `q⁻ = 1 - q⁺` jointly satisfy the divergence-form generator identity, forward and
backward committor BVPs, divergence-free reactive current `-∇ · J_AB = 0`, and strict interior
value `0 < q⁺(0) < 1`. -/
theorem overdamped1D_bvp_and_reactiveCurrent_witness :
    let V₀ : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ V₀ (x 0)
    let M : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let σ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ Real.sqrt (2 * (1 : ℝ)⁻¹)
    let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ≤ -1}
    let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 ≤ x 0}
    let qPlus : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ exactCommittor1D V₀ 1 (-1) 1 (x 0)
    let qMinus : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - qPlus x
    (∀ x : EuclideanSpace ℝ (Fin 1),
      itoGenerator (overdampedCVDrift 1 M F) σ qPlus x =
        (1 : ℝ)⁻¹ * Real.exp (1 * F x) *
          spatialDiv (fun y ↦ Real.exp (-1 * F y) • (M y).toEuclideanLin (gradient qPlus y)) x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      itoGenerator (overdampedCVDrift 1 M F) σ qPlus x = 0) ∧
    IsCommittorBVP (overdampedCVDrift 1 M F) σ Set.univ A B (fun _ ↦ 0) qPlus ∧
    IsBackwardCommittorBVP (overdampedCVDrift 1 M F) σ (gibbsDensity 1 F 1)
      Set.univ A B (fun _ ↦ 0) qMinus ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      -spatialDiv (reactiveCurrent (overdampedCVDrift 1 M F) σ (gibbsDensity 1 F 1)
        qPlus qMinus) x = 0) ∧
    (0 < qPlus 0 ∧ qPlus 0 < 1) := by
  intro V₀ F M σ A B qPlus qMinus
  have hV_cont : Continuous V₀ := by dsimp [V₀]; fun_prop
  have hV_c2 : ContDiff ℝ 2 V₀ := by dsimp [V₀]; exact (contDiff_id.pow 2).div_const 2
  have hV_deriv : ∀ u : ℝ, deriv V₀ u = u := fun u ↦ by
    have h : HasDerivAt V₀ u u := by
      dsimp [V₀]; convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
    exact h.deriv
  have hF_c2 : ContDiff ℝ 2 F := hV_c2.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hF_diff : Differentiable ℝ F := hF_c2.differentiable (by norm_num)
  have hq1d_c2 : ContDiff ℝ 2 (exactCommittor1D V₀ 1 (-1) 1) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 := by norm_num
    rw [h2, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_exactCommittor1D hV_cont (by norm_num) u).differentiableAt,
      fun h ↦ by simp at h, ?_⟩
    rw [deriv_exactCommittor1D hV_cont (by norm_num)]
    have hV_c1 : ContDiff ℝ (1 : ℕ∞) V₀ := hV_c2.of_le (by norm_num)
    exact ((contDiff_const.mul hV_c1).exp).div_const _
  have hqPlus_c2 : ContDiff ℝ 2 qPlus :=
    hq1d_c2.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hqMinus_c2 : ContDiff ℝ 2 qMinus := contDiff_const.sub hqPlus_c2
  have hσ_dt : ∀ y : EuclideanSpace ℝ (Fin 1), diffTensor σ y = (2 * (1 : ℝ)⁻¹) • M y := by
    intro y; ext i j; fin_cases i; fin_cases j
    simp only [diffTensor_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
      σ, Matrix.of_apply, Matrix.smul_apply, M, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact Real.mul_self_sqrt (by norm_num)
  have hsym : ∀ y : EuclideanSpace ℝ (Fin 1), (M y)ᵀ = M y := fun _ ↦ Matrix.transpose_one
  have hdrift_eq : overdampedCVDrift 1 M F =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (-deriv V₀ (y 0)) := by
    ext y i; fin_cases i; rw [overdampedCVDrift_apply]
    have hgradF : gradient F y = EuclideanSpace.single 0 (deriv V₀ (y 0)) :=
      gradient_single1D (g := V₀) (g' := deriv V₀ (y 0)) (x := y) (by
        have hd : HasDerivAt V₀ (y 0) (y 0) := by
          dsimp [V₀]; convert (hasDerivAt_pow 2 (y 0)).div_const 2 using 1; ring
        rwa [hV_deriv])
    have hdiv0 : divMatrix M y = 0 := by
      ext j; rw [divMatrix_apply]; simp [M, partialDeriv_const]
    have hone : (M y).toEuclideanLin (EuclideanSpace.single 0 (deriv V₀ (y 0))) =
        EuclideanSpace.single 0 (deriv V₀ (y 0)) := by
      ext j; fin_cases j; simp [M, Matrix.toEuclideanLin]
    rw [hgradF, hone, hdiv0, smul_zero, add_zero]; simp
  have hdiv_form : ∀ x : EuclideanSpace ℝ (Fin 1),
      itoGenerator (overdampedCVDrift 1 M F) σ qPlus x =
        (1 : ℝ)⁻¹ * Real.exp (1 * F x) *
          spatialDiv (fun y ↦ Real.exp (-1 * F y) • (M y).toEuclideanLin (gradient qPlus y)) x :=
    fun x ↦ itoGenerator_overdampedCV one_ne_zero (hσ_dt x) hsym
      (fun _ _ ↦ differentiableAt_const _) (hF_diff x) hqPlus_c2.contDiffAt
  have hgen0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      itoGenerator (overdampedCVDrift 1 M F) σ qPlus x = 0 := fun x ↦ by
    rw [hdrift_eq]
    exact itoGenerator_exactCommittor1D_eq_zero hV_cont (by norm_num) zero_lt_one
      (hV_c2.differentiable (by norm_num) (x 0))
  have hbvp : IsCommittorBVP (overdampedCVDrift 1 M F) σ Set.univ A B (fun _ ↦ 0) qPlus := by
    rw [isCommittorBVP_iff]
    refine ⟨fun x _ ↦ hgen0 x, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hA_cl : IsClosed A :=
        isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const
      have hle : x 0 ≤ -1 := by have h := hx.1; rwa [hA_cl.closure_eq] at h
      have hge : -1 ≤ x 0 := by
        by_contra hlt; push Not at hlt
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < -1} :=
          isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const
        have hsub : {y : EuclideanSpace ℝ (Fin 1) | y 0 < -1} ⊆ A :=
          fun _ hy ↦ le_of_lt (mem_ofPred_eq.mp hy)
        exact hx.2 (mem_interior.mpr ⟨_, hsub, hopen, hlt⟩)
      dsimp [qPlus]; rw [le_antisymm hle hge]
      exact exactCommittor1D_left hV_cont.continuousOn (by norm_num)
    · have hB_cl : IsClosed B :=
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      have hge : 1 ≤ x 0 := by have h := hx.1; rwa [hB_cl.closure_eq] at h
      have hle : x 0 ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | 1 < y 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
        have hsub : {y : EuclideanSpace ℝ (Fin 1) | 1 < y 0} ⊆ B :=
          fun _ hy ↦ le_of_lt (mem_ofPred_eq.mp hy)
        exact hx.2 (mem_interior.mpr ⟨_, hsub, hopen, hgt⟩)
      dsimp [qPlus]; rw [le_antisymm hle hge]
      exact exactCommittor1D_right hV_cont.continuousOn (by norm_num)
    · simp [frontier_univ] at hx
  have hbwd_bvp : IsBackwardCommittorBVP (overdampedCVDrift 1 M F) σ (gibbsDensity 1 F 1)
      Set.univ A B (fun _ ↦ 0) qMinus :=
    (overdampedCV_backwardCommittor one_ne_zero one_ne_zero hσ_dt hsym
      (fun _ _ _ _ ↦ differentiableAt_const _) (fun x _ ↦ hF_diff x)
      (fun _ _ ↦ hqPlus_c2.contDiffAt)).mpr hbvp
  have hdiv_rc : ∀ x : EuclideanSpace ℝ (Fin 1),
      -spatialDiv (reactiveCurrent (overdampedCVDrift 1 M F) σ (gibbsDensity 1 F 1)
        qPlus qMinus) x = 0 := by
    intro x
    have hμ0 : gibbsDensity 1 F 1 x ≠ 0 := by
      rw [gibbsDensity_apply]; exact mul_ne_zero (inv_ne_zero one_ne_zero) (Real.exp_ne_zero _)
    have hb_diff : DifferentiableAt ℝ (overdampedCVDrift 1 M F) x := by
      rw [hdrift_eq]
      have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (-deriv V₀ (y 0))) =
          fun y ↦ -y := by ext y i; fin_cases i; simp [hV_deriv]
      rw [hfn]; exact differentiableAt_id.neg
    have hμ_c2 : ContDiffAt ℝ 2 (gibbsDensity 1 F 1) x := by
      rw [gibbsDensity_def]
      exact (contDiff_const.mul ((contDiff_const.mul hF_c2).exp)).contDiffAt
    have hadj : adjointGenerator (overdampedCVDrift 1 M F) σ (gibbsDensity 1 F 1) x = 0 :=
      adjointGenerator_overdampedCV_eq_zero one_ne_zero x hσ_dt hsym
        (fun _ _ _ ↦ differentiableAt_const _) hF_diff
    have hbwd_x : timeReversedGenerator (overdampedCVDrift 1 M F) σ (gibbsDensity 1 F 1) qMinus x =
        0 := by
      rw [timeReversedGenerator_overdampedCV_eq one_ne_zero one_ne_zero hσ_dt hsym
        (fun _ _ ↦ differentiableAt_const _) (hF_diff x)]
      have hsub := itoGenerator_sub (overdampedCVDrift 1 M F) σ (x := x)
        (contDiffAt_const (c := (1 : ℝ))) hqPlus_c2.contDiffAt
      rw [show qMinus = (fun _ ↦ (1 : ℝ)) - qPlus from rfl, hsub, itoGenerator_const,
        hgen0 x, sub_zero]
    exact neg_spatialDiv_reactiveCurrent_eq_zero hμ0 hb_diff hμ_c2
      (fun _ _ ↦ contDiffAt_const) hqPlus_c2.contDiffAt hqMinus_c2.contDiffAt
      hadj (hgen0 x) hbwd_x
  have hmid : 0 < qPlus 0 ∧ qPlus 0 < 1 := by
    dsimp [qPlus]; exact exactCommittor1D_mem_Ioo hV_cont.continuousOn (by norm_num)
  exact ⟨hdiv_form, hgen0, hbvp, hbwd_bvp, hdiv_rc, hmid⟩

end Overdamped1DWitness

end Papers.arxiv_2305_17112

end
end
