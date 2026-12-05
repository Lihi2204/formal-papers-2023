module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungjae Lee, Katharina Krischer, "Chimera
   Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks",
   arXiv:2306.13616 (v1), https://arxiv.org/abs/2306.13616v1, DOI:
   https://doi.org/10.1088/1751-8121/acf4d6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13616.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Watanabe-Strogatz Transformation and Order-Parameter Derivation

This module formalizes Section 2 (`Sec:review`) and Appendix A (`append:order_parameter`) of
`arXiv:2306.13616v1`:

1. **Polar factor $\mathbf{H}(\mathbf{b})^{1/2}$ (`wsPolarFactor`) and sphere invariance**:
   Hermitian symmetry $(\mathbf{H}(\mathbf{b})^{1/2})^\dagger = \mathbf{H}(\mathbf{b})^{1/2}$,
   the eigenvector identity $\mathbf{H}(\mathbf{b})^{1/2}\mathbf{b} = \mathbf{b}$, the square
   identity $(\mathbf{H}(\mathbf{b})^{1/2})^2 \mathbf{v} = (1 - \|\mathbf{b}\|^2)\mathbf{v} +
   \langle \mathbf{b}, \mathbf{v} \rangle \mathbf{b}$ for $\|\mathbf{b}\| < 1$, and preservation
   of the unit sphere $\|\mathbf{x}_0\| = 1$ by the generalized Watanabe-Strogatz Möbius map
   $M_{\mathbf{H}(\mathbf{b})^{1/2}\mathbf{U}, \mathbf{b}}(\mathbf{x}_0)$.
2. **Generalized Watanabe-Strogatz ODE (`eq:WS_dynamics_Tanaka`)**: differentiation of
   $\mathbf{x}(t) = M_{\mathbf{A}(t), \mathbf{b}(t)}(\mathbf{x}_0)$ showing that
   $\dot{\mathbf{A}} = \mathbf{g}\mathbf{b}^\dagger \mathbf{A} -
   \langle \mathbf{g}, \mathbf{b} \rangle \mathbf{A}$ and
   $\dot{\mathbf{b}} = -\langle \mathbf{g}, \mathbf{b} \rangle \mathbf{b} + \mathbf{g}$ imply
   $\dot{\mathbf{x}} = -\langle \mathbf{g}, \mathbf{x} \rangle \mathbf{x} + \mathbf{g}$.
3. **Appendix A power-series and hypergeometric derivation (`append:order_parameter`)**:
   - Finite-ensemble expansion (`eq_append:b_m`) of $\langle \mathbf{b}, \mathbf{m} \rangle$.
   - Complex circle-invariance integral vanishing and Ott-Antonsen coincidence
     $\mathbf{m} = \mathbf{b}$ (`eq:order_complex`).
   - Telescoping hypergeometric series identity (`eq:order_real`), Gamma-Pochhammer ratio bridge,
     and trigonometric Beta-moment ratio formula (`eq_append:C-l`).

## Source correspondence

Formalizes Section 2 (`Sec:review`, Eqs. `eq:COM`, `eq:Tanaka_WS`, `eq:WS_dynamics_Tanaka`,
`eq:order_real`, `eq:order_complex`) and Appendix A (`append:order_parameter`, Eqs.
`eq_append:b_m`, `eq_append:C-l`) of `IOPLaTeXGuidelines.tex`
(`arXiv:2306.13616v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13616

open scoped Matrix InnerProductSpace
open MeasureTheory

/-! ### Polar factor $\mathbf{H}(\mathbf{b})^{1/2}$ and generalized Watanabe-Strogatz ODE -/

private lemma algebraMap_smul_eucl {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (r : ℝ) (v : EuclideanSpace 𝕜 (Fin M)) :
    algebraMap ℝ 𝕜 r • v = r • v := by
  ext i
  simp [Algebra.smul_def]

private lemma applyMat_add_mat {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A B : Matrix (Fin M) (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (A + B) x = applyMat A x + applyMat B x := by
  ext i
  simp [add_mul, Finset.sum_add_distrib]

private lemma applyMat_outerSelf {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b v : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (Matrix.of fun i j ↦ b i * star (b j)) v = inner 𝕜 b v • b := by
  ext i
  simp only [applyMat_apply, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The positive square root $\mathbf{H}(\mathbf{b})^{1/2}$ (`wsPolarFactor b`) is Hermitian
for every $\mathbf{b} \in \mathbb{K}^M$ (`Sec:review`, line 220). -/
theorem wsPolarFactor_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b : EuclideanSpace 𝕜 (Fin M)) :
    (wsPolarFactor b)ᴴ = wsPolarFactor b := by
  rw [wsPolarFactor_def]
  split_ifs with hb
  · simp
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, ↓reduceIte, smul_eq_mul, RCLike.star_def,
        map_add, map_mul, map_sub, map_one, RCLike.conj_ofReal, starRingEnd_self_apply]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, hij, hji, ↓reduceIte, smul_eq_mul, RCLike.star_def,
        map_add, map_mul, map_sub, map_one, map_zero, RCLike.conj_ofReal, starRingEnd_self_apply]
      ring

/-- $\mathbf{H}(\mathbf{b})^{1/2}$ fixes $\mathbf{b}$ (`Sec:review`, line 220). -/
theorem applyMat_wsPolarFactor_self {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (wsPolarFactor b) b = b := by
  rw [wsPolarFactor_def]
  split_ifs with hb
  · simp [hb]
  · dsimp only
    set s : 𝕜 := algebraMap ℝ 𝕜 (Real.sqrt (1 - ‖b‖ ^ 2))
    set invN2 : 𝕜 := algebraMap ℝ 𝕜 ((‖b‖ ^ 2)⁻¹)
    rw [applyMat_add_mat, applyMat_smul, applyMat_one, applyMat_smul, applyMat_outerSelf,
      inner_self_eq_norm_sq_to_K, smul_smul, mul_assoc]
    have hnorm_ne : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
    have hinv : invN2 * (algebraMap ℝ 𝕜 ‖b‖) ^ 2 = 1 := by
      dsimp only [invN2]
      rw [← map_pow, ← map_mul, inv_mul_cancel₀ hnorm_ne, map_one]
    rw [hinv, mul_one, ← add_smul, add_sub_cancel, one_smul]

/-- For $\|\mathbf{b}\| < 1$, $(\mathbf{H}(\mathbf{b})^{1/2})^2 \mathbf{v} =
\mathbf{H}(\mathbf{b}) \mathbf{v} = (1 - \|\mathbf{b}\|^2)\mathbf{v} +
\langle \mathbf{b}, \mathbf{v} \rangle \mathbf{b}$ (`Sec:review`, line 220). -/
theorem applyMat_wsPolarFactor_applyMat_wsPolarFactor {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {b : EuclideanSpace 𝕜 (Fin M)} (hb : ‖b‖ < 1) (v : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (wsPolarFactor b) (applyMat (wsPolarFactor b) v) =
      (1 - ‖b‖ ^ 2) • v + inner 𝕜 b v • b := by
  have hb_sq_le : ‖b‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg b]
  have h1_sub : 0 ≤ 1 - ‖b‖ ^ 2 := sub_nonneg.mpr hb_sq_le
  by_cases hb0 : b = 0
  · subst hb0
    rw [wsPolarFactor_def]
    simp
  · set s : 𝕜 := algebraMap ℝ 𝕜 (Real.sqrt (1 - ‖b‖ ^ 2))
    set invN2 : 𝕜 := algebraMap ℝ 𝕜 ((‖b‖ ^ 2)⁻¹)
    have hstep (w : EuclideanSpace 𝕜 (Fin M)) :
        applyMat (wsPolarFactor b) w =
          s • w + ((1 - s) * invN2 * inner 𝕜 b w) • b := by
      rw [wsPolarFactor_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hb0)]
      dsimp only
      rw [applyMat_add_mat, applyMat_smul, applyMat_one, applyMat_smul, applyMat_outerSelf,
        smul_smul]
    rw [hstep v, applyMat_add, applyMat_smul_vec, applyMat_smul_vec,
      applyMat_wsPolarFactor_self, hstep v, smul_add, smul_smul, smul_smul, add_assoc,
      ← add_smul]
    have hs_sq : s * s = algebraMap ℝ 𝕜 (1 - ‖b‖ ^ 2) := by
      dsimp [s]
      rw [← map_mul, Real.mul_self_sqrt h1_sub]
    have hnorm_ne : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb0)
    have hcoeff :
        s * ((1 - s) * invN2 * inner 𝕜 b v) + (1 - s) * invN2 * inner 𝕜 b v =
          inner 𝕜 b v := by
      calc
        s * ((1 - s) * invN2 * inner 𝕜 b v) + (1 - s) * invN2 * inner 𝕜 b v
            = (1 - s * s) * invN2 * inner 𝕜 b v := by ring
        _ = (1 - algebraMap ℝ 𝕜 (1 - ‖b‖ ^ 2)) * invN2 * inner 𝕜 b v := by rw [hs_sq]
        _ = algebraMap ℝ 𝕜 (‖b‖ ^ 2) * algebraMap ℝ 𝕜 ((‖b‖ ^ 2)⁻¹) * inner 𝕜 b v := by
              rw [map_sub, map_one]
              ring
        _ = inner 𝕜 b v := by
              rw [← map_mul, mul_inv_cancel₀ hnorm_ne, map_one, one_mul]
    rw [hs_sq, hcoeff, algebraMap_smul_eucl]

private lemma norm_applyMat_unitary {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (U : Matrix.unitaryGroup (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    ‖applyMat (U : Matrix (Fin M) (Fin M) 𝕜) x‖ = ‖x‖ := by
  have hsq :
      algebraMap ℝ 𝕜 (‖applyMat (U : Matrix (Fin M) (Fin M) 𝕜) x‖ ^ 2) =
        algebraMap ℝ 𝕜 (‖x‖ ^ 2) := by
    rw [map_pow, map_pow, ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      inner_applyMat_left, ← applyMat_mul]
    have hU : star (U : Matrix (Fin M) (Fin M) 𝕜) * (U : Matrix (Fin M) (Fin M) 𝕜) = 1 :=
      Unitary.coe_star_mul_self U
    change inner 𝕜 x (applyMat (star (U : Matrix (Fin M) (Fin M) 𝕜) *
      (U : Matrix (Fin M) (Fin M) 𝕜)) x) = inner 𝕜 x x
    rw [hU, applyMat_one]
  have hsq_real : ‖applyMat (U : Matrix (Fin M) (Fin M) 𝕜) x‖ ^ 2 = ‖x‖ ^ 2 :=
    RingHom.injective (algebraMap ℝ 𝕜) hsq
  nlinarith [norm_nonneg (applyMat (U : Matrix (Fin M) (Fin M) 𝕜) x), norm_nonneg x]

private lemma inner_b_applyMat_wsPolarFactor {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b u : EuclideanSpace 𝕜 (Fin M)) :
    inner 𝕜 b (applyMat (wsPolarFactor b) u) = inner 𝕜 b u := by
  calc
    inner 𝕜 b (applyMat (wsPolarFactor b) u)
        = inner 𝕜 (applyMat (wsPolarFactor b) b) u := by
            rw [inner_applyMat_left, wsPolarFactor_conjTranspose]
    _ = inner 𝕜 b u := by rw [applyMat_wsPolarFactor_self]

/-- For $\|\mathbf{b}\| < 1$, unitary $\mathbf{U}$, and $\|\mathbf{x}_0\| = 1$, the generalized
Watanabe-Strogatz transformation $M_{\mathbf{H}(\mathbf{b})^{1/2}\mathbf{U}, \mathbf{b}}
(\mathbf{x}_0)$ maps the unit sphere into itself (`Sec:review`, Eqs. `eq:Tanaka_WS`–
`eq:WS_dynamics_Tanaka`). -/
theorem norm_mobiusTransformVec_wsPolarFactor_mul {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {b x₀ : EuclideanSpace 𝕜 (Fin M)} (hb : ‖b‖ < 1) (hx₀ : ‖x₀‖ = 1)
    (U : Matrix.unitaryGroup (Fin M) 𝕜) :
    ‖mobiusTransformVec (wsPolarFactor b * (U : Matrix (Fin M) (Fin M) 𝕜)) b x₀‖ = 1 := by
  set u := applyMat (U : Matrix (Fin M) (Fin M) 𝕜) x₀
  set w := applyMat (wsPolarFactor b) u
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_applyMat_unitary, hx₀]
  have hbw : inner 𝕜 b w = inner 𝕜 b u := inner_b_applyMat_wsPolarFactor b u
  have hw_sq :
      algebraMap ℝ 𝕜 (‖w‖ ^ 2) =
        algebraMap ℝ 𝕜 (1 - ‖b‖ ^ 2) + inner 𝕜 b u * star (inner 𝕜 b u) := by
    rw [map_pow, ← inner_self_eq_norm_sq_to_K]
    calc
      inner 𝕜 w w = inner 𝕜 (applyMat (wsPolarFactor b) u) (applyMat (wsPolarFactor b) u) := rfl
      _ = inner 𝕜 u (applyMat (wsPolarFactor b) (applyMat (wsPolarFactor b) u)) := by
            rw [inner_applyMat_left, wsPolarFactor_conjTranspose]
      _ = inner 𝕜 u ((1 - ‖b‖ ^ 2) • u + inner 𝕜 b u • b) := by
            rw [applyMat_wsPolarFactor_applyMat_wsPolarFactor hb]
      _ = algebraMap ℝ 𝕜 (1 - ‖b‖ ^ 2) * inner 𝕜 u u + inner 𝕜 b u * inner 𝕜 u b := by
            rw [inner_add_right, ← algebraMap_smul_eucl, inner_smul_right, inner_smul_right]
      _ = algebraMap ℝ 𝕜 (1 - ‖b‖ ^ 2) + inner 𝕜 b u * star (inner 𝕜 b u) := by
            rw [inner_self_eq_norm_sq_to_K, hu_norm, ← inner_conj_symm, RCLike.star_def]
            simp
  have hwb_sq :
      algebraMap ℝ 𝕜 (‖w + b‖ ^ 2) = algebraMap ℝ 𝕜 (‖inner 𝕜 b w + 1‖ ^ 2) := by
    rw [map_pow, map_pow, ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      inner_add_left, inner_add_right, inner_add_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← map_pow, ← map_pow, hw_sq,
      ← inner_conj_symm w b, RCLike.star_def, hbw, map_sub, map_one]
    simp only [RCLike.inner_apply, map_add, map_one]
    ring
  have hwb_norm : ‖w + b‖ = ‖inner 𝕜 b w + 1‖ := by
    have hsq : ‖w + b‖ ^ 2 = ‖inner 𝕜 b w + 1‖ ^ 2 :=
      RingHom.injective (algebraMap ℝ 𝕜) hwb_sq
    nlinarith [norm_nonneg (w + b), norm_nonneg (inner 𝕜 b w + 1)]
  have hbu_lt : ‖inner 𝕜 b w‖ < 1 := by
    rw [hbw]
    calc
      ‖inner 𝕜 b u‖ ≤ ‖b‖ * ‖u‖ := norm_inner_le_norm b u
      _ = ‖b‖ := by rw [hu_norm, mul_one]
      _ < 1 := hb
  have hdenom_ne : inner 𝕜 b w + 1 ≠ 0 := by
    intro h0
    have h1 : ‖inner 𝕜 b w‖ = 1 := by
      have heq : inner 𝕜 b w = -1 := eq_neg_of_add_eq_zero_left h0
      rw [heq, norm_neg, norm_one]
    linarith
  rw [mobiusTransformVec_def, applyMat_mul]
  change ‖(inner 𝕜 b w + 1)⁻¹ • (w + b)‖ = 1
  rw [norm_smul, norm_inv, hwb_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdenom_ne)]

/-- Generalized Watanabe-Strogatz ODE derivation (`eq:WS_dynamics_Tanaka`): if $\mathbf{A}(t)$ and
$\mathbf{b}(t)$ satisfy $\dot{\mathbf{A}} = \mathbf{g}\mathbf{b}^\dagger \mathbf{A} -
\langle \mathbf{g}, \mathbf{b} \rangle \mathbf{A}$ and $\dot{\mathbf{b}} =
-\langle \mathbf{g}, \mathbf{b} \rangle \mathbf{b} + \mathbf{g}$, then
$\mathbf{x}(t) = M_{\mathbf{A}(t), \mathbf{b}(t)}(\mathbf{x}_0)$ solves the microscopic
spherical vector field $\dot{\mathbf{x}} = -\langle \mathbf{g}, \mathbf{x} \rangle \mathbf{x} +
\mathbf{g}$. -/
theorem hasDerivAt_mobiusTransformVec {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {A : ℝ → Matrix (Fin M) (Fin M) 𝕜} {b g : ℝ → EuclideanSpace 𝕜 (Fin M)}
    (x₀ : EuclideanSpace 𝕜 (Fin M)) {t : ℝ}
    (hb : HasDerivAt b (-(inner 𝕜 (g t) (b t)) • b t + g t) t)
    (hA : ∀ i j : Fin M,
      HasDerivAt (fun s ↦ A s i j)
        (g t i * ∑ k : Fin M, star (b t k) * A t k j - inner 𝕜 (g t) (b t) * A t i j) t)
    (hdenom : inner 𝕜 (b t) (applyMat (A t) x₀) + 1 ≠ 0) :
    HasDerivAt (fun s ↦ mobiusTransformVec (A s) (b s) x₀)
      (microVectorField (g t) (mobiusTransformVec (A t) (b t) x₀)) t := by
  set y : ℝ → EuclideanSpace 𝕜 (Fin M) := fun s ↦ applyMat (A s) x₀
  set y' : EuclideanSpace 𝕜 (Fin M) :=
    inner 𝕜 (b t) (y t) • g t - inner 𝕜 (g t) (b t) • y t
  have hy : HasDerivAt y y' t := by
    have hpi :
        HasDerivAt
          (fun s ↦ fun i : Fin M ↦ ∑ j : Fin M, A s i j * x₀ j)
          (fun i : Fin M ↦ y' i) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hsum :
          HasDerivAt (fun s ↦ ∑ j : Fin M, A s i j * x₀ j)
            (∑ j : Fin M,
              (g t i * ∑ k : Fin M, star (b t k) * A t k j - inner 𝕜 (g t) (b t) * A t i j) *
                x₀ j) t :=
        HasDerivAt.fun_sum fun j _ ↦ (hA i j).mul_const (x₀ j)
      have hval :
          (∑ j : Fin M,
            (g t i * ∑ k : Fin M, star (b t k) * A t k j - inner 𝕜 (g t) (b t) * A t i j) *
              x₀ j) = y' i := by
        simp only [y', y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, applyMat_apply,
          PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, sub_mul, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      rwa [hval] at hsum
    let toEucl := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M ↦ 𝕜)).symm.toContinuousLinearMap
    have hcomp := toEucl.hasFDerivAt.comp_hasDerivAt t hpi
    have hfn : y = ⇑toEucl ∘ fun s i ↦ ∑ j : Fin M, A s i j * x₀ j := by
      ext s
      rfl
    rw [hfn]
    exact hcomp
  set u : ℝ → EuclideanSpace 𝕜 (Fin M) := fun s ↦ y s + b s
  set u' : EuclideanSpace 𝕜 (Fin M) :=
    (inner 𝕜 (b t) (y t) + 1) • g t - inner 𝕜 (g t) (b t) • u t
  have hu : HasDerivAt u u' t := by
    have hu0 := hy.add hb
    have hu_eq : y' + (-(inner 𝕜 (g t) (b t)) • b t + g t) = u' := by
      dsimp [u', y', u]
      rw [add_smul, one_smul, smul_add, neg_smul]
      abel
    rwa [hu_eq] at hu0
  set d : ℝ → 𝕜 := fun s ↦ inner 𝕜 (b s) (y s) + 1
  set d' : 𝕜 := inner 𝕜 (g t) (y t) - inner 𝕜 (g t) (b t) * inner 𝕜 (b t) (y t)
  have hd : HasDerivAt d d' t := by
    have hb_coord : ∀ i : Fin M, HasDerivAt (fun s ↦ b s i)
        (-(inner 𝕜 (g t) (b t)) * b t i + g t i) t := fun i ↦ by
      have h :=
        (PiLp.proj (2 : ENNReal) (fun _ : Fin M ↦ 𝕜) i).hasFDerivAt.comp_hasDerivAt t hb
      simpa [Function.comp_def] using h
    have hy_coord : ∀ i : Fin M, HasDerivAt (fun s ↦ y s i) (y' i) t := fun i ↦ by
      have h :=
        (PiLp.proj (2 : ENNReal) (fun _ : Fin M ↦ 𝕜) i).hasFDerivAt.comp_hasDerivAt t hy
      simpa [Function.comp_def] using h
    have hb_star : ∀ i : Fin M, HasDerivAt (fun s ↦ star (b s i))
        (star (-(inner 𝕜 (g t) (b t)) * b t i + g t i)) t := fun i ↦ by
      have h :=
        (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hb_coord i)
      simpa [Function.comp_def, RCLike.star_def] using h
    have hsum :
        HasDerivAt (fun s ↦ (∑ i : Fin M, star (b s i) * y s i) + 1)
          (∑ i : Fin M,
            (star (-(inner 𝕜 (g t) (b t)) * b t i + g t i) * y t i +
              star (b t i) * y' i)) t :=
      (HasDerivAt.fun_sum fun i _ ↦ (hb_star i).mul (hy_coord i)).add_const 1
    have hd_fun : (fun s ↦ (∑ i : Fin M, star (b s i) * y s i) + 1) = d := by
      ext s
      simp only [d, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hd_val :
        (∑ i : Fin M,
          (star (-(inner 𝕜 (g t) (b t)) * b t i + g t i) * y t i +
            star (b t i) * y' i)) = d' := by
      have h1 :
          (∑ i : Fin M, star (-(inner 𝕜 (g t) (b t)) * b t i + g t i) * y t i) =
            -star (inner 𝕜 (g t) (b t)) * inner 𝕜 (b t) (y t) + inner 𝕜 (g t) (y t) := by
        simp only [map_add, map_neg, map_mul, add_mul, neg_mul, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
        rw [Finset.mul_sum]
        congr 2
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        · ext i
          exact mul_comm _ _
      have h2 :
          (∑ i : Fin M, star (b t i) * y' i) =
            inner 𝕜 (b t) (y t) * inner 𝕜 (b t) (g t) -
              inner 𝕜 (g t) (b t) * inner 𝕜 (b t) (y t) := by
        simp only [y', PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def,
          Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Finset.sum_add_distrib, h1, h2, ← inner_conj_symm (g t) (b t), RCLike.star_def,
        starRingEnd_self_apply]
      dsimp [d']
      rw [← inner_conj_symm (g t) (b t)]
      ring
    rw [hd_fun, hd_val] at hsum
    exact hsum
  have hprod :
      HasDerivAt (fun s ↦ (d s)⁻¹ • u s)
        ((-d' / d t ^ 2) • u t + (d t)⁻¹ • u') t := by
    have hinv := hd.inv hdenom
    have hsmul : HasDerivAt (fun s ↦ (d s)⁻¹ • u s)
        ((d t)⁻¹ • u' + (-d' / d t ^ 2) • u t) t := by
      exact HasDerivAt.smul (c := fun s ↦ (d s)⁻¹) (f := u) hinv hu
    simpa only [add_comm] using hsmul
  have hmob : (fun s ↦ mobiusTransformVec (A s) (b s) x₀) = fun s ↦ (d s)⁻¹ • u s :=
    funext fun s ↦ mobiusTransformVec_def (A s) (b s) x₀
  rw [hmob, mobiusTransformVec_def, microVectorField_def]
  have hfinal :
      (-d' / d t ^ 2) • u t + (d t)⁻¹ • u' =
        -(inner 𝕜 (g t) ((d t)⁻¹ • u t)) • ((d t)⁻¹ • u t) + g t := by
    have hgu : inner 𝕜 (g t) (u t) = inner 𝕜 (g t) (y t) + inner 𝕜 (g t) (b t) :=
      inner_add_right _ _ _
    have hscal :
        -d' / d t ^ 2 + (d t)⁻¹ * (-inner 𝕜 (g t) (b t)) =
          -(inner 𝕜 (g t) (u t) * (d t)⁻¹ * (d t)⁻¹) := by
      rw [hgu]
      dsimp [d', d]
      field_simp [hdenom]
      ring
    calc
      (-d' / d t ^ 2) • u t + (d t)⁻¹ • u'
          = (-d' / d t ^ 2) • u t +
              (d t)⁻¹ • (d t • g t - inner 𝕜 (g t) (b t) • u t) := rfl
      _ = (-d' / d t ^ 2 + (d t)⁻¹ * (-inner 𝕜 (g t) (b t))) • u t +
            ((d t)⁻¹ * d t) • g t := by
            rw [smul_sub, smul_smul, smul_smul]
            module
      _ = (-(inner 𝕜 (g t) (u t) * (d t)⁻¹ * (d t)⁻¹)) • u t + g t := by
            rw [hscal, inv_mul_cancel₀ hdenom, one_smul]
      _ = -(inner 𝕜 (g t) ((d t)⁻¹ • u t)) • ((d t)⁻¹ • u t) + g t := by
            rw [inner_smul_right, smul_smul]
            congr 2
            ring
  rwa [hfinal] at hprod

/-! ### Appendix A power-series and hypergeometric derivation (`append:order_parameter`) -/

private lemma geom_series_mobius_inner {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) (r : 𝕜) :
    HasSum (fun ℓ : ℕ ↦ (r - 1) * (-z) ^ (ℓ + 1)) ((z + 1)⁻¹ * (z + r) - r) := by
  have hgeom : HasSum (fun ℓ : ℕ ↦ (-z) ^ ℓ) (1 - (-z))⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by simpa using hz)
  have hshift : HasSum (fun ℓ : ℕ ↦ (-z) ^ (ℓ + 1)) ((-z) * (1 - (-z))⁻¹) := by
    simpa only [pow_succ'] using hgeom.mul_left (-z)
  have hmul := hshift.mul_left (r - 1)
  have h1z : 1 - (-z) = z + 1 := by ring
  have hz1 : z + 1 ≠ 0 := by
    intro h0
    have hnorm : ‖z‖ = 1 := by
      have heq : z = -1 := eq_neg_of_add_eq_zero_left h0
      rw [heq, norm_neg, norm_one]
    linarith
  have hval : (r - 1) * ((-z) * (1 - (-z))⁻¹) = (z + 1)⁻¹ * (z + r) - r := by
    rw [h1z]
    field_simp [hz1]
    ring
  rwa [hval] at hmul

/-- Finite-ensemble power-series expansion (`eq_append:b_m`) of
$\langle \mathbf{b}, \mathbf{m} \rangle$ for a nonempty ($N \ge 1$) generalized
Watanabe-Strogatz ensemble with $\sum_{k=1}^N \mathbf{x}_{0,k} = 0$ and $\|\mathbf{b}\| < 1$. -/
theorem inner_kuramotoOrderParamVec_mobiusTransformVec {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (hN : 1 ≤ N)
    (U : Matrix.unitaryGroup (Fin M) 𝕜) (x₀ : Fin N → EuclideanSpace 𝕜 (Fin M))
    (hx₀_norm : ∀ k : Fin N, ‖x₀ k‖ = 1)
    (hx₀_sum : ∑ k : Fin N, x₀ k = 0)
    {b : EuclideanSpace 𝕜 (Fin M)} (hb : ‖b‖ < 1) :
    let x := fun k : Fin N ↦
      mobiusTransformVec (wsPolarFactor b * (U : Matrix (Fin M) (Fin M) 𝕜)) b (x₀ k)
    inner 𝕜 b (kuramotoOrderParamVec x) =
      algebraMap ℝ 𝕜 (‖b‖ ^ 2) +
        (algebraMap ℝ 𝕜 (‖b‖ ^ 2) - 1) *
          ∑' ℓ : ℕ, (-1 : 𝕜) ^ (ℓ + 2) *
            (((N : 𝕜)⁻¹) *
              ∑ k : Fin N,
                (inner 𝕜 b (applyMat (U : Matrix (Fin M) (Fin M) 𝕜) (x₀ k))) ^ (ℓ + 2)) := by
  dsimp only
  set Umat : Matrix (Fin M) (Fin M) 𝕜 := (U : Matrix (Fin M) (Fin M) 𝕜)
  set r : 𝕜 := algebraMap ℝ 𝕜 (‖b‖ ^ 2)
  set z : Fin N → 𝕜 := fun k ↦ inner 𝕜 b (applyMat Umat (x₀ k))
  have hz_lt : ∀ k : Fin N, ‖z k‖ < 1 := by
    intro k
    have huk : ‖applyMat Umat (x₀ k)‖ = 1 := by
      rw [norm_applyMat_unitary, hx₀_norm k]
    calc
      ‖z k‖ ≤ ‖b‖ * ‖applyMat Umat (x₀ k)‖ := norm_inner_le_norm _ _
      _ = ‖b‖ := by rw [huk, mul_one]
      _ < 1 := hb
  have hterm :
      ∀ k : Fin N,
        inner 𝕜 b (mobiusTransformVec (wsPolarFactor b * Umat) b (x₀ k)) - r =
          (z k + 1)⁻¹ * (z k + r) - r := by
    intro k
    rw [mobiusTransformVec_def, applyMat_mul, inner_smul_right, inner_add_right,
      inner_b_applyMat_wsPolarFactor, inner_self_eq_norm_sq_to_K, ← map_pow]
  have hsum_k :
      HasSum (fun ℓ : ℕ ↦ (r - 1) * ∑ k : Fin N, (-z k) ^ (ℓ + 1))
        (∑ k : Fin N,
          (inner 𝕜 b (mobiusTransformVec (wsPolarFactor b * Umat) b (x₀ k)) - r)) := by
    have hs := hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ geom_series_mobius_inner (hz_lt k) r
    convert hs using 1
    · ext ℓ
      rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ hterm k
  have hℓ0 : (r - 1) * ∑ k : Fin N, (-z k) ^ 1 = 0 := by
    have hz_sum : ∑ k : Fin N, z k = 0 := by
      have happly_sum : ∑ k : Fin N, applyMat Umat (x₀ k) = 0 := by
        have hlin :
            ∀ s : Finset (Fin N),
              ∑ k ∈ s, applyMat Umat (x₀ k) = applyMat Umat (∑ k ∈ s, x₀ k) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [applyMat_def]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, applyMat_add]
        rw [hlin, hx₀_sum]
        ext i
        simp
      simp only [z, ← inner_sum, happly_sum, inner_zero_right]
    simp [pow_one, Finset.sum_neg_distrib, hz_sum]
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum_k
  rw [Finset.sum_range_one, hℓ0, sub_zero] at hshift
  have hscale := hshift.mul_left ((N : 𝕜)⁻¹)
  have hN_ne : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hlhs :
      (N : 𝕜)⁻¹ *
          ∑ k : Fin N, (inner 𝕜 b (mobiusTransformVec (wsPolarFactor b * Umat) b (x₀ k)) - r) =
        inner 𝕜 b
            (kuramotoOrderParamVec fun k ↦ mobiusTransformVec (wsPolarFactor b * Umat) b (x₀ k)) -
          r := by
    rw [kuramotoOrderParamVec_def, inner_smul_right, inner_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  rw [hlhs] at hscale
  have hrhs :
      (∑' ℓ : ℕ, (N : 𝕜)⁻¹ * ((r - 1) * ∑ k : Fin N, (-z k) ^ (ℓ + 1 + 1))) =
        (r - 1) *
          ∑' ℓ : ℕ, (-1 : 𝕜) ^ (ℓ + 2) * ((N : 𝕜)⁻¹ * ∑ k : Fin N, z k ^ (ℓ + 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ ?_
    have hpow : ∀ k : Fin N, (-z k) ^ (ℓ + 1 + 1) = (-1 : 𝕜) ^ (ℓ + 2) * z k ^ (ℓ + 2) := by
      intro k
      rw [neg_eq_neg_one_mul, mul_pow]
    simp_rw [hpow, ← Finset.mul_sum]
    ring
  exact sub_eq_iff_eq_add'.mp (hscale.tsum_eq.symm.trans hrhs)

/-- Vanishing of positive-harmonic phase averages on the unit circle (`append:order_parameter`,
line 601). -/
theorem circle_integral_exp_mul_pow_succ_eq_zero (z : ℂ) (ℓ : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * (θ : ℂ)) * z) ^ (ℓ + 1)) = 0 := by
  let c : ℂ := ((ℓ + 1 : ℕ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ℓ)) Complex.I_ne_zero
  have hfn :
      (fun θ : ℝ ↦ (Complex.exp (Complex.I * (θ : ℂ)) * z) ^ (ℓ + 1)) =
        fun θ : ℝ ↦ z ^ (ℓ + 1) * Complex.exp (c * (θ : ℂ)) := by
    ext θ
    rw [mul_pow, mul_comm _ (z ^ (ℓ + 1)), ← Complex.exp_nat_mul]
    congr 2
    dsimp [c]
    push_cast
    ring
  rw [hfn, intervalIntegral.integral_const_mul]
  have hderiv :
      ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
        (c⁻¹ * (Complex.exp (c * (θ : ℂ)) * (c * 1))) θ :=
      (h1.cexp).const_mul c⁻¹
    convert h2 using 1
    field_simp [hc]
  have hint :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * (θ : ℂ))) =
        c⁻¹ * Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) - c⁻¹ * Complex.exp (c * (0 : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi))
  have hexp2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : c * ((2 * Real.pi : ℝ) : ℂ) = ((ℓ + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]
      push_cast
      ring
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  rw [hint, hexp2pi, mul_zero, Complex.exp_zero, sub_self, mul_zero]

/-- Complex Ott-Antonsen inner-product identity (`eq:order_complex`): when all positive moments
$C_\ell$ ($\ell \ge 1$) vanish, $\langle \mathbf{b}, \mathbf{m} \rangle = \|\mathbf{b}\|^2$. -/
theorem inner_complex_order_param_of_moments_vanish {M : ℕ}
    (b m : EuclideanSpace ℂ (Fin M)) (C : ℕ → ℂ)
    (hC : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ = 0)
    (hbm : inner ℂ b m =
      ((‖b‖ ^ 2 : ℝ) : ℂ) +
        (((‖b‖ ^ 2 : ℝ) : ℂ) - 1) * ∑' ℓ : ℕ, (-1 : ℂ) ^ (ℓ + 2) * C (ℓ + 2)) :
    inner ℂ b m = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  have hzero : (∑' ℓ : ℕ, (-1 : ℂ) ^ (ℓ + 2) * C (ℓ + 2)) = 0 := by
    simp [hC]
  rw [hbm, hzero, mul_zero, add_zero]

/-- Complex order-parameter coincidence (`eq:order_complex`): when $\langle \mathbf{b},
\mathbf{m} \rangle = \|\mathbf{b}\|^2$ and $\mathbf{m}$ is parallel to $\mathbf{b} \ne 0$,
$\mathbf{m} = \mathbf{b}$. -/
theorem complex_order_param_eq_of_parallel {M : ℕ}
    {b m : EuclideanSpace ℂ (Fin M)} (hb : b ≠ 0)
    (hpar : ∃ c : ℂ, m = c • b)
    (hbm : inner ℂ b m = ((‖b‖ ^ 2 : ℝ) : ℂ)) :
    m = b := by
  rcases hpar with ⟨c, rfl⟩
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at hbm
  have hnorm_ne : ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hc : c = 1 := mul_right_cancel₀ hnorm_ne (by simpa using hbm)
  rw [hc, one_smul]

private lemma pochhammer_half_div_nonneg_and_le_one {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((M : ℝ) / 2) ∧
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((M : ℝ) / 2) ≤ 1 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← div_mul_div_comm]
    have hM_ge : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    have hnum_pos : 0 < (1 / 2 : ℝ) + (k : ℝ) := by positivity
    have hden_pos : 0 < (M : ℝ) / 2 + (k : ℝ) := by linarith
    have hratio_nonneg : 0 ≤ ((1 / 2 : ℝ) + (k : ℝ)) / ((M : ℝ) / 2 + (k : ℝ)) :=
      div_nonneg hnum_pos.le hden_pos.le
    have hratio_le : ((1 / 2 : ℝ) + (k : ℝ)) / ((M : ℝ) / 2 + (k : ℝ)) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    refine ⟨mul_nonneg ih.1 hratio_nonneg, ?_⟩
    calc
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((M : ℝ) / 2) *
          (((1 / 2 : ℝ) + (k : ℝ)) / ((M : ℝ) / 2 + (k : ℝ)))
          ≤ 1 * (((1 / 2 : ℝ) + (k : ℝ)) / ((M : ℝ) / 2 + (k : ℝ))) :=
            mul_le_mul_of_nonneg_right ih.2 hratio_nonneg
      _ = ((1 / 2 : ℝ) + (k : ℝ)) / ((M : ℝ) / 2 + (k : ℝ)) := one_mul _
      _ ≤ 1 := hratio_le

/-- Gamma-Pochhammer ratio identity (`append:order_parameter`, line 590): for every $M \ge 2$ and
$k \in \mathbb{N}$,
$\frac{\Gamma(1/2 + k)\,\Gamma(M/2)}{\sqrt{\pi}\,\Gamma(M/2 + k)} = \frac{(1/2)_k}{(M/2)_k}$. -/
theorem gamma_ratio_eq_pochhammer {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    (Real.Gamma (1 / 2 + (k : ℝ)) * Real.Gamma ((M : ℝ) / 2)) /
        (Real.sqrt Real.pi * Real.Gamma ((M : ℝ) / 2 + (k : ℝ))) =
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((M : ℝ) / 2) := by
  have hhalf_pos : ∀ j : ℕ, (1 / 2 : ℝ) ≠ -(j : ℝ) := fun j ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hM2_pos : ∀ j : ℕ, (M : ℝ) / 2 ≠ -(j : ℝ) := fun j ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 :
      Real.Gamma (1 / 2 + (k : ℝ)) / Real.Gamma (1 / 2) =
        (ascPochhammer ℝ k).eval (1 / 2 : ℝ) :=
    Real.Gamma_add_nat_div_Gamma_eq (1 / 2) hhalf_pos
  have h2 :
      Real.Gamma ((M : ℝ) / 2 + (k : ℝ)) / Real.Gamma ((M : ℝ) / 2) =
        (ascPochhammer ℝ k).eval ((M : ℝ) / 2) :=
    Real.Gamma_add_nat_div_Gamma_eq ((M : ℝ) / 2) hM2_pos
  have hGhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hGhalf_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGM_ne : Real.Gamma ((M : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGMk_ne : Real.Gamma ((M : ℝ) / 2 + (k : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  rw [← hGhalf, ← h1, ← h2]
  field_simp [hGhalf_ne, hGM_ne, hGMk_ne]

/-- Telescoping hypergeometric series identity (`append:order_parameter`, lines 596–597)
expressing `realOrderScale s M` via the Pochhammer ratio series for every $M \ge 2$ and
$s \in (-1, 1)$. -/
theorem realOrderScale_eq_telescoping_series {M : ℕ} (hM : 2 ≤ M)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    1 + (s - 1) *
        ∑' k : ℕ,
          ((ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) /
            (ascPochhammer ℝ (k + 1)).eval ((M : ℝ) / 2)) * s ^ k =
      realOrderScale s M := by
  set a : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((M : ℝ) / 2)
  have hs_norm : ‖s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    exact hs
  have ha_sum : Summable (fun k : ℕ ↦ a k * s ^ k) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg s) hs_norm) fun k ↦ ?_
    have hb := pochhammer_half_div_nonneg_and_le_one hM k
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg s) k) hb.2
  have ha_succ_sum : Summable (fun k : ℕ ↦ a (k + 1) * s ^ k) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (norm_nonneg s) hs_norm) fun k ↦ ?_
    have hb := pochhammer_half_div_nonneg_and_le_one hM (k + 1)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg s) k) hb.2
  have ha0 : a 0 = 1 := by simp [a]
  have hteles :
      1 + s * ∑' k : ℕ, a (k + 1) * s ^ k = ∑' k : ℕ, a k * s ^ k := by
    rw [ha_sum.tsum_eq_zero_add, ha0, pow_zero, mul_one, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ']
    ring
  have hdiff_sum :
      1 + (s - 1) * ∑' k : ℕ, a (k + 1) * s ^ k =
        ∑' k : ℕ, (a k - a (k + 1)) * s ^ k := by
    have hsplit :
        1 + (s - 1) * ∑' k : ℕ, a (k + 1) * s ^ k =
          (1 + s * ∑' k : ℕ, a (k + 1) * s ^ k) - ∑' k : ℕ, a (k + 1) * s ^ k := by ring
    rw [hsplit, hteles, ← ha_sum.tsum_sub ha_succ_sum]
    refine tsum_congr fun k ↦ ?_
    ring
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := by linarith
  have hcoeff :
      ∀ k : ℕ,
        a k - a (k + 1) =
          (((M : ℝ) - 1) / (M : ℝ)) *
            ((Nat.factorial k : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
              (ascPochhammer ℝ k).eval (1 : ℝ) *
              ((ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2))⁻¹) := by
    intro k
    have hQ_ne : (ascPochhammer ℝ k).eval ((M : ℝ) / 2) ≠ 0 := by
      have hpos : 0 < (ascPochhammer ℝ k).eval ((M : ℝ) / 2) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval]
          exact mul_pos ih (by linarith)
      exact hpos.ne'
    have hstep_ne : (M : ℝ) / 2 + (k : ℝ) ≠ 0 := by linarith
    have hQ_shift :
        (ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2) * ((M : ℝ) / 2) =
          (ascPochhammer ℝ k).eval ((M : ℝ) / 2) * ((M : ℝ) / 2 + (k : ℝ)) := by
      have h1 :
          (ascPochhammer ℝ (k + 1)).eval ((M : ℝ) / 2) =
            ((M : ℝ) / 2) * (ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        congr 2
        ring
      have h2 :
          (ascPochhammer ℝ (k + 1)).eval ((M : ℝ) / 2) =
            (ascPochhammer ℝ k).eval ((M : ℝ) / 2) * ((M : ℝ) / 2 + (k : ℝ)) :=
        ascPochhammer_succ_eval k ((M : ℝ) / 2)
      linarith
    have hQ2_ne : (ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hQ_shift
      exact mul_ne_zero hQ_ne hstep_ne hQ_shift.symm
    have hP1 : (ascPochhammer ℝ k).eval (1 : ℝ) = (Nat.factorial k : ℝ) :=
      ascPochhammer_eval_one ℝ k
    have hfact_ne : (Nat.factorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    set P := (ascPochhammer ℝ k).eval (1 / 2 : ℝ)
    set Q := (ascPochhammer ℝ k).eval ((M : ℝ) / 2)
    set Q2 := (ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2)
    dsimp [a]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, hP1]
    change P / Q - P * (1 / 2 + (k : ℝ)) / (Q * ((M : ℝ) / 2 + (k : ℝ))) =
      (((M : ℝ) - 1) / (M : ℝ)) *
        ((Nat.factorial k : ℝ)⁻¹ * P * (Nat.factorial k : ℝ) * Q2⁻¹)
    rw [mul_right_comm _ P _, inv_mul_cancel₀ hfact_ne, one_mul, ← div_eq_mul_inv,
      div_mul_div_comm, div_sub_div _ _ hQ_ne (mul_ne_zero hQ_ne hstep_ne),
      div_eq_div_iff (mul_ne_zero hQ_ne (mul_ne_zero hQ_ne hstep_ne))
        (mul_ne_zero hM_ne hQ2_ne)]
    linear_combination ((M : ℝ) - 1) * P * Q * hQ_shift
  rw [hdiff_sum, realOrderScale_def, ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [hcoeff k, smul_eq_mul]
  ring

/-- Hypergeometric transformation identity (`append:order_parameter`, lines 596–597):
$1 + \frac{s - 1}{M}\,{}_2F_1(1, \frac{3}{2}; \frac{M + 2}{2}; s) = h(s, M)$ for all $M \ge 2$
and $s \in (-1, 1)$. -/
theorem realOrderScale_eq_one_add_hypergeometric {M : ℕ} (hM : 2 ≤ M)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    1 + ((s - 1) / (M : ℝ)) * ₂F₁ (1 : ℝ) (3 / 2 : ℝ) (((M : ℝ) + 2) / 2) s =
      realOrderScale s M := by
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := by linarith
  have hQ2_ne : ∀ j : ℕ, (ascPochhammer ℝ j).eval (((M : ℝ) + 2) / 2) ≠ 0 := by
    intro j
    have hpos : 0 < (ascPochhammer ℝ j).eval (((M : ℝ) + 2) / 2) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ascPochhammer_succ_eval]
        exact mul_pos ih (by linarith)
    exact hpos.ne'
  have hterm :
      ∀ k : ℕ,
        ((s - 1) / (M : ℝ)) *
            (((Nat.factorial k : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (1 : ℝ) *
              (ascPochhammer ℝ k).eval (3 / 2 : ℝ) *
              ((ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2))⁻¹) • s ^ k) =
          (s - 1) *
            (((ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) /
              (ascPochhammer ℝ (k + 1)).eval ((M : ℝ) / 2)) * s ^ k) := by
    intro k
    have hP1 : (ascPochhammer ℝ k).eval (1 : ℝ) = (Nat.factorial k : ℝ) :=
      ascPochhammer_eval_one ℝ k
    have hnum :
        (ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) =
          (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (3 / 2 : ℝ) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      congr 2
      ring
    have hden :
        (ascPochhammer ℝ (k + 1)).eval ((M : ℝ) / 2) =
          ((M : ℝ) / 2) * (ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2) := by
      rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      congr 2
      ring
    have hfact_ne : (Nat.factorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hQ2k : (ascPochhammer ℝ k).eval (((M : ℝ) + 2) / 2) ≠ 0 := hQ2_ne k
    rw [hP1, hnum, hden, smul_eq_mul]
    field_simp [hM_ne, hfact_ne, hQ2k]
  rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  simp_rw [hterm]
  rw [tsum_mul_left]
  exact realOrderScale_eq_telescoping_series hM hs

/-- Real order-parameter inner-product identity (`eq:order_real`): combining the moment expansion
(`eq_append:b_m`) with the odd-moment vanishing and Beta-moment formula gives
$\langle \mathbf{b}, \mathbf{m} \rangle = h(\|\mathbf{b}\|^2, M)\,\|\mathbf{b}\|^2$. -/
theorem inner_real_order_param_of_moments {M : ℕ} (hM : 2 ≤ M)
    (b m : EuclideanSpace ℝ (Fin M)) (hb : ‖b‖ < 1) (C : ℕ → ℝ)
    (hC_odd : ∀ k : ℕ, C (2 * k + 3) = 0)
    (hC_even : ∀ k : ℕ,
      C (2 * k + 2) =
        ‖b‖ ^ (2 * k + 2) *
          ((ascPochhammer ℝ (k + 1)).eval (1 / 2 : ℝ) /
            (ascPochhammer ℝ (k + 1)).eval ((M : ℝ) / 2)))
    (hbm : inner ℝ b m =
      ‖b‖ ^ 2 + (‖b‖ ^ 2 - 1) * ∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 2) * C (ℓ + 2)) :
    inner ℝ b m = realOrderScale (‖b‖ ^ 2) M * inner ℝ b b := by
  set s := ‖b‖ ^ 2
  set a : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((M : ℝ) / 2)
  have hs_mem : s ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨by nlinarith [norm_nonneg b], by nlinarith [norm_nonneg b]⟩
  have htsum_eq :
      (∑' ℓ : ℕ, (-1 : ℝ) ^ (ℓ + 2) * C (ℓ + 2)) =
        s * ∑' k : ℕ, a (k + 1) * s ^ k := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun k₁ k₂ h ↦ by
      dsimp at h
      omega
    have hsupp :
        Function.support (fun ℓ : ℕ ↦ (-1 : ℝ) ^ (ℓ + 2) * C (ℓ + 2)) ⊆
          Set.range (fun k : ℕ ↦ 2 * k) := by
      intro ℓ hℓ
      rw [Function.mem_support] at hℓ
      refine ⟨ℓ / 2, ?_⟩
      by_cases hpar : ℓ % 2 = 0
      · dsimp
        omega
      · exfalso
        apply hℓ
        have hidx : ℓ + 2 = 2 * (ℓ / 2) + 3 := by omega
        rw [hidx, hC_odd (ℓ / 2), mul_zero]
    rw [← Function.Injective.tsum_eq hinj hsupp, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hneg : (-1 : ℝ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    have hpow : ‖b‖ ^ (2 * k + 2) = s * s ^ k := by
      dsimp [s]
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, pow_succ']
    rw [hneg, one_mul, hC_even k, hpow]
    dsimp [a]
    ring
  rw [hbm, real_inner_self_eq_norm_sq, htsum_eq]
  have htel := realOrderScale_eq_telescoping_series hM hs_mem
  calc
    s + (s - 1) * (s * ∑' k : ℕ, a (k + 1) * s ^ k)
        = (1 + (s - 1) * ∑' k : ℕ, a (k + 1) * s ^ k) * s := by ring
    _ = realOrderScale s M * s := by rw [htel]

/-- Real order-parameter formula (`eq:order_real`): when $\langle \mathbf{b}, \mathbf{m}
\rangle = h(\|\mathbf{b}\|^2, M)\,\langle \mathbf{b}, \mathbf{b} \rangle$ and $\mathbf{m}$
is parallel to $\mathbf{b} \ne 0$, $\mathbf{m} = h(\|\mathbf{b}\|^2, M)\,\mathbf{b}$. -/
theorem real_order_param_eq_of_parallel {M : ℕ}
    {b m : EuclideanSpace ℝ (Fin M)} (hb : b ≠ 0)
    (hpar : ∃ c : ℝ, m = c • b)
    (hbm : inner ℝ b m = realOrderScale (‖b‖ ^ 2) M * inner ℝ b b) :
    m = realOrderScale (‖b‖ ^ 2) M • b := by
  rcases hpar with ⟨c, rfl⟩
  rw [inner_smul_right] at hbm
  have hbb_ne : inner ℝ b b ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hc : c = realOrderScale (‖b‖ ^ 2) M := mul_right_cancel₀ hbb_ne hbm
  rw [hc]

private lemma sin_pow_integral_pos (m : ℕ) :
    0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m := by
  refine intervalIntegral.integral_pos Real.pi_pos
    (Real.continuous_sin.pow m).continuousOn
    (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_mem_Icc (Set.Ioc_subset_Icc_self hθ)) m)
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  simp

private lemma cos_sin_pow_recurrence (k m : ℕ) :
    ((2 * k + m + 2 : ℕ) : ℝ) *
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k + 2) * Real.sin θ ^ m) =
      ((2 * k + 1 : ℕ) : ℝ) *
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) * Real.sin θ ^ m) := by
  let F : ℝ → ℝ := fun θ ↦ Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ (m + 1)
  let F' : ℝ → ℝ := fun θ ↦
    ((2 * k + m + 2 : ℕ) : ℝ) * (Real.cos θ ^ (2 * k + 2) * Real.sin θ ^ m) -
      ((2 * k + 1 : ℕ) : ℝ) * (Real.cos θ ^ (2 * k) * Real.sin θ ^ m)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (F' θ) θ := by
    intro θ _
    have hcos : HasDerivAt (fun t ↦ Real.cos t ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * k) * (-Real.sin θ)) θ := by
      simpa using (Real.hasDerivAt_cos θ).fun_pow (2 * k + 1)
    have hsin : HasDerivAt (fun t ↦ Real.sin t ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * Real.sin θ ^ m * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).fun_pow (m + 1)
    have hprod := hcos.mul hsin
    have hval :
        ((2 * k + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * k) * (-Real.sin θ) * Real.sin θ ^ (m + 1) +
          Real.cos θ ^ (2 * k + 1) * (((m + 1 : ℕ) : ℝ) * Real.sin θ ^ m * Real.cos θ) =
        F' θ := by
      dsimp [F']
      push_cast
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq θ
      calc
        (2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * (-Real.sin θ) * Real.sin θ ^ (m + 1) +
            Real.cos θ ^ (2 * k + 1) * (((m : ℝ) + 1) * Real.sin θ ^ m * Real.cos θ)
            = -(2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * Real.sin θ ^ m * Real.sin θ ^ 2 +
                ((m : ℝ) + 1) * Real.cos θ ^ (2 * k + 2) * Real.sin θ ^ m := by
              rw [pow_succ' (Real.sin θ) m, pow_succ' (Real.cos θ) (2 * k),
                show 2 * k + 2 = 2 * k + 1 + 1 by ring, pow_succ' (Real.cos θ) (2 * k + 1)]
              ring
        _ = -(2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * Real.sin θ ^ m * (1 - Real.cos θ ^ 2) +
              ((m : ℝ) + 1) * Real.cos θ ^ (2 * k + 2) * Real.sin θ ^ m := by
              rw [hsin2]
        _ = (2 * (k : ℝ) + (m : ℝ) + 2) * (Real.cos θ ^ (2 * k + 2) * Real.sin θ ^ m) -
              (2 * (k : ℝ) + 1) * (Real.cos θ ^ (2 * k) * Real.sin θ ^ m) := by
              rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring, pow_succ' (Real.cos θ) (2 * k + 1),
                pow_succ' (Real.cos θ) (2 * k)]
              ring
    rwa [hval] at hprod
  have hcont : Continuous F' := by
    dsimp [F']
    fun_prop
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Real.pi)
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F Real.pi = 0 := by simp [F]
  rw [hFpi, hF0, sub_zero] at hint
  have hint1 : IntervalIntegrable
      (fun θ ↦ ((2 * k + m + 2 : ℕ) : ℝ) * (Real.cos θ ^ (2 * k + 2) * Real.sin θ ^ m))
      volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ ↦ ((2 * k + 1 : ℕ) : ℝ) * (Real.cos θ ^ (2 * k) * Real.sin θ ^ m))
      volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint
  linarith

/-- Trigonometric Beta-moment ratio formula (`eq_append:C-l`, line 590): for every $M \ge 2$ and
$k \in \mathbb{N}$,
$\frac{\int_0^\pi \cos^{2k}\theta \sin^{M-2}\theta\,d\theta}
{\int_0^\pi \sin^{M-2}\theta\,d\theta} = \frac{(1/2)_k}{(M/2)_k}$. -/
theorem integral_cos_pow_two_mul_sin_pow_div {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) * Real.sin θ ^ (M - 2)) /
        (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (M - 2)) =
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((M : ℝ) / 2) := by
  set I0 := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (M - 2)
  have hI0_ne : I0 ≠ 0 := (sin_pow_integral_pos (M - 2)).ne'
  induction k with
  | zero =>
    simp [I0, div_self hI0_ne]
  | succ k ih =>
    have hrec := cos_sin_pow_recurrence k (M - 2)
    have hM_cast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := Nat.cast_sub hM
    have hstep1 : ((2 * k + (M - 2) + 2 : ℕ) : ℝ) = 2 * ((M : ℝ) / 2 + (k : ℝ)) := by
      push_cast
      rw [hM_cast]
      ring
    have hstep2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (1 / 2 + (k : ℝ)) := by
      push_cast
      ring
    have hM_ge : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    have hden_ne : (M : ℝ) / 2 + (k : ℝ) ≠ 0 := by linarith
    have hmul_eq :
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (k + 1)) * Real.sin θ ^ (M - 2)) =
          ((1 / 2 + (k : ℝ)) / ((M : ℝ) / 2 + (k : ℝ))) *
            (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) * Real.sin θ ^ (M - 2)) := by
      have hrec' :
          (2 * ((M : ℝ) / 2 + (k : ℝ))) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (k + 1)) * Real.sin θ ^ (M - 2)) =
            (2 * (1 / 2 + (k : ℝ))) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) * Real.sin θ ^ (M - 2)) := by
        simpa only [Nat.mul_add, Nat.mul_one, hstep1, hstep2] using hrec
      field_simp [hden_ne]
      linarith
    rw [hmul_eq, mul_div_assoc, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      div_mul_div_comm]
    ring

/-- Odd-power trigonometric spherical moment vanishing (`eq_append:C-l`, line 590):
$\int_0^\pi \cos^{2k+1}\theta \sin^{M-2}\theta\,d\theta = 0$ for all $M, k \in \mathbb{N}$. -/
theorem integral_cos_pow_odd_mul_sin_pow_eq_zero (M k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ (M - 2)) = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
    (fun θ ↦ Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ (M - 2)) Real.pi
  rw [sub_self, sub_zero] at hsub
  have hneg :
      (∫ x in (0 : ℝ)..Real.pi,
          Real.cos (Real.pi - x) ^ (2 * k + 1) * Real.sin (Real.pi - x) ^ (M - 2)) =
        -(∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * k + 1) * Real.sin x ^ (M - 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Real.cos_pi_sub, Real.sin_pi_sub, Odd.neg_pow ⟨k, rfl⟩]
    ring
  linarith

end Papers.arxiv_2306_13616
