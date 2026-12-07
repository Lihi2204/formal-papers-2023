module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Fotopoulos, Nikos I. Karachalios,
   Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas, "The discrete nonlinear
   Schr\"odinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero
   boundary conditions and its finite dimensional approximations", arXiv:2312.03683 (v3),
   https://arxiv.org/abs/2312.03683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2312_03683.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2312_03683.PlaneWaves

/-!
# Linear Modulational Instability Analysis

Formalization of Subsection 3.1 (Linear Modulational Instability analysis of the constant-amplitude
plane wave) of Fotopoulos–Karachalios–Koukouloyannis–Kyriazopoulos–Vetas (`arXiv:2312.03683v3`).
All results are proved under standard Lean axioms.

## Main results

- `miLinearEq1`, `miLinearEq2`, `mi_linearization_deriv`: linearization around the
  constant-amplitude plane wave `A_* exp(i (q x_n - ω̃ t))`.
- `miLambda`, `miGamma`, `miSystemMatrix`, `mi_harmonic_mode_system`, `miSystemMatrix_det`,
  `mi_det_eq_zero_iff`: harmonic perturbation reduction and MI dispersion quadratic.
- `mi_exists_pos_im_root_iff`, `mi_instability_criterion_iff`, `mi_witness_formula_counterexample`,
  `mi_root_im_nonpos_of_cos_nonpos`, `mi_root_im_neg_of_gamma_neg`, `mi_zero_mode_roots`:
  complex-root growth characterization, instability criterion `cos(h q) > 0`, counterexample to the
  prose witness formula for `Q^*`, and damping/stability corollaries.
-/

public section

namespace Papers.arxiv_2312_03683

open scoped BigOperators ComplexConjugate Matrix

private lemma cexp_I_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma cexp_neg_I_ofReal (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]

private lemma real_cos_eq_one_sub_two_sin_sq_half (θ : ℝ) :
    Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (θ / 2)
  have h2 : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h3 : 2 * (θ / 2) = θ := by ring
  rw [h3, h2] at h1
  linarith

private lemma cexp_add_cexp_neg_sub_two (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - 2 + Complex.exp (-(Complex.I * (θ : ℂ))) =
      -((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  rw [cexp_I_ofReal, cexp_neg_I_ofReal]
  have hcos : (Real.cos θ : ℂ) = 1 - 2 * (Real.sin (θ / 2) : ℂ) ^ 2 := by
    exact_mod_cast real_cos_eq_one_sub_two_sin_sq_half θ
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination 2 * hcos

private lemma cexp_sub_cexp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [cexp_I_ofReal, cexp_neg_I_ofReal]; ring

/-! ### Linearization Around the Constant-Amplitude Plane Wave -/

/-- First linearized perturbation equation (real part of the gauge-rotated linearization) around
the constant-amplitude plane wave `A_* exp(i θ_n(t))`. -/
noncomputable def miLinearEq1 {N : ℕ} (k h q Astar : ℝ)
    (b ψ ψ' : ZMod N → ℝ) (n : ZMod N) : ℝ :=
  -Astar * ψ' n - k * Astar * (ψ (n + 1) - ψ (n - 1)) * Real.sin (h * q) +
    k * (b (n + 1) - 2 * b n + b (n - 1)) * Real.cos (h * q) +
    2 * Astar ^ 2 * b n

lemma miLinearEq1_def {N : ℕ} (k h q Astar : ℝ) (b ψ ψ' : ZMod N → ℝ) (n : ZMod N) :
    miLinearEq1 k h q Astar b ψ ψ' n =
      -Astar * ψ' n - k * Astar * (ψ (n + 1) - ψ (n - 1)) * Real.sin (h * q) +
        k * (b (n + 1) - 2 * b n + b (n - 1)) * Real.cos (h * q) +
        2 * Astar ^ 2 * b n := by rfl

/-- Second linearized perturbation equation (imaginary part of the gauge-rotated linearization)
around the constant-amplitude plane wave `A_* exp(i θ_n(t))`. -/
noncomputable def miLinearEq2 {N : ℕ} (k δ h q Astar : ℝ)
    (b b' ψ : ZMod N → ℝ) (n : ZMod N) : ℝ :=
  b' n + k * Astar * (ψ (n + 1) - 2 * ψ n + ψ (n - 1)) * Real.cos (h * q) +
    k * (b (n + 1) - b (n - 1)) * Real.sin (h * q) -
    2 * δ * Astar ^ 2 * b n

lemma miLinearEq2_def {N : ℕ} (k δ h q Astar : ℝ) (b b' ψ : ZMod N → ℝ) (n : ZMod N) :
    miLinearEq2 k δ h q Astar b b' ψ n =
      b' n + k * Astar * (ψ (n + 1) - 2 * ψ n + ψ (n - 1)) * Real.cos (h * q) +
        k * (b (n + 1) - b (n - 1)) * Real.sin (h * q) -
        2 * δ * Astar ^ 2 * b n := by rfl

/-- Linearization around the constant-amplitude plane wave `A_* exp(i (q x_n - ω̃ t))`:
for the perturbed field `u_n(ε) = (A_* + ε b_n) exp(i (θ_n + ε ψ_n))` with time derivative
`(ε ḃ_n + i (A_* + ε b_n)(-ω̃ + ε ψ̇_n)) exp(i (θ_n + ε ψ_n))`, the `ε`-derivative at `ε = 0` of
the gauge-rotated DNLS residual equals `miLinearEq1 + i * miLinearEq2` (and hence vanishes iff
both equations of the linearized system hold). -/
theorem mi_linearization_deriv {N : ℕ} [NeZero N] {k γ δ L Astar : ℝ}
    (hL : L ≠ 0) (hbal : γ + δ * Astar ^ 2 = 0) (K : ℕ) (t : ℝ)
    (b b' ψ ψ' : ZMod N → ℝ) (n : ZMod N) :
    (let h := 2 * L / (N : ℝ)
    let q := (K : ℝ) * Real.pi / L
    let ω := planeWaveDispFreq k h q Astar
    let θ : ZMod N → ℝ := fun m ↦ q * latticeCoord L m - ω * t
    let u : ℝ → ZMod N → ℂ := fun ε m ↦
      ((Astar + ε * b m : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ m + ε * ψ m : ℝ) : ℂ))
    let du : ℝ → ZMod N → ℂ := fun ε m ↦
      (((ε * b' m : ℝ) : ℂ) +
        ((Astar + ε * b m : ℝ) : ℂ) * Complex.I * ((-ω + ε * ψ' m : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ m + ε * ψ m : ℝ) : ℂ))
    let res : ℝ → ℂ := fun ε ↦
      Complex.exp (-(Complex.I * ((θ n + ε * ψ n : ℝ) : ℂ))) *
        (Complex.I * du ε n +
          (k : ℂ) * (u ε (n + 1) - 2 * u ε n + u ε (n - 1)) +
          cubicNL (u ε n) -
          Complex.I * (γ : ℂ) * u ε n -
          Complex.I * (δ : ℂ) * cubicNL (u ε n))
    HasDerivAt res
      (((miLinearEq1 k h q Astar b ψ ψ' n : ℝ) : ℂ) +
        Complex.I * ((miLinearEq2 k δ h q Astar b b' ψ n : ℝ) : ℂ)) 0 ∧
    (deriv res 0 = 0 ↔
      miLinearEq1 k h q Astar b ψ ψ' n = 0 ∧ miLinearEq2 k δ h q Astar b b' ψ n = 0)) := by
  intro h q ω θ u du res
  have hshift_p : Complex.exp (Complex.I * ((θ (n + 1) - θ n : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((q * h : ℝ) : ℂ)) := by
    have hsub_arg : Complex.I * ((θ (n + 1) - θ n : ℝ) : ℂ) =
        Complex.I * ((q * latticeCoord L (n + 1) : ℝ) : ℂ) -
          Complex.I * ((q * latticeCoord L n : ℝ) : ℂ) := by
      dsimp only [θ]; push_cast; ring
    rw [hsub_arg, Complex.exp_sub, cexp_I_mul_latticeCoord_add_one hL K n,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hshift_m : Complex.exp (Complex.I * ((θ (n - 1) - θ n : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((q * h : ℝ) : ℂ))) := by
    have hsub_arg : Complex.I * ((θ (n - 1) - θ n : ℝ) : ℂ) =
        Complex.I * ((q * latticeCoord L (n - 1) : ℝ) : ℂ) -
          Complex.I * ((q * latticeCoord L n : ℝ) : ℂ) := by
      dsimp only [θ]; push_cast; ring
    rw [hsub_arg, Complex.exp_sub, cexp_I_mul_latticeCoord_sub_one hL K n,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hres_eq : res = fun ε : ℝ ↦
      (((Astar + ε * b n) * (ω - ε * ψ' n) : ℝ) : ℂ) + Complex.I * ((ε * b' n : ℝ) : ℂ) +
      (k : ℂ) *
        (((Astar + ε * b (n + 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((q * h + ε * (ψ (n + 1) - ψ n) : ℝ) : ℂ)) -
          2 * ((Astar + ε * b n : ℝ) : ℂ) +
          ((Astar + ε * b (n - 1) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((-q * h + ε * (ψ (n - 1) - ψ n) : ℝ) : ℂ))) +
      (((Astar + ε * b n) ^ 3 : ℝ) : ℂ) -
      Complex.I * ((γ * (Astar + ε * b n) + δ * (Astar + ε * b n) ^ 3 : ℝ) : ℂ) := by
    ext ε
    set en := Complex.exp (Complex.I * ((θ n + ε * ψ n : ℝ) : ℂ))
    set eni := Complex.exp (-(Complex.I * ((θ n + ε * ψ n : ℝ) : ℂ)))
    have hcancel : eni * en = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hnorm : ‖u ε n‖ ^ 2 = (Astar + ε * b n) ^ 2 := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
    have hcub : eni * cubicNL (u ε n) = (((Astar + ε * b n) ^ 3 : ℝ) : ℂ) := by
      rw [cubicNL_def, hnorm]
      change eni * ((((Astar + ε * b n) ^ 2 : ℝ) : ℂ) * (((Astar + ε * b n : ℝ) : ℂ) * en)) = _
      have : eni * ((((Astar + ε * b n) ^ 2 : ℝ) : ℂ) * (((Astar + ε * b n : ℝ) : ℂ) * en)) =
          (((Astar + ε * b n) ^ 2 : ℝ) : ℂ) * ((Astar + ε * b n : ℝ) : ℂ) * (eni * en) := by ring
      rw [this, hcancel, mul_one]; push_cast; ring
    have hexp_p : eni * Complex.exp (Complex.I * ((θ (n + 1) + ε * ψ (n + 1) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((q * h + ε * (ψ (n + 1) - ψ n) : ℝ) : ℂ)) := by
      dsimp only [eni]; rw [← Complex.exp_add]
      have h1 : -(Complex.I * ((θ n + ε * ψ n : ℝ) : ℂ)) +
          Complex.I * ((θ (n + 1) + ε * ψ (n + 1) : ℝ) : ℂ) =
          Complex.I * ((θ (n + 1) - θ n : ℝ) : ℂ) +
            Complex.I * ((ε * (ψ (n + 1) - ψ n) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.exp_add, hshift_p, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_m : eni * Complex.exp (Complex.I * ((θ (n - 1) + ε * ψ (n - 1) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-q * h + ε * (ψ (n - 1) - ψ n) : ℝ) : ℂ)) := by
      dsimp only [eni]; rw [← Complex.exp_add]
      have h1 : -(Complex.I * ((θ n + ε * ψ n : ℝ) : ℂ)) +
          Complex.I * ((θ (n - 1) + ε * ψ (n - 1) : ℝ) : ℂ) =
          Complex.I * ((θ (n - 1) - θ n : ℝ) : ℂ) +
            Complex.I * ((ε * (ψ (n - 1) - ψ n) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.exp_add, hshift_m, ← Complex.exp_add]; congr 1; push_cast; ring
    have hdt : eni * (Complex.I * du ε n) =
        (((Astar + ε * b n) * (ω - ε * ψ' n) : ℝ) : ℂ) + Complex.I * ((ε * b' n : ℝ) : ℂ) := by
      change eni * (Complex.I * ((((ε * b' n : ℝ) : ℂ) +
        ((Astar + ε * b n : ℝ) : ℂ) * Complex.I * ((-ω + ε * ψ' n : ℝ) : ℂ)) * en)) = _
      have : eni * (Complex.I * ((((ε * b' n : ℝ) : ℂ) +
          ((Astar + ε * b n : ℝ) : ℂ) * Complex.I * ((-ω + ε * ψ' n : ℝ) : ℂ)) * en)) =
          Complex.I * (((ε * b' n : ℝ) : ℂ) +
            ((Astar + ε * b n : ℝ) : ℂ) * Complex.I * ((-ω + ε * ψ' n : ℝ) : ℂ)) *
            (eni * en) := by ring
      rw [this, hcancel, mul_one]; push_cast
      linear_combination ((Astar : ℂ) + (ε : ℂ) * (b n : ℂ)) *
        (-(ω : ℂ) + (ε : ℂ) * (ψ' n : ℂ)) * Complex.I_sq
    have hgl : eni * (Complex.I * (γ : ℂ) * u ε n) =
        Complex.I * ((γ * (Astar + ε * b n) : ℝ) : ℂ) := by
      change eni * (Complex.I * (γ : ℂ) * (((Astar + ε * b n : ℝ) : ℂ) * en)) = _
      have : eni * (Complex.I * (γ : ℂ) * (((Astar + ε * b n : ℝ) : ℂ) * en)) =
          Complex.I * (γ : ℂ) * ((Astar + ε * b n : ℝ) : ℂ) * (eni * en) := by ring
      rw [this, hcancel, mul_one]; push_cast; ring
    have hlap : eni * ((k : ℂ) * (u ε (n + 1) - 2 * u ε n + u ε (n - 1))) =
        (k : ℂ) *
          (((Astar + ε * b (n + 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((q * h + ε * (ψ (n + 1) - ψ n) : ℝ) : ℂ)) -
            2 * ((Astar + ε * b n : ℝ) : ℂ) +
            ((Astar + ε * b (n - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-q * h + ε * (ψ (n - 1) - ψ n) : ℝ) : ℂ))) := by
      dsimp only [u]
      calc
        eni * ((k : ℂ) * (((Astar + ε * b (n + 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ (n + 1) + ε * ψ (n + 1) : ℝ) : ℂ)) -
            2 * (((Astar + ε * b n : ℝ) : ℂ) * en) +
            ((Astar + ε * b (n - 1) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ (n - 1) + ε * ψ (n - 1) : ℝ) : ℂ))))
            = (k : ℂ) * (((Astar + ε * b (n + 1) : ℝ) : ℂ) *
                (eni * Complex.exp (Complex.I * ((θ (n + 1) + ε * ψ (n + 1) : ℝ) : ℂ))) -
              2 * ((Astar + ε * b n : ℝ) : ℂ) * (eni * en) +
              ((Astar + ε * b (n - 1) : ℝ) : ℂ) *
                (eni * Complex.exp (Complex.I * ((θ (n - 1) + ε * ψ (n - 1) : ℝ) : ℂ)))) := by
          ring
        _ = _ := by rw [hexp_p, hexp_m, hcancel, mul_one]
    change eni * (Complex.I * du ε n + (k : ℂ) * (u ε (n + 1) - 2 * u ε n + u ε (n - 1)) +
      cubicNL (u ε n) - Complex.I * (γ : ℂ) * u ε n - Complex.I * (δ : ℂ) * cubicNL (u ε n)) = _
    have hdist :
        eni * (Complex.I * du ε n + (k : ℂ) * (u ε (n + 1) - 2 * u ε n + u ε (n - 1)) +
          cubicNL (u ε n) - Complex.I * (γ : ℂ) * u ε n -
          Complex.I * (δ : ℂ) * cubicNL (u ε n)) =
        eni * (Complex.I * du ε n) +
          eni * ((k : ℂ) * (u ε (n + 1) - 2 * u ε n + u ε (n - 1))) +
          eni * cubicNL (u ε n) - eni * (Complex.I * (γ : ℂ) * u ε n) -
          Complex.I * (δ : ℂ) * (eni * cubicNL (u ε n)) := by ring
    rw [hdist, hdt, hlap, hcub, hgl]; push_cast; ring
  have hd_lin : ∀ a c : ℝ, HasDerivAt (fun ε : ℝ ↦ a + ε * c) c 0 := fun a c ↦ by
    simpa [Pi.add_def] using
      (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const c)
  have hd_t1 : HasDerivAt
      (fun ε : ℝ ↦ (((Astar + ε * b n) * (ω - ε * ψ' n) : ℝ) : ℂ) +
        Complex.I * ((ε * b' n : ℝ) : ℂ))
      (((b n * ω - Astar * ψ' n : ℝ) : ℂ) + Complex.I * ((b' n : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ (Astar + ε * b n) * (ω - ε * ψ' n))
        (b n * ω - Astar * ψ' n) 0 := by
      have hb : HasDerivAt (fun ε : ℝ ↦ ω - ε * ψ' n) (-ψ' n) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) ω).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const (ψ' n))
      convert (hd_lin Astar (b n)).fun_mul hb using 1; ring
    have h2 : HasDerivAt (fun ε : ℝ ↦ Complex.I * ((ε * b' n : ℝ) : ℂ))
        (Complex.I * ((b' n : ℝ) : ℂ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (b' n)).ofReal_comp).const_mul Complex.I
    exact h1.ofReal_comp.fun_add h2
  have hd_exp_term : ∀ (c d α : ℝ),
      HasDerivAt
        (fun ε : ℝ ↦ ((Astar + ε * c : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((α + ε * d : ℝ) : ℂ)))
        (((c : ℂ) + (Astar : ℂ) * (Complex.I * (d : ℂ))) *
          Complex.exp (Complex.I * (α : ℂ))) 0 := by
    intro c d α
    have h2 : HasDerivAt (fun ε : ℝ ↦ Complex.exp (Complex.I * ((α + ε * d : ℝ) : ℂ)))
        (Complex.exp (Complex.I * (α : ℂ)) * (Complex.I * (d : ℂ))) 0 := by
      simpa using (((hd_lin α d).ofReal_comp).const_mul Complex.I).cexp
    convert (hd_lin Astar c).ofReal_comp.fun_mul h2 using 1
    simp only [zero_mul, add_zero]; ring
  have hd_lap := (((hd_exp_term (b (n + 1)) (ψ (n + 1) - ψ n) (q * h)).fun_sub
      (((hd_lin Astar (b n)).ofReal_comp).const_mul (2 : ℂ))).fun_add
      (hd_exp_term (b (n - 1)) (ψ (n - 1) - ψ n) (-q * h))).const_mul (k : ℂ)
  have hd_cub : HasDerivAt (fun ε : ℝ ↦ (((Astar + ε * b n) ^ 3 : ℝ) : ℂ))
      (((3 * Astar ^ 2 * b n : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ (Astar + ε * b n) ^ 3) (3 * Astar ^ 2 * b n) 0 := by
      convert (hd_lin Astar (b n)).pow 3 using 1; ring
    exact h1.ofReal_comp
  have hd_gl : HasDerivAt
      (fun ε : ℝ ↦ Complex.I * ((γ * (Astar + ε * b n) + δ * (Astar + ε * b n) ^ 3 : ℝ) : ℂ))
      (Complex.I * (((γ + 3 * δ * Astar ^ 2) * b n : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ γ * (Astar + ε * b n) + δ * (Astar + ε * b n) ^ 3)
        ((γ + 3 * δ * Astar ^ 2) * b n) 0 := by
      convert ((hd_lin Astar (b n)).const_mul γ).fun_add
        (((hd_lin Astar (b n)).pow 3).const_mul δ) using 1; ring
    exact h1.ofReal_comp.const_mul Complex.I
  have hres_deriv : HasDerivAt res
      (((miLinearEq1 k h q Astar b ψ ψ' n : ℝ) : ℂ) +
        Complex.I * ((miLinearEq2 k δ h q Astar b b' ψ n : ℝ) : ℂ)) 0 := by
    rw [hres_eq]
    convert ((hd_t1.fun_add hd_lap).fun_add hd_cub).fun_sub hd_gl using 1
    have hexp_pos : Complex.exp (Complex.I * ((q * h : ℝ) : ℂ)) =
        (Real.cos (h * q) : ℂ) + (Real.sin (h * q) : ℂ) * Complex.I := by
      rw [mul_comm q h, cexp_I_ofReal]
    have hexp_neg : Complex.exp (Complex.I * ((-q * h : ℝ) : ℂ)) =
        (Real.cos (h * q) : ℂ) - (Real.sin (h * q) : ℂ) * Complex.I := by
      rw [show Complex.I * ((-q * h : ℝ) : ℂ) = -(Complex.I * ((h * q : ℝ) : ℂ)) by
            push_cast; ring,
        cexp_neg_I_ofReal]
    rw [hexp_pos, hexp_neg, miLinearEq1_def, miLinearEq2_def]
    dsimp only [ω]; rw [planeWaveDispFreq_def]
    have hbal_c : (γ : ℂ) + (δ : ℂ) * (Astar : ℂ) ^ 2 = 0 := by exact_mod_cast hbal
    have hcos_c : (Real.cos (h * q) : ℂ) = 1 - 2 * (Real.sin (h * q / 2) : ℂ) ^ 2 := by
      exact_mod_cast real_cos_eq_one_sub_two_sin_sq_half (h * q)
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination
      (Complex.I * (b n : ℂ)) * hbal_c -
      (2 * (k : ℂ) * (b n : ℂ)) * hcos_c -
      ((k : ℂ) * (Astar : ℂ) * ((ψ (n + 1) : ℂ) - (ψ (n - 1) : ℂ)) *
        (Real.sin (h * q) : ℂ)) * Complex.I_sq
  refine ⟨hres_deriv, ?_⟩
  rw [hres_deriv.deriv]
  constructor
  · intro hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, zero_mul, one_mul, mul_zero,
      sub_zero, add_zero, zero_add] at hre him
    exact ⟨hre, him⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-! ### Harmonic Mode System and Dispersion Quadratic -/

/-- Doppler-shifted perturbation frequency `Λ = Ω - 2 k sin(h Q) sin(h q)` from the MI analysis. -/
noncomputable def miLambda (Ω : ℂ) (k h q Q : ℝ) : ℂ :=
  Ω - ((2 * k * Real.sin (h * Q) * Real.sin (h * q) : ℝ) : ℂ)

lemma miLambda_def (Ω : ℂ) (k h q Q : ℝ) :
    miLambda Ω k h q Q = Ω - ((2 * k * Real.sin (h * Q) * Real.sin (h * q) : ℝ) : ℂ) := by rfl

/-- Spatial modulation factor `Γ = 4 k sin²(h Q / 2) cos(h q)` from the MI analysis. -/
noncomputable def miGamma (k h q Q : ℝ) : ℝ :=
  4 * k * Real.sin (h * Q / 2) ^ 2 * Real.cos (h * q)

lemma miGamma_def (k h q Q : ℝ) :
    miGamma k h q Q = 4 * k * Real.sin (h * Q / 2) ^ 2 * Real.cos (h * q) := by rfl

/-- The `2 × 2` coefficient matrix of the harmonic perturbation system (3.34) acting on
`![ψ₀, b₀]`. -/
noncomputable def miSystemMatrix (Ω : ℂ) (k δ h q Q Astar : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![miLambda Ω k h q Q * (Astar : ℂ) * Complex.I,
      (-(miGamma k h q Q) + 2 * Astar ^ 2 : ℝ);
     -((Astar * miGamma k h q Q : ℝ) : ℂ) * Complex.I,
      miLambda Ω k h q Q - 2 * (δ : ℂ) * (Astar : ℂ) ^ 2 * Complex.I]

lemma miSystemMatrix_def (Ω : ℂ) (k δ h q Q Astar : ℝ) :
    miSystemMatrix Ω k δ h q Q Astar =
      !![miLambda Ω k h q Q * (Astar : ℂ) * Complex.I,
          (-(miGamma k h q Q) + 2 * Astar ^ 2 : ℝ);
         -((Astar * miGamma k h q Q : ℝ) : ℂ) * Complex.I,
          miLambda Ω k h q Q - 2 * (δ : ℂ) * (Astar : ℂ) ^ 2 * Complex.I] := by rfl

/-- Harmonic mode reduction (3.34): substituting `b_n(t) = b₀ exp(i (Q x_n - Ω t))` and
`ψ_n(t) = ψ₀ exp(i (Q x_n - Ω t))` (with `x_n = -L + n h`) into the complexified linearized
system (3.33) is equivalent to the `2 × 2` linear homogeneous system
`miSystemMatrix Ω k δ h q Q Astar *ᵥ ![ψ₀, b₀] = 0`. -/
theorem mi_harmonic_mode_system (Ω b₀ ψ₀ : ℂ) (k δ L h q Q Astar t : ℝ) (n : ℤ) :
    let x : ℤ → ℝ := fun m ↦ -L + (m : ℝ) * h
    let E : ℤ → ℂ := fun m ↦ Complex.exp (Complex.I * ((Q * x m : ℝ) : ℂ) - Complex.I * Ω * (t : ℂ))
    let b : ℤ → ℂ := fun m ↦ b₀ * E m
    let ψ : ℤ → ℂ := fun m ↦ ψ₀ * E m
    let b' : ℂ := -Complex.I * Ω * b n
    let ψ' : ℂ := -Complex.I * Ω * ψ n
    (-((Astar : ℂ)) * ψ' -
        (k : ℂ) * (Astar : ℂ) * (ψ (n + 1) - ψ (n - 1)) * (Real.sin (h * q) : ℂ) +
        (k : ℂ) * (b (n + 1) - 2 * b n + b (n - 1)) * (Real.cos (h * q) : ℂ) +
        2 * (Astar : ℂ) ^ 2 * b n = 0 ∧
      b' + (k : ℂ) * (Astar : ℂ) * (ψ (n + 1) - 2 * ψ n + ψ (n - 1)) * (Real.cos (h * q) : ℂ) +
        (k : ℂ) * (b (n + 1) - b (n - 1)) * (Real.sin (h * q) : ℂ) -
        2 * (δ : ℂ) * (Astar : ℂ) ^ 2 * b n = 0) ↔
    miSystemMatrix Ω k δ h q Q Astar *ᵥ ![ψ₀, b₀] = 0 := by
  intro x E b ψ b' ψ'
  have hEp : E (n + 1) = Complex.exp (Complex.I * ((h * Q : ℝ) : ℂ)) * E n := by
    dsimp only [E, x]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hEm : E (n - 1) = Complex.exp (-(Complex.I * ((h * Q : ℝ) : ℂ))) * E n := by
    dsimp only [E, x]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hdiff1 : E (n + 1) - E (n - 1) = 2 * Complex.I * (Real.sin (h * Q) : ℂ) * E n := by
    rw [hEp, hEm, ← sub_mul, cexp_sub_cexp_neg]
  have hdiff2 : E (n + 1) - 2 * E n + E (n - 1) =
      -((4 * Real.sin (h * Q / 2) ^ 2 : ℝ) : ℂ) * E n := by
    rw [hEp, hEm]
    calc
      Complex.exp (Complex.I * ((h * Q : ℝ) : ℂ)) * E n - 2 * E n +
          Complex.exp (-(Complex.I * ((h * Q : ℝ) : ℂ))) * E n
          = (Complex.exp (Complex.I * ((h * Q : ℝ) : ℂ)) - 2 +
              Complex.exp (-(Complex.I * ((h * Q : ℝ) : ℂ)))) * E n := by ring
      _ = -((4 * Real.sin (h * Q / 2) ^ 2 : ℝ) : ℂ) * E n := by rw [cexp_add_cexp_neg_sub_two]
  have hEne : E n ≠ 0 := Complex.exp_ne_zero _
  have heq1 :
      -((Astar : ℂ)) * ψ' -
          (k : ℂ) * (Astar : ℂ) * (ψ (n + 1) - ψ (n - 1)) * (Real.sin (h * q) : ℂ) +
          (k : ℂ) * (b (n + 1) - 2 * b n + b (n - 1)) * (Real.cos (h * q) : ℂ) +
          2 * (Astar : ℂ) ^ 2 * b n =
        (miSystemMatrix Ω k δ h q Q Astar *ᵥ ![ψ₀, b₀]) 0 * E n := by
    simp only [ψ', b, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, miSystemMatrix_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      miLambda_def, miGamma_def]
    rw [show ψ₀ * E (n + 1) - ψ₀ * E (n - 1) = ψ₀ * (E (n + 1) - E (n - 1)) by ring,
      show b₀ * E (n + 1) - 2 * (b₀ * E n) + b₀ * E (n - 1) =
        b₀ * (E (n + 1) - 2 * E n + E (n - 1)) by ring, hdiff1, hdiff2]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have heq2 :
      Complex.I * (b' +
          (k : ℂ) * (Astar : ℂ) * (ψ (n + 1) - 2 * ψ n + ψ (n - 1)) * (Real.cos (h * q) : ℂ) +
          (k : ℂ) * (b (n + 1) - b (n - 1)) * (Real.sin (h * q) : ℂ) -
          2 * (δ : ℂ) * (Astar : ℂ) ^ 2 * b n) =
        (miSystemMatrix Ω k δ h q Q Astar *ᵥ ![ψ₀, b₀]) 1 * E n := by
    simp only [b', b, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, miSystemMatrix_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      miLambda_def, miGamma_def]
    rw [show ψ₀ * E (n + 1) - 2 * (ψ₀ * E n) + ψ₀ * E (n - 1) =
        ψ₀ * (E (n + 1) - 2 * E n + E (n - 1)) by ring,
      show b₀ * E (n + 1) - b₀ * E (n - 1) = b₀ * (E (n + 1) - E (n - 1)) by ring, hdiff1, hdiff2]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination
      (-Ω * b₀ * E n + 2 * (k : ℂ) * (Real.sin (h * Q) : ℂ) * (Real.sin (h * q) : ℂ) * b₀ * E n) *
        Complex.I_sq
  have hvec_iff : miSystemMatrix Ω k δ h q Q Astar *ᵥ ![ψ₀, b₀] = 0 ↔
      (miSystemMatrix Ω k δ h q Q Astar *ᵥ ![ψ₀, b₀]) 0 = 0 ∧
      (miSystemMatrix Ω k δ h q Q Astar *ᵥ ![ψ₀, b₀]) 1 = 0 := by
    refine ⟨fun h0 ↦ ⟨congrFun h0 0, congrFun h0 1⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
    ext i; fin_cases i <;> assumption
  rw [hvec_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.mp (by rw [← heq1, h1])).resolve_right hEne,
      (mul_eq_zero.mp (by rw [← heq2, h2, mul_zero])).resolve_right hEne⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [heq1, h1, zero_mul],
      (mul_eq_zero.mp (by rw [heq2, h2, zero_mul])).resolve_left Complex.I_ne_zero⟩

/-- Determinant of the `2 × 2` MI harmonic perturbation matrix. -/
theorem miSystemMatrix_det (Ω : ℂ) (k δ h q Q Astar : ℝ) :
    (miSystemMatrix Ω k δ h q Q Astar).det =
      (Astar : ℂ) * Complex.I *
        (miLambda Ω k h q Q ^ 2 -
          2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * miLambda Ω k h q Q -
          ((miGamma k h q Q * (miGamma k h q Q - 2 * Astar ^ 2) : ℝ) : ℂ)) := by
  rw [miSystemMatrix_def, Matrix.det_fin_two_of]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- The determinant of the MI linear system vanishes iff the dispersion quadratic (3.35) holds. -/
theorem mi_det_eq_zero_iff (Ω : ℂ) (k δ h q Q : ℝ) {Astar : ℝ} (hAstar : Astar ≠ 0) :
    (miSystemMatrix Ω k δ h q Q Astar).det = 0 ↔
      miLambda Ω k h q Q ^ 2 -
        2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * miLambda Ω k h q Q -
        ((miGamma k h q Q * (miGamma k h q Q - 2 * Astar ^ 2) : ℝ) : ℂ) = 0 := by
  rw [miSystemMatrix_det, mul_eq_zero]
  have hne : (Astar : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hAstar) Complex.I_ne_zero
  simp [hne]

/-! ### Instability Criterion, Prose Witness Counterexample & Stability Corollaries -/

/-- Root characterization for the MI dispersion quadratic (3.35)–(3.37): for `δ < 0` and
`A_* > 0`, there exists a root `Λ ∈ ℂ` with strictly positive imaginary part (exponentially
growing perturbation mode) iff `Γ (Γ - 2 A_*²) < 0`. -/
theorem mi_exists_pos_im_root_iff {δ Astar : ℝ} (hδ : δ < 0) (hAstar : 0 < Astar) (Γ : ℝ) :
    (∃ Λ : ℂ,
      Λ ^ 2 - 2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * Λ -
          ((Γ * (Γ - 2 * Astar ^ 2) : ℝ) : ℂ) = 0 ∧
        0 < Λ.im) ↔
      Γ * (Γ - 2 * Astar ^ 2) < 0 := by
  set c := δ * Astar ^ 2
  set r := Γ * (Γ - 2 * Astar ^ 2)
  have hc : c < 0 := mul_neg_of_neg_of_pos hδ (sq_pos_of_pos hAstar)
  constructor
  · rintro ⟨Λ, hroot, him_pos⟩
    have hre := congrArg Complex.re hroot
    have him := congrArg Complex.im hroot
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, sq,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im,
      zero_mul, mul_zero, sub_zero, add_zero, zero_add] at hre him
    have him' : 2 * Λ.re * (Λ.im - c) = 0 := by dsimp only [c]; linarith
    have hre0 : Λ.re = 0 := by
      have : 2 * Λ.re = 0 := (mul_eq_zero.mp him').resolve_right (by linarith)
      linarith
    have hr_eq : r = Λ.im * (2 * c - Λ.im) := by dsimp only [c, r]; rw [hre0] at hre; linarith
    rw [hr_eq]
    exact mul_neg_of_pos_of_neg him_pos (by linarith)
  · intro hr_neg
    have hdisc_pos : 0 < c ^ 2 - r := by nlinarith
    let y : ℝ := c + Real.sqrt (c ^ 2 - r)
    refine ⟨Complex.I * (y : ℂ), ?_, ?_⟩
    · have hy_eq : -y ^ 2 + 2 * c * y - r = 0 := by
        dsimp only [y]; nlinarith [Real.sq_sqrt hdisc_pos.le]
      have hpoly :
          (Complex.I * (y : ℂ)) ^ 2 -
            2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * (Complex.I * (y : ℂ)) - (r : ℂ) =
          ((-y ^ 2 + 2 * c * y - r : ℝ) : ℂ) := by
        dsimp only [c]
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_pow, Complex.ofReal_ofNat]
        linear_combination ((y : ℂ) ^ 2 - 2 * (δ : ℂ) * (Astar : ℂ) ^ 2 * (y : ℂ)) * Complex.I_sq
      rw [hpoly, hy_eq, Complex.ofReal_zero]
    · have hlt : -c < Real.sqrt (c ^ 2 - r) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ -c)]
        exact Real.sqrt_lt_sqrt (sq_nonneg (-c)) (by nlinarith)
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul]
      dsimp only [y]; linarith

/-- Modulational instability criterion (3.38): for `k > 0`, `h > 0`, `A_* > 0`, there exists a
perturbation wavenumber `Q ∈ ℝ` with `Γ(Q) (Γ(Q) - 2 A_*²) < 0` iff `cos(h q) > 0`. -/
theorem mi_instability_criterion_iff {k h Astar : ℝ} (hk : 0 < k) (hh : 0 < h)
    (hAstar : 0 < Astar) (q : ℝ) :
    (∃ Q : ℝ, miGamma k h q Q * (miGamma k h q Q - 2 * Astar ^ 2) < 0) ↔
      0 < Real.cos (h * q) := by
  constructor
  · rintro ⟨Q, hQ⟩
    have hAstar_sq : 0 < 2 * Astar ^ 2 := by positivity
    have hΓ_pos : 0 < miGamma k h q Q := by
      by_contra hle; push Not at hle
      have := mul_nonneg_of_nonpos_of_nonpos hle (by linarith : miGamma k h q Q - 2 * Astar ^ 2 ≤ 0)
      linarith
    rw [miGamma_def] at hΓ_pos
    by_contra hcos; push Not at hcos
    have hprod_nonpos :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * k * Real.sin (h * Q / 2) ^ 2) hcos
    linarith
  · intro hcos
    let s : ℝ := min (1 / 2) (Real.sqrt (Astar ^ 2 / (4 * k * Real.cos (h * q))))
    have hrad_pos : 0 < Astar ^ 2 / (4 * k * Real.cos (h * q)) := by positivity
    have hs_pos : 0 < s := lt_min (by norm_num) (Real.sqrt_pos.mpr hrad_pos)
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_le_sqrt : s ≤ Real.sqrt (Astar ^ 2 / (4 * k * Real.cos (h * q))) := min_le_right _ _
    refine ⟨2 * Real.arcsin s / h, ?_⟩
    have hsin : Real.sin (h * (2 * Real.arcsin s / h) / 2) = s := by
      rw [show h * (2 * Real.arcsin s / h) / 2 = Real.arcsin s by field_simp [hh.ne'],
        Real.sin_arcsin (by linarith) (by linarith)]
    rw [miGamma_def, hsin]
    have hΓ_pos : 0 < 4 * k * s ^ 2 * Real.cos (h * q) := by positivity
    have hs_sq_le : s ^ 2 ≤ Astar ^ 2 / (4 * k * Real.cos (h * q)) := by
      calc
        s ^ 2 ≤ Real.sqrt (Astar ^ 2 / (4 * k * Real.cos (h * q))) ^ 2 := by nlinarith [hs_pos]
        _ = Astar ^ 2 / (4 * k * Real.cos (h * q)) := Real.sq_sqrt hrad_pos.le
    have hΓ_le : 4 * k * s ^ 2 * Real.cos (h * q) ≤ Astar ^ 2 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * k * Real.cos (h * q))).mp hs_sq_le
      linarith
    exact mul_neg_of_pos_of_neg hΓ_pos (by nlinarith [sq_pos_of_pos hAstar])

/-- Counterexample to the prose witness formula `sin(h Q^* / 2) = h² A_*² / (2 cos(h q))` in the
linear MI analysis: for the genuine parameters `k = 1 / 4` (satisfying `k = 1 / h²`), `h = 2`,
`A_* = 1`, and `q = 0`, all positivity hypotheses hold (`k > 0`, `h > 0`, `A_* > 0`,
`cos(h q) > 0`), yet no `Q^* ∈ ℝ` satisfies the prose formula (its right-hand side equals `2 > 1`),
whereas `mi_instability_criterion_iff` still produces a destabilizing wavenumber `Q ∈ ℝ`. -/
theorem mi_witness_formula_counterexample :
    let k : ℝ := 1 / 4
    let h : ℝ := 2
    let Astar : ℝ := 1
    let q : ℝ := 0
    0 < k ∧ 0 < h ∧ 0 < Astar ∧ k = 1 / h ^ 2 ∧ 0 < Real.cos (h * q) ∧
      (¬ ∃ Qstar : ℝ, Real.sin (h * Qstar / 2) = h ^ 2 * Astar ^ 2 / (2 * Real.cos (h * q))) ∧
      (∃ Q : ℝ, miGamma k h q Q * (miGamma k h q Q - 2 * Astar ^ 2) < 0) := by
  intro k h Astar q
  have hk : 0 < k := by dsimp only [k]; norm_num
  have hh : 0 < h := by dsimp only [h]; norm_num
  have hAstar : 0 < Astar := by dsimp only [Astar]; norm_num
  have hkh : k = 1 / h ^ 2 := by dsimp only [k, h]; norm_num
  have hcos : 0 < Real.cos (h * q) := by dsimp only [h, q]; norm_num
  refine ⟨hk, hh, hAstar, hkh, hcos, ?_, (mi_instability_criterion_iff hk hh hAstar q).mpr hcos⟩
  rintro ⟨Qstar, hQstar⟩
  have hle : Real.sin (h * Qstar / 2) ≤ 1 := Real.sin_le_one _
  have hrhs : h ^ 2 * Astar ^ 2 / (2 * Real.cos (h * q)) = 2 := by
    dsimp only [h, Astar, q]; norm_num
  linarith

/-- Stability corollary: when `cos(h q) ≤ 0`, every root `Λ` of the MI dispersion quadratic (3.35)
for every perturbation wavenumber `Q ∈ ℝ` satisfies `Λ.im ≤ 0`. -/
theorem mi_root_im_nonpos_of_cos_nonpos {k δ Astar : ℝ} (hk : 0 < k) (hδ : δ < 0)
    (hAstar : 0 < Astar) (h q Q : ℝ) (hcos : Real.cos (h * q) ≤ 0) (Λ : ℂ)
    (hroot : Λ ^ 2 - 2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * Λ -
      ((miGamma k h q Q * (miGamma k h q Q - 2 * Astar ^ 2) : ℝ) : ℂ) = 0) :
    Λ.im ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hneg := (mi_exists_pos_im_root_iff hδ hAstar (miGamma k h q Q)).mp ⟨Λ, hroot, hpos⟩
  have hΓ_nonpos : miGamma k h q Q ≤ 0 := by
    rw [miGamma_def]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
  have hnonneg : 0 ≤ miGamma k h q Q * (miGamma k h q Q - 2 * Astar ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos hΓ_nonpos (by nlinarith [sq_pos_of_pos hAstar])
  linarith

/-- Strict damping of non-zero modes in the stable regime: whenever `Γ < 0`, every root `Λ` of
the MI dispersion quadratic (3.35) has strictly negative imaginary part `Λ.im < 0`. -/
theorem mi_root_im_neg_of_gamma_neg {δ Astar Γ : ℝ} (hδ : δ < 0) (hAstar : 0 < Astar)
    (hΓ : Γ < 0) (Λ : ℂ)
    (hroot : Λ ^ 2 - 2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * Λ -
      ((Γ * (Γ - 2 * Astar ^ 2) : ℝ) : ℂ) = 0) :
    Λ.im < 0 := by
  have hr_pos : 0 < Γ * (Γ - 2 * Astar ^ 2) :=
    mul_pos_of_neg_of_neg hΓ (by nlinarith [sq_pos_of_pos hAstar])
  have hle : Λ.im ≤ 0 := by
    by_contra hpos; push Not at hpos
    linarith [(mi_exists_pos_im_root_iff hδ hAstar Γ).mp ⟨Λ, hroot, hpos⟩]
  refine lt_of_le_of_ne hle ?_
  intro him0
  have hre := congrArg Complex.re hroot
  have him := congrArg Complex.im hroot
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, sq,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add, him0] at hre him
  have hre0 : Λ.re = 0 := by
    have hcoeff : δ * (Astar * Astar) < 0 := mul_neg_of_neg_of_pos hδ (mul_pos hAstar hAstar)
    nlinarith
  rw [hre0] at hre; linarith

/-- Neutral phase-translation mode at `Q = 0`: `Γ(0) = 0`, and the dispersion quadratic factors as
`Λ (Λ - 2 i δ A_*²) = 0`, whose roots are `Λ = 0` and `Λ = 2 i δ A_*²`. -/
theorem mi_zero_mode_roots (k δ h q Astar : ℝ) (Λ : ℂ) :
    miGamma k h q 0 = 0 ∧
    (Λ ^ 2 - 2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * Λ -
        ((miGamma k h q 0 * (miGamma k h q 0 - 2 * Astar ^ 2) : ℝ) : ℂ) = 0 ↔
      Λ = 0 ∨ Λ = 2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2) := by
  have hΓ0 : miGamma k h q 0 = 0 := by simp [miGamma_def]
  refine ⟨hΓ0, ?_⟩
  rw [hΓ0]
  have hfac :
      Λ ^ 2 - 2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2 * Λ -
          (((0 : ℝ) * (0 - 2 * Astar ^ 2) : ℝ) : ℂ) =
        Λ * (Λ - 2 * Complex.I * (δ : ℂ) * (Astar : ℂ) ^ 2) := by
    simp only [zero_mul, Complex.ofReal_zero, sub_zero]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero]

end Papers.arxiv_2312_03683
