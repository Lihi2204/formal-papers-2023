module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Sylvain Laizet, "Quantum
   Algorithm for Solving the Advection Equation using Hamiltonian Simulation", arXiv:2312.09784,
   https://arxiv.org/abs/2312.09784, DOI: https://doi.org/10.1103/PhysRevA.110.012430. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2312_09784.Circulant4

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error and Success-Probability Analysis for 4x4 Quantum Advection

This module formalizes Sections III.A, III.B, and III.C (Eqs. (10)-(17)) of Peter Brearley and
Sylvain Laizet, *"Quantum Algorithm for Solving the Advection Equation using Hamiltonian
Simulation"* (`arXiv:2312.09784`, Phys. Rev. A 110, 012430 (2024)).

## Main results

* `advection_approxA_eq` and `advection_errorMatrixA_eq`: exact 4x4 circulant formulas for `Ã`
  and `E_A` (Eqs. (10)-(11), `main.tex:211-223`).
* `advection_norm_errorMatrixA_abs` and `advection_norm_errorMatrixA`: exact spectral norm
  `‖E_A‖₂ = (1/2) (sin(θ) √(r² + 1) - sin(θ √(r² + 1)))` (Eq. (12), `main.tex:226`).
* `advection_approxI_eq`, `advection_errorMatrixI_eq`, `advection_norm_errorMatrixI_abs`, and
  `advection_norm_errorMatrixI`: exact 4x4 circulant formulas for `Ĩ`, `E_I`, and spectral norm
  `‖E_I‖₂ = (1/2) (cos(θ) - cos(θ √(r² + 1)))` (Eqs. (13)-(15), `main.tex:230-246`).
* `advection_minSuccessProb_eq_min`, `advection_minSuccessProb_eq_piecewise`,
  `advection_minSuccessProb_optimal`, and `advection_minSuccessProb_optimal_tendsto_one`:
  piecewise worst-case probability `P_min`, global optimality of `θ* = π / (1 + √(r² + 1))`,
  and `P_min(r, θ*(r)) → 1` as `r → 0` (Eq. (16), `main.tex:262-269`).
* `advection_overallErrorPerTime_eq`, `advection_overallErrorPerTime_div_r_tendsto`, and
  `advection_overallErrorPerTime_tendsto_zero`: exact piecewise overall error bound `ε / T`,
  exact linear asymptotic slope `lim_{r → 0+} (ε / T) / r > 0`, and convergence `ε / T → 0` as
  `r → 0+` (Eq. (17), `main.tex:282-298, 325, 332`).
-/

public section

namespace Papers.arxiv_2312_09784

open scoped Matrix

section CirculantEigs

/-- Extensionality for functions on `Fin 4` evaluated at the numeral literals `0, 1, 2, 3`. -/
private lemma fun_fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma fin4_vec0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma fin4_vec1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma fin4_vec2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma fin4_vec3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- The four DFT eigenvalues of `advectionMatrix 4 r` are `1, 1 - i r, 1, 1 + i r`. -/
theorem dft4Eig_advectionRow (r : ℝ) :
    dft4Eig (advectionRow 4 r) 0 = 1 ∧
      dft4Eig (advectionRow 4 r) 1 = 1 - Complex.I * (r : ℂ) ∧
      dft4Eig (advectionRow 4 r) 2 = 1 ∧
      dft4Eig (advectionRow 4 r) 3 = 1 + Complex.I * (r : ℂ) := by
  have hm1 : (-1 : Fin 4) = 3 := by decide
  have h0 : advectionRow 4 r 0 = 1 := by simp [advectionRow_apply, hm1]
  have h1 : advectionRow 4 r 1 = ((r / 2 : ℝ) : ℂ) := by simp [advectionRow_apply, hm1]
  have h2 : advectionRow 4 r 2 = 0 := by simp [advectionRow_apply, hm1]
  have h3 : advectionRow 4 r 3 = -((r / 2 : ℝ) : ℂ) := by simp [advectionRow_apply, hm1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0, h1, h2, h3]
  · simp only [dft4Eig_one, h0, h1, h2, h3]; push_cast; ring
  · simp [h0, h1, h2, h3]
  · simp only [dft4Eig_three, h0, h1, h2, h3]; push_cast; ring

/-- Modulus of `1 - i r` equals `√(r² + 1)`. -/
private lemma norm_one_sub_I_mul_ofReal (r : ℝ) :
    ‖(1 : ℂ) - Complex.I * (r : ℂ)‖ = Real.sqrt (r ^ 2 + 1) := by
  have hsq : ‖(1 : ℂ) - Complex.I * (r : ℂ)‖ ^ 2 = r ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Modulus of `1 + i r` equals `√(r² + 1)`. -/
private lemma norm_one_add_I_mul_ofReal (r : ℝ) :
    ‖(1 : ℂ) + Complex.I * (r : ℂ)‖ = Real.sqrt (r ^ 2 + 1) := by
  have hsq : ‖(1 : ℂ) + Complex.I * (r : ℂ)‖ ^ 2 = r ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Helper identity: for `s ≠ 0`, `θ * sinc(θ * s) = sin(θ * s) / s`. -/
private lemma mul_sinc_eq_sin_div (θ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    θ * Real.sinc (θ * s) = Real.sin (θ * s) / s := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hθ hs)]
    field_simp [hθ, hs]

end CirculantEigs

section PerTimeStepErrors

/-- Exact 4x4 circulant formula for `Ã` (Eq. (10), `main.tex:211-216`):
`d₀ = (sin θ + sin(θ √(r²+1)) / √(r²+1)) / 2`,
`d₁ = -d_{-1} = -r sin(θ √(r²+1)) / (2 √(r²+1))`,
`d₂ = (sin θ - sin(θ √(r²+1)) / √(r²+1)) / 2`. -/
theorem advection_approxA_eq (r θ : ℝ) :
    let s := Real.sqrt (r ^ 2 + 1)
    approxA (advectionMatrix 4 r) θ = Matrix.circulant ![
      (((1 / 2) * (Real.sin θ + Real.sin (θ * s) / s) : ℝ) : ℂ),
      ((r * Real.sin (θ * s) / (2 * s) : ℝ) : ℂ),
      (((1 / 2) * (Real.sin θ - Real.sin (θ * s) / s) : ℝ) : ℂ),
      ((-(r * Real.sin (θ * s) / (2 * s)) : ℝ) : ℂ)] := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [advectionMatrix_eq_circulant, approxA_circulant4]
  congr 1
  obtain ⟨he0, he1, he2, he3⟩ := dft4Eig_advectionRow r
  have hn1 : ‖(1 : ℂ) - Complex.I * (r : ℂ)‖ = s := norm_one_sub_I_mul_ofReal r
  have hn3 : ‖(1 : ℂ) + Complex.I * (r : ℂ)‖ = s := norm_one_add_I_mul_ofReal r
  have hθ1 : (θ : ℂ) * (Real.sinc (θ * 1) : ℂ) = (Real.sin θ : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by simpa using mul_sinc_eq_sin_div θ one_ne_zero)
  have hθs : (θ : ℂ) * (Real.sinc (θ * s) : ℂ) = (Real.sin (θ * s) : ℂ) / (s : ℂ) := by
    rw [← Complex.ofReal_mul, mul_sinc_eq_sin_div θ hs_ne, Complex.ofReal_div]
  apply fun_fin4_ext
  · simp only [idft4_zero, he0, he1, he2, he3, norm_one, hn1, hn3, hθ1, hθs,
      fin4_vec0, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · simp only [idft4_one, he0, he1, he2, he3, norm_one, hn1, hn3, hθ1, hθs,
      fin4_vec1, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp only [idft4_two, he0, he1, he2, he3, norm_one, hn1, hn3, hθ1, hθs,
      fin4_vec2, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · simp only [idft4_three, he0, he1, he2, he3, norm_one, hn1, hn3, hθ1, hθs,
      fin4_vec3, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Exact 4x4 circulant formula for `E_A` (Eq. (11), `main.tex:218-223`):
`d₀ = 0`, `d₁ = -d_{-1} = -(r/4)(sin θ - sin(θ √(r²+1))/√(r²+1))`,
`d₂ = -(1/2)(sin θ - sin(θ √(r²+1))/√(r²+1))`. -/
theorem advection_errorMatrixA_eq (r θ : ℝ) :
    let s := Real.sqrt (r ^ 2 + 1)
    let δ := Real.sin θ - Real.sin (θ * s) / s
    advectionErrorMatrixA r θ = Matrix.circulant ![
      (0 : ℂ),
      (((r / 4) * δ : ℝ) : ℂ),
      ((-(1 / 2) * δ : ℝ) : ℂ),
      ((-(r / 4) * δ : ℝ) : ℂ)] := by
  intro s δ
  rw [advectionErrorMatrixA_eq_sub, advection_approxA_eq r θ, advectionMatrix_eq_circulant]
  have hdiag : (Matrix.circulant ![
      (((1 / 2) * (Real.sin θ + Real.sin (θ * s) / s) : ℝ) : ℂ),
      ((r * Real.sin (θ * s) / (2 * s) : ℝ) : ℂ),
      (((1 / 2) * (Real.sin θ - Real.sin (θ * s) / s) : ℝ) : ℂ),
      ((-(r * Real.sin (θ * s) / (2 * s)) : ℝ) : ℂ)]) 0 0 =
      (((1 / 2) * (Real.sin θ + Real.sin (θ * s) / s) : ℝ) : ℂ) := by
    simp [Matrix.circulant_apply]
  rw [hdiag, ← Matrix.circulant_smul, ← Matrix.circulant_sub]
  congr 1
  have hm1 : (-1 : Fin 4) = 3 := by decide
  have h0 : advectionRow 4 r 0 = 1 := by simp [advectionRow_apply, hm1]
  have h1 : advectionRow 4 r 1 = ((r / 2 : ℝ) : ℂ) := by simp [advectionRow_apply, hm1]
  have h2 : advectionRow 4 r 2 = 0 := by simp [advectionRow_apply, hm1]
  have h3 : advectionRow 4 r 3 = -((r / 2 : ℝ) : ℂ) := by simp [advectionRow_apply, hm1]
  apply fun_fin4_ext
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_one, fin4_vec0, s, sub_self]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, fin4_vec1, δ, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, mul_zero, zero_sub, fin4_vec2, δ,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h3, fin4_vec3, δ, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

/-- Exact spectral norm of `E_A` for all real `r` and `θ`:
`‖E_A‖₂ = (1/2) |sin(θ) √(r² + 1) - sin(θ √(r² + 1))|`. -/
theorem advection_norm_errorMatrixA_abs (r θ : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixA r θ)‖ =
      (1 / 2) * |Real.sin θ * Real.sqrt (r ^ 2 + 1) -
        Real.sin (θ * Real.sqrt (r ^ 2 + 1))| := by
  set s := Real.sqrt (r ^ 2 + 1)
  set δ := Real.sin θ - Real.sin (θ * s) / s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [advection_errorMatrixA_eq r θ, circulant4_l2_opNorm]
  set v : Fin 4 → ℂ := ![
    (0 : ℂ),
    (((r / 4) * δ : ℝ) : ℂ),
    ((-(1 / 2) * δ : ℝ) : ℂ),
    ((-(r / 4) * δ : ℝ) : ℂ)]
  have he0 : dft4Eig v 0 = -((1 / 2 * δ : ℝ) : ℂ) := by
    simp only [dft4Eig_zero, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have he1 : dft4Eig v 1 = ((1 / 2 * δ : ℝ) : ℂ) * (1 - Complex.I * (r : ℂ)) := by
    simp only [dft4Eig_one, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have he2 : dft4Eig v 2 = -((1 / 2 * δ : ℝ) : ℂ) := by
    simp only [dft4Eig_two, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have he3 : dft4Eig v 3 = ((1 / 2 * δ : ℝ) : ℂ) * (1 + Complex.I * (r : ℂ)) := by
    simp only [dft4Eig_three, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hn0 : ‖dft4Eig v 0‖ = (1 / 2) * |δ| := by
    rw [he0, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hn2 : ‖dft4Eig v 2‖ = (1 / 2) * |δ| := by
    rw [he2, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hn1 : ‖dft4Eig v 1‖ = (1 / 2) * |δ| * s := by
    rw [he1, norm_mul, norm_one_sub_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hn3 : ‖dft4Eig v 3‖ = (1 / 2) * |δ| * s := by
    rw [he3, norm_mul, norm_one_add_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have hle : (1 / 2) * |δ| ≤ (1 / 2) * |δ| * s :=
    le_mul_of_one_le_right (by positivity) hs_ge1
  rw [hn0, hn1, hn2, hn3, max_eq_right hle, max_self]
  have hmul_abs : |δ| * s = |Real.sin θ * s - Real.sin (θ * s)| := by
    calc |δ| * s = |δ| * |s| := by rw [abs_of_pos hs_pos]
      _ = |δ * s| := (abs_mul δ s).symm
      _ = |Real.sin θ * s - Real.sin (θ * s)| := by
        congr 1
        dsimp only [δ]
        field_simp [hs_ne]
  rw [mul_assoc, hmul_abs]

/-- Elementary inequality `x cos x ≤ sin x` on `[0, π / 2]`. -/
private lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro t _
      exact ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hderiv : HasDerivAt f (t * Real.sin t) t := by
        have h1 := (Real.hasDerivAt_sin t).fun_sub
          ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))
        have hval : Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t := by ring
        simpa only [hval] using h1
      rw [hderiv.deriv]
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have htpi : t ≤ Real.pi := by linarith [ht.2, Real.pi_pos]
      exact mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi)
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hxpi⟩ hx0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- For `0 ≤ θ ≤ t ≤ π / 2`, `θ sin t ≤ t sin θ`. -/
private lemma mul_sin_le_of_le_pi_div_two {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθt : θ ≤ t)
    (htpi : t ≤ Real.pi / 2) : θ * Real.sin t ≤ t * Real.sin θ := by
  let g : ℝ → ℝ := fun u ↦ u * Real.sin θ - θ * Real.sin u
  have hmono : MonotoneOn g (Set.Icc θ (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((continuous_id.mul continuous_const).sub
        (continuous_const.mul Real.continuous_sin)).continuousOn
    · intro u _
      exact (((hasDerivAt_id' u).mul_const (Real.sin θ)).fun_sub
        ((Real.hasDerivAt_sin u).const_mul θ)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hderiv : HasDerivAt g (Real.sin θ - θ * Real.cos u) u := by
        have h1 := ((hasDerivAt_id' u).mul_const (Real.sin θ)).fun_sub
          ((Real.hasDerivAt_sin u).const_mul θ)
        have hval : 1 * Real.sin θ - θ * Real.cos u = Real.sin θ - θ * Real.cos u := by ring
        simpa only [hval] using h1
      rw [hderiv.deriv]
      have hθpi : θ ≤ Real.pi / 2 := le_trans hθt htpi
      have hcos : Real.cos u ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hθ0, by linarith [Real.pi_pos]⟩
          ⟨le_trans hθ0 (le_of_lt hu.1), by linarith [hu.2, Real.pi_pos]⟩
          (le_of_lt hu.1)
      have h1 : θ * Real.cos u ≤ θ * Real.cos θ := mul_le_mul_of_nonneg_left hcos hθ0
      linarith [mul_cos_le_sin hθ0 hθpi]
  have h0 : g θ ≤ g t := hmono ⟨le_rfl, le_trans hθt htpi⟩ ⟨hθt, htpi⟩ hθt
  simp only [g, sub_self] at h0
  linarith

/-- Exact spectral norm of `E_A` without absolute value (Eq. (12), `main.tex:226`), valid for all
real `r` and all `0 ≤ θ ≤ π / 2`:
`‖E_A‖₂ = (1/2) (sin(θ) √(r² + 1) - sin(θ √(r² + 1)))`. -/
theorem advection_norm_errorMatrixA (r : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixA r θ)‖ =
      (1 / 2) * (Real.sin θ * Real.sqrt (r ^ 2 + 1) -
        Real.sin (θ * Real.sqrt (r ^ 2 + 1))) := by
  rw [advection_norm_errorMatrixA_abs]
  set s := Real.sqrt (r ^ 2 + 1)
  have hs_ge1 : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hnonneg : 0 ≤ Real.sin θ * s - Real.sin (θ * s) := by
    by_cases hθeq : θ = 0
    · subst hθeq; simp
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθeq)
      by_cases hle : θ * s ≤ Real.pi / 2
      · have h1 := mul_sin_le_of_le_pi_div_two hθ0 (le_mul_of_one_le_right hθ0 hs_ge1) hle
        have h2 : θ * Real.sin (θ * s) ≤ θ * (Real.sin θ * s) := by linarith
        linarith [le_of_mul_le_mul_left h2 hθpos]
      · push Not at hle
        have hjordan := mul_sin_le_of_le_pi_div_two hθ0 hθpi le_rfl
        rw [Real.sin_pi_div_two, mul_one] at hjordan
        have hpi_pos : 0 < Real.pi / 2 := by positivity
        have hsin_ge : 1 ≤ Real.sin θ * s := by
          have h1 : θ * s ≤ (Real.pi / 2) * (Real.sin θ * s) := by
            have := mul_le_mul_of_nonneg_right hjordan (by linarith : 0 ≤ s)
            linarith
          nlinarith
        linarith [Real.sin_le_one (θ * s)]
  rw [abs_of_nonneg hnonneg]

/-- Exact 4x4 circulant formula for `Ĩ` (Eq. (13), `main.tex:230-235`):
`d₀ = (cos θ + cos(θ √(r²+1))) / 2`, `d₁ = d_{-1} = 0`,
`d₂ = (cos θ - cos(θ √(r²+1))) / 2`. -/
theorem advection_approxI_eq (r θ : ℝ) :
    let s := Real.sqrt (r ^ 2 + 1)
    approxI (advectionMatrix 4 r) θ = Matrix.circulant ![
      (((1 / 2) * (Real.cos θ + Real.cos (θ * s)) : ℝ) : ℂ),
      (0 : ℂ),
      (((1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ),
      (0 : ℂ)] := by
  intro s
  rw [advectionMatrix_eq_circulant, approxI_circulant4]
  congr 1
  obtain ⟨he0, he1, he2, he3⟩ := dft4Eig_advectionRow r
  have hn1 : ‖dft4Eig (advectionRow 4 r) 1‖ = s := by
    rw [he1]; exact norm_one_sub_I_mul_ofReal r
  have hn3 : ‖dft4Eig (advectionRow 4 r) 3‖ = s := by
    rw [he3]; exact norm_one_add_I_mul_ofReal r
  apply fun_fin4_ext
  · simp only [idft4_zero, he0, he2, hn1, hn3, norm_one, mul_one, fin4_vec0,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · simp only [idft4_one, he0, he2, hn1, hn3, norm_one, mul_one, fin4_vec1]
    ring
  · simp only [idft4_two, he0, he2, hn1, hn3, norm_one, mul_one, fin4_vec2,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · simp only [idft4_three, he0, he2, hn1, hn3, norm_one, mul_one, fin4_vec3]
    ring

/-- Exact 4x4 circulant formula for `E_I` (Eq. (14), `main.tex:237-242`):
`d₀ = d₁ = d_{-1} = 0`, `d₂ = -(1/2)(cos θ - cos(θ √(r²+1)))`. -/
theorem advection_errorMatrixI_eq (r θ : ℝ) :
    let s := Real.sqrt (r ^ 2 + 1)
    advectionErrorMatrixI r θ = Matrix.circulant ![
      (0 : ℂ),
      (0 : ℂ),
      ((-(1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ),
      (0 : ℂ)] := by
  intro s
  rw [advectionErrorMatrixI_eq_sub, advection_approxI_eq r θ]
  have hdiag : (Matrix.circulant ![
      (((1 / 2) * (Real.cos θ + Real.cos (θ * s)) : ℝ) : ℂ),
      (0 : ℂ),
      (((1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ),
      (0 : ℂ)]) 0 0 =
      (((1 / 2) * (Real.cos θ + Real.cos (θ * s)) : ℝ) : ℂ) := by
    simp [Matrix.circulant_apply]
  rw [hdiag, ← Matrix.circulant_single_one ℂ (Fin 4), ← Matrix.circulant_smul,
    ← Matrix.circulant_sub]
  congr 1
  apply fun_fin4_ext
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, fin4_vec0,
      s, sub_self]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, fin4_vec1]
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, mul_zero, sub_zero]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, fin4_vec2,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    simp only [h20, ↓reduceIte, mul_zero, zero_sub]
    ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, fin4_vec3]
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    simp only [h30, ↓reduceIte, mul_zero, sub_zero]

/-- Exact spectral norm of `E_I` for all real `r` and `θ`:
`‖E_I‖₂ = (1/2) |cos(θ) - cos(θ √(r² + 1))|`. -/
theorem advection_norm_errorMatrixI_abs (r θ : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixI r θ)‖ =
      (1 / 2) * |Real.cos θ - Real.cos (θ * Real.sqrt (r ^ 2 + 1))| := by
  set s := Real.sqrt (r ^ 2 + 1)
  rw [advection_errorMatrixI_eq r θ, circulant4_l2_opNorm]
  set v : Fin 4 → ℂ :=
    ![(0 : ℂ), (0 : ℂ), ((-(1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ), (0 : ℂ)]
  have he0 : dft4Eig v 0 = ((-(1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ) := by
    simp only [dft4Eig_zero, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]; ring
  have he1 : dft4Eig v 1 = -((-(1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ) := by
    simp only [dft4Eig_one, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]; ring
  have he2 : dft4Eig v 2 = ((-(1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ) := by
    simp only [dft4Eig_two, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]; ring
  have he3 : dft4Eig v 3 = -((-(1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ) := by
    simp only [dft4Eig_three, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3]; ring
  rw [he0, he1, he2, he3, norm_neg, max_self, max_self, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Exact spectral norm of `E_I` without absolute value (Eq. (15), `main.tex:245`), valid whenever
`0 ≤ θ` and `θ √(r² + 1) ≤ π` (in particular for all `0 ≤ r ≤ 1` and `0 ≤ θ ≤ π / 2`). -/
theorem advection_norm_errorMatrixI {r θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθs : θ * Real.sqrt (r ^ 2 + 1) ≤ Real.pi) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixI r θ)‖ =
      (1 / 2) * (Real.cos θ - Real.cos (θ * Real.sqrt (r ^ 2 + 1))) := by
  rw [advection_norm_errorMatrixI_abs]
  have hs_ge1 : 1 ≤ Real.sqrt (r ^ 2 + 1) := Real.one_le_sqrt.mpr (by nlinarith)
  have hle : θ ≤ θ * Real.sqrt (r ^ 2 + 1) := le_mul_of_one_le_right hθ0 hs_ge1
  have hcos : Real.cos (θ * Real.sqrt (r ^ 2 + 1)) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ0, le_trans hle hθs⟩ ⟨le_trans hθ0 hle, hθs⟩ hle
  rw [abs_of_nonneg (sub_nonneg.mpr hcos)]

end PerTimeStepErrors

section SuccessProbability

/-- For `0 ≤ r ≤ 1` and `θ ≤ π / 2`, we have `θ √(r² + 1) < π`. -/
private lemma mul_sqrt_lt_pi {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hθpi : θ ≤ Real.pi / 2) :
    θ * Real.sqrt (r ^ 2 + 1) < Real.pi := by
  have hs_lt2 : Real.sqrt (r ^ 2 + 1) < 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  nlinarith [Real.sqrt_nonneg (r ^ 2 + 1)]

/-- Exact `min` formula for the 4x4 advection worst-case success probability for all real `r, θ`:
`P_min = min (sin² θ) (sin² (θ √(r² + 1)))`. -/
theorem advection_minSuccessProb_eq_min (r θ : ℝ) :
    minSuccessProb (advectionMatrix 4 r) θ =
      min (Real.sin θ ^ 2) (Real.sin (θ * Real.sqrt (r ^ 2 + 1)) ^ 2) := by
  set s := Real.sqrt (r ^ 2 + 1)
  rw [minSuccessProb_eq_one_sub_norm_sq, advection_approxI_eq r θ, circulant4_l2_opNorm]
  set v : Fin 4 → ℂ := ![
    (((1 / 2) * (Real.cos θ + Real.cos (θ * s)) : ℝ) : ℂ),
    (0 : ℂ),
    (((1 / 2) * (Real.cos θ - Real.cos (θ * s)) : ℝ) : ℂ),
    (0 : ℂ)]
  have he0 : dft4Eig v 0 = (Real.cos θ : ℂ) := by
    simp only [dft4Eig_zero, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have he1 : dft4Eig v 1 = (Real.cos (θ * s) : ℂ) := by
    simp only [dft4Eig_one, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have he2 : dft4Eig v 2 = (Real.cos θ : ℂ) := by
    simp only [dft4Eig_two, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have he3 : dft4Eig v 3 = (Real.cos (θ * s) : ℂ) := by
    simp only [dft4Eig_three, v, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [he0, he1, he2, he3, max_self, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  rcases le_total |Real.cos θ| |Real.cos (θ * s)| with h | h
  · rw [max_eq_right h]
    have hsq : Real.cos θ ^ 2 ≤ Real.cos (θ * s) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    have hsin : Real.sin (θ * s) ^ 2 ≤ Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ * s)]
    rw [min_eq_right hsin, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (θ * s)]
  · rw [max_eq_left h]
    have hsq : Real.cos (θ * s) ^ 2 ≤ Real.cos θ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    have hsin : Real.sin θ ^ 2 ≤ Real.sin (θ * s) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ * s)]
    rw [min_eq_left hsin, sq_abs]
    linarith [Real.sin_sq_add_cos_sq θ]

/-- Piecewise formula for the worst-case success probability `P_min` (Eq. (16),
`main.tex:262-268`): `sin²(θ)` when `0 < θ ≤ π / (1 + √(r² + 1))` and
`sin²(θ √(r² + 1))` when `π / (1 + √(r² + 1)) < θ ≤ π / 2`. -/
theorem advection_minSuccessProb_eq_piecewise {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    let s := Real.sqrt (r ^ 2 + 1)
    minSuccessProb (advectionMatrix 4 r) θ =
      if θ ≤ Real.pi / (1 + s) then Real.sin θ ^ 2 else Real.sin (θ * s) ^ 2 := by
  intro s
  rw [advection_minSuccessProb_eq_min]
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have h1s_pos : 0 < 1 + s := by linarith
  have hθs_lt_pi : θ * s < Real.pi := mul_sqrt_lt_pi hr0 hr1 hθpi
  have hsin1_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos])
  have hsin2_nn : 0 ≤ Real.sin (θ * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hθs_lt_pi.le
  split_ifs with hle
  · have hsum : θ + θ * s ≤ Real.pi := by
      have := (le_div_iff₀ h1s_pos).mp hle
      linarith
    have hsin_le : Real.sin θ ≤ Real.sin (θ * s) := by
      by_cases hhalf : θ * s ≤ Real.pi / 2
      · exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], hθpi⟩
          ⟨by nlinarith [Real.pi_pos, hθ0, hs_ge1], hhalf⟩
          (le_mul_of_one_le_right hθ0.le hs_ge1)
      · push Not at hhalf
        rw [← Real.sin_pi_sub (θ * s)]
        exact Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], hθpi⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩
          (by linarith)
    exact min_eq_left (pow_le_pow_left₀ hsin1_nn hsin_le 2)
  · push Not at hle
    have hsum : Real.pi < θ + θ * s := by
      have := (div_lt_iff₀ h1s_pos).mp hle
      linarith
    have hsin_le : Real.sin (θ * s) ≤ Real.sin θ := by
      rw [← Real.sin_pi_sub (θ * s)]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], hθpi⟩
        (by linarith)
    exact min_eq_right (pow_le_pow_left₀ hsin2_nn hsin_le 2)

/-- Global optimality of `θ* = π / (1 + √(r² + 1))` for `P_min` on `(0, π / 2]`
(Section III.B, `main.tex:269`). -/
theorem advection_minSuccessProb_optimal {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    let s := Real.sqrt (r ^ 2 + 1)
    let θstar := Real.pi / (1 + s)
    minSuccessProb (advectionMatrix 4 r) θ ≤ minSuccessProb (advectionMatrix 4 r) θstar ∧
      minSuccessProb (advectionMatrix 4 r) θstar = Real.sin θstar ^ 2 := by
  intro s θstar
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have h1s_pos : 0 < 1 + s := by linarith
  have hθstar_pos : 0 < θstar := div_pos Real.pi_pos h1s_pos
  have hθstar_le : θstar ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ h1s_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hval : minSuccessProb (advectionMatrix 4 r) θstar = Real.sin θstar ^ 2 := by
    rw [advection_minSuccessProb_eq_piecewise hr0 hr1 hθstar_pos hθstar_le]
    simp [θstar, s]
  refine ⟨?_, hval⟩
  rw [advection_minSuccessProb_eq_piecewise hr0 hr1 hθ0 hθpi, hval]
  split_ifs with hle
  · have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos])
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hθpi⟩
      ⟨by linarith [Real.pi_pos], hθstar_le⟩ hle
    exact pow_le_pow_left₀ hsin_nn hmono 2
  · push Not at hle
    have hθs_lt_pi : θ * s < Real.pi := mul_sqrt_lt_pi hr0 hr1 hθpi
    have hsin_nn : 0 ≤ Real.sin (θ * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hθs_lt_pi.le
    have harg : Real.pi - θ * s ≤ θstar := by
      have h1 : θstar * (1 + s) = Real.pi := div_mul_cancel₀ Real.pi h1s_pos.ne'
      nlinarith
    have hmono : Real.sin (Real.pi - θ * s) ≤ Real.sin θstar :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], hθstar_le⟩ harg
    rw [Real.sin_pi_sub] at hmono
    exact pow_le_pow_left₀ hsin_nn hmono 2

/-- As `r → 0`, the optimal worst-case success probability approaches unity:
`P_min(r, π / (1 + √(r² + 1))) → 1` (Section III.B, `main.tex:269`). -/
theorem advection_minSuccessProb_optimal_tendsto_one :
    Filter.Tendsto
      (fun r : ℝ ↦ minSuccessProb (advectionMatrix 4 r) (Real.pi / (1 + Real.sqrt (r ^ 2 + 1))))
      (nhds 0) (nhds 1) := by
  have hev : ∀ᶠ r : ℝ in nhds 0,
      minSuccessProb (advectionMatrix 4 r) (Real.pi / (1 + Real.sqrt (r ^ 2 + 1))) =
        Real.sin (Real.pi / (1 + Real.sqrt (r ^ 2 + 1))) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with r _
    have hs_ge1 : 1 ≤ Real.sqrt (r ^ 2 + 1) := Real.one_le_sqrt.mpr (by nlinarith)
    have h1s_pos : 0 < 1 + Real.sqrt (r ^ 2 + 1) := by linarith
    have hmin := advection_minSuccessProb_eq_min r (Real.pi / (1 + Real.sqrt (r ^ 2 + 1)))
    have harg : Real.pi / (1 + Real.sqrt (r ^ 2 + 1)) * Real.sqrt (r ^ 2 + 1) =
        Real.pi - Real.pi / (1 + Real.sqrt (r ^ 2 + 1)) := by
      field_simp [h1s_pos.ne']; ring
    rw [hmin, harg, Real.sin_pi_sub, min_self]
  rw [Filter.tendsto_congr' hev]
  have hcont : Continuous (fun r : ℝ ↦ Real.sin (Real.pi / (1 + Real.sqrt (r ^ 2 + 1))) ^ 2) := by
    have hden : ∀ r : ℝ, 1 + Real.sqrt (r ^ 2 + 1) ≠ 0 := fun r ↦ by
      linarith [Real.sqrt_nonneg (r ^ 2 + 1)]
    exact ((Real.continuous_sin.comp
      (continuous_const.div
        (continuous_const.add ((continuous_pow 2 |>.add continuous_const).sqrt)) hden)).pow 2)
  have ht := hcont.tendsto 0
  have hval : Real.sin (Real.pi / (1 + Real.sqrt ((0 : ℝ) ^ 2 + 1))) ^ 2 = 1 := by
    norm_num [Real.sin_pi_div_two]
  rwa [hval] at ht

end SuccessProbability

section OverallErrorBound

/-- Exact piecewise overall error bound per unit non-dimensional simulation time `ε / T`
(Eq. (17), `main.tex:282-298`) for `0 < r ≤ 1` and `0 < θ ≤ π / 2`. -/
theorem advection_overallErrorPerTime_eq {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    let s := Real.sqrt (r ^ 2 + 1)
    advectionOverallErrorPerTime r θ =
      if θ ≤ Real.pi / (1 + s) then
        (1 / (2 * r)) *
          ((Real.cos θ - Real.cos (θ * s)) * Real.cot θ ^ 2 +
            Real.sin θ * s - Real.sin (θ * s))
      else
        (1 / (2 * r)) *
          ((Real.cos θ - Real.cos (θ * s)) * Real.cot (θ * s) ^ 2 +
            Real.sin θ * s - Real.sin (θ * s)) := by
  intro s
  have hθs_lt_pi : θ * s < Real.pi := mul_sqrt_lt_pi hr0.le hr1 hθpi
  rw [advectionOverallErrorPerTime_eq_div, advection_norm_errorMatrixA r hθ0.le hθpi,
    advection_norm_errorMatrixI hθ0.le hθs_lt_pi.le,
    advection_minSuccessProb_eq_piecewise hr0.le hr1 hθ0 hθpi]
  have hsin1_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (θ * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) hθs_lt_pi
  have hcot_id : ∀ x : ℝ, Real.sin x ≠ 0 → (1 - Real.sin x ^ 2) / Real.sin x ^ 2 = Real.cot x ^ 2
      := by
    intro x _
    rw [Real.cot_eq_cos_div_sin, div_pow, Real.cos_sq']
  split_ifs with hle
  · rw [hcot_id θ hsin1_pos.ne']
    ring
  · rw [hcot_id (θ * s) hsin2_pos.ne']
    ring

/-- Helper limit: `(√(r² + 1) - 1) / r² → 1 / 2` as `r → 0+`. -/
private lemma tendsto_sqrt_sub_one_div_sq :
    Filter.Tendsto (fun r : ℝ ↦ (Real.sqrt (r ^ 2 + 1) - 1) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (Real.sqrt (r ^ 2 + 1) - 1) / r ^ 2 = 1 / (Real.sqrt (r ^ 2 + 1) + 1) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hden : Real.sqrt (r ^ 2 + 1) + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (r ^ 2 + 1)]
    have hprod : (Real.sqrt (r ^ 2 + 1) - 1) * (Real.sqrt (r ^ 2 + 1) + 1) = r ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ r ^ 2 + 1 by positivity)]
    field_simp [hr0, hden]
    linarith
  rw [Filter.tendsto_congr' hev]
  have hcont : Continuous (fun r : ℝ ↦ 1 / (Real.sqrt (r ^ 2 + 1) + 1)) :=
    continuous_const.div ((continuous_pow 2 |>.add continuous_const).sqrt.add continuous_const)
      (fun r ↦ by linarith [Real.sqrt_nonneg (r ^ 2 + 1)])
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hval : (1 : ℝ) / (Real.sqrt ((0 : ℝ) ^ 2 + 1) + 1) = 1 / 2 := by norm_num
  rwa [hval] at ht

/-- Helper limit via derivative slope: for any `f` differentiable at `θ`,
`(f(θ √(r² + 1)) - f(θ)) / r² → (θ / 2) * f'(θ)` as `r → 0+`. -/
private lemma tendsto_comp_sqrt_sub_div_sq {f : ℝ → ℝ} {θ f' : ℝ}
    (hf : HasDerivAt f f' θ) :
    Filter.Tendsto (fun r : ℝ ↦ (f (θ * Real.sqrt (r ^ 2 + 1)) - f θ) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (θ * f' / 2)) := by
  by_cases hθ : θ = 0
  · subst hθ
    simp only [zero_mul, sub_self, zero_div]
    exact tendsto_const_nhds
  · have hslope : Filter.Tendsto (fun t : ℝ ↦ (f (θ + t) - f θ) / t) (nhdsWithin 0 {0}ᶜ)
        (nhds f') := by
      simpa [slope_def_field, div_eq_inv_mul] using hf.tendsto_slope_zero
    have hg : Filter.Tendsto (fun r : ℝ ↦ θ * (Real.sqrt (r ^ 2 + 1) - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun r : ℝ ↦ θ * (Real.sqrt (r ^ 2 + 1) - 1)) :=
          continuous_const.mul
            (((continuous_pow 2 |>.add continuous_const).sqrt).sub continuous_const)
        have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have hval : θ * (Real.sqrt ((0 : ℝ) ^ 2 + 1) - 1) = 0 := by norm_num
        rwa [hval] at ht
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hgt : 1 < Real.sqrt (r ^ 2 + 1) := by
          have h1 : (1 : ℝ) < r ^ 2 + 1 := by nlinarith [Set.mem_Ioi.mp hr]
          simpa using Real.sqrt_lt_sqrt zero_le_one h1
        exact mul_ne_zero hθ (sub_ne_zero.mpr hgt.ne')
    have hcomp := hslope.comp hg
    have hprod := (hcomp.mul (tendsto_const_nhds (x := θ))).mul tendsto_sqrt_sub_one_div_sq
    have hlim : f' * θ * (1 / 2) = θ * f' / 2 := by ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hgt : 1 < Real.sqrt (r ^ 2 + 1) := by
      have h1 : (1 : ℝ) < r ^ 2 + 1 := by nlinarith [Set.mem_Ioi.mp hr]
      simpa using Real.sqrt_lt_sqrt zero_le_one h1
    have hs1 : Real.sqrt (r ^ 2 + 1) - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have harg : θ + θ * (Real.sqrt (r ^ 2 + 1) - 1) = θ * Real.sqrt (r ^ 2 + 1) := by ring
    simp only [Function.comp_apply, harg]
    field_simp [hθ, hs1, hr0]

/-- Exact linear asymptotic slope of the 4x4 advection overall error bound as `r → 0+`
(Sections III.C-IV, `main.tex:298, 325, 332`): for every `0 < θ ≤ π / 2`,
`(ε / T) / r → (1/4) (θ cos²(θ) / sin(θ) + sin(θ) - θ cos(θ)) > 0`
(which equals `1 / 4` at `θ = π / 2`). -/
theorem advection_overallErrorPerTime_div_r_tendsto {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) :
    Filter.Tendsto (fun r : ℝ ↦ advectionOverallErrorPerTime r θ / r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 4) * (θ * Real.cos θ ^ 2 / Real.sin θ + Real.sin θ - θ * Real.cos θ))) := by
  have hcos_lim : Filter.Tendsto
      (fun r : ℝ ↦ (Real.cos θ - Real.cos (θ * Real.sqrt (r ^ 2 + 1))) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (θ * Real.sin θ / 2)) := by
    have h := (tendsto_comp_sqrt_sub_div_sq (Real.hasDerivAt_cos θ)).neg
    have hlim : -(θ * -Real.sin θ / 2) = θ * Real.sin θ / 2 := by ring
    rw [hlim] at h
    exact h.congr fun r ↦ by ring
  have hsin_lim : Filter.Tendsto
      (fun r : ℝ ↦
        (Real.sin θ * Real.sqrt (r ^ 2 + 1) - Real.sin (θ * Real.sqrt (r ^ 2 + 1))) / r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sin θ - θ * Real.cos θ) / 2)) := by
    have h1 := tendsto_sqrt_sub_one_div_sq.const_mul (Real.sin θ)
    have h2 := tendsto_comp_sqrt_sub_div_sq (Real.hasDerivAt_sin θ)
    have h := h1.sub h2
    have hlim : Real.sin θ * (1 / 2) - θ * Real.cos θ / 2 = (Real.sin θ - θ * Real.cos θ) / 2
        := by ring
    rw [hlim] at h
    exact h.congr fun r ↦ by ring
  rcases lt_or_eq_of_le hθpi with hθlt | rfl
  · -- Branch 1: `θ < π / 2`, eventually `θ ≤ π / (1 + √(r² + 1))`
    have hthresh : Filter.Tendsto (fun r : ℝ ↦ Real.pi / (1 + Real.sqrt (r ^ 2 + 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
      have hcont : Continuous (fun r : ℝ ↦ Real.pi / (1 + Real.sqrt (r ^ 2 + 1))) :=
        continuous_const.div
          (continuous_const.add ((continuous_pow 2 |>.add continuous_const).sqrt))
          (fun r ↦ by linarith [Real.sqrt_nonneg (r ^ 2 + 1)])
      have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hval : Real.pi / (1 + Real.sqrt ((0 : ℝ) ^ 2 + 1)) = Real.pi / 2 := by norm_num
      rwa [hval] at ht
    have hev_branch : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        r ≤ 1 ∧ θ ≤ Real.pi / (1 + Real.sqrt (r ^ 2 + 1)) := by
      have hle1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 :=
        (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
          (Iio_mem_nhds zero_lt_one)
      have hgt : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), θ < Real.pi / (1 + Real.sqrt (r ^ 2 + 1)) :=
        hthresh.eventually (Ioi_mem_nhds hθlt)
      filter_upwards [hle1, hgt] with r hr1 hgt'
      exact ⟨hr1.le, hgt'.le⟩
    have hev_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        advectionOverallErrorPerTime r θ / r =
          (1 / 2) * (((Real.cos θ - Real.cos (θ * Real.sqrt (r ^ 2 + 1))) / r ^ 2) *
              Real.cot θ ^ 2 +
            (Real.sin θ * Real.sqrt (r ^ 2 + 1) - Real.sin (θ * Real.sqrt (r ^ 2 + 1))) / r ^ 2)
        := by
      filter_upwards [self_mem_nhdsWithin, hev_branch] with r hr ⟨hr1, hle⟩
      rw [advection_overallErrorPerTime_eq hr hr1 hθ0 hθlt.le]
      simp only [hle, ↓reduceIte]
      ring
    rw [Filter.tendsto_congr' hev_eq]
    have hcomb := ((hcos_lim.mul_const (Real.cot θ ^ 2)).add hsin_lim).const_mul (1 / 2)
    have hsin_ne : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne'
    have hlim : (1 / 2) * (θ * Real.sin θ / 2 * Real.cot θ ^ 2 +
        (Real.sin θ - θ * Real.cos θ) / 2) =
        (1 / 4) * (θ * Real.cos θ ^ 2 / Real.sin θ + Real.sin θ - θ * Real.cos θ) := by
      rw [Real.cot_eq_cos_div_sin, div_pow]
      field_simp [hsin_ne]
      ring
    rwa [hlim] at hcomb
  · -- Branch 2: `θ = π / 2`, always `π / 2 > π / (1 + √(r² + 1))` for `r > 0`
    have hcot_lim : Filter.Tendsto
        (fun r : ℝ ↦ Real.cot ((Real.pi / 2) * Real.sqrt (r ^ 2 + 1)) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have harg : Filter.Tendsto (fun r : ℝ ↦ (Real.pi / 2) * Real.sqrt (r ^ 2 + 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
        have hcont : Continuous (fun r : ℝ ↦ (Real.pi / 2) * Real.sqrt (r ^ 2 + 1)) :=
          continuous_const.mul ((continuous_pow 2 |>.add continuous_const).sqrt)
        have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have hval : (Real.pi / 2) * Real.sqrt ((0 : ℝ) ^ 2 + 1) = Real.pi / 2 := by norm_num
        rwa [hval] at ht
      have hcot : Filter.Tendsto
          (fun r : ℝ ↦ (Real.cos ((Real.pi / 2) * Real.sqrt (r ^ 2 + 1)) /
            Real.sin ((Real.pi / 2) * Real.sqrt (r ^ 2 + 1))) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) ^ 2))
          := ((Real.continuous_cos.tendsto _ |>.comp harg).div
            (Real.continuous_sin.tendsto _ |>.comp harg)
            (by norm_num [Real.sin_pi_div_two])).pow 2
      have hval : (Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2)) ^ 2 = 0 := by
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hval] at hcot
      exact hcot.congr fun r ↦ by rw [Real.cot_eq_cos_div_sin]
    have hev_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        advectionOverallErrorPerTime r (Real.pi / 2) / r =
          (1 / 2) * (((Real.cos (Real.pi / 2) -
              Real.cos ((Real.pi / 2) * Real.sqrt (r ^ 2 + 1))) / r ^ 2) *
              Real.cot ((Real.pi / 2) * Real.sqrt (r ^ 2 + 1)) ^ 2 +
            (Real.sin (Real.pi / 2) * Real.sqrt (r ^ 2 + 1) -
              Real.sin ((Real.pi / 2) * Real.sqrt (r ^ 2 + 1))) / r ^ 2) := by
      have hle1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 :=
        (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
          (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hle1] with r hr hr1
      have hs_gt1 : 1 < Real.sqrt (r ^ 2 + 1) := by
        have h1 : (1 : ℝ) < r ^ 2 + 1 := by nlinarith [Set.mem_Ioi.mp hr]
        simpa using Real.sqrt_lt_sqrt zero_le_one h1
      have hnot : ¬ (Real.pi / 2 ≤ Real.pi / (1 + Real.sqrt (r ^ 2 + 1))) := by
        push Not
        have h1s_pos : 0 < 1 + Real.sqrt (r ^ 2 + 1) := by linarith
        rw [div_lt_div_iff₀ h1s_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
      rw [advection_overallErrorPerTime_eq hr hr1.le hθ0 le_rfl]
      simp only [hnot, ↓reduceIte]
      ring
    rw [Filter.tendsto_congr' hev_eq]
    have hcomb := ((hcos_lim.mul hcot_lim).add hsin_lim).const_mul (1 / 2)
    have hlim : (1 / 2) * ((Real.pi / 2) * Real.sin (Real.pi / 2) / 2 * 0 +
        (Real.sin (Real.pi / 2) - (Real.pi / 2) * Real.cos (Real.pi / 2)) / 2) =
        (1 / 4) * ((Real.pi / 2) * Real.cos (Real.pi / 2) ^ 2 / Real.sin (Real.pi / 2) +
          Real.sin (Real.pi / 2) - (Real.pi / 2) * Real.cos (Real.pi / 2)) := by
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    rwa [hlim] at hcomb

/-- For every `0 < θ ≤ π / 2`, the 4x4 advection error bound per unit simulation time vanishes
as `r → 0+`: `ε / T → 0` (Sections III.C-III.D, `main.tex:298, 325`). -/
theorem advection_overallErrorPerTime_tendsto_zero {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) :
    Filter.Tendsto (fun r : ℝ ↦ advectionOverallErrorPerTime r θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 := advection_overallErrorPerTime_div_r_tendsto hθ0 hθpi
  have h2 : Filter.Tendsto (fun r : ℝ ↦ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact div_mul_cancel₀ _ (ne_of_gt hr)

/-- Strict positivity of the linear asymptotic coefficient of `ε / T` for `0 < θ ≤ π / 2`. -/
theorem advection_linear_slope_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    0 < (1 / 4) * (θ * Real.cos θ ^ 2 / Real.sin θ + Real.sin θ - θ * Real.cos θ) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hge : θ * Real.cos θ ≤ Real.sin θ := mul_cos_le_sin hθ0.le hθpi
  rcases lt_or_eq_of_le hθpi with hlt | rfl
  · have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hterm_pos : 0 < θ * Real.cos θ ^ 2 / Real.sin θ := by positivity
    linarith
  · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

end OverallErrorBound

end Papers.arxiv_2312_09784
