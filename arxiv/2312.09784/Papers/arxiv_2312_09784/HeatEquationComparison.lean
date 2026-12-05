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
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2312_09784.Circulant4

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat-Equation Error Comparison for Hamiltonian Simulation

This module formalizes Section III.D (Eq. (19), `main.tex:300-325`) of Peter Brearley and
Sylvain Laizet, *"Quantum Algorithm for Solving the Advection Equation using Hamiltonian
Simulation"* (`arXiv:2312.09784`, Phys. Rev. A 110, 012430 (2024)), showing that applying the
Gingrich-Williams block-encoded Hamiltonian simulation method to the 1D explicit heat equation
yields an error bound that diverges at `r_h → 1/4` and `r_h → 1/2⁻`, fails to vanish as
`r_h → 0⁺`, and has a local minimum around `6` at `r_h = 1/3, θ = π/2`.

## Main results

* `dft4Eig_heatRow`: DFT eigenvalues `1, 1 - 2 r_h, 1 - 4 r_h, 1 - 2 r_h` of `heatMatrix 4 r_h`.
* `heat_norm_errorMatrixA_eq`, `heat_norm_errorMatrixI_eq`, `heat_minSuccessProb_eq`: exact
  spectral norms `‖E_{A,heat}‖₂`, `‖E_{I,heat}‖₂`, and worst-case success probability `P_min`
  for `0 < r_h < 1/2` and `0 < θ ≤ π/2`.
* `heat_overallErrorPerTime_eq`: exact piecewise closed form Eq. (19) (`main.tex:308-325`) on
  `(0, 1/4) ∪ (1/4, 1/2)`.
* `heat_overallErrorPerTime_tendsto_atTop_quarter` and
  `heat_overallErrorPerTime_tendsto_atTop_half`: divergence `ε / T → +∞` as `r_h → 1/4` and
  `r_h → 1/2⁻`.
* `heat_overallErrorPerTime_tendsto_zero_right`, `heat_zero_limit_pi_div_two`, and
  `heat_zero_limit_pos`: non-vanishing limit `ε / T → 2(sin θ - θ cos θ) + 2 θ cos² θ / sin θ > 0`
  as `r_h → 0⁺` (which equals `2` at `θ = π/2`).
* `heat_overallErrorPerTime_one_third_pi_div_two` and
  `heat_overallErrorPerTime_isLocalMin_one_third`: at `θ = π/2`, `r_h = 1/3` gives
  `(3 + 27 √3) / 8 ∈ (6, 7)` and is a local minimum of `ε / T`.
-/

public section

namespace Papers.arxiv_2312_09784

open scoped Matrix

section CirculantHelpers

private lemma fin4_vec0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma fin4_vec1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma fin4_vec2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma fin4_vec3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma fun_fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma dft4Eig_smul_sub (c : ℂ) (v w : Fin 4 → ℂ) (k : Fin 4) :
    dft4Eig (c • v - w) k = c * dft4Eig v k - dft4Eig w k := by
  match k with
  | 0 => simp only [dft4Eig_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | 1 => simp only [dft4Eig_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | 2 => simp only [dft4Eig_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  | 3 => simp only [dft4Eig_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- For any real `x` and `θ`, `x * (θ * sinc(θ * |x|)) = sin(θ * x)`. -/
private lemma real_mul_sinc_norm (x θ : ℝ) :
    (x : ℂ) * ((θ : ℂ) * (Real.sinc (θ * ‖(x : ℂ)‖) : ℂ)) = (Real.sin (θ * x) : ℂ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hθ : θ = 0
    · subst hθ; simp
    · have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
      rw [Real.sinc_of_ne_zero (mul_ne_zero hθ habs)]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [abs_of_neg hlt, mul_neg, Real.sin_neg]
        field_simp [hθ, hx]
      · rw [abs_of_pos hgt]
        field_simp [hθ, hx]

/-- For any real `x` and `θ`, `cos(θ * ‖(x : ℂ)‖) = cos(θ * x)`. -/
private lemma cos_mul_norm_ofReal (x θ : ℝ) :
    Real.cos (θ * ‖(x : ℂ)‖) = Real.cos (θ * x) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]

/-- The four DFT eigenvalues of `heatMatrix 4 rh` are `1, 1 - 2 rh, 1 - 4 rh, 1 - 2 rh`. -/
theorem dft4Eig_heatRow (rh : ℝ) :
    dft4Eig (heatRow 4 rh) 0 = 1 ∧
      dft4Eig (heatRow 4 rh) 1 = ((1 - 2 * rh : ℝ) : ℂ) ∧
      dft4Eig (heatRow 4 rh) 2 = ((1 - 4 * rh : ℝ) : ℂ) ∧
      dft4Eig (heatRow 4 rh) 3 = ((1 - 2 * rh : ℝ) : ℂ) := by
  have hm1 : (-1 : Fin 4) = 3 := by decide
  have h0 : heatRow 4 rh 0 = ((1 - 2 * rh : ℝ) : ℂ) := by simp [heatRow_apply, hm1]
  have h1 : heatRow 4 rh 1 = (rh : ℂ) := by simp [heatRow_apply, hm1]
  have h2 : heatRow 4 rh 2 = 0 := by simp [heatRow_apply, hm1]
  have h3 : heatRow 4 rh 3 = (rh : ℂ) := by simp [heatRow_apply, hm1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dft4Eig_zero, h0, h1, h2, h3, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · simp only [dft4Eig_one, h0, h1, h2, h3, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · simp only [dft4Eig_two, h0, h1, h2, h3, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  · simp only [dft4Eig_three, h0, h1, h2, h3, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

/-- Circulant representation of `approxA (heatMatrix 4 rh) θ` in terms of its DFT eigenvalues
`sin(θ), sin(θ - 2 rh θ), sin(θ - 4 rh θ), sin(θ - 2 rh θ)`. -/
theorem heat_approxA_eq (rh θ : ℝ) :
    approxA (heatMatrix 4 rh) θ = Matrix.circulant (idft4 ![
      (Real.sin θ : ℂ),
      (Real.sin (θ - 2 * rh * θ) : ℂ),
      (Real.sin (θ - 4 * rh * θ) : ℂ),
      (Real.sin (θ - 2 * rh * θ) : ℂ)]) := by
  rw [heatMatrix_eq_circulant, approxA_circulant4]
  congr 2
  obtain ⟨he0, he1, he2, he3⟩ := dft4Eig_heatRow rh
  apply fun_fin4_ext
  · simp only [he0, fin4_vec0]
    simpa [mul_one] using real_mul_sinc_norm 1 θ
  · simp only [he1, fin4_vec1]
    have harg : θ * (1 - 2 * rh) = θ - 2 * rh * θ := by ring
    simpa [harg] using real_mul_sinc_norm (1 - 2 * rh) θ
  · simp only [he2, fin4_vec2]
    have harg : θ * (1 - 4 * rh) = θ - 4 * rh * θ := by ring
    simpa [harg] using real_mul_sinc_norm (1 - 4 * rh) θ
  · simp only [he3, fin4_vec3]
    have harg : θ * (1 - 2 * rh) = θ - 2 * rh * θ := by ring
    simpa [harg] using real_mul_sinc_norm (1 - 2 * rh) θ

/-- Circulant representation of `approxI (heatMatrix 4 rh) θ` in terms of its DFT eigenvalues
`cos(θ), cos(θ - 2 rh θ), cos(θ - 4 rh θ), cos(θ - 2 rh θ)`. -/
theorem heat_approxI_eq (rh θ : ℝ) :
    approxI (heatMatrix 4 rh) θ = Matrix.circulant (idft4 ![
      (Real.cos θ : ℂ),
      (Real.cos (θ - 2 * rh * θ) : ℂ),
      (Real.cos (θ - 4 * rh * θ) : ℂ),
      (Real.cos (θ - 2 * rh * θ) : ℂ)]) := by
  rw [heatMatrix_eq_circulant, approxI_circulant4]
  congr 2
  obtain ⟨he0, he1, he2, he3⟩ := dft4Eig_heatRow rh
  apply fun_fin4_ext
  · simp only [he0, fin4_vec0, norm_one, mul_one]
  · simp only [he1, fin4_vec1]
    have harg : θ * (1 - 2 * rh) = θ - 2 * rh * θ := by ring
    rw [cos_mul_norm_ofReal, harg]
  · simp only [he2, fin4_vec2]
    have harg : θ * (1 - 4 * rh) = θ - 4 * rh * θ := by ring
    rw [cos_mul_norm_ofReal, harg]
  · simp only [he3, fin4_vec3]
    have harg : θ * (1 - 2 * rh) = θ - 2 * rh * θ := by ring
    rw [cos_mul_norm_ofReal, harg]

end CirculantHelpers

section SpectralNormsAndPMin

/-- On `(0, π / 2)`, the function `x ↦ tan x / x` is strictly increasing. -/
private lemma strictMonoOn_tan_div_id :
    StrictMonoOn (fun x : ℝ ↦ Real.tan x / x) (Set.Ioo 0 (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    have hcos : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).ne'
    exact ((Real.continuousAt_tan.mpr hcos).div continuousAt_id hx.1.ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hd : HasDerivAt (fun t : ℝ ↦ Real.tan t / t)
        (((1 / Real.cos x ^ 2) * x - Real.tan x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_tan hcos_pos.ne').fun_div (hasDerivAt_id' x) hx_ne
    rw [hd.deriv]
    have hnum_eq : ((1 / Real.cos x ^ 2) * x - Real.tan x * 1) / x ^ 2 =
        (2 * x - Real.sin (2 * x)) / (2 * x ^ 2 * Real.cos x ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
      field_simp [hcos_pos.ne', hx_ne]
    rw [hnum_eq]
    have hsin_lt : Real.sin (2 * x) < 2 * x := Real.sin_lt (by linarith [hx.1])
    exact div_pos (by linarith) (by positivity)

/-- If `a + b > 0`, then `max |a| |b|` equals `|a|` when `a ≥ b` and `|b|` when `a ≤ b`. -/
private lemma max_abs_eq_of_add_pos {a b : ℝ} (hsum : 0 < a + b) :
    (a ≥ b → max |a| |b| = |a|) ∧ (a ≤ b → max |a| |b| = |b|) := by
  constructor
  · intro hge
    have ha : 0 < a := by linarith
    rw [abs_of_pos ha]
    exact max_eq_left (abs_le.mpr ⟨by linarith, hge⟩)
  · intro hle
    have hb : 0 < b := by linarith
    rw [abs_of_pos hb]
    exact max_eq_right (abs_le.mpr ⟨by linarith, hle⟩)

/-- Exact spectral norm of `heatErrorMatrixA rh θ` for `0 < rh < 1/2` and `0 < θ ≤ π / 2`
(Section III.D, Eq. (19), `main.tex:308-325`). -/
theorem heat_norm_errorMatrixA_eq {rh θ : ℝ} (hr0 : 0 < rh) (hrhalf : rh < 1 / 2)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heatErrorMatrixA rh θ)‖ =
      if rh ≤ 1 / 3 then
        |(8 * rh - 3) * Real.sin θ + Real.sin (θ - 4 * rh * θ) +
            2 * Real.sin (θ - 2 * rh * θ)| / (4 - 8 * rh)
      else
        |(1 - 4 * rh) * Real.sin θ + (4 * rh - 3) * Real.sin (θ - 4 * rh * θ) +
            (2 - 8 * rh) * Real.sin (θ - 2 * rh * θ)| / (4 - 8 * rh) := by
  set s0 := Real.sin θ
  set s1 := Real.sin (θ - 2 * rh * θ)
  set s2 := Real.sin (θ - 4 * rh * θ)
  have hden_pos : 0 < 1 - 2 * rh := by linarith
  have hden4_pos : 0 < 4 - 8 * rh := by linarith
  rw [heatErrorMatrixA_eq_sub, heat_approxA_eq rh θ, heatMatrix_eq_circulant]
  set w : Fin 4 → ℂ := ![(s0 : ℂ), (s1 : ℂ), (s2 : ℂ), (s1 : ℂ)]
  have hdiag : (Matrix.circulant (idft4 w)) 0 0 =
      (((s0 + 2 * s1 + s2) / 4 : ℝ) : ℂ) := by
    simp only [Matrix.circulant_apply, sub_self, idft4_zero, w, fin4_vec0, fin4_vec1, fin4_vec2,
      fin4_vec3, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hdiag, ← Matrix.circulant_smul, ← Matrix.circulant_sub, circulant4_l2_opNorm]
  set c : ℂ := (((s0 + 2 * s1 + s2) / 4 : ℝ) : ℂ) / ((1 - 2 * rh : ℝ) : ℂ)
  set e0 : ℝ := ((8 * rh - 3) * s0 + s2 + 2 * s1) / (4 - 8 * rh)
  set e1 : ℝ := (s0 - 2 * s1 + s2) / 4
  set e2 : ℝ := ((1 - 4 * rh) * s0 + (4 * rh - 3) * s2 + (2 - 8 * rh) * s1) / (4 - 8 * rh)
  obtain ⟨ha0, ha1, ha2, ha3⟩ := dft4Eig_heatRow rh
  have hc_eq : c = (((s0 + 2 * s1 + s2) / (4 - 8 * rh) : ℝ) : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_div, div_div]
    congr 2
    ring
  have he0 : dft4Eig (c • heatRow 4 rh - idft4 w) 0 = (e0 : ℂ) := by
    rw [dft4Eig_smul_sub, ha0, dft4Eig_idft4, hc_eq]
    simp only [w, fin4_vec0, e0]
    rw [mul_one, ← Complex.ofReal_sub]
    congr 1
    field_simp [hden4_pos.ne']
    ring
  have he1 : dft4Eig (c • heatRow 4 rh - idft4 w) 1 = (e1 : ℂ) := by
    rw [dft4Eig_smul_sub, ha1, dft4Eig_idft4, hc_eq]
    simp only [w, fin4_vec1, e1, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp [hden4_pos.ne']
    ring
  have he2 : dft4Eig (c • heatRow 4 rh - idft4 w) 2 = (e2 : ℂ) := by
    rw [dft4Eig_smul_sub, ha2, dft4Eig_idft4, hc_eq]
    simp only [w, fin4_vec2, e2, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp [hden4_pos.ne']
    ring
  have he3 : dft4Eig (c • heatRow 4 rh - idft4 w) 3 = (e1 : ℂ) := by
    rw [dft4Eig_smul_sub, ha3, dft4Eig_idft4, hc_eq]
    simp only [w, fin4_vec3, e1, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp [hden4_pos.ne']
    ring
  rw [he0, he1, he2, he3]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have htrace : e1 = -(e0 + e2) / 2 := by
    dsimp only [e0, e1, e2]
    field_simp [hden4_pos.ne']
    ring
  have he1_le : |e1| ≤ max |e0| |e2| := by
    rw [htrace, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |e0 + e2| ≤ |e0| + |e2| := abs_add_le e0 e2
    have h1 : |e0| ≤ max |e0| |e2| := le_max_left _ _
    have h2 : |e2| ≤ max |e0| |e2| := le_max_right _ _
    linarith
  have hmax_red : max (max |e0| |e1|) (max |e2| |e1|) = max |e0| |e2| := by
    apply le_antisymm
    · exact max_le (max_le (le_max_left _ _) he1_le) (max_le (le_max_right _ _) he1_le)
    · exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [hmax_red]
  -- Introduce `u = θ(1 - 2 rh)` and `h = 2 rh θ` so `θ = u + h` and `θ - 4 rh θ = u - h`
  set u := θ - 2 * rh * θ
  set h := 2 * rh * θ
  have hu_pos : 0 < u := by nlinarith
  have hu_lt : u < Real.pi / 2 := by nlinarith
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < Real.pi / 2 := by nlinarith
  have hh2_pos : 0 < h / 2 := by positivity
  have hh2_lt : h / 2 < Real.pi / 2 := by linarith
  have hs0_eq : s0 = Real.sin u * Real.cos h + Real.cos u * Real.sin h := by
    have harg : θ = u + h := by dsimp only [u, h]; ring
    dsimp only [s0]; rw [harg, Real.sin_add]
  have hs2_eq : s2 = Real.sin u * Real.cos h - Real.cos u * Real.sin h := by
    have harg : θ - 4 * rh * θ = u - h := by dsimp only [u, h]; ring
    dsimp only [s2]; rw [harg, Real.sin_sub]
  have hsum_eq : e0 + e2 = Real.sin u * (1 - Real.cos h) := by
    dsimp only [e0, e2]
    have h1 : ((8 * rh - 3) * s0 + s2 + 2 * s1) / (4 - 8 * rh) +
        ((1 - 4 * rh) * s0 + (4 * rh - 3) * s2 + (2 - 8 * rh) * s1) / (4 - 8 * rh) =
        s1 - (s0 + s2) / 2 := by
      field_simp [hden4_pos.ne']
      ring
    rw [h1, hs0_eq, hs2_eq]
    dsimp only [s1, u]
    ring
  have hcos_h_lt1 : Real.cos h < 1 := by
    have hcos0 : Real.cos 0 = 1 := Real.cos_zero
    rw [← hcos0]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hh_pos.le, by linarith [Real.pi_pos]⟩ hh_pos
  have hsin_u_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have hsum_pos : 0 < e0 + e2 := by
    rw [hsum_eq]
    exact mul_pos hsin_u_pos (by linarith)
  have hcos_u_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩
  have hcos_h2_pos : 0 < Real.cos (h / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hh2_lt⟩
  have hdiff_eq : e0 - e2 =
      (4 * Real.cos (h / 2) ^ 2 * Real.cos u * u * (h / 2)) / (θ * (1 - 2 * rh)) *
        (Real.tan u / u - Real.tan (h / 2) / (h / 2)) := by
    have hcos_dbl : Real.cos h = 2 * Real.cos (h / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (h / 2)
      rwa [show 2 * (h / 2) = h by ring] at this
    have hsin_dbl : Real.sin h = 2 * Real.sin (h / 2) * Real.cos (h / 2) := by
      have := Real.sin_two_mul (h / 2)
      rwa [show 2 * (h / 2) = h by ring] at this
    have hstep1 : e0 - e2 =
        ((3 * rh - 1) * s0 + 2 * rh * s1 + (1 - rh) * s2) / (1 - 2 * rh) := by
      dsimp only [e0, e2]
      rw [← sub_div, show (4 - 8 * rh : ℝ) = 4 * (1 - 2 * rh) by ring]
      field_simp [hden_pos.ne']
      ring
    rw [hstep1, hs0_eq, hs2_eq, hcos_dbl, hsin_dbl, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos]
    have hs1_eq : s1 = Real.sin u := rfl
    rw [hs1_eq]
    field_simp [hden_pos.ne', hθ0.ne', hu_pos.ne', hh2_pos.ne', hcos_u_pos.ne', hcos_h2_pos.ne']
    set su := Real.sin u
    set cu := Real.cos u
    set sh := Real.sin (h / 2)
    set ch := Real.cos (h / 2)
    have hu_eq : u = θ - 2 * rh * θ := rfl
    have hh_eq : h = 2 * rh * θ := rfl
    rw [hu_eq, hh_eq]
    ring
  have hfactor_pos : 0 < (4 * Real.cos (h / 2) ^ 2 * Real.cos u * u * (h / 2)) /
      (θ * (1 - 2 * rh)) := by positivity
  split_ifs with hle
  · have hge_arg : h / 2 ≤ u := by dsimp only [u, h]; nlinarith
    have htan_ge : Real.tan (h / 2) / (h / 2) ≤ Real.tan u / u :=
      strictMonoOn_tan_div_id.monotoneOn ⟨hh2_pos, hh2_lt⟩ ⟨hu_pos, hu_lt⟩ hge_arg
    have hdiff_nn : 0 ≤ e0 - e2 := by
      rw [hdiff_eq]
      exact mul_nonneg hfactor_pos.le (sub_nonneg.mpr htan_ge)
    rw [(max_abs_eq_of_add_pos hsum_pos).1 (by linarith)]
    dsimp only [e0]
    rw [abs_div, abs_of_pos hden4_pos]
  · push Not at hle
    have hlt_arg : u < h / 2 := by dsimp only [u, h]; nlinarith
    have htan_le : Real.tan u / u ≤ Real.tan (h / 2) / (h / 2) :=
      (strictMonoOn_tan_div_id ⟨hu_pos, hu_lt⟩ ⟨hh2_pos, hh2_lt⟩ hlt_arg).le
    have hdiff_np : e0 - e2 ≤ 0 := by
      rw [hdiff_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hfactor_pos.le (sub_nonpos.mpr htan_le)
    rw [(max_abs_eq_of_add_pos hsum_pos).2 (by linarith)]
    dsimp only [e2]
    rw [abs_div, abs_of_pos hden4_pos]

/-- Trigonometric identity connecting the `k = 0` eigenvalue of `heatErrorMatrixI` to Eq. (19):
`(-3 cos θ + 2 cos(θ - 2 rh θ) + cos(θ - 4 rh θ)) / 4 =
 (1/2) (sin(θ - 3 rh θ) + 3 sin(θ - rh θ)) sin(rh θ)`. -/
private lemma heat_errorMatrixI_trig_id (rh θ : ℝ) :
    (-3 * Real.cos θ + 2 * Real.cos (θ - 2 * rh * θ) + Real.cos (θ - 4 * rh * θ)) / 4 =
      (1 / 2) * (Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)) * Real.sin (rh * θ) := by
  have h1 : Real.cos (θ - 4 * rh * θ) - Real.cos (θ - 2 * rh * θ) =
      2 * Real.sin (θ - 3 * rh * θ) * Real.sin (rh * θ) := by
    have ha : θ - 4 * rh * θ = (θ - 3 * rh * θ) - rh * θ := by ring
    have hb : θ - 2 * rh * θ = (θ - 3 * rh * θ) + rh * θ := by ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  have h2 : Real.cos (θ - 2 * rh * θ) - Real.cos θ =
      2 * Real.sin (θ - rh * θ) * Real.sin (rh * θ) := by
    have ha : θ - 2 * rh * θ = (θ - rh * θ) - rh * θ := by ring
    have hb : θ = (θ - rh * θ) + rh * θ := by ring
    calc Real.cos (θ - 2 * rh * θ) - Real.cos θ
        = Real.cos ((θ - rh * θ) - rh * θ) - Real.cos ((θ - rh * θ) + rh * θ) := by
          rw [← ha, ← hb]
      _ = 2 * Real.sin (θ - rh * θ) * Real.sin (rh * θ) := by
          rw [Real.cos_sub, Real.cos_add]; ring
  linarith

/-- Exact spectral norm of `heatErrorMatrixI rh θ` for `0 < rh < 1/2` and `0 < θ ≤ π / 2`
(Section III.D, Eq. (19), `main.tex:308-325`):
`‖E_{I,heat}‖₂ = (1/2) |sin(θ - 3 rh θ) + 3 sin(θ - rh θ)| sin(rh θ)`. -/
theorem heat_norm_errorMatrixI_eq {rh θ : ℝ} (hr0 : 0 < rh) (hrhalf : rh < 1 / 2)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (heatErrorMatrixI rh θ)‖ =
      (1 / 2) * |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
        Real.sin (rh * θ) := by
  set c0 := Real.cos θ
  set c1 := Real.cos (θ - 2 * rh * θ)
  set c2 := Real.cos (θ - 4 * rh * θ)
  rw [heatErrorMatrixI_eq_sub, heat_approxI_eq rh θ]
  set w : Fin 4 → ℂ := ![(c0 : ℂ), (c1 : ℂ), (c2 : ℂ), (c1 : ℂ)]
  have hdiag : (Matrix.circulant (idft4 w)) 0 0 =
      (((c0 + 2 * c1 + c2) / 4 : ℝ) : ℂ) := by
    simp only [Matrix.circulant_apply, sub_self, idft4_zero, w, fin4_vec0, fin4_vec1, fin4_vec2,
      fin4_vec3, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hdiag, ← Matrix.circulant_single_one ℂ (Fin 4), ← Matrix.circulant_smul,
    ← Matrix.circulant_sub, circulant4_l2_opNorm]
  set c : ℂ := (((c0 + 2 * c1 + c2) / 4 : ℝ) : ℂ)
  set f0 : ℝ := (-3 * c0 + 2 * c1 + c2) / 4
  set f1 : ℝ := (c0 - 2 * c1 + c2) / 4
  set f2 : ℝ := (c0 + 2 * c1 - 3 * c2) / 4
  have h1_eig : ∀ k : Fin 4, dft4Eig (Pi.single (0 : Fin 4) (1 : ℂ)) k = 1 := by
    intro k
    fin_cases k <;> simp
  have hf0 : dft4Eig (c • Pi.single (0 : Fin 4) (1 : ℂ) - idft4 w) 0 = (f0 : ℂ) := by
    rw [dft4Eig_smul_sub, h1_eig 0, mul_one, dft4Eig_idft4]
    simp only [w, fin4_vec0, c, f0, ← Complex.ofReal_sub]
    congr 1; ring
  have hf1 : dft4Eig (c • Pi.single (0 : Fin 4) (1 : ℂ) - idft4 w) 1 = (f1 : ℂ) := by
    rw [dft4Eig_smul_sub, h1_eig 1, mul_one, dft4Eig_idft4]
    simp only [w, fin4_vec1, c, f1, ← Complex.ofReal_sub]
    congr 1; ring
  have hf2 : dft4Eig (c • Pi.single (0 : Fin 4) (1 : ℂ) - idft4 w) 2 = (f2 : ℂ) := by
    rw [dft4Eig_smul_sub, h1_eig 2, mul_one, dft4Eig_idft4]
    simp only [w, fin4_vec2, c, f2, ← Complex.ofReal_sub]
    congr 1; ring
  have hf3 : dft4Eig (c • Pi.single (0 : Fin 4) (1 : ℂ) - idft4 w) 3 = (f1 : ℂ) := by
    rw [dft4Eig_smul_sub, h1_eig 3, mul_one, dft4Eig_idft4]
    simp only [w, fin4_vec3, c, f1, ← Complex.ofReal_sub]
    congr 1; ring
  rw [hf0, hf1, hf2, hf3]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have htrace : f1 = -(f0 + f2) / 2 := by dsimp only [f0, f1, f2]; ring
  have hf1_le : |f1| ≤ max |f0| |f2| := by
    rw [htrace, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |f0 + f2| ≤ |f0| + |f2| := abs_add_le f0 f2
    have h1 : |f0| ≤ max |f0| |f2| := le_max_left _ _
    have h2 : |f2| ≤ max |f0| |f2| := le_max_right _ _
    linarith
  have hmax_red : max (max |f0| |f1|) (max |f2| |f1|) = max |f0| |f2| := by
    apply le_antisymm
    · exact max_le (max_le (le_max_left _ _) hf1_le) (max_le (le_max_right _ _) hf1_le)
    · exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [hmax_red]
  set u := θ - 2 * rh * θ
  set h := 2 * rh * θ
  have hu_pos : 0 < u := by nlinarith
  have hu_lt : u < Real.pi / 2 := by nlinarith
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < Real.pi / 2 := by nlinarith
  have hc0_eq : c0 = Real.cos u * Real.cos h - Real.sin u * Real.sin h := by
    have harg : θ = u + h := by dsimp only [u, h]; ring
    dsimp only [c0]; rw [harg, Real.cos_add]
  have hc2_eq : c2 = Real.cos u * Real.cos h + Real.sin u * Real.sin h := by
    have harg : θ - 4 * rh * θ = u - h := by dsimp only [u, h]; ring
    dsimp only [c2]; rw [harg, Real.cos_sub]
  have hcos_u_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩
  have hcos_h_lt1 : Real.cos h < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hh_pos.le, by linarith [Real.pi_pos]⟩ hh_pos
  have hsum_pos : 0 < f0 + f2 := by
    have hsum_eq : f0 + f2 = Real.cos u * (1 - Real.cos h) := by
      dsimp only [f0, f2, c1]
      rw [hc0_eq, hc2_eq]
      ring
    rw [hsum_eq]
    exact mul_pos hcos_u_pos (by linarith)
  have hdiff_pos : 0 < f0 - f2 := by
    have hdiff_eq : f0 - f2 = c2 - c0 := by dsimp only [f0, f2]; ring
    rw [hdiff_eq]
    have habs_lt : |θ - 4 * rh * θ| < θ := by
      rw [abs_lt]
      constructor <;> nlinarith
    have hc2_abs : c2 = Real.cos |θ - 4 * rh * θ| := by
      dsimp only [c2]
      rcases le_total 0 (θ - 4 * rh * θ) with h' | h'
      · rw [abs_of_nonneg h']
      · rw [abs_of_nonpos h', Real.cos_neg]
    rw [hc2_abs]
    have hgt : Real.cos θ < Real.cos |θ - 4 * rh * θ| :=
      Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨hθ0.le, by linarith [Real.pi_pos]⟩ habs_lt
    linarith
  rw [(max_abs_eq_of_add_pos hsum_pos).1 (by linarith)]
  have hf0_pos : 0 < f0 := by linarith
  rw [abs_of_pos hf0_pos]
  dsimp only [f0, c0, c1, c2]
  rw [heat_errorMatrixI_trig_id rh θ]
  have hsin_rh_pos : 0 < Real.sin (rh * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcomb_pos : 0 < Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ) := by
    have hprod_pos : 0 < (1 / 2) * (Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)) *
        Real.sin (rh * θ) := by
      rw [← heat_errorMatrixI_trig_id rh θ]
      exact hf0_pos
    nlinarith
  rw [abs_of_pos hcomb_pos]

/-- Exact piecewise worst-case postselection success probability `P_min` for the 4x4 heat
equation (`0 < rh < 1/2`, `0 < θ ≤ π / 2`, Section III.D, `main.tex:308-325`):
`sin²(θ - 4 rh θ)` for `rh ≤ 1/3` and `sin²(θ - 2 rh θ)` for `1/3 < rh < 1/2`. -/
theorem heat_minSuccessProb_eq {rh θ : ℝ} (hr0 : 0 < rh) (hrhalf : rh < 1 / 2)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    minSuccessProb (heatMatrix 4 rh) θ =
      if rh ≤ 1 / 3 then Real.sin (θ - 4 * rh * θ) ^ 2 else Real.sin (θ - 2 * rh * θ) ^ 2 := by
  set c0 := Real.cos θ
  set c1 := Real.cos (θ - 2 * rh * θ)
  set c2 := Real.cos (θ - 4 * rh * θ)
  rw [minSuccessProb_eq_one_sub_norm_sq, heat_approxI_eq rh θ, circulant4_l2_opNorm]
  simp only [dft4Eig_idft4, fin4_vec0, fin4_vec1, fin4_vec2, fin4_vec3,
    Complex.norm_real, Real.norm_eq_abs]
  have hc0_nn : 0 ≤ c0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hc1_nn : 0 ≤ c1 :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hc2_nn : 0 ≤ c2 :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [abs_of_nonneg hc0_nn, abs_of_nonneg hc1_nn, abs_of_nonneg hc2_nn]
  have hc0_le_c1 : c0 ≤ c1 :=
    Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
      ⟨hθ0.le, by linarith [Real.pi_pos]⟩ (by nlinarith)
  rw [max_eq_right hc0_le_c1, max_comm c2 c1, ← max_assoc, max_self]
  have hc2_abs : c2 = Real.cos |θ - 4 * rh * θ| := by
    dsimp only [c2]
    rcases le_total 0 (θ - 4 * rh * θ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  split_ifs with hle
  · have harg_le : |θ - 4 * rh * θ| ≤ θ - 2 * rh * θ := by
      rw [abs_le]; constructor <;> nlinarith
    have hc1_le_c2 : c1 ≤ c2 := by
      rw [hc2_abs]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by nlinarith [Real.pi_pos, harg_le]⟩
        ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩ harg_le
    rw [max_eq_right hc1_le_c2]
    linarith [Real.sin_sq_add_cos_sq (θ - 4 * rh * θ)]
  · push Not at hle
    have harg_le : θ - 2 * rh * θ ≤ |θ - 4 * rh * θ| := by
      have hneg : θ - 4 * rh * θ < 0 := by nlinarith
      rw [abs_of_neg hneg]; nlinarith
    have hc2_le_c1 : c2 ≤ c1 := by
      rw [hc2_abs]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by nlinarith, by nlinarith [Real.pi_pos]⟩
        ⟨abs_nonneg _, by
          have hneg : θ - 4 * rh * θ < 0 := by nlinarith
          rw [abs_of_neg hneg]; nlinarith [Real.pi_pos]⟩ harg_le
    rw [max_eq_left hc2_le_c1]
    linarith [Real.sin_sq_add_cos_sq (θ - 2 * rh * θ)]

/-- Exact piecewise overall error bound per unit non-dimensional simulation time `ε / T` for the
4x4 explicit heat equation (Eq. (19), `main.tex:308-325`), for `0 < θ ≤ π / 2` and
`0 < rh < 1/2` with `rh ≠ 1/4`. -/
theorem heat_overallErrorPerTime_eq {rh θ : ℝ} (hr0 : 0 < rh) (hrhalf : rh < 1 / 2)
    (hrq : rh ≠ 1 / 4) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    heatOverallErrorPerTime rh θ =
      if rh ≤ 1 / 3 then
        (1 / (2 * rh)) *
          (|(8 * rh - 3) * Real.sin θ + Real.sin (θ - 4 * rh * θ) +
              2 * Real.sin (θ - 2 * rh * θ)| / (2 - 4 * rh) +
            |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
              Real.cot (θ - 4 * rh * θ) ^ 2 * Real.sin (rh * θ))
      else
        (1 / (2 * rh)) *
          (|(1 - 4 * rh) * Real.sin θ + (4 * rh - 3) * Real.sin (θ - 4 * rh * θ) +
              (2 - 8 * rh) * Real.sin (θ - 2 * rh * θ)| / (2 - 4 * rh) +
            |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
              Real.cot (θ - 2 * rh * θ) ^ 2 * Real.sin (rh * θ)) := by
  rw [heatOverallErrorPerTime_eq_div, heat_norm_errorMatrixA_eq hr0 hrhalf hθ0 hθpi,
    heat_norm_errorMatrixI_eq hr0 hrhalf hθ0 hθpi, heat_minSuccessProb_eq hr0 hrhalf hθ0 hθpi]
  have hcot_id : ∀ x : ℝ, (1 - Real.sin x ^ 2) / Real.sin x ^ 2 = Real.cot x ^ 2 := fun x ↦ by
    rw [Real.cot_eq_cos_div_sin, div_pow, Real.cos_sq']
  have hden2 : (4 - 8 * rh : ℝ) = 2 * (2 - 4 * rh) := by ring
  have hden_ne : (2 - 4 * rh : ℝ) ≠ 0 := by linarith
  have _ := hrq
  split_ifs with hle
  · rw [hcot_id (θ - 4 * rh * θ), hden2]
    field_simp [hr0.ne', hden_ne]
  · rw [hcot_id (θ - 2 * rh * θ), hden2]
    field_simp [hr0.ne', hden_ne]

end SpectralNormsAndPMin

section HeatAsymptotics

/-- Helper: if `f → L > 0` and `g → 0` with `g > 0` eventually, then `f / g → +∞`. -/
private lemma tendsto_div_atTop_of_pos_of_zero {α : Type*} {l : Filter α} {f g : α → ℝ} {L : ℝ}
    (hf : Filter.Tendsto f l (nhds L)) (hL : 0 < L)
    (hg : Filter.Tendsto g l (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Tendsto (fun x ↦ f x / g x) l Filter.atTop := by
  have hinv : Filter.Tendsto (fun x ↦ (g x)⁻¹) l Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hg
  simpa [div_eq_mul_inv] using hf.pos_mul_atTop hL hinv

/-- Divergence of the heat-equation error bound as `r_h → 1/4` (`r_h ≠ 1/4`)
(Section III.D, `main.tex:325`). -/
theorem heat_overallErrorPerTime_tendsto_atTop_quarter {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) :
    Filter.Tendsto (fun rh : ℝ ↦ heatOverallErrorPerTime rh θ)
      (nhdsWithin (1 / 4) {(1 / 4 : ℝ)}ᶜ) Filter.atTop := by
  let num : ℝ → ℝ := fun rh ↦
    (1 / (2 * rh)) * |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
      Real.sin (rh * θ) * Real.cos (θ - 4 * rh * θ) ^ 2
  let den : ℝ → ℝ := fun rh ↦ Real.sin (θ - 4 * rh * θ) ^ 2
  have hnum_cont : ContinuousAt num (1 / 4) := by
    have h1 : ContinuousAt (fun rh : ℝ ↦ (1 : ℝ) / (2 * rh)) (1 / 4) :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by norm_num)
    have h2 : ContinuousAt
        (fun rh : ℝ ↦ |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)|) (1 / 4) :=
      (continuous_abs.comp ((Real.continuous_sin.comp
        (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.sub (continuous_id.mul continuous_const)))))).continuousAt
    have h3 : ContinuousAt (fun rh : ℝ ↦ Real.sin (rh * θ)) (1 / 4) :=
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
    have h4 : ContinuousAt (fun rh : ℝ ↦ Real.cos (θ - 4 * rh * θ) ^ 2) (1 / 4) :=
      ((Real.continuous_cos.comp
        (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const))).pow
        2).continuousAt
    exact ((h1.mul h2).mul h3).mul h4
  have hL_pos : 0 < num (1 / 4) := by
    dsimp only [num]
    have hsin1 : 0 < Real.sin (θ / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin3 : 0 < Real.sin (3 * θ / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have harg1 : θ - 3 * (1 / 4 : ℝ) * θ = θ / 4 := by ring
    have harg2 : θ - (1 / 4 : ℝ) * θ = 3 * θ / 4 := by ring
    have harg3 : (1 / 4 : ℝ) * θ = θ / 4 := by ring
    have harg4 : θ - 4 * (1 / 4 : ℝ) * θ = 0 := by ring
    rw [harg1, harg2, harg3, harg4, Real.cos_zero, abs_of_pos (by linarith)]
    positivity
  have hden_tendsto : Filter.Tendsto den (nhdsWithin (1 / 4) {(1 / 4 : ℝ)}ᶜ)
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous den :=
        (Real.continuous_sin.comp
          (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const))).pow 2
      have ht := (hcont.tendsto (1 / 4)).mono_left
        (nhdsWithin_le_nhds (s := ({(1 / 4 : ℝ)}ᶜ : Set ℝ)))
      have hval : den (1 / 4) = 0 := by
        dsimp only [den]
        have : θ - 4 * (1 / 4 : ℝ) * θ = 0 := by ring
        rw [this, Real.sin_zero]; norm_num
      rwa [hval] at ht
    · have hball : ∀ᶠ rh : ℝ in nhdsWithin (1 / 4) {(1 / 4 : ℝ)}ᶜ,
          rh ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hball] with rh hne hmem
      have hne' : rh ≠ 1 / 4 := hne
      have harg_ne : θ - 4 * rh * θ ≠ 0 := by
        have : θ - 4 * rh * θ = θ * (1 - 4 * rh) := by ring
        rw [this]
        exact mul_ne_zero hθ0.ne' (by intro h; apply hne'; linarith)
      have hsin_ne : Real.sin (θ - 4 * rh * θ) ≠ 0 := by
        rcases lt_or_gt_of_ne harg_ne with hlt | hgt
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt (by nlinarith [hmem.2, Real.pi_pos])).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi hgt (by nlinarith [hmem.1, Real.pi_pos])).ne'
      exact sq_pos_of_ne_zero hsin_ne
  have hlb : Filter.Tendsto (fun rh ↦ num rh / den rh) (nhdsWithin (1 / 4) {(1 / 4 : ℝ)}ᶜ)
      Filter.atTop :=
    tendsto_div_atTop_of_pos_of_zero
      (hnum_cont.tendsto.mono_left nhdsWithin_le_nhds) hL_pos hden_tendsto
  refine Filter.tendsto_atTop_mono' _ ?_ hlb
  have hnbhd : ∀ᶠ rh : ℝ in nhdsWithin (1 / 4) {(1 / 4 : ℝ)}ᶜ,
      rh ∈ Set.Ioo (0 : ℝ) (1 / 3) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hnbhd] with rh hne hmem
  have hrq : rh ≠ 1 / 4 := hne
  rw [heat_overallErrorPerTime_eq hmem.1 (by linarith [hmem.2]) hrq hθ0 hθpi]
  simp only [hmem.2.le, ↓reduceIte]
  have h1_nn : 0 ≤ (1 / (2 * rh)) *
      (|(8 * rh - 3) * Real.sin θ + Real.sin (θ - 4 * rh * θ) +
          2 * Real.sin (θ - 2 * rh * θ)| / (2 - 4 * rh)) := by
    have : 0 < 2 - 4 * rh := by linarith [hmem.2]
    have : 0 < rh := hmem.1
    positivity
  have heq : (1 / (2 * rh)) *
      (|Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
        Real.cot (θ - 4 * rh * θ) ^ 2 * Real.sin (rh * θ)) = num rh / den rh := by
    dsimp only [num, den]
    rw [Real.cot_eq_cos_div_sin, div_pow]
    ring
  rw [mul_add, heq]
  linarith

/-- Divergence of the heat-equation error bound as `r_h → 1/2⁻`
(Section III.D, `main.tex:325`). -/
theorem heat_overallErrorPerTime_tendsto_atTop_half {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) :
    Filter.Tendsto (fun rh : ℝ ↦ heatOverallErrorPerTime rh θ)
      (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) Filter.atTop := by
  let num : ℝ → ℝ := fun rh ↦
    (1 / (2 * rh)) * |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
      Real.sin (rh * θ) * Real.cos (θ - 2 * rh * θ) ^ 2
  let den : ℝ → ℝ := fun rh ↦ Real.sin (θ - 2 * rh * θ) ^ 2
  have hnum_cont : ContinuousAt num (1 / 2) := by
    have h1 : ContinuousAt (fun rh : ℝ ↦ (1 : ℝ) / (2 * rh)) (1 / 2) :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by norm_num)
    have h2 : ContinuousAt
        (fun rh : ℝ ↦ |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)|) (1 / 2) :=
      (continuous_abs.comp ((Real.continuous_sin.comp
        (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.sub (continuous_id.mul continuous_const)))))).continuousAt
    have h3 : ContinuousAt (fun rh : ℝ ↦ Real.sin (rh * θ)) (1 / 2) :=
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
    have h4 : ContinuousAt (fun rh : ℝ ↦ Real.cos (θ - 2 * rh * θ) ^ 2) (1 / 2) :=
      ((Real.continuous_cos.comp
        (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const))).pow
        2).continuousAt
    exact ((h1.mul h2).mul h3).mul h4
  have hL_pos : 0 < num (1 / 2) := by
    dsimp only [num]
    have hsin : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have harg1 : θ - 3 * (1 / 2 : ℝ) * θ = -(θ / 2) := by ring
    have harg2 : θ - (1 / 2 : ℝ) * θ = θ / 2 := by ring
    have harg3 : (1 / 2 : ℝ) * θ = θ / 2 := by ring
    have harg4 : θ - 2 * (1 / 2 : ℝ) * θ = 0 := by ring
    rw [harg1, harg2, harg3, harg4, Real.sin_neg, Real.cos_zero]
    have hcomb : -Real.sin (θ / 2) + 3 * Real.sin (θ / 2) = 2 * Real.sin (θ / 2) := by ring
    rw [hcomb, abs_of_pos (by positivity)]
    positivity
  have hden_tendsto : Filter.Tendsto den (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous den :=
        (Real.continuous_sin.comp
          (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const))).pow 2
      have ht := (hcont.tendsto (1 / 2)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 / 2 : ℝ)))
      have hval : den (1 / 2) = 0 := by
        dsimp only [den]
        have : θ - 2 * (1 / 2 : ℝ) * θ = 0 := by ring
        rw [this, Real.sin_zero]; norm_num
      rwa [hval] at ht
    · have hgt : ∀ᶠ rh : ℝ in nhdsWithin (1 / 2) (Set.Iio (1 / 2)), (1 / 3 : ℝ) < rh :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hgt] with rh hlt hgt'
      have harg_pos : 0 < θ - 2 * rh * θ := by nlinarith [Set.mem_Iio.mp hlt]
      have hsin_pos : 0 < Real.sin (θ - 2 * rh * θ) :=
        Real.sin_pos_of_pos_of_lt_pi harg_pos (by nlinarith [Real.pi_pos])
      exact sq_pos_of_pos hsin_pos
  have hlb : Filter.Tendsto (fun rh ↦ num rh / den rh) (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
      Filter.atTop :=
    tendsto_div_atTop_of_pos_of_zero
      (hnum_cont.tendsto.mono_left nhdsWithin_le_nhds) hL_pos hden_tendsto
  refine Filter.tendsto_atTop_mono' _ ?_ hlb
  have hgt : ∀ᶠ rh : ℝ in nhdsWithin (1 / 2) (Set.Iio (1 / 2)), (1 / 3 : ℝ) < rh :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hgt] with rh hlt hgt'
  have hlt' : rh < 1 / 2 := Set.mem_Iio.mp hlt
  rw [heat_overallErrorPerTime_eq (by linarith) hlt' (by linarith) hθ0 hθpi]
  have hnot : ¬ (rh ≤ 1 / 3) := by linarith
  simp only [hnot, ↓reduceIte]
  have h1_nn : 0 ≤ (1 / (2 * rh)) *
      (|(1 - 4 * rh) * Real.sin θ + (4 * rh - 3) * Real.sin (θ - 4 * rh * θ) +
          (2 - 8 * rh) * Real.sin (θ - 2 * rh * θ)| / (2 - 4 * rh)) := by
    have : 0 < 2 - 4 * rh := by linarith
    have : 0 < rh := by linarith
    positivity
  have heq : (1 / (2 * rh)) *
      (|Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
        Real.cot (θ - 2 * rh * θ) ^ 2 * Real.sin (rh * θ)) = num rh / den rh := by
    dsimp only [num, den]
    rw [Real.cot_eq_cos_div_sin, div_pow]
    ring
  rw [mul_add, heq]
  linarith

/-- Helper derivative-slope limit: `(sin(θ - c * rh * θ) - sin θ) / rh → -c * θ * cos θ` as
`rh → 0⁺`. -/
private lemma tendsto_sin_shift_div (θ c : ℝ) :
    Filter.Tendsto (fun rh : ℝ ↦ (Real.sin (θ - c * rh * θ) - Real.sin θ) / rh)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c * θ * Real.cos θ)) := by
  have hd : HasDerivAt (fun rh : ℝ ↦ Real.sin (θ - c * rh * θ)) (-c * θ * Real.cos θ) 0 := by
    have hlin : HasDerivAt (fun rh : ℝ ↦ θ - c * rh * θ) (-(c * 1 * θ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) θ).fun_sub
        (((hasDerivAt_id' (0 : ℝ)).const_mul c).mul_const θ)
    have hcomp := (Real.hasDerivAt_sin (θ - c * (0 : ℝ) * θ)).comp (0 : ℝ) hlin
    have harg : θ - c * (0 : ℝ) * θ = θ := by ring
    have hval : Real.cos (θ - c * (0 : ℝ) * θ) * -(c * 1 * θ) = -c * θ * Real.cos θ := by
      rw [harg]; ring
    simpa only [Function.comp_def, hval] using hcomp
  have hslope : Filter.Tendsto
      (fun rh : ℝ ↦ (Real.sin (θ - c * rh * θ) - Real.sin (θ - c * (0 : ℝ) * θ)) / rh)
      (nhdsWithin 0 {0}ᶜ) (nhds (-c * θ * Real.cos θ)) := by
    simpa [slope_def_field, div_eq_inv_mul, zero_add] using hd.tendsto_slope_zero
  have harg : θ - c * (0 : ℝ) * θ = θ := by ring
  rw [harg] at hslope
  exact hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)

/-- Strict inequality `θ cos θ < sin θ` for `0 < θ ≤ π / 2`. -/
private lemma mul_cos_lt_sin {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    θ * Real.cos θ < Real.sin θ := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hmono : StrictMonoOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have hderiv : HasDerivAt f (t * Real.sin t) t := by
        have h1 := (Real.hasDerivAt_sin t).fun_sub
          ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))
        have hval : Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t := by ring
        simpa only [hval] using h1
      rw [hderiv.deriv]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have hlt : f 0 < f θ := hmono ⟨le_rfl, by positivity⟩ ⟨hθ0.le, hθpi⟩ hθ0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hlt
  linarith

/-- Non-vanishing limit of the heat-equation error bound as `r_h → 0⁺`
(Section III.D, `main.tex:325`): for every `0 < θ ≤ π / 2`,
`ε / T → 2 (sin θ - θ cos θ) + 2 θ cos² θ / sin θ`. -/
theorem heat_overallErrorPerTime_tendsto_zero_right {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) :
    Filter.Tendsto (fun rh : ℝ ↦ heatOverallErrorPerTime rh θ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * (Real.sin θ - θ * Real.cos θ) + 2 * θ * Real.cos θ ^ 2 / Real.sin θ)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  -- First term limit: `|(8 rh - 3) s0 + s2 + 2 s1| / (2 rh * (2 - 4 rh)) → 2(sin θ - θ cos θ)`
  have hA_quot : Filter.Tendsto
      (fun rh : ℝ ↦ ((8 * rh - 3) * Real.sin θ + Real.sin (θ - 4 * rh * θ) +
          2 * Real.sin (θ - 2 * rh * θ)) / rh)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * (Real.sin θ - θ * Real.cos θ))) := by
    have h4 := tendsto_sin_shift_div θ 4
    have h2 := (tendsto_sin_shift_div θ 2).const_mul 2
    have hcomb := ((tendsto_const_nhds (x := 8 * Real.sin θ)).add h4).add h2
    have hlim : 8 * Real.sin θ + -4 * θ * Real.cos θ + 2 * (-2 * θ * Real.cos θ) =
        8 * (Real.sin θ - θ * Real.cos θ) := by ring
    rw [hlim] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with rh hr
    have hr0 : rh ≠ 0 := ne_of_gt hr
    field_simp [hr0]
    ring
  have hA_lim : Filter.Tendsto
      (fun rh : ℝ ↦ (1 / (2 * rh)) *
        (|(8 * rh - 3) * Real.sin θ + Real.sin (θ - 4 * rh * θ) +
            2 * Real.sin (θ - 2 * rh * θ)| / (2 - 4 * rh)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (Real.sin θ - θ * Real.cos θ))) := by
    have hden : Filter.Tendsto (fun rh : ℝ ↦ (2 : ℝ) * (2 - 4 * rh))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
      have hcont : Continuous (fun rh : ℝ ↦ (2 : ℝ) * (2 - 4 * rh)) :=
        continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
      have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hval : (2 : ℝ) * (2 - 4 * (0 : ℝ)) = 4 := by norm_num
      rwa [hval] at ht
    have hdiv := hA_quot.abs.div hden (by norm_num)
    have hpos : 0 < 8 * (Real.sin θ - θ * Real.cos θ) := by
      linarith [mul_cos_lt_sin hθ0 hθpi]
    have hlim : |8 * (Real.sin θ - θ * Real.cos θ)| / 4 = 2 * (Real.sin θ - θ * Real.cos θ) := by
      rw [abs_of_pos hpos]; ring
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with rh hr
    simp only [Pi.div_apply]
    rw [abs_div, abs_of_pos hr, div_div, div_mul_div_comm, one_mul]
    congr 1
    ring
  -- Second term limit: `(1 / (2 rh)) * |...| * cot²(θ - 4 rh θ) * sin(rh θ) → 2 θ cos² θ / sin θ`
  have hsin_div : Filter.Tendsto (fun rh : ℝ ↦ Real.sin (rh * θ) / rh)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds θ) := by
    have hd : HasDerivAt (fun rh : ℝ ↦ Real.sin (rh * θ)) θ 0 := by
      have h1 := (Real.hasDerivAt_sin ((0 : ℝ) * θ)).comp (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).mul_const θ)
      have hval : Real.cos ((0 : ℝ) * θ) * (1 * θ) = θ := by simp
      simpa only [Function.comp_def, hval] using h1
    have hslope : Filter.Tendsto (fun rh : ℝ ↦ (Real.sin (rh * θ) - Real.sin ((0 : ℝ) * θ)) / rh)
        (nhdsWithin 0 {0}ᶜ) (nhds θ) := by
      simpa [slope_def_field, div_eq_inv_mul, zero_add] using hd.tendsto_slope_zero
    simp only [zero_mul, Real.sin_zero, sub_zero] at hslope
    exact hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
  have hamp : Filter.Tendsto
      (fun rh : ℝ ↦ |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.sin θ)) := by
    have hcont : Continuous
        (fun rh : ℝ ↦ |Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)|) :=
      continuous_abs.comp ((Real.continuous_sin.comp
        (continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.sub (continuous_id.mul continuous_const)))))
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hval : |Real.sin (θ - 3 * (0 : ℝ) * θ) + 3 * Real.sin (θ - (0 : ℝ) * θ)| =
        4 * Real.sin θ := by
      have : θ - 3 * (0 : ℝ) * θ = θ := by ring
      have h' : θ - (0 : ℝ) * θ = θ := by ring
      rw [this, h', show Real.sin θ + 3 * Real.sin θ = 4 * Real.sin θ by ring,
        abs_of_pos (by positivity)]
    rwa [hval] at ht
  have hcot : Filter.Tendsto (fun rh : ℝ ↦ Real.cot (θ - 4 * rh * θ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.cos θ ^ 2 / Real.sin θ ^ 2)) := by
    have harg : Filter.Tendsto (fun rh : ℝ ↦ θ - 4 * rh * θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds θ) := by
      have hcont : Continuous (fun rh : ℝ ↦ θ - 4 * rh * θ) :=
        continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
      have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hval : θ - 4 * (0 : ℝ) * θ = θ := by ring
      rwa [hval] at ht
    have hq := ((Real.continuous_cos.tendsto θ |>.comp harg).div
      (Real.continuous_sin.tendsto θ |>.comp harg) hsin_pos.ne').pow 2
    rw [div_pow] at hq
    exact hq.congr fun rh ↦ by
      simp only [Pi.div_apply, Function.comp_apply]
      rw [Real.cot_eq_cos_div_sin, div_pow]
  have hB_lim : Filter.Tendsto
      (fun rh : ℝ ↦ (1 / (2 * rh)) *
        (|Real.sin (θ - 3 * rh * θ) + 3 * Real.sin (θ - rh * θ)| *
          Real.cot (θ - 4 * rh * θ) ^ 2 * Real.sin (rh * θ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * θ * Real.cos θ ^ 2 / Real.sin θ)) := by
    have hcomb := ((hamp.mul hcot).mul hsin_div).const_mul (1 / 2)
    have hlim : (1 / 2) * (4 * Real.sin θ * (Real.cos θ ^ 2 / Real.sin θ ^ 2) * θ) =
        2 * θ * Real.cos θ ^ 2 / Real.sin θ := by
      field_simp [hsin_pos.ne']
      ring
    rw [hlim] at hcomb
    exact hcomb.congr fun rh ↦ by ring
  have htot := hA_lim.add hB_lim
  refine htot.congr' ?_
  have hltq : ∀ᶠ rh : ℝ in nhdsWithin 0 (Set.Ioi 0), rh < 1 / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hltq] with rh hr hlt
  rw [heat_overallErrorPerTime_eq hr (by linarith) (ne_of_lt hlt) hθ0 hθpi]
  have hle : rh ≤ 1 / 3 := by linarith
  simp only [hle, ↓reduceIte]
  ring

/-- At `θ = π / 2`, the `r_h → 0⁺` limit of the heat-equation error bound equals `2`
(Section III.D, `main.tex:325`). -/
theorem heat_zero_limit_pi_div_two :
    2 * (Real.sin (Real.pi / 2) - (Real.pi / 2) * Real.cos (Real.pi / 2)) +
      2 * (Real.pi / 2) * Real.cos (Real.pi / 2) ^ 2 / Real.sin (Real.pi / 2) = 2 := by
  simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- For every `0 < θ ≤ π / 2`, the `r_h → 0⁺` limit of the heat-equation error bound is strictly
positive, so the error cannot be driven to zero by decreasing `r_h`
(Section III.D, `main.tex:325`). -/
theorem heat_zero_limit_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    0 < 2 * (Real.sin θ - θ * Real.cos θ) + 2 * θ * Real.cos θ ^ 2 / Real.sin θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have h1 : 0 < Real.sin θ - θ * Real.cos θ := sub_pos.mpr (mul_cos_lt_sin hθ0 hθpi)
  have h2 : 0 ≤ 2 * θ * Real.cos θ ^ 2 / Real.sin θ := by positivity
  linarith

/-- Exact value of the heat-equation error bound at `r_h = 1/3, θ = π / 2`:
`(3 + 27 √3) / 8`, which lies in `(6, 7)` (Section III.D, `main.tex:325`). -/
theorem heat_overallErrorPerTime_one_third_pi_div_two :
    heatOverallErrorPerTime (1 / 3) (Real.pi / 2) = (3 + 27 * Real.sqrt 3) / 8 ∧
      (6 : ℝ) < heatOverallErrorPerTime (1 / 3) (Real.pi / 2) ∧
      heatOverallErrorPerTime (1 / 3) (Real.pi / 2) < 7 := by
  have hpi_half_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  have heq : heatOverallErrorPerTime (1 / 3) (Real.pi / 2) = (3 + 27 * Real.sqrt 3) / 8 := by
    rw [heat_overallErrorPerTime_eq (by norm_num) (by norm_num) (by norm_num) hpi_half_pos le_rfl]
    simp only [le_refl, ↓reduceIte]
    have harg1 : Real.pi / 2 - 4 * (1 / 3 : ℝ) * (Real.pi / 2) = -(Real.pi / 6) := by ring
    have harg2 : Real.pi / 2 - 2 * (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 := by ring
    have harg3 : Real.pi / 2 - 3 * (1 / 3 : ℝ) * (Real.pi / 2) = 0 := by ring
    have harg4 : Real.pi / 2 - (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 3 := by ring
    have harg5 : (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 := by ring
    rw [harg1, harg2, harg3, harg4, harg5, Real.cot_eq_cos_div_sin,
      Real.sin_neg, Real.cos_neg, Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi_div_six,
      Real.cos_pi_div_six, Real.sin_pi_div_three]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have ha1 : |(8 * (1 / 3 : ℝ) - 3) * 1 + -(1 / 2) + 2 * (1 / 2)| = 1 / 6 := by norm_num
    have ha2 : |0 + 3 * (Real.sqrt 3 / 2)| = 3 * Real.sqrt 3 / 2 := by
      rw [zero_add, abs_of_pos (by positivity)]
      ring
    rw [ha1, ha2]
    have hcot : (Real.sqrt 3 / 2 / -(1 / 2)) ^ 2 = 3 := by
      have : (Real.sqrt 3 / 2 / -(1 / 2)) ^ 2 = Real.sqrt 3 ^ 2 := by ring
      rw [this, hsq3]
    rw [hcot]
    ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [heq]
    have hsqrt3_lt : Real.sqrt 3 < (18 / 10 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- At `θ = π / 2`, `r_h = 1 / 3` is a local minimum of `r_h ↦ heatOverallErrorPerTime r_h (π / 2)`
(Section III.D, `main.tex:325`). -/
theorem heat_overallErrorPerTime_isLocalMin_one_third :
    IsLocalMin (fun rh : ℝ ↦ heatOverallErrorPerTime rh (Real.pi / 2)) (1 / 3) := by
  -- Express both branches smoothly around `r_h = 1/3` and show left deriv `< 0`, right deriv `> 0`
  let a1 : ℝ → ℝ := fun r ↦
    (8 * r - 3 + Real.cos (2 * Real.pi * r) + 2 * Real.cos (Real.pi * r)) / (2 - 4 * r)
  let a2 : ℝ → ℝ := fun r ↦
    (1 - 4 * r + (4 * r - 3) * Real.cos (2 * Real.pi * r) +
      (2 - 8 * r) * Real.cos (Real.pi * r)) / (2 - 4 * r)
  let B : ℝ → ℝ := fun r ↦ Real.sin (Real.pi * r) + (1 / 2) * Real.sin (2 * Real.pi * r)
  let g1 : ℝ → ℝ := fun r ↦ (a1 r + B r * Real.tan (2 * Real.pi * r) ^ 2) / (2 * r)
  let g2 : ℝ → ℝ := fun r ↦ (a2 r + B r * Real.tan (Real.pi * r) ^ 2) / (2 * r)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- Common trig values at `r = 1/3`
  have hpi3 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
  have h2pi3 : 2 * Real.pi * (1 / 3 : ℝ) = 2 * Real.pi / 3 := by ring
  have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have htan_pi3 : Real.tan (Real.pi / 3) = Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  have htan_2pi3 : Real.tan (2 * Real.pi / 3) = -Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, hsin_2pi3, hcos_2pi3]; ring
  -- Derivative of `B` at `1/3` is `0`, and `B (1/3) = 3 √3 / 4`
  have hB_val : B (1 / 3) = 3 * Real.sqrt 3 / 4 := by
    dsimp only [B]
    rw [hpi3, h2pi3, Real.sin_pi_div_three, hsin_2pi3]
    ring
  have hB_deriv : HasDerivAt B 0 (1 / 3) := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
        (Real.cos (Real.pi * (1 / 3 : ℝ)) * Real.pi) (1 / 3) := by
      have := (Real.hasDerivAt_sin (Real.pi * (1 / 3 : ℝ))).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul Real.pi)
      simpa only [Function.comp_def, mul_one] using this
    have hd2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * Real.pi * r))
        ((1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (1 / 3 : ℝ)) * (2 * Real.pi))) (1 / 3) := by
      have := ((Real.hasDerivAt_sin (2 * Real.pi * (1 / 3 : ℝ))).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul (2 * Real.pi))).const_mul (1 / 2 : ℝ)
      simpa only [Function.comp_def, mul_one] using this
    have hsum := hd1.fun_add hd2
    have hzero : Real.cos (Real.pi * (1 / 3 : ℝ)) * Real.pi +
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (1 / 3 : ℝ)) * (2 * Real.pi)) = 0 := by
      rw [hpi3, h2pi3, Real.cos_pi_div_three, hcos_2pi3]; ring
    simpa only [hzero] using hsum
  -- Value and derivative of `a1` at `1/3`
  have ha1_val : a1 (1 / 3) = 1 / 4 := by
    dsimp only [a1]
    rw [hpi3, h2pi3, Real.cos_pi_div_three, hcos_2pi3]; norm_num
  have ha1_deriv : HasDerivAt a1 (27 / 2 - 3 * Real.pi * Real.sqrt 3) (1 / 3) := by
    have hd_lin : HasDerivAt (fun r : ℝ ↦ 8 * r - 3) 8 (1 / 3) := by
      simpa using ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul 8).sub_const 3
    have hd_c2 : HasDerivAt (fun r : ℝ ↦ Real.cos (2 * Real.pi * r))
        (-Real.sin (2 * Real.pi * (1 / 3 : ℝ)) * (2 * Real.pi)) (1 / 3) := by
      have := (Real.hasDerivAt_cos (2 * Real.pi * (1 / 3 : ℝ))).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul (2 * Real.pi))
      simpa only [Function.comp_def, mul_one] using this
    have hd_c1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.cos (Real.pi * r))
        (2 * (-Real.sin (Real.pi * (1 / 3 : ℝ)) * Real.pi)) (1 / 3) := by
      have := ((Real.hasDerivAt_cos (Real.pi * (1 / 3 : ℝ))).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul Real.pi)).const_mul 2
      simpa only [Function.comp_def, mul_one] using this
    have hd_num := (hd_lin.fun_add hd_c2).fun_add hd_c1
    have hd_den : HasDerivAt (fun r : ℝ ↦ 2 - 4 * r) (-4) (1 / 3) := by
      simpa using (hasDerivAt_const (1 / 3 : ℝ) (2 : ℝ)).fun_sub
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul 4)
    have hq := hd_num.fun_div hd_den (by norm_num)
    have hval : ((8 + -Real.sin (2 * Real.pi * (1 / 3 : ℝ)) * (2 * Real.pi) +
          2 * (-Real.sin (Real.pi * (1 / 3 : ℝ)) * Real.pi)) * (2 - 4 * (1 / 3 : ℝ)) -
        (8 * (1 / 3 : ℝ) - 3 + Real.cos (2 * Real.pi * (1 / 3 : ℝ)) +
          2 * Real.cos (Real.pi * (1 / 3 : ℝ))) * (-4)) / (2 - 4 * (1 / 3 : ℝ)) ^ 2 =
        27 / 2 - 3 * Real.pi * Real.sqrt 3 := by
      rw [hpi3, h2pi3, Real.sin_pi_div_three, hsin_2pi3, Real.cos_pi_div_three, hcos_2pi3]
      ring
    simpa only [hval] using hq
  -- Value and derivative of `a2` at `1/3`
  have ha2_val : a2 (1 / 3) = 1 / 4 := by
    dsimp only [a2]
    rw [hpi3, h2pi3, Real.cos_pi_div_three, hcos_2pi3]; norm_num
  have ha2_deriv : HasDerivAt a2 (-27 / 2 + 3 * Real.pi * Real.sqrt 3) (1 / 3) := by
    have hd_lin : HasDerivAt (fun r : ℝ ↦ 1 - 4 * r) (-4) (1 / 3) := by
      simpa using (hasDerivAt_const (1 / 3 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul 4)
    have hd_c2 : HasDerivAt (fun r : ℝ ↦ Real.cos (2 * Real.pi * r))
        (-Real.sin (2 * Real.pi * (1 / 3 : ℝ)) * (2 * Real.pi)) (1 / 3) := by
      have := (Real.hasDerivAt_cos (2 * Real.pi * (1 / 3 : ℝ))).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul (2 * Real.pi))
      simpa only [Function.comp_def, mul_one] using this
    have hd_p1 : HasDerivAt (fun r : ℝ ↦ 4 * r - 3) 4 (1 / 3) := by
      simpa using ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul 4).sub_const 3
    have hd_c1 : HasDerivAt (fun r : ℝ ↦ Real.cos (Real.pi * r))
        (-Real.sin (Real.pi * (1 / 3 : ℝ)) * Real.pi) (1 / 3) := by
      have := (Real.hasDerivAt_cos (Real.pi * (1 / 3 : ℝ))).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul Real.pi)
      simpa only [Function.comp_def, mul_one] using this
    have hd_p2 : HasDerivAt (fun r : ℝ ↦ 2 - 8 * r) (-8) (1 / 3) := by
      simpa using (hasDerivAt_const (1 / 3 : ℝ) (2 : ℝ)).fun_sub
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul 8)
    have hd_num := (hd_lin.fun_add (hd_p1.fun_mul hd_c2)).fun_add (hd_p2.fun_mul hd_c1)
    have hd_den : HasDerivAt (fun r : ℝ ↦ 2 - 4 * r) (-4) (1 / 3) := by
      simpa using (hasDerivAt_const (1 / 3 : ℝ) (2 : ℝ)).fun_sub
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul 4)
    have hq := hd_num.fun_div hd_den (by norm_num)
    have hval : (((-4 + (4 * Real.cos (2 * Real.pi * (1 / 3 : ℝ)) +
          (4 * (1 / 3 : ℝ) - 3) * (-Real.sin (2 * Real.pi * (1 / 3 : ℝ)) * (2 * Real.pi)))) +
          (-8 * Real.cos (Real.pi * (1 / 3 : ℝ)) +
            (2 - 8 * (1 / 3 : ℝ)) * (-Real.sin (Real.pi * (1 / 3 : ℝ)) * Real.pi))) *
          (2 - 4 * (1 / 3 : ℝ)) -
        (1 - 4 * (1 / 3 : ℝ) + (4 * (1 / 3 : ℝ) - 3) * Real.cos (2 * Real.pi * (1 / 3 : ℝ)) +
          (2 - 8 * (1 / 3 : ℝ)) * Real.cos (Real.pi * (1 / 3 : ℝ))) * (-4)) /
          (2 - 4 * (1 / 3 : ℝ)) ^ 2 =
        -27 / 2 + 3 * Real.pi * Real.sqrt 3 := by
      rw [hpi3, h2pi3, Real.sin_pi_div_three, hsin_2pi3, Real.cos_pi_div_three, hcos_2pi3]
      ring
    simpa only [hval] using hq
  -- Derivatives of `tan(2 π r)²` and `tan(π r)²` at `1/3`
  have hT1_val : Real.tan (2 * Real.pi * (1 / 3 : ℝ)) ^ 2 = 3 := by
    rw [h2pi3, htan_2pi3, neg_sq, hsq3]
  have hT2_val : Real.tan (Real.pi * (1 / 3 : ℝ)) ^ 2 = 3 := by
    rw [hpi3, htan_pi3, hsq3]
  have hT1_deriv : HasDerivAt (fun r : ℝ ↦ Real.tan (2 * Real.pi * r) ^ 2)
      (-16 * Real.pi * Real.sqrt 3) (1 / 3) := by
    have hcos_ne : Real.cos (2 * Real.pi * (1 / 3 : ℝ)) ≠ 0 := by
      rw [h2pi3, hcos_2pi3]; norm_num
    have htan_d : HasDerivAt (fun r : ℝ ↦ Real.tan (2 * Real.pi * r))
        ((1 / Real.cos (2 * Real.pi * (1 / 3 : ℝ)) ^ 2) * (2 * Real.pi)) (1 / 3) := by
      have := (Real.hasDerivAt_tan hcos_ne).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul (2 * Real.pi))
      simpa only [Function.comp_def, mul_one] using this
    have hpow : HasDerivAt (fun r : ℝ ↦ Real.tan (2 * Real.pi * r) ^ 2)
        (((1 / Real.cos (2 * Real.pi * (1 / 3 : ℝ)) ^ 2) * (2 * Real.pi)) *
            Real.tan (2 * Real.pi * (1 / 3 : ℝ)) +
          Real.tan (2 * Real.pi * (1 / 3 : ℝ)) *
            ((1 / Real.cos (2 * Real.pi * (1 / 3 : ℝ)) ^ 2) * (2 * Real.pi))) (1 / 3) := by
      simpa only [sq] using htan_d.fun_mul htan_d
    have hval : ((1 / Real.cos (2 * Real.pi * (1 / 3 : ℝ)) ^ 2) * (2 * Real.pi)) *
          Real.tan (2 * Real.pi * (1 / 3 : ℝ)) +
        Real.tan (2 * Real.pi * (1 / 3 : ℝ)) *
          ((1 / Real.cos (2 * Real.pi * (1 / 3 : ℝ)) ^ 2) * (2 * Real.pi)) =
        -16 * Real.pi * Real.sqrt 3 := by
      rw [h2pi3, htan_2pi3, hcos_2pi3]; norm_num; ring
    simpa only [hval] using hpow
  have hT2_deriv : HasDerivAt (fun r : ℝ ↦ Real.tan (Real.pi * r) ^ 2)
      (8 * Real.pi * Real.sqrt 3) (1 / 3) := by
    have hcos_ne : Real.cos (Real.pi * (1 / 3 : ℝ)) ≠ 0 := by
      rw [hpi3, Real.cos_pi_div_three]; norm_num
    have htan_d : HasDerivAt (fun r : ℝ ↦ Real.tan (Real.pi * r))
        ((1 / Real.cos (Real.pi * (1 / 3 : ℝ)) ^ 2) * Real.pi) (1 / 3) := by
      have := (Real.hasDerivAt_tan hcos_ne).comp (1 / 3 : ℝ)
        ((hasDerivAt_id' (1 / 3 : ℝ)).const_mul Real.pi)
      simpa only [Function.comp_def, mul_one] using this
    have hpow : HasDerivAt (fun r : ℝ ↦ Real.tan (Real.pi * r) ^ 2)
        (((1 / Real.cos (Real.pi * (1 / 3 : ℝ)) ^ 2) * Real.pi) *
            Real.tan (Real.pi * (1 / 3 : ℝ)) +
          Real.tan (Real.pi * (1 / 3 : ℝ)) *
            ((1 / Real.cos (Real.pi * (1 / 3 : ℝ)) ^ 2) * Real.pi)) (1 / 3) := by
      simpa only [sq] using htan_d.fun_mul htan_d
    have hval : ((1 / Real.cos (Real.pi * (1 / 3 : ℝ)) ^ 2) * Real.pi) *
          Real.tan (Real.pi * (1 / 3 : ℝ)) +
        Real.tan (Real.pi * (1 / 3 : ℝ)) *
          ((1 / Real.cos (Real.pi * (1 / 3 : ℝ)) ^ 2) * Real.pi) =
        8 * Real.pi * Real.sqrt 3 := by
      rw [hpi3, htan_pi3, Real.cos_pi_div_three]; norm_num; ring
    simpa only [hval] using hpow
  -- Derivatives of `g1` and `g2` at `1/3`
  have hg1_deriv : HasDerivAt g1
      (153 / 8 - 54 * Real.pi - (9 * Real.pi / 2 + 81 / 8) * Real.sqrt 3) (1 / 3) := by
    have hBT := hB_deriv.fun_mul hT1_deriv
    have hnum := ha1_deriv.fun_add hBT
    have hden : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 (1 / 3) := by
      simpa using (hasDerivAt_id' (1 / 3 : ℝ)).const_mul 2
    have hq := hnum.fun_div hden (by norm_num)
    have hval : ((27 / 2 - 3 * Real.pi * Real.sqrt 3 +
          (0 * Real.tan (2 * Real.pi * (1 / 3 : ℝ)) ^ 2 +
            B (1 / 3) * (-16 * Real.pi * Real.sqrt 3))) * (2 * (1 / 3 : ℝ)) -
        (a1 (1 / 3) + B (1 / 3) * Real.tan (2 * Real.pi * (1 / 3 : ℝ)) ^ 2) * 2) /
        (2 * (1 / 3 : ℝ)) ^ 2 =
        153 / 8 - 54 * Real.pi - (9 * Real.pi / 2 + 81 / 8) * Real.sqrt 3 := by
      rw [ha1_val, hB_val, hT1_val]
      ring_nf
      rw [hsq3]
      ring
    simpa only [hval] using hq
  have hg2_deriv : HasDerivAt g2
      (-171 / 8 + 27 * Real.pi + (9 * Real.pi / 2 - 81 / 8) * Real.sqrt 3) (1 / 3) := by
    have hBT := hB_deriv.fun_mul hT2_deriv
    have hnum := ha2_deriv.fun_add hBT
    have hden : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 (1 / 3) := by
      simpa using (hasDerivAt_id' (1 / 3 : ℝ)).const_mul 2
    have hq := hnum.fun_div hden (by norm_num)
    have hval : ((-27 / 2 + 3 * Real.pi * Real.sqrt 3 +
          (0 * Real.tan (Real.pi * (1 / 3 : ℝ)) ^ 2 +
            B (1 / 3) * (8 * Real.pi * Real.sqrt 3))) * (2 * (1 / 3 : ℝ)) -
        (a2 (1 / 3) + B (1 / 3) * Real.tan (Real.pi * (1 / 3 : ℝ)) ^ 2) * 2) /
        (2 * (1 / 3 : ℝ)) ^ 2 =
        -171 / 8 + 27 * Real.pi + (9 * Real.pi / 2 - 81 / 8) * Real.sqrt 3 := by
      rw [ha2_val, hB_val, hT2_val]
      ring_nf
      rw [hsq3]
      ring
    simpa only [hval] using hq
  -- Signs of the two derivatives
  have hg1_neg : 153 / 8 - 54 * Real.pi - (9 * Real.pi / 2 + 81 / 8) * Real.sqrt 3 < 0 := by
    nlinarith [hpi_gt3, hsqrt3_gt1]
  have hg2_pos : 0 < -171 / 8 + 27 * Real.pi + (9 * Real.pi / 2 - 81 / 8) * Real.sqrt 3 := by
    nlinarith [hpi_gt3, hsqrt3_gt1]
  -- Left and right neighborhoods where `g1(1/3) ≤ g1(r)` and `g2(1/3) ≤ g2(r)`
  have hleft : ∀ᶠ r : ℝ in nhds (1 / 3), r < 1 / 3 → g1 (1 / 3) ≤ g1 r := by
    have hs : Filter.Tendsto (fun r : ℝ ↦ (g1 r - g1 (1 / 3)) / (r - 1 / 3))
        (nhdsWithin (1 / 3) {(1 / 3 : ℝ)}ᶜ)
        (nhds (153 / 8 - 54 * Real.pi - (9 * Real.pi / 2 + 81 / 8) * Real.sqrt 3)) :=
      hg1_deriv.tendsto_slope.congr fun r ↦ by rw [slope_def_field]
    have hev := hs.eventually (Iio_mem_nhds hg1_neg)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with r hr hlt
    have hslope_neg : (g1 r - g1 (1 / 3)) / (r - 1 / 3) < 0 := hr (ne_of_lt hlt)
    have hden_neg : r - 1 / 3 < 0 := sub_neg.mpr hlt
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ (g1 r - g1 (1 / 3)) / (r - 1 / 3) :=
      div_nonneg_of_nonpos (sub_nonpos.mpr hle.le) hden_neg.le
    linarith
  have hright : ∀ᶠ r : ℝ in nhds (1 / 3), 1 / 3 < r → g2 (1 / 3) ≤ g2 r := by
    have hs : Filter.Tendsto (fun r : ℝ ↦ (g2 r - g2 (1 / 3)) / (r - 1 / 3))
        (nhdsWithin (1 / 3) {(1 / 3 : ℝ)}ᶜ)
        (nhds (-171 / 8 + 27 * Real.pi + (9 * Real.pi / 2 - 81 / 8) * Real.sqrt 3)) :=
      hg2_deriv.tendsto_slope.congr fun r ↦ by rw [slope_def_field]
    have hev := hs.eventually (Ioi_mem_nhds hg2_pos)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with r hr hgt
    have hslope_pos : 0 < (g2 r - g2 (1 / 3)) / (r - 1 / 3) := hr (ne_of_gt hgt)
    have hnum_pos : 0 < g2 r - g2 (1 / 3) := by
      have hden_pos : 0 < r - 1 / 3 := sub_pos.mpr hgt
      exact (div_pos_iff_of_pos_right hden_pos).mp hslope_pos
    linarith
  -- Identify `heatOverallErrorPerTime r (π / 2)` with `g1 r` (`r ≤ 1/3`) and `g2 r` (`r > 1/3`)
  -- near `1/3` where the numerators inside `|...|` stay positive
  have ha1_pos_ev : ∀ᶠ r : ℝ in nhds (1 / 3),
      0 < 8 * r - 3 + Real.cos (2 * Real.pi * r) + 2 * Real.cos (Real.pi * r) := by
    have hcont : Continuous
        (fun r : ℝ ↦ 8 * r - 3 + Real.cos (2 * Real.pi * r) + 2 * Real.cos (Real.pi * r)) :=
      (((continuous_const.mul continuous_id).sub continuous_const).add
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hval : 0 < 8 * (1 / 3 : ℝ) - 3 + Real.cos (2 * Real.pi * (1 / 3 : ℝ)) +
        2 * Real.cos (Real.pi * (1 / 3 : ℝ)) := by
      rw [hpi3, h2pi3, Real.cos_pi_div_three, hcos_2pi3]; norm_num
    exact hcont.continuousAt.eventually (Ioi_mem_nhds hval)
  have ha2_pos_ev : ∀ᶠ r : ℝ in nhds (1 / 3),
      0 < 1 - 4 * r + (4 * r - 3) * Real.cos (2 * Real.pi * r) +
        (2 - 8 * r) * Real.cos (Real.pi * r) := by
    have hcont : Continuous
        (fun r : ℝ ↦ 1 - 4 * r + (4 * r - 3) * Real.cos (2 * Real.pi * r) +
          (2 - 8 * r) * Real.cos (Real.pi * r)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).add
        (((continuous_const.mul continuous_id).sub continuous_const).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
        ((continuous_const.sub (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hval : 0 < 1 - 4 * (1 / 3 : ℝ) +
        (4 * (1 / 3 : ℝ) - 3) * Real.cos (2 * Real.pi * (1 / 3 : ℝ)) +
        (2 - 8 * (1 / 3 : ℝ)) * Real.cos (Real.pi * (1 / 3 : ℝ)) := by
      rw [hpi3, h2pi3, Real.cos_pi_div_three, hcos_2pi3]; norm_num
    exact hcont.continuousAt.eventually (Ioi_mem_nhds hval)
  have hB_trig : ∀ r : ℝ,
      0 < r → r < 1 / 2 →
      |Real.sin (Real.pi / 2 - 3 * r * (Real.pi / 2)) +
          3 * Real.sin (Real.pi / 2 - r * (Real.pi / 2))| *
        Real.sin (r * (Real.pi / 2)) = B r := by
    intro r hr0 hrhalf
    have h1 : Real.pi / 2 - 3 * r * (Real.pi / 2) = Real.pi / 2 - 3 * Real.pi * r / 2 := by ring
    have h2 : Real.pi / 2 - r * (Real.pi / 2) = Real.pi / 2 - Real.pi * r / 2 := by ring
    have h3 : r * (Real.pi / 2) = Real.pi * r / 2 := by ring
    have h4 : (Real.cos (3 * Real.pi * r / 2) + 3 * Real.cos (Real.pi * r / 2)) *
        Real.sin (Real.pi * r / 2) = B r := by
      dsimp only [B]
      have ha : 2 * Real.pi * r = 3 * Real.pi * r / 2 + Real.pi * r / 2 := by ring
      have hb : Real.pi * r = 3 * Real.pi * r / 2 - Real.pi * r / 2 := by ring
      have hc : Real.pi * r = Real.pi * r / 2 + Real.pi * r / 2 := by ring
      have hsum1 : Real.sin (2 * Real.pi * r) - Real.sin (Real.pi * r) =
          2 * Real.cos (3 * Real.pi * r / 2) * Real.sin (Real.pi * r / 2) := by
        calc Real.sin (2 * Real.pi * r) - Real.sin (Real.pi * r)
            = Real.sin (3 * Real.pi * r / 2 + Real.pi * r / 2) -
                Real.sin (3 * Real.pi * r / 2 - Real.pi * r / 2) := by rw [← ha, ← hb]
          _ = 2 * Real.cos (3 * Real.pi * r / 2) * Real.sin (Real.pi * r / 2) := by
                rw [Real.sin_add, Real.sin_sub]; ring
      have hsum2 : Real.sin (Real.pi * r) =
          2 * Real.sin (Real.pi * r / 2) * Real.cos (Real.pi * r / 2) := by
        calc Real.sin (Real.pi * r) = Real.sin (Real.pi * r / 2 + Real.pi * r / 2) := by
              rw [← hc]
          _ = 2 * Real.sin (Real.pi * r / 2) * Real.cos (Real.pi * r / 2) := by
                rw [Real.sin_add]; ring
      linarith
    have hB_pos : 0 < B r := by
      dsimp only [B]
      have hs1 : 0 < Real.sin (Real.pi * r) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      have hs2 : 0 < Real.sin (2 * Real.pi * r) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
      linarith
    have hsin_pos : 0 < Real.sin (Real.pi * r / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [h1, h2, h3, Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hcos_pos : 0 < Real.cos (3 * Real.pi * r / 2) + 3 * Real.cos (Real.pi * r / 2) := by
      nlinarith [h4, hB_pos, hsin_pos]
    rw [abs_of_pos hcos_pos, h4]
  have hcot_sub : ∀ x : ℝ, Real.cot (Real.pi / 2 - x) = Real.tan x := fun x ↦ by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub]
  have hval_eq : g1 (1 / 3) = heatOverallErrorPerTime (1 / 3) (Real.pi / 2) ∧
      g2 (1 / 3) = heatOverallErrorPerTime (1 / 3) (Real.pi / 2) := by
    rw [heat_overallErrorPerTime_one_third_pi_div_two.1]
    constructor
    · dsimp only [g1]; rw [ha1_val, hB_val, hT1_val]; ring
    · dsimp only [g2]; rw [ha2_val, hB_val, hT2_val]; ring
  have hIoo : ∀ᶠ r : ℝ in nhds (1 / 3), r ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  change ∀ᶠ r : ℝ in nhds (1 / 3),
    heatOverallErrorPerTime (1 / 3) (Real.pi / 2) ≤ heatOverallErrorPerTime r (Real.pi / 2)
  filter_upwards [hIoo, ha1_pos_ev, ha2_pos_ev, hleft, hright] with r hmem ha1p ha2p hL hR
  have hpi_half_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  rcases lt_trichotomy r (1 / 3) with hlt | rfl | hgt
  · have hEq : heatOverallErrorPerTime r (Real.pi / 2) = g1 r := by
      rw [heat_overallErrorPerTime_eq (by linarith [hmem.1]) hmem.2 (ne_of_gt hmem.1)
        hpi_half_pos le_rfl]
      simp only [hlt.le, ↓reduceIte]
      have h1 : Real.pi / 2 - 4 * r * (Real.pi / 2) = Real.pi / 2 - 2 * Real.pi * r := by ring
      have h2 : Real.pi / 2 - 2 * r * (Real.pi / 2) = Real.pi / 2 - Real.pi * r := by ring
      rw [h1, h2, Real.sin_pi_div_two, Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub,
        mul_one, hcot_sub]
      have habs : |(8 * r - 3) + Real.cos (2 * Real.pi * r) + 2 * Real.cos (Real.pi * r)| =
          8 * r - 3 + Real.cos (2 * Real.pi * r) + 2 * Real.cos (Real.pi * r) := abs_of_pos ha1p
      rw [habs]
      have hB := hB_trig r (by linarith [hmem.1]) hmem.2
      dsimp only [g1, a1]
      have hmul : |Real.sin (Real.pi / 2 - 3 * r * (Real.pi / 2)) +
            3 * Real.sin (Real.pi / 2 - r * (Real.pi / 2))| *
          Real.tan (2 * Real.pi * r) ^ 2 * Real.sin (r * (Real.pi / 2)) =
          B r * Real.tan (2 * Real.pi * r) ^ 2 := by
        rw [← hB]; ring
      rw [hmul]
      ring
    rw [hEq, ← hval_eq.1]
    exact hL hlt
  · exact le_rfl
  · have hEq : heatOverallErrorPerTime r (Real.pi / 2) = g2 r := by
      rw [heat_overallErrorPerTime_eq (by linarith [hmem.1]) hmem.2 (ne_of_gt hmem.1)
        hpi_half_pos le_rfl]
      have hnot : ¬ (r ≤ 1 / 3) := by linarith
      simp only [hnot, ↓reduceIte]
      have h1 : Real.pi / 2 - 4 * r * (Real.pi / 2) = Real.pi / 2 - 2 * Real.pi * r := by ring
      have h2 : Real.pi / 2 - 2 * r * (Real.pi / 2) = Real.pi / 2 - Real.pi * r := by ring
      rw [h1, h2, Real.sin_pi_div_two, Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub,
        mul_one, hcot_sub]
      have habs : |(1 - 4 * r) + (4 * r - 3) * Real.cos (2 * Real.pi * r) +
            (2 - 8 * r) * Real.cos (Real.pi * r)| =
          1 - 4 * r + (4 * r - 3) * Real.cos (2 * Real.pi * r) +
            (2 - 8 * r) * Real.cos (Real.pi * r) := abs_of_pos ha2p
      rw [habs]
      have hB := hB_trig r (by linarith [hmem.1]) hmem.2
      dsimp only [g2, a2]
      have hmul : |Real.sin (Real.pi / 2 - 3 * r * (Real.pi / 2)) +
            3 * Real.sin (Real.pi / 2 - r * (Real.pi / 2))| *
          Real.tan (Real.pi * r) ^ 2 * Real.sin (r * (Real.pi / 2)) =
          B r * Real.tan (Real.pi * r) ^ 2 := by
        rw [← hB]; ring
      rw [hmul]
      ring
    rw [hEq, ← hval_eq.2]
    exact hR hgt

end HeatAsymptotics

end Papers.arxiv_2312_09784
