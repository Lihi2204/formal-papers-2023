module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.ExactSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Theory for Two-Projection and Edge-Walk Quantum Walks

This module collects the finite-dimensional Jordan-block and Bessel spectral machinery underlying
Guanzhong Li and Lvzhou Li, *Derandomization of quantum algorithm for triangle finding*
(`arXiv:2309.13268`):

1. **Quadratic-recurrence power identity** (`iterate_eq_self_of_quadratic`) and the
   **two-projection Jordan-block identity** (`twoProj_quadratic`), used in Lemma 1 (`lem:eedp`)
   to cancel the two 2-dimensional Jordan blocks of `U_B(θ₂) U_A(θ₁)` simultaneously.
2. **2D rotation-block eigenvectors** (`rotation_block_eigenvectors`, `twoProj_rotation_block`,
   `swapProj_rotation_block`), giving explicit orthonormal eigenbases for `(2P_B - I)(2P_A - I)`
   (Layer 4) and `S(2P_A - I)` (Layer 1).
3. **Spurious fixed-eigenvector upper bound** (`spurious_fixed_vec_upper_bound`), a Bessel
   inequality used to refute the literal even-`t₁` statement of Lemma 6 (`lem:layer_1_success`),
   together with Euler exponential helpers (`cexp_I_mul`, `cexp_I_mul_neg`,
   `cexp_add_neg_eq_two_cos`).
-/

public section

namespace Papers.arxiv_2309_13268

open scoped InnerProductSpace BigOperators

section Helpers

/-- Negation as a unitary linear isometry equivalence `x ↦ -x`. -/
def negEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : E ≃ₗᵢ[ℂ] E where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' c x := by simp
  norm_map' := norm_neg

theorem negEquiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    negEquiv E x = -x := by rfl

/-- Euler's formula `e^{i x} = cos x + i sin x` for real `x`. -/
theorem cexp_I_mul (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Euler's formula `e^{-i x} = cos x - i sin x` for real `x`. -/
theorem cexp_I_mul_neg (x : ℝ) :
    Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  rw [cexp_I_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring

/-- Half-angle identity `1 - cos x = 2 sin²(x / 2)`. -/
theorem one_sub_cos_eq_two_sin_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul']
  linear_combination -Real.sin_sq_add_cos_sq (x / 2)

/-- `e^{i x} + e^{-i x} = 2 cos x`. -/
theorem cexp_add_neg_eq_two_cos (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  rw [cexp_I_mul, cexp_I_mul_neg]; ring

/-- Negating the left unitary in `(C.trans R)^[t₂]` leaves the amplitude magnitude unchanged. -/
theorem norm_inner_iterate_neg_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C R : E ≃ₗᵢ[ℂ] E) (t ψ₀ : E) (t₂ : ℕ) :
    ‖⟪t, (((negEquiv E).trans C).trans R)^[t₂] ψ₀⟫_ℂ‖ = ‖⟪t, (C.trans R)^[t₂] ψ₀⟫_ℂ‖ := by
  have hiter : ∀ k : ℕ,
      (((negEquiv E).trans C).trans R)^[k] ψ₀ = ((-1 : ℂ) ^ k) • (C.trans R)^[k] ψ₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
      change ((-1 : ℂ) ^ k) • R (C (-((C.trans R)^[k] ψ₀))) =
        ((-1 : ℂ) ^ (k + 1)) • R (C ((C.trans R)^[k] ψ₀))
      rw [map_neg, map_neg, smul_neg, ← neg_smul]
      congr 1; ring
  rw [hiter t₂, inner_smul_right, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

end Helpers

section QuadraticWalk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Chebyshev second-kind recurrence for any linear map satisfying `T² v = (2 cos ω) T v - v`:
`(sin ω) • T^[n + 1] v = sin((n + 1) ω) • T v - sin(n ω) • v`. -/
theorem smul_sin_iterate_of_quadratic (T : E →ₗ[ℂ] E) (v : E) (ω : ℝ)
    (hquad : T (T v) = ((2 * Real.cos ω : ℝ) : ℂ) • T v - v) :
    ∀ n : ℕ,
      (Real.sin ω : ℂ) • T^[n + 1] v =
        (Real.sin (((n + 1 : ℕ) : ℝ) * ω) : ℂ) • T v -
          (Real.sin ((n : ℝ) * ω) : ℂ) • v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (Real.sin ω : ℂ) • T^[n + 2] v = T ((Real.sin ω : ℂ) • T^[n + 1] v) := by
      rw [map_smul, Function.iterate_succ_apply']
    rw [hstep, ih, map_sub, map_smul, map_smul, hquad, smul_sub, smul_smul]
    have htrig :
        Real.sin (((n + 1 : ℕ) : ℝ) * ω) * (2 * Real.cos ω) - Real.sin ((n : ℝ) * ω) =
          Real.sin (((n + 2 : ℕ) : ℝ) * ω) := by
      have h1 : (((n + 2 : ℕ) : ℝ) * ω) = (((n + 1 : ℕ) : ℝ) * ω) + ω := by push_cast; ring
      have h2 : ((n : ℝ) * ω) = (((n + 1 : ℕ) : ℝ) * ω) - ω := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    have htrigC :
        (Real.sin (((n + 1 : ℕ) : ℝ) * ω) : ℂ) * ((2 * Real.cos ω : ℝ) : ℂ) -
          (Real.sin ((n : ℝ) * ω) : ℂ) =
        (Real.sin (((n + 2 : ℕ) : ℝ) * ω) : ℂ) := by exact_mod_cast htrig
    rw [← htrigC, sub_smul]; abel

/-- If `T² v = (2 cos ω) T v - v` with `sin ω ≠ 0`, `sin(t ω) = 0`, and `cos(t ω) = 1` for
`t > 0`, then `T^[t] v = v`. -/
theorem iterate_eq_self_of_quadratic (T : E →ₗ[ℂ] E) (v : E) (ω : ℝ) {t : ℕ} (ht : 0 < t)
    (hquad : T (T v) = ((2 * Real.cos ω : ℝ) : ℂ) • T v - v)
    (hsin : Real.sin ω ≠ 0) (hsin_t : Real.sin ((t : ℝ) * ω) = 0)
    (hcos_t : Real.cos ((t : ℝ) * ω) = 1) :
    T^[t] v = v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have h := smul_sin_iterate_of_quadratic T v ω hquad m
  have hprev : Real.sin ((m : ℝ) * ω) = -Real.sin ω := by
    have harg : (m : ℝ) * ω = (((m + 1 : ℕ) : ℝ) * ω) - ω := by push_cast; ring
    rw [harg, Real.sin_sub, hsin_t, hcos_t]; ring
  rw [hsin_t, hprev] at h
  simp only [Complex.ofReal_zero, zero_smul, zero_sub, Complex.ofReal_neg, neg_smul, neg_neg] at h
  exact smul_right_injective E (Complex.ofReal_ne_zero.mpr hsin) h

/-- Rescaling `T x = e^{-iγ} • U x` relates `T^[t] v = v` to `U^[t] v = e^{i t γ} • v`. -/
theorem iterate_unitary_of_rescaled (U : E ≃ₗᵢ[ℂ] E) (γ : ℝ) (v : E) (t : ℕ)
    (hT : (Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) • (U : E →ₗ[ℂ] E))^[t] v = v) :
    U^[t] v = Complex.exp (Complex.I * (((t : ℝ) * γ : ℝ) : ℂ)) • v := by
  have hscale : ∀ n : ℕ,
      (Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) • (U : E →ₗ[ℂ] E))^[n] v =
        Complex.exp (Complex.I * ((-(n : ℝ) * γ : ℝ) : ℂ)) • U^[n] v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, LinearMap.smul_apply, map_smul, smul_smul,
        ← Complex.exp_add, Function.iterate_succ_apply']
      have hUeq : (U : E →ₗ[ℂ] E) (U^[n] v) = U (U^[n] v) := rfl
      rw [hUeq]; congr 2; push_cast; ring
  rw [hscale t] at hT
  have hmul := congrArg (fun x ↦ Complex.exp (Complex.I * (((t : ℝ) * γ : ℝ) : ℂ)) • x) hT
  rw [smul_smul, ← Complex.exp_add] at hmul
  have h0 : Complex.I * (((t : ℝ) * γ : ℝ) : ℂ) + Complex.I * ((-(t : ℝ) * γ : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [h0, Complex.exp_zero, one_smul] at hmul
  exact hmul

/-- **Two-projection Jordan block quadratic identity**: for `U = U_B(θ₂) ∘ U_A(θ₁)` with
`U_A(θ₁) = phaseShift S_A θ₁` and `U_B(θ₂) = phaseShift S_B θ₂`, if `a ∈ S_A`, `b ∈ S_B`,
`P_{S_A} b = σ • a`, and `P_{S_B} a = σ • b`, then the rescaled map
`T = e^{-i(θ₁+θ₂)/2} • U` satisfies `T² v = (2 (cos γ + (cos δ - cos γ)(1 - σ²))) • T v - v`
for both `v = a` and `v = b`, where `γ = (θ₁ + θ₂)/2` and `δ = (θ₁ - θ₂)/2`. -/
theorem twoProj_quadratic [FiniteDimensional ℂ E]
    (S_A S_B : Submodule ℂ E) (θ₁ θ₂ σ : ℝ) {a b : E}
    (ha : a ∈ S_A) (hb : b ∈ S_B)
    (hAb : S_A.starProjection b = (σ : ℂ) • a) (hBa : S_B.starProjection a = (σ : ℂ) • b) :
    let γ : ℝ := (θ₁ + θ₂) / 2
    let δ : ℝ := (θ₁ - θ₂) / 2
    let U : E ≃ₗᵢ[ℂ] E := (phaseShift S_A θ₁).trans (phaseShift S_B θ₂)
    let T : E →ₗ[ℂ] E := Complex.exp (Complex.I * ((-γ : ℝ) : ℂ)) • (U : E →ₗ[ℂ] E)
    let tr : ℝ := 2 * (Real.cos γ + (Real.cos δ - Real.cos γ) * (1 - σ ^ 2))
    T (T a) = (tr : ℂ) • T a - a ∧ T (T b) = (tr : ℂ) • T b - b := by
  intro γ δ U T tr
  set e1 := Complex.exp (Complex.I * (θ₁ : ℂ))
  set e2 := Complex.exp (Complex.I * (θ₂ : ℂ))
  set eg := Complex.exp (Complex.I * (γ : ℂ))
  set emg := Complex.exp (Complex.I * ((-γ : ℝ) : ℂ))
  set ed := Complex.exp (Complex.I * (δ : ℂ))
  set emd := Complex.exp (Complex.I * ((-δ : ℝ) : ℂ))
  have h1 : emg * e1 = ed := by
    rw [← Complex.exp_add]; congr 1
    simp only [γ, δ]; push_cast; ring
  have h2 : emg * e2 = emd := by
    rw [← Complex.exp_add]; congr 1
    simp only [γ, δ]; push_cast; ring
  have h12 : emg * (e1 * e2) = eg := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [γ]; push_cast; ring
  have hgg : eg * emg = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have hdd : ed * emd = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have h2cg : eg + emg = 2 * (Real.cos γ : ℂ) := cexp_add_neg_eq_two_cos γ
  have h2cd : ed + emd = 2 * (Real.cos δ : ℂ) := cexp_add_neg_eq_two_cos δ
  set t11 : ℂ := ed
  set t21 : ℂ := (eg - ed) * (σ : ℂ)
  set t12 : ℂ := (ed - emg) * (σ : ℂ)
  set t22 : ℂ := emd + (eg + emg - ed - emd) * (σ : ℂ) ^ 2
  have hTa : T a = t11 • a + t21 • b := by
    change emg • phaseShift S_B θ₂ (phaseShift S_A θ₁ a) = _
    rw [phaseShift_of_mem S_A θ₁ ha, map_smul, phaseShift_apply, hBa, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
    · congr 1; linear_combination (σ : ℂ) * h12 - (σ : ℂ) * h1
  have hTb : T b = t12 • a + t22 • b := by
    change emg • phaseShift S_B θ₂ (phaseShift S_A θ₁ b) = _
    rw [phaseShift_apply S_A θ₁ b, hAb, map_add, map_smul, map_smul,
      phaseShift_of_mem S_B θ₂ hb, phaseShift_apply S_B θ₂ a, hBa]
    simp only [smul_add, smul_smul]
    have hrearr :
        (emg * e2) • b + ((emg * ((e1 - 1) * (σ : ℂ))) • a +
          (emg * ((e1 - 1) * ((σ : ℂ) * ((e2 - 1) * (σ : ℂ))))) • b) =
        (emg * ((e1 - 1) * (σ : ℂ))) • a +
          (emg * e2 + emg * ((e1 - 1) * ((σ : ℂ) * ((e2 - 1) * (σ : ℂ))))) • b := by
      rw [add_smul]; abel
    rw [hrearr]
    congr 1
    · congr 1; linear_combination (σ : ℂ) * h1
    · congr 1; linear_combination h2 + (σ : ℂ) ^ 2 * h12 - (σ : ℂ) ^ 2 * h1 - (σ : ℂ) ^ 2 * h2
  have htr_eq : t11 + t22 = (tr : ℂ) := by
    simp only [t11, t22, tr, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination (1 - (σ : ℂ) ^ 2) * h2cd + (σ : ℂ) ^ 2 * h2cg
  have hdet_eq : t11 * t22 - t12 * t21 = 1 := by
    simp only [t11, t22, t12, t21]
    linear_combination hdd + (σ : ℂ) ^ 2 * (hgg - hdd)
  have hTTa : T (T a) = (t11 * t11 + t21 * t12) • a + (t11 * t21 + t21 * t22) • b := by
    rw [hTa, map_add, map_smul, map_smul, hTa, hTb, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, add_smul, add_smul]; abel
  have hTTb : T (T b) = (t12 * t11 + t22 * t12) • a + (t12 * t21 + t22 * t22) • b := by
    rw [hTb, map_add, map_smul, map_smul, hTa, hTb, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, add_smul, add_smul]; abel
  constructor
  · rw [hTTa, ← htr_eq, hTa, smul_add, smul_smul, smul_smul]
    have hc1 : t11 * t11 + t21 * t12 = (t11 + t22) * t11 - 1 := by linear_combination -hdet_eq
    have hc2 : t11 * t21 + t21 * t22 = (t11 + t22) * t21 := by ring
    rw [hc1, hc2, sub_smul, one_smul]; abel
  · rw [hTTb, ← htr_eq, hTb, smul_add, smul_smul, smul_smul]
    have hc1 : t12 * t11 + t22 * t12 = (t11 + t22) * t12 := by ring
    have hc2 : t12 * t21 + t22 * t22 = (t11 + t22) * t22 - 1 := by linear_combination -hdet_eq
    rw [hc1, hc2, sub_smul, one_smul]; abel

end QuadraticWalk

/-! ### 2D Rotation-Block Eigenvectors for Layer 4 and Layer 1 -/

section RotationBlocks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Positive-frequency eigenvector `(a - i b_perp) / √2` on a 2D rotation block. -/
@[expose] noncomputable def rotEigPlus (a b_perp : E) : E :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (a - Complex.I • b_perp)

/-- Negative-frequency eigenvector `(a + i b_perp) / √2` on a 2D rotation block. -/
@[expose] noncomputable def rotEigMinus (a b_perp : E) : E :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (a + Complex.I • b_perp)

theorem inner_rotEigPlus_right (x a b_perp : E) :
    ⟪x, rotEigPlus a b_perp⟫_ℂ =
      (Real.sqrt 2 : ℂ)⁻¹ * (⟪x, a⟫_ℂ - Complex.I * ⟪x, b_perp⟫_ℂ) := by
  simp only [rotEigPlus, inner_smul_right, inner_sub_right]

theorem inner_rotEigMinus_right (x a b_perp : E) :
    ⟪x, rotEigMinus a b_perp⟫_ℂ =
      (Real.sqrt 2 : ℂ)⁻¹ * (⟪x, a⟫_ℂ + Complex.I * ⟪x, b_perp⟫_ℂ) := by
  simp only [rotEigMinus, inner_smul_right, inner_add_right]

theorem inner_rotEigPlus_left (a b_perp x : E) :
    ⟪rotEigPlus a b_perp, x⟫_ℂ =
      (Real.sqrt 2 : ℂ)⁻¹ * (⟪a, x⟫_ℂ + Complex.I * ⟪b_perp, x⟫_ℂ) := by
  simp only [rotEigPlus, inner_smul_left, inner_sub_left, map_inv₀, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, sub_neg_eq_add]

theorem inner_rotEigMinus_left (a b_perp x : E) :
    ⟪rotEigMinus a b_perp, x⟫_ℂ =
      (Real.sqrt 2 : ℂ)⁻¹ * (⟪a, x⟫_ℂ - Complex.I * ⟪b_perp, x⟫_ℂ) := by
  simp only [rotEigMinus, inner_smul_left, inner_add_left, map_inv₀, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, ← sub_eq_add_neg]

/-- Complete orthonormal eigenpair properties for a 2D rotation block
`W a = cos φ • a + sin φ • b_perp`, `W b_perp = -sin φ • a + cos φ • b_perp`. -/
theorem rotation_block_eigenvectors (W : E ≃ₗᵢ[ℂ] E) {a b_perp : E}
    (ha : ‖a‖ = 1) (hb : ‖b_perp‖ = 1) (hab : ⟪a, b_perp⟫_ℂ = 0) (φ : ℝ)
    (hWa : W a = (Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • b_perp)
    (hWb : W b_perp = ((-Real.sin φ : ℝ) : ℂ) • a + (Real.cos φ : ℂ) • b_perp) :
    ‖rotEigPlus a b_perp‖ = 1 ∧
    ‖rotEigMinus a b_perp‖ = 1 ∧
    ⟪rotEigPlus a b_perp, rotEigMinus a b_perp⟫_ℂ = 0 ∧
    W (rotEigPlus a b_perp) = Complex.exp (Complex.I * (φ : ℂ)) • rotEigPlus a b_perp ∧
    W (rotEigMinus a b_perp) = Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • rotEigMinus a b_perp := by
  have hba : ⟪b_perp, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_sub : ‖a - Complex.I • b_perp‖ = Real.sqrt 2 := by
    have hsq : ‖a - Complex.I • b_perp‖ ^ 2 = 2 := by
      have horth : ⟪a, -(Complex.I • b_perp)⟫_ℂ = 0 := by
        rw [inner_neg_right, inner_smul_right, hab, mul_zero, neg_zero]
      rw [sub_eq_add_neg]; simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_neg, norm_smul,
        Complex.norm_I, ha, hb]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) hs2pos.le).mp (by rw [hsq, Real.sq_sqrt (by norm_num)])
  have hnorm_add : ‖a + Complex.I • b_perp‖ = Real.sqrt 2 := by
    have hsq : ‖a + Complex.I • b_perp‖ ^ 2 = 2 := by
      have horth : ⟪a, Complex.I • b_perp⟫_ℂ = 0 := by
        rw [inner_smul_right, hab, mul_zero]
      simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul,
        Complex.norm_I, ha, hb]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) hs2pos.le).mp (by rw [hsq, Real.sq_sqrt (by norm_num)])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rotEigPlus, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs2pos.le,
      hnorm_sub, inv_mul_cancel₀ hs2pos.ne']
  · rw [rotEigMinus, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs2pos.le,
      hnorm_add, inv_mul_cancel₀ hs2pos.ne']
  · simp only [rotEigPlus, rotEigMinus, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_add_right, inner_smul_left, inner_smul_right, hab, hba,
      inner_self_eq_norm_sq_to_K, ha, hb]
    simp [Complex.conj_I, Complex.conj_ofReal]
    linear_combination (Real.sqrt 2 : ℂ)⁻¹ * Complex.I_sq
  · simp only [rotEigPlus, map_smul, map_sub, hWa, hWb, cexp_I_mul]
    rw [smul_comm ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) ((Real.sqrt 2 : ℂ)⁻¹)]
    congr 1
    simp only [smul_add, smul_sub, smul_smul]
    have h1 : (Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • b_perp -
        ((Complex.I * ((-Real.sin φ : ℝ) : ℂ)) • a + (Complex.I * (Real.cos φ : ℂ)) • b_perp) =
        ((Real.cos φ : ℂ) - Complex.I * ((-Real.sin φ : ℝ) : ℂ)) • a +
          ((Real.sin φ : ℂ) - Complex.I * (Real.cos φ : ℂ)) • b_perp := by
      rw [sub_smul, sub_smul]; abel
    rw [h1]
    conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
    congr 1
    · congr 1; simp only [Complex.ofReal_neg]; ring
    · congr 1; linear_combination (Real.sin φ : ℂ) * Complex.I_sq
  · simp only [rotEigMinus, map_smul, map_add, hWa, hWb, cexp_I_mul_neg]
    rw [smul_comm ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) ((Real.sqrt 2 : ℂ)⁻¹)]
    congr 1
    simp only [smul_add, smul_smul]
    have h1 : (Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • b_perp +
        ((Complex.I * ((-Real.sin φ : ℝ) : ℂ)) • a + (Complex.I * (Real.cos φ : ℂ)) • b_perp) =
        ((Real.cos φ : ℂ) + Complex.I * ((-Real.sin φ : ℝ) : ℂ)) • a +
          ((Real.sin φ : ℂ) + Complex.I * (Real.cos φ : ℂ)) • b_perp := by
      rw [add_smul, add_smul]; abel
    rw [h1]
    congr 1
    · congr 1; simp only [Complex.ofReal_neg]; ring
    · congr 1; linear_combination (Real.sin φ : ℂ) * Complex.I_sq

/-- Decomposition of `a` into `rotEigPlus a b_perp` and `rotEigMinus a b_perp`. -/
theorem self_eq_rotEig_sum (a b_perp : E) :
    a = ((Real.sqrt 2 : ℂ)⁻¹) • rotEigPlus a b_perp +
      ((Real.sqrt 2 : ℂ)⁻¹) • rotEigMinus a b_perp := by
  simp only [rotEigPlus, rotEigMinus, smul_sub, smul_add, smul_smul]
  have hhalf : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linear_combination -hs2
  have h1 :
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • a -
        ((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) • b_perp +
      (((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • a +
        ((Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) • b_perp) =
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • a := by rw [add_smul]; abel
  rw [h1, hhalf, one_smul]

/-- Decomposition of `b_perp` into `rotEigPlus a b_perp` and `rotEigMinus a b_perp`. -/
theorem perp_eq_rotEig_sum (a b_perp : E) :
    b_perp = (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • rotEigPlus a b_perp +
      (-(Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) • rotEigMinus a b_perp := by
  simp only [rotEigPlus, rotEigMinus, smul_sub, smul_add, smul_smul, neg_mul, neg_smul]
  have hcoeff :
      -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) +
        -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) = 1 := by
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linear_combination -2 * Complex.I_sq - hs2
  have h1 :
      (Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • a -
        (Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) • b_perp +
      (-((Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • a) +
        -((Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) • b_perp)) =
      (-(Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)) +
        -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) • b_perp := by
    rw [add_smul, neg_smul]; abel
  rw [h1, hcoeff, one_smul]

/-- Two-reflection walk `W = (2 P_B - I)(2 P_A - I) = phaseShift S_B π ∘ phaseShift S_A π` acts
as a rotation by `φ = 2 arccos σ` on `span {a, b}` when `P_A b = σ a`, `P_B a = σ b`. -/
theorem twoProj_rotation_block [FiniteDimensional ℂ E]
    (S_A S_B : Submodule ℂ E) {a b : E} {σ : ℝ}
    (ha_mem : a ∈ S_A) (hb_mem : b ∈ S_B) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hAb : S_A.starProjection b = (σ : ℂ) • a) (hBa : S_B.starProjection a = (σ : ℂ) • b)
    (hσ_lt : |σ| < 1) :
    let s : ℝ := Real.sqrt (1 - σ ^ 2)
    let b_perp : E := ((s : ℂ)⁻¹) • (b - (σ : ℂ) • a)
    let W : E ≃ₗᵢ[ℂ] E := (phaseShift S_A Real.pi).trans (phaseShift S_B Real.pi)
    let φ : ℝ := 2 * Real.arccos σ
    ‖b_perp‖ = 1 ∧ ⟪a, b_perp⟫_ℂ = 0 ∧ b_perp ∈ S_Aᗮ ∧
    W a = (Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • b_perp ∧
    W b_perp = ((-Real.sin φ : ℝ) : ℂ) • a + (Real.cos φ : ℂ) • b_perp := by
  intro s b_perp W φ
  have hσ2_lt : σ ^ 2 < 1 := by have := abs_lt.mp hσ_lt; nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by linarith)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hbperp_orth_S : b_perp ∈ S_Aᗮ := by
    have hsub : b - S_A.starProjection b ∈ S_Aᗮ := Submodule.sub_starProjection_mem_orthogonal b
    rw [hAb] at hsub; exact Submodule.smul_mem S_Aᗮ _ hsub
  have hab_perp : ⟪a, b_perp⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal S_A b_perp).mp hbperp_orth_S a ha_mem
  have hb_decomp : b = (σ : ℂ) • a + (s : ℂ) • b_perp := by
    simp only [b_perp, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; abel
  have hnorm_bp : ‖b_perp‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = σ ^ 2 + s ^ 2 * ‖b_perp‖ ^ 2 := by
      have horth : ⟪(σ : ℂ) • a, (s : ℂ) • b_perp⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hab_perp, mul_zero, mul_zero]
      conv_lhs => rw [hb_decomp]
      simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, norm_smul,
        ha, Complex.norm_real, Complex.norm_real, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs σ, sq_abs s]
    rw [hb, one_pow] at hsq
    have hbp2 : ‖b_perp‖ ^ 2 = 1 := by nlinarith [hs_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hP_B_bp : S_B.starProjection b_perp = (s : ℂ) • b := by
    have h1 : S_B.starProjection b = b := Submodule.starProjection_eq_self_iff.mpr hb_mem
    simp only [b_perp, map_smul, map_sub, h1, hBa]
    have hcoeff : (s : ℂ)⁻¹ * (1 - (σ : ℂ) * (σ : ℂ)) = (s : ℂ) := by
      have hsC : (s : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2 := by exact_mod_cast hs_sq
      field_simp [hs_ne]; linear_combination -hsC
    have hsub : b - (σ : ℂ) • (σ : ℂ) • b = (1 - (σ : ℂ) * (σ : ℂ)) • b := by
      rw [smul_smul, sub_smul, one_smul]
    rw [hsub, smul_smul, hcoeff]
  have hcos_φ : Real.cos φ = 2 * σ ^ 2 - 1 := by
    simp only [φ, Real.cos_two_mul, Real.cos_arccos (abs_lt.mp hσ_lt).1.le (abs_lt.mp hσ_lt).2.le]
  have hsin_φ : Real.sin φ = 2 * σ * s := by
    simp only [φ, Real.sin_two_mul, Real.cos_arccos (abs_lt.mp hσ_lt).1.le (abs_lt.mp hσ_lt).2.le,
      Real.sin_arccos, s]; ring
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hWa : W a = (Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • b_perp := by
    change phaseShift S_B Real.pi (phaseShift S_A Real.pi a) = _
    rw [phaseShift_of_mem S_A Real.pi ha_mem, hexp_pi, neg_one_smul, map_neg,
      phaseShift_apply, hexp_pi, hBa, hb_decomp, hcos_φ, hsin_φ]
    rw [show ((-1 : ℂ) - 1) = (-2 : ℂ) by ring]
    simp only [smul_add, smul_smul, neg_add, ← neg_smul]
    push_cast
    rw [sub_smul, one_smul, show -((-2 : ℂ) * ((σ : ℂ) * (σ : ℂ))) = 2 * (σ : ℂ) ^ 2 by ring,
      show -((-2 : ℂ) * ((σ : ℂ) * (s : ℂ))) = 2 * (σ : ℂ) * (s : ℂ) by ring]
    abel
  have hWb : W b_perp = ((-Real.sin φ : ℝ) : ℂ) • a + (Real.cos φ : ℂ) • b_perp := by
    change phaseShift S_B Real.pi (phaseShift S_A Real.pi b_perp) = _
    rw [phaseShift_of_mem_orthogonal S_A Real.pi hbperp_orth_S, phaseShift_apply, hexp_pi,
      hP_B_bp, hb_decomp, hcos_φ, hsin_φ]
    have hsC : (s : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2 := by exact_mod_cast hs_sq
    rw [show ((-1 : ℂ) - 1) = (-2 : ℂ) by ring]
    simp only [smul_add, smul_smul]
    push_cast
    have hc1 : (-2 : ℂ) * ((s : ℂ) * (σ : ℂ)) = -(2 * (σ : ℂ) * (s : ℂ)) := by ring
    have hc2 : (1 : ℂ) + (-2 : ℂ) * ((s : ℂ) * (s : ℂ)) = 2 * (σ : ℂ) ^ 2 - 1 := by
      linear_combination -2 * hsC
    rw [hc1, ← hc2, add_smul, one_smul]; abel
  exact ⟨hnorm_bp, hab_perp, hbperp_orth_S, hWa, hWb⟩

/-- Swap-reflection walk `W = S ∘ (2 P_A - I)` (used in Layer 1) acts as a rotation by
`φ = arccos lam` on `span {a, S a}` when `S² = I`, `a ∈ S_A`, `P_A (S a) = lam • a`, and
`|lam| < 1`. -/
theorem swapProj_rotation_block [FiniteDimensional ℂ E]
    (S_A : Submodule ℂ E) (S : E ≃ₗᵢ[ℂ] E) (hS2 : ∀ x : E, S (S x) = x)
    {a : E} {lam : ℝ} (ha_mem : a ∈ S_A) (ha : ‖a‖ = 1)
    (hPSa : S_A.starProjection (S a) = (lam : ℂ) • a) (hlam : |lam| < 1) :
    let s : ℝ := Real.sqrt (1 - lam ^ 2)
    let b_perp : E := ((s : ℂ)⁻¹) • (S a - (lam : ℂ) • a)
    let W : E ≃ₗᵢ[ℂ] E := (phaseShift S_A Real.pi).trans ((negEquiv E).trans S)
    let φ : ℝ := Real.arccos lam
    ‖b_perp‖ = 1 ∧ ⟪a, b_perp⟫_ℂ = 0 ∧ b_perp ∈ S_Aᗮ ∧
    W a = (Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • b_perp ∧
    W b_perp = ((-Real.sin φ : ℝ) : ℂ) • a + (Real.cos φ : ℂ) • b_perp := by
  intro s b_perp W φ
  have hlam2 : lam ^ 2 < 1 := by have := abs_lt.mp hlam; nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by linarith)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hbperp_orth_S : b_perp ∈ S_Aᗮ := by
    have hsub : S a - S_A.starProjection (S a) ∈ S_Aᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (S a)
    rw [hPSa] at hsub; exact Submodule.smul_mem S_Aᗮ _ hsub
  have hab_perp : ⟪a, b_perp⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal S_A b_perp).mp hbperp_orth_S a ha_mem
  have hSa_decomp : S a = (lam : ℂ) • a + (s : ℂ) • b_perp := by
    simp only [b_perp, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; abel
  have hnorm_bp : ‖b_perp‖ = 1 := by
    have hsq : ‖S a‖ ^ 2 = lam ^ 2 + s ^ 2 * ‖b_perp‖ ^ 2 := by
      have horth : ⟪(lam : ℂ) • a, (s : ℂ) • b_perp⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, hab_perp, mul_zero, mul_zero]
      conv_lhs => rw [hSa_decomp]
      simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, norm_smul,
        ha, Complex.norm_real, Complex.norm_real, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs lam, sq_abs s]
    rw [LinearIsometryEquiv.norm_map, ha, one_pow] at hsq
    have hbp2 : ‖b_perp‖ ^ 2 = 1 := by nlinarith [hs_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
  have hcos_φ : Real.cos φ = lam := Real.cos_arccos (abs_lt.mp hlam).1.le (abs_lt.mp hlam).2.le
  have hsin_φ : Real.sin φ = s := Real.sin_arccos lam
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hWa : W a = (Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • b_perp := by
    change S (-(phaseShift S_A Real.pi a)) = _
    rw [phaseShift_of_mem S_A Real.pi ha_mem, hexp_pi, neg_one_smul, neg_neg, hcos_φ, hsin_φ]
    exact hSa_decomp
  have hWb : W b_perp = ((-Real.sin φ : ℝ) : ℂ) • a + (Real.cos φ : ℂ) • b_perp := by
    change S (-(phaseShift S_A Real.pi b_perp)) = _
    rw [phaseShift_of_mem_orthogonal S_A Real.pi hbperp_orth_S, map_neg, hcos_φ, hsin_φ]
    have hSbp : S b_perp = (s : ℂ) • a - (lam : ℂ) • b_perp := by
      conv_lhs => simp only [b_perp]
      simp only [map_smul, map_sub, hS2 a]
      rw [hSa_decomp]
      simp only [smul_add, smul_sub, smul_smul]
      have hsC : (s : ℂ) ^ 2 = 1 - (lam : ℂ) ^ 2 := by exact_mod_cast hs_sq
      have hc1 : (s : ℂ)⁻¹ - (s : ℂ)⁻¹ * ((lam : ℂ) * (lam : ℂ)) = (s : ℂ) := by
        field_simp [hs_ne]; linear_combination -hsC
      have hc2 : (s : ℂ)⁻¹ * ((lam : ℂ) * (s : ℂ)) = (lam : ℂ) := by field_simp [hs_ne]
      have hrearr : (s : ℂ)⁻¹ • a - (((s : ℂ)⁻¹ * ((lam : ℂ) * (lam : ℂ))) • a +
          ((s : ℂ)⁻¹ * ((lam : ℂ) * (s : ℂ))) • b_perp) =
          ((s : ℂ)⁻¹ - (s : ℂ)⁻¹ * ((lam : ℂ) * (lam : ℂ))) • a -
          ((s : ℂ)⁻¹ * ((lam : ℂ) * (s : ℂ))) • b_perp := by
        rw [sub_smul]; abel
      rw [hrearr, hc1, hc2]
    rw [hSbp, neg_sub, Complex.ofReal_neg, neg_smul]; abel
  exact ⟨hnorm_bp, hab_perp, hbperp_orth_S, hWa, hWb⟩

end RotationBlocks

/-! ### Spurious Fixed-Eigenvector Upper Bound (Bessel Inequality) -/

section SpuriousFixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Spurious fixed-vector upper bound**: if a unitary `U` fixes both `ψ₀` and an orthogonal
unit vector `v` with real overlaps `⟪t, ψ₀⟫ = γ` and `⟪t, v⟫ = β`, and `C` acts as `±I` on any
vector orthogonal to `t`, then for EVERY `t₂ : ℕ`,
`‖⟪t, (U ∘ C)^[t₂] ψ₀⟫_ℂ‖² ≤ γ² / (β² + γ²)`.

In particular, in Layer 1 (`lem:layer_1_success`, `main.tex:837-869`), when `t₁` is even,
`W^{t₁}` fixes a 3-dimensional `(-1)`-eigenspace of `W` overlapping `|t⟩ = |e₄⟩` by
`β² ≈ 1/(2r₁)`, forcing the success amplitude to be bounded away from `1` for all `t₂`. -/
theorem spurious_fixed_vec_upper_bound (U C : E ≃ₗᵢ[ℂ] E) {ψ₀ v t : E} {γ β : ℝ}
    (hψ₀ : ‖ψ₀‖ = 1) (hv : ‖v‖ = 1) (ht : ‖t‖ = 1)
    (hψv : ⟪ψ₀, v⟫_ℂ = 0)
    (hUψ : U ψ₀ = ψ₀) (hUv : U v = v)
    (htψ : ⟪t, ψ₀⟫_ℂ = (γ : ℂ)) (htv : ⟪t, v⟫_ℂ = (β : ℂ))
    (hpos : 0 < β ^ 2 + γ ^ 2)
    (hC_orth : ∀ z : E, ⟪t, z⟫_ℂ = 0 → C z = z ∨ C z = -z) (t₂ : ℕ) :
    ‖⟪t, (C.trans U)^[t₂] ψ₀⟫_ℂ‖ ^ 2 ≤ γ ^ 2 / (β ^ 2 + γ ^ 2) := by
  set r : ℝ := Real.sqrt (β ^ 2 + γ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = β ^ 2 + γ ^ 2 := Real.sq_sqrt hpos.le
  set z : E := ((r : ℂ)⁻¹) • ((β : ℂ) • ψ₀ - (γ : ℂ) • v)
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖(β : ℂ) • ψ₀ - (γ : ℂ) • v‖ ^ 2 = r ^ 2 := by
      have horth : ⟪(β : ℂ) • ψ₀, -((γ : ℂ) • v)⟫_ℂ = 0 := by
        rw [inner_neg_right, inner_smul_left, inner_smul_right, hψv]; simp
      rw [sub_eq_add_neg]; simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_neg, norm_smul,
        norm_smul, hψ₀, hv, Complex.norm_real, Complex.norm_real, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [sq_abs β, sq_abs γ, hr_sq]
    have hnr : ‖(β : ℂ) • ψ₀ - (γ : ℂ) • v‖ = r :=
      (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp hsq
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hnr,
      inv_mul_cancel₀ hr_pos.ne']
  have htz : ⟪t, z⟫_ℂ = 0 := by
    simp only [z, inner_smul_right, inner_sub_right, htψ, htv]; ring
  have hUz : U z = z := by simp only [z, map_smul, map_sub, hUψ, hUv]
  have hUCz : (C.trans U) z = z ∨ (C.trans U) z = -z := by
    rcases hC_orth z htz with h | h
    · left; change U (C z) = z; rw [h, hUz]
    · right; change U (C z) = -z; rw [h, map_neg, hUz]
  have hiter_z : ∀ k : ℕ, (C.trans U)^[k] z = z ∨ (C.trans U)^[k] z = -z := by
    intro k; induction k with
    | zero => left; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rcases hUCz with h1 | h1
      · left; rw [h, h1]
      · right; rw [h, h1]
      · right; rw [h, map_neg, h1]
      · left; rw [h, map_neg, h1, neg_neg]
  have hpres : ∀ (x y : E), ⟪(C.trans U)^[t₂] x, (C.trans U)^[t₂] y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y; induction t₂ with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        LinearIsometryEquiv.inner_map_map, ih]
  have hz_inner : ‖⟪z, (C.trans U)^[t₂] ψ₀⟫_ℂ‖ = |β| / r := by
    have h1 := hpres z ψ₀
    have hnorm_eq : ‖⟪z, (C.trans U)^[t₂] ψ₀⟫_ℂ‖ = ‖⟪z, ψ₀⟫_ℂ‖ := by
      rcases hiter_z t₂ with h | h
      · rw [h] at h1; rw [h1]
      · rw [h, inner_neg_left] at h1; rw [← norm_neg, h1]
    rw [hnorm_eq]
    have hvψ : ⟪v, ψ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hψv, map_zero]
    have hval : ⟪z, ψ₀⟫_ℂ = ((β / r : ℝ) : ℂ) := by
      simp only [z, inner_smul_left, inner_sub_left, hvψ, inner_self_eq_norm_sq_to_K, hψ₀,
        mul_zero, sub_zero]
      simp [Complex.conj_ofReal, div_eq_inv_mul]
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr_pos]
  set w : E := (C.trans U)^[t₂] ψ₀
  have hw_norm : ‖w‖ = 1 := by
    have hpres_n : ∀ k : ℕ, ‖(C.trans U)^[k] ψ₀‖ = ‖ψ₀‖ := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]
    rw [hpres_n t₂, hψ₀]
  set rem : E := w - ⟪t, w⟫_ℂ • t - ⟪z, w⟫_ℂ • z
  have hzt : ⟪z, t⟫_ℂ = 0 := by rw [← inner_conj_symm, htz, map_zero]
  have horth_rem : ⟪⟪t, w⟫_ℂ • t + ⟪z, w⟫_ℂ • z, rem⟫_ℂ = 0 := by
    simp [rem, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, htz, hzt,
      inner_self_eq_norm_sq_to_K, ht, hz_norm]
    ring
  have horth_tz : ⟪⟪t, w⟫_ℂ • t, ⟪z, w⟫_ℂ • z⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, htz]; simp
  have hsum_w : (⟪t, w⟫_ℂ • t + ⟪z, w⟫_ℂ • z) + rem = w := by simp only [rem]; abel
  have hbessel : ‖⟪t, w⟫_ℂ‖ ^ 2 + ‖⟪z, w⟫_ℂ‖ ^ 2 ≤ 1 := by
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_rem
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_tz
    rw [hsum_w, h2, norm_smul, norm_smul, ht, hz_norm, hw_norm] at h1
    simp only [sq] at ⊢; nlinarith [norm_nonneg rem]
  rw [hz_inner, div_pow, sq_abs, hr_sq] at hbessel
  have hid : 1 - β ^ 2 / (β ^ 2 + γ ^ 2) = γ ^ 2 / (β ^ 2 + γ ^ 2) := by
    field_simp [hpos.ne']; ring
  linarith

end SpuriousFixed

end Papers.arxiv_2309_13268
