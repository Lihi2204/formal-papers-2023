module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, Zenan Šabanac,
   "Discrete Bessel functions and discrete wave equation", arXiv:2306.14656v1,
   https://arxiv.org/abs/2306.14656v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14656.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.Complex.Sqrt

/-!
# Contiguous Relations and Properties of Discrete Bessel Functions

Formalization of Sections 2.1, 3, and 4.1 of *Discrete Bessel functions and discrete wave equation*
(`arXiv:2306.14656` by Amar Bašić, Lejla Smajlović, and Zenan Šabanac) under standard Lean axioms:

1. **Gauss contiguous relations** (`ordinaryHypergeometric_contiguous_i`–`iv`) on `‖z‖ < 1` and
   their analytic continuations to `hypergeomHalfShift` on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`
   (`hypergeomHalfShift_contiguous_ii_0`, `hypergeomHalfShift_contiguous_i`,
   `hypergeomHalfShift_contiguous_iii`, `hypergeomHalfShift_contiguous_iv`).
2. **Reflection, imaginary-parameter, and vanishing identities** relating `discreteJ`,
   `discreteI`, `backDiscreteJ`, and `backDiscreteI`.
3. **Finite polynomial sum expansions** (`discreteJ_eq_sum`, `backDiscreteJ_eq_sum`,
   `backDiscreteI_eq_sum`).
4. **Backward difference recurrence formulas** (`backDiscreteJ_zero_zero`,
   `backDiffOp_backDiscreteJ_zero`, `mul_backDiffOp_backDiscreteJ_succ_sub`,
   `mul_backDiffOp_backDiscreteJ_succ_add`, `backDiffOp_backDiscreteJ`).
5. **Backward discrete Bessel difference equations** (`backDiscreteJ_difference_eq`,
   `backDiscreteI_difference_eq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter Finset Polynomial Topology
open scoped Nat

/-! ### 1. Gauss Contiguous Relations -/

section ContiguousRelations

private lemma ascPochhammer_eval_succ_left_complex (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_add_nat_complex (m n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  have h1 : (X + (m : ℂ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℂ} (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma natCast_add_one_add_ne_zero (n k : ℕ) : ((n : ℂ) + 1) + k ≠ 0 := by
  have h : (n + 1 + k : ℕ) ≠ 0 := by omega
  exact_mod_cast h

private lemma natCast_pos_add_ne_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (n : ℂ) + k ≠ 0 := by
  have h : (n + k : ℕ) ≠ 0 := by omega
  exact_mod_cast h

private lemma mul_ascPochhammer_eval_succ_eq (n : ℕ) (t : ℤ) :
    ((n : ℂ) + t + 1) * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) =
      (t : ℂ) * (ascPochhammer ℂ (n + 1)).eval (((t + 1 : ℤ) : ℂ)) := by
  have ha := ascPochhammer_succ_eval (n + 1) (t : ℂ)
  have hb : (ascPochhammer ℂ (n + 2)).eval (t : ℂ) =
      (t : ℂ) * (ascPochhammer ℂ (n + 1)).eval (((t + 1 : ℤ) : ℂ)) := by
    simpa [Int.cast_add, Int.cast_one] using
      ascPochhammer_eval_succ_left_complex (n + 1) (t : ℂ)
  push_cast at ha
  linear_combination -ha + hb

private lemma I_mul_sq (c : ℂ) : (Complex.I * c) ^ 2 = -c ^ 2 := by
  rw [mul_pow, Complex.I_sq]; ring

private lemma coeff_contiguous_i_succ (α β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ + k ≠ 0) (m : ℕ) :
    γ * ordinaryHypergeometricCoefficient α β γ (m + 1) -
        γ * ordinaryHypergeometricCoefficient α (β + 1) γ (m + 1) +
        α * ordinaryHypergeometricCoefficient (α + 1) (β + 1) (γ + 1) m = 0 := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_succ_left_complex m α,
    ascPochhammer_eval_succ_left_complex m β, ascPochhammer_eval_succ_left_complex m γ,
    ascPochhammer_succ_eval m (β + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hγ0 : γ ≠ 0 := by simpa using hγ 0
  have hγ1 : (ascPochhammer ℂ m).eval (γ + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall (fun k h ↦
      hγ (k + 1) (by push_cast; linear_combination h)) m
  rw [mul_inv, mul_inv]
  field_simp [hm1, hγ0, hγ1]
  ring

private lemma coeff_contiguous_iii (α β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ + k ≠ 0) (k : ℕ) :
    γ * ordinaryHypergeometricCoefficient α β γ k -
        (γ - α) * ordinaryHypergeometricCoefficient α β (γ + 1) k -
        α * ordinaryHypergeometricCoefficient (α + 1) β (γ + 1) k = 0 := by
  have hγk : (ascPochhammer ℂ k).eval γ * (γ + k) = γ * (ascPochhammer ℂ k).eval (γ + 1) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_eval_succ_left_complex]
  have hαk : (ascPochhammer ℂ k).eval α * (α + k) = α * (ascPochhammer ℂ k).eval (α + 1) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_eval_succ_left_complex]
  have hγ_ne : (ascPochhammer ℂ k).eval γ ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hγ k
  have hγ1_ne : (ascPochhammer ℂ k).eval (γ + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall (fun j h ↦
      hγ (j + 1) (by push_cast; linear_combination h)) k
  simp only [ordinaryHypergeometricCoefficient]
  have hrel1 : γ * ((ascPochhammer ℂ k).eval γ)⁻¹ =
      (γ + k) * ((ascPochhammer ℂ k).eval (γ + 1))⁻¹ := by
    field_simp [hγ_ne, hγ1_ne]; linear_combination -hγk
  calc
    γ * ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval α * (ascPochhammer ℂ k).eval β *
        ((ascPochhammer ℂ k).eval γ)⁻¹) -
      (γ - α) * ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval α * (ascPochhammer ℂ k).eval β *
        ((ascPochhammer ℂ k).eval (γ + 1))⁻¹) -
      α * ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (α + 1) * (ascPochhammer ℂ k).eval β *
        ((ascPochhammer ℂ k).eval (γ + 1))⁻¹)
      = (k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval β * ((ascPochhammer ℂ k).eval (γ + 1))⁻¹ *
          ((ascPochhammer ℂ k).eval α * (γ + k) - (γ - α) * (ascPochhammer ℂ k).eval α -
            α * (ascPochhammer ℂ k).eval (α + 1)) := by
          linear_combination ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval α *
            (ascPochhammer ℂ k).eval β) * hrel1
    _ = 0 := by rw [← hαk]; ring

private lemma coeff_contiguous_iv_succ (α β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ + k ≠ 0) (m : ℕ) :
    (γ - α - β) * ordinaryHypergeometricCoefficient α β γ (m + 1) -
        (γ - α) * ordinaryHypergeometricCoefficient (α - 1) β γ (m + 1) +
        β * ordinaryHypergeometricCoefficient α (β + 1) γ (m + 1) -
        β * ordinaryHypergeometricCoefficient α (β + 1) γ m = 0 := by
  have hα1 : (ascPochhammer ℂ (m + 1)).eval (α - 1) =
      (α - 1) * (ascPochhammer ℂ m).eval α := by
    have h := ascPochhammer_eval_succ_left_complex m (α - 1); rwa [sub_add_cancel] at h
  simp only [ordinaryHypergeometricCoefficient, hα1, ascPochhammer_succ_eval m α,
    ascPochhammer_eval_succ_left_complex m β, ascPochhammer_succ_eval m (β + 1),
    ascPochhammer_succ_eval m γ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hγm : (ascPochhammer ℂ m).eval γ ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hγ m
  rw [mul_inv, mul_inv]
  field_simp [hm1, hγm, hγ m]
  ring

private lemma hasSum_shift_one {g : ℕ → ℂ} {z S : ℂ}
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun k : ℕ ↦ if k = 0 then 0 else g (k - 1) * z ^ k) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

/-- Gauss contiguous relation (i) on `‖z‖ < 1`. -/
theorem ordinaryHypergeometric_contiguous_i (α β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ + k ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    γ * ordinaryHypergeometric α β γ z -
        γ * ordinaryHypergeometric α (β + 1) γ z +
        α * z * ordinaryHypergeometric (α + 1) (β + 1) (γ + 1) z = 0 := by
  have h1 := (hasSum_ordinaryHypergeometric α β γ hz).mul_left γ
  have h2 := (hasSum_ordinaryHypergeometric α (β + 1) γ hz).mul_left γ
  have h3 :=
    (hasSum_shift_one (hasSum_ordinaryHypergeometric (α + 1) (β + 1) (γ + 1) hz)).mul_left α
  have hsum := (h1.sub h2).add h3
  have hzero : (fun k : ℕ ↦
      γ * (ordinaryHypergeometricCoefficient α β γ k * z ^ k) -
        γ * (ordinaryHypergeometricCoefficient α (β + 1) γ k * z ^ k) +
        α * if k = 0 then 0
          else ordinaryHypergeometricCoefficient (α + 1) (β + 1) (γ + 1) (k - 1) * z ^ k) =
      fun _ ↦ 0 := by
    ext (_ | m)
    · simp [ordinaryHypergeometricCoefficient]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linear_combination z ^ (m + 1) * coeff_contiguous_i_succ α β hγ m
  rw [hzero] at hsum
  linear_combination hsum.unique hasSum_zero

/-- Gauss contiguous relation (ii) on `‖z‖ < 1`. -/
theorem ordinaryHypergeometric_contiguous_ii (α β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ + k ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    γ * ordinaryHypergeometric α β γ z -
        γ * ordinaryHypergeometric (α + 1) β γ z +
        β * z * ordinaryHypergeometric (α + 1) (β + 1) (γ + 1) z = 0 := by
  rw [ordinaryHypergeometric_symm α β γ z, ordinaryHypergeometric_symm (α + 1) β γ z,
    ordinaryHypergeometric_symm (α + 1) (β + 1) (γ + 1) z]
  exact ordinaryHypergeometric_contiguous_i β α hγ hz

/-- Gauss contiguous relation (iii) on `‖z‖ < 1`. -/
theorem ordinaryHypergeometric_contiguous_iii (α β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ + k ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    γ * ordinaryHypergeometric α β γ z -
        (γ - α) * ordinaryHypergeometric α β (γ + 1) z -
        α * ordinaryHypergeometric (α + 1) β (γ + 1) z = 0 := by
  have h1 := (hasSum_ordinaryHypergeometric α β γ hz).mul_left γ
  have h2 := (hasSum_ordinaryHypergeometric α β (γ + 1) hz).mul_left (γ - α)
  have h3 := (hasSum_ordinaryHypergeometric (α + 1) β (γ + 1) hz).mul_left α
  have hsum := (h1.sub h2).sub h3
  have hzero : (fun k : ℕ ↦
      γ * (ordinaryHypergeometricCoefficient α β γ k * z ^ k) -
        (γ - α) * (ordinaryHypergeometricCoefficient α β (γ + 1) k * z ^ k) -
        α * (ordinaryHypergeometricCoefficient (α + 1) β (γ + 1) k * z ^ k)) =
      fun _ ↦ 0 := by
    ext k; linear_combination z ^ k * coeff_contiguous_iii α β hγ k
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

/-- Gauss contiguous relation (iv) on `‖z‖ < 1`. -/
theorem ordinaryHypergeometric_contiguous_iv (α β : ℂ) {γ : ℂ} (hγ : ∀ k : ℕ, γ + k ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (γ - α - β) * ordinaryHypergeometric α β γ z -
        (γ - α) * ordinaryHypergeometric (α - 1) β γ z +
        β * (1 - z) * ordinaryHypergeometric α (β + 1) γ z = 0 := by
  have h1 := (hasSum_ordinaryHypergeometric α β γ hz).mul_left (γ - α - β)
  have h2 := (hasSum_ordinaryHypergeometric (α - 1) β γ hz).mul_left (γ - α)
  have h3 := (hasSum_ordinaryHypergeometric α (β + 1) γ hz).mul_left β
  have h4 := (hasSum_shift_one (hasSum_ordinaryHypergeometric α (β + 1) γ hz)).mul_left β
  have hsum := ((h1.sub h2).add h3).sub h4
  have hzero : (fun k : ℕ ↦
      (γ - α - β) * (ordinaryHypergeometricCoefficient α β γ k * z ^ k) -
        (γ - α) * (ordinaryHypergeometricCoefficient (α - 1) β γ k * z ^ k) +
        β * (ordinaryHypergeometricCoefficient α (β + 1) γ k * z ^ k) -
        β * if k = 0 then 0
          else ordinaryHypergeometricCoefficient α (β + 1) γ (k - 1) * z ^ k) =
      fun _ ↦ 0 := by
    ext (_ | m)
    · simp [ordinaryHypergeometricCoefficient]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linear_combination z ^ (m + 1) * coeff_contiguous_iv_succ α β hγ m
  rw [hzero] at hsum
  linear_combination hsum.unique hasSum_zero

private lemma isPreconnected_slitPlane_one_sub :
    IsPreconnected {z : ℂ | 1 - z ∈ slitPlane} := by
  have himg : (fun w : ℂ ↦ 1 - w) '' slitPlane = {z : ℂ | 1 - z ∈ slitPlane} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz ↦ ⟨1 - z, hz, sub_sub_cancel 1 z⟩⟩
  rw [← himg]
  have hpre : IsPreconnected slitPlane :=
    (StarConvex.isPathConnected Complex.starConvex_one_slitPlane
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  exact hpre.image (fun w : ℂ ↦ 1 - w) (continuous_const.sub continuous_id).continuousOn

private lemma eqOn_slitPlane_one_sub_of_ball {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 1 - z ∈ slitPlane})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 1 - z ∈ slitPlane})
    (hball : ∀ z : ℂ, ‖z‖ < 1 → f z = g z) :
    Set.EqOn f g {z : ℂ | 1 - z ∈ slitPlane} := by
  have hev : f =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact hball u hu
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_slitPlane_one_sub
    (by simp [Complex.one_mem_slitPlane]) hev

/-- Specialized contiguous relation for `hypergeomHalfShift 0 t` on the cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem hypergeomHalfShift_contiguous_ii_0 (t : ℤ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    hypergeomHalfShift 0 t z - hypergeomHalfShift 0 (t - 1) z =
      (t : ℂ) * z / 2 * hypergeomHalfShift 1 t z := by
  have hf : AnalyticOnNhd ℂ
      (fun u : ℂ ↦ hypergeomHalfShift 0 t u - hypergeomHalfShift 0 (t - 1) u)
      {u : ℂ | 1 - u ∈ slitPlane} :=
    (analyticOnNhd_hypergeomHalfShift 0 t).sub (analyticOnNhd_hypergeomHalfShift 0 (t - 1))
  have hg1 : AnalyticOnNhd ℂ (fun u : ℂ ↦ (t : ℂ) * u / 2) {u : ℂ | 1 - u ∈ slitPlane} :=
    (analyticOnNhd_const.mul analyticOnNhd_id).div analyticOnNhd_const fun _ _ ↦ two_ne_zero
  have hg : AnalyticOnNhd ℂ
      (fun u : ℂ ↦ (t : ℂ) * u / 2 * hypergeomHalfShift 1 t u)
      {u : ℂ | 1 - u ∈ slitPlane} :=
    hg1.mul (analyticOnNhd_hypergeomHalfShift 1 t)
  refine eqOn_slitPlane_one_sub_of_ball hf hg (fun u hu ↦ ?_) hz
  rw [hypergeomHalfShift_eq_ordinaryHypergeometric 0 t hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric 0 (t - 1) hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric 1 t hu]
  have hrel := ordinaryHypergeometric_contiguous_ii (γ := (1 : ℂ))
    (((t : ℂ) - 1) / 2) ((t : ℂ) / 2)
    (fun k ↦ by exact_mod_cast (show 1 + k ≠ 0 by omega)) hu
  have hsym1 : ordinaryHypergeometric (((t : ℂ) - 1) / 2) ((t : ℂ) / 2) 1 u =
      ordinaryHypergeometric (((0 : ℕ) + ((t - 1 : ℤ) : ℂ)) / 2)
        (((0 : ℕ) + ((t - 1 : ℤ) : ℂ)) / 2 + 1 / 2) ((0 : ℕ) + 1) u := by
    push_cast; congr 1 <;> ring
  have hsym2 : ordinaryHypergeometric (((t : ℂ) - 1) / 2 + 1) ((t : ℂ) / 2) 1 u =
      ordinaryHypergeometric (((0 : ℕ) + (t : ℂ)) / 2)
        (((0 : ℕ) + (t : ℂ)) / 2 + 1 / 2) ((0 : ℕ) + 1) u := by
    rw [ordinaryHypergeometric_symm]; push_cast; congr 1 <;> ring
  have hsym3 : ordinaryHypergeometric (((t : ℂ) - 1) / 2 + 1) ((t : ℂ) / 2 + 1) (1 + 1) u =
      ordinaryHypergeometric (((1 : ℕ) + (t : ℂ)) / 2)
        (((1 : ℕ) + (t : ℂ)) / 2 + 1 / 2) ((1 : ℕ) + 1) u := by
    push_cast; congr 1 <;> ring
  rw [hsym1, hsym2, hsym3] at hrel
  linear_combination -hrel

/-- Specialized contiguous relation (i) for `hypergeomHalfShift` on the cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem hypergeomHalfShift_contiguous_i (n : ℕ) (t : ℤ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    ((n : ℂ) + 1) * hypergeomHalfShift n t z -
        ((n : ℂ) + 1) * hypergeomHalfShift n (t + 1) z +
        (((n : ℂ) + t + 1) / 2) * z * hypergeomHalfShift (n + 1) (t + 1) z = 0 := by
  have hf : AnalyticOnNhd ℂ
      (fun u : ℂ ↦
        ((n : ℂ) + 1) * hypergeomHalfShift n t u -
          ((n : ℂ) + 1) * hypergeomHalfShift n (t + 1) u +
          (((n : ℂ) + t + 1) / 2) * u * hypergeomHalfShift (n + 1) (t + 1) u)
      {u : ℂ | 1 - u ∈ slitPlane} :=
    ((analyticOnNhd_const.mul (analyticOnNhd_hypergeomHalfShift n t)).sub
      (analyticOnNhd_const.mul (analyticOnNhd_hypergeomHalfShift n (t + 1)))).add
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul
        (analyticOnNhd_hypergeomHalfShift (n + 1) (t + 1)))
  refine eqOn_slitPlane_one_sub_of_ball hf analyticOnNhd_const (fun u hu ↦ ?_) hz
  rw [hypergeomHalfShift_eq_ordinaryHypergeometric n t hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric n (t + 1) hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric (n + 1) (t + 1) hu]
  have hrel := ordinaryHypergeometric_contiguous_i
    (((n : ℂ) + (t : ℂ) + 1) / 2) (((n : ℂ) + (t : ℂ)) / 2) (natCast_add_one_add_ne_zero n) hu
  have hsym1 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ) + 1) / 2)
      (((n : ℂ) + (t : ℂ)) / 2) ((n : ℂ) + 1) u =
      ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2)
        (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u := by
    rw [ordinaryHypergeometric_symm]; congr 1; ring
  have hsym2 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ) + 1) / 2)
      (((n : ℂ) + (t : ℂ)) / 2 + 1) ((n : ℂ) + 1) u =
      ordinaryHypergeometric (((n : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2)
        (((n : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u := by
    push_cast; congr 1 <;> ring
  have hsym3 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ) + 1) / 2 + 1)
      (((n : ℂ) + (t : ℂ)) / 2 + 1) (((n : ℂ) + 1) + 1) u =
      ordinaryHypergeometric ((((n + 1 : ℕ) : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2)
        ((((n + 1 : ℕ) : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2 + 1 / 2) (((n + 1 : ℕ) : ℂ) + 1) u := by
    rw [ordinaryHypergeometric_symm]; push_cast; congr 1 <;> ring
  rw [hsym1, hsym2, hsym3] at hrel
  exact hrel

/-- Specialized contiguous relation (iii) for `hypergeomHalfShift` (`1 ≤ n`) on the cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem hypergeomHalfShift_contiguous_iii {n : ℕ} (hn : 1 ≤ n) (t : ℤ)
    {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    (n : ℂ) * hypergeomHalfShift (n - 1) (t + 1) z -
        (((n : ℂ) - t) / 2) * hypergeomHalfShift n t z -
        (((n : ℂ) + t) / 2) * hypergeomHalfShift n (t + 1) z = 0 := by
  have hf : AnalyticOnNhd ℂ
      (fun u : ℂ ↦
        (n : ℂ) * hypergeomHalfShift (n - 1) (t + 1) u -
          (((n : ℂ) - t) / 2) * hypergeomHalfShift n t u -
          (((n : ℂ) + t) / 2) * hypergeomHalfShift n (t + 1) u)
      {u : ℂ | 1 - u ∈ slitPlane} :=
    ((analyticOnNhd_const.mul (analyticOnNhd_hypergeomHalfShift (n - 1) (t + 1))).sub
      (analyticOnNhd_const.mul (analyticOnNhd_hypergeomHalfShift n t))).sub
      (analyticOnNhd_const.mul (analyticOnNhd_hypergeomHalfShift n (t + 1)))
  refine eqOn_slitPlane_one_sub_of_ball hf analyticOnNhd_const (fun u hu ↦ ?_) hz
  rw [hypergeomHalfShift_eq_ordinaryHypergeometric (n - 1) (t + 1) hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric n t hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric n (t + 1) hu]
  have hrel := ordinaryHypergeometric_contiguous_iii
    (((n : ℂ) + (t : ℂ)) / 2) (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2)
    (natCast_pos_add_ne_zero hn) hu
  have hnm1 : (((n - 1 : ℕ) : ℂ)) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hsym1 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2)
      (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) (n : ℂ) u =
      ordinaryHypergeometric ((((n - 1 : ℕ) : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2)
        ((((n - 1 : ℕ) : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2 + 1 / 2) (((n - 1 : ℕ) : ℂ) + 1) u := by
    rw [hnm1]; push_cast; congr 1 <;> ring
  have hsym3 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2 + 1)
      (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u =
      ordinaryHypergeometric (((n : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2)
        (((n : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u := by
    rw [ordinaryHypergeometric_symm]; push_cast; congr 1 <;> ring
  rw [hsym1, hsym3] at hrel
  linear_combination hrel

/-- Specialized contiguous relation (iv) for `hypergeomHalfShift` on the cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem hypergeomHalfShift_contiguous_iv (n : ℕ) (t : ℤ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    -((t : ℂ) + 1 / 2) * hypergeomHalfShift n (t + 1) z -
        (((n : ℂ) - t) / 2) * hypergeomHalfShift n t z +
        (((n : ℂ) + t + 1) / 2) * (1 - z) * hypergeomHalfShift n (t + 2) z = 0 := by
  have hf : AnalyticOnNhd ℂ
      (fun u : ℂ ↦
        -((t : ℂ) + 1 / 2) * hypergeomHalfShift n (t + 1) u -
          (((n : ℂ) - t) / 2) * hypergeomHalfShift n t u +
          (((n : ℂ) + t + 1) / 2) * (1 - u) * hypergeomHalfShift n (t + 2) u)
      {u : ℂ | 1 - u ∈ slitPlane} :=
    ((analyticOnNhd_const.mul (analyticOnNhd_hypergeomHalfShift n (t + 1))).sub
      (analyticOnNhd_const.mul (analyticOnNhd_hypergeomHalfShift n t))).add
      ((analyticOnNhd_const.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul
        (analyticOnNhd_hypergeomHalfShift n (t + 2)))
  refine eqOn_slitPlane_one_sub_of_ball hf analyticOnNhd_const (fun u hu ↦ ?_) hz
  rw [hypergeomHalfShift_eq_ordinaryHypergeometric n (t + 1) hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric n t hu,
    hypergeomHalfShift_eq_ordinaryHypergeometric n (t + 2) hu]
  have hrel := ordinaryHypergeometric_contiguous_iv
    (((n : ℂ) + (t : ℂ)) / 2 + 1) (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2)
    (natCast_add_one_add_ne_zero n) hu
  have hsym1 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2 + 1)
      (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u =
      ordinaryHypergeometric (((n : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2)
        (((n : ℂ) + ((t + 1 : ℤ) : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u := by
    rw [ordinaryHypergeometric_symm]; push_cast; congr 1 <;> ring
  have hsym2 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2 + 1 - 1)
      (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u =
      ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2)
        (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u := by congr 1; ring
  have hsym3 : ordinaryHypergeometric (((n : ℂ) + (t : ℂ)) / 2 + 1)
      (((n : ℂ) + (t : ℂ)) / 2 + 1 / 2 + 1) ((n : ℂ) + 1) u =
      ordinaryHypergeometric (((n : ℂ) + ((t + 2 : ℤ) : ℂ)) / 2)
        (((n : ℂ) + ((t + 2 : ℤ) : ℂ)) / 2 + 1 / 2) ((n : ℂ) + 1) u := by
    push_cast; congr 1 <;> ring
  rw [hsym1, hsym2, hsym3] at hrel
  linear_combination hrel

end ContiguousRelations

/-! ### 2. Reflection, Imaginary-Parameter, and Vanishing Identities -/

section ReflectionAndVanishing

private lemma one_add_sqrt_ne_zero (w : ℂ) : 1 + Complex.sqrt w ≠ 0 := by
  have hre : 0 ≤ (Complex.sqrt w).re := Complex.sqrt_re_nonneg w
  intro h0
  have hre0 := congrArg Complex.re h0
  simp only [add_re, one_re, zero_re] at hre0
  linarith

private lemma sqrt_sq_of_re_pos {s : ℂ} (hs : 0 < s.re) : Complex.sqrt (s ^ 2) = s := by
  have hsq : Complex.sqrt (s ^ 2) ^ 2 = s ^ 2 := Complex.sq_sqrt (s ^ 2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hre : 0 ≤ (Complex.sqrt (s ^ 2)).re := Complex.sqrt_re_nonneg (s ^ 2)
    rw [h, neg_re] at hre
    linarith

private lemma quadraticHypergeom_eq_ordinaryHypergeometric_of_neg_natCast
    {a c : ℂ} {k : ℕ} (ha : a = -(k : ℂ) ∨ a + 1 / 2 = -(k : ℂ))
    (hc : ∀ j : ℕ, c + j ≠ 0) (z : ℂ) :
    quadraticHypergeom a c z = ordinaryHypergeometric a (a + 1 / 2) c z := by
  obtain ⟨M, h2a⟩ : ∃ M : ℕ, -2 * a = (M : ℂ) := by
    rcases ha with h | h
    · exact ⟨2 * k, by rw [h]; push_cast; ring⟩
    · exact ⟨2 * k + 1, by
        have ha' : a = -(k : ℂ) - 1 / 2 := by linear_combination h
        rw [ha']; push_cast; ring⟩
  have h2a_neg : 2 * a = -(M : ℂ) := by linear_combination -h2a
  let P : ℂ → ℂ := fun s ↦ ∑ j ∈ range (M + 1),
    ordinaryHypergeometricCoefficient (-(M : ℂ)) (-(M : ℂ) - c + 1) c j *
      ((1 - s) * (1 / 2)) ^ j * ((1 + s) * (1 / 2)) ^ (M - j)
  let R : ℂ → ℂ := fun s ↦ ∑ j ∈ range (k + 1),
    ordinaryHypergeometricCoefficient a (a + 1 / 2) c j * (1 - s ^ 2) ^ j
  have hP_eval : ∀ u : ℂ, quadraticHypergeom a c u = P (Complex.sqrt (1 - u)) := by
    intro u
    have h1s : 1 + Complex.sqrt (1 - u) ≠ 0 := one_add_sqrt_ne_zero (1 - u)
    rw [quadraticHypergeom_def]
    dsimp only [P]
    rw [h2a, cpow_natCast, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
      tsum_eq_sum (s := range (M + 1)), mul_sum]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [h2a_neg]
      simp only [ordinaryHypergeometricCoefficient, smul_eq_mul]
      have hpow : ((1 + Complex.sqrt (1 - u)) / 2) ^ M *
          ((1 - Complex.sqrt (1 - u)) / (1 + Complex.sqrt (1 - u))) ^ j =
          ((1 - Complex.sqrt (1 - u)) * (1 / 2)) ^ j *
            ((1 + Complex.sqrt (1 - u)) * (1 / 2)) ^ (M - j) := by
        conv_lhs => rw [← Nat.sub_add_cancel hjM, pow_add]
        rw [mul_comm (((1 + Complex.sqrt (1 - u)) / 2) ^ (M - j)), mul_right_comm, ← mul_pow]
        congr 2 <;> field_simp [h1s]
      linear_combination (ordinaryHypergeometricCoefficient (-(M : ℂ))
        (-(M : ℂ) - c + 1) c j) * hpow
    · intro j hj
      have hMj : M < j := by rw [mem_range, not_lt] at hj; omega
      rw [h2a_neg]; simp [ascPochhammer_eval_neg_natCast_of_lt hMj]
  have hR_eval : ∀ u : ℂ, ordinaryHypergeometric a (a + 1 / 2) c u =
      R (Complex.sqrt (1 - u)) := by
    intro u
    have hsq : Complex.sqrt (1 - u) ^ 2 = 1 - u := Complex.sq_sqrt (1 - u)
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
      tsum_eq_sum (s := range (k + 1))]
    · refine sum_congr rfl fun j _ ↦ ?_
      simp only [hsq, smul_eq_mul, ordinaryHypergeometricCoefficient]
      ring
    · intro j hj
      have hkj : k < j := by rw [mem_range, not_lt] at hj; omega
      rcases ha with h | h <;>
        · rw [h, ascPochhammer_eval_neg_natCast_of_lt hkj]
          simp only [zero_smul, mul_zero, zero_mul]
  have hPR_ball : ∀ s ∈ Metric.ball (1 : ℂ) (1 / 4), P s = R s := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hs_re : 0 < s.re := by
      have habs : |s.re - 1| ≤ ‖s - 1‖ := by simpa using Complex.abs_re_le_norm (s - 1)
      linarith [(abs_lt.mp (lt_of_le_of_lt habs hs)).1]
    have hnorm : ‖1 - s ^ 2‖ < 1 := by
      have hs1 : ‖s + 1‖ ≤ 9 / 4 := by
        calc ‖s + 1‖ = ‖(s - 1) + 2‖ := by ring_nf
          _ ≤ ‖s - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 2 := by norm_num at hs ⊢; linarith
          _ = 9 / 4 := by norm_num
      rw [show 1 - s ^ 2 = -(s - 1) * (s + 1) by ring, norm_mul, norm_neg]
      nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
    have h1 : P s = quadraticHypergeom a c (1 - s ^ 2) := by
      rw [hP_eval (1 - s ^ 2), sub_sub_cancel, sqrt_sq_of_re_pos hs_re]
    have h2 : R s = ordinaryHypergeometric a (a + 1 / 2) c (1 - s ^ 2) := by
      rw [hR_eval (1 - s ^ 2), sub_sub_cancel, sqrt_sq_of_re_pos hs_re]
    rw [h1, h2]
    exact quadraticHypergeom_eq_ordinaryHypergeometric a hc hnorm
  have hP_ana : AnalyticOnNhd ℂ P Set.univ := fun _ _ ↦
    Finset.analyticAt_fun_sum _ fun j _ ↦
      ((analyticAt_const.mul
        (((analyticAt_const.sub analyticAt_id).mul analyticAt_const).pow j)).mul
        (((analyticAt_const.add analyticAt_id).mul analyticAt_const).pow (M - j)))
  have hR_ana : AnalyticOnNhd ℂ R Set.univ := fun _ _ ↦
    Finset.analyticAt_fun_sum _ fun j _ ↦
      analyticAt_const.mul ((analyticAt_const.sub (analyticAt_id.pow 2)).pow j)
  have hev : P =ᶠ[𝓝 (1 : ℂ)] R := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    exact hPR_ball s hs
  have hPR_all : P (Complex.sqrt (1 - z)) = R (Complex.sqrt (1 - z)) :=
    hP_ana.eqOn_of_preconnected_of_eventuallyEq hR_ana isPreconnected_univ
      (Set.mem_univ 1) hev (Set.mem_univ _)
  rw [hP_eval z, hR_eval z, hPR_all]

private lemma discreteJ_of_not_nonneg (n : ℕ) (c : ℂ) {t : ℤ} (ht : ¬ 0 ≤ t) :
    discreteJ n c t = (-1 : ℂ) ^ n * backDiscreteJ n c (-t) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

private lemma discreteI_of_not_nonneg (n : ℕ) (c : ℂ) {t : ℤ} (ht : ¬ 0 ≤ t) :
    discreteI n c t = (-1 : ℂ) ^ n * backDiscreteI n c (-t) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Reflection relation `backDiscreteJ n c t = (-1) ^ n * discreteJ n c (-t)` for all `n : ℕ`,
`c : ℂ`, and `t : ℤ`. -/
theorem backDiscreteJ_eq_neg_one_pow_discreteJ (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteJ n c t = (-1 : ℂ) ^ n * discreteJ n c (-t) := by
  by_cases ht : 0 ≤ -t
  · rw [backDiscreteJ_def, discreteJ_of_nonneg n c ht]
    have hpow : (-1 : ℂ) ^ n * (-c / 2) ^ n = (c / 2) ^ n := by
      rw [← mul_pow]; congr 1; ring
    have harg : -((-t : ℤ) : ℂ) = (t : ℂ) := by push_cast; ring
    have harg' : ((n : ℂ) - ((-t : ℤ) : ℂ)) / 2 = ((n : ℂ) + (t : ℂ)) / 2 := by
      push_cast; ring
    rw [harg, harg']
    have ht_eq : (t : ℂ) = -((-t).toNat : ℂ) := by
      have h1 : (-t : ℤ) = ((-t).toNat : ℤ) := (Int.toNat_of_nonneg ht).symm
      exact_mod_cast (show (t : ℤ) = -((-t).toNat : ℤ) by omega)
    by_cases htn : (-t).toNat < n
    · rw [ht_eq, ascPochhammer_eval_neg_natCast_of_lt htn]; simp
    · push Not at htn
      set m : ℕ := (-t).toNat - n
      have hmn : (-t).toNat = n + m := (Nat.add_sub_of_le htn).symm
      have hhalf : ((n : ℂ) + (t : ℂ)) / 2 = -(m / 2 : ℕ) ∨
          ((n : ℂ) + (t : ℂ)) / 2 + 1 / 2 = -(m / 2 : ℕ) := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · left
          have hdiv : m / 2 = k := by omega
          have hm_c : (m : ℂ) = ((k + k : ℕ) : ℂ) := congrArg Nat.cast hk
          push_cast at hm_c; rw [hdiv, ht_eq, hmn]; push_cast; rw [hm_c]; ring
        · right
          have hdiv : m / 2 = k := by omega
          have hm_c : (m : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := congrArg Nat.cast hk
          push_cast at hm_c; rw [hdiv, ht_eq, hmn]; push_cast; rw [hm_c]; ring
      rw [hypergeomHalfShift_def,
        quadraticHypergeom_eq_ordinaryHypergeometric_of_neg_natCast hhalf
          (natCast_add_one_add_ne_zero n), ← hpow]
      ring
  · rw [discreteJ_of_not_nonneg n c ht, neg_neg, ← mul_assoc, ← mul_pow]
    norm_num

/-- Imaginary-parameter relation `backDiscreteI n c t = (-I) ^ n * backDiscreteJ n (I * c) t`. -/
theorem backDiscreteI_eq_neg_I_pow_backDiscreteJ (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteI n c t = (-Complex.I) ^ n * backDiscreteJ n (Complex.I * c) t := by
  rw [backDiscreteI_def, backDiscreteJ_def, I_mul_sq, neg_neg]
  have hpow : (-Complex.I) ^ n * (Complex.I * c / 2) ^ n = (c / 2) ^ n := by
    rw [← mul_pow]; congr 1
    calc -Complex.I * (Complex.I * c / 2) = -(Complex.I ^ 2) * (c / 2) := by ring
      _ = c / 2 := by rw [Complex.I_sq]; ring
  rw [← hpow]; ring

/-- Imaginary-parameter relation `discreteI n c t = (-I) ^ n * discreteJ n (I * c) t`. -/
theorem discreteI_eq_neg_I_pow_discreteJ (n : ℕ) (c : ℂ) (t : ℤ) :
    discreteI n c t = (-Complex.I) ^ n * discreteJ n (Complex.I * c) t := by
  by_cases ht : 0 ≤ t
  · rw [discreteI_of_nonneg n c ht, discreteJ_of_nonneg n (Complex.I * c) ht, I_mul_sq, neg_neg]
    have hpow : (-Complex.I) ^ n * (-(Complex.I * c) / 2) ^ n = (-c / 2) ^ n := by
      rw [← mul_pow]; congr 1
      calc -Complex.I * (-(Complex.I * c) / 2) = Complex.I ^ 2 * (c / 2) := by ring
        _ = -c / 2 := by rw [Complex.I_sq]; ring
    rw [← hpow]; ring
  · rw [discreteI_of_not_nonneg n c ht, discreteJ_of_not_nonneg n (Complex.I * c) ht,
      backDiscreteI_eq_neg_I_pow_backDiscreteJ]
    ring

/-- Reflection relation `backDiscreteI n c t = (-1) ^ n * discreteI n c (-t)` for all `n : ℕ`,
`c : ℂ`, and `t : ℤ`. -/
theorem backDiscreteI_eq_neg_one_pow_discreteI (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteI n c t = (-1 : ℂ) ^ n * discreteI n c (-t) := by
  rw [backDiscreteI_eq_neg_I_pow_backDiscreteJ, backDiscreteJ_eq_neg_one_pow_discreteJ,
    discreteI_eq_neg_I_pow_discreteJ]
  ring

/-- Vanishing of `discreteJ n c t` for `0 ≤ t` and `t.natAbs < n`. -/
theorem discreteJ_eq_zero_of_lt {n : ℕ} (c : ℂ) {t : ℤ} (ht0 : 0 ≤ t) (htn : t.natAbs < n) :
    discreteJ n c t = 0 := by
  rw [discreteJ_of_nonneg n c ht0,
    show (t : ℂ) = (t.natAbs : ℂ) by rw [← Int.cast_natCast, Int.natAbs_of_nonneg ht0],
    ascPochhammer_eval_neg_natCast_of_lt htn]
  simp

/-- Vanishing of `discreteI n c t` for `0 ≤ t` and `t.natAbs < n`. -/
theorem discreteI_eq_zero_of_lt {n : ℕ} (c : ℂ) {t : ℤ} (ht0 : 0 ≤ t) (htn : t.natAbs < n) :
    discreteI n c t = 0 := by
  rw [discreteI_eq_neg_I_pow_discreteJ, discreteJ_eq_zero_of_lt _ ht0 htn, mul_zero]

/-- Vanishing of `backDiscreteJ n c t` for `t < 0` and `t.natAbs < n`. -/
theorem backDiscreteJ_eq_zero_of_neg_lt {n : ℕ} (c : ℂ) {t : ℤ} (ht0 : t < 0) (htn : t.natAbs < n) :
    backDiscreteJ n c t = 0 := by
  rw [backDiscreteJ_eq_neg_one_pow_discreteJ,
    discreteJ_eq_zero_of_lt c (by omega) (by simpa using htn), mul_zero]

/-- Vanishing of `backDiscreteI n c t` for `t < 0` and `t.natAbs < n`. -/
theorem backDiscreteI_eq_zero_of_neg_lt {n : ℕ} (c : ℂ) {t : ℤ} (ht0 : t < 0) (htn : t.natAbs < n) :
    backDiscreteI n c t = 0 := by
  rw [backDiscreteI_eq_neg_I_pow_backDiscreteJ, backDiscreteJ_eq_zero_of_neg_lt _ ht0 htn, mul_zero]

/-- Evaluation of `discreteJ n c 0` at `t = 0`. -/
theorem discreteJ_zero (n : ℕ) (c : ℂ) : discreteJ n c 0 = if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · rw [discreteJ_of_nonneg 0 c (le_refl 0)]
    simp only [Nat.cast_zero, pow_zero, ascPochhammer_zero, eval_one, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_sub, zero_add, ↓reduceIte]
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range 1)]
    · simp
    · intro k hk
      simp [ascPochhammer_ne_zero_eval_zero ℂ (show k ≠ 0 by rw [mem_range] at hk; omega)]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact discreteJ_eq_zero_of_lt c (le_refl 0) (by simp)

/-- Evaluation of `backDiscreteJ n c 0` at `t = 0`. -/
theorem backDiscreteJ_zero (n : ℕ) (c : ℂ) : backDiscreteJ n c 0 = if n = 0 then 1 else 0 := by
  rw [backDiscreteJ_eq_neg_one_pow_discreteJ, neg_zero, discreteJ_zero]
  rcases n with _ | n <;> simp

end ReflectionAndVanishing

/-! ### 3. Finite Polynomial Sum Expansions -/

section PolynomialSums

private lemma ascPochhammer_duplication_complex (k : ℕ) (x : ℂ) :
    (2 : ℂ) ^ (2 * k) * ((ascPochhammer ℂ k).eval x * (ascPochhammer ℂ k).eval (x + 1 / 2)) =
      (ascPochhammer ℂ (2 * k)).eval (2 * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, ascPochhammer_succ_eval (2 * k + 1),
      ascPochhammer_succ_eval (2 * k), ascPochhammer_succ_eval k x,
      ascPochhammer_succ_eval k (x + 1 / 2),
      show (2 : ℂ) ^ (2 * k + 1 + 1) = (2 : ℂ) ^ (2 * k) * 4 by rw [pow_succ, pow_succ]; ring]
    push_cast
    linear_combination (4 * (x + (k : ℂ)) * (x + 1 / 2 + (k : ℂ))) * ih

private lemma ascPochhammer_eval_neg_nat_of_le {t r : ℕ} (hrt : r ≤ t) :
    (ascPochhammer ℂ r).eval (-(t : ℂ)) = (-1 : ℂ) ^ r * ((t ! : ℂ) / ((t - r)! : ℂ)) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer ℂ (t : ℂ) r,
    descPochhammer_eval_eq_descFactorial ℂ]
  have hfac : ((t.descFactorial r * (t - r)! : ℕ) : ℂ) = (t ! : ℂ) := by
    have h1 : t.descFactorial r * (t - r)! = t ! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (r !),
        Nat.choose_mul_factorial_mul_factorial hrt]
    exact_mod_cast h1
  push_cast at hfac
  have hsub_ne : ((t - r)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (t - r).factorial_ne_zero
  rw [show ((t.descFactorial r : ℕ) : ℂ) = (t ! : ℂ) / ((t - r)! : ℂ) by
    rw [eq_div_iff hsub_ne]; exact hfac]

/-- Finite polynomial sum representation of `discreteJ n c t` for `n ≤ t`. -/
theorem discreteJ_eq_sum {n t : ℕ} (c : ℂ) (hnt : n ≤ t) :
    discreteJ n c (t : ℤ) =
      ∑ k ∈ range ((t - n) / 2 + 1),
        ((-1 : ℂ) ^ k * (t ! : ℂ) /
          ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) * (c / 2) ^ (2 * k + n) := by
  rw [discreteJ_of_nonneg n c (Int.natCast_nonneg t)]
  set ℓ : ℕ := (t - n) / 2
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (ℓ + 1)),
    mul_sum]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h2kn : n + 2 * k ≤ t := by omega
    have hsub : t - (n + 2 * k) = t - 2 * k - n := by omega
    simp only [smul_eq_mul, Int.cast_natCast]
    have hdup := ascPochhammer_duplication_complex k (((n : ℂ) - (t : ℂ)) / 2)
    rw [show 2 * (((n : ℂ) - (t : ℂ)) / 2) = -(t : ℂ) + (n : ℕ) by ring] at hdup
    have hpoch_eval := ascPochhammer_eval_neg_nat_of_le h2kn
    rw [hsub] at hpoch_eval
    have hdenom : (n ! : ℂ) * (ascPochhammer ℂ k).eval ((n : ℂ) + 1) = ((n + k)! : ℂ) := by
      have hnat : n ! * (ascPochhammer ℕ k).eval (n + 1) = (n + k)! := by
        rw [ascPochhammer_nat_eq_ascFactorial, ← Nat.factorial_mul_ascFactorial]
      exact_mod_cast hnat
    have h2pow : (2 : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hsub_ne : ((t - 2 * k - n)! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (t - 2 * k - n).factorial_ne_zero
    have hnk_ne : ((n + k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + k).factorial_ne_zero
    have hpoch_prod : (ascPochhammer ℂ n).eval (-(t : ℂ)) *
        ((ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
          (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)) =
        (-1 : ℂ) ^ (n + 2 * k) * ((t ! : ℂ) / ((t - 2 * k - n)! : ℂ)) /
          (2 : ℂ) ^ (2 * k) := by
      rw [eq_div_iff h2pow]
      calc (ascPochhammer ℂ n).eval (-(t : ℂ)) *
            ((ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
              (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)) * (2 : ℂ) ^ (2 * k)
          = (ascPochhammer ℂ n).eval (-(t : ℂ)) *
              ((2 : ℂ) ^ (2 * k) *
                ((ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
                  (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2))) := by ring
        _ = (ascPochhammer ℂ (n + 2 * k)).eval (-(t : ℂ)) := by
              rw [hdup, ← ascPochhammer_eval_add_nat_complex]
        _ = (-1 : ℂ) ^ (n + 2 * k) * ((t ! : ℂ) / ((t - 2 * k - n)! : ℂ)) := hpoch_eval
    have hc1 : (-c / 2) ^ n = (-1 : ℂ) ^ n * (c / 2) ^ n := by rw [← mul_pow]; congr 1; ring
    have hc2 : (-c ^ 2) ^ k = (-1 : ℂ) ^ k * c ^ (2 * k) := by
      rw [pow_mul, ← mul_pow]; congr 1; ring
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 2 * k) = 1 := by
      rw [← pow_add, show n + (n + 2 * k) = 2 * (n + k) by omega, pow_mul]; norm_num
    have hmul : (c / 2) ^ (2 * k + n) * (2 : ℂ) ^ (2 * k) = (c / 2) ^ n * c ^ (2 * k) := by
      calc (c / 2) ^ (2 * k + n) * (2 : ℂ) ^ (2 * k)
          = (c / 2) ^ n * ((c / 2) ^ (2 * k) * (2 : ℂ) ^ (2 * k)) := by
              rw [add_comm (2 * k) n, pow_add]; ring
        _ = (c / 2) ^ n * c ^ (2 * k) := by rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
    calc (-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ) *
          ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2) *
            (ascPochhammer ℂ k).eval (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2) *
            ((ascPochhammer ℂ k).eval ((n : ℂ) + 1))⁻¹ * (-c ^ 2) ^ k)
        = (-c / 2) ^ n *
            ((-1 : ℂ) ^ (n + 2 * k) * ((t ! : ℂ) / ((t - 2 * k - n)! : ℂ)) /
              (2 : ℂ) ^ (2 * k)) *
            ((n + k)! : ℂ)⁻¹ * (k ! : ℂ)⁻¹ * (-c ^ 2) ^ k := by
              rw [← hpoch_prod, ← hdenom, mul_inv]; ring
      _ = ((-1 : ℂ) ^ k * (t ! : ℂ) /
            ((k ! : ℂ) * ((t - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) * (c / 2) ^ (2 * k + n) := by
          rw [hc1, hc2]; field_simp [hk_ne, hsub_ne, hnk_ne, h2pow]
          calc (-1 : ℂ) ^ n * (c / 2) ^ n * (-1 : ℂ) ^ (n + 2 * k) * (t ! : ℂ) * c ^ (2 * k)
              = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 2 * k)) * (t ! : ℂ) *
                  ((c / 2) ^ n * c ^ (2 * k)) := by ring
            _ = (t ! : ℂ) * (2 : ℂ) ^ (2 * k) * (c / 2) ^ (2 * k + n) := by
                  rw [hsign, one_mul, ← hmul]; ring
  · intro k hk
    have hℓk : ℓ < k := by rw [mem_range, not_lt] at hk; omega
    simp only [Int.cast_natCast]
    rcases Nat.even_or_odd (t - n) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ht_eq : (t : ℂ) = ((n + 2 * m : ℕ) : ℂ) := congrArg Nat.cast (by omega)
      push_cast at ht_eq
      rw [show (((n : ℂ) - (t : ℂ)) / 2) = -(m : ℂ) by rw [ht_eq]; ring,
        ascPochhammer_eval_neg_natCast_of_lt (by omega)]; simp
    · have ht_eq : (t : ℂ) = ((n + (2 * m + 1) : ℕ) : ℂ) := congrArg Nat.cast (by omega)
      push_cast at ht_eq
      rw [show (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2) = -(m : ℂ) by rw [ht_eq]; ring,
        ascPochhammer_eval_neg_natCast_of_lt (by omega)]; simp

/-- Finite polynomial sum representation of `backDiscreteJ n c t` for `t < 0` and
`n ≤ (-t).toNat`. -/
theorem backDiscreteJ_eq_sum {n : ℕ} (c : ℂ) {t : ℤ} (ht : t < 0) (hnt : n ≤ (-t).toNat) :
    backDiscreteJ n c t =
      ∑ k ∈ range (((-t).toNat - n) / 2 + 1),
        ((-1 : ℂ) ^ (k + n) * ((-t).toNat ! : ℂ) /
          ((k ! : ℂ) * (((-t).toNat - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) *
          (c / 2) ^ (2 * k + n) := by
  have ht_eq : -t = ((-t).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  conv_lhs => rw [backDiscreteJ_eq_neg_one_pow_discreteJ, ht_eq, discreteJ_eq_sum c hnt, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pow_add]; ring

/-- Finite polynomial sum representation of `backDiscreteI n c t` for `t < 0` and
`n ≤ (-t).toNat`. -/
theorem backDiscreteI_eq_sum {n : ℕ} (c : ℂ) {t : ℤ} (ht : t < 0) (hnt : n ≤ (-t).toNat) :
    backDiscreteI n c t =
      (-1 : ℂ) ^ n * ∑ k ∈ range (((-t).toNat - n) / 2 + 1),
        (((-t).toNat ! : ℂ) /
          ((k ! : ℂ) * (((-t).toNat - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) *
          (c / 2) ^ (2 * k + n) := by
  rw [backDiscreteI_eq_neg_I_pow_backDiscreteJ, backDiscreteJ_eq_sum _ ht hnt, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hic : (Complex.I * c / 2) ^ (2 * k + n) =
      Complex.I ^ (2 * k + n) * (c / 2) ^ (2 * k + n) := by rw [← mul_pow]; congr 1; ring
  have hsign : (-Complex.I) ^ n * (-1 : ℂ) ^ (k + n) * Complex.I ^ (2 * k + n) =
      (-1 : ℂ) ^ n := by
    have h1 : (-Complex.I) ^ n = (-1 : ℂ) ^ n * Complex.I ^ n := by rw [← mul_pow]; congr 1; ring
    have h2 : Complex.I ^ n * Complex.I ^ (2 * k + n) = (-1 : ℂ) ^ (k + n) := by
      rw [← pow_add, show n + (2 * k + n) = 2 * (k + n) by omega, pow_mul, Complex.I_sq]
    have h3 : (-1 : ℂ) ^ (k + n) * (-1 : ℂ) ^ (k + n) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-Complex.I) ^ n * (-1 : ℂ) ^ (k + n) * Complex.I ^ (2 * k + n)
        = (-1 : ℂ) ^ n * (Complex.I ^ n * Complex.I ^ (2 * k + n)) * (-1 : ℂ) ^ (k + n) := by
            rw [h1]; ring
      _ = (-1 : ℂ) ^ n := by rw [h2, mul_assoc, h3, mul_one]
  rw [hic]
  linear_combination ((((-t).toNat ! : ℂ) /
    ((k ! : ℂ) * (((-t).toNat - 2 * k - n)! : ℂ) * ((n + k)! : ℂ))) *
    (c / 2) ^ (2 * k + n)) * hsign

end PolynomialSums

/-! ### 4. Backward Difference Recurrence Formulas -/

section BackwardDifferenceRecurrence

/-- Initial value `backDiscreteJ 0 c 0 = 1`. -/
theorem backDiscreteJ_zero_zero (c : ℂ) : backDiscreteJ 0 c 0 = 1 := by
  simpa using backDiscreteJ_zero 0 c

/-- First-order backward difference of `backDiscreteJ 0 c` (`1 ≤ t`). -/
theorem backDiffOp_backDiscreteJ_zero {c : ℂ} (hc : 1 + c ^ 2 ∈ slitPlane)
    {t : ℤ} (_ht : 1 ≤ t) :
    backDiffOp (backDiscreteJ 0 c) t = -c * backDiscreteJ 1 c t := by
  have hslit : 1 - (-c ^ 2) ∈ slitPlane := by simpa [sub_neg_eq_add] using hc
  rw [backDiffOp_apply, backDiscreteJ_def 0 c t, backDiscreteJ_def 0 c (t - 1),
    backDiscreteJ_def 1 c t]
  simp only [pow_zero, ascPochhammer_zero, eval_one, mul_one, one_mul, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, ascPochhammer_one, eval_X, Nat.factorial_one]
  rw [hypergeomHalfShift_contiguous_ii_0 t hslit]
  ring

/-- Backward difference identity connecting `backDiscreteJ n c` and `backDiscreteJ (n + 1) c`. -/
theorem mul_backDiffOp_backDiscreteJ_succ_sub (n : ℕ) {c : ℂ} (hc : 1 + c ^ 2 ∈ slitPlane)
    {t : ℤ} (_ht : 0 ≤ t) :
    (t : ℂ) * backDiffOp (backDiscreteJ n c) (t + 1) =
      (n : ℂ) * backDiscreteJ n c t - c * (t : ℂ) * backDiscreteJ (n + 1) c (t + 1) := by
  have hslit : 1 - (-c ^ 2) ∈ slitPlane := by simpa [sub_neg_eq_add] using hc
  have hrel := hypergeomHalfShift_contiguous_i n t hslit
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfn1 : ((n + 1)! : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpoch1 : (ascPochhammer ℂ (n + 1)).eval (t : ℂ) =
      (ascPochhammer ℂ n).eval (t : ℂ) * ((t : ℂ) + n) := ascPochhammer_succ_eval n (t : ℂ)
  have hpoch2 : (ascPochhammer ℂ (n + 1)).eval (t : ℂ) =
      (t : ℂ) * (ascPochhammer ℂ n).eval (((t + 1 : ℤ) : ℂ)) := by
    simpa [Int.cast_add, Int.cast_one] using ascPochhammer_eval_succ_left_complex n (t : ℂ)
  rw [backDiffOp_apply, show t + 1 - 1 = t by omega,
    backDiscreteJ_def n c (t + 1), backDiscreteJ_def n c t, backDiscreteJ_def (n + 1) c (t + 1)]
  have hmul := congrArg
    (fun w ↦ ((c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / ((n + 1)! : ℂ)) * w) hrel
  simp only [mul_zero] at hmul
  have h1 : (c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / ((n + 1)! : ℂ) *
      (((n : ℂ) + 1) * hypergeomHalfShift n t (-c ^ 2)) =
      ((t : ℂ) + n) * ((c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ) *
        hypergeomHalfShift n t (-c ^ 2)) := by rw [hfn1, hpoch1]; field_simp [hn1, hfn]
  have h2 : (c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / ((n + 1)! : ℂ) *
      (((n : ℂ) + 1) * hypergeomHalfShift n (t + 1) (-c ^ 2)) =
      (t : ℂ) * ((c / 2) ^ n * (ascPochhammer ℂ n).eval (((t + 1 : ℤ) : ℂ)) / (n ! : ℂ) *
        hypergeomHalfShift n (t + 1) (-c ^ 2)) := by rw [hfn1, hpoch2]; field_simp [hn1, hfn]
  have h3 : (c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / ((n + 1)! : ℂ) *
      ((((n : ℂ) + t + 1) / 2) * (-c ^ 2) * hypergeomHalfShift (n + 1) (t + 1) (-c ^ 2)) =
      -c * (t : ℂ) * ((c / 2) ^ (n + 1) *
        (ascPochhammer ℂ (n + 1)).eval (((t + 1 : ℤ) : ℂ)) / ((n + 1)! : ℂ) *
        hypergeomHalfShift (n + 1) (t + 1) (-c ^ 2)) := by
    have hstep : (c / 2) ^ n * (((n : ℂ) + t + 1) * (ascPochhammer ℂ (n + 1)).eval (t : ℂ)) /
        ((n + 1)! : ℂ) * (-c ^ 2 / 2) =
        -c * (t : ℂ) * ((c / 2) ^ (n + 1) *
          (ascPochhammer ℂ (n + 1)).eval (((t + 1 : ℤ) : ℂ)) / ((n + 1)! : ℂ)) := by
      rw [mul_ascPochhammer_eval_succ_eq, pow_succ]; ring
    linear_combination (hypergeomHalfShift (n + 1) (t + 1) (-c ^ 2)) * hstep
  linear_combination -hmul + h1 - h2 + h3

/-- Backward difference identity connecting `backDiscreteJ n c` and `backDiscreteJ (n - 1) c`
(`1 ≤ n`). -/
theorem mul_backDiffOp_backDiscreteJ_succ_add {n : ℕ} (hn : 1 ≤ n)
    {c : ℂ} (hc : 1 + c ^ 2 ∈ slitPlane) {t : ℤ} (_ht : 0 ≤ t) :
    (t : ℂ) * backDiffOp (backDiscreteJ n c) (t + 1) =
      -(n : ℂ) * backDiscreteJ n c t + c * (t : ℂ) * backDiscreteJ (n - 1) c (t + 1) := by
  have hslit : 1 - (-c ^ 2) ∈ slitPlane := by simpa [sub_neg_eq_add] using hc
  have hrel := hypergeomHalfShift_contiguous_iii hn t hslit
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at hrel ⊢
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hfm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfm1 : ((m + 1)! : ℂ) = ((m : ℂ) + 1) * (m ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpoch_left : (ascPochhammer ℂ (m + 1)).eval (t : ℂ) =
      (t : ℂ) * (ascPochhammer ℂ m).eval (((t + 1 : ℤ) : ℂ)) := by
    simpa [Int.cast_add, Int.cast_one] using ascPochhammer_eval_succ_left_complex m (t : ℂ)
  rw [backDiffOp_apply, show t + 1 - 1 = t by omega, Nat.add_sub_cancel,
    backDiscreteJ_def (m + 1) c (t + 1), backDiscreteJ_def (m + 1) c t,
    backDiscreteJ_def m c (t + 1)]
  have hmul := congrArg
    (fun w ↦ (2 * (c / 2) ^ (m + 1) * (ascPochhammer ℂ (m + 1)).eval (t : ℂ) /
      ((m + 1)! : ℂ)) * w) hrel
  simp only [mul_zero, Nat.add_sub_cancel] at hmul
  have h1 : 2 * (c / 2) ^ (m + 1) * (ascPochhammer ℂ (m + 1)).eval (t : ℂ) / ((m + 1)! : ℂ) *
      (((m + 1 : ℕ) : ℂ) * hypergeomHalfShift m (t + 1) (-c ^ 2)) =
      c * (t : ℂ) * ((c / 2) ^ m * (ascPochhammer ℂ m).eval (((t + 1 : ℤ) : ℂ)) / (m ! : ℂ) *
        hypergeomHalfShift m (t + 1) (-c ^ 2)) := by
    rw [hfm1, hpoch_left, pow_succ]; field_simp [hm1, hfm]; push_cast; ring
  have h2 : 2 * (c / 2) ^ (m + 1) * (ascPochhammer ℂ (m + 1)).eval (t : ℂ) / ((m + 1)! : ℂ) *
      (((((m + 1 : ℕ) : ℂ) - t) / 2) * hypergeomHalfShift (m + 1) t (-c ^ 2)) =
      (((m + 1 : ℕ) : ℂ) - t) * ((c / 2) ^ (m + 1) *
        (ascPochhammer ℂ (m + 1)).eval (t : ℂ) / ((m + 1)! : ℂ) *
        hypergeomHalfShift (m + 1) t (-c ^ 2)) := by ring
  have h3 : 2 * (c / 2) ^ (m + 1) * (ascPochhammer ℂ (m + 1)).eval (t : ℂ) / ((m + 1)! : ℂ) *
      (((((m + 1 : ℕ) : ℂ) + t) / 2) * hypergeomHalfShift (m + 1) (t + 1) (-c ^ 2)) =
      (t : ℂ) * ((c / 2) ^ (m + 1) *
        (ascPochhammer ℂ (m + 1)).eval (((t + 1 : ℤ) : ℂ)) / ((m + 1)! : ℂ) *
        hypergeomHalfShift (m + 1) (t + 1) (-c ^ 2)) := by
    have hstep : 2 * (c / 2) ^ (m + 1) *
        (((m : ℂ) + t + 1) * (ascPochhammer ℂ (m + 1)).eval (t : ℂ)) / ((m + 1)! : ℂ) *
        (1 / 2) =
        (t : ℂ) * ((c / 2) ^ (m + 1) *
          (ascPochhammer ℂ (m + 1)).eval (((t + 1 : ℤ) : ℂ)) / ((m + 1)! : ℂ)) := by
      rw [mul_ascPochhammer_eval_succ_eq]; ring
    push_cast at hstep ⊢
    linear_combination (hypergeomHalfShift (m + 1) (t + 1) (-c ^ 2)) * hstep
  linear_combination -hmul + h1 - h2 - h3

/-- Three-term order recurrence for `backDiffOp (backDiscreteJ n c) t` (`1 ≤ n`, `1 ≤ t`). -/
theorem backDiffOp_backDiscreteJ {n : ℕ} (hn : 1 ≤ n) {c : ℂ} (hc : 1 + c ^ 2 ∈ slitPlane)
    {t : ℤ} (ht : 1 ≤ t) :
    backDiffOp (backDiscreteJ n c) t =
      (c / 2) * (backDiscreteJ (n - 1) c t - backDiscreteJ (n + 1) c t) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hslit : 1 - (-c ^ 2) ∈ slitPlane := by simpa [sub_neg_eq_add] using hc
    have h0 : backDiscreteJ n c 0 = 0 := by
      rw [backDiscreteJ_zero, ite_eq_right_iff.mpr (by omega)]
    rw [backDiffOp_apply, show (1 : ℤ) - 1 = 0 by omega, h0, sub_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_eq_add_one]; simp only [Nat.add_sub_cancel]
    have hi := hypergeomHalfShift_contiguous_i (m + 1) 0 hslit
    have hiii := hypergeomHalfShift_contiguous_iii (n := m + 1) (by omega) 0 hslit
    simp only [Int.cast_zero, add_zero, sub_zero, zero_add] at hi hiii
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm2 : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    have hi' : hypergeomHalfShift (m + 1) 0 (-c ^ 2) - hypergeomHalfShift (m + 1) 1 (-c ^ 2) -
        (c ^ 2 / 2) * hypergeomHalfShift (m + 2) 1 (-c ^ 2) = 0 := by
      apply mul_left_cancel₀ hm2; push_cast at hi ⊢; linear_combination hi
    have hiii' : 2 * hypergeomHalfShift m 1 (-c ^ 2) - hypergeomHalfShift (m + 1) 0 (-c ^ 2) -
        hypergeomHalfShift (m + 1) 1 (-c ^ 2) = 0 := by
      apply mul_left_cancel₀ hm1; push_cast at hiii ⊢; linear_combination 2 * hiii
    have hcomb : hypergeomHalfShift (m + 1) 1 (-c ^ 2) =
        hypergeomHalfShift m 1 (-c ^ 2) - (c ^ 2 / 4) * hypergeomHalfShift (m + 2) 1 (-c ^ 2) := by
      linear_combination -(1 / 2 : ℂ) * (hi' + hiii')
    rw [backDiscreteJ_def (m + 1) c 1, backDiscreteJ_def m c 1, backDiscreteJ_def (m + 2) c 1]
    simp only [Int.cast_one, ascPochhammer_eval_one]
    have hfm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hfm1 : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    have hfm2 : ((m + 2)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 2).factorial_ne_zero
    rw [mul_div_cancel_right₀ _ hfm1, mul_div_cancel_right₀ _ hfm, mul_div_cancel_right₀ _ hfm2,
      hcomb, pow_succ, pow_succ]
    ring
  · have hsub := mul_backDiffOp_backDiscreteJ_succ_sub n hc (t := t - 1) (by omega)
    have hadd := mul_backDiffOp_backDiscreteJ_succ_add hn hc (t := t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hsub hadd
    have ht1_ne : (2 * ((t - 1 : ℤ) : ℂ)) ≠ 0 := by
      have hpos : (1 : ℝ) ≤ ((t - 1 : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ t - 1 by omega)
      intro h0
      have hre := congrArg Complex.re h0
      simp only [mul_re, re_ofNat, im_ofNat, intCast_re, intCast_im, zero_mul, sub_zero,
        zero_re] at hre
      linarith
    apply mul_left_cancel₀ ht1_ne
    linear_combination hsub + hadd

end BackwardDifferenceRecurrence

/-! ### 5. Backward Discrete Bessel Difference Equations -/

section DifferenceEquations

/-- `backDiscreteJ n c` satisfies the backward discrete Bessel difference equation for all
`n : ℕ`, `t : ℤ`, and `c : ℂ` with `1 + c ^ 2 ∈ Complex.slitPlane`. -/
theorem backDiscreteJ_difference_eq (n : ℕ) {c : ℂ} (hc : 1 + c ^ 2 ∈ slitPlane) (t : ℤ) :
    (t : ℂ) * ((t : ℂ) + 1) * (backDiffOp^[2]) (backDiscreteJ n c) (t + 2) +
        (t : ℂ) * backDiffOp (backDiscreteJ n c) (t + 1) +
        c ^ 2 * (t : ℂ) * ((t : ℂ) + 1) * backDiscreteJ n c (t + 2) -
        (n : ℂ) ^ 2 * backDiscreteJ n c t = 0 := by
  have hslit : 1 - (-c ^ 2) ∈ slitPlane := by simpa [sub_neg_eq_add] using hc
  have hrel := hypergeomHalfShift_contiguous_iv n t hslit
  have hpoch0 : (ascPochhammer ℂ (n + 1)).eval (t : ℂ) =
      (ascPochhammer ℂ n).eval (t : ℂ) * ((t : ℂ) + n) := ascPochhammer_succ_eval n (t : ℂ)
  have hpoch1 : (ascPochhammer ℂ (n + 1)).eval (t : ℂ) =
      (t : ℂ) * (ascPochhammer ℂ n).eval (((t + 1 : ℤ) : ℂ)) := by
    simpa [Int.cast_add, Int.cast_one] using ascPochhammer_eval_succ_left_complex n (t : ℂ)
  have hpoch2 : ((n : ℂ) + t + 1) * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) =
      (t : ℂ) * ((t : ℂ) + 1) * (ascPochhammer ℂ n).eval (((t + 2 : ℤ) : ℂ)) := by
    have hc' : (ascPochhammer ℂ (n + 1)).eval ((t : ℂ) + 1) =
        ((t : ℂ) + 1) * (ascPochhammer ℂ n).eval (((t + 2 : ℤ) : ℂ)) := by
      simpa [Int.cast_add, Int.cast_ofNat, add_assoc, one_add_one_eq_two] using
        ascPochhammer_eval_succ_left_complex n ((t : ℂ) + 1)
    have hstep := mul_ascPochhammer_eval_succ_eq n t
    rw [Int.cast_add, Int.cast_one, hc'] at hstep
    linear_combination hstep
  have hmul := congrArg
    (fun w ↦ (2 * (c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / (n ! : ℂ)) * w) hrel
  simp only [mul_zero] at hmul
  have h1 : 2 * (c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / (n ! : ℂ) *
      (-((t : ℂ) + 1 / 2) * hypergeomHalfShift n (t + 1) (-c ^ 2)) =
      -(t : ℂ) * (2 * (t : ℂ) + 1) * backDiscreteJ n c (t + 1) := by
    rw [backDiscreteJ_def n c (t + 1), hpoch1]; ring
  have h2 : 2 * (c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / (n ! : ℂ) *
      ((((n : ℂ) - t) / 2) * hypergeomHalfShift n t (-c ^ 2)) =
      ((n : ℂ) ^ 2 - (t : ℂ) ^ 2) * backDiscreteJ n c t := by
    rw [backDiscreteJ_def n c t, hpoch0]; ring
  have h3 : 2 * (c / 2) ^ n * (ascPochhammer ℂ (n + 1)).eval (t : ℂ) / (n ! : ℂ) *
      ((((n : ℂ) + t + 1) / 2) * (1 - -c ^ 2) * hypergeomHalfShift n (t + 2) (-c ^ 2)) =
      (t : ℂ) * ((t : ℂ) + 1) * (1 + c ^ 2) * backDiscreteJ n c (t + 2) := by
    have hstep : 2 * (c / 2) ^ n *
        (((n : ℂ) + t + 1) * (ascPochhammer ℂ (n + 1)).eval (t : ℂ)) / (n ! : ℂ) *
        ((1 - -c ^ 2) / 2) =
        (t : ℂ) * ((t : ℂ) + 1) * (1 + c ^ 2) *
          ((c / 2) ^ n * (ascPochhammer ℂ n).eval (((t + 2 : ℤ) : ℂ)) / (n ! : ℂ)) := by
      rw [hpoch2]; ring
    rw [backDiscreteJ_def n c (t + 2)]
    linear_combination (hypergeomHalfShift n (t + 2) (-c ^ 2)) * hstep
  rw [backDiffOp_two_apply, backDiffOp_apply,
    show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega,
    show t + 1 - 1 = t by omega, two_nsmul]
  linear_combination hmul - h1 + h2 - h3

/-- `backDiscreteI n c` satisfies the backward discrete modified Bessel difference equation for all
`n : ℕ`, `t : ℤ`, and `c : ℂ` with `1 - c ^ 2 ∈ Complex.slitPlane`. -/
theorem backDiscreteI_difference_eq (n : ℕ) {c : ℂ} (hc : 1 - c ^ 2 ∈ slitPlane) (t : ℤ) :
    (t : ℂ) * ((t : ℂ) + 1) * (backDiffOp^[2]) (backDiscreteI n c) (t + 2) +
        (t : ℂ) * backDiffOp (backDiscreteI n c) (t + 1) -
        c ^ 2 * (t : ℂ) * ((t : ℂ) + 1) * backDiscreteI n c (t + 2) -
        (n : ℂ) ^ 2 * backDiscreteI n c t = 0 := by
  have hc' : 1 + (Complex.I * c) ^ 2 ∈ slitPlane := by
    rwa [I_mul_sq, ← sub_eq_add_neg]
  have hJ := backDiscreteJ_difference_eq n hc' t
  rw [backDiffOp_two_apply, backDiffOp_apply,
    show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega,
    show t + 1 - 1 = t by omega, two_nsmul] at hJ ⊢
  rw [backDiscreteI_eq_neg_I_pow_backDiscreteJ n c (t + 2),
    backDiscreteI_eq_neg_I_pow_backDiscreteJ n c (t + 1),
    backDiscreteI_eq_neg_I_pow_backDiscreteJ n c t]
  rw [I_mul_sq] at hJ
  linear_combination (-Complex.I) ^ n * hJ

end DifferenceEquations

end Papers.arxiv_2306_14656
