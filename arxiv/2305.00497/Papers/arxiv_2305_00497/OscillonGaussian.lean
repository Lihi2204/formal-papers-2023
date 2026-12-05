module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_00497.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gaussian Oscillon Multi-Mode Ansatz, Mass Matrix, and Stiffness Matrix

This module formalizes the Gaussian multi-mode ansatz and mass/stiffness matrix spectral bounds in
Section 6 (`\label{oscillon}`, lines 561–583) of S. Navarro-Obregón, L. M. Nieto, and
J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)), covering Eqs. `(6.17)–(6.18)`, `(6.21)`:

- Single-mode Gaussian oscillon profile `(6.21)` (`gaussianOscillonAnsatz`), internal/Derrick
  modes `(6.18)` (`gaussianInternalMode`) with closed forms for `k = 0, 1, 2` and general
  polynomial-Gaussian structure, smoothness, parity, integrability, and super-polynomial decay,
  and the multi-mode ansatz `(6.17)` (`gaussianRadAnsatz`).
- Coupled finite-mode mass and stiffness matrices (`gaussianMassMatrix`, `gaussianStiffnessMatrix`)
  with symmetry, positive definiteness, and the Rayleigh-quotient lower bound `4 (vᵀ M v) < vᵀ K v`
  showing all linearized normal frequencies lie strictly above `ω = 2`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ## Private Calculus, Algebraic, and Finset Helpers -/

private lemma integrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma pow_abs_mul_exp_neg_le {b : ℝ} (hb : 0 < b) (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-2 * b * x ^ 2) ≤
      (1 + (m.factorial : ℝ) / b ^ m) * Real.exp (-b * x ^ 2) := by
  have hexp : (x ^ 2) ^ m ≤ (m.factorial : ℝ) / b ^ m * Real.exp (b * x ^ 2) := by
    have h := Real.pow_div_factorial_le_exp (b * x ^ 2) (by positivity) m
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb m)]; nlinarith
  have hxm : |x| ^ m ≤ 1 + (x ^ 2) ^ m := by
    rcases le_or_gt |x| 1 with h1 | h1
    · exact (pow_le_one₀ (abs_nonneg x) h1).trans (by linarith [pow_nonneg (sq_nonneg x) m])
    · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_left₀ (abs_nonneg x)
        (by rw [← sq_abs]; nlinarith) m)
  have hprod : Real.exp (b * x ^ 2) * Real.exp (-2 * b * x ^ 2) = Real.exp (-b * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle1 : Real.exp (-2 * b * x ^ 2) ≤ Real.exp (-b * x ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  calc |x| ^ m * Real.exp (-2 * b * x ^ 2)
      ≤ (1 + (m.factorial : ℝ) / b ^ m * Real.exp (b * x ^ 2)) * Real.exp (-2 * b * x ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-2 * b * x ^ 2) +
          (m.factorial : ℝ) / b ^ m * (Real.exp (b * x ^ 2) * Real.exp (-2 * b * x ^ 2)) := by
        ring
    _ ≤ Real.exp (-b * x ^ 2) + (m.factorial : ℝ) / b ^ m * Real.exp (-b * x ^ 2) := by
        rw [hprod]; gcongr
    _ = (1 + (m.factorial : ℝ) / b ^ m) * Real.exp (-b * x ^ 2) := by ring

private lemma tendsto_pow_mul_exp_neg_atTop {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have hb2 : 0 < b / 2 := by positivity
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
    (f := fun x : ℝ ↦ ‖x ^ m * Real.exp (-b * x ^ 2)‖)
    (g := fun x : ℝ ↦ (1 + (m.factorial : ℝ) / (b / 2) ^ m) * Real.exp (-(b / 2) * x ^ 2))
    (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      show -b * x ^ 2 = -2 * (b / 2) * x ^ 2 by ring]
    exact pow_abs_mul_exp_neg_le hb2 m x
  · have hpow : Tendsto (fun x : ℝ ↦ -(b / 2) * x ^ 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
        hb2)).congr fun x ↦ by simp [neg_mul]
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hpow).const_mul
      (1 + (m.factorial : ℝ) / (b / 2) ^ m)

/-! ## Section 1: Gaussian Oscillon and Multi-Mode Ansatz `(6.17)–(6.18)`, `(6.21)` -/

/-- Single-mode Gaussian oscillon profile `(6.21)`:
`Φ_o(x; a) = -1 + a * exp(-(x / R)^2)`. -/
noncomputable def gaussianOscillonAnsatz (a R x : ℝ) : ℝ := -1 + a * Real.exp (-(x / R) ^ 2)

theorem gaussianOscillonAnsatz_def :
    gaussianOscillonAnsatz = fun a R x ↦ -1 + a * Real.exp (-(x / R) ^ 2) := by rfl

@[simp] theorem gaussianOscillonAnsatz_apply (a R x : ℝ) :
    gaussianOscillonAnsatz a R x = -1 + a * Real.exp (-(x / R) ^ 2) := by rfl

theorem gaussianOscillonAnsatz_even (a R x : ℝ) :
    gaussianOscillonAnsatz a R (-x) = gaussianOscillonAnsatz a R x := by
  simp only [gaussianOscillonAnsatz_apply, neg_div, neg_sq]

theorem tendsto_gaussianOscillonAnsatz_atTop (a R : ℝ) (hR : R ≠ 0) :
    Tendsto (gaussianOscillonAnsatz a R) atTop (𝓝 (-1)) := by
  rw [gaussianOscillonAnsatz_def]
  have hpow : Tendsto (fun x : ℝ ↦ (x / R) ^ 2) atTop atTop := by
    simpa [Function.comp_def, div_pow, sq_abs] using (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_abs_atTop_atTop.atTop_div_const (abs_pos.mpr hR))
  simpa using tendsto_const_nhds.add
    ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).const_mul a)

theorem tendsto_gaussianOscillonAnsatz_atBot (a R : ℝ) (hR : R ≠ 0) :
    Tendsto (gaussianOscillonAnsatz a R) atBot (𝓝 (-1)) := by
  rw [show gaussianOscillonAnsatz a R = fun x ↦ gaussianOscillonAnsatz a R (-x) from
    funext fun x ↦ (gaussianOscillonAnsatz_even a R x).symm]
  exact (tendsto_gaussianOscillonAnsatz_atTop a R hR).comp tendsto_neg_atBot_atTop

/-- Higher Gaussian internal/Derrick modes `(6.18)`:
`h_k(x / r) = (1 / k!) * d^k / dr^k exp(-(x / r)^2)`. -/
noncomputable def gaussianInternalMode (k : ℕ) (x r : ℝ) : ℝ :=
  (1 / (k.factorial : ℝ)) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-(x / y) ^ 2)) r

theorem gaussianInternalMode_def : gaussianInternalMode = fun k x r ↦
    (1 / (k.factorial : ℝ)) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-(x / y) ^ 2)) r := by rfl

@[simp] theorem gaussianInternalMode_apply (k : ℕ) (x r : ℝ) : gaussianInternalMode k x r =
    (1 / (k.factorial : ℝ)) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-(x / y) ^ 2)) r := by rfl

theorem gaussianInternalMode_zero (x r : ℝ) :
    gaussianInternalMode 0 x r = Real.exp (-(x / r) ^ 2) := by simp

theorem gaussianInternalMode_even (k : ℕ) (x : ℝ) {r : ℝ} (_hr : r ≠ 0) :
    gaussianInternalMode k (-x) r = gaussianInternalMode k x r := by
  simp only [gaussianInternalMode_apply, neg_div, neg_sq]

private def gaussianPolyCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => -(k : ℝ) * gaussianPolyCoeff k 0
  | k + 1, j + 1 =>
      -((k : ℝ) + 2 * ((j + 1 : ℕ) : ℝ)) * gaussianPolyCoeff k (j + 1) +
        2 * gaussianPolyCoeff k j

private lemma gaussianPolyCoeff_eq_zero_of_lt : ∀ k j : ℕ, k < j → gaussianPolyCoeff k j = 0
  | 0, _ + 1, _ => rfl
  | k + 1, j + 1, hlt => by
    have h1 : k < j := Nat.succ_lt_succ_iff.mp hlt
    simp [gaussianPolyCoeff, gaussianPolyCoeff_eq_zero_of_lt k (j + 1)
      (h1.trans (Nat.lt_succ_self j)), gaussianPolyCoeff_eq_zero_of_lt k j h1]

private lemma gaussianPolyCoeff_zero_of_pos : ∀ k : ℕ, 1 ≤ k → gaussianPolyCoeff k 0 = 0
  | 1, _ => by simp [gaussianPolyCoeff]
  | k + 2, _ => by
    rw [gaussianPolyCoeff, gaussianPolyCoeff_zero_of_pos (k + 1) (by omega), mul_zero]

private lemma gaussianPolyCoeff_diag : ∀ k : ℕ, gaussianPolyCoeff k k = (2 : ℝ) ^ k
  | 0 => by simp [gaussianPolyCoeff]
  | k + 1 => by
    rw [gaussianPolyCoeff, gaussianPolyCoeff_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k),
      gaussianPolyCoeff_diag k]; ring

private noncomputable def gaussianIterDerivExpr (k : ℕ) (x y : ℝ) : ℝ :=
  y⁻¹ ^ k * (∑ j ∈ Finset.range (k + 1), gaussianPolyCoeff k j * (x / y) ^ (2 * j)) *
    Real.exp (-(x / y) ^ 2)

private lemma hasDerivAt_gaussianIterDerivExpr (k : ℕ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (gaussianIterDerivExpr k x) (gaussianIterDerivExpr (k + 1) x y) y := by
  let P : ℝ → ℝ := fun z ↦
    ∑ j ∈ Finset.range (k + 1), gaussianPolyCoeff k j * (x / z) ^ (2 * j)
  let P' : ℝ := ∑ j ∈ Finset.range (k + 1),
    gaussianPolyCoeff k j * (-(2 * (j : ℝ)) * (x / y) ^ (2 * j) * y⁻¹)
  let E : ℝ → ℝ := fun z ↦ Real.exp (-(x / z) ^ 2)
  have hinv : HasDerivAt (fun z : ℝ ↦ z⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy
  have hq : HasDerivAt (fun z : ℝ ↦ x / z) (x * -(y ^ 2)⁻¹) y := by
    simpa only [div_eq_mul_inv] using hinv.const_mul x
  have hWk : HasDerivAt (fun z : ℝ ↦ z⁻¹ ^ k) (-(k : ℝ) * y⁻¹ ^ (k + 1)) y := by
    refine (hinv.pow k).congr_deriv ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ, mul_inv]; ring
  have hTerm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun z : ℝ ↦ gaussianPolyCoeff k j * (x / z) ^ (2 * j))
        (gaussianPolyCoeff k j * (-(2 * (j : ℝ)) * (x / y) ^ (2 * j) * y⁻¹)) y := fun j _ ↦ by
    refine ((hq.fun_pow (2 * j)).const_mul (gaussianPolyCoeff k j)).congr_deriv ?_
    rcases j with _ | j
    · simp
    · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel, div_eq_mul_inv, mul_inv]
      push_cast; ring
  have hE : HasDerivAt E (2 * (x / y) ^ 2 * y⁻¹ * E y) y := by
    dsimp only [E]
    refine (((hq.fun_pow 2).fun_neg).exp).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, pow_two, mul_inv, div_eq_mul_inv]
    ring
  have hP : HasDerivAt P P' y := HasDerivAt.fun_sum hTerm
  refine ((hWk.fun_mul hP).fun_mul hE).congr_deriv ?_
  have hsum_eq :
      ∑ j ∈ Finset.range (k + 2), gaussianPolyCoeff (k + 1) j * (x / y) ^ (2 * j) =
        (-(k : ℝ) * P y + P' * y) + 2 * (x / y) ^ 2 * P y := by
    have hP'_eq : P' * y = ∑ j ∈ Finset.range (k + 1),
        gaussianPolyCoeff k j * (-(2 * (j : ℝ)) * (x / y) ^ (2 * j)) := by
      simp only [P', Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    rw [hP'_eq, Finset.sum_range_succ' _ (k + 1), pow_zero, mul_one]
    have hsplit : ∑ j ∈ Finset.range (k + 1),
          gaussianPolyCoeff (k + 1) (j + 1) * (x / y) ^ (2 * (j + 1)) =
        (∑ j ∈ Finset.range (k + 1),
          (-((k : ℝ) + 2 * (j + 1 : ℕ)) * gaussianPolyCoeff k (j + 1)) *
            (x / y) ^ (2 * (j + 1))) + 2 * (x / y) ^ 2 * P y := by
      simp only [gaussianPolyCoeff, add_mul, Finset.sum_add_distrib, P, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]; ring
    have hshift : ∑ j ∈ Finset.range (k + 1),
          (-((k : ℝ) + 2 * (j + 1 : ℕ)) * gaussianPolyCoeff k (j + 1)) * (x / y) ^ (2 * (j + 1)) +
          gaussianPolyCoeff (k + 1) 0 =
        ∑ j ∈ Finset.range (k + 2),
          -((k : ℝ) + 2 * (j : ℝ)) * gaussianPolyCoeff k j * (x / y) ^ (2 * j) := by
      rw [Finset.sum_range_succ' _ (k + 1), gaussianPolyCoeff]
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, add_zero]
    have htop : ∑ j ∈ Finset.range (k + 2),
          -((k : ℝ) + 2 * (j : ℝ)) * gaussianPolyCoeff k j * (x / y) ^ (2 * j) =
        -(k : ℝ) * P y + ∑ j ∈ Finset.range (k + 1),
          gaussianPolyCoeff k j * (-(2 * (j : ℝ)) * (x / y) ^ (2 * j)) := by
      rw [Finset.sum_range_succ _ (k + 1),
        gaussianPolyCoeff_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k), mul_zero, zero_mul,
        add_zero]
      simp only [P, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hsplit, hshift, htop]
  rw [gaussianIterDerivExpr, hsum_eq, pow_succ]
  have hpy : P' = y⁻¹ * (P' * y) := by
    rw [mul_comm P' y, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  conv_lhs => rw [hpy]
  dsimp only [E]
  ring

private lemma eventuallyEq_iteratedDeriv_gaussian (k : ℕ) (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    iteratedDeriv k (fun y : ℝ ↦ Real.exp (-(x / y) ^ 2)) =ᶠ[𝓝 r] gaussianIterDerivExpr k x := by
  induction k generalizing r with
  | zero =>
    filter_upwards with y; simp [iteratedDeriv_zero, gaussianIterDerivExpr, gaussianPolyCoeff]
  | succ k ih =>
    filter_upwards [isOpen_ne.mem_nhds hr] with y hy
    rw [iteratedDeriv_succ, (ih hy).deriv_eq, (hasDerivAt_gaussianIterDerivExpr k x hy).deriv]

private lemma gaussianInternalMode_eq_iteratedDeriv_expr (k : ℕ) (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    gaussianInternalMode k x r =
      (1 / (k.factorial : ℝ)) * r⁻¹ ^ k *
        (∑ j ∈ Finset.range (k + 1), gaussianPolyCoeff k j * (x / r) ^ (2 * j)) *
        Real.exp (-(x / r) ^ 2) := by
  rw [gaussianInternalMode_apply, (eventuallyEq_iteratedDeriv_gaussian k x hr).eq_of_nhds,
    gaussianIterDerivExpr]; ring

/-- Closed form for `k = 1`: the Gaussian Derrick mode `(2 x^2 / r^3) exp(-(x/r)^2)`. -/
theorem gaussianInternalMode_one (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    gaussianInternalMode 1 x r = (2 * x ^ 2 / r ^ 3) * Real.exp (-(x / r) ^ 2) := by
  have h0 : gaussianPolyCoeff 1 0 = 0 := by simp [gaussianPolyCoeff]
  have h1 : gaussianPolyCoeff 1 1 = 2 := by simp [gaussianPolyCoeff]
  rw [gaussianInternalMode_eq_iteratedDeriv_expr 1 x hr, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1]
  simp only [Nat.factorial_one, Nat.cast_one, mul_zero, zero_mul, zero_add, pow_one, div_pow]
  field_simp [hr]

/-- Closed form for `k = 2`: `(2 x^4 / r^6 - 3 x^2 / r^4) exp(-(x/r)^2)`. -/
theorem gaussianInternalMode_two (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    gaussianInternalMode 2 x r =
      (2 * x ^ 4 / r ^ 6 - 3 * x ^ 2 / r ^ 4) * Real.exp (-(x / r) ^ 2) := by
  have h0 : gaussianPolyCoeff 2 0 = 0 := by simp [gaussianPolyCoeff]
  have h1 : gaussianPolyCoeff 2 1 = -6 := by simp [gaussianPolyCoeff]; norm_num
  have h2 : gaussianPolyCoeff 2 2 = 4 := by simp [gaussianPolyCoeff]; norm_num
  rw [gaussianInternalMode_eq_iteratedDeriv_expr 2 x hr, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  simp only [Nat.factorial_two, Nat.cast_ofNat, zero_mul, zero_add, div_pow, inv_pow]
  field_simp [hr]; ring

/-- General polynomial-Gaussian structure of `gaussianInternalMode k` for `k ≥ 1` (`r ≠ 0`). -/
theorem gaussianInternalMode_eq_poly_mul_exp {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : r ≠ 0) :
    ∃ c : ℕ → ℝ, c 0 = 0 ∧ ∀ x : ℝ,
      gaussianInternalMode k x r =
        (∑ j ∈ Finset.range (k + 1), c j * (x / r) ^ (2 * j)) * Real.exp (-(x / r) ^ 2) := by
  refine ⟨fun j ↦ (1 / (k.factorial : ℝ)) * r⁻¹ ^ k * gaussianPolyCoeff k j, ?_, fun x ↦ ?_⟩
  · dsimp only; rw [gaussianPolyCoeff_zero_of_pos k hk, mul_zero]
  · rw [gaussianInternalMode_eq_iteratedDeriv_expr k x hr, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem contDiff_gaussianInternalMode (k : ℕ) {r : ℝ} (hr : r ≠ 0) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ gaussianInternalMode k x r) := by
  rw [show (fun x : ℝ ↦ gaussianInternalMode k x r) = fun x : ℝ ↦
      (1 / (k.factorial : ℝ)) * r⁻¹ ^ k *
        (∑ j ∈ Finset.range (k + 1), gaussianPolyCoeff k j * (x / r) ^ (2 * j)) *
        Real.exp (-(x / r) ^ 2) from
    funext fun x ↦ gaussianInternalMode_eq_iteratedDeriv_expr k x hr]
  exact ((contDiff_const.mul (ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_id.div_const r).pow (2 * j)))).mul
    ((contDiff_id.div_const r).pow 2).neg.exp)

/-- Super-polynomial Gaussian decay (`Schwartz` decay) of `gaussianInternalMode k · r`. -/
theorem gaussianInternalMode_decay (k m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      |x| ^ m * |gaussianInternalMode k x r| ≤ C * Real.exp (-(1 / (2 * r ^ 2)) * x ^ 2) := by
  let b : ℝ := 1 / (2 * r ^ 2)
  have hb : 0 < b := by positivity
  let coef : ℕ → ℝ := fun j ↦
    |(1 / (k.factorial : ℝ)) * r⁻¹ ^ k * gaussianPolyCoeff k j| / |r| ^ (2 * j)
  let B : ℝ := ∑ j ∈ Finset.range (k + 1),
    coef j * (1 + ((m + 2 * j).factorial : ℝ) / b ^ (m + 2 * j))
  refine ⟨B + 1, by positivity, fun x ↦ ?_⟩
  have heq : gaussianInternalMode k x r =
      (∑ j ∈ Finset.range (k + 1),
        ((1 / (k.factorial : ℝ)) * r⁻¹ ^ k * gaussianPolyCoeff k j) * (x / r) ^ (2 * j)) *
      Real.exp (-(x / r) ^ 2) := by
    rw [gaussianInternalMode_eq_iteratedDeriv_expr k x hr, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : |∑ j ∈ Finset.range (k + 1),
      ((1 / (k.factorial : ℝ)) * r⁻¹ ^ k * gaussianPolyCoeff k j) * (x / r) ^ (2 * j)| ≤
      ∑ j ∈ Finset.range (k + 1), coef j * |x| ^ (2 * j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_div, div_pow]; dsimp only [coef]; ring
  calc |x| ^ m * (|∑ j ∈ Finset.range (k + 1), _ * (x / r) ^ (2 * j)| * Real.exp (-(x / r) ^ 2))
      ≤ |x| ^ m * ((∑ j ∈ Finset.range (k + 1), coef j * |x| ^ (2 * j)) *
          Real.exp (-(x / r) ^ 2)) := by gcongr
    _ = ∑ j ∈ Finset.range (k + 1), coef j * (|x| ^ (m + 2 * j) * Real.exp (-2 * b * x ^ 2)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add, show -(x / r) ^ 2 = -2 * b * x ^ 2 by simp only [b]; field_simp [hr]]
        ring
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          coef j * ((1 + ((m + 2 * j).factorial : ℝ) / b ^ (m + 2 * j)) * Real.exp (-b * x ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_abs_mul_exp_neg_le hb (m + 2 * j) x) (by positivity)
    _ = B * Real.exp (-b * x ^ 2) := by
        dsimp only [B]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (B + 1) * Real.exp (-b * x ^ 2) := by gcongr; linarith

theorem tendsto_pow_mul_gaussianInternalMode_cocompact (k m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun x : ℝ ↦ x ^ m * gaussianInternalMode k x r) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := gaussianInternalMode_decay k m hr
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun x : ℝ ↦ C * Real.exp (-(1 / (2 * r ^ 2)) * x ^ 2))
    (fun x ↦ by simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hC x) ?_)
  have hb : 0 < 1 / (2 * r ^ 2) := by positivity
  have ha : Tendsto (fun x : ℝ ↦ |x| ^ 2) (cocompact ℝ) atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
      fun x ↦ by simp [Real.norm_eq_abs]
  have hsq : Tendsto (fun x : ℝ ↦ -(1 / (2 * r ^ 2)) * x ^ 2) (cocompact ℝ) atBot :=
    (tendsto_neg_atTop_atBot.comp (ha.const_mul_atTop hb)).congr fun x ↦ by
      simp [sq_abs, neg_mul]
  simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul C

theorem integrable_pow_mul_gaussianInternalMode (k m : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Integrable (fun x : ℝ ↦ x ^ m * gaussianInternalMode k x r) := by
  obtain ⟨C, _, hC⟩ := gaussianInternalMode_decay k m hr
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * r ^ 2))).const_mul C).mono'
    (((continuous_pow m).mul
      (contDiff_gaussianInternalMode k hr (n := 0)).continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hC x)

theorem integrable_gaussianInternalMode (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Integrable (fun x : ℝ ↦ gaussianInternalMode k x r) := by
  simpa using integrable_pow_mul_gaussianInternalMode k 0 hr

/-- Multi-mode Gaussian oscillon ansatz `(6.17)`:
`Φ_{o, rad}(x; a, δ) = -1 + a(t) * exp(-(x/R)^2) + ∑ k, δ_k(t) * h_{k+1}(x/r)`. -/
noncomputable def gaussianRadAnsatz {n : ℕ} (R r : ℝ) (a : ℝ → ℝ) (δ : Fin n → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  -1 + a t * Real.exp (-(x / R) ^ 2) + ∑ k : Fin n, δ k t * gaussianInternalMode (k.1 + 1) x r

theorem gaussianRadAnsatz_def : @gaussianRadAnsatz = fun n R r a δ x t ↦
    -1 + a t * Real.exp (-(x / R) ^ 2) +
      ∑ k : Fin n, δ k t * gaussianInternalMode (k.1 + 1) x r := by rfl

@[simp] theorem gaussianRadAnsatz_apply {n : ℕ} (R r : ℝ) (a : ℝ → ℝ) (δ : Fin n → ℝ → ℝ)
    (x t : ℝ) : gaussianRadAnsatz R r a δ x t =
    -1 + a t * Real.exp (-(x / R) ^ 2) +
      ∑ k : Fin n, δ k t * gaussianInternalMode (k.1 + 1) x r := by rfl

theorem gaussianRadAnsatz_zero_modes (R r : ℝ) (a : ℝ → ℝ) (δ : Fin 0 → ℝ → ℝ) (x t : ℝ) :
    gaussianRadAnsatz R r a δ x t = gaussianOscillonAnsatz (a t) R x := by simp

theorem gaussianRadAnsatz_even {n : ℕ} {R r : ℝ} (_hR : R ≠ 0) (hr : r ≠ 0) (a : ℝ → ℝ)
    (δ : Fin n → ℝ → ℝ) (x t : ℝ) :
    gaussianRadAnsatz R r a δ (-x) t = gaussianRadAnsatz R r a δ x t := by
  simp only [gaussianRadAnsatz_apply, neg_div, neg_sq, gaussianInternalMode_even _ _ hr]

/-! ## Section 2: Coupled Normal-Mode Reduction `(6.19)–(6.20)` -/

/-- Basis modes of `(6.17)`: `ψ_0(x) = exp(-(x/R)^2)` and `ψ_k(x) = h_k(x/r)` for `k ≥ 1`. -/
noncomputable def gaussianBasisMode (R r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then Real.exp (-(x / R) ^ 2) else gaussianInternalMode k x r

theorem gaussianBasisMode_def : gaussianBasisMode = fun R r k x ↦
    if k = 0 then Real.exp (-(x / R) ^ 2) else gaussianInternalMode k x r := by rfl

@[simp] theorem gaussianBasisMode_zero (R r x : ℝ) :
    gaussianBasisMode R r 0 x = Real.exp (-(x / R) ^ 2) := by simp [gaussianBasisMode]

@[simp] theorem gaussianBasisMode_succ (R r : ℝ) (k : ℕ) (x : ℝ) :
    gaussianBasisMode R r (k + 1) x = gaussianInternalMode (k + 1) x r := by
  simp [gaussianBasisMode]

theorem gaussianRadAnsatz_eq_sum {n : ℕ} (R r : ℝ) (a : ℝ → ℝ) (δ : Fin n → ℝ → ℝ) (x t : ℝ) :
    gaussianRadAnsatz R r a δ x t =
      -1 + ∑ k : Fin (n + 1), Fin.cases (a t) (fun j ↦ δ j t) k * gaussianBasisMode R r k.1 x := by
  rw [Fin.sum_univ_succ, gaussianRadAnsatz_apply]; simp [add_assoc]

/-- Mass matrix `m_{k,l} = 1/2 ∫ ψ_k(x) ψ_l(x) dx` of the multi-mode Gaussian ansatz `(6.19)`. -/
noncomputable def gaussianMassMatrix (n : ℕ) (R r : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun k l ↦ 1 / 2 * ∫ x : ℝ, gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x

theorem gaussianMassMatrix_def (n : ℕ) (R r : ℝ) : gaussianMassMatrix n R r = fun k l ↦
    1 / 2 * ∫ x : ℝ, gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x := by rfl

@[simp] theorem gaussianMassMatrix_apply (n : ℕ) (R r : ℝ) (k l : Fin (n + 1)) :
    gaussianMassMatrix n R r k l =
      1 / 2 * ∫ x : ℝ, gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x := by rfl

theorem isSymm_gaussianMassMatrix (n : ℕ) {R r : ℝ} (_hR : R ≠ 0) (_hr : r ≠ 0) :
    (gaussianMassMatrix n R r).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, gaussianMassMatrix_apply]; congr 2; ext x; ring

/-- Stiffness matrix `ω²_{k,l} = ∫ (1/2 ψ_k'(x) ψ_l'(x) + 2 ψ_k(x) ψ_l(x)) dx` of `(6.19)`. -/
noncomputable def gaussianStiffnessMatrix (n : ℕ) (R r : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun k l ↦ ∫ x : ℝ,
    (1 / 2 * deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x +
      2 * gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x)

theorem gaussianStiffnessMatrix_def (n : ℕ) (R r : ℝ) :
    gaussianStiffnessMatrix n R r = fun k l ↦ ∫ x : ℝ,
      (1 / 2 * deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x +
        2 * gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x) := by rfl

@[simp] theorem gaussianStiffnessMatrix_apply (n : ℕ) (R r : ℝ) (k l : Fin (n + 1)) :
    gaussianStiffnessMatrix n R r k l = ∫ x : ℝ,
      (1 / 2 * deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x +
        2 * gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x) := by rfl

theorem isSymm_gaussianStiffnessMatrix (n : ℕ) {R r : ℝ} (_hR : R ≠ 0) (_hr : r ≠ 0) :
    (gaussianStiffnessMatrix n R r).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, gaussianStiffnessMatrix_apply]; congr 1; ext x; ring

/-- Exponential Gaussian decay bound for each basis mode `ψ_k`. -/
theorem gaussianBasisMode_decay {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (k : ℕ) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
      ∀ x : ℝ, |gaussianBasisMode R r k x| ≤ C * Real.exp (-b * x ^ 2) := by
  rcases k with _ | k
  · refine ⟨1, 1 / R ^ 2, one_pos, by positivity, fun x ↦ ?_⟩
    rw [gaussianBasisMode_zero, abs_of_pos (Real.exp_pos _), one_mul,
      show -(x / R) ^ 2 = -(1 / R ^ 2) * x ^ 2 by field_simp [hR]]
  · obtain ⟨C, hC, hbd⟩ := gaussianInternalMode_decay (k + 1) 0 hr
    exact ⟨C, 1 / (2 * r ^ 2), hC, by positivity, fun x ↦ by simpa using hbd x⟩

/-- Smoothness of each basis mode `ψ_k` of the multi-mode Gaussian ansatz `(6.17)`. -/
theorem contDiff_gaussianBasisMode {R r : ℝ} (hr : r ≠ 0) (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (gaussianBasisMode R r k) := by
  rcases k with _ | k
  · rw [show gaussianBasisMode R r 0 = fun x ↦ Real.exp (-(x / R) ^ 2) from
      funext (gaussianBasisMode_zero R r)]
    exact ((contDiff_id.div_const R).pow 2).neg.exp
  · rw [show gaussianBasisMode R r (k + 1) = fun x ↦ gaussianInternalMode (k + 1) x r from
      funext (gaussianBasisMode_succ R r k)]
    exact contDiff_gaussianInternalMode (k + 1) hr

/-- Pairwise integrability of basis modes `ψ_k * ψ_l` on `ℝ`. -/
theorem integrable_gaussianBasisMode_mul {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (k l : ℕ) :
    Integrable (fun x : ℝ ↦ gaussianBasisMode R r k x * gaussianBasisMode R r l x) := by
  obtain ⟨Ck, bk, _, hbk, hdk⟩ := gaussianBasisMode_decay hR hr k
  obtain ⟨Cl, bl, _, hbl, hdl⟩ := gaussianBasisMode_decay hR hr l
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < bk + bl)).const_mul (Ck * Cl)).mono'
    (((contDiff_gaussianBasisMode hr k (n := 0)).continuous.mul
      (contDiff_gaussianBasisMode hr l (n := 0)).continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |gaussianBasisMode R r k x| * |gaussianBasisMode R r l x|
      ≤ (Ck * Real.exp (-bk * x ^ 2)) * (Cl * Real.exp (-bl * x ^ 2)) :=
        mul_le_mul (hdk x) (hdl x) (abs_nonneg _) (by positivity)
    _ = Ck * Cl * Real.exp (-(bk + bl) * x ^ 2) := by
        rw [show -(bk + bl) * x ^ 2 = -bk * x ^ 2 + -bl * x ^ 2 by ring, Real.exp_add]; ring

private lemma deriv_gaussianBasisMode_eq {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (k : ℕ) :
    ∃ p : ℕ → ℝ, ∃ s : ℝ, s ≠ 0 ∧ ∀ x : ℝ,
      deriv (gaussianBasisMode R r k) x =
        (∑ j ∈ Finset.range (k + 2), p j * (x / s) ^ (2 * j + 1)) * Real.exp (-(x / s) ^ 2) := by
  rcases k with _ | k
  · refine ⟨fun j ↦ if j = 0 then -2 / R else 0, R, hR, fun x ↦ ?_⟩
    rw [show gaussianBasisMode R r 0 = fun y ↦ Real.exp (-(y / R) ^ 2) from
      funext (gaussianBasisMode_zero R r)]
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y / R) ^ 2))
        ((-2 / R * (x / R) ^ 1) * Real.exp (-(x / R) ^ 2)) x := by
      refine (((hasDerivAt_id x).div_const R).fun_pow 2).fun_neg.exp.congr_deriv ?_
      simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [hR]
    rw [hd.deriv, Finset.sum_range_succ, Finset.sum_range_one]; simp
  · refine ⟨fun j ↦ (1 / ((k + 1).factorial : ℝ)) * r⁻¹ ^ (k + 1) * (-2 / r) *
        (if j = k + 1 then gaussianPolyCoeff (k + 1) (k + 1)
         else if j = 0 then -(1 : ℝ) * gaussianPolyCoeff (k + 1) 1
         else gaussianPolyCoeff (k + 1) j - ((j + 1 : ℕ) : ℝ) * gaussianPolyCoeff (k + 1) (j + 1)),
      r, hr, fun x ↦ ?_⟩
    rw [show gaussianBasisMode R r (k + 1) = fun y ↦
        (1 / ((k + 1).factorial : ℝ)) * r⁻¹ ^ (k + 1) *
          (∑ j ∈ Finset.range (k + 2), gaussianPolyCoeff (k + 1) j * (y / r) ^ (2 * j)) *
          Real.exp (-(y / r) ^ 2) from
      funext fun y ↦ by
        rw [gaussianBasisMode_succ, gaussianInternalMode_eq_iteratedDeriv_expr (k + 1) y hr]]
    let c₀ : ℝ := (1 / ((k + 1).factorial : ℝ)) * r⁻¹ ^ (k + 1)
    let Q : ℝ → ℝ := fun y ↦
      ∑ j ∈ Finset.range (k + 2), gaussianPolyCoeff (k + 1) j * (y / r) ^ (2 * j)
    let Q' : ℝ := ∑ j ∈ Finset.range (k + 2),
      gaussianPolyCoeff (k + 1) j * ((2 * j : ℕ) : ℝ) / r * (x / r) ^ (2 * j - 1)
    have hQ : HasDerivAt Q Q' x := HasDerivAt.fun_sum fun j _ ↦ by
      refine (((hasDerivAt_id x).div_const r).pow (2 * j)).const_mul
        (gaussianPolyCoeff (k + 1) j) |>.congr_deriv ?_
      simp only [id_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hE : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y / r) ^ 2))
        ((-2 / r * (x / r)) * Real.exp (-(x / r) ^ 2)) x := by
      refine (((hasDerivAt_id x).div_const r).fun_pow 2).fun_neg.exp.congr_deriv ?_
      simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [hr]
    have htot := ((hQ.const_mul c₀).mul hE).deriv
    change deriv (fun y : ℝ ↦ (c₀ * Q y) * Real.exp (-(y / r) ^ 2)) x = _ at htot
    rw [show (fun y : ℝ ↦
        (1 / ((k + 1).factorial : ℝ)) * r⁻¹ ^ (k + 1) *
          (∑ j ∈ Finset.range (k + 2), gaussianPolyCoeff (k + 1) j * (y / r) ^ (2 * j)) *
          Real.exp (-(y / r) ^ 2)) =
        fun y : ℝ ↦ (c₀ * Q y) * Real.exp (-(y / r) ^ 2) by rfl, htot]
    have h0 : gaussianPolyCoeff (k + 1) 0 = 0 :=
      gaussianPolyCoeff_zero_of_pos (k + 1) (by omega)
    have hQ_eq : (x / r) * Q x =
        ∑ j ∈ Finset.range (k + 2), gaussianPolyCoeff (k + 1) j * (x / r) ^ (2 * j + 1) := by
      dsimp only [Q]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ]; ring
    have hQ'_eq : -(r / 2) * Q' =
        ∑ j ∈ Finset.range (k + 1),
          -((j + 1 : ℕ) : ℝ) * gaussianPolyCoeff (k + 1) (j + 1) * (x / r) ^ (2 * j + 1) := by
      dsimp only [Q']; rw [Finset.sum_range_succ' _ (k + 1), h0]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      push_cast; field_simp [hr]
    have hcomb : Q x * (-2 / r * (x / r)) + Q' =
        (-2 / r) * ((x / r) * Q x + -(r / 2) * Q') := by field_simp [hr]; ring
    have hsplit_top : (x / r) * Q x =
        (∑ j ∈ Finset.range (k + 1), gaussianPolyCoeff (k + 1) j * (x / r) ^ (2 * j + 1)) +
          gaussianPolyCoeff (k + 1) (k + 1) * (x / r) ^ (2 * (k + 1) + 1) := by
      rw [hQ_eq, Finset.sum_range_succ _ (k + 1)]
    have hinner : (x / r) * Q x + -(r / 2) * Q' =
        ∑ j ∈ Finset.range (k + 3),
          (if j = k + 1 then gaussianPolyCoeff (k + 1) (k + 1)
           else if j = 0 then -(1 : ℝ) * gaussianPolyCoeff (k + 1) 1
           else gaussianPolyCoeff (k + 1) j -
             ((j + 1 : ℕ) : ℝ) * gaussianPolyCoeff (k + 1) (j + 1)) *
            (x / r) ^ (2 * j + 1) := by
      rw [Finset.sum_range_succ _ (k + 2)]
      have htop_zero :
          (if k + 2 = k + 1 then gaussianPolyCoeff (k + 1) (k + 1)
           else if k + 2 = 0 then -(1 : ℝ) * gaussianPolyCoeff (k + 1) 1
           else gaussianPolyCoeff (k + 1) (k + 2) -
             ((k + 2 + 1 : ℕ) : ℝ) * gaussianPolyCoeff (k + 1) (k + 2 + 1)) = 0 := by
        have h1 : gaussianPolyCoeff (k + 1) (k + 2) = 0 :=
          gaussianPolyCoeff_eq_zero_of_lt (k + 1) (k + 2) (by omega)
        have h2 : gaussianPolyCoeff (k + 1) (k + 3) = 0 :=
          gaussianPolyCoeff_eq_zero_of_lt (k + 1) (k + 3) (by omega)
        split_ifs <;> simp_all
      rw [htop_zero, zero_mul, add_zero, Finset.sum_range_succ _ (k + 1)]
      have hmid : (if k + 1 = k + 1 then gaussianPolyCoeff (k + 1) (k + 1)
           else if k + 1 = 0 then -(1 : ℝ) * gaussianPolyCoeff (k + 1) 1
           else gaussianPolyCoeff (k + 1) (k + 1) -
             ((k + 1 + 1 : ℕ) : ℝ) * gaussianPolyCoeff (k + 1) (k + 1 + 1)) =
          gaussianPolyCoeff (k + 1) (k + 1) := by simp
      rw [hmid, hsplit_top, hQ'_eq]
      have hlow : (∑ j ∈ Finset.range (k + 1),
            (if j = k + 1 then gaussianPolyCoeff (k + 1) (k + 1)
             else if j = 0 then -(1 : ℝ) * gaussianPolyCoeff (k + 1) 1
             else gaussianPolyCoeff (k + 1) j -
               ((j + 1 : ℕ) : ℝ) * gaussianPolyCoeff (k + 1) (j + 1)) *
              (x / r) ^ (2 * j + 1)) =
          (∑ j ∈ Finset.range (k + 1), gaussianPolyCoeff (k + 1) j * (x / r) ^ (2 * j + 1)) +
            ∑ j ∈ Finset.range (k + 1),
              -((j + 1 : ℕ) : ℝ) * gaussianPolyCoeff (k + 1) (j + 1) * (x / r) ^ (2 * j + 1) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hne : j ≠ k + 1 := by omega
        rcases j with _ | j
        · simp [h0]
        · simp only [hne, Nat.succ_ne_zero, ↓reduceIte]; ring
      rw [hlow]; ring
    rw [show c₀ * Q' * Real.exp (-(x / r) ^ 2) +
          c₀ * Q x * (-2 / r * (x / r) * Real.exp (-(x / r) ^ 2)) =
        c₀ * (Q x * (-2 / r * (x / r)) + Q') * Real.exp (-(x / r) ^ 2) by ring,
      hcomb, hinner, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c₀]; ring

private lemma deriv_gaussianBasisMode_decay {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (k : ℕ) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
      ∀ x : ℝ, |deriv (gaussianBasisMode R r k) x| ≤ C * Real.exp (-b * x ^ 2) := by
  obtain ⟨p, s, hs, hform⟩ := deriv_gaussianBasisMode_eq hR hr k
  let b : ℝ := 1 / (2 * s ^ 2)
  have hb : 0 < b := by positivity
  let coef : ℕ → ℝ := fun j ↦ |p j| / |s| ^ (2 * j + 1)
  let B : ℝ := ∑ j ∈ Finset.range (k + 2),
    coef j * (1 + ((2 * j + 1).factorial : ℝ) / b ^ (2 * j + 1))
  refine ⟨B + 1, b, by positivity, hb, fun x ↦ ?_⟩
  rw [hform x, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : |∑ j ∈ Finset.range (k + 2), p j * (x / s) ^ (2 * j + 1)| ≤
      ∑ j ∈ Finset.range (k + 2), coef j * |x| ^ (2 * j + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_div, div_pow]; dsimp only [coef]; ring
  calc |∑ j ∈ Finset.range (k + 2), p j * (x / s) ^ (2 * j + 1)| * Real.exp (-(x / s) ^ 2)
      ≤ (∑ j ∈ Finset.range (k + 2), coef j * |x| ^ (2 * j + 1)) * Real.exp (-(x / s) ^ 2) := by
        gcongr
    _ = ∑ j ∈ Finset.range (k + 2), coef j * (|x| ^ (2 * j + 1) * Real.exp (-2 * b * x ^ 2)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show -(x / s) ^ 2 = -2 * b * x ^ 2 by simp only [b]; field_simp [hs]]; ring
    _ ≤ ∑ j ∈ Finset.range (k + 2),
          coef j * ((1 + ((2 * j + 1).factorial : ℝ) / b ^ (2 * j + 1)) * Real.exp (-b * x ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (pow_abs_mul_exp_neg_le hb (2 * j + 1) x) (by positivity)
    _ = B * Real.exp (-b * x ^ 2) := by
        dsimp only [B]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (B + 1) * Real.exp (-b * x ^ 2) := by gcongr; linarith

/-- Integrability of products of spatial derivatives of the Gaussian ansatz basis modes. -/
theorem integrable_deriv_gaussianBasisMode_mul {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (k l : ℕ) :
    Integrable (fun x : ℝ ↦
      deriv (gaussianBasisMode R r k) x * deriv (gaussianBasisMode R r l) x) := by
  obtain ⟨Ck, bk, _, hbk, hdk⟩ := deriv_gaussianBasisMode_decay hR hr k
  obtain ⟨Cl, bl, _, hbl, hdl⟩ := deriv_gaussianBasisMode_decay hR hr l
  have hck : Continuous (deriv (gaussianBasisMode R r k)) :=
    (contDiff_gaussianBasisMode hr k (n := 1)).continuous_deriv_one
  have hcl : Continuous (deriv (gaussianBasisMode R r l)) :=
    (contDiff_gaussianBasisMode hr l (n := 1)).continuous_deriv_one
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < bk + bl)).const_mul (Ck * Cl)).mono'
    (hck.mul hcl).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |deriv (gaussianBasisMode R r k) x| * |deriv (gaussianBasisMode R r l) x|
      ≤ (Ck * Real.exp (-bk * x ^ 2)) * (Cl * Real.exp (-bl * x ^ 2)) :=
        mul_le_mul (hdk x) (hdl x) (abs_nonneg _) (by positivity)
    _ = Ck * Cl * Real.exp (-(bk + bl) * x ^ 2) := by
        rw [show -(bk + bl) * x ^ 2 = -bk * x ^ 2 + -bl * x ^ 2 by ring, Real.exp_add]; ring

/-- Integrability of the entrywise integrand defining `gaussianStiffnessMatrix`. -/
theorem integrable_gaussianStiffnessIntegrand {R r : ℝ} (hR : R ≠ 0) (hr : r ≠ 0) (k l : ℕ) :
    Integrable (fun x : ℝ ↦
      1 / 2 * deriv (gaussianBasisMode R r k) x * deriv (gaussianBasisMode R r l) x +
        2 * gaussianBasisMode R r k x * gaussianBasisMode R r l x) := by
  have hd : Integrable (fun x : ℝ ↦
      1 / 2 * (deriv (gaussianBasisMode R r k) x * deriv (gaussianBasisMode R r l) x)) :=
    (integrable_deriv_gaussianBasisMode_mul hR hr k l).const_mul (1 / 2)
  have hm : Integrable (fun x : ℝ ↦ 2 * (gaussianBasisMode R r k x * gaussianBasisMode R r l x)) :=
    (integrable_gaussianBasisMode_mul hR hr k l).const_mul 2
  exact (hd.add hm).congr (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

private lemma evenPoly_eq_zero_of_tendsto_zero (n : ℕ) (b : ℕ → ℝ) (hb0 : b 0 = 0)
    (ht : Tendsto (fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1), b j * u ^ (2 * j)) atTop (𝓝 0)) :
    ∀ j ≤ n, b j = 0 := by
  have hdesc : ∀ m : ℕ, m ≤ n → (∀ j : ℕ, m < j → j ≤ n → b j = 0) → b m = 0 := by
    intro m hm hgt
    rcases m with _ | m
    · exact hb0
    · have hsum_eq : ∀ u : ℝ, ∑ j ∈ Finset.range (n + 1), b j * u ^ (2 * j) =
          b (m + 1) * u ^ (2 * (m + 1)) +
            ∑ j ∈ Finset.range (m + 1), b j * u ^ (2 * j) := fun u ↦ by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun j hj1 hj2 ↦ by
            rw [Finset.mem_range] at hj1 hj2; rw [hgt j (by omega) (by omega), zero_mul],
          Finset.sum_range_succ, add_comm]
      have hdiv_zero := ht.div_atTop (tendsto_pow_atTop (by omega : 2 * (m + 1) ≠ 0))
      have htail : Tendsto (fun u : ℝ ↦
            ∑ j ∈ Finset.range (m + 1), b j * u ^ (2 * j) / u ^ (2 * (m + 1))) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range (m + 1))
          (a := fun _ ↦ (0 : ℝ)) fun j hj ↦ by
          rw [Finset.mem_range] at hj
          refine ((tendsto_const_nhds (x := b j)).div_atTop
            (tendsto_pow_atTop (by omega : 2 * (m + 1) - 2 * j ≠ 0))).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          have hpow_eq : 2 * (m + 1) - 2 * j + 2 * j = 2 * (m + 1) := by omega
          field_simp [hu.ne']; rw [mul_assoc, ← pow_add, hpow_eq]
      have hmain : (fun u : ℝ ↦
            (∑ j ∈ Finset.range (n + 1), b j * u ^ (2 * j)) / u ^ (2 * (m + 1))) =ᶠ[atTop]
          fun u : ℝ ↦ b (m + 1) +
            ∑ j ∈ Finset.range (m + 1), b j * u ^ (2 * j) / u ^ (2 * (m + 1)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [hsum_eq u, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hu.ne'), Finset.sum_div]
      have hlim : Tendsto (fun u : ℝ ↦ b (m + 1) +
            ∑ j ∈ Finset.range (m + 1), b j * u ^ (2 * j) / u ^ (2 * (m + 1)))
          atTop (𝓝 (b (m + 1))) := by
        simpa using (tendsto_const_nhds (x := b (m + 1))).add htail
      exact tendsto_nhds_unique (hlim.congr' hmain.symm) (by simpa using hdiv_zero)
  have hstrong : ∀ d k : ℕ, k ≤ n → n - d ≤ k → b k = 0 := fun d ↦ by
    induction d with
    | zero => intro k hk1 hk2; rw [show k = n by omega]; exact hdesc n le_rfl fun _ _ _ ↦ by omega
    | succ d ihd =>
      intro k hk1 hk2
      rcases eq_or_lt_of_le hk2 with hEq | hLt
      · exact hdesc k hk1 fun j hj_gt hj_le ↦ ihd j hj_le (by omega)
      · exact ihd k hk1 (by omega)
  exact fun j hj ↦ hstrong n j hj (by omega)

/-- Physical positive definiteness of `gaussianMassMatrix n R r` for all `R > 0`, `r > 0`. -/
theorem posDef_gaussianMassMatrix (n : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (gaussianMassMatrix n R r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_gaussianMassMatrix n hR.ne' hr.ne')
    fun v hv ↦ ?_
  let f : ℝ → ℝ := fun x ↦ ∑ k : Fin (n + 1), v k * gaussianBasisMode R r k.1 x
  have hint_kl : ∀ k l : Fin (n + 1), Integrable (fun x : ℝ ↦
      (v k * v l) * (gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x)) := fun k l ↦
    (integrable_gaussianBasisMode_mul hR.ne' hr.ne' k.1 l.1).const_mul _
  have hf_sq : ∀ x : ℝ, f x ^ 2 = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      (v k * v l) * (gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x) := fun x ↦ by
    simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_k : ∀ k : Fin (n + 1), Integrable (fun x : ℝ ↦ ∑ l : Fin (n + 1),
      (v k * v l) * (gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x)) := fun k ↦
    integrable_finset_sum_fun Finset.univ fun l _ ↦ hint_kl k l
  have hint_sq : Integrable (fun x : ℝ ↦ f x ^ 2) := by
    rw [funext hf_sq]; exact integrable_finset_sum_fun Finset.univ fun k _ ↦ hint_k k
  have hdot_eq : star v ⬝ᵥ (gaussianMassMatrix n R r *ᵥ v) = 1 / 2 * ∫ x : ℝ, f x ^ 2 := by
    rw [funext hf_sq, integral_finset_sum_fun Finset.univ fun k _ ↦ hint_k k]
    simp_rw [integral_finset_sum_fun Finset.univ fun l _ ↦ hint_kl _ l]
    simp only [star_trivial, dotProduct, Matrix.mulVec, gaussianMassMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_const_mul]; ring
  have hnonneg : 0 ≤ star v ⬝ᵥ (gaussianMassMatrix n R r *ᵥ v) := by
    rw [hdot_eq]; exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hc_f : Continuous f := by
    exact continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (contDiff_gaussianBasisMode hr.ne' k.1 (n := 0)).continuous
  have hae : (fun x : ℝ ↦ f x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x))
      hint_sq).mp (by linarith [hdot_eq])
  have hf0 : ∀ x : ℝ, f x = 0 := fun x ↦
    sq_eq_zero_iff.mp (congrFun (((hc_f.pow 2).ae_eq_iff_eq volume continuous_zero).mp hae) x)
  let c : Fin n → ℝ := fun i ↦ v i.succ * (1 / ((i.1 + 1).factorial : ℝ)) * r⁻¹ ^ (i.1 + 1)
  let b : ℕ → ℝ := fun j ↦ ∑ i : Fin n, c i * gaussianPolyCoeff (i.1 + 1) j
  have hb0 : b 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [gaussianPolyCoeff_zero_of_pos (i.1 + 1) (by omega), mul_zero]
  let P : ℝ → ℝ := fun u ↦ ∑ j ∈ Finset.range (n + 1), b j * u ^ (2 * j)
  have hfu : ∀ u : ℝ,
      v 0 * Real.exp (-((r / R) ^ 2) * u ^ 2) + P u * Real.exp (-u ^ 2) = 0 := fun u ↦ by
    have h0 := hf0 (r * u)
    rw [show f (r * u) = v 0 * Real.exp (-(r * u / R) ^ 2) +
        ∑ i : Fin n, v i.succ * gaussianInternalMode (i.1 + 1) (r * u) r by
      simp only [f, Fin.sum_univ_succ, Fin.val_zero, gaussianBasisMode_zero, Fin.val_succ,
        gaussianBasisMode_succ]] at h0
    have hterm : ∀ i : Fin n, v i.succ * gaussianInternalMode (i.1 + 1) (r * u) r =
        (∑ j ∈ Finset.range (n + 1), c i * gaussianPolyCoeff (i.1 + 1) j * u ^ (2 * j)) *
          Real.exp (-u ^ 2) := fun i ↦ by
      rw [gaussianInternalMode_eq_iteratedDeriv_expr (i.1 + 1) (r * u) hr.ne',
        mul_div_cancel_left₀ u hr.ne']
      have hsub : ∑ j ∈ Finset.range (i.1 + 1 + 1), gaussianPolyCoeff (i.1 + 1) j * u ^ (2 * j) =
          ∑ j ∈ Finset.range (n + 1), gaussianPolyCoeff (i.1 + 1) j * u ^ (2 * j) :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 ↦ by
          rw [Finset.mem_range] at hj1 hj2
          rw [gaussianPolyCoeff_eq_zero_of_lt (i.1 + 1) j (by omega), zero_mul]
      rw [hsub, Finset.mul_sum]; dsimp only [c]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hsum : ∑ i : Fin n, v i.succ * gaussianInternalMode (i.1 + 1) (r * u) r =
        P u * Real.exp (-u ^ 2) := by
      simp_rw [hterm, ← Finset.sum_mul]; rw [Finset.sum_comm]
      congr 1; simp only [P, b, Finset.sum_mul]
    rw [hsum, show -(r * u / R) ^ 2 = -((r / R) ^ 2) * u ^ 2 by ring] at h0; exact h0
  have hP0 : P 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rcases j with _ | j
    · simp [hb0]
    · simp [zero_pow (by omega : 2 * (j + 1) ≠ 0)]
  have hv0_hb : v 0 = 0 ∧ ∀ j ≤ n, b j = 0 := by
    have hP_tz : Tendsto P atTop (𝓝 0) → v 0 = 0 ∧ ∀ j ≤ n, b j = 0 := fun hPt ↦ by
      have hb := evenPoly_eq_zero_of_tendsto_zero n b hb0 hPt
      have h0 := hfu 0
      rw [show P 0 = 0 from Finset.sum_eq_zero fun j hj ↦ by
        rw [hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]] at h0
      exact ⟨by simpa using h0, hb⟩
    rcases lt_trichotomy r R with hlt | heq | hgt
    · have ha_pos : 0 < 1 - (r / R) ^ 2 := by
        have h1 : r / R < 1 := (div_lt_one hR).mpr hlt
        have h0 : 0 < r / R := div_pos hr hR; nlinarith
      have heq_mul : ∀ u : ℝ,
          v 0 = -P u * Real.exp (-(1 - (r / R) ^ 2) * u ^ 2) := fun u ↦ by
        have hm := congrArg (· * Real.exp ((r / R) ^ 2 * u ^ 2)) (hfu u)
        simp only [add_mul, zero_mul, mul_assoc, ← Real.exp_add] at hm
        rw [show -((r / R) ^ 2) * u ^ 2 + (r / R) ^ 2 * u ^ 2 = 0 by ring,
          Real.exp_zero, mul_one,
          show -u ^ 2 + (r / R) ^ 2 * u ^ 2 = -(1 - (r / R) ^ 2) * u ^ 2 by ring] at hm
        linarith
      have ht_rhs : Tendsto (fun u : ℝ ↦ -P u * Real.exp (-(1 - (r / R) ^ 2) * u ^ 2))
          atTop (𝓝 0) := by
        have hsum_fn : (fun u : ℝ ↦ -P u * Real.exp (-(1 - (r / R) ^ 2) * u ^ 2)) =
            fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
              -(b j * (u ^ (2 * j) * Real.exp (-(1 - (r / R) ^ 2) * u ^ 2))) :=
          funext fun u ↦ by
            simp only [P, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul, mul_assoc]
        rw [hsum_fn]
        simpa using tendsto_finsetSum (Finset.range (n + 1)) fun j _ ↦
          ((tendsto_pow_mul_exp_neg_atTop ha_pos (2 * j)).const_mul (b j)).neg
      have hv0 : v 0 = 0 :=
        tendsto_nhds_unique ((tendsto_const_nhds (x := v 0)).congr heq_mul) ht_rhs
      exact ⟨hv0, evenPoly_eq_zero_of_tendsto_zero n b hb0 ((tendsto_const_nhds (x := 0)).congr
        fun u ↦ by have hu := hfu u; rw [hv0, zero_mul, zero_add, mul_eq_zero] at hu
                   exact (hu.resolve_right (Real.exp_pos _).ne').symm)⟩
    · have hv0 : v 0 = 0 := by simpa [hP0] using hfu 0
      exact ⟨hv0, evenPoly_eq_zero_of_tendsto_zero n b hb0 ((tendsto_const_nhds (x := 0)).congr
        fun u ↦ by have hu := hfu u; rw [hv0, zero_mul, zero_add, mul_eq_zero] at hu
                   exact (hu.resolve_right (Real.exp_pos _).ne').symm)⟩
    · have ha_pos : 0 < (r / R) ^ 2 - 1 := by
        have h1 : 1 < r / R := (one_lt_div hR).mpr hgt; nlinarith
      have hP_eq : ∀ u : ℝ, P u = -v 0 * Real.exp (-((r / R) ^ 2 - 1) * u ^ 2) := fun u ↦ by
        have hm := congrArg (· * Real.exp (u ^ 2)) (hfu u)
        simp only [add_mul, zero_mul, mul_assoc, ← Real.exp_add] at hm
        rw [show -u ^ 2 + u ^ 2 = 0 by ring, Real.exp_zero, mul_one,
          show -((r / R) ^ 2) * u ^ 2 + u ^ 2 = -((r / R) ^ 2 - 1) * u ^ 2 by ring] at hm
        linarith
      have htP : Tendsto P atTop (𝓝 0) := by
        simpa using ((tendsto_pow_mul_exp_neg_atTop ha_pos 0).const_mul (-v 0)).congr fun u ↦ by
          simp [hP_eq u]
      exact hP_tz htP
  have hc_zero : ∀ d : ℕ, ∀ i : Fin n, n - d ≤ i.1 + 1 → c i = 0 := fun d ↦ by
    induction d with
    | zero =>
      intro i hi; have hin : i.1 + 1 = n := by omega
      have hbn : b n = 0 := hv0_hb.2 n le_rfl
      have hdiag : gaussianPolyCoeff (i.1 + 1) n = (2 : ℝ) ^ n := by
        rw [hin]; exact gaussianPolyCoeff_diag n
      have hbeq : b n = c i * (2 : ℝ) ^ n := by
        dsimp only [b]; rw [Finset.sum_eq_single i]
        · rw [hdiag]
        · intro l _ hne; have hlt : l.1 + 1 < n := by have := Fin.val_ne_of_ne hne; omega
          rw [gaussianPolyCoeff_eq_zero_of_lt (l.1 + 1) n hlt, mul_zero]
        · simp
      rw [hbeq] at hbn; exact (mul_eq_zero.mp hbn).resolve_right (pow_ne_zero n (by norm_num))
    | succ d ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with hEq | hLt
      · have hb_i := hv0_hb.2 (i.1 + 1) (by omega)
        have hbeq : b (i.1 + 1) = c i * (2 : ℝ) ^ (i.1 + 1) := by
          dsimp only [b]; rw [Finset.sum_eq_single i]
          · rw [gaussianPolyCoeff_diag]
          · intro l _ hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | _
            · rw [gaussianPolyCoeff_eq_zero_of_lt (l.1 + 1) (i.1 + 1) (by omega), mul_zero]
            · rw [ih l (by omega), zero_mul]
          · simp
        rw [hbeq] at hb_i
        exact (mul_eq_zero.mp hb_i).resolve_right (pow_ne_zero _ (by norm_num))
      · exact ih i (by omega)
  apply hv; ext k; refine Fin.cases hv0_hb.1 (fun i ↦ ?_) k
  have hci := hc_zero n i (by omega); dsimp only [c] at hci
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hci).resolve_right
    (pow_ne_zero _ (inv_ne_zero hr.ne')))).resolve_right
    (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- Rayleigh-quotient lower bound `4 (vᵀ M v) < vᵀ K v` for all nonzero mode vectors `v`, showing
all linearized normal frequencies lie strictly above the continuous mass threshold `ω = 2`. -/
theorem four_mul_gaussianMass_lt_gaussianStiffness (n : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    4 * (v ⬝ᵥ (gaussianMassMatrix n R r *ᵥ v)) <
      v ⬝ᵥ (gaussianStiffnessMatrix n R r *ᵥ v) := by
  let f : ℝ → ℝ := fun x ↦ ∑ k : Fin (n + 1), v k * gaussianBasisMode R r k.1 x
  have hdiff_k : ∀ k : Fin (n + 1),
      Differentiable ℝ (fun x : ℝ ↦ v k * gaussianBasisMode R r k.1 x) :=
    fun k ↦
      ((contDiff_gaussianBasisMode hr.ne' k.1 (n := 1)).differentiable one_ne_zero).const_mul (v k)
  have hdiff_f : Differentiable ℝ f := fun x ↦
    DifferentiableAt.fun_sum fun k _ ↦ hdiff_k k x
  have hderiv_f : ∀ x : ℝ, deriv f x =
      ∑ k : Fin (n + 1), v k * deriv (gaussianBasisMode R r k.1) x := fun x ↦ by
    dsimp only [f]
    rw [deriv_fun_sum fun k _ ↦ hdiff_k k x]
    exact Finset.sum_congr rfl fun k _ ↦
      deriv_const_mul (v k) ((contDiff_gaussianBasisMode hr.ne' k.1 (n := 1)).differentiable
        one_ne_zero x)
  have hint_kl : ∀ k l : Fin (n + 1), Integrable (fun x : ℝ ↦
      (v k * v l) * (deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x)) :=
    fun k l ↦ (integrable_deriv_gaussianBasisMode_mul hR.ne' hr.ne' k.1 l.1).const_mul _
  have hdf_sq : ∀ x : ℝ, deriv f x ^ 2 = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      (v k * v l) * (deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x) :=
    fun x ↦ by
      simp only [hderiv_f x, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_k : ∀ k : Fin (n + 1), Integrable (fun x : ℝ ↦ ∑ l : Fin (n + 1),
      (v k * v l) * (deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x)) :=
    fun k ↦ integrable_finset_sum_fun Finset.univ fun l _ ↦ hint_kl k l
  have hint_df_sq : Integrable (fun x : ℝ ↦ deriv f x ^ 2) := by
    rw [funext hdf_sq]; exact integrable_finset_sum_fun Finset.univ fun k _ ↦ hint_k k
  have hgrad_eq : ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), v k * (v l *
        ∫ x : ℝ,
          1 / 2 * deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x) =
      1 / 2 * ∫ x : ℝ, deriv f x ^ 2 := by
    rw [funext hdf_sq, integral_finset_sum_fun Finset.univ fun k _ ↦ hint_k k]
    simp_rw [integral_finset_sum_fun Finset.univ fun l _ ↦ hint_kl _ l]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, show (fun x : ℝ ↦ 1 / 2 * deriv (gaussianBasisMode R r k.1) x *
        deriv (gaussianBasisMode R r l.1) x) = fun x : ℝ ↦ 1 / 2 *
        (deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x) from
      funext fun x ↦ by ring, integral_const_mul]
    ring
  have hK_split : v ⬝ᵥ (gaussianStiffnessMatrix n R r *ᵥ v) =
      (1 / 2 * ∫ x : ℝ, deriv f x ^ 2) + 4 * (v ⬝ᵥ (gaussianMassMatrix n R r *ᵥ v)) := by
    have hentry : ∀ k l : Fin (n + 1), gaussianStiffnessMatrix n R r k l =
        (∫ x : ℝ,
          1 / 2 * deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x) +
        4 * gaussianMassMatrix n R r k l := fun k l ↦ by
      rw [gaussianStiffnessMatrix_apply, gaussianMassMatrix_apply]
      have h1 : Integrable (fun x : ℝ ↦
          1 / 2 * deriv (gaussianBasisMode R r k.1) x * deriv (gaussianBasisMode R r l.1) x) := by
        simpa only [mul_assoc] using
          (integrable_deriv_gaussianBasisMode_mul hR.ne' hr.ne' k.1 l.1).const_mul (1 / 2)
      have h2 : Integrable (fun x : ℝ ↦
          2 * gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x) := by
        simpa only [mul_assoc] using
          (integrable_gaussianBasisMode_mul hR.ne' hr.ne' k.1 l.1).const_mul 2
      rw [integral_add h1 h2]
      congr 1
      rw [show (fun x : ℝ ↦ 2 * gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x) =
          fun x : ℝ ↦ 4 * (1 / 2 * (gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x)) from
        funext fun x ↦ by ring, integral_const_mul, integral_const_mul]
    simp only [dotProduct, Matrix.mulVec, hentry]
    rw [show (∑ x : Fin (n + 1), v x * ∑ i : Fin (n + 1),
        ((∫ x_1 : ℝ, 1 / 2 * deriv (gaussianBasisMode R r x.1) x_1 *
          deriv (gaussianBasisMode R r i.1) x_1) + 4 * gaussianMassMatrix n R r x i) * v i) =
        (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), v k * (v l *
          ∫ x_1 : ℝ, 1 / 2 * deriv (gaussianBasisMode R r k.1) x_1 *
            deriv (gaussianBasisMode R r l.1) x_1)) +
        4 * ∑ k : Fin (n + 1), v k * ∑ l : Fin (n + 1), gaussianMassMatrix n R r k l * v l by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring]
    rw [hgrad_eq]
  have hnonneg : 0 ≤ 1 / 2 * ∫ x : ℝ, deriv f x ^ 2 :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hne : 1 / 2 * ∫ x : ℝ, deriv f x ^ 2 ≠ 0 := by
    intro hz
    have hint0 : ∫ x : ℝ, deriv f x ^ 2 = 0 := by linarith
    have hc_df : Continuous (deriv f) := by
      rw [show deriv f = fun x : ℝ ↦
            ∑ k : Fin (n + 1), v k * deriv (gaussianBasisMode R r k.1) x from
          funext hderiv_f]
      exact continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ((contDiff_gaussianBasisMode hr.ne' k.1 (n := 1)).continuous_deriv_one)
    have hae : (fun x : ℝ ↦ deriv f x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg (deriv f x))
        hint_df_sq).mp hint0
    have hdf0 : ∀ x : ℝ, deriv f x = 0 := fun x ↦
      sq_eq_zero_iff.mp (congrFun (((hc_df.pow 2).ae_eq_iff_eq volume continuous_zero).mp hae) x)
    have hf_const : ∀ x y : ℝ, f x = f y := is_const_of_deriv_eq_zero hdiff_f hdf0
    have hlim_k : ∀ k : Fin (n + 1), Tendsto (gaussianBasisMode R r k.1) atTop (𝓝 0) := fun k ↦ by
      obtain ⟨C, b, _, hb, hbd⟩ := gaussianBasisMode_decay hR.ne' hr.ne' k.1
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (g := fun x : ℝ ↦ C * Real.exp (-b * x ^ 2))
        (fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)
        (by simpa using (tendsto_pow_mul_exp_neg_atTop hb 0).const_mul C))
    have hlim_f : Tendsto f atTop (𝓝 0) := by
      simpa [f] using tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1)))
        (a := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
          simpa using (hlim_k k).const_mul (v k)
    have hf_zero : ∀ x : ℝ, f x = 0 := fun x ↦
      tendsto_nhds_unique ((tendsto_const_nhds (x := f x)).congr (fun y ↦ hf_const x y)) hlim_f
    have hM_pos : 0 < v ⬝ᵥ (gaussianMassMatrix n R r *ᵥ v) := by
      simpa using (posDef_gaussianMassMatrix n hR hr).dotProduct_mulVec_pos hv
    have hM_zero : v ⬝ᵥ (gaussianMassMatrix n R r *ᵥ v) = 0 := by
      simp only [dotProduct, Matrix.mulVec, gaussianMassMatrix_apply]
      have hswap : ∑ k : Fin (n + 1), v k * ∑ l : Fin (n + 1),
          (1 / 2 * ∫ x : ℝ, gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x) * v l =
          1 / 2 * ∫ x : ℝ, f x ^ 2 := by
        have hm_kl : ∀ k l : Fin (n + 1), Integrable (fun x : ℝ ↦
            (v k * v l) * (gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x)) :=
          fun k l ↦ (integrable_gaussianBasisMode_mul hR.ne' hr.ne' k.1 l.1).const_mul _
        have hm_k : ∀ k : Fin (n + 1), Integrable (fun x : ℝ ↦ ∑ l : Fin (n + 1),
            (v k * v l) * (gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x)) :=
          fun k ↦ integrable_finset_sum_fun Finset.univ fun l _ ↦ hm_kl k l
        have hfsq : (fun x : ℝ ↦ f x ^ 2) = fun x : ℝ ↦ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            (v k * v l) * (gaussianBasisMode R r k.1 x * gaussianBasisMode R r l.1 x) :=
          funext fun x ↦ by
            simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hfsq, integral_finset_sum_fun Finset.univ fun k _ ↦ hm_k k]
        simp_rw [integral_finset_sum_fun Finset.univ fun l _ ↦ hm_kl _ l]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul]; ring
      rw [hswap]
      simp [hf_zero]
    linarith
  have hpos : 0 < 1 / 2 * ∫ x : ℝ, deriv f x ^ 2 := lt_of_le_of_ne hnonneg hne.symm
  rw [hK_split]; linarith

/-- Physical positive definiteness of `gaussianStiffnessMatrix n R r` for all `R > 0`, `r > 0`. -/
theorem posDef_gaussianStiffnessMatrix (n : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (gaussianStiffnessMatrix n R r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isSymm_gaussianStiffnessMatrix n hR.ne' hr.ne') fun v hv ↦ ?_
  have hM : 0 < v ⬝ᵥ (gaussianMassMatrix n R r *ᵥ v) := by
    simpa using (posDef_gaussianMassMatrix n hR hr).dotProduct_mulVec_pos hv
  have hK := four_mul_gaussianMass_lt_gaussianStiffness n hR hr hv
  simp only [star_trivial]; linarith

end Papers.arxiv_2305_00497
