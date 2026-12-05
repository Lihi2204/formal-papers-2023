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

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# The One-Dimensional Dunkl Kernel: Series, Normalization, and `₀F₁` Expansion

Formalization of the Dunkl number, Dunkl factorial, normalization constant (`\eqref{Dunkln}`–
`\eqref{Cnu}`), entire series `E_ν(z)`, `₀F₁` expansion (`\eqref{E_v}`), and shift recurrence from
Section 2.1 of Georg Junker, *"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"*
(`arXiv:2312.12895v1`), under standard Lean axioms.

## Main declarations

* `dunklNum`, `dunklNumReal`, `dunklFactorial`, `dunklFactorialReal`: Dunkl numbers and factorials,
  with Pochhammer formulas `dunklFactorial_two_mul` and `dunklFactorial_two_mul_add_one`.
* `dunklNormConst`, `dunklNormConst_eq_legendre`: normalization constant `c_ν` and Legendre
  duplication formula.
* `dunklKernel`, `dunklKernel_eq_regularizedHGFun`, `analyticOnNhd_dunklKernel`,
  `differentiable_dunklKernel`, `dunklKernel_shift`: entire Dunkl kernel `E_ν`, even/odd `₀F₁`
  splitting, analyticity, and parameter-shift identity.
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped Nat Real Topology

namespace Papers.arxiv_2312_12895

/-! ### 1. Dunkl Number, Dunkl Factorial, and Normalization Constant -/

/-- Dunkl-deformed natural number `[n]_ν := n + ν * (1 - (-1)^n)` (`\eqref{Dunkln}`). -/
def dunklNum (ν : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) + ν * (1 - (-1 : ℂ) ^ n)

/-- Unfolding identity for `dunklNum`. -/
theorem dunklNum_def (ν : ℂ) (n : ℕ) :
    dunklNum ν n = (n : ℂ) + ν * (1 - (-1 : ℂ) ^ n) := by rfl

@[simp, grind =]
theorem dunklNum_zero (ν : ℂ) : dunklNum ν 0 = 0 := by simp [dunklNum_def]

@[simp, grind =]
theorem dunklNum_two_mul (ν : ℂ) (m : ℕ) : dunklNum ν (2 * m) = 2 * (m : ℂ) := by
  simp [dunklNum_def, pow_mul]

@[simp, grind =]
theorem dunklNum_two_mul_add_one (ν : ℂ) (m : ℕ) :
    dunklNum ν (2 * m + 1) = 2 * (m : ℂ) + 1 + 2 * ν := by
  rw [dunklNum_def, pow_add, pow_mul]; push_cast; ring

@[simp, grind =]
theorem dunklNum_zero_order (n : ℕ) : dunklNum 0 n = (n : ℂ) := by simp [dunklNum_def]

theorem dunklNum_conj (ν : ℂ) (n : ℕ) :
    starRingEnd ℂ (dunklNum ν n) = dunklNum (starRingEnd ℂ ν) n := by simp [dunklNum_def]

/-- Real Dunkl-deformed natural number `[n]_ν := n + ν * (1 - (-1)^n)`. -/
def dunklNumReal (ν : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) + ν * (1 - (-1 : ℝ) ^ n)

theorem dunklNumReal_def (ν : ℝ) (n : ℕ) :
    dunklNumReal ν n = (n : ℝ) + ν * (1 - (-1 : ℝ) ^ n) := by rfl

@[simp, grind =]
theorem ofReal_dunklNumReal (ν : ℝ) (n : ℕ) :
    (dunklNumReal ν n : ℂ) = dunklNum (ν : ℂ) n := by simp [dunklNumReal_def, dunklNum_def]

@[simp, grind =]
theorem dunklNumReal_two_mul (ν : ℝ) (m : ℕ) : dunklNumReal ν (2 * m) = 2 * (m : ℝ) := by
  simp [dunklNumReal_def, pow_mul]

@[simp, grind =]
theorem dunklNumReal_two_mul_add_one (ν : ℝ) (m : ℕ) :
    dunklNumReal ν (2 * m + 1) = 2 * (m : ℝ) + 1 + 2 * ν := by
  rw [dunklNumReal_def, pow_add, pow_mul]; push_cast; ring

theorem dunklNumReal_pos {ν : ℝ} (hν : -1 / 2 < ν) {n : ℕ} (hn : 0 < n) :
    0 < dunklNumReal ν n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [dunklNumReal_two_mul]; have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); positivity
  · rw [dunklNumReal_two_mul_add_one]; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem dunklNum_re_pos {ν : ℂ} (hν : -1 / 2 < ν.re) {n : ℕ} (hn : 0 < n) :
    0 < (dunklNum ν n).re := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [dunklNum_two_mul]
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    positivity
  · rw [dunklNum_two_mul_add_one]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, Complex.one_re, mul_zero, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) m]

theorem dunklNum_ne_zero {ν : ℂ} (hν : -1 / 2 < ν.re) {n : ℕ} (hn : 0 < n) :
    dunklNum ν n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.zero_re] at hre
  exact (dunklNum_re_pos hν hn).ne' hre

/-- Dunkl factorial `[n]_ν!`, defined recursively by `[0]_ν! = 1` and
`[n + 1]_ν! = [n + 1]_ν * [n]_ν!` (`\eqref{Dunkln!}`). -/
def dunklFactorial (ν : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => dunklNum ν (n + 1) * dunklFactorial ν n

@[simp, grind =]
theorem dunklFactorial_zero (ν : ℂ) : dunklFactorial ν 0 = 1 := by rfl

@[simp, grind =]
theorem dunklFactorial_succ (ν : ℂ) (n : ℕ) :
    dunklFactorial ν (n + 1) = dunklNum ν (n + 1) * dunklFactorial ν n := by rfl

theorem dunklFactorial_def (ν : ℂ) (n : ℕ) :
    dunklFactorial ν n = ∏ k ∈ range n, dunklNum ν (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [dunklFactorial_succ, ih, prod_range_succ, mul_comm]

@[simp, grind =]
theorem dunklFactorial_zero_order (n : ℕ) : dunklFactorial 0 n = (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dunklFactorial_succ, dunklNum_zero_order, ih, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]

theorem dunklFactorial_conj (ν : ℂ) (n : ℕ) :
    starRingEnd ℂ (dunklFactorial ν n) = dunklFactorial (starRingEnd ℂ ν) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [dunklFactorial_succ, dunklNum_conj, ih]

/-- Real Dunkl factorial `[n]_ν!`. -/
def dunklFactorialReal (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => dunklNumReal ν (n + 1) * dunklFactorialReal ν n

@[simp, grind =]
theorem dunklFactorialReal_zero (ν : ℝ) : dunklFactorialReal ν 0 = 1 := by rfl

@[simp, grind =]
theorem dunklFactorialReal_succ (ν : ℝ) (n : ℕ) :
    dunklFactorialReal ν (n + 1) = dunklNumReal ν (n + 1) * dunklFactorialReal ν n := by rfl

@[simp, grind =]
theorem ofReal_dunklFactorialReal (ν : ℝ) (n : ℕ) :
    (dunklFactorialReal ν n : ℂ) = dunklFactorial (ν : ℂ) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [dunklFactorialReal_succ, dunklFactorial_succ, ih]

theorem dunklFactorialReal_pos {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    0 < dunklFactorialReal ν n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dunklFactorialReal_succ]
    exact mul_pos (dunklNumReal_pos hν (Nat.succ_pos n)) ih

theorem dunklFactorial_ne_zero {ν : ℂ} (hν : -1 / 2 < ν.re) (n : ℕ) :
    dunklFactorial ν n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dunklFactorial_succ]
    exact mul_ne_zero (dunklNum_ne_zero hν (Nat.succ_pos n)) ih

/-- Even Dunkl factorial Pochhammer formula (`\eqref{Dunkln!2}`):
`[2m]_ν! = 2 ^ (2m) * m! * (ν + 1/2)_m`. -/
theorem dunklFactorial_two_mul (ν : ℂ) (m : ℕ) :
    dunklFactorial ν (2 * m) =
      2 ^ (2 * m) * (m ! : ℂ) * (ascPochhammer ℂ m).eval (ν + 1 / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, dunklFactorial_succ, dunklFactorial_succ, ih,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, dunklNum_two_mul, dunklNum_two_mul_add_one,
      ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast; ring

/-- Odd Dunkl factorial Pochhammer formula (`\eqref{Dunkln!2}`):
`[2m + 1]_ν! = 2 ^ (2m + 1) * m! * (ν + 1/2) * (ν + 3/2)_m`. -/
theorem dunklFactorial_two_mul_add_one (ν : ℂ) (m : ℕ) :
    dunklFactorial ν (2 * m + 1) =
      2 ^ (2 * m + 1) * (m ! : ℂ) * (ν + 1 / 2) * (ascPochhammer ℂ m).eval (ν + 3 / 2) := by
  have hpoch : (ν + 1 / 2) * (ascPochhammer ℂ m).eval (ν + 3 / 2) =
      (ascPochhammer ℂ m).eval (ν + 1 / 2) * (ν + 1 / 2 + m) := by
    have hs := congrArg (Polynomial.eval (ν + 1 / 2)) (ascPochhammer_succ_left ℂ m)
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, show ν + 1 / 2 + 1 = ν + 3 / 2 by ring] at hs
    rw [← hs, ascPochhammer_succ_eval]
  rw [dunklFactorial_succ, dunklFactorial_two_mul, dunklNum_two_mul_add_one,
    show 2 * (m : ℂ) + 1 + 2 * ν = 2 * (ν + 1 / 2 + m) by ring]
  linear_combination -(2 ^ (2 * m + 1) * (m ! : ℂ) * hpoch)

/-- Dunkl normalization constant `c_ν := 2 ^ (ν + 1/2) * Γ(ν + 1/2)` (`\eqref{Cnu}`). -/
def dunklNormConst (ν : ℝ) : ℝ :=
  (2 : ℝ) ^ (ν + 1 / 2) * Real.Gamma (ν + 1 / 2)

theorem dunklNormConst_def (ν : ℝ) :
    dunklNormConst ν = (2 : ℝ) ^ (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by rfl

theorem dunklNormConst_pos {ν : ℝ} (hν : -1 / 2 < ν) : 0 < dunklNormConst ν := by
  rw [dunklNormConst_def]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith))

@[simp, grind =]
theorem dunklNormConst_zero : dunklNormConst 0 = √(2 * Real.pi) := by
  rw [dunklNormConst_def, zero_add, ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq,
    ← Real.sqrt_mul two_pos.le]

theorem dunklNormConst_add_one {ν : ℝ} (hν : ν ≠ -1 / 2) :
    dunklNormConst (ν + 1) = (2 * ν + 1) * dunklNormConst ν := by
  have hne : ν + 1 / 2 ≠ 0 := fun h ↦ hν (by linarith)
  rw [dunklNormConst_def, dunklNormConst_def,
    show ν + 1 + 1 / 2 = (ν + 1 / 2) + 1 by ring,
    Real.rpow_add_one two_pos.ne', Real.Gamma_add_one hne]
  ring

/-- Legendre duplication form of `c_ν` (`\eqref{Cnu}`):
`c_ν = √(2π) * Γ(2ν + 1) / (2^ν * Γ(ν + 1))` for `ν > -1/2`. -/
theorem dunklNormConst_eq_legendre {ν : ℝ} (hν : -1 / 2 < ν) :
    dunklNormConst ν =
      √(2 * Real.pi) * Real.Gamma (2 * ν + 1) / ((2 : ℝ) ^ ν * Real.Gamma (ν + 1)) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (ν + 1 / 2)
  rw [show ν + 1 / 2 + 1 / 2 = ν + 1 by ring, show 2 * (ν + 1 / 2) = 2 * ν + 1 by ring,
    show 1 - (2 * ν + 1) = -2 * ν by ring] at hdup
  have hsqrtpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2pow : (2 : ℝ) ^ (-2 * ν) * (2 : ℝ) ^ (2 * ν) = 1 := by
    rw [← Real.rpow_add two_pos, show -2 * ν + 2 * ν = 0 by ring, Real.rpow_zero]
  have hpow : (2 : ℝ) ^ (2 * ν) = (2 : ℝ) ^ ν * (2 : ℝ) ^ ν := by
    rw [← Real.rpow_add two_pos, show ν + ν = 2 * ν by ring]
  have hhalf : (2 : ℝ) ^ (ν + 1 / 2) = √2 * (2 : ℝ) ^ ν := by
    rw [Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]; ring
  have hG2 : Real.Gamma (2 * ν + 1) =
      Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1) * (2 : ℝ) ^ (2 * ν) / √Real.pi := by
    have h1 : Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1) * (2 : ℝ) ^ (2 * ν) =
        Real.Gamma (2 * ν + 1) * ((2 : ℝ) ^ (-2 * ν) * (2 : ℝ) ^ (2 * ν)) * √Real.pi := by
      rw [hdup]; ring
    rw [h2pow, mul_one] at h1
    exact (eq_div_iff hsqrtpi).mpr h1.symm
  rw [dunklNormConst_def, hG2, hpow, hhalf, Real.sqrt_mul two_pos.le]
  field_simp [hsqrtpi, hG, (Real.rpow_pos_of_pos two_pos ν).ne']

/-! ### 2. The Dunkl Kernel: Series, Symmetries, Analyticity, and `₀F₁` Expansion -/

/-- The one-dimensional Dunkl kernel `E_ν(z) := ∑' n, z^n / [n]_ν!` (`\eqref{E_v}`). -/
def dunklKernel (ν : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / dunklFactorial (ν : ℂ) n

theorem dunklKernel_def (ν : ℝ) (z : ℂ) :
    dunklKernel ν z = ∑' n : ℕ, z ^ n / dunklFactorial (ν : ℂ) n := by rfl

@[simp, grind =]
theorem dunklKernel_zero (ν : ℝ) : dunklKernel ν 0 = 1 := by
  rw [dunklKernel_def, tsum_eq_single 0] <;> simp_all

@[simp, grind =]
theorem dunklKernel_zero_order (z : ℂ) : dunklKernel 0 z = Complex.exp z := by
  rw [dunklKernel_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  exact tsum_congr fun n ↦ by simp [smul_eq_mul]; ring

private lemma delta_mul_factorial_le_dunklFactorialReal {ν : ℝ} (hν : -1 / 2 < ν) (n : ℕ) :
    (min 1 (2 * ν + 1)) ^ n * (n ! : ℝ) ≤ dunklFactorialReal ν n := by
  set δ : ℝ := min 1 (2 * ν + 1)
  have hδpos : 0 < δ := lt_min zero_lt_one (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : δ * ((n : ℝ) + 1) ≤ dunklNumReal ν (n + 1) := by
      rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩
      · have hm' : (n : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hm
        rw [hm, dunklNumReal_two_mul, ← hm']
        exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
      · have hm' : (n : ℝ) + 1 = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        rw [hm, dunklNumReal_two_mul_add_one, hm']
        have h1 : δ * (2 * (m : ℝ)) ≤ 2 * (m : ℝ) :=
          mul_le_of_le_one_left (by positivity) (min_le_left _ _)
        linarith [min_le_right 1 (2 * ν + 1)]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, dunklFactorialReal_succ]
    calc δ ^ n * δ * (((n : ℝ) + 1) * (n ! : ℝ))
        = (δ * ((n : ℝ) + 1)) * (δ ^ n * (n ! : ℝ)) := by ring
      _ ≤ dunklNumReal ν (n + 1) * dunklFactorialReal ν n :=
          mul_le_mul hstep ih (by positivity) (dunklNumReal_pos hν (Nat.succ_pos n)).le

theorem summable_norm_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n / dunklFactorial (ν : ℂ) n‖ := by
  set δ : ℝ := min 1 (2 * ν + 1)
  have hδpos : 0 < δ := lt_min zero_lt_one (by linarith)
  refine ((Real.summable_pow_div_factorial (‖z‖ / δ)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  have hlow : 0 < δ ^ n * (n ! : ℝ) := mul_pos (pow_pos hδpos n) (Nat.cast_pos.mpr n.factorial_pos)
  rw [norm_div, norm_pow, ← ofReal_dunklFactorialReal, Complex.norm_real,
    Real.norm_of_nonneg (dunklFactorialReal_pos hν n).le, div_pow, div_div]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n) hlow
    (delta_mul_factorial_le_dunklFactorialReal hν n)

theorem hasSum_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / dunklFactorial (ν : ℂ) n) (dunklKernel ν z) :=
  (summable_norm_dunklKernel hν z).of_norm.hasSum

theorem summable_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    Summable fun n : ℕ ↦ z ^ n / dunklFactorial (ν : ℂ) n :=
  (hasSum_dunklKernel hν z).summable

theorem dunklKernel_conj {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    starRingEnd ℂ (dunklKernel ν z) = dunklKernel ν (starRingEnd ℂ z) := by
  refine ((hasSum_dunklKernel hν z).map (starRingEnd ℂ) Complex.continuous_conj).unique ?_
  exact (hasSum_dunklKernel hν (starRingEnd ℂ z)).congr_fun fun n ↦ by
    simp [← ofReal_dunklFactorialReal]

@[simp, grind =]
theorem dunklKernel_ofReal_im {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    (dunklKernel ν (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, dunklKernel_conj hν, Complex.conj_ofReal]

theorem dunklKernel_neg_I_mul_ofReal {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) :
    dunklKernel ν (-Complex.I * (x : ℂ)) =
      starRingEnd ℂ (dunklKernel ν (Complex.I * (x : ℂ))) := by
  rw [dunklKernel_conj hν, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma tsum_even_add_odd_of_summable {f : ℕ → ℂ} (hf : Summable f) :
    (∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1) = ∑' n : ℕ, f n := by
  have hev : Summable fun m : ℕ ↦ f (2 * m) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hod : Summable fun m : ℕ ↦ f (2 * m + 1) := hf.comp_injective fun a b h ↦ by omega
  have hsum (N : ℕ) : ∑ n ∈ range (2 * N), f n =
      (∑ m ∈ range N, f (2 * m)) + ∑ m ∈ range N, f (2 * m + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]; ring
  have h1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (2 * N), f n) atTop (𝓝 (∑' n : ℕ, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have h2 : Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, f (2 * m)) + ∑ m ∈ range N, f (2 * m + 1))
      atTop (𝓝 ((∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1))) :=
    hev.hasSum.tendsto_sum_nat.add hod.hasSum.tendsto_sum_nat
  simp_rw [← hsum] at h2
  exact tendsto_nhds_unique h2 h1

/-- Even/odd `₀F₁` representation of the Dunkl kernel (`\eqref{E_v}`). -/
theorem dunklKernel_eq_regularizedHGFun {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    dunklKernel ν z =
      Complex.Gamma ((ν : ℂ) + 1 / 2) *
          Complex.regularizedHGFun 0 {(ν : ℂ) + 1 / 2} (z ^ 2 / 4) +
        z / (2 * (ν : ℂ) + 1) * Complex.Gamma ((ν : ℂ) + 3 / 2) *
          Complex.regularizedHGFun 0 {(ν : ℂ) + 3 / 2} (z ^ 2 / 4) := by
  set a₁ : ℂ := (ν : ℂ) + 1 / 2
  set a₃ : ℂ := (ν : ℂ) + 3 / 2
  have hν1 : ∀ m : ℕ, a₁ + m ≠ 0 := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [a₁, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num]
  have hν3 : ∀ m : ℕ, a₃ + m ≠ 0 := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [a₃, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num]
  have hG1 : Complex.Gamma a₁ ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hν1 k (by linear_combination hk)
  have hG3 : Complex.Gamma a₃ ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hν3 k (by linear_combination hk)
  have h2ν : (2 * (ν : ℂ) + 1) ≠ 0 := fun h ↦ by
    apply hν1 0; simp only [a₁, Nat.cast_zero, add_zero]; linear_combination h / 2
  have hG1_add (m : ℕ) :
      Complex.Gamma (a₁ + m) = (ascPochhammer ℂ m).eval a₁ * Complex.Gamma a₁ :=
    (div_eq_iff hG1).mp (Complex.Gamma_add_nat_div_Gamma_eq _ fun k hk ↦
      hν1 k (by linear_combination hk))
  have hG3_add (m : ℕ) :
      Complex.Gamma (a₃ + m) = (ascPochhammer ℂ m).eval a₃ * Complex.Gamma a₃ :=
    (div_eq_iff hG3).mp (Complex.Gamma_add_nat_div_Gamma_eq _ fun k hk ↦
      hν3 k (by linear_combination hk))
  have hev : HasSum (fun m : ℕ ↦ z ^ (2 * m) / dunklFactorial (ν : ℂ) (2 * m))
      (Complex.Gamma a₁ * Complex.regularizedHGFun 0 {a₁} (z ^ 2 / 4)) := by
    refine ((Complex.hasSum_regularizedHGFun (a := 0) (b := {a₁}) (by simp)
      (z ^ 2 / 4)).mul_left (Complex.Gamma a₁)).congr_fun fun m ↦ ?_
    rw [← mul_assoc, Complex.regularizedHGFunCoeff_zero_singleton, hG1_add,
      dunklFactorial_two_mul, show (ν : ℂ) + 1 / 2 = a₁ by rfl, div_pow, pow_mul,
      show (4 : ℂ) ^ m = 2 ^ (2 * m) by rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]]
    have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hp : (ascPochhammer ℂ m).eval a₁ ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩; exact hν1 k (by linear_combination hk)
    field_simp [hG1, hm, hp]
  have hod : HasSum (fun m : ℕ ↦ z ^ (2 * m + 1) / dunklFactorial (ν : ℂ) (2 * m + 1))
      (z / (2 * (ν : ℂ) + 1) * Complex.Gamma a₃ * Complex.regularizedHGFun 0 {a₃} (z ^ 2 / 4)) := by
    refine ((Complex.hasSum_regularizedHGFun (a := 0) (b := {a₃}) (by simp)
      (z ^ 2 / 4)).mul_left (z / (2 * (ν : ℂ) + 1) * Complex.Gamma a₃)).congr_fun fun m ↦ ?_
    rw [← mul_assoc, Complex.regularizedHGFunCoeff_zero_singleton, hG3_add,
      dunklFactorial_two_mul_add_one, show (ν : ℂ) + 1 / 2 = a₁ by rfl,
      show (ν : ℂ) + 3 / 2 = a₃ by rfl, pow_add, pow_one, div_pow, pow_mul,
      show (4 : ℂ) ^ m = 2 ^ (2 * m) by rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul],
      show (2 : ℂ) ^ (2 * m + 1) = 2 ^ (2 * m) * 2 by rw [pow_succ]]
    have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hp : (ascPochhammer ℂ m).eval a₃ ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩; exact hν3 k (by linear_combination hk)
    have h2a₁ : 2 * a₁ = 2 * (ν : ℂ) + 1 := by simp only [a₁]; ring
    rw [show 2 ^ (2 * m) * 2 * (m ! : ℂ) * a₁ = 2 ^ (2 * m) * (m ! : ℂ) * (2 * a₁) by ring, h2a₁]
    field_simp [hG3, hm, hp, h2ν]
  rw [dunklKernel_def, ← tsum_even_add_odd_of_summable (summable_dunklKernel hν z),
    hev.tsum_eq, hod.tsum_eq]

theorem analyticOnNhd_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) :
    AnalyticOnNhd ℂ (dunklKernel ν) Set.univ := by
  have heq : dunklKernel ν = fun z : ℂ ↦
      Complex.Gamma ((ν : ℂ) + 1 / 2) *
          Complex.regularizedHGFun 0 {(ν : ℂ) + 1 / 2} (z ^ 2 / 4) +
        z / (2 * (ν : ℂ) + 1) * Complex.Gamma ((ν : ℂ) + 3 / 2) *
          Complex.regularizedHGFun 0 {(ν : ℂ) + 3 / 2} (z ^ 2 / 4) :=
    funext (dunklKernel_eq_regularizedHGFun hν)
  rw [heq]
  have h01 := Complex.analyticOnNhd_regularizedHGFun_of_card_le (a := (0 : Multiset ℂ))
    (b := {(ν : ℂ) + 1 / 2}) (by simp)
  have h03 := Complex.analyticOnNhd_regularizedHGFun_of_card_le (a := (0 : Multiset ℂ))
    (b := {(ν : ℂ) + 3 / 2}) (by simp)
  intro z _
  have hsq : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2 / 4) z := by fun_prop
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ w / (2 * (ν : ℂ) + 1) * Complex.Gamma ((ν : ℂ) + 3 / 2))
      z := by fun_prop
  have t1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma ((ν : ℂ) + 1 / 2) *
      Complex.regularizedHGFun 0 {(ν : ℂ) + 1 / 2} (w ^ 2 / 4)) z :=
    analyticAt_const.mul (AnalyticAt.comp (f := fun w : ℂ ↦ w ^ 2 / 4)
      (h01 (z ^ 2 / 4) (Set.mem_univ _)) hsq)
  have t2 : AnalyticAt ℂ (fun w : ℂ ↦ w / (2 * (ν : ℂ) + 1) * Complex.Gamma ((ν : ℂ) + 3 / 2) *
      Complex.regularizedHGFun 0 {(ν : ℂ) + 3 / 2} (w ^ 2 / 4)) z :=
    hlin.mul (AnalyticAt.comp (f := fun w : ℂ ↦ w ^ 2 / 4)
      (h03 (z ^ 2 / 4) (Set.mem_univ _)) hsq)
  exact t1.add t2

theorem differentiable_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) :
    Differentiable ℂ (dunklKernel ν) :=
  fun z ↦ (analyticOnNhd_dunklKernel hν z (Set.mem_univ z)).differentiableAt

/-- Parameter-shift recurrence for the Dunkl kernel (`ν > -1/2`):
`E_ν(z) = (E_{ν + 1}(z) + E_{ν + 1}(-z)) / 2 + z / (2ν + 1) * E_{ν + 1}(z)`. -/
theorem dunklKernel_shift {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    dunklKernel ν z =
      (dunklKernel (ν + 1) z + dunklKernel (ν + 1) (-z)) / 2 +
        z / (2 * (ν : ℂ) + 1) * dunklKernel (ν + 1) z := by
  have hν1 : -1 / 2 < ν + 1 := by linarith
  set a₁ : ℂ := (ν : ℂ) + 1 / 2
  set a₃ : ℂ := (ν : ℂ) + 3 / 2
  set a₅ : ℂ := (ν : ℂ) + 5 / 2
  have h2ν : (2 * (ν : ℂ) + 1) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re, Complex.zero_re]
      at hre
    linarith
  have h12 : a₁ ≠ 0 := fun h ↦ h2ν (by simp only [a₁] at h; linear_combination 2 * h)
  have h32 : a₃ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [a₃, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num]
  have hG3 : Complex.Gamma a₃ = a₁ * Complex.Gamma a₁ := by
    rw [show a₃ = a₁ + 1 by simp only [a₁, a₃]; ring]; exact Complex.Gamma_add_one a₁ h12
  have hG5 : Complex.Gamma a₅ = a₃ * Complex.Gamma a₃ := by
    rw [show a₅ = a₃ + 1 by simp only [a₃, a₅]; ring]; exact Complex.Gamma_add_one a₃ h32
  have hrec := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul a₁ (z ^ 2 / 4)
  rw [show a₁ + 1 = a₃ by simp only [a₁, a₃]; ring,
    show a₁ + 2 = a₅ by simp only [a₁, a₅]; ring] at hrec
  rw [dunklKernel_eq_regularizedHGFun hν, dunklKernel_eq_regularizedHGFun hν1 z,
    dunklKernel_eq_regularizedHGFun hν1 (-z), show (-z) ^ 2 / 4 = z ^ 2 / 4 by ring,
    show (((ν + 1 : ℝ) : ℂ) + 1 / 2) = a₃ by simp only [a₃]; push_cast; ring,
    show (((ν + 1 : ℝ) : ℂ) + 3 / 2) = a₅ by simp only [a₅]; push_cast; ring,
    show 2 * ((ν + 1 : ℝ) : ℂ) + 1 = 2 * ((ν : ℂ) + 1) + 1 by push_cast; ring,
    show (ν : ℂ) + 1 / 2 = a₁ by rfl, show (ν : ℂ) + 3 / 2 = a₃ by rfl,
    hrec, hG5, hG3]
  have h2a₁ : 2 * a₁ = 2 * (ν : ℂ) + 1 := by simp only [a₁]; ring
  have h2a₃ : 2 * a₃ = 2 * ((ν : ℂ) + 1) + 1 := by simp only [a₃]; ring
  rw [← h2a₁, ← h2a₃]
  field_simp [h12, h32]
  ring

end Papers.arxiv_2312_12895

end
