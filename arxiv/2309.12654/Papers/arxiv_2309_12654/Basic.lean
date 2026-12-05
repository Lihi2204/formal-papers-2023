module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# $\theta$-Expansions, the $\theta$-Gauss Map, and Invariant Measures

This module formalizes the foundational objects of $\theta$-expansions for parameter
$\theta = m^{-1/2}$ ($m \in \mathbb{N}$, $1 \le m$, specializing to regular continued fractions at
$m = 1$ and $\theta \in (0, 1)$ for $2 \le m$):

1. **Parameter `thetaParam`**: $\theta_m = (\sqrt{m})^{-1}$, satisfying $\theta_m^2 = 1 / m$,
   $\theta_1 = 1$, and $0 < \theta_m < 1$ for $2 \le m$.
2. **$\theta$-Gauss map and digits**: `thetaMap m` ($T_\theta$), `thetaDigit m x n` ($a_n(x)$),
   partial maxima `thetaMaxDigit m N x` ($L_N(x)$), and shifted window maxima
   `thetaMaxWindowDigit m M N x` ($L(M, N, x)$), together with their exact conjugacy under
   rescaling `y ↦ thetaParam m * y` to `GenContFract.genGaussMap (m : ℝ)` and
   `GenContFract.genGaussDigit (m : ℝ)`.
3. **Domain of infinite $\theta$-expansions**: `thetaIrrationalSet m`
   ($\Omega_\theta = \{x \in (0, \theta) \mid \mathrm{Irrational}\,(x / \theta)\}$) versus the
   source preprint's `paperIrrationalSet m` ($\Omega = (0, \theta) \setminus \mathbb{Q}$),
   proving `thetaIrrationalSet_iff_forall_ne_zero` and counterexamples showing that elements of
   `paperIrrationalSet 2` can have finite $\theta$-expansions.
4. **Measures $\lambda_\theta$ and $\gamma_\theta$**: normalized Lebesgue measure
   `thetaLebesgueMeasure m`, invariant $\theta$-Gauss density `thetaGaussDensity m`, and Borel
   probability measure `thetaGaussMeasure m`, together with rescaling pushforwards, invariance of
   `thetaGaussMeasure m` under `thetaMap m`, full-measure results for `thetaIrrationalSet m` and
   `paperIrrationalSet m`, mutual absolute continuity, and two-sided equivalence bounds.

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaParam`,
  `thetaParam_pos`,
  `thetaParam_le_one`,
  `thetaParam_lt_one`,
  `thetaParam_sq`,
  `thetaParam_one`.
- `thetaMap`,
  `thetaMap_eq_mul_genGaussMap`,
  `iterate_thetaMap_mul`,
  `measurable_thetaMap`,
  `thetaMap_mem_Ico`,
  `thetaMap_mem_Icc`.
- `thetaDigit`,
  `thetaDigit_mul_theta`,
  `measurable_thetaDigit`,
  `le_thetaDigit_mul_of_irrational`,
  `iterate_thetaMap_mul_ne_zero_of_irrational`.
- `thetaMaxDigit`,
  `thetaMaxWindowDigit`,
  `measurable_thetaMaxDigit`,
  `measurable_thetaMaxWindowDigit`,
  `thetaMaxWindowDigit_eq_comp_iterate`.
- `thetaIrrationalSet`,
  `paperIrrationalSet`,
  `thetaIrrationalSet_iff_forall_ne_zero`,
  `erratum_irrational_finite_theta_expansion`.
- `thetaLebesgueMeasure`,
  `thetaGaussDensity`,
  `thetaGaussMeasure`,
  `isProbabilityMeasure_thetaLebesgueMeasure`,
  `isProbabilityMeasure_thetaGaussMeasure`,
  `map_div_thetaParam_thetaLebesgueMeasure`,
  `map_div_thetaParam_thetaGaussMeasure`,
  `map_mul_thetaParam_volume`,
  `map_mul_thetaParam_genGaussMeasure`,
  `measurePreserving_thetaMap`,
  `thetaGaussMeasure_thetaIrrationalSet_eq_one`,
  `thetaLebesgueMeasure_thetaIrrationalSet_eq_one`,
  `thetaGaussMeasure_paperIrrationalSet_eq_one`,
  `thetaLebesgueMeasure_paperIrrationalSet_eq_one`,
  `thetaLebesgueMeasure_div_le_thetaGaussMeasure`,
  `thetaGaussMeasure_le_thetaLebesgueMeasure_div`,
  `absolutelyContinuous_thetaLebesgue_thetaGauss`,
  `absolutelyContinuous_thetaGauss_thetaLebesgue`,
  `erratum_equivalence_bound_counterexample`.

## Source correspondence

- Source preprint (`main.tex`, Sections 1--2 and Section 5):
  - Equation `(1.1)` (`T_\theta`) and digits `a_n(x)`:
    `thetaMap`,
    `thetaDigit`.
  - Equation `(1.3)` (`\gamma_\theta`) and `\lambda_\theta`:
    `thetaLebesgueMeasure`,
    `thetaGaussDensity`,
    `thetaGaussMeasure`.
  - Partial maxima `L_N` and `L(M, N, x)`: `thetaMaxDigit`,
    `thetaMaxWindowDigit`.
  - Infinite-expansion domain `\Omega_\theta` vs `\Omega`:
    `thetaIrrationalSet`,
    `paperIrrationalSet`.
  - Equivalence of `\lambda_\theta` and `\gamma_\theta`:
    `thetaLebesgueMeasure_div_le_thetaGaussMeasure`,
    `thetaGaussMeasure_le_thetaLebesgueMeasure_div`.

## Formalization notes

- In `main.tex` (Section 1, line 126), the preprint defines
  `\Omega := (0, \theta) \setminus \mathbb{Q}` and asserts that every `x \in \Omega` has an
  infinite `\theta`-expansion (`a_n(x) \ge m` for all `n \ge 1`). When `\theta` is irrational
  (e.g. `m = 2`), rational multiples `x = q \theta \in (0, \theta)` lie in `\Omega` yet terminate
  after finitely many steps; `erratum_irrational_finite_theta_expansion` exhibits `x = \theta / 3`
  (and `erratum_irrational_finite_theta_expansion_three` exhibits `2 \theta / 3`) at `m = 2`. The
  exact infinite-expansion locus is `thetaIrrationalSet m`.
- In `main.tex` (Section 5, line 874), the lower equivalence bound
  states `\lambda_\theta(A) / ((1 + \theta^2) \log(1 + \theta^2)) \le \gamma_\theta(A)`, omitting
  the Jacobian factor `\theta^2 = 1 / m` from `d\gamma_\theta / d\lambda_\theta`. At `m = 2` on
  `A = [0, \theta]`, the claimed lower bound exceeds `1 = \gamma_\theta(A)`
  (`erratum_equivalence_bound_counterexample`); the sharp bounds incorporate `m`
  (`thetaLebesgueMeasure_div_le_thetaGaussMeasure`,
  `thetaGaussMeasure_le_thetaLebesgueMeasure_div`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. The Parameter `thetaParam` -/

section Parameter

/-- The parameter $\theta_m = (\sqrt{m})^{-1}$ for `m : ℕ`. -/
noncomputable def thetaParam (m : ℕ) : ℝ :=
  (Real.sqrt (m : ℝ))⁻¹

/-- Definitional unfolding of `thetaParam`. -/
theorem thetaParam_def (m : ℕ) : thetaParam m = (Real.sqrt (m : ℝ))⁻¹ := rfl

/-- At `m = 0`, `thetaParam 0 = 0`. -/
@[simp, grind =]
theorem thetaParam_zero : thetaParam 0 = 0 := by simp [thetaParam]

/-- At `m = 1`, `thetaParam 1 = 1` (the regular continued-fraction case). -/
@[simp, grind =]
theorem thetaParam_one : thetaParam 1 = 1 := by simp [thetaParam]

/-- For `m : ℕ`, `thetaParam m` is nonnegative. -/
theorem thetaParam_nonneg (m : ℕ) : 0 ≤ thetaParam m := by rw [thetaParam_def]; positivity

/-- For `1 ≤ m`, `thetaParam m` is strictly positive. -/
theorem thetaParam_pos {m : ℕ} (hm : 1 ≤ m) : 0 < thetaParam m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [thetaParam_def]; positivity

/-- For `1 ≤ m`, `thetaParam m` is nonzero. -/
theorem thetaParam_ne_zero {m : ℕ} (hm : 1 ≤ m) : thetaParam m ≠ 0 :=
  (thetaParam_pos hm).ne'

/-- For `1 ≤ m`, `thetaParam m ≤ 1`. -/
theorem thetaParam_le_one {m : ℕ} (hm : 1 ≤ m) : thetaParam m ≤ 1 := by
  rw [thetaParam_def, inv_le_one₀ (by positivity)]
  exact Real.one_le_sqrt.mpr (by exact_mod_cast hm)

/-- For `2 ≤ m`, `thetaParam m < 1`. -/
theorem thetaParam_lt_one {m : ℕ} (hm : 2 ≤ m) : thetaParam m < 1 := by
  rw [thetaParam_def]
  refine inv_lt_one_of_one_lt₀ ?_
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < m))

/-- Square identity `(thetaParam m) ^ 2 = 1 / (m : ℝ)`. -/
theorem thetaParam_sq (m : ℕ) : (thetaParam m) ^ 2 = 1 / (m : ℝ) := by
  rw [thetaParam_def, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m), one_div]

/-- Product identity `(m : ℝ) * (thetaParam m) ^ 2 = 1` for `1 ≤ m`. -/
theorem natCast_mul_thetaParam_sq {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (thetaParam m) ^ 2 = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [thetaParam_sq m, mul_one_div_cancel hm0]

/-- Reciprocal identity `(m : ℝ) * thetaParam m = (thetaParam m)⁻¹` for `1 ≤ m`. -/
theorem natCast_mul_thetaParam_eq_inv {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * thetaParam m = (thetaParam m)⁻¹ := by
  have hθ : thetaParam m ≠ 0 := thetaParam_ne_zero hm
  apply mul_right_cancel₀ hθ
  calc
    (m : ℝ) * thetaParam m * thetaParam m = (m : ℝ) * (thetaParam m) ^ 2 := by ring
    _ = 1 := natCast_mul_thetaParam_sq hm
    _ = (thetaParam m)⁻¹ * thetaParam m := (inv_mul_cancel₀ hθ).symm

end Parameter

/-! ### 2. The $\theta$-Gauss Map, Digits, and Partial Maxima -/

section MapAndDigits

/-- The $\theta$-Gauss map $T_\theta(x) = x^{-1} - \theta \lfloor (x \theta)^{-1} \rfloor$ for
$x \ne 0$ and $T_\theta(0) = 0$. -/
noncomputable def thetaMap (m : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else x⁻¹ - thetaParam m * ⌊(x * thetaParam m)⁻¹⌋

/-- Definitional unfolding of `thetaMap`. -/
theorem thetaMap_def (m : ℕ) (x : ℝ) :
    thetaMap m x = if x = 0 then 0 else x⁻¹ - thetaParam m * ⌊(x * thetaParam m)⁻¹⌋ := rfl

/-- At `x = 0`, `thetaMap m 0 = 0`. -/
@[simp, grind =]
theorem thetaMap_zero (m : ℕ) : thetaMap m 0 = 0 := by simp [thetaMap_def]

private lemma thetaMap_eq_sub (m : ℕ) (x : ℝ) :
    thetaMap m x = x⁻¹ - thetaParam m * ⌊(x * thetaParam m)⁻¹⌋ := by
  rw [thetaMap_def]
  split_ifs with hx <;> simp [hx]

/-- Rescaling conjugacy: for `1 ≤ m` and any `y : ℝ`,
`thetaMap m (thetaParam m * y) = thetaParam m * GenContFract.genGaussMap (m : ℝ) y`. -/
theorem thetaMap_eq_mul_genGaussMap {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    thetaMap m (thetaParam m * y) = thetaParam m * GenContFract.genGaussMap (m : ℝ) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [GenContFract.genGaussMap_zero]
  rw [thetaMap_eq_sub, GenContFract.genGaussMap_def, Int.fract]
  have harg : (thetaParam m * y * thetaParam m)⁻¹ = (m : ℝ) / y := by
    have hmul : thetaParam m * y * thetaParam m = y / (m : ℝ) := by
      calc
        thetaParam m * y * thetaParam m = (thetaParam m) ^ 2 * y := by ring
        _ = (1 / (m : ℝ)) * y := by rw [thetaParam_sq m]
        _ = y / (m : ℝ) := by ring
    rw [hmul, inv_div]
  have hinv : (thetaParam m * y)⁻¹ = thetaParam m * ((m : ℝ) / y) := by
    rw [mul_inv_rev, ← natCast_mul_thetaParam_eq_inv hm]; ring
  rw [harg, hinv, mul_sub]

/-- Rescaled form of `thetaMap`: for `1 ≤ m` and any `x : ℝ`,
`thetaMap m x = thetaParam m * GenContFract.genGaussMap (m : ℝ) (x / thetaParam m)`. -/
theorem thetaMap_eq_mul_genGaussMap_div {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    thetaMap m x = thetaParam m * GenContFract.genGaussMap (m : ℝ) (x / thetaParam m) := by
  conv_lhs => rw [← mul_div_cancel₀ x (thetaParam_ne_zero hm)]
  exact thetaMap_eq_mul_genGaussMap hm (x / thetaParam m)

/-- Iterated rescaling conjugacy: for `1 ≤ m`, `n : ℕ`, and `y : ℝ`,
`(thetaMap m)^[n] (thetaParam m * y) = thetaParam m * (GenContFract.genGaussMap (m : ℝ))^[n] y`. -/
theorem iterate_thetaMap_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (y : ℝ) :
    (thetaMap m)^[n] (thetaParam m * y) =
      thetaParam m * (GenContFract.genGaussMap (m : ℝ))^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      thetaMap_eq_mul_genGaussMap hm]

/-- Iterated rescaled form: for `1 ≤ m`, `n : ℕ`, and `x : ℝ`,
`(thetaMap m)^[n] x = thetaParam m * (GenContFract.genGaussMap (m : ℝ))^[n] (x / thetaParam m)`. -/
theorem iterate_thetaMap_eq_mul_div {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (x : ℝ) :
    (thetaMap m)^[n] x =
      thetaParam m * (GenContFract.genGaussMap (m : ℝ))^[n] (x / thetaParam m) := by
  conv_lhs => rw [← mul_div_cancel₀ x (thetaParam_ne_zero hm)]
  exact iterate_thetaMap_mul hm n (x / thetaParam m)

/-- Borel measurability of `thetaMap m` on `ℝ`. -/
theorem measurable_thetaMap (m : ℕ) : Measurable (thetaMap m) := by
  have heq : thetaMap m = fun x ↦ x⁻¹ - thetaParam m * (⌊(x * thetaParam m)⁻¹⌋ : ℝ) :=
    funext (thetaMap_eq_sub m)
  rw [heq]
  have hfloor : Measurable (fun x : ℝ ↦ ⌊(x * thetaParam m)⁻¹⌋) :=
    (measurable_id.mul measurable_const).inv.floor
  exact measurable_id.inv.sub (measurable_const.mul ((measurable_of_countable _).comp hfloor))

/-- For `1 ≤ m`, `thetaMap m x` lies in `[0, thetaParam m)`. -/
theorem thetaMap_mem_Ico {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    thetaMap m x ∈ Ico 0 (thetaParam m) := by
  rw [thetaMap_eq_mul_genGaussMap_div hm]
  have hmem := GenContFract.genGaussMap_mem_Ico (m : ℝ) (x / thetaParam m)
  have hθ : 0 < thetaParam m := thetaParam_pos hm
  exact ⟨mul_nonneg hθ.le hmem.1, by simpa using mul_lt_mul_of_pos_left hmem.2 hθ⟩

/-- For `1 ≤ m`, `thetaMap m x` lies in `[0, thetaParam m]`. -/
theorem thetaMap_mem_Icc {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    thetaMap m x ∈ Icc 0 (thetaParam m) :=
  Ico_subset_Icc_self (thetaMap_mem_Ico hm x)

/-- For `1 ≤ m` and `x ∈ [0, thetaParam m)`, every iterate `(thetaMap m)^[n] x` lies in
`[0, thetaParam m)`. -/
theorem iterate_thetaMap_mem_Ico {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Ico 0 (thetaParam m)) (n : ℕ) :
    (thetaMap m)^[n] x ∈ Ico 0 (thetaParam m) := by
  cases n with
  | zero => simpa using hx
  | succ n => rw [Function.iterate_succ_apply']; exact thetaMap_mem_Ico hm _

/-- The $n$-th $\theta$-expansion digit $a_n(x)$, set to `0` at index `n = 0` and
`Int.toNat ⌊((thetaMap m)^[n - 1] x * thetaParam m)⁻¹⌋` for `n ≥ 1`. -/
noncomputable def thetaDigit (m : ℕ) (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Int.toNat ⌊((thetaMap m)^[n] x * thetaParam m)⁻¹⌋

/-- Definitional unfolding of `thetaDigit`. -/
theorem thetaDigit_def (m : ℕ) (x : ℝ) (n : ℕ) :
    thetaDigit m x n =
      if n = 0 then 0 else Int.toNat ⌊((thetaMap m)^[n - 1] x * thetaParam m)⁻¹⌋ := by
  cases n <;> rfl

/-- At index `0`, `thetaDigit m x 0 = 0`. -/
@[simp, grind =]
theorem thetaDigit_zero_idx (m : ℕ) (x : ℝ) : thetaDigit m x 0 = 0 := rfl

/-- At index `1`, `thetaDigit m x 1 = Int.toNat ⌊(x * thetaParam m)⁻¹⌋`. -/
theorem thetaDigit_one (m : ℕ) (x : ℝ) :
    thetaDigit m x 1 = Int.toNat ⌊(x * thetaParam m)⁻¹⌋ := rfl

/-- Step identity `thetaDigit m x (n + 1) = Int.toNat ⌊((thetaMap m)^[n] x * thetaParam m)⁻¹⌋`. -/
@[simp, grind =]
theorem thetaDigit_succ (m : ℕ) (x : ℝ) (n : ℕ) :
    thetaDigit m x (n + 1) = Int.toNat ⌊((thetaMap m)^[n] x * thetaParam m)⁻¹⌋ := rfl

/-- At `x = 0`, all digits `thetaDigit m 0 n` vanish. -/
@[simp, grind =]
theorem thetaDigit_at_zero (m n : ℕ) : thetaDigit m 0 n = 0 := by
  cases n with
  | zero => rfl
  | succ k => simp [thetaDigit_succ, Function.iterate_fixed (thetaMap_zero m) k]

/-- Shift compatibility: for `1 ≤ n`,
`thetaDigit m ((thetaMap m)^[k] x) n = thetaDigit m x (k + n)`. -/
theorem thetaDigit_iterate_thetaMap (m k : ℕ) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    thetaDigit m ((thetaMap m)^[k] x) n = thetaDigit m x (k + n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + (j + 1) = (k + j) + 1 by omega, thetaDigit_succ, thetaDigit_succ,
    ← Function.iterate_add_apply, add_comm j k]

/-- Bridge between `thetaDigit` and `GenContFract.genGaussDigit`: for `1 ≤ m`, `y : ℝ`, and
`1 ≤ n`, `thetaDigit m (thetaParam m * y) n` equals
`(GenContFract.genGaussDigit (m : ℝ) ((GenContFract.genGaussMap (m : ℝ))^[n - 1] y)).toNat`. -/
theorem thetaDigit_mul_theta {m : ℕ} (hm : 1 ≤ m) (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    thetaDigit m (thetaParam m * y) n =
      (GenContFract.genGaussDigit (m : ℝ)
        ((GenContFract.genGaussMap (m : ℝ))^[n - 1] y)).toNat := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, thetaDigit_succ, iterate_thetaMap_mul hm, GenContFract.genGaussDigit_def]
  congr 2
  set z := (GenContFract.genGaussMap (m : ℝ))^[k] y
  rcases eq_or_ne z 0 with hz | hz
  · simp [hz]
  · have hmul : thetaParam m * z * thetaParam m = z / (m : ℝ) := by
      calc
        thetaParam m * z * thetaParam m = (thetaParam m) ^ 2 * z := by ring
        _ = (1 / (m : ℝ)) * z := by rw [thetaParam_sq m]
        _ = z / (m : ℝ) := by ring
    rw [hmul, inv_div]

/-- Borel measurability of `x ↦ thetaDigit m x n` on `ℝ`. -/
theorem measurable_thetaDigit (m n : ℕ) : Measurable (thetaDigit m · n) := by
  cases n with
  | zero => exact measurable_const
  | succ k =>
    have heq : (fun x : ℝ ↦ thetaDigit m x (k + 1)) =
        fun x ↦ Int.toNat ⌊((thetaMap m)^[k] x * thetaParam m)⁻¹⌋ :=
      funext fun x ↦ thetaDigit_succ m x k
    rw [heq]
    have hfloor : Measurable (fun x : ℝ ↦ ⌊((thetaMap m)^[k] x * thetaParam m)⁻¹⌋) :=
      (((measurable_thetaMap m).iterate k).mul measurable_const).inv.floor
    exact (measurable_of_countable Int.toNat).comp hfloor

private lemma irrational_genGaussMap {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : Irrational y) :
    Irrational (GenContFract.genGaussMap (m : ℝ) y) := by
  rw [GenContFract.genGaussMap_def, Int.fract]
  exact (hy.natCast_div (by omega : m ≠ 0)).sub_intCast _

private lemma irrational_iterate_genGaussMap {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : Irrational y)
    (k : ℕ) : Irrational ((GenContFract.genGaussMap (m : ℝ))^[k] y) := by
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact irrational_genGaussMap hm ih

/-- For `1 ≤ m` and irrational `y`, no iterate `(thetaMap m)^[k] (thetaParam m * y)` vanishes. -/
theorem iterate_thetaMap_mul_ne_zero_of_irrational {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : Irrational y) (k : ℕ) : (thetaMap m)^[k] (thetaParam m * y) ≠ 0 := by
  rw [iterate_thetaMap_mul hm]
  exact mul_ne_zero (thetaParam_ne_zero hm) (irrational_iterate_genGaussMap hm hy k).ne_zero

/-- For `1 ≤ m`, `y ∈ (0, 1)` irrational, and `1 ≤ n`, every digit satisfies
`m ≤ thetaDigit m (thetaParam m * y) n`. -/
theorem le_thetaDigit_mul_of_irrational {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy01 : y ∈ Ioo (0 : ℝ) 1)
    (hy_irr : Irrational y) {n : ℕ} (hn : 1 ≤ n) :
    m ≤ thetaDigit m (thetaParam m * y) n := by
  rw [thetaDigit_mul_theta hm y hn]
  set z := (GenContFract.genGaussMap (m : ℝ))^[n - 1] y
  have hz_irr : Irrational z := irrational_iterate_genGaussMap hm hy_irr (n - 1)
  have hz_Ico : z ∈ Ico (0 : ℝ) 1 := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn1
    · simpa [z] using Ioo_subset_Ico_self hy01
    · have hk : n - 1 = (n - 2) + 1 := by omega
      dsimp only [z]
      rw [hk, Function.iterate_succ_apply']
      exact GenContFract.genGaussMap_mem_Ico (m : ℝ) _
  have hz_Ioc : z ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hz_Ico.1 hz_irr.ne_zero.symm, hz_Ico.2.le⟩
  have hle : (m : ℤ) ≤ GenContFract.genGaussDigit (m : ℝ) z :=
    GenContFract.natCast_le_genGaussDigit m hz_Ioc
  omega

/-- Partial maximum digit $L_N(x) = \max_{1 \le n \le N} a_n(x)$. -/
noncomputable def thetaMaxDigit (m N : ℕ) (x : ℝ) : ℕ :=
  (Finset.Icc 1 N).sup (fun n ↦ thetaDigit m x n)

/-- Definitional unfolding of `thetaMaxDigit`. -/
theorem thetaMaxDigit_def (m N : ℕ) (x : ℝ) :
    thetaMaxDigit m N x = (Finset.Icc 1 N).sup (fun n ↦ thetaDigit m x n) := rfl

/-- At horizon `N = 0`, `thetaMaxDigit m 0 x = 0`. -/
@[simp, grind =]
theorem thetaMaxDigit_zero (m : ℕ) (x : ℝ) : thetaMaxDigit m 0 x = 0 := by
  simp [thetaMaxDigit_def]

/-- Recurrence `thetaMaxDigit m (N + 1) x = max (thetaMaxDigit m N x) (thetaDigit m x (N + 1))`. -/
theorem thetaMaxDigit_succ (m N : ℕ) (x : ℝ) :
    thetaMaxDigit m (N + 1) x = max (thetaMaxDigit m N x) (thetaDigit m x (N + 1)) := by
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [thetaMaxDigit_def, hIcc, Finset.sup_insert, sup_comm]; rfl

/-- Monotonicity of `thetaMaxDigit m · x` in the horizon `N`. -/
theorem thetaMaxDigit_mono {m M N : ℕ} (x : ℝ) (hMN : M ≤ N) :
    thetaMaxDigit m M x ≤ thetaMaxDigit m N x :=
  Finset.sup_mono (Finset.Icc_subset_Icc_right hMN)

/-- Every digit `thetaDigit m x n` for `1 ≤ n ≤ N` is at most `thetaMaxDigit m N x`. -/
theorem thetaDigit_le_thetaMaxDigit {m N : ℕ} (x : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    thetaDigit m x n ≤ thetaMaxDigit m N x :=
  Finset.le_sup (f := fun k ↦ thetaDigit m x k) (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)

/-- Upper-bound characterization: for `0 < w`, `thetaMaxDigit m N x < w` iff every digit
`thetaDigit m x n` for `1 ≤ n ≤ N` is strictly less than `w`. -/
theorem thetaMaxDigit_lt_iff {m N : ℕ} (x : ℝ) {w : ℕ} (hw : 0 < w) :
    thetaMaxDigit m N x < w ↔ ∀ n, 1 ≤ n → n ≤ N → thetaDigit m x n < w := by
  rw [thetaMaxDigit_def, Finset.sup_lt_iff hw]
  simp only [Finset.mem_Icc, and_imp]

/-- Borel measurability of `thetaMaxDigit m N` on `ℝ`. -/
theorem measurable_thetaMaxDigit (m N : ℕ) : Measurable (thetaMaxDigit m N) := by
  induction N with
  | zero =>
    have heq : thetaMaxDigit m 0 = fun _ ↦ 0 := funext (thetaMaxDigit_zero m)
    rw [heq]; exact measurable_const
  | succ N ih =>
    have heq : thetaMaxDigit m (N + 1) =
        fun x ↦ max (thetaMaxDigit m N x) (thetaDigit m x (N + 1)) :=
      funext (thetaMaxDigit_succ m N)
    rw [heq]; exact ih.max (measurable_thetaDigit m (N + 1))

/-- Shifted window maximum digit $L(M, N, x) = \max_{M < n \le M + N} a_n(x)$. -/
noncomputable def thetaMaxWindowDigit (m M N : ℕ) (x : ℝ) : ℕ :=
  (Finset.Ioc M (M + N)).sup (fun n ↦ thetaDigit m x n)

/-- Definitional unfolding of `thetaMaxWindowDigit`. -/
theorem thetaMaxWindowDigit_def (m M N : ℕ) (x : ℝ) :
    thetaMaxWindowDigit m M N x = (Finset.Ioc M (M + N)).sup (fun n ↦ thetaDigit m x n) := rfl

/-- At `M = 0`, `thetaMaxWindowDigit m 0 N x = thetaMaxDigit m N x`. -/
@[simp, grind =]
theorem thetaMaxWindowDigit_zero_left (m N : ℕ) (x : ℝ) :
    thetaMaxWindowDigit m 0 N x = thetaMaxDigit m N x := by
  have hIoc : Finset.Ioc 0 (0 + N) = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [thetaMaxWindowDigit_def, hIoc, thetaMaxDigit_def]

/-- Shift identity: `thetaMaxWindowDigit m M N x = thetaMaxDigit m N ((thetaMap m)^[M] x)`. -/
theorem thetaMaxWindowDigit_eq_comp_iterate (m M N : ℕ) (x : ℝ) :
    thetaMaxWindowDigit m M N x = thetaMaxDigit m N ((thetaMap m)^[M] x) := by
  have hIoc : Finset.Ioc M (M + N) = (Finset.Icc 1 N).image (M + ·) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - M, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨k, ⟨h1, h2⟩, hk⟩ ↦ by subst hk; exact ⟨by omega, by omega⟩⟩
  rw [thetaMaxWindowDigit_def, hIoc, Finset.sup_image, thetaMaxDigit_def]
  refine Finset.sup_congr rfl fun n hn ↦ ?_
  exact (thetaDigit_iterate_thetaMap m M x (Finset.mem_Icc.mp hn).1).symm

/-- Borel measurability of `thetaMaxWindowDigit m M N` on `ℝ`. -/
theorem measurable_thetaMaxWindowDigit (m M N : ℕ) :
    Measurable (thetaMaxWindowDigit m M N) := by
  have heq : thetaMaxWindowDigit m M N =
      fun x ↦ thetaMaxDigit m N ((thetaMap m)^[M] x) :=
    funext (thetaMaxWindowDigit_eq_comp_iterate m M N)
  rw [heq]
  exact (measurable_thetaMaxDigit m N).comp ((measurable_thetaMap m).iterate M)

end MapAndDigits

/-! ### 3. Domain of Infinite $\theta$-Expansions vs the Source Set $\Omega$ -/

section IrrationalDomain

/-- Exact domain of infinite $\theta$-expansions:
$\Omega_\theta = \{x \in (0, \theta_m) \mid \mathrm{Irrational}\,(x / \theta_m)\}$. -/
noncomputable def thetaIrrationalSet (m : ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) (thetaParam m) | Irrational (x / thetaParam m)}

/-- Definitional unfolding of `thetaIrrationalSet`. -/
theorem thetaIrrationalSet_def (m : ℕ) :
    thetaIrrationalSet m = {x ∈ Ioo (0 : ℝ) (thetaParam m) | Irrational (x / thetaParam m)} := rfl

/-- Membership characterization for `thetaIrrationalSet`. -/
@[simp, grind =]
theorem mem_thetaIrrationalSet_iff {m : ℕ} {x : ℝ} :
    x ∈ thetaIrrationalSet m ↔ x ∈ Ioo (0 : ℝ) (thetaParam m) ∧ Irrational (x / thetaParam m) :=
  Iff.rfl

/-- The source preprint's set $\Omega = (0, \theta_m) \setminus \mathbb{Q}$. -/
noncomputable def paperIrrationalSet (m : ℕ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) (thetaParam m) | Irrational x}

/-- Definitional unfolding of `paperIrrationalSet`. -/
theorem paperIrrationalSet_def (m : ℕ) :
    paperIrrationalSet m = {x ∈ Ioo (0 : ℝ) (thetaParam m) | Irrational x} := rfl

/-- Membership characterization for `paperIrrationalSet`. -/
@[simp, grind =]
theorem mem_paperIrrationalSet_iff {m : ℕ} {x : ℝ} :
    x ∈ paperIrrationalSet m ↔ x ∈ Ioo (0 : ℝ) (thetaParam m) ∧ Irrational x := Iff.rfl

/-- Borel measurability of `thetaIrrationalSet m`. -/
theorem measurableSet_thetaIrrationalSet (m : ℕ) : MeasurableSet (thetaIrrationalSet m) := by
  have hset : thetaIrrationalSet m =
      Ioo (0 : ℝ) (thetaParam m) ∩ (· / thetaParam m) ⁻¹' (Set.range (Rat.cast : ℚ → ℝ))ᶜ := by
    ext x; simp only [mem_thetaIrrationalSet_iff, mem_inter_iff, mem_preimage, mem_compl_iff]; rfl
  rw [hset]
  exact measurableSet_Ioo.inter
    ((Set.countable_range _).measurableSet.compl.preimage (measurable_id.div_const _))

/-- Borel measurability of `paperIrrationalSet m`. -/
theorem measurableSet_paperIrrationalSet (m : ℕ) : MeasurableSet (paperIrrationalSet m) := by
  have hset : paperIrrationalSet m =
      Ioo (0 : ℝ) (thetaParam m) ∩ (Set.range (Rat.cast : ℚ → ℝ))ᶜ := by
    ext x; simp only [mem_paperIrrationalSet_iff, mem_inter_iff, mem_compl_iff]; rfl
  rw [hset]
  exact measurableSet_Ioo.inter (Set.countable_range _).measurableSet.compl

private lemma exists_iterate_genGaussMap_nat_div_eq_zero (m : ℕ) :
    ∀ a b : ℕ, 0 < b → ∃ n : ℕ, (GenContFract.genGaussMap (m : ℝ))^[n] ((a : ℝ) / (b : ℝ)) = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b hb
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, by simp⟩
    · let k : ℕ := (m * b) / a
      let r : ℕ := (m * b) % a
      have hr : r < a := Nat.mod_lt (m * b) ha
      have hdiv : a * k + r = m * b := Nat.div_add_mod (m * b) a
      have hstep : GenContFract.genGaussMap (m : ℝ) ((a : ℝ) / (b : ℝ)) = (r : ℝ) / (a : ℝ) := by
        rw [GenContFract.genGaussMap_def]
        have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
        have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        have hcast : (m : ℝ) * (b : ℝ) = (a : ℝ) * ((k : ℤ) : ℝ) + (r : ℝ) := by
          exact_mod_cast hdiv.symm
        have harg : (m : ℝ) / ((a : ℝ) / (b : ℝ)) = ((k : ℤ) : ℝ) + (r : ℝ) / (a : ℝ) := by
          field_simp; linarith
        rw [harg, Int.fract_intCast_add, Int.fract_eq_self]
        exact ⟨by positivity, (div_lt_one (by exact_mod_cast ha)).mpr (by exact_mod_cast hr)⟩
      obtain ⟨n, hn⟩ := ih r hr a ha
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, hstep, hn]⟩

private lemma exists_iterate_genGaussMap_eq_zero_of_not_irrational (m : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : ¬ Irrational y) : ∃ n : ℕ, (GenContFract.genGaussMap (m : ℝ))^[n] y = 0 := by
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hy
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hy0)
  have hcast : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, Int.natAbs_of_nonneg hnum0]
  rw [hcast]
  exact exists_iterate_genGaussMap_nat_div_eq_zero m q.num.natAbs q.den q.pos

/-- Characterization of infinite $\theta$-expansions: for `1 ≤ m` and `x ∈ (0, thetaParam m)`,
`x ∈ thetaIrrationalSet m` iff every iterate `(thetaMap m)^[n] x` is nonzero. -/
theorem thetaIrrationalSet_iff_forall_ne_zero {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (thetaParam m)) :
    x ∈ thetaIrrationalSet m ↔ ∀ n : ℕ, (thetaMap m)^[n] x ≠ 0 := by
  have hy0 : 0 ≤ x / thetaParam m := div_nonneg hx.1.le (thetaParam_nonneg m)
  constructor
  · intro hmem n
    rw [← mul_div_cancel₀ x (thetaParam_ne_zero hm)]
    exact iterate_thetaMap_mul_ne_zero_of_irrational hm hmem.2 n
  · intro hne
    refine ⟨hx, ?_⟩
    by_contra hnot
    obtain ⟨n, hn⟩ := exists_iterate_genGaussMap_eq_zero_of_not_irrational m hy0 hnot
    exact hne n (by rw [iterate_thetaMap_eq_mul_div hm n x, hn, mul_zero])

/-- Equivalence between non-termination and digit lower bounds on `(0, thetaParam m)`:
for `1 ≤ m` and `x ∈ (0, thetaParam m)`, every iterate `(thetaMap m)^[n] x` is nonzero iff
`m ≤ thetaDigit m x n` for all `n ≥ 1`. -/
theorem forall_iterate_thetaMap_ne_zero_iff_le_thetaDigit {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (thetaParam m)) :
    (∀ n : ℕ, (thetaMap m)^[n] x ≠ 0) ↔ ∀ n : ℕ, 1 ≤ n → m ≤ thetaDigit m x n := by
  have hθpos : 0 < thetaParam m := thetaParam_pos hm
  have hy01 : x / thetaParam m ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hx.1 hθpos, (div_lt_one hθpos).mpr hx.2⟩
  constructor
  · intro hne n hn
    have hirr : x ∈ thetaIrrationalSet m := (thetaIrrationalSet_iff_forall_ne_zero hm hx).mpr hne
    rw [← mul_div_cancel₀ x hθpos.ne']
    exact le_thetaDigit_mul_of_irrational hm hy01 hirr.2 hn
  · intro hdig n hn0
    have hge : m ≤ thetaDigit m x (n + 1) := hdig (n + 1) (by omega)
    rw [thetaDigit_succ, hn0, zero_mul, inv_zero, Int.floor_zero, Int.toNat_zero] at hge
    omega

/-- Digit lower-bound characterization of `thetaIrrationalSet m`: for `1 ≤ m` and
`x ∈ (0, thetaParam m)`, `x ∈ thetaIrrationalSet m` iff `m ≤ thetaDigit m x n` for all `n ≥ 1`. -/
theorem thetaIrrationalSet_iff_forall_le_thetaDigit {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (thetaParam m)) :
    x ∈ thetaIrrationalSet m ↔ ∀ n : ℕ, 1 ≤ n → m ≤ thetaDigit m x n :=
  (thetaIrrationalSet_iff_forall_ne_zero hm hx).trans
    (forall_iterate_thetaMap_ne_zero_iff_le_thetaDigit hm hx)

/-- Counterexample to the source preprint's claim that every `x ∈ (0, θ) \ ℚ` has an infinite
$\theta$-expansion: for `m = 2`, `x = thetaParam 2 / 3` lies in `paperIrrationalSet 2` yet
terminates in one step (`thetaDigit 2 x 1 = 6`, `thetaMap 2 x = 0`, and `thetaDigit 2 x n = 0`
for all `n ≥ 2`). -/
theorem erratum_irrational_finite_theta_expansion :
    let x := thetaParam 2 / 3
    x ∈ paperIrrationalSet 2 ∧
      x ∉ thetaIrrationalSet 2 ∧
      thetaDigit 2 x 1 = 6 ∧
      thetaMap 2 x = 0 ∧
      ∀ n : ℕ, 2 ≤ n → thetaDigit 2 x n = 0 := by
  have hm : (1 : ℕ) ≤ 2 := by norm_num
  have hθ : 0 < thetaParam 2 := thetaParam_pos hm
  have hmem : thetaParam 2 / 3 ∈ Ioo (0 : ℝ) (thetaParam 2) := ⟨by positivity, by linarith⟩
  have hirr : Irrational (thetaParam 2 / 3) := by
    rw [thetaParam_def]; exact irrational_sqrt_two.inv.div_natCast (by norm_num : (3 : ℕ) ≠ 0)
  have hrat : ¬ Irrational (thetaParam 2 / 3 / thetaParam 2) := by
    have hdiv : thetaParam 2 / 3 / thetaParam 2 = ((1 / 3 : ℚ) : ℝ) := by
      have hne : thetaParam 2 ≠ 0 := hθ.ne'; field_simp; norm_num
    rw [hdiv]; exact Rat.not_irrational (1 / 3)
  have hmul : thetaParam 2 / 3 = thetaParam 2 * (1 / 3 : ℝ) := by ring
  have hdig1 : thetaDigit 2 (thetaParam 2 / 3) 1 = 6 := by
    rw [hmul, thetaDigit_mul_theta hm (1 / 3) le_rfl, Nat.sub_self, Function.iterate_zero_apply,
      GenContFract.genGaussDigit_def]
    norm_num
  have hmap : thetaMap 2 (thetaParam 2 / 3) = 0 := by
    rw [hmul, thetaMap_eq_mul_genGaussMap hm (1 / 3), GenContFract.genGaussMap_def]; norm_num
  refine ⟨⟨hmem, hirr⟩, fun h ↦ hrat h.2, hdig1, hmap, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 = (k + 1) + 1 by omega, thetaDigit_succ, Function.iterate_succ_apply, hmap,
    Function.iterate_fixed (thetaMap_zero 2) k, zero_mul, inv_zero, Int.floor_zero,
    Int.toNat_zero]

/-- Companion counterexample at `m = 2`: `x = 2 * thetaParam 2 / 3` lies in
`paperIrrationalSet 2` yet has terminal digit `thetaDigit 2 x 1 = 3` and `thetaMap 2 x = 0`. -/
theorem erratum_irrational_finite_theta_expansion_three :
    let x := 2 * thetaParam 2 / 3
    x ∈ paperIrrationalSet 2 ∧
      x ∉ thetaIrrationalSet 2 ∧
      thetaDigit 2 x 1 = 3 ∧
      thetaMap 2 x = 0 := by
  have hm : (1 : ℕ) ≤ 2 := by norm_num
  have hθ : 0 < thetaParam 2 := thetaParam_pos hm
  have hmem : 2 * thetaParam 2 / 3 ∈ Ioo (0 : ℝ) (thetaParam 2) := ⟨by positivity, by linarith⟩
  have hirr : Irrational (2 * thetaParam 2 / 3) := by
    rw [thetaParam_def]
    simpa [Nat.cast_ofNat] using
      (irrational_sqrt_two.inv.natCast_mul (m := 2) (by norm_num)).div_natCast
        (m := 3) (by norm_num)
  have hrat : ¬ Irrational (2 * thetaParam 2 / 3 / thetaParam 2) := by
    have hdiv : 2 * thetaParam 2 / 3 / thetaParam 2 = ((2 / 3 : ℚ) : ℝ) := by
      have hne : thetaParam 2 ≠ 0 := hθ.ne'; field_simp; norm_num
    rw [hdiv]; exact Rat.not_irrational (2 / 3)
  have hmul : 2 * thetaParam 2 / 3 = thetaParam 2 * (2 / 3 : ℝ) := by ring
  refine ⟨⟨hmem, hirr⟩, fun h ↦ hrat h.2, ?_, ?_⟩
  · rw [hmul, thetaDigit_mul_theta hm (2 / 3) le_rfl, Nat.sub_self, Function.iterate_zero_apply,
      GenContFract.genGaussDigit_def]
    norm_num
  · rw [hmul, thetaMap_eq_mul_genGaussMap hm (2 / 3), GenContFract.genGaussMap_def]; norm_num

end IrrationalDomain

/-! ### 4. Normalized Lebesgue Measure, $\theta$-Gauss Measure, and Equivalence Bounds -/

section Measures

/-- Normalized Lebesgue measure $\lambda_\theta$ on `[0, thetaParam m]`. -/
noncomputable def thetaLebesgueMeasure (m : ℕ) : Measure ℝ :=
  ENNReal.ofReal (thetaParam m)⁻¹ • volume.restrict (Icc 0 (thetaParam m))

/-- Definitional unfolding of `thetaLebesgueMeasure`. -/
theorem thetaLebesgueMeasure_def (m : ℕ) :
    thetaLebesgueMeasure m =
      ENNReal.ofReal (thetaParam m)⁻¹ • volume.restrict (Icc 0 (thetaParam m)) := rfl

/-- The invariant $\theta$-Gauss density
$\rho_\theta(x) = (\log(1 + \theta^2))^{-1} \cdot \theta / (1 + \theta x)$. -/
noncomputable def thetaGaussDensity (m : ℕ) (x : ℝ) : ℝ :=
  (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / (1 + thetaParam m * x))

/-- Definitional unfolding of `thetaGaussDensity`. -/
theorem thetaGaussDensity_def (m : ℕ) (x : ℝ) :
    thetaGaussDensity m x =
      (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / (1 + thetaParam m * x)) := rfl

/-- The invariant $\theta$-Gauss Borel measure $\gamma_\theta$ on `[0, thetaParam m]`. -/
noncomputable def thetaGaussMeasure (m : ℕ) : Measure ℝ :=
  (volume.restrict (Icc 0 (thetaParam m))).withDensity
    fun x ↦ ENNReal.ofReal (thetaGaussDensity m x)

/-- Definitional unfolding of `thetaGaussMeasure`. -/
theorem thetaGaussMeasure_def (m : ℕ) :
    thetaGaussMeasure m =
      (volume.restrict (Icc 0 (thetaParam m))).withDensity
        fun x ↦ ENNReal.ofReal (thetaGaussDensity m x) := rfl

private lemma thetaGaussDensity_mul_eq {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    thetaParam m * thetaGaussDensity m (thetaParam m * y) =
      GenContFract.genGaussDensity (m : ℝ) y := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [thetaGaussDensity_def, GenContFract.genGaussDensity_def, GenContFract.genGaussNormConst_def,
    thetaParam_sq m]
  have h1 : 1 + thetaParam m * (thetaParam m * y) = ((m : ℝ) + y) / (m : ℝ) := by
    calc 1 + thetaParam m * (thetaParam m * y) = 1 + (thetaParam m) ^ 2 * y := by ring
      _ = 1 + (1 / (m : ℝ)) * y := by rw [thetaParam_sq m]
      _ = ((m : ℝ) + y) / (m : ℝ) := by field_simp [hm0]
  have h2 : thetaParam m * (thetaParam m / (1 + thetaParam m * (thetaParam m * y))) =
      1 / ((m : ℝ) + y) := by
    rw [h1]
    calc thetaParam m * (thetaParam m / (((m : ℝ) + y) / (m : ℝ))) =
          ((m : ℝ) * (thetaParam m) ^ 2) / ((m : ℝ) + y) := by field_simp [hm0]
      _ = 1 / ((m : ℝ) + y) := by rw [natCast_mul_thetaParam_sq hm]
  rw [mul_left_comm, h2]; ring

/-- Rescaling pushforward of restricted Lebesgue measure on `[0, 1]` to `thetaLebesgueMeasure m`. -/
theorem map_mul_thetaParam_volume {m : ℕ} (hm : 1 ≤ m) :
    Measure.map (thetaParam m * ·) (volume.restrict (Icc (0 : ℝ) 1)) =
      thetaLebesgueMeasure m := by
  have hθpos : 0 < thetaParam m := thetaParam_pos hm
  have hθ0 : thetaParam m ≠ 0 := hθpos.ne'
  ext A hA
  rw [Measure.map_apply (measurable_const_mul (thetaParam m)) hA,
    Measure.restrict_apply (measurable_const_mul _ hA),
    thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hpre : (thetaParam m * ·) ⁻¹' A ∩ Icc (0 : ℝ) 1 =
      (thetaParam m * ·) ⁻¹' (A ∩ Icc 0 (thetaParam m)) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Icc]
    exact ⟨fun ⟨hA, h0, h1⟩ ↦ ⟨hA, mul_nonneg hθpos.le h0,
        by simpa using mul_le_mul_of_nonneg_left h1 hθpos.le⟩,
      fun ⟨hA, h0, h1⟩ ↦ ⟨hA, (mul_nonneg_iff_of_pos_left hθpos).mp h0,
        by simpa [hθ0] using (div_le_div_iff_of_pos_right hθpos).mpr h1⟩⟩
  rw [hpre, Real.volume_preimage_mul_left hθ0, abs_of_pos (inv_pos.mpr hθpos)]

/-- Rescaling pushforward of `thetaLebesgueMeasure m` under `· / thetaParam m` to
`volume.restrict (Icc 0 1)`. -/
theorem map_div_thetaParam_thetaLebesgueMeasure {m : ℕ} (hm : 1 ≤ m) :
    Measure.map (· / thetaParam m) (thetaLebesgueMeasure m) = volume.restrict (Icc (0 : ℝ) 1) := by
  have hθ0 : thetaParam m ≠ 0 := thetaParam_ne_zero hm
  rw [← map_mul_thetaParam_volume hm,
    Measure.map_map (f := (thetaParam m * ·)) (g := (· / thetaParam m))
      (measurable_id.div_const _) (measurable_const_mul _)]
  have hcomp : ((· / thetaParam m) ∘ (thetaParam m * ·)) = id := by
    ext y; simp [hθ0]
  rw [hcomp, Measure.map_id]

/-- Rescaling pushforward of `GenContFract.genGaussMeasure (m : ℝ)` under `thetaParam m * ·` to
`thetaGaussMeasure m`. -/
theorem map_mul_thetaParam_genGaussMeasure {m : ℕ} (hm : 1 ≤ m) :
    Measure.map (thetaParam m * ·) (GenContFract.genGaussMeasure (m : ℝ)) =
      thetaGaussMeasure m := by
  have hθpos : 0 < thetaParam m := thetaParam_pos hm
  have hθ0 : thetaParam m ≠ 0 := hθpos.ne'
  have hmeas_mul : Measurable (thetaParam m * ·) := measurable_const_mul _
  have hmeas_dens : Measurable (thetaGaussDensity m) := by
    have heq : thetaGaussDensity m = fun x ↦
        (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / (1 + thetaParam m * x)) :=
      funext (thetaGaussDensity_def m)
    rw [heq]
    exact measurable_const.mul
      (measurable_const.div (measurable_const.add (measurable_const.mul measurable_id)))
  ext A hA
  rw [Measure.map_apply hmeas_mul hA, GenContFract.genGaussMeasure_def,
    withDensity_apply _ (hmeas_mul hA), ← lintegral_indicator (hmeas_mul hA),
    thetaGaussMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA]
  have hind : ((thetaParam m * ·) ⁻¹' A).indicator
      (fun y ↦ ENNReal.ofReal (GenContFract.genGaussDensity (m : ℝ) y)) =
      fun y ↦ A.indicator (fun x ↦ ENNReal.ofReal (thetaParam m * thetaGaussDensity m x))
        (thetaParam m * y) := by
    ext y
    by_cases hy : thetaParam m * y ∈ A
    · simp only [mem_preimage, hy, indicator_of_mem, thetaGaussDensity_mul_eq hm y]
    · simp [mem_preimage, hy]
  have hmul_ind : (fun x ↦ ENNReal.ofReal (thetaParam m)⁻¹ *
      A.indicator (fun x ↦ ENNReal.ofReal (thetaParam m * thetaGaussDensity m x)) x) =
      A.indicator (fun x ↦ ENNReal.ofReal (thetaGaussDensity m x)) := by
    ext x
    by_cases hx : x ∈ A
    · simp only [hx, indicator_of_mem, ← ENNReal.ofReal_mul (inv_pos.mpr hθpos).le]
      congr 1; field_simp [hθ0]
    · simp [hx]
  rw [hind, ← lintegral_map (Measurable.indicator (hmeas_dens.const_mul _).ennreal_ofReal hA)
      hmeas_mul,
    map_mul_thetaParam_volume hm, thetaLebesgueMeasure_def, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (Measurable.indicator (hmeas_dens.const_mul _).ennreal_ofReal hA),
    hmul_ind]

/-- Rescaling pushforward of `thetaGaussMeasure m` under `· / thetaParam m` to
`GenContFract.genGaussMeasure (m : ℝ)`. -/
theorem map_div_thetaParam_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m) :
    Measure.map (· / thetaParam m) (thetaGaussMeasure m) =
      GenContFract.genGaussMeasure (m : ℝ) := by
  have hθ0 : thetaParam m ≠ 0 := thetaParam_ne_zero hm
  rw [← map_mul_thetaParam_genGaussMeasure hm,
    Measure.map_map (f := (thetaParam m * ·)) (g := (· / thetaParam m))
      (measurable_id.div_const _) (measurable_const_mul _)]
  have hcomp : ((· / thetaParam m) ∘ (thetaParam m * ·)) = id := by
    ext y; simp [hθ0]
  rw [hcomp, Measure.map_id]

/-- For `1 ≤ m`, `thetaLebesgueMeasure m` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_thetaLebesgueMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (thetaLebesgueMeasure m) := by
  refine ⟨?_⟩
  rw [← map_mul_thetaParam_volume hm,
    Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- For `1 ≤ m`, `thetaGaussMeasure m` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (thetaGaussMeasure m) := by
  have hP := GenContFract.isProbabilityMeasure_genGaussMeasure (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
  refine ⟨?_⟩
  rw [← map_mul_thetaParam_genGaussMeasure hm,
    Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ, measure_univ]

/-- Exact invariance of `thetaGaussMeasure m` under `thetaMap m` for every `1 ≤ m`. -/
theorem measurePreserving_thetaMap {m : ℕ} (hm : 1 ≤ m) :
    MeasurePreserving (thetaMap m) (thetaGaussMeasure m) (thetaGaussMeasure m) := by
  have hdiv : MeasurePreserving (· / thetaParam m) (thetaGaussMeasure m)
      (GenContFract.genGaussMeasure (m : ℝ)) :=
    ⟨measurable_id.div_const _, map_div_thetaParam_thetaGaussMeasure hm⟩
  have hgen := GenContFract.measurePreserving_genGaussMap hm
  have hmul : MeasurePreserving (thetaParam m * ·)
      (GenContFract.genGaussMeasure (m : ℝ)) (thetaGaussMeasure m) :=
    ⟨measurable_const_mul _, map_mul_thetaParam_genGaussMeasure hm⟩
  have hcomp : thetaMap m =
      (thetaParam m * ·) ∘ GenContFract.genGaussMap (m : ℝ) ∘ (· / thetaParam m) := by
    ext x; exact thetaMap_eq_mul_genGaussMap_div hm x
  rw [hcomp]; exact hmul.comp (hgen.comp hdiv)

/-- Every iterate `(thetaMap m)^[n]` preserves `thetaGaussMeasure m` for `1 ≤ m`. -/
theorem measurePreserving_iterate_thetaMap {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    MeasurePreserving ((thetaMap m)^[n]) (thetaGaussMeasure m) (thetaGaussMeasure m) :=
  (measurePreserving_thetaMap hm).iterate n

private lemma thetaLebesgueMeasure_compl_Icc (m : ℕ) :
    thetaLebesgueMeasure m (Icc 0 (thetaParam m))ᶜ = 0 := by
  rw [thetaLebesgueMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero]

private lemma thetaGaussMeasure_compl_Icc (m : ℕ) :
    thetaGaussMeasure m (Icc 0 (thetaParam m))ᶜ = 0 := by
  rw [thetaGaussMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

private lemma thetaLebesgueMeasure_le_mul_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m) :
    thetaLebesgueMeasure m ≤
      ENNReal.ofReal (((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2)) •
        thetaGaussMeasure m := by
  have hθpos : 0 < thetaParam m := thetaParam_pos hm
  have hLpos : 0 < Real.log (1 + (thetaParam m) ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_pos hθpos])
  have hcpos : 0 < ((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2) := by positivity
  rw [Measure.le_iff]
  intro A hA
  rw [thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
    smul_apply, smul_eq_mul, thetaGaussMeasure_def, withDensity_apply _ hA]
  have hconst : ENNReal.ofReal (thetaParam m)⁻¹ * volume (A ∩ Icc 0 (thetaParam m)) =
      ENNReal.ofReal (((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2)) *
        ∫⁻ _ in A, ENNReal.ofReal ((((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ *
          (thetaParam m)⁻¹) ∂(volume.restrict (Icc 0 (thetaParam m))) := by
    rw [setLIntegral_const, Measure.restrict_apply hA, ← mul_assoc, ← ENNReal.ofReal_mul hcpos.le]
    congr 2
    rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
  rw [hconst]
  refine mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' hA ?_) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx _
  refine ENNReal.ofReal_le_ofReal ?_
  have h1x : 1 + thetaParam m * x ≤ 1 + (thetaParam m) ^ 2 := by
    have hmul : thetaParam m * x ≤ thetaParam m * thetaParam m :=
      mul_le_mul_of_nonneg_left hx.2 hθpos.le
    linarith [sq (thetaParam m)]
  have h1x_pos : 0 < 1 + thetaParam m * x := by linarith [mul_nonneg hθpos.le hx.1]
  have hm1_eq : ((m : ℝ) + 1) * thetaParam m = (1 + (thetaParam m) ^ 2) * (thetaParam m)⁻¹ := by
    calc
      ((m : ℝ) + 1) * thetaParam m = (m : ℝ) * thetaParam m + thetaParam m := by ring
      _ = (thetaParam m)⁻¹ + (thetaParam m) ^ 2 * (thetaParam m)⁻¹ := by
        rw [natCast_mul_thetaParam_eq_inv hm, sq, mul_assoc, mul_inv_cancel₀ hθpos.ne', mul_one]
      _ = (1 + (thetaParam m) ^ 2) * (thetaParam m)⁻¹ := by ring
  calc
    (((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m)⁻¹
        = (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (((m : ℝ) + 1) * thetaParam m)⁻¹ := by
          rw [mul_inv, mul_inv]; ring
    _ = (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / (1 + (thetaParam m) ^ 2)) := by
        rw [hm1_eq, mul_inv, inv_inv]; ring
    _ ≤ (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / (1 + thetaParam m * x)) := by
        gcongr
    _ = thetaGaussDensity m x := (thetaGaussDensity_def m x).symm

private lemma thetaGaussMeasure_le_mul_thetaLebesgueMeasure {m : ℕ} (hm : 1 ≤ m) :
    thetaGaussMeasure m ≤
      ENNReal.ofReal ((m : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ •
        thetaLebesgueMeasure m := by
  have hθpos : 0 < thetaParam m := thetaParam_pos hm
  have hLpos : 0 < Real.log (1 + (thetaParam m) ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_pos hθpos])
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcpos : 0 < (m : ℝ) * Real.log (1 + (thetaParam m) ^ 2) := by positivity
  rw [Measure.le_iff]
  intro A hA
  rw [thetaGaussMeasure_def, withDensity_apply _ hA, smul_apply, smul_eq_mul,
    thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have hconst : ENNReal.ofReal ((m : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ *
      (ENNReal.ofReal (thetaParam m)⁻¹ * volume (A ∩ Icc 0 (thetaParam m))) =
      ∫⁻ _ in A, ENNReal.ofReal (((m : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ *
        (thetaParam m)⁻¹) ∂(volume.restrict (Icc 0 (thetaParam m))) := by
    rw [setLIntegral_const, Measure.restrict_apply hA, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hcpos.le)]
  rw [hconst]
  refine setLIntegral_mono_ae' hA ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx _
  refine ENNReal.ofReal_le_ofReal ?_
  have h1x : 1 ≤ 1 + thetaParam m * x := by linarith [mul_nonneg hθpos.le hx.1]
  calc
    thetaGaussDensity m x
        = (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / (1 + thetaParam m * x)) :=
          thetaGaussDensity_def m x
    _ ≤ (Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m / 1) := by gcongr
    _ = ((m : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹ * (thetaParam m)⁻¹ := by
        rw [div_one, ← natCast_mul_thetaParam_eq_inv hm]
        field_simp [hmpos.ne', hLpos.ne', hθpos.ne']

/-- Sharp lower equivalence bound between $\lambda_\theta$ and $\gamma_\theta$:
for `1 ≤ m` and `A : Set ℝ`,
`thetaLebesgueMeasure m A / ENNReal.ofReal (((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2))`
is at most `thetaGaussMeasure m A`. -/
theorem thetaLebesgueMeasure_div_le_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m) (A : Set ℝ) :
    thetaLebesgueMeasure m A /
        ENNReal.ofReal (((m : ℝ) + 1) * Real.log (1 + (thetaParam m) ^ 2)) ≤
      thetaGaussMeasure m A := by
  have hle := thetaLebesgueMeasure_le_mul_thetaGaussMeasure hm A
  rw [smul_apply, smul_eq_mul, mul_comm] at hle
  exact ENNReal.div_le_of_le_mul hle

/-- Sharp upper equivalence bound between $\gamma_\theta$ and $\lambda_\theta$:
for `1 ≤ m` and `A : Set ℝ`, `thetaGaussMeasure m A` is at most
`thetaLebesgueMeasure m A / ENNReal.ofReal ((m : ℝ) * Real.log (1 + (thetaParam m) ^ 2))`. -/
theorem thetaGaussMeasure_le_thetaLebesgueMeasure_div {m : ℕ} (hm : 1 ≤ m) (A : Set ℝ) :
    thetaGaussMeasure m A ≤
      thetaLebesgueMeasure m A /
        ENNReal.ofReal ((m : ℝ) * Real.log (1 + (thetaParam m) ^ 2)) := by
  have hLpos : 0 < Real.log (1 + (thetaParam m) ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_pos (thetaParam_pos hm)])
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcpos : 0 < (m : ℝ) * Real.log (1 + (thetaParam m) ^ 2) := by positivity
  have hle := thetaGaussMeasure_le_mul_thetaLebesgueMeasure hm A
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_inv_of_pos hcpos, mul_comm, ← div_eq_mul_inv] at hle
  exact hle

/-- Mutual absolute continuity: `thetaLebesgueMeasure m ≪ thetaGaussMeasure m` for `1 ≤ m`. -/
theorem absolutelyContinuous_thetaLebesgue_thetaGauss {m : ℕ} (hm : 1 ≤ m) :
    thetaLebesgueMeasure m ≪ thetaGaussMeasure m := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hle := thetaLebesgueMeasure_div_le_thetaGaussMeasure hm s
  rw [hs, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hle
  exact hle.resolve_right ENNReal.ofReal_ne_top

/-- Mutual absolute continuity: `thetaGaussMeasure m ≪ thetaLebesgueMeasure m` for `1 ≤ m`. -/
theorem absolutelyContinuous_thetaGauss_thetaLebesgue {m : ℕ} (hm : 1 ≤ m) :
    thetaGaussMeasure m ≪ thetaLebesgueMeasure m := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hle := thetaGaussMeasure_le_thetaLebesgueMeasure_div hm s
  rw [hs, ENNReal.zero_div, nonpos_iff_eq_zero] at hle
  exact hle

private lemma thetaLebesgueMeasure_eq_zero_of_countable {m : ℕ} {S : Set ℝ}
    (hS : S.Countable) : thetaLebesgueMeasure m S = 0 := by
  rw [thetaLebesgueMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc,
    measure_mono_null inter_subset_left (hS.measure_zero volume), mul_zero]

private lemma thetaLebesgueMeasure_eq_one_of_diff_countable {m : ℕ} (hm : 1 ≤ m) {S C : Set ℝ}
    (hS : MeasurableSet S) (hC : C.Countable) (hsub : Sᶜ ⊆ (Icc 0 (thetaParam m))ᶜ ∪ C) :
    thetaLebesgueMeasure m S = 1 := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hcompl : thetaLebesgueMeasure m Sᶜ = 0 :=
    measure_mono_null hsub <| measure_union_null (thetaLebesgueMeasure_compl_Icc m)
      (thetaLebesgueMeasure_eq_zero_of_countable hC)
  exact (prob_compl_eq_zero_iff hS).mp hcompl

private lemma thetaGaussMeasure_eq_one_of_diff_countable {m : ℕ} (hm : 1 ≤ m) {S C : Set ℝ}
    (hS : MeasurableSet S) (hC : C.Countable) (hsub : Sᶜ ⊆ (Icc 0 (thetaParam m))ᶜ ∪ C) :
    thetaGaussMeasure m S = 1 := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hnull : thetaGaussMeasure m C = 0 :=
    absolutelyContinuous_thetaGauss_thetaLebesgue hm (thetaLebesgueMeasure_eq_zero_of_countable hC)
  have hcompl : thetaGaussMeasure m Sᶜ = 0 :=
    measure_mono_null hsub <| measure_union_null (thetaGaussMeasure_compl_Icc m) hnull
  exact (prob_compl_eq_zero_iff hS).mp hcompl

private lemma thetaIrrationalSet_diff_subset_countable {m : ℕ} (hm : 1 ≤ m) :
    (thetaIrrationalSet m)ᶜ ⊆
      (Icc 0 (thetaParam m))ᶜ ∪
        ({0, thetaParam m} ∪ Set.range (fun q : ℚ ↦ thetaParam m * (q : ℝ))) := by
  intro x hx
  by_cases hxIcc : x ∈ Icc 0 (thetaParam m)
  · right
    by_cases hx0 : x = 0
    · exact Or.inl (Or.inl hx0)
    by_cases hxθ : x = thetaParam m
    · exact Or.inl (Or.inr hxθ)
    have hxIoo : x ∈ Ioo 0 (thetaParam m) :=
      ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hxθ⟩
    have hnot : ¬ Irrational (x / thetaParam m) := fun hirr ↦ hx ⟨hxIoo, hirr⟩
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot
    refine Or.inr ⟨q, ?_⟩
    dsimp only
    rw [← hq, mul_div_cancel₀ x (thetaParam_ne_zero hm)]
  · exact Or.inl hxIcc

private lemma paperIrrationalSet_diff_subset_countable (m : ℕ) :
    (paperIrrationalSet m)ᶜ ⊆
      (Icc 0 (thetaParam m))ᶜ ∪ ({0, thetaParam m} ∪ Set.range (Rat.cast : ℚ → ℝ)) := by
  intro x hx
  by_cases hxIcc : x ∈ Icc 0 (thetaParam m)
  · right
    by_cases hx0 : x = 0
    · exact Or.inl (Or.inl hx0)
    by_cases hxθ : x = thetaParam m
    · exact Or.inl (Or.inr hxθ)
    have hxIoo : x ∈ Ioo 0 (thetaParam m) :=
      ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hxθ⟩
    have hnot : ¬ Irrational x := fun hirr ↦ hx ⟨hxIoo, hirr⟩
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot
    exact Or.inr ⟨q, hq.symm⟩
  · exact Or.inl hxIcc

/-- For `1 ≤ m`, `thetaIrrationalSet m` has full `thetaLebesgueMeasure m` equal to `1`. -/
theorem thetaLebesgueMeasure_thetaIrrationalSet_eq_one {m : ℕ} (hm : 1 ≤ m) :
    thetaLebesgueMeasure m (thetaIrrationalSet m) = 1 :=
  thetaLebesgueMeasure_eq_one_of_diff_countable hm (measurableSet_thetaIrrationalSet m)
    (((Set.countable_singleton 0).union (Set.countable_singleton _)).union
      (Set.countable_range _))
    (thetaIrrationalSet_diff_subset_countable hm)

/-- For `1 ≤ m`, `thetaIrrationalSet m` has full `thetaGaussMeasure m` equal to `1`. -/
theorem thetaGaussMeasure_thetaIrrationalSet_eq_one {m : ℕ} (hm : 1 ≤ m) :
    thetaGaussMeasure m (thetaIrrationalSet m) = 1 :=
  thetaGaussMeasure_eq_one_of_diff_countable hm (measurableSet_thetaIrrationalSet m)
    (((Set.countable_singleton 0).union (Set.countable_singleton _)).union
      (Set.countable_range _))
    (thetaIrrationalSet_diff_subset_countable hm)

/-- For `1 ≤ m`, `paperIrrationalSet m` has full `thetaLebesgueMeasure m` equal to `1`. -/
theorem thetaLebesgueMeasure_paperIrrationalSet_eq_one {m : ℕ} (hm : 1 ≤ m) :
    thetaLebesgueMeasure m (paperIrrationalSet m) = 1 :=
  thetaLebesgueMeasure_eq_one_of_diff_countable hm (measurableSet_paperIrrationalSet m)
    (((Set.countable_singleton 0).union (Set.countable_singleton _)).union
      (Set.countable_range _))
    (paperIrrationalSet_diff_subset_countable m)

/-- For `1 ≤ m`, `paperIrrationalSet m` has full `thetaGaussMeasure m` equal to `1`. -/
theorem thetaGaussMeasure_paperIrrationalSet_eq_one {m : ℕ} (hm : 1 ≤ m) :
    thetaGaussMeasure m (paperIrrationalSet m) = 1 :=
  thetaGaussMeasure_eq_one_of_diff_countable hm (measurableSet_paperIrrationalSet m)
    (((Set.countable_singleton 0).union (Set.countable_singleton _)).union
      (Set.countable_range _))
    (paperIrrationalSet_diff_subset_countable m)

/-- Counterexample to the source preprint's unscaled lower equivalence bound (Section 5, line 874):
at `m = 2` and `A = Icc 0 (thetaParam 2)`,
`gamma_2(A) = 1 < lambda_2(A) / ((1 + theta_2^2) * log(1 + theta_2^2))`. -/
theorem erratum_equivalence_bound_counterexample :
    thetaGaussMeasure 2 (Icc 0 (thetaParam 2)) <
      thetaLebesgueMeasure 2 (Icc 0 (thetaParam 2)) /
        ENNReal.ofReal ((1 + (thetaParam 2) ^ 2) * Real.log (1 + (thetaParam 2) ^ 2)) := by
  have hm : (1 : ℕ) ≤ 2 := by norm_num
  have hP_lam := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hP_gam := isProbabilityMeasure_thetaGaussMeasure hm
  have hlam : thetaLebesgueMeasure 2 (Icc 0 (thetaParam 2)) = 1 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).mp (thetaLebesgueMeasure_compl_Icc 2)
  have hgam : thetaGaussMeasure 2 (Icc 0 (thetaParam 2)) = 1 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).mp (thetaGaussMeasure_compl_Icc 2)
  rw [hgam, hlam]
  have hsq : (thetaParam 2) ^ 2 = 1 / 2 := by simpa using thetaParam_sq 2
  have hlog_pos : 0 < Real.log (1 + (thetaParam 2) ^ 2) := by
    rw [hsq]; exact Real.log_pos (by norm_num)
  have hlog_lt : Real.log (1 + (thetaParam 2) ^ 2) < 1 / 2 := by
    rw [hsq]
    have hlt := Real.log_lt_sub_one_of_pos (x := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have h1sq_pos : 0 < 1 + (thetaParam 2) ^ 2 := by positivity
  have hden_pos : 0 < (1 + (thetaParam 2) ^ 2) * Real.log (1 + (thetaParam 2) ^ 2) :=
    mul_pos h1sq_pos hlog_pos
  have hden_lt : (1 + (thetaParam 2) ^ 2) * Real.log (1 + (thetaParam 2) ^ 2) < 1 := by
    rw [hsq] at hlog_lt ⊢; nlinarith
  have hlt_enn :
      ENNReal.ofReal ((1 + (thetaParam 2) ^ 2) * Real.log (1 + (thetaParam 2) ^ 2)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hden_lt
  have hne0 :
      ENNReal.ofReal ((1 + (thetaParam 2) ^ 2) * Real.log (1 + (thetaParam 2) ^ 2)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hden_pos
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl hne0) (Or.inr one_ne_zero)).mpr
    (by simpa using hlt_enn)

end Measures

end Papers.arxiv_2309_12654.ThetaExpansion
