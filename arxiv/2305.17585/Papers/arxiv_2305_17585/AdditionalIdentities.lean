module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic
public import Papers.arxiv_2305_17585.MultisectionCore
public import Papers.arxiv_2305_17585.MultisectionConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9: Additional Gamma and Digamma Identities

Formalization of Section 9 of C. Vignat and M. Milgram,
*A curious multisection identity by index factorization* (`arXiv:2305.17585`, lines 1609–1713),
built on `MultisectionConvergence` and
`PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic`, under standard Lean axioms.

## Main declarations and source correspondence

- `\eqref{DissectId}` (lines 1612–1614): `dissection_id`.
- Proposition 9.1 (lines 1616–1679):
  - `gammaRatioF`, `gammaRatioF_def`, `gammaRatioF_apply` (line 1619).
  - `hasProd_gammaRatioF` (line 1628).
  - `prop9_1`, `prop9_1_explicit` (line 1623, `\eqref{P9p1}` at line 1642).
  - `prop9_1_real` (`\eqref{P9p1a}`, line 1647).
  - `gammaRatioF_zero`, `gammaRatioF_neg_half`, `prop9_1_neg_half_literal_counterexample`
    (line 1652).
  - `hasProd_cosh_div_two_pow`, `hasProd_cosh_div_two_pow_real` (line 1656, Hansen Eq. (92.1.3)).
  - `prop9_1_sum_real`, `prop9_1_sum_complex` (`\eqref{P9p1b}`, lines 1661–1665).
  - `prop9_1_digamma_re` (`\eqref{P9a}`, lines 1668–1671) and
    `prop9_1_digamma_im` (`\eqref{P9b}`, lines 1676–1678).
- Proposition 9.2 (lines 1680–1712):
  - `gammaRatioG`, `gammaRatioG_def`, `gammaRatioG_apply` (line 1683).
  - `hasProd_gammaRatioG` (line 1694), `gammaRatioG_eq_gammaRatioF`.
  - `prop9_2_repaired`, `prop9_2_repaired_explicit` (repaired lines 1687, 1708–1712).
  - `prop9_2_literal_not_multipliable`, `prop9_2_literal_counterexample` (refuting literal
    line 1687).

## Formalization Notes

- Proposition 9.1 (line 1652): the source prints `f(-1/2, z) = 1 / cosh(π z)` instead of
  `cosh(π z)` (while immediately using the correct value `cosh(π z / 2^{j+1})` on line 1656).
  Refuted at `z = 1` by `prop9_1_neg_half_literal_counterexample` and corrected in
  `gammaRatioF_neg_half`.
- Proposition 9.2 (lines 1687, 1701–1712): dividing the dissected quadratic denominator by
  `2^{2j+2}` yields linear coefficient `a / 2^j - 1 = 2 * (a / 2^{j+1} - 1/2)` and constant
  term `1/4 - a / 2^{j+1} + b / 2^{2j+2}`; the source drops the factor of `2` in `2 ã n` and
  writes `1` instead of `1/4`. Refuted at `(a, b, z) = (0, 1, -1)` (where every literal factor
  is real and `≥ 2`, so the literal product diverges) by `prop9_2_literal_not_multipliable` and
  `prop9_2_literal_counterexample`, and repaired in `prop9_2_repaired` and
  `prop9_2_repaired_explicit`.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter Finset PaperLib
open scoped Topology

/-! ### Dissection Identity -/

section Dissection

/-- Base-2 dissection identity for infinite products: every positive integer has a unique
representation `(2 * n + 1) * 2 ^ j` with `j, n : ℕ`, so an unconditionally convergent infinite
product over `m + 1` rearranges to the double product over `(j, n)`. -/
theorem dissection_id {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] [RegularSpace M] {a : ℕ → M} {P : M}
    (ha : HasProd (fun m : ℕ ↦ a (m + 1)) P) :
    HasProd (fun p : ℕ × ℕ ↦ a ((2 * p.2 + 1) * 2 ^ p.1)) P := by
  have h := (hasProd_odd_times_base_pow (b := 2) le_rfl ha).2
  refine h.congr_fun fun p ↦ ?_
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.prod_singleton]
  congr 2

end Dissection

/-! ### Proposition 9.1: Gamma Ratio Products and Digamma Sums -/

section Proposition9_1

/-- The Gamma-ratio function `f(a, z) = Γ(a + 1)² / (Γ(a + 1 - i z) Γ(a + 1 + i z))`. -/
noncomputable def gammaRatioF (a z : ℂ) : ℂ :=
  Complex.Gamma (a + 1) ^ 2 /
    (Complex.Gamma (a + 1 - Complex.I * z) * Complex.Gamma (a + 1 + Complex.I * z))

/-- Unapplied definitional equation for `gammaRatioF`. -/
theorem gammaRatioF_def : gammaRatioF = fun a z ↦
    Complex.Gamma (a + 1) ^ 2 /
      (Complex.Gamma (a + 1 - Complex.I * z) * Complex.Gamma (a + 1 + Complex.I * z)) := by
  rfl

/-- Applied definitional equation for `gammaRatioF`. -/
@[simp]
theorem gammaRatioF_apply (a z : ℂ) :
    gammaRatioF a z = Complex.Gamma (a + 1) ^ 2 /
      (Complex.Gamma (a + 1 - Complex.I * z) * Complex.Gamma (a + 1 + Complex.I * z)) := by
  rfl

private lemma hasProd_zero_of_exists_eq_zero {ι : Type*} {f : ι → ℂ}
    (h : ∃ i, f i = 0) : HasProd f 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := h
  rw [HasProd]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ({i₀} : Finset ι)] with s hs
  exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self i₀)) hi₀).symm

private lemma hasProd_ofReal_iff {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (h : HasProd (fun i : ι ↦ (f i : ℂ)) (a : ℂ)) : HasProd f a := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp h
  change Tendsto (fun s : Finset ι ↦ (∏ i ∈ s, (f i : ℂ)).re) _ (𝓝 (a : ℂ).re) at ht
  simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using ht

/-- Infinite product representation of `gammaRatioF`: for `a, z : ℂ` with `m + 1 + a ≠ 0`
for all `m : ℕ`, `∏_{m ≥ 1} (1 + (z / (m + a))²) = f(a, z)`. -/
theorem hasProd_gammaRatioF {a : ℂ} (z : ℂ) (ha : ∀ m : ℕ, (m : ℂ) + 1 + a ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + (z / ((m : ℂ) + 1 + a)) ^ 2) (gammaRatioF a z) := by
  by_cases hzero : ∃ m : ℕ, a + 1 + Complex.I * z = -(m : ℂ) ∨ a + 1 - Complex.I * z = -(m : ℂ)
  · obtain ⟨m, hm | hm⟩ := hzero
    · have hG0 : Complex.Gamma (a + 1 + Complex.I * z) = 0 := by
        rw [hm]; exact Complex.Gamma_neg_nat_eq_zero m
      have hF0 : gammaRatioF a z = 0 := by
        rw [gammaRatioF_apply, hG0, mul_zero, div_zero]
      rw [hF0]
      refine hasProd_zero_of_exists_eq_zero ⟨m, ?_⟩
      have hma : (m : ℂ) + 1 + a = -(Complex.I * z) := by linear_combination hm
      have hma_ne : (m : ℂ) + 1 + a ≠ 0 := ha m
      rw [div_pow, one_add_div (pow_ne_zero 2 hma_ne), hma, neg_sq, mul_pow, Complex.I_sq,
        show (-1 : ℂ) * z ^ 2 + z ^ 2 = 0 by ring, zero_div]
    · have hG0 : Complex.Gamma (a + 1 - Complex.I * z) = 0 := by
        rw [hm]; exact Complex.Gamma_neg_nat_eq_zero m
      have hF0 : gammaRatioF a z = 0 := by
        rw [gammaRatioF_apply, hG0, zero_mul, div_zero]
      rw [hF0]
      refine hasProd_zero_of_exists_eq_zero ⟨m, ?_⟩
      have hma : (m : ℂ) + 1 + a = Complex.I * z := by linear_combination hm
      have hma_ne : (m : ℂ) + 1 + a ≠ 0 := ha m
      rw [div_pow, one_add_div (pow_ne_zero 2 hma_ne), hma, mul_pow, Complex.I_sq,
        show (-1 : ℂ) * z ^ 2 + z ^ 2 = 0 by ring, zero_div]
  · push Not at hzero
    let u : Bool → ℂ := fun b ↦ if b then a + Complex.I * z else a - Complex.I * z
    let v : Bool → ℂ := fun _ ↦ a
    have hsum : ∑ i : Bool, u i = ∑ i : Bool, v i := by simp [u, v]; ring
    have hu : ∀ i (m : ℕ), u i + ((m : ℂ) + 1) ≠ 0 := fun i m h0 ↦ by
      cases i
      · simp only [u, Bool.false_eq_true, ↓reduceIte] at h0
        exact (hzero m).2 (by linear_combination h0)
      · simp only [u, ↓reduceIte] at h0
        exact (hzero m).1 (by linear_combination h0)
    have hv : ∀ i (m : ℕ), v i + ((m : ℂ) + 1) ≠ 0 := fun _ m h0 ↦
      ha m (by simp only [v] at h0; linear_combination h0)
    have hprod := Complex.hasProd_prod_one_add_div_eq_gamma hsum hu hv
    have hcongr : ∀ m : ℕ, 1 + (z / ((m : ℂ) + 1 + a)) ^ 2 =
        (∏ i : Bool, (1 + u i / ((m : ℂ) + 1))) /
          (∏ i : Bool, (1 + v i / ((m : ℂ) + 1))) := fun m ↦ by
      have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      have hma : (m : ℂ) + 1 + a ≠ 0 := ha m
      simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true]
      have hnum : (1 + (a + Complex.I * z) / ((m : ℂ) + 1)) *
            (1 + (a - Complex.I * z) / ((m : ℂ) + 1)) =
          (((m : ℂ) + 1 + a) ^ 2 + z ^ 2) / ((m : ℂ) + 1) ^ 2 := by
        rw [show (1 + (a + Complex.I * z) / ((m : ℂ) + 1)) *
              (1 + (a - Complex.I * z) / ((m : ℂ) + 1)) =
            (((m : ℂ) + 1 + a) ^ 2 - Complex.I ^ 2 * z ^ 2) / ((m : ℂ) + 1) ^ 2 by
          field_simp [hm1]; ring, Complex.I_sq]
        ring
      have hden : (1 + a / ((m : ℂ) + 1)) * (1 + a / ((m : ℂ) + 1)) =
          ((m : ℂ) + 1 + a) ^ 2 / ((m : ℂ) + 1) ^ 2 := by
        field_simp [hm1]
      rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 2 hm1),
        div_pow, one_add_div (pow_ne_zero 2 hma)]
    have hlim : ∏ i : Bool, Complex.Gamma (v i + 1) / Complex.Gamma (u i + 1) =
        gammaRatioF a z := by
      simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true, gammaRatioF_apply,
        show a + Complex.I * z + 1 = a + 1 + Complex.I * z by ring,
        show a - Complex.I * z + 1 = a + 1 - Complex.I * z by ring,
        div_mul_div_comm, ← sq]
      rw [mul_comm (Complex.Gamma (a + 1 + Complex.I * z))]
    rw [hlim] at hprod
    exact hprod.congr_fun hcongr

private lemma add_one_add_div_two_pow_sub_half_ne_zero {a : ℂ}
    (ha : ∀ m : ℕ, (m : ℂ) + 1 + a ≠ 0) (j n : ℕ) :
    (n : ℂ) + 1 + (a / (2 : ℂ) ^ (j + 1) - 1 / 2) ≠ 0 := by
  intro h0
  have h2 : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm := ha ((2 * n + 1) * 2 ^ j - 1)
  have hpos : 0 < (2 * n + 1) * 2 ^ j := by positivity
  have hcast : (((((2 * n + 1) * 2 ^ j - 1 : ℕ) : ℂ) + 1)) =
      (2 * (n : ℂ) + 1) * (2 : ℂ) ^ j := by
    have hnat : ((2 * n + 1) * 2 ^ j - 1) + 1 = (2 * n + 1) * 2 ^ j :=
      Nat.sub_add_cancel hpos
    exact_mod_cast hnat
  apply hm
  rw [hcast]
  have hmul := congrArg (· * (2 : ℂ) ^ (j + 1)) h0
  rw [zero_mul] at hmul
  have hpow : (2 : ℂ) ^ (j + 1) = 2 * (2 : ℂ) ^ j := by rw [pow_succ']
  have hlin : ((n : ℂ) + 1 + (a / (2 : ℂ) ^ (j + 1) - 1 / 2)) * (2 : ℂ) ^ (j + 1) =
      (2 * (n : ℂ) + 1) * (2 : ℂ) ^ j + a := by
    field_simp [h2]
    rw [hpow]
    ring
  rw [← hlin]
  exact hmul

/-- Proposition 9.1: infinite product multisection identity for `gammaRatioF`,
`∏_{j ≥ 0} f(a / 2^{j+1} - 1/2, z / 2^{j+1}) = f(a, z)`. -/
theorem prop9_1 {a : ℂ} (z : ℂ) (ha : ∀ m : ℕ, (m : ℂ) + 1 + a ≠ 0) :
    HasProd
      (fun j : ℕ ↦ gammaRatioF (a / (2 : ℂ) ^ (j + 1) - 1 / 2) (z / (2 : ℂ) ^ (j + 1)))
      (gammaRatioF a z) := by
  have hprod := hasProd_gammaRatioF z ha
  have hdis := dissection_id (a := fun k : ℕ ↦ 1 + (z / ((k : ℂ) + a)) ^ 2) <| by
    simpa only [Nat.cast_add, Nat.cast_one] using hprod
  refine hdis.prod_fiberwise fun j ↦ ?_
  have hfib := hasProd_gammaRatioF (z / (2 : ℂ) ^ (j + 1))
    (add_one_add_div_two_pow_sub_half_ne_zero ha j)
  refine hfib.congr_fun fun n ↦ ?_
  have h2 : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  congr 2
  have hden : ((n : ℂ) + 1 + (a / (2 : ℂ) ^ (j + 1) - 1 / 2)) * (2 : ℂ) ^ (j + 1) =
      (((2 * n + 1) * 2 ^ j : ℕ) : ℂ) + a := by
    push_cast
    field_simp [h2]
    rw [pow_succ']
    ring
  rw [← hden, div_div, mul_comm ((2 : ℂ) ^ (j + 1))]

/-- Explicit Gamma-function form of Proposition 9.1 (`\eqref{P9p1}`). -/
theorem prop9_1_explicit {a : ℂ} (z : ℂ) (ha : ∀ m : ℕ, (m : ℂ) + 1 + a ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        Complex.Gamma (a / (2 : ℂ) ^ (j + 1) + 1 / 2) ^ 2 /
          (Complex.Gamma
              (a / (2 : ℂ) ^ (j + 1) + 1 / 2 - Complex.I * (z / (2 : ℂ) ^ (j + 1))) *
            Complex.Gamma
              (a / (2 : ℂ) ^ (j + 1) + 1 / 2 + Complex.I * (z / (2 : ℂ) ^ (j + 1)))))
      (Complex.Gamma (a + 1) ^ 2 /
        (Complex.Gamma (a + 1 - Complex.I * z) * Complex.Gamma (a + 1 + Complex.I * z))) := by
  have h := prop9_1 z ha
  rw [gammaRatioF_apply] at h
  refine h.congr_fun fun j ↦ ?_
  rw [gammaRatioF_apply, show a / (2 : ℂ) ^ (j + 1) - 1 / 2 + 1 =
    a / (2 : ℂ) ^ (j + 1) + 1 / 2 by ring]

private lemma gammaRatioF_ofReal (u y : ℝ) :
    gammaRatioF (u : ℂ) (y : ℂ) =
      ((Real.Gamma (u + 1) ^ 2 /
        ‖Complex.Gamma ((u : ℂ) + 1 + Complex.I * (y : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : (u : ℂ) + 1 - Complex.I * (y : ℂ) =
      starRingEnd ℂ ((u : ℂ) + 1 + Complex.I * (y : ℂ)) := by
    apply Complex.ext <;> simp
  rw [gammaRatioF_apply, hconj, Complex.Gamma_conj, Complex.conj_mul',
    show (u : ℂ) + 1 = ((u + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]

/-- Real modulus form of Proposition 9.1 (`\eqref{P9p1a}`): for real `a, x` with
`m + 1 + a ≠ 0` for all `m : ℕ`,
`∏_{j ≥ 0} Γ(a / 2^{j+1} + 1/2)² / |Γ(a / 2^{j+1} + 1/2 + i x / 2^{j+1})|² =
  Γ(a + 1)² / |Γ(a + 1 + i x)|²`. -/
theorem prop9_1_real {a : ℝ} (x : ℝ) (ha : ∀ m : ℕ, (m : ℝ) + 1 + a ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        Real.Gamma (a / (2 : ℝ) ^ (j + 1) + 1 / 2) ^ 2 /
          ‖Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
            Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ))‖ ^ 2)
      (Real.Gamma (a + 1) ^ 2 /
        ‖Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ))‖ ^ 2) := by
  have haC : ∀ m : ℕ, (m : ℂ) + 1 + (a : ℂ) ≠ 0 := fun m ↦ by exact_mod_cast ha m
  have h := prop9_1 (x : ℂ) haC
  refine hasProd_ofReal_iff ?_
  rw [← gammaRatioF_ofReal]
  refine h.congr_fun fun j ↦ ?_
  have hEq := gammaRatioF_ofReal (a / (2 : ℝ) ^ (j + 1) - 1 / 2) (x / (2 : ℝ) ^ (j + 1))
  rw [show a / (2 : ℝ) ^ (j + 1) - 1 / 2 + 1 = a / (2 : ℝ) ^ (j + 1) + 1 / 2 by ring,
    show ((a / (2 : ℝ) ^ (j + 1) - 1 / 2 : ℝ) : ℂ) + 1 =
      ((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) by push_cast; ring] at hEq
  rw [← hEq]
  congr 1 <;> push_cast <;> rfl

/-- Specialization of `gammaRatioF` at `a = 0`: `f(0, z) = sinh(π z) / (π z)` for `z ≠ 0`. -/
theorem gammaRatioF_zero {z : ℂ} (hz : z ≠ 0) :
    gammaRatioF 0 z = Complex.sinh ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z) := by
  rw [gammaRatioF_apply, zero_add, Complex.Gamma_one, one_pow,
    mul_comm (Complex.Gamma (1 - Complex.I * z)), Complex.gamma_one_add_I_mul_gamma_one_sub hz,
    one_div_div]

/-- Corrected specialization of `gammaRatioF` at `a = -1/2`: `f(-1/2, z) = cosh(π z)` for all
`z : ℂ` (correcting the reciprocal printed in the source). -/
theorem gammaRatioF_neg_half (z : ℂ) :
    gammaRatioF (-1 / 2) z = Complex.cosh ((Real.pi : ℂ) * z) := by
  have hG_half : Complex.Gamma (1 / 2 : ℂ) ^ 2 = (Real.pi : ℂ) := by
    simpa only [add_zero, sub_zero, mul_zero, Complex.cos_zero, div_one, sq] using
      Complex.gamma_one_half_add_mul_gamma_one_half_sub 0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [gammaRatioF_apply, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, hG_half,
    mul_comm (Complex.Gamma (1 / 2 - Complex.I * z)),
    Complex.gamma_one_half_add_I_mul_gamma_one_half_sub z, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ hpi]

/-- Counterexample refuting the literal source formula `f(-1/2, z) = 1 / cosh(π z)`:
at `z = 1`, `f(-1/2, 1) = cosh π > 1 > 1 / cosh π`. -/
theorem prop9_1_neg_half_literal_counterexample :
    gammaRatioF (-1 / 2) 1 ≠ 1 / Complex.cosh ((Real.pi : ℂ) * 1) := by
  rw [gammaRatioF_neg_half 1, mul_one]
  intro h
  have hre := congrArg Complex.re h
  rw [← Complex.ofReal_cosh, Complex.ofReal_re, one_div, ← Complex.ofReal_inv,
    Complex.ofReal_re] at hre
  have hc : 1 < Real.cosh Real.pi := Real.one_lt_cosh.mpr Real.pi_ne_zero
  have hpos : 0 < Real.cosh Real.pi := by linarith
  have hinv : (Real.cosh Real.pi)⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hc))
  linarith

/-- Complex Viète–Hansen hyperbolic cosine product: for `z ≠ 0`,
`∏_{j ≥ 0} cosh(π z / 2^{j+1}) = sinh(π z) / (π z)`. -/
theorem hasProd_cosh_div_two_pow {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun j : ℕ ↦ Complex.cosh ((Real.pi : ℂ) * z / (2 : ℂ) ^ (j + 1)))
      (Complex.sinh ((Real.pi : ℂ) * z) / ((Real.pi : ℂ) * z)) := by
  have ha : ∀ m : ℕ, (m : ℂ) + 1 + 0 ≠ 0 := fun m ↦ by
    rw [add_zero]; exact Nat.cast_add_one_ne_zero m
  have h := prop9_1 z ha
  rw [gammaRatioF_zero hz] at h
  refine h.congr_fun fun j ↦ ?_
  rw [zero_div, zero_sub, ← neg_div, gammaRatioF_neg_half, mul_div_assoc]

/-- Real Viète–Hansen hyperbolic cosine product: for `x ≠ 0`,
`∏_{j ≥ 0} cosh(π x / 2^{j+1}) = sinh(π x) / (π x)`. -/
theorem hasProd_cosh_div_two_pow_real {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun j : ℕ ↦ Real.cosh (Real.pi * x / (2 : ℝ) ^ (j + 1)))
      (Real.sinh (Real.pi * x) / (Real.pi * x)) := by
  refine hasProd_ofReal_iff ?_
  have h := hasProd_cosh_div_two_pow (Complex.ofReal_ne_zero.mpr hx)
  push_cast [Complex.ofReal_cosh, Complex.ofReal_sinh] at h ⊢
  exact h

private lemma add_div_two_pow_add_half_pos {a : ℝ} (ha : -1 < a) (j : ℕ) :
    0 < a / (2 : ℝ) ^ (j + 1) + 1 / 2 := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  rw [div_add_div _ _ hpos.ne' two_ne_zero]
  exact div_pos (by nlinarith) (by positivity)

private lemma complex_gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Real logarithmic sum form of Proposition 9.1 (`\eqref{P9p1b}`): for real `a > -1` and `x`,
the logarithm of `\eqref{P9p1a}` yields an unconditionally convergent series. -/
theorem prop9_1_sum_real {a : ℝ} (x : ℝ) (ha : -1 < a) :
    HasSum
      (fun j : ℕ ↦
        2 * Real.log (Real.Gamma (a / (2 : ℝ) ^ (j + 1) + 1 / 2)) -
          Real.log ‖Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) -
            Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ))‖ -
          Real.log ‖Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
            Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ))‖)
      (Real.log (Real.Gamma (a + 1) ^ 2 /
        ‖Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ))‖ ^ 2)) := by
  have ha_ne : ∀ m : ℕ, (m : ℝ) + 1 + a ≠ 0 := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hprod := prop9_1_real x ha_ne
  let f : ℕ → ℝ := fun j ↦
    Real.Gamma (a / (2 : ℝ) ^ (j + 1) + 1 / 2) ^ 2 /
      ‖Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
        Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ))‖ ^ 2
  set P : ℝ :=
    Real.Gamma (a + 1) ^ 2 / ‖Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ))‖ ^ 2
  have hf_pos : ∀ j : ℕ, 0 < f j := fun j ↦ by
    have hu : 0 < a / (2 : ℝ) ^ (j + 1) + 1 / 2 := add_div_two_pow_add_half_pos ha j
    have hGr : 0 < Real.Gamma (a / (2 : ℝ) ^ (j + 1) + 1 / 2) := Real.Gamma_pos_of_pos hu
    have hGc : Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
        Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ)) ≠ 0 :=
      complex_gamma_ne_zero_of_re_pos <| by
        simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] using hu
    exact div_pos (sq_pos_of_pos hGr) (sq_pos_of_pos (norm_pos_iff.mpr hGc))
  have hP_pos : 0 < P := by
    have hGr : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGc : Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ)) ≠ 0 :=
      complex_gamma_ne_zero_of_re_pos (by simp; linarith)
    exact div_pos (sq_pos_of_pos hGr) (sq_pos_of_pos (norm_pos_iff.mpr hGc))
  have hlog : HasSum (fun j : ℕ ↦ Real.log (f j)) (Real.log P) := by
    rw [HasSum]
    have ht := (Real.continuousAt_log hP_pos.ne').tendsto.comp hprod
    refine ht.congr fun s ↦ ?_
    simp only [Function.comp_def]
    exact Real.log_prod fun j _ ↦ (hf_pos j).ne'
  refine hlog.congr_fun fun j ↦ ?_
  have hu : 0 < a / (2 : ℝ) ^ (j + 1) + 1 / 2 := add_div_two_pow_add_half_pos ha j
  have hGr : 0 < Real.Gamma (a / (2 : ℝ) ^ (j + 1) + 1 / 2) := Real.Gamma_pos_of_pos hu
  have hGc : Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
      Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ)) ≠ 0 :=
    complex_gamma_ne_zero_of_re_pos <| by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] using hu
  have hnorm_conj :
      ‖Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) -
        Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ))‖ =
      ‖Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
        Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ))‖ := by
    have hconj : (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) -
          Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ)) =
        starRingEnd ℂ (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
          Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ)) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_eq_add_neg]
    rw [hconj, Complex.Gamma_conj, RCLike.norm_conj]
  simp only [f]
  rw [Real.log_div (sq_pos_of_pos hGr).ne' (sq_pos_of_pos (norm_pos_iff.mpr hGc)).ne',
    Real.log_pow, Real.log_pow, hnorm_conj]
  push_cast
  ring

private lemma complex_log_conj_add_log {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.log (starRingEnd ℂ w) + Complex.log w = ((2 * Real.log ‖w‖ : ℝ) : ℂ) := by
  have harg : Complex.arg (starRingEnd ℂ w) = -Complex.arg w := by
    rw [Complex.arg_conj, ite_eq_right_iff]
    intro hpi
    exfalso
    rw [Complex.arg_eq_pi_iff] at hpi
    exact Complex.mem_slitPlane_iff_not_le_zero.mp hw ⟨hpi.1.le, hpi.2⟩
  rw [Complex.log, Complex.log, RCLike.norm_conj, harg]
  push_cast
  ring

/-- Complex principal-logarithm sum form of Proposition 9.1 (`\eqref{P9p1b}`): for real `a > -1`
and `x` such that every `Γ(a / 2^{j+1} + 1/2 + i x / 2^{j+1})` lies in the slit plane
`ℂ \ (-∞, 0]`, the principal complex logarithms of the conjugate pairs cancel their imaginary
parts and reproduce the exact complex sum identity. -/
theorem prop9_1_sum_complex {a : ℝ} (x : ℝ) (ha : -1 < a)
    (hslit : ∀ j : ℕ,
      Complex.Gamma (((a / (2 : ℝ) ^ (j + 1) + 1 / 2 : ℝ) : ℂ) +
        Complex.I * ((x / (2 : ℝ) ^ (j + 1) : ℝ) : ℂ)) ∈ Complex.slitPlane) :
    HasSum
      (fun j : ℕ ↦
        2 * Complex.log (Complex.Gamma ((a : ℂ) / (2 : ℂ) ^ (j + 1) + 1 / 2)) -
          Complex.log (Complex.Gamma ((a : ℂ) / (2 : ℂ) ^ (j + 1) + 1 / 2 -
            Complex.I * (x : ℂ) / (2 : ℂ) ^ (j + 1))) -
          Complex.log (Complex.Gamma ((a : ℂ) / (2 : ℂ) ^ (j + 1) + 1 / 2 +
            Complex.I * (x : ℂ) / (2 : ℂ) ^ (j + 1))))
      (Complex.log
        (Complex.Gamma ((a : ℂ) + 1) ^ 2 /
          (Complex.Gamma (-Complex.I * (x : ℂ) + (a : ℂ) + 1) *
            Complex.Gamma (Complex.I * (x : ℂ) + (a : ℂ) + 1)))) := by
  have hreal := Complex.ofRealCLM.hasSum (prop9_1_sum_real x ha)
  have hGr_pos : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGc_ne : Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ)) ≠ 0 :=
    complex_gamma_ne_zero_of_re_pos (by simp; linarith)
  have hP_nonneg :
      0 ≤ Real.Gamma (a + 1) ^ 2 / ‖Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ))‖ ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hrhs : ((Real.log (Real.Gamma (a + 1) ^ 2 /
        ‖Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ))‖ ^ 2) : ℝ) : ℂ) =
      Complex.log (Complex.Gamma ((a : ℂ) + 1) ^ 2 /
        (Complex.Gamma (-Complex.I * (x : ℂ) + (a : ℂ) + 1) *
          Complex.Gamma (Complex.I * (x : ℂ) + (a : ℂ) + 1))) := by
    rw [Complex.ofReal_log hP_nonneg]
    congr 1
    have hF := gammaRatioF_ofReal a x
    rw [gammaRatioF_apply] at hF
    rw [← hF,
      show (a : ℂ) + 1 - Complex.I * (x : ℂ) = -Complex.I * (x : ℂ) + (a : ℂ) + 1 by ring,
      show (a : ℂ) + 1 + Complex.I * (x : ℂ) = Complex.I * (x : ℂ) + (a : ℂ) + 1 by ring]
  simp only [Complex.ofRealCLM_apply] at hreal
  rw [hrhs] at hreal
  refine hreal.congr_fun fun j ↦ ?_
  set u : ℝ := a / (2 : ℝ) ^ (j + 1) + 1 / 2
  set y : ℝ := x / (2 : ℝ) ^ (j + 1)
  have hu : 0 < u := add_div_two_pow_add_half_pos ha j
  have hGu_pos : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu
  have harg_u : (a : ℂ) / (2 : ℂ) ^ (j + 1) + 1 / 2 = (u : ℂ) := by
    simp only [u]; push_cast; rfl
  have harg_y : Complex.I * (x : ℂ) / (2 : ℂ) ^ (j + 1) = Complex.I * (y : ℂ) := by
    simp only [y]; push_cast; ring
  have hconj : (u : ℂ) - Complex.I * (y : ℂ) = starRingEnd ℂ ((u : ℂ) + Complex.I * (y : ℂ)) := by
    apply Complex.ext <;> simp
  have hnorm_eq :
      ‖Complex.Gamma ((u : ℂ) - Complex.I * (y : ℂ))‖ =
        ‖Complex.Gamma ((u : ℂ) + Complex.I * (y : ℂ))‖ := by
    rw [hconj, Complex.Gamma_conj, RCLike.norm_conj]
  have hlog_pair := complex_log_conj_add_log (hslit j)
  rw [← Complex.Gamma_conj, ← hconj] at hlog_pair
  rw [harg_u, harg_y, Complex.Gamma_ofReal, ← Complex.ofReal_log hGu_pos.le]
  symm
  calc (((2 * Real.log (Real.Gamma u) -
          Real.log ‖Complex.Gamma ((u : ℂ) - Complex.I * (y : ℂ))‖ -
          Real.log ‖Complex.Gamma ((u : ℂ) + Complex.I * (y : ℂ))‖ : ℝ) : ℂ))
      = 2 * ((Real.log (Real.Gamma u) : ℝ) : ℂ) -
          ((2 * Real.log ‖Complex.Gamma ((u : ℂ) + Complex.I * (y : ℂ))‖ : ℝ) : ℂ) := by
        rw [hnorm_eq]; push_cast; ring
    _ = 2 * ((Real.log (Real.Gamma u) : ℝ) : ℂ) -
          (Complex.log (Complex.Gamma ((u : ℂ) - Complex.I * (y : ℂ))) +
            Complex.log (Complex.Gamma ((u : ℂ) + Complex.I * (y : ℂ)))) := by
        rw [hlog_pair]
    _ = 2 * ((Real.log (Real.Gamma u) : ℝ) : ℂ) -
          Complex.log (Complex.Gamma ((u : ℂ) - Complex.I * (y : ℂ))) -
          Complex.log (Complex.Gamma ((u : ℂ) + Complex.I * (y : ℂ))) := by ring

private lemma continuousAt_complex_digamma {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0) :
    ContinuousAt Complex.digamma z := by
  have h := (Complex.differentiableAt_polygamma 0 hz).continuousAt
  have hfun : Complex.polygamma 0 = Complex.digamma := funext Complex.polygamma_zero
  rwa [hfun] at h

private lemma two_mul_half_add_ne_neg_nat {z : ℂ}
    (hz : ∀ m : ℕ, (m : ℂ) + 1 + z ≠ 0) (j m : ℕ) :
    2 * (z * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2) ≠ -(m : ℂ) := by
  intro h0
  have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h2 : (2 : ℂ) * (2 : ℂ) ^ (-(j + 1 : ℤ)) = ((2 : ℂ) ^ j)⁻¹ := by
    rw [show -(j + 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_neg, zpow_natCast, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
      one_mul]
  have hw : z * ((2 : ℂ) ^ j)⁻¹ + 1 = -(m : ℂ) := by
    linear_combination h0 - z * h2
  have hmul := congrArg (· * (2 : ℂ) ^ j) hw
  have hstep : z + (2 : ℂ) ^ j = -((m : ℂ) * (2 : ℂ) ^ j) := by
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h2j, mul_one, one_mul, neg_mul] at hmul
    exact hmul
  have hpos : 0 < (m + 1) * 2 ^ j := by positivity
  have hnat : ((m + 1) * 2 ^ j - 1) + 1 = (m + 1) * 2 ^ j := Nat.sub_add_cancel hpos
  have hcast : ((((m + 1) * 2 ^ j - 1 : ℕ) : ℂ) + 1) = ((m : ℂ) + 1) * (2 : ℂ) ^ j := by
    exact_mod_cast hnat
  apply hz ((m + 1) * 2 ^ j - 1)
  rw [hcast]
  linear_combination hstep

private lemma hasSum_two_zpow_mul_digamma_sub {a z : ℂ}
    (ha : ∀ m : ℕ, (m : ℂ) + 1 + a ≠ 0)
    (haz : ∀ m : ℕ, (m : ℂ) + 1 + (a + z) ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (2 : ℂ) ^ (-(j : ℤ)) *
          (Complex.digamma (a * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2) -
            Complex.digamma ((a + z) * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2)))
      (2 * Complex.digamma (a + 1) - 2 * Complex.digamma (a + z + 1)) := by
  let u : ℕ → ℂ := fun j ↦ a * (2 : ℂ) ^ (-(j : ℤ)) + 1
  let w : ℕ → ℂ := fun j ↦ (a + z) * (2 : ℂ) ^ (-(j : ℤ)) + 1
  let s₁ : ℕ → ℂ := fun j ↦ a * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2
  let s₂ : ℕ → ℂ := fun j ↦ (a + z) * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2
  let g : ℕ → ℂ := fun j ↦
    2 * (2 : ℂ) ^ (-(j : ℤ)) * (Complex.digamma (u j) - Complex.digamma (w j))
  have h2zpow_half : ∀ j : ℕ, (2 : ℂ) ^ (-(j : ℤ)) = 2 * (2 : ℂ) ^ (-(j + 1 : ℤ)) := fun j ↦ by
    rw [show -(j + 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ', mul_inv,
      ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  have htele : ∀ j : ℕ,
      (2 : ℂ) ^ (-(j : ℤ)) * (Complex.digamma (s₁ j) - Complex.digamma (s₂ j)) =
        g j - g (j + 1) := fun j ↦ by
    have hdup1 := Complex.digamma_two_mul (two_mul_half_add_ne_neg_nat ha j)
    have hdup2 := Complex.digamma_two_mul (two_mul_half_add_ne_neg_nat haz j)
    have h2s1 : 2 * s₁ j = u j := by
      simp only [s₁, u]
      rw [mul_add, ← mul_assoc, mul_comm (2 : ℂ) a, mul_assoc, ← h2zpow_half j]
      ring
    have h2s2 : 2 * s₂ j = w j := by
      simp only [s₂, w]
      rw [mul_add, ← mul_assoc, mul_comm (2 : ℂ) (a + z), mul_assoc, ← h2zpow_half j]
      ring
    have hs1_next : s₁ j + 1 / 2 = u (j + 1) := by
      simp only [s₁, u]; push_cast; ring
    have hs2_next : s₂ j + 1 / 2 = w (j + 1) := by
      simp only [s₂, w]; push_cast; ring
    rw [h2s1, hs1_next] at hdup1
    rw [h2s2, hs2_next] at hdup2
    simp only [g]
    have hstep := congrArg (fun t ↦ 2 * (2 : ℂ) ^ (-(j : ℤ)) * t) (congrArg₂ (· - ·) hdup1 hdup2)
    have hcast_j : (-(j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [← hcast_j] at *
    have hpow_rel : (2 : ℂ) ^ (-(j : ℤ)) = 2 * (2 : ℂ) ^ (-(j + 1 : ℤ)) := h2zpow_half j
    linear_combination -hstep -
      (Complex.digamma (u (j + 1)) - Complex.digamma (w (j + 1))) * hpow_rel
  have htend_zpow : Tendsto (fun j : ℕ ↦ (2 : ℂ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine hnorm.congr fun j ↦ ?_
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_ofNat, one_div, inv_pow]
  have htend_zpow_succ : Tendsto (fun j : ℕ ↦ (2 : ℂ) ^ (-(j + 1 : ℤ))) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr htend_zpow
    exact h.congr fun j ↦ by push_cast; rfl
  have hcont1 : ContinuousAt Complex.digamma 1 :=
    continuousAt_complex_digamma fun k ↦ by
      have : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      exact_mod_cast this.ne'
  have hcont_half : ContinuousAt Complex.digamma (1 / 2 : ℂ) :=
    continuousAt_complex_digamma fun k ↦ by
      have hne : ((1 / 2 + (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.ofReal_natCast] using hne
  have htend_u : Tendsto u atTop (𝓝 1) := by
    simpa only [mul_zero, zero_add] using (htend_zpow.const_mul a).add_const (1 : ℂ)
  have htend_w : Tendsto w atTop (𝓝 1) := by
    simpa only [mul_zero, zero_add] using (htend_zpow.const_mul (a + z)).add_const (1 : ℂ)
  have htend_s1 : Tendsto s₁ atTop (𝓝 (1 / 2 : ℂ)) := by
    simpa only [mul_zero, zero_add] using (htend_zpow_succ.const_mul a).add_const (1 / 2 : ℂ)
  have htend_s2 : Tendsto s₂ atTop (𝓝 (1 / 2 : ℂ)) := by
    simpa only [mul_zero, zero_add] using
      (htend_zpow_succ.const_mul (a + z)).add_const (1 / 2 : ℂ)
  have htend_g : Tendsto g atTop (𝓝 0) := by
    have hdiff : Tendsto (fun j ↦ Complex.digamma (u j) - Complex.digamma (w j)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using
        (hcont1.tendsto.comp htend_u).sub (hcont1.tendsto.comp htend_w)
    simpa only [mul_zero] using (htend_zpow.const_mul (2 : ℂ)).mul hdiff
  have hs_diff :
      Tendsto (fun j ↦ Complex.digamma (s₁ j) - Complex.digamma (s₂ j)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (hcont_half.tendsto.comp htend_s1).sub (hcont_half.tendsto.comp htend_s2)
  have hsumm : Summable (fun j : ℕ ↦
      (2 : ℂ) ^ (-(j : ℤ)) * (Complex.digamma (s₁ j) - Complex.digamma (s₂ j))) := by
    have hdom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) := summable_geometric_two
    refine Summable.of_norm_bounded_eventually_nat hdom ?_
    have hev : ∀ᶠ j in atTop, ‖Complex.digamma (s₁ j) - Complex.digamma (s₂ j)‖ < 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hs_diff).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hev] with j hj
    rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_ofNat, one_div,
      inv_pow]
    exact mul_le_of_le_one_right (by positivity) hj.le
  refine hsumm.hasSum_iff_tendsto_nat.mpr ?_
  have hpart : ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        (2 : ℂ) ^ (-(j : ℤ)) * (Complex.digamma (s₁ j) - Complex.digamma (s₂ j)) =
      g 0 - g N := fun N ↦ by
    simp_rw [htele]
    exact Finset.sum_range_sub' g N
  simp_rw [hpart]
  have hg0 : g 0 = 2 * Complex.digamma (a + 1) - 2 * Complex.digamma (a + z + 1) := by
    simp only [g, u, w, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    ring
  rw [hg0]
  simpa only [sub_zero] using tendsto_const_nhds.sub htend_g

/-- Real-part Euler digamma sum `\eqref{P9a}`: for all real `a, x` with `m + 1 + a ≠ 0`
for every `m : ℕ`,
`∑_{j ≥ 0} 2^{-j} (ψ(a 2^{-j-1} + 1/2) - Re ψ(i 2^{-j} x / 2 + 1/2 + a 2^{-j-1})) =
  2 ψ(a + 1) - 2 Re ψ(i x + a + 1)`. -/
theorem prop9_1_digamma_re {a : ℝ} (x : ℝ) (ha : ∀ m : ℕ, (m : ℝ) + 1 + a ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (2 : ℝ) ^ (-(j : ℤ)) *
          (Real.digamma (a * (2 : ℝ) ^ (-(j + 1 : ℤ)) + 1 / 2) -
            (Complex.digamma
              (Complex.I * (2 : ℂ) ^ (-(j : ℤ)) * (x : ℂ) / 2 + 1 / 2 +
                (a : ℂ) * (2 : ℂ) ^ (-(j + 1 : ℤ)))).re))
      (2 * Real.digamma (a + 1) -
        2 * (Complex.digamma (Complex.I * (x : ℂ) + (a : ℂ) + 1)).re) := by
  have haC : ∀ m : ℕ, (m : ℂ) + 1 + (a : ℂ) ≠ 0 := fun m ↦ by exact_mod_cast ha m
  have hazC : ∀ m : ℕ, (m : ℂ) + 1 + ((a : ℂ) + Complex.I * (x : ℂ)) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_self, add_zero, Complex.zero_re] at hre
    exact ha m hre
  have hC := Complex.reCLM.hasSum (hasSum_two_zpow_mul_digamma_sub haC hazC)
  have hreal_a1 : Complex.digamma ((a : ℂ) + 1) = (Real.digamma (a + 1) : ℂ) := by
    rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.digamma_ofReal]
  have hrhs : Complex.reCLM
      (2 * Complex.digamma ((a : ℂ) + 1) -
        2 * Complex.digamma ((a : ℂ) + Complex.I * (x : ℂ) + 1)) =
      2 * Real.digamma (a + 1) -
        2 * (Complex.digamma (Complex.I * (x : ℂ) + (a : ℂ) + 1)).re := by
    simp only [Complex.reCLM_apply, hreal_a1, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
    rw [show (a : ℂ) + Complex.I * (x : ℂ) + 1 = Complex.I * (x : ℂ) + (a : ℂ) + 1 by ring]
  rw [hrhs] at hC
  refine hC.congr_fun fun j ↦ ?_
  have hzpow_real : (2 : ℂ) ^ (-(j : ℤ)) = (((2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) := by
    push_cast; rfl
  have harg1 : (a : ℂ) * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2 =
      ((a * (2 : ℝ) ^ (-(j + 1 : ℤ)) + 1 / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have harg2 : ((a : ℂ) + Complex.I * (x : ℂ)) * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2 =
      Complex.I * (2 : ℂ) ^ (-(j : ℤ)) * (x : ℂ) / 2 + 1 / 2 +
        (a : ℂ) * (2 : ℂ) ^ (-(j + 1 : ℤ)) := by
    have h2 : (2 : ℂ) ^ (-(j : ℤ)) / 2 = (2 : ℂ) ^ (-(j + 1 : ℤ)) := by
      rw [show -(j + 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ', mul_inv, div_eq_mul_inv,
        mul_comm]
    linear_combination Complex.I * (x : ℂ) * (-h2)
  simp only [Complex.reCLM_apply, hzpow_real, harg1, Complex.digamma_ofReal, harg2,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]

/-- Imaginary-part Euler digamma sum `\eqref{P9b}`: for all real `a, x` with `m + 1 + a ≠ 0`
for every `m : ℕ`,
`∑_{j ≥ 0} 2^{-j} Im ψ(i 2^{-j} x / 2 + 1/2 + a 2^{-j-1}) = 2 Im ψ(i x + a + 1)`. -/
theorem prop9_1_digamma_im {a : ℝ} (x : ℝ) (ha : ∀ m : ℕ, (m : ℝ) + 1 + a ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (2 : ℝ) ^ (-(j : ℤ)) *
          (Complex.digamma
            (Complex.I * (2 : ℂ) ^ (-(j : ℤ)) * (x : ℂ) / 2 + 1 / 2 +
              (a : ℂ) * (2 : ℂ) ^ (-(j + 1 : ℤ)))).im)
      (2 * (Complex.digamma (Complex.I * (x : ℂ) + (a : ℂ) + 1)).im) := by
  have haC : ∀ m : ℕ, (m : ℂ) + 1 + (a : ℂ) ≠ 0 := fun m ↦ by exact_mod_cast ha m
  have hazC : ∀ m : ℕ, (m : ℂ) + 1 + ((a : ℂ) + Complex.I * (x : ℂ)) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_self, add_zero, Complex.zero_re] at hre
    exact ha m hre
  have hC := (Complex.imCLM.hasSum (hasSum_two_zpow_mul_digamma_sub haC hazC)).neg
  have hreal_a1 : Complex.digamma ((a : ℂ) + 1) = (Real.digamma (a + 1) : ℂ) := by
    rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.digamma_ofReal]
  have hrhs : -Complex.imCLM
      (2 * Complex.digamma ((a : ℂ) + 1) -
        2 * Complex.digamma ((a : ℂ) + Complex.I * (x : ℂ) + 1)) =
      2 * (Complex.digamma (Complex.I * (x : ℂ) + (a : ℂ) + 1)).im := by
    simp only [Complex.imCLM_apply, hreal_a1, Complex.sub_im, Complex.mul_im, Complex.re_ofNat,
      Complex.ofReal_im, mul_zero, Complex.im_ofNat, Complex.ofReal_re, zero_mul, add_zero,
      zero_sub, neg_neg]
    rw [show (a : ℂ) + Complex.I * (x : ℂ) + 1 = Complex.I * (x : ℂ) + (a : ℂ) + 1 by ring]
  rw [hrhs] at hC
  refine hC.congr_fun fun j ↦ ?_
  have hzpow_real : (2 : ℂ) ^ (-(j : ℤ)) = (((2 : ℝ) ^ (-(j : ℤ)) : ℝ) : ℂ) := by
    push_cast; rfl
  have harg1 : (a : ℂ) * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2 =
      ((a * (2 : ℝ) ^ (-(j + 1 : ℤ)) + 1 / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have harg2 : ((a : ℂ) + Complex.I * (x : ℂ)) * (2 : ℂ) ^ (-(j + 1 : ℤ)) + 1 / 2 =
      Complex.I * (2 : ℂ) ^ (-(j : ℤ)) * (x : ℂ) / 2 + 1 / 2 +
        (a : ℂ) * (2 : ℂ) ^ (-(j + 1 : ℤ)) := by
    have h2 : (2 : ℂ) ^ (-(j : ℤ)) / 2 = (2 : ℂ) ^ (-(j + 1 : ℤ)) := by
      rw [show -(j + 1 : ℤ) = -((j + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ', mul_inv, div_eq_mul_inv,
        mul_comm]
    linear_combination Complex.I * (x : ℂ) * (-h2)
  simp only [Complex.imCLM_apply, hzpow_real, harg1, Complex.digamma_ofReal, harg2,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im,
    zero_sub, mul_neg, neg_neg]

end Proposition9_1

/-! ### Proposition 9.2: Quadratic Reciprocal-Polynomial Gamma Ratio Identity -/

section Proposition9_2

/-- The quadratic Gamma-ratio function
`g(a, b, z) = (b / (b - z)) * Γ(a - √(a² - b)) Γ(a + √(a² - b)) /
  (Γ(a - √(a² - b + z)) Γ(a + √(a² - b + z)))`,
using the principal complex square root `Complex.sqrt`. -/
noncomputable def gammaRatioG (a b z : ℂ) : ℂ :=
  (b / (b - z)) *
    (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b)) *
      Complex.Gamma (a + Complex.sqrt (a ^ 2 - b))) /
    (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b + z)) *
      Complex.Gamma (a + Complex.sqrt (a ^ 2 - b + z)))

/-- Unapplied definitional equation for `gammaRatioG`. -/
theorem gammaRatioG_def : gammaRatioG = fun a b z ↦
    (b / (b - z)) *
      (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b)) *
        Complex.Gamma (a + Complex.sqrt (a ^ 2 - b))) /
      (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b + z)) *
        Complex.Gamma (a + Complex.sqrt (a ^ 2 - b + z))) := by
  rfl

/-- Applied definitional equation for `gammaRatioG`. -/
@[simp]
theorem gammaRatioG_apply (a b z : ℂ) :
    gammaRatioG a b z =
      (b / (b - z)) *
        (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b)) *
          Complex.Gamma (a + Complex.sqrt (a ^ 2 - b))) /
        (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b + z)) *
          Complex.Gamma (a + Complex.sqrt (a ^ 2 - b + z))) := by
  rfl

/-- Infinite product representation of `gammaRatioG`: for `a, b, z : ℂ` with
`m² + 2 a m + b ≠ 0` and `m² + 2 a m + b - z ≠ 0` for all `m : ℕ`,
`∏_{m ≥ 1} (1 - z / (m² + 2 a m + b)) = g(a, b, z)`. -/
theorem hasProd_gammaRatioG {a b z : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b ≠ 0)
    (hbz : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b - z ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 - z / (((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b))
      (gammaRatioG a b z) :=
  Complex.hasProd_one_sub_div_sq_add_eq_gamma hb hbz

/-- Reduction of `gammaRatioG` to `gammaRatioF` along `b = a²`, `z = -w²`:
whenever `a ≠ 0` and `a² + w² ≠ 0`, `g(a, a², -w²) = f(a, w)`. -/
theorem gammaRatioG_eq_gammaRatioF {a w : ℂ} (ha : a ≠ 0) (haw : a ^ 2 + w ^ 2 ≠ 0) :
    gammaRatioG a (a ^ 2) (-w ^ 2) = gammaRatioF a w := by
  have hsqrt0 : Complex.sqrt (a ^ 2 - a ^ 2) = 0 := by
    rw [sub_self]; exact Complex.sqrt_zero
  set s : ℂ := Complex.sqrt (a ^ 2 - a ^ 2 + -w ^ 2)
  have hs_sq : s ^ 2 = (Complex.I * w) ^ 2 := by
    have h1 : s ^ 2 = a ^ 2 - a ^ 2 + -w ^ 2 :=
      Complex.cpow_nat_inv_pow _ two_ne_zero
    rw [h1, sub_self, zero_add, mul_pow, Complex.I_sq]
    ring
  have hs_cases : s = Complex.I * w ∨ s = -(Complex.I * w) := sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq
  have hG_den : Complex.Gamma (a - s) * Complex.Gamma (a + s) =
      Complex.Gamma (a - Complex.I * w) * Complex.Gamma (a + Complex.I * w) := by
    rcases hs_cases with h | h
    · rw [h]
    · rw [h, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  have hminus : a - Complex.I * w ≠ 0 := fun h0 ↦ haw <| by
    have hprod : (a - Complex.I * w) * (a + Complex.I * w) = a ^ 2 + w ^ 2 := by
      calc (a - Complex.I * w) * (a + Complex.I * w)
          = a ^ 2 - Complex.I ^ 2 * w ^ 2 := by ring
        _ = a ^ 2 + w ^ 2 := by rw [Complex.I_sq]; ring
    rw [← hprod, h0, zero_mul]
  have hplus : a + Complex.I * w ≠ 0 := fun h0 ↦ haw <| by
    have hprod : (a - Complex.I * w) * (a + Complex.I * w) = a ^ 2 + w ^ 2 := by
      calc (a - Complex.I * w) * (a + Complex.I * w)
          = a ^ 2 - Complex.I ^ 2 * w ^ 2 := by ring
        _ = a ^ 2 + w ^ 2 := by rw [Complex.I_sq]; ring
    rw [← hprod, h0, mul_zero]
  rw [gammaRatioG_apply, gammaRatioF_apply, hsqrt0, sub_zero, add_zero, sub_neg_eq_add,
    show Complex.Gamma (a - Complex.sqrt (a ^ 2 - a ^ 2 + -w ^ 2)) *
      Complex.Gamma (a + Complex.sqrt (a ^ 2 - a ^ 2 + -w ^ 2)) =
      Complex.Gamma (a - Complex.I * w) * Complex.Gamma (a + Complex.I * w) from hG_den,
    Complex.Gamma_add_one a ha,
    show a + 1 - Complex.I * w = (a - Complex.I * w) + 1 by ring,
    show a + 1 + Complex.I * w = (a + Complex.I * w) + 1 by ring,
    Complex.Gamma_add_one _ hminus, Complex.Gamma_add_one _ hplus]
  have hprod : (a - Complex.I * w) * (a + Complex.I * w) = a ^ 2 + w ^ 2 := by
    calc (a - Complex.I * w) * (a + Complex.I * w)
        = a ^ 2 - Complex.I ^ 2 * w ^ 2 := by ring
      _ = a ^ 2 + w ^ 2 := by rw [Complex.I_sq]; ring
  calc (a ^ 2 / (a ^ 2 + w ^ 2)) * (Complex.Gamma a * Complex.Gamma a) /
        (Complex.Gamma (a - Complex.I * w) * Complex.Gamma (a + Complex.I * w))
      = (a * Complex.Gamma a) ^ 2 /
          ((a ^ 2 + w ^ 2) *
            (Complex.Gamma (a - Complex.I * w) * Complex.Gamma (a + Complex.I * w))) := by
        rw [div_mul_eq_mul_div, div_div]; ring
    _ = (a * Complex.Gamma a) ^ 2 /
          ((a - Complex.I * w) * Complex.Gamma (a - Complex.I * w) *
            ((a + Complex.I * w) * Complex.Gamma (a + Complex.I * w))) := by
        rw [← hprod]; ring

private lemma quad_fiber_scale (a b : ℂ) (j k : ℕ) :
    (((k : ℂ) + 1) ^ 2 + 2 * (a / (2 : ℂ) ^ (j + 1) - 1 / 2) * ((k : ℂ) + 1) +
        (1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2))) *
      (2 : ℂ) ^ (2 * j + 2) =
    (((2 * k + 1) * 2 ^ j : ℕ) : ℂ) ^ 2 + 2 * a * (((2 * k + 1) * 2 ^ j : ℕ) : ℂ) + b := by
  have h2a : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2b : (2 : ℂ) ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpow1 : (2 : ℂ) ^ (j + 1) = 2 * (2 : ℂ) ^ j := by rw [pow_succ']
  have hpow2 : (2 : ℂ) ^ (2 * j + 2) = 4 * ((2 : ℂ) ^ j) ^ 2 := by
    rw [pow_add, mul_comm 2 j, pow_mul]
    ring
  push_cast
  field_simp [h2a, h2b]
  rw [hpow1, hpow2]
  ring

/-- Repaired Proposition 9.2: infinite product multisection identity for `gammaRatioG` with the
corrected parameters `ã_j = a / 2^{j+1} - 1/2`, `b̃_j = 1/4 - a / 2^{j+1} + b / 2^{2j+2}`, and
`z̃_j = z / 2^{2j+2}`. The fiber non-vanishing hypotheses `hb_fib` and `hbz_fib` exclude the
removable `0/0` singularities of the Gamma-ratio formula at `b̃_j = 0` and `b̃_j = z̃_j`. -/
theorem prop9_2_repaired {a b z : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b ≠ 0)
    (hbz : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b - z ≠ 0)
    (hb_fib : ∀ j : ℕ, 1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2) ≠ 0)
    (hbz_fib : ∀ j : ℕ,
      1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2) -
        z / (2 : ℂ) ^ (2 * j + 2) ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        gammaRatioG (a / (2 : ℂ) ^ (j + 1) - 1 / 2)
          (1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2))
          (z / (2 : ℂ) ^ (2 * j + 2)))
      (gammaRatioG a b z) := by
  have hprod := hasProd_gammaRatioG hb hbz
  have hdis := dissection_id
    (a := fun k : ℕ ↦ 1 - z / ((k : ℂ) ^ 2 + 2 * a * (k : ℂ) + b)) <| by
    simpa only [Nat.cast_add, Nat.cast_one] using hprod
  refine hdis.prod_fiberwise fun j ↦ ?_
  have h2b : (2 : ℂ) ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hb_j : ∀ n : ℕ,
      (n : ℂ) ^ 2 + 2 * (a / (2 : ℂ) ^ (j + 1) - 1 / 2) * (n : ℂ) +
        (1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2)) ≠ 0 := fun n ↦ by
    cases n with
    | zero => simpa using hb_fib j
    | succ k =>
      intro h0
      have hmul := congrArg (· * (2 : ℂ) ^ (2 * j + 2)) h0
      rw [zero_mul] at hmul
      push_cast at hmul
      rw [quad_fiber_scale a b j k] at hmul
      exact hb ((2 * k + 1) * 2 ^ j) hmul
  have hbz_j : ∀ n : ℕ,
      (n : ℂ) ^ 2 + 2 * (a / (2 : ℂ) ^ (j + 1) - 1 / 2) * (n : ℂ) +
        (1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2)) -
        z / (2 : ℂ) ^ (2 * j + 2) ≠ 0 := fun n ↦ by
    cases n with
    | zero => simpa using hbz_fib j
    | succ k =>
      intro h0
      have hmul := congrArg (· * (2 : ℂ) ^ (2 * j + 2)) h0
      rw [zero_mul, sub_mul, div_mul_cancel₀ _ h2b] at hmul
      push_cast at hmul
      rw [quad_fiber_scale a b j k] at hmul
      exact hbz ((2 * k + 1) * 2 ^ j) hmul
  have hfib := hasProd_gammaRatioG hb_j hbz_j
  refine hfib.congr_fun fun k ↦ ?_
  congr 1
  rw [div_div, ← quad_fiber_scale a b j k, mul_comm ((2 : ℂ) ^ (2 * j + 2))]

/-- Explicit Gamma-function form of the repaired Proposition 9.2. -/
theorem prop9_2_repaired_explicit {a b z : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b ≠ 0)
    (hbz : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b - z ≠ 0)
    (hb_fib : ∀ j : ℕ, 1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2) ≠ 0)
    (hbz_fib : ∀ j : ℕ,
      1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2) -
        z / (2 : ℂ) ^ (2 * j + 2) ≠ 0) :
    HasProd
      (fun j : ℕ ↦
        ((1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2)) /
            (1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2) -
              z / (2 : ℂ) ^ (2 * j + 2))) *
          (Complex.Gamma
              (a / (2 : ℂ) ^ (j + 1) - 1 / 2 -
                Complex.sqrt ((a ^ 2 - b) / (2 : ℂ) ^ (2 * j + 2))) *
            Complex.Gamma
              (a / (2 : ℂ) ^ (j + 1) - 1 / 2 +
                Complex.sqrt ((a ^ 2 - b) / (2 : ℂ) ^ (2 * j + 2)))) /
          (Complex.Gamma
              (a / (2 : ℂ) ^ (j + 1) - 1 / 2 -
                Complex.sqrt ((a ^ 2 - b + z) / (2 : ℂ) ^ (2 * j + 2))) *
            Complex.Gamma
              (a / (2 : ℂ) ^ (j + 1) - 1 / 2 +
                Complex.sqrt ((a ^ 2 - b + z) / (2 : ℂ) ^ (2 * j + 2)))))
      ((b / (b - z)) *
        (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b)) *
          Complex.Gamma (a + Complex.sqrt (a ^ 2 - b))) /
        (Complex.Gamma (a - Complex.sqrt (a ^ 2 - b + z)) *
          Complex.Gamma (a + Complex.sqrt (a ^ 2 - b + z)))) := by
  have h := prop9_2_repaired hb hbz hb_fib hbz_fib
  rw [gammaRatioG_apply] at h
  refine h.congr_fun fun j ↦ ?_
  have h2a : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2b : (2 : ℂ) ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpow : ((2 : ℂ) ^ (j + 1)) ^ 2 = (2 : ℂ) ^ (2 * j + 2) := by
    rw [← pow_mul]; congr 1; omega
  have hdisc1 : (a / (2 : ℂ) ^ (j + 1) - 1 / 2) ^ 2 -
      (1 / 4 - a / (2 : ℂ) ^ (j + 1) + b / (2 : ℂ) ^ (2 * j + 2)) =
      (a ^ 2 - b) / (2 : ℂ) ^ (2 * j + 2) := by
    field_simp [h2a, h2b]
    rw [← hpow]
    ring
  rw [gammaRatioG_apply, hdisc1, ← add_div]

private lemma literal_prop9_2_factor_ge_two (j : ℕ) :
    2 ≤ (gammaRatioG ((0 : ℂ) / (2 : ℂ) ^ j - 1)
      (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))
      ((-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))).re := by
  set c : ℝ := 1 / (2 : ℝ) ^ (2 * j + 2)
  have hc : 0 < c := by positivity
  have hb : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * ((0 : ℂ) / (2 : ℂ) ^ j - 1) * (m : ℂ) +
      (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2)) ≠ 0 := fun m ↦ by
    have hpos : (0 : ℝ) < ((m : ℝ) - 1) ^ 2 + c := by positivity
    have heq : (m : ℂ) ^ 2 + 2 * ((0 : ℂ) / (2 : ℂ) ^ j - 1) * (m : ℂ) +
        (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2)) =
        ((((m : ℝ) - 1) ^ 2 + c : ℝ) : ℂ) := by
      simp only [c]; push_cast; ring
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hbz : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * ((0 : ℂ) / (2 : ℂ) ^ j - 1) * (m : ℂ) +
      (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2)) -
      (-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2) ≠ 0 := fun m ↦ by
    have hpos : (0 : ℝ) < ((m : ℝ) - 1) ^ 2 + 2 * c := by positivity
    have heq : (m : ℂ) ^ 2 + 2 * ((0 : ℂ) / (2 : ℂ) ^ j - 1) * (m : ℂ) +
        (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2)) -
        (-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2) =
        ((((m : ℝ) - 1) ^ 2 + 2 * c : ℝ) : ℂ) := by
      simp only [c]; push_cast; ring
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hprod := hasProd_gammaRatioG hb hbz
  let r : ℕ → ℝ := fun m ↦ 1 + c / ((m : ℝ) ^ 2 + c)
  have hr_eq : ∀ m : ℕ,
      1 - (-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2) /
        (((m : ℂ) + 1) ^ 2 + 2 * ((0 : ℂ) / (2 : ℂ) ^ j - 1) * ((m : ℂ) + 1) +
          (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))) =
      (r m : ℂ) := fun m ↦ by
    simp only [r, c]
    push_cast
    rw [show (((m : ℂ) + 1) ^ 2 + 2 * ((0 : ℂ) / (2 : ℂ) ^ j - 1) * ((m : ℂ) + 1) +
          (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))) =
        (m : ℂ) ^ 2 + 1 / (2 : ℂ) ^ (2 * j + 2) by ring,
      show (-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2) = -(1 / (2 : ℂ) ^ (2 * j + 2)) by ring,
      neg_div, sub_neg_eq_add]
  have htend := Complex.continuous_re.continuousAt.tendsto.comp
    (hprod.congr_fun fun m ↦ (hr_eq m).symm).tendsto_prod_nat
  have htend_real : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, r m) atTop
      (𝓝 (gammaRatioG ((0 : ℂ) / (2 : ℂ) ^ j - 1)
        (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))
        ((-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))).re) := by
    simpa only [Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using htend
  refine ge_of_tendsto htend_real ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hs : ({0} : Finset ℕ) ⊆ Finset.range N :=
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hN)
  have hr0 : r 0 = 2 := by
    simp only [r, Nat.cast_zero, zero_pow two_ne_zero, zero_add, div_self hc.ne']
    norm_num
  have hr_ge1 : ∀ m : ℕ, 1 ≤ r m := fun m ↦ by
    simp only [r]; linarith [div_nonneg hc.le (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 + c)]
  calc (2 : ℝ) = ∏ m ∈ ({0} : Finset ℕ), r m := by rw [Finset.prod_singleton, hr0]
    _ ≤ ∏ m ∈ Finset.range N, r m :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hs
        (fun m _ ↦ zero_le_one.trans (hr_ge1 m)) (fun m _ _ ↦ hr_ge1 m)

/-- The literal product in Proposition 9.2 fails to converge at `(a, b, z) = (0, 1, -1)`:
all original and literal-fiber denominators are strictly positive, yet every factor has real
part `≥ 2`, so the partial products grow at least like `2 ^ N`. -/
theorem prop9_2_literal_not_multipliable :
    ¬ Multipliable
      (fun j : ℕ ↦
        gammaRatioG ((0 : ℂ) / (2 : ℂ) ^ j - 1)
          (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))
          ((-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))) := by
  rintro ⟨P, hP⟩
  have htend : Tendsto
      (fun N : ℕ ↦
        ‖∏ j ∈ Finset.range N,
          gammaRatioG ((0 : ℂ) / (2 : ℂ) ^ j - 1)
            (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))
            ((-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))‖)
      atTop (𝓝 ‖P‖) := hP.tendsto_prod_nat.norm
  have hge : ∀ N : ℕ, (2 : ℝ) ^ N ≤
      ‖∏ j ∈ Finset.range N,
        gammaRatioG ((0 : ℂ) / (2 : ℂ) ^ j - 1)
          (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))
          ((-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))‖ := fun N ↦ by
    rw [norm_prod]
    calc (2 : ℝ) ^ N = ∏ _j ∈ Finset.range N, (2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range N,
            ‖gammaRatioG ((0 : ℂ) / (2 : ℂ) ^ j - 1)
              (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))
              ((-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦
            (literal_prop9_2_factor_ge_two j).trans (Complex.re_le_norm _)
  have hlt := htend.eventually (gt_mem_nhds (lt_add_one ‖P‖))
  have hgt := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
    (Filter.eventually_gt_atTop (‖P‖ + 1))
  obtain ⟨N, hN1, hN2⟩ := (hlt.and hgt).exists
  linarith [hge N]

/-- Counterexample refuting the literal identity of Proposition 9.2 at
`(a, b, z) = (0, 1, -1)`. -/
theorem prop9_2_literal_counterexample :
    ¬ HasProd
      (fun j : ℕ ↦
        gammaRatioG ((0 : ℂ) / (2 : ℂ) ^ j - 1)
          (1 - (0 : ℂ) / (2 : ℂ) ^ (j + 1) + (1 : ℂ) / (2 : ℂ) ^ (2 * j + 2))
          ((-1 : ℂ) / (2 : ℂ) ^ (2 * j + 2)))
      (gammaRatioG 0 1 (-1)) :=
  fun h ↦ prop9_2_literal_not_multipliable ⟨_, h⟩

end Proposition9_2

end Papers.arxiv_2305_17585
