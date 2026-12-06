module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Bivariate Hypergeometric Series, Unit-Argument `₃F₂` Identities, and Series Rearrangements

This module formalizes under standard Lean axioms the hypergeometric transformation formulas,
series rearrangement lemmas, bivariate hypergeometric functions (`F₁` of Appell and `Φ₁` of
Humbert), and the Taylor partial-sum operator `[f(t)]_N` used in Khalid Ahbli, *New results on the
associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials* (`arXiv:2306.05371v1`):

1. **Pochhammer identities, scaling limit, and series rearrangements**: negative-integer Pochhammer
   ratios, additive splitting, factorial cancellation for `(-n - k - j)_k (-n - j)_j`, the scaling
   limit `(a x)^k / (a y + b)_k → (x / y)^k`, Cauchy double-series diagonalization, and
   triple-series triangular rearrangement.
2. **Unit-argument `₃F₂(1)` identities**: the Hall–Thomae transformation for terminating
   `₃F₂(-m, a, b; c, d; 1)` and the partial-fraction evaluation of `₃F₂(-n, a, b; a + 1, b + 1; 1)`.
3. **Appell's `F₁` and Humbert's `Φ₁`**: double series `appellF1` and `humbertPhi1`, finite
   truncation `terminatingAppellF1`, absolute convergence, iterated `₂F₁` and `₁F₁` (`Real.kummerM`)
   expansions, Euler integral representations, and Picard's transformation.
4. **Taylor partial-sum operator `[f(t)]_M`**: `taylorPartialSum` via iterated derivatives at `0`,
   local germ invariance, and power-series coefficient extraction.

## Main declarations

* `Papers.«arxiv-2306.05371».ascPochhammer_neg_natCast_eq`, `ascPochhammer_add_eq`,
  `ascPochhammer_add_eq_comm`, `ascPochhammer_mul_shift_comm`,
  `ascPochhammer_neg_add_mul_div_factorial`, `ascPochhammer_div_split`,
  `tendsto_mul_pow_div_ascPochhammer_atTop`, `tsum_cauchy_diag`, `tsum_triple_diag`.
* `Papers.«arxiv-2306.05371».terminatingGeneralized_three_two_transform`,
  `generalized_three_two_transform`, `terminatingGeneralized_three_two_add_one`,
  `generalized_three_two_add_one`.
* `Papers.«arxiv-2306.05371».appellF1Coeff`, `appellF1`, `terminatingAppellF1`,
  `summable_norm_appellF1Coeff`, `appellF1_eq_tsum_tsum`, `appellF1_eq_tsum_ordinaryHypergeometric`,
  `appellF1_eq_tsum_ordinaryHypergeometric_symm`, `appellF1_zero_beta1`, `appellF1_zero_beta2`,
  `appellF1PicardIntegral`, `appellF1_eq_appellF1PicardIntegral`, `appellF1_add_one_eq_integral`,
  `appellF1_picard_transform`.
* `Papers.«arxiv-2306.05371».humbertPhi1Coeff`, `humbertPhi1`, `summable_norm_humbertPhi1Coeff`,
  `humbertPhi1_eq_tsum_tsum`, `humbertPhi1_zero_first`,
  `humbertPhi1_eq_tsum_ordinaryHypergeometric`, `humbertPhi1_eq_tsum_kummerM`,
  `humbertPhi1_eq_euler_integral`, `humbertPhi1_add_one_eq_integral`.
* `Papers.«arxiv-2306.05371».taylorPartialSum`, `taylorPartialSum_congr_nhds`,
  `taylorPartialSum_eq_sum_of_hasFPowerSeriesAt`, `taylorPartialSum_of_hasSum_nhds_zero`,
  `taylorPartialSum_sum_pow`.

## Source correspondence

* `main.tex` (`arXiv:2306.05371v1`):
  - Eq. `(2.11)` (line 241): `terminatingGeneralized_three_two_add_one`,
    `generalized_three_two_add_one`.
  - Section 2.2 Picard integral (line 306): `appellF1PicardIntegral`,
    `appellF1_eq_appellF1PicardIntegral`, `appellF1_add_one_eq_integral`.
  - Eqs. `(2.16)`, `(3.3)`, `(3.5)` (lines 337, 383, 398):
    `tsum_cauchy_diag`, `tendsto_mul_pow_div_ascPochhammer_atTop`,
    `terminatingGeneralized_three_two_transform`, `generalized_three_two_transform`.
  - Eq. `(3.12)` Humbert kernel (line 451): `humbertPhi1_eq_euler_integral`,
    `humbertPhi1_add_one_eq_integral`.
  - Section 5 Taylor truncation `[f(t)]_N` (line 594): `taylorPartialSum`,
    `taylorPartialSum_congr_nhds`, `taylorPartialSum_eq_sum_of_hasFPowerSeriesAt`,
    `taylorPartialSum_of_hasSum_nhds_zero`, `taylorPartialSum_sum_pow`, `terminatingAppellF1`,
    `terminatingAppellF1_zero_beta1`, `appellF1_neg_natCast_eq_terminatingAppellF1`.
  - Eqs. `(7.3)`, `(7.4)`, `(7.6)`, `(7.7)`
    (lines 684–697): `tsum_triple_diag`, `ascPochhammer_neg_add_mul_div_factorial`,
    `ascPochhammer_div_split`, `ascPochhammer_neg_natCast_eq`, `ascPochhammer_add_eq`,
    `ascPochhammer_add_eq_comm`, `ascPochhammer_mul_shift_comm`.
  - Eqs. `(7.9)`, `(7.10)` (lines 738, 754): `appellF1Coeff`, `appellF1`,
    `summable_norm_appellF1Coeff`, `appellF1_eq_tsum_tsum`,
    `appellF1_eq_tsum_ordinaryHypergeometric`, `appellF1_eq_tsum_ordinaryHypergeometric_symm`,
    `appellF1_zero_beta1`, `appellF1_zero_beta2`, `appellF1_picard_transform`.
  - Eq. `(7.16)` and Kummer expansion (lines 796–805, 837): `humbertPhi1Coeff`, `humbertPhi1`,
    `summable_norm_humbertPhi1Coeff`, `humbertPhi1_eq_tsum_tsum`, `humbertPhi1_zero_first`,
    `humbertPhi1_eq_tsum_ordinaryHypergeometric`, `humbertPhi1_eq_tsum_kummerM`.

-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat NNReal Topology

/-! ### 1. Pochhammer, Scaling Limit, and Series Rearrangement Lemmas -/

section PochhammerAndSeries

/-- Negative-integer evaluation `(-n)_k = (-1)^k * n! / (n - k)!` for `k ≤ n`. -/
theorem ascPochhammer_neg_natCast_eq {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    (ascPochhammer K k).eval (-(n : K)) = (-1 : K) ^ k * (n ! : K) / ((n - k)! : K) := by
  have hdiv := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hch : (n.choose k : K) * (k ! : K) * ((n - k)! : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [div_eq_iff hk_ne] at hdiv; rw [hdiv, ← hch]; field_simp [hnk_ne]

/-- Additive splitting `(a)_{n + m} = (a)_n * (a + n)_m`. -/
theorem ascPochhammer_add_eq {R : Type*} [CommSemiring R] (a : R) (n m : ℕ) :
    (ascPochhammer R (n + m)).eval a =
      (ascPochhammer R n).eval a * (ascPochhammer R m).eval (a + n) :=
  Hypergeometric.ascPochhammer_eval_add n m a

/-- Commuted additive splitting `(a)_{n + m} = (a)_m * (a + m)_n`. -/
theorem ascPochhammer_add_eq_comm {R : Type*} [CommSemiring R] (a : R) (n m : ℕ) :
    (ascPochhammer R (n + m)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  rw [Nat.add_comm, Hypergeometric.ascPochhammer_eval_add]

/-- Symmetry of two-step Pochhammer products `(a)_k * (a + k)_j = (a)_j * (a + j)_k`. -/
theorem ascPochhammer_mul_shift_comm {R : Type*} [CommSemiring R] (a : R) (k j : ℕ) :
    (ascPochhammer R k).eval a * (ascPochhammer R j).eval (a + k) =
      (ascPochhammer R j).eval a * (ascPochhammer R k).eval (a + j) := by
  rw [← ascPochhammer_add_eq, ← ascPochhammer_add_eq_comm]

/-- Factorial cancellation `((-n - k - j)_k * (-n - j)_j) / (n + k + j)! = (-1)^(k + j) / n!`. -/
theorem ascPochhammer_neg_add_mul_div_factorial {K : Type*} [Field K] [CharZero K] (n k j : ℕ) :
    ((ascPochhammer K k).eval (-(n + k + j : K)) *
        (ascPochhammer K j).eval (-(n + j : K))) / ((n + k + j)! : K) =
      (-1 : K) ^ (k + j) / (n ! : K) := by
  rw [show (-(n + k + j : K)) = -((n + k + j : ℕ) : K) by push_cast; ring,
    show (-(n + j : K)) = -((n + j : ℕ) : K) by push_cast; ring,
    ascPochhammer_neg_natCast_eq (show k ≤ n + k + j by omega),
    ascPochhammer_neg_natCast_eq (show j ≤ n + j by omega),
    show n + k + j - k = n + j by omega, Nat.add_sub_cancel, pow_add]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k + j)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + j)),
    Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- Three-part Pochhammer quotient `(a)_{n + k + j} / ((a)_k (a + k)_j) = (a + k + j)_n`. -/
theorem ascPochhammer_div_split {K : Type*} [Field K] {a : K} (n k j : ℕ)
    (hk : (ascPochhammer K k).eval a ≠ 0) (hj : (ascPochhammer K j).eval (a + k) ≠ 0) :
    (ascPochhammer K (n + k + j)).eval a /
        ((ascPochhammer K k).eval a * (ascPochhammer K j).eval (a + k)) =
      (ascPochhammer K n).eval (a + k + j) := by
  rw [show n + k + j = (k + j) + n by omega, ascPochhammer_add_eq, ascPochhammer_add_eq,
    Nat.cast_add, add_assoc, mul_div_cancel_left₀ _ (mul_ne_zero hk hj)]

/-- Scaling limit `(a * x)^k / (a * y + b)_k → (x / y)^k` as `a → +∞` when `y ≠ 0`. -/
theorem tendsto_mul_pow_div_ascPochhammer_atTop (x : ℝ) {y : ℝ} (hy : y ≠ 0) (b : ℝ) (k : ℕ) :
    Tendsto (fun a : ℝ ↦ (a * x) ^ k / (ascPochhammer ℝ k).eval (a * y + b))
      atTop (𝓝 ((x / y) ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hden : Tendsto (fun a : ℝ ↦ y + (b + (k : ℝ)) * a⁻¹) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (b + (k : ℝ)))
    have hstep : Tendsto (fun a : ℝ ↦ (a * x) / (a * y + b + (k : ℝ))) atTop (𝓝 (x / y)) := by
      refine ((tendsto_const_nhds (x := x)).div hden hy).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have ha_ne : a ≠ 0 := ha.ne'
      have hrew : a * (y + (b + (k : ℝ)) * a⁻¹) = a * y + b + (k : ℝ) := by
        field_simp [ha_ne]; ring
      change x / (y + (b + (k : ℝ)) * a⁻¹) = (a * x) / (a * y + b + (k : ℝ))
      rw [← hrew, mul_div_mul_left _ _ ha_ne]
    simpa only [pow_succ, ascPochhammer_succ_eval, div_mul_div_comm] using ih.mul hstep

private def antidiagSigmaEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
    have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
    exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg Nat.succ hn)).mpr rfl)
  right_inv := fun ⟨_, _⟩ ↦ by simp

private lemma tsum_comm_of_summable_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : ℕ → ℕ → E) (hF : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖)) :
    (∑' m : ℕ, ∑' n : ℕ, F m n) = ∑' n : ℕ, ∑' m : ℕ, F m n := by
  have hs : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2) := hF.of_norm
  have hswap : Summable (fun q : ℕ × ℕ ↦ F q.2 q.1) :=
    (Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hs
  rw [← hs.tsum_prod' (fun m ↦ hs.comp_injective (Prod.mk_right_injective m)),
    ← hswap.tsum_prod' (fun n ↦ hswap.comp_injective (Prod.mk_right_injective n))]
  exact (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (fun p : ℕ × ℕ ↦ F p.1 p.2)).symm

/-- Cauchy diagonalization of an absolutely summable double series in a complete normed group:
`∑' n, ∑' k, A k n = ∑' n, ∑ k ∈ range (n + 1), A k (n - k)`. -/
theorem tsum_cauchy_diag {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A : ℕ → ℕ → E) (hA : Summable (fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖)) :
    (∑' n : ℕ, ∑' k : ℕ, A k n) = ∑' n : ℕ, ∑ k ∈ range (n + 1), A k (n - k) := by
  have hsum : Summable (fun p : ℕ × ℕ ↦ A p.1 p.2) := hA.of_norm
  rw [(tsum_comm_of_summable_norm A hA).symm,
    ← hsum.tsum_prod' (fun k ↦ hsum.comp_injective (Prod.mk_right_injective k))]
  have hsig : HasSum (fun s : Σ n : ℕ, Fin (n + 1) ↦ A s.2.1 (s.1 - s.2.1))
      (∑' p : ℕ × ℕ, A p.1 p.2) := (Equiv.hasSum_iff antidiagSigmaEquiv).mpr hsum.hasSum
  rw [← hsig.tsum_eq, hsig.summable.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ A k (n - k)) (n + 1)]

/-- Triangular rearrangement of an absolutely summable triple series in a complete normed group:
`∑' n, ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), A j k n =`
`∑' n, ∑' k, ∑' j, A j k (n + k + j)`. -/
theorem tsum_triple_diag {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A : ℕ → ℕ → ℕ → E)
    (hA : Summable (fun p : ℕ × ℕ × ℕ ↦ ‖A p.1 p.2.1 (p.2.2 + p.2.1 + p.1)‖)) :
    (∑' n : ℕ, ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), A j k n) =
      ∑' n : ℕ, ∑' k : ℕ, ∑' j : ℕ, A j k (n + k + j) := by
  let D : ℕ → ℕ → E := fun s n ↦ ∑ j ∈ range (s + 1), A j (s - j) (n + s)
  let Nrm : ℕ → ℕ → ℝ := fun s n ↦ ∑ j ∈ range (s + 1), ‖A j (s - j) (n + s)‖
  have hn_base : ∀ n : ℕ, Summable (fun p : ℕ × ℕ ↦ ‖A p.1 p.2 (n + p.2 + p.1)‖) := fun n ↦ by
    have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, (p.2, n))) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      cases h; rfl
    exact hA.comp_injective hinj
  have hstep1 : ∀ n : ℕ, (∑' k : ℕ, ∑' j : ℕ, A j k (n + k + j)) = ∑' s : ℕ, D s n := fun n ↦ by
    rw [tsum_cauchy_diag (fun j k ↦ A j k (n + k + j)) (hn_base n)]
    refine tsum_congr fun s ↦ sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + (s - j) + j = n + s by omega]
  have hNrm_step : ∀ n : ℕ,
      (∑' k : ℕ, ∑' j : ℕ, ‖A j k (n + k + j)‖) = ∑' s : ℕ, Nrm s n := fun n ↦ by
    rw [tsum_cauchy_diag (fun j k ↦ ‖A j k (n + k + j)‖)
      ((hn_base n).congr fun _ ↦ (norm_norm _).symm)]
    refine tsum_congr fun s ↦ sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + (s - j) + j = n + s by omega]
  have hD_sum : Summable (fun q : ℕ × ℕ ↦ ‖D q.1 q.2‖) := by
    let e₃ : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
      ⟨fun p ↦ (p.2.2, (p.2.1, p.1)), fun q ↦ (q.2.2, (q.2.1, q.1)),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    have hA' : Summable (fun q : ℕ × ℕ × ℕ ↦ ‖A q.2.2 q.2.1 (q.1 + q.2.1 + q.2.2)‖) :=
      (Equiv.summable_iff e₃).mpr hA
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)] at hA'
    have hNrm_prod : Summable (fun q : ℕ × ℕ ↦ Nrm q.2 q.1) := by
      rw [summable_prod_of_nonneg (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)]
      refine ⟨fun n ↦ ?_, hA'.2.congr fun n ↦
        ((hA'.1 n).tsum_prod' fun k ↦ (hA'.1 n).comp_injective
          (Prod.mk_right_injective k)).trans (hNrm_step n)⟩
      have hsig : Summable (fun x : Σ s : ℕ, Fin (s + 1) ↦
          ‖A x.2.1 (x.1 - x.2.1) (n + (x.1 - x.2.1) + x.2.1)‖) :=
        (Equiv.summable_iff (antidiagSigmaEquiv.trans (Equiv.prodComm ℕ ℕ))).mpr (hA'.1 n)
      rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsig
      refine hsig.2.congr fun s ↦ ?_
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range
        (fun j ↦ ‖A j (s - j) (n + (s - j) + j)‖) (s + 1)]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show n + (s - j) + j = n + s by omega]
    exact ((Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hNrm_prod).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
  simp_rw [hstep1]; rw [tsum_cauchy_diag D hD_sum]
  refine tsum_congr fun m ↦ ?_
  have hfin1 : ∑ s ∈ range (m + 1), D s (m - s) =
      ∑ s ∈ range (m + 1), ∑ k ∈ range (s + 1), A (s - k) k m := by
    refine sum_congr rfl fun s hs ↦ ?_
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
    dsimp only [D]
    rw [Nat.sub_add_cancel hsm, ← sum_range_reflect (fun k ↦ A (s - k) k m) (s + 1)]
    simp only [Nat.add_succ_sub_one, add_zero]
    exact sum_congr rfl fun j hj ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [hfin1]; simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]; simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [sum_Ico_eq_sum_range, show m + 1 - k = m - k + 1 by omega]
  exact sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel_left]

end PochhammerAndSeries

/-! ### 2. Hall–Thomae `₃F₂(1)` Transformation and `₃F₂(1)` Partial-Fraction Evaluation -/

section ThreeTwoIdentities

private lemma sum_choose_three_two_transform_poly {R : Type*} [CommRing R]
    (m : ℕ) (a b c d : R) :
    ∑ k ∈ range (m + 1), (m.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval a * (ascPochhammer R k).eval b *
        (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - k)).eval (d + k) =
      ∑ j ∈ range (m + 1), (m.choose j : R) *
        (ascPochhammer R j).eval a * (ascPochhammer R j).eval (d - b) *
        (ascPochhammer R (m - j)).eval (c - a) * (ascPochhammer R (m - j)).eval (d + j) := by
  have hexpand : ∀ k ∈ range (m + 1),
      (m.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval a * (ascPochhammer R k).eval b *
        (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - k)).eval (d + k) =
      ∑ j ∈ range (k + 1), (m.choose j : R) * ((m - j).choose (k - j) : R) *
        (-1 : R) ^ (k - j) * (ascPochhammer R j).eval a *
        (ascPochhammer R (k - j)).eval (a + j) * (ascPochhammer R j).eval (d - b) *
        (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - j)).eval (d + j) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_choose_neg_one_pow_ascPochhammer b d k, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcomb : (m.choose k : R) * (k.choose j : R) =
        (m.choose j : R) * ((m - j).choose (k - j) : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := m) (k := k) (s := j) hjk)
    have ha_split : (ascPochhammer R k).eval a =
        (ascPochhammer R j).eval a * (ascPochhammer R (k - j)).eval (a + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_add_eq]
    have hd_split : (ascPochhammer R (k - j)).eval (d + j) *
        (ascPochhammer R (m - k)).eval (d + k) =
        (ascPochhammer R (m - j)).eval (d + j) := by
      have hd1 := ascPochhammer_add_eq (d + (j : R)) (k - j) (m - k)
      rw [show (k - j) + (m - k) = m - j by omega,
        show d + (j : R) + ((k - j : ℕ) : R) = d + (k : R) by rw [Nat.cast_sub hjk]; ring] at hd1
      exact hd1.symm
    have hsign : (-1 : R) ^ k * (-1 : R) ^ j = (-1 : R) ^ (k - j) := by
      rw [← pow_add, show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul]; norm_num
    calc (m.choose k : R) * (-1 : R) ^ k * (ascPochhammer R k).eval a *
            ((k.choose j : R) * (-1 : R) ^ j * (ascPochhammer R j).eval (d - b) *
              (ascPochhammer R (k - j)).eval (d + j)) *
            (ascPochhammer R (m - k)).eval (c + k) * (ascPochhammer R (m - k)).eval (d + k)
        = ((m.choose k : R) * (k.choose j : R)) * ((-1 : R) ^ k * (-1 : R) ^ j) *
            (ascPochhammer R k).eval a * (ascPochhammer R j).eval (d - b) *
            (ascPochhammer R (m - k)).eval (c + k) *
            ((ascPochhammer R (k - j)).eval (d + j) *
              (ascPochhammer R (m - k)).eval (d + k)) := by ring
      _ = _ := by rw [hcomb, hsign, ha_split, hd_split]; ring
  rw [sum_congr rfl hexpand]; simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_Ico_eq_sum_range, show m + 1 - j = (m - j) + 1 by omega]
  have hinner : ∑ r ∈ range (m - j + 1),
      (m.choose j : R) * ((m - j).choose (j + r - j) : R) * (-1 : R) ^ (j + r - j) *
        (ascPochhammer R j).eval a * (ascPochhammer R (j + r - j)).eval (a + j) *
        (ascPochhammer R j).eval (d - b) * (ascPochhammer R (m - (j + r))).eval (c + ↑(j + r)) *
        (ascPochhammer R (m - j)).eval (d + j) =
      (m.choose j : R) * (ascPochhammer R j).eval a * (ascPochhammer R j).eval (d - b) *
        (ascPochhammer R (m - j)).eval (d + j) *
        ∑ r ∈ range (m - j + 1), ((m - j).choose r : R) * (-1 : R) ^ r *
          (ascPochhammer R r).eval ((c + j) - (c - a)) *
          (ascPochhammer R (m - j - r)).eval ((c + j) + r) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Nat.add_sub_cancel_left, show m - (j + r) = m - j - r by omega,
      show (c + (j : R)) - (c - a) = a + j by ring, Nat.cast_add,
      show c + ((j : R) + r) = (c + j) + r by ring]; ring
  rw [hinner, sum_choose_neg_one_pow_ascPochhammer (c - a) (c + j) (m - j)]; ring

/-- Hall–Thomae unit-argument `₃F₂(1)` transformation for `Hypergeometric.terminatingGeneralized`:
over a characteristic-zero field `K`, if `(c)_m ≠ 0`, `(d)_m ≠ 0`, and `(c - a)_m ≠ 0`, then
`₃F₂(-m, a, b; c, d; 1) = ((c - a)_m / (c)_m) * ₃F₂(-m, a, d - b; a - c + 1 - m, d; 1)`. -/
theorem terminatingGeneralized_three_two_transform {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (a b c d : K)
    (hc : (ascPochhammer K m).eval c ≠ 0) (hd : (ascPochhammer K m).eval d ≠ 0)
    (hca : (ascPochhammer K m).eval (c - a) ≠ 0) :
    Hypergeometric.terminatingGeneralized m ![-(m : K), a, b] ![c, d] 1 =
      ((ascPochhammer K m).eval (c - a) / (ascPochhammer K m).eval c) *
        Hypergeometric.terminatingGeneralized m ![-(m : K), a, d - b]
          ![a - c + 1 - (m : K), d] 1 := by
  rw [div_mul_eq_mul_div, eq_div_iff hc]
  apply mul_right_cancel₀ hd
  rw [Hypergeometric.terminatingGeneralized_def, Hypergeometric.terminatingGeneralized_def,
    sum_mul, sum_mul, mul_assoc, sum_mul, mul_sum]
  have hlhs : ∑ k ∈ range (m + 1),
      Hypergeometric.generalizedCoeff ![-(m : K), a, b] ![c, d] 1 k *
        (ascPochhammer K m).eval c * (ascPochhammer K m).eval d =
      ∑ k ∈ range (m + 1), (m.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval a * (ascPochhammer K k).eval b *
        (ascPochhammer K (m - k)).eval (c + k) * (ascPochhammer K (m - k)).eval (d + k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hck := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkm hc
    have hdk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkm hd
    have hneg := (div_eq_iff hkf).mp
      (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) m k)
    have hc_split : (ascPochhammer K m).eval c =
        (ascPochhammer K k).eval c * (ascPochhammer K (m - k)).eval (c + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_add_eq]
    have hd_split : (ascPochhammer K m).eval d =
        (ascPochhammer K k).eval d * (ascPochhammer K (m - k)).eval (d + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_add_eq]
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, hneg, hc_split, hd_split]
    field_simp [hkf, hck, hdk]
  have hrhs : ∑ j ∈ range (m + 1),
      (ascPochhammer K m).eval (c - a) *
        (Hypergeometric.generalizedCoeff ![-(m : K), a, d - b]
          ![a - c + 1 - (m : K), d] 1 j * (ascPochhammer K m).eval d) =
      ∑ j ∈ range (m + 1), (m.choose j : K) *
        (ascPochhammer K j).eval a * (ascPochhammer K j).eval (d - b) *
        (ascPochhammer K (m - j)).eval (c - a) * (ascPochhammer K (m - j)).eval (d + j) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hdj := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hjm hd
    have hneg := (div_eq_iff hjf).mp
      (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) m j)
    have hd_split : (ascPochhammer K m).eval d =
        (ascPochhammer K j).eval d * (ascPochhammer K (m - j)).eval (d + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjm, ascPochhammer_add_eq]
    have hrefl : (ascPochhammer K j).eval (a - c + 1 - (m : K)) *
        (ascPochhammer K (m - j)).eval (c - a) =
        (-1 : K) ^ j * (ascPochhammer K m).eval (c - a) := by
      have h1 := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat j (c - a + ((m - j : ℕ) : K))
      rw [show 1 - (c - a + ((m - j : ℕ) : K)) - (j : K) = a - c + 1 - (m : K) by
        rw [Nat.cast_sub hjm]; ring] at h1
      rw [h1, mul_assoc, mul_comm ((ascPochhammer K j).eval _),
        ← ascPochhammer_add_eq (c - a) (m - j) j, Nat.sub_add_cancel hjm]
    have hden_j : (ascPochhammer K j).eval (a - c + 1 - (m : K)) ≠ 0 :=
      left_ne_zero_of_mul (hrefl.symm ▸ mul_ne_zero (pow_ne_zero j (by norm_num)) hca)
    have hca_eq : (ascPochhammer K m).eval (c - a) =
        (-1 : K) ^ j * ((ascPochhammer K j).eval (a - c + 1 - (m : K)) *
          (ascPochhammer K (m - j)).eval (c - a)) := by
      rw [hrefl, ← mul_assoc, ← mul_pow]; simp
    have hsq : ((-1 : K) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, hneg, hd_split, hca_eq]
    field_simp [hjf, hdj, hden_j]; rw [hsq]; ring
  rw [hlhs, hrhs, sum_choose_three_two_transform_poly]

/-- Hall–Thomae unit-argument `₃F₂(1)` transformation for `Hypergeometric.generalized` over a
topological field of characteristic zero. -/
theorem generalized_three_two_transform {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (m : ℕ) (a b c d : K)
    (hc : (ascPochhammer K m).eval c ≠ 0) (hd : (ascPochhammer K m).eval d ≠ 0)
    (hca : (ascPochhammer K m).eval (c - a) ≠ 0) :
    Hypergeometric.generalized ![-(m : K), a, b] ![c, d] 1 =
      ((ascPochhammer K m).eval (c - a) / (ascPochhammer K m).eval c) *
        Hypergeometric.generalized ![-(m : K), a, d - b] ![a - c + 1 - (m : K), d] 1 := by
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := m) (i₀ := 0) rfl,
    ← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := m) (i₀ := 0) rfl]
  exact terminatingGeneralized_three_two_transform m a b c d hc hd hca

private lemma ascPochhammer_succ_div_add_one {K : Type*} [Field K] {u : K} (m : ℕ)
    (hu : (ascPochhammer K (m + 1)).eval (u + 1) ≠ 0) :
    (ascPochhammer K (m + 1)).eval u / (ascPochhammer K (m + 1)).eval (u + 1) =
      u / (u + ((m + 1 : ℕ) : K)) ∧ u + ((m + 1 : ℕ) : K) ≠ 0 := by
  have huk : u + ((m + 1 : ℕ) : K) ≠ 0 := by
    have hlast := right_ne_zero_of_mul (ascPochhammer_succ_eval m (u + 1) ▸ hu)
    simpa [Nat.cast_succ, add_assoc, add_comm (1 : K)] using hlast
  refine ⟨(div_eq_div_iff hu huk).mpr ?_, huk⟩
  rw [← ascPochhammer_succ_eval, ← Hypergeometric.ascPochhammer_eval_succ_left]

private lemma sum_choose_ascPochhammer_div_add_one {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {u : K} (hu : (ascPochhammer K n).eval (u + 1) ≠ 0) :
    ∑ k ∈ range (n + 1), (-1 : K) ^ k * (n.choose k : K) *
        ((ascPochhammer K k).eval u / (ascPochhammer K k).eval (u + 1)) =
      (n ! : K) / (ascPochhammer K n).eval (u + 1) := by
  have hcv := sum_choose_neg_one_pow_ascPochhammer (1 : K) (u + 1) n
  rw [ascPochhammer_eval_one, add_sub_cancel_right] at hcv
  rw [eq_div_iff hu, ← hcv, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have huk_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hu
  have hsplit : (ascPochhammer K n).eval (u + 1) =
      (ascPochhammer K k).eval (u + 1) * (ascPochhammer K (n - k)).eval (u + 1 + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn, ascPochhammer_add_eq]
  rw [hsplit]; field_simp [huk_ne]

/-- Partial-fraction evaluation of unit-argument `₃F₂(-n, a, b; a + 1, b + 1; 1)` for
`Hypergeometric.terminatingGeneralized`: over a characteristic-zero field `K`, when `b ≠ a`,
`(a + 1)_n ≠ 0`, and `(b + 1)_n ≠ 0`,
`₃F₂(-n, a, b; a + 1, b + 1; 1) = (n! / (b - a)) * (b / (a + 1)_n - a / (b + 1)_n)`. -/
theorem terminatingGeneralized_three_two_add_one {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {a b : K} (hab : b ≠ a)
    (ha : (ascPochhammer K n).eval (a + 1) ≠ 0)
    (hb : (ascPochhammer K n).eval (b + 1) ≠ 0) :
    Hypergeometric.terminatingGeneralized n ![-(n : K), a, b] ![a + 1, b + 1] 1 =
      (n ! : K) / (b - a) *
        (b / (ascPochhammer K n).eval (a + 1) - a / (ascPochhammer K n).eval (b + 1)) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
  have hterm : ∀ k ∈ range (n + 1),
      Hypergeometric.generalizedCoeff ![-(n : K), a, b] ![a + 1, b + 1] 1 k =
      (b / (b - a)) * ((-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1))) -
        (a / (b - a)) * ((-1 : K) ^ k * (n.choose k : K) *
          ((ascPochhammer K k).eval b / (ascPochhammer K k).eval (b + 1))) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hak := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn ha
    have hbk := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn hb
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    have hsplit_coeff :
        ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval a *
            (ascPochhammer K k).eval b) /
          ((k ! : K) * ((ascPochhammer K k).eval (a + 1) * (ascPochhammer K k).eval (b + 1))) =
        ((ascPochhammer K k).eval (-(n : K)) / (k ! : K)) *
          (((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1)) *
            ((ascPochhammer K k).eval b / (ascPochhammer K k).eval (b + 1))) := by ring
    rw [hsplit_coeff, Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial]
    have hpf : ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1)) *
          ((ascPochhammer K k).eval b / (ascPochhammer K k).eval (b + 1)) =
        (b / (b - a)) * ((ascPochhammer K k).eval a / (ascPochhammer K k).eval (a + 1)) -
          (a / (b - a)) * ((ascPochhammer K k).eval b / (ascPochhammer K k).eval (b + 1)) := by
      cases k with
      | zero => simp only [ascPochhammer_zero, eval_one, div_one, mul_one]; field_simp [hba]
      | succ m =>
        obtain ⟨ha_eq, ham⟩ := ascPochhammer_succ_div_add_one m hak
        obtain ⟨hb_eq, hbm⟩ := ascPochhammer_succ_div_add_one m hbk
        rw [ha_eq, hb_eq]; field_simp [ham, hbm, hba]; ring
    rw [hpf]; ring
  rw [Hypergeometric.terminatingGeneralized_def, sum_congr rfl hterm, sum_sub_distrib,
    ← mul_sum, ← mul_sum, sum_choose_ascPochhammer_div_add_one n ha,
    sum_choose_ascPochhammer_div_add_one n hb]; ring

/-- Partial-fraction evaluation of unit-argument `₃F₂(-n, a, b; a + 1, b + 1; 1)` for
`Hypergeometric.generalized` over a topological field of characteristic zero. -/
theorem generalized_three_two_add_one {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (n : ℕ) {a b : K} (hab : b ≠ a)
    (ha : (ascPochhammer K n).eval (a + 1) ≠ 0) (hb : (ascPochhammer K n).eval (b + 1) ≠ 0) :
    Hypergeometric.generalized ![-(n : K), a, b] ![a + 1, b + 1] 1 =
      (n ! : K) / (b - a) *
        (b / (ascPochhammer K n).eval (a + 1) - a / (ascPochhammer K n).eval (b + 1)) := by
  rw [← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := n) (i₀ := 0) rfl]
  exact terminatingGeneralized_three_two_add_one n hab ha hb

end ThreeTwoIdentities

/-! ### 3. Shared Analytic Estimates for Bivariate Hypergeometric Series -/

section BivariateHelpers

private lemma ascPochhammer_ne_zero_of_add_natCast_ne_zero {σ : ℝ}
    (hσ : ∀ k : ℕ, σ + (k : ℝ) ≠ 0) (m : ℕ) : (ascPochhammer ℝ m).eval σ ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩; exact hσ k (by linear_combination hkc)

private lemma ascPochhammer_mono_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (k : ℕ) :
    (ascPochhammer ℝ k).eval u ≤ (ascPochhammer ℝ k).eval v := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hv_nn : 0 ≤ (ascPochhammer ℝ m).eval v := by
      rcases eq_or_lt_of_le (hu.trans huv) with rfl | hv_pos
      · cases m with
        | zero => simp
        | succ r => simp [ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero r)]
      · exact (ascPochhammer_pos m v hv_pos).le
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) hv_nn

private lemma abs_ascPochhammer_le (a : ℝ) (k : ℕ) :
    |(ascPochhammer ℝ k).eval a| ≤ (ascPochhammer ℝ k).eval (|a| + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    exact mul_le_mul ih
      (by linarith [abs_add_le a (k : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)])
      (abs_nonneg _) (ascPochhammer_pos k (|a| + 1) (by positivity)).le

private lemma ascPochhammer_div_factorial_mono {A : ℝ} (hA : 1 ≤ A) {m k : ℕ} (hmk : m ≤ k) :
    (ascPochhammer ℝ m).eval A / (m ! : ℝ) ≤ (ascPochhammer ℝ k).eval A / (k ! : ℝ) := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hstep : 1 ≤ (A + (r : ℝ)) / ((r : ℝ) + 1) := (one_le_div hr1_pos).mpr (by linarith)
    have hr_nn : 0 ≤ (ascPochhammer ℝ r).eval A / (r ! : ℝ) :=
      div_nonneg (ascPochhammer_pos r A (by linarith)).le (by positivity)
    calc (ascPochhammer ℝ m).eval A / (m ! : ℝ)
        ≤ ((ascPochhammer ℝ r).eval A / (r ! : ℝ)) * ((A + (r : ℝ)) / ((r : ℝ) + 1)) :=
          ih.trans (le_mul_of_one_le_right hr_nn hstep)
      _ = (ascPochhammer ℝ (r + 1)).eval A / ((r + 1)! : ℝ) := by
          rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one, mul_comm ((r : ℝ) + 1), div_mul_div_comm]

private lemma exists_pochhammer_ratio_bound (α σ : ℝ) :
    ∃ C > 0, ∀ k : ℕ,
      |(ascPochhammer ℝ k).eval α / (ascPochhammer ℝ k).eval σ| ≤
        C * ((ascPochhammer ℝ k).eval (|α - σ| + 1) / (k ! : ℝ)) := by
  let N : ℕ := ⌈|σ|⌉₊ + 1
  have htail_pos : 1 ≤ σ + (N : ℝ) := by
    have hle : |σ| ≤ ⌈|σ|⌉₊ := Nat.le_ceil |σ|
    have hneg : -|σ| ≤ σ := neg_abs_le σ
    dsimp only [N]; push_cast; linarith
  have hstep : ∀ j : ℕ, |(α + (N : ℝ) + (j : ℝ)) / (σ + (N : ℝ) + (j : ℝ))| ≤
      (|α - σ| + 1 + (j : ℝ)) / (1 + (j : ℝ)) := fun j ↦ by
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hden_ge : 1 + (j : ℝ) ≤ σ + (N : ℝ) + (j : ℝ) := by linarith
    have hden_pos : 0 < σ + (N : ℝ) + (j : ℝ) := by linarith
    have h1j_pos : 0 < 1 + (j : ℝ) := by positivity
    rw [abs_div, abs_of_pos hden_pos]
    have htri : |α + (N : ℝ) + (j : ℝ)| ≤ |α - σ| + (σ + (N : ℝ) + (j : ℝ)) := by
      rw [show |α + (N : ℝ) + (j : ℝ)| = |(α - σ) + (σ + (N : ℝ) + (j : ℝ))| by ring_nf]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos hden_pos])
    calc |α + (N : ℝ) + (j : ℝ)| / (σ + (N : ℝ) + (j : ℝ))
        ≤ (|α - σ| + (σ + (N : ℝ) + (j : ℝ))) / (σ + (N : ℝ) + (j : ℝ)) := by gcongr
      _ = |α - σ| / (σ + (N : ℝ) + (j : ℝ)) + 1 := by rw [add_div, div_self hden_pos.ne']
      _ ≤ |α - σ| / (1 + (j : ℝ)) + 1 := by gcongr
      _ = (|α - σ| + 1 + (j : ℝ)) / (1 + (j : ℝ)) := by field_simp [h1j_pos.ne']; ring
  have htail : ∀ m : ℕ,
      |(ascPochhammer ℝ m).eval (α + N) / (ascPochhammer ℝ m).eval (σ + N)| ≤
        (ascPochhammer ℝ m).eval (|α - σ| + 1) / (m ! : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfac : (((m + 1)! : ℕ) : ℝ) = (m ! : ℝ) * (1 + (m : ℝ)) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, hfac,
        ← div_mul_div_comm, ← div_mul_div_comm, abs_mul]
      exact mul_le_mul ih (hstep m) (abs_nonneg _)
        (div_nonneg (ascPochhammer_pos m (|α - σ| + 1) (by positivity)).le (by positivity))
  let f : ℕ → ℝ := fun k ↦
    |(ascPochhammer ℝ k).eval α / (ascPochhammer ℝ k).eval σ| /
      ((ascPochhammer ℝ k).eval (|α - σ| + 1) / (k ! : ℝ))
  let C₀ : ℝ := ∑ k ∈ range (N + 1), f k
  let C₁ : ℝ := |(ascPochhammer ℝ N).eval α / (ascPochhammer ℝ N).eval σ|
  let C : ℝ := C₀ + C₁ + 1
  have hC0_nn : 0 ≤ C₀ := sum_nonneg fun k _ ↦
    div_nonneg (abs_nonneg _)
      (div_nonneg (ascPochhammer_pos k (|α - σ| + 1) (by positivity)).le (by positivity))
  have hC1_nn : 0 ≤ C₁ := abs_nonneg _
  refine ⟨C, by positivity, fun k ↦ ?_⟩
  have hpos_rhs : 0 < (ascPochhammer ℝ k).eval (|α - σ| + 1) / (k ! : ℝ) :=
    div_pos (ascPochhammer_pos k (|α - σ| + 1) (by positivity))
      (Nat.cast_pos.mpr k.factorial_pos)
  by_cases hkN : k ≤ N
  · have hfk_le : f k ≤ C₀ := single_le_sum (f := f) (fun j _ ↦
      div_nonneg (abs_nonneg _)
        (div_nonneg (ascPochhammer_pos j (|α - σ| + 1) (by positivity)).le (by positivity)))
      (mem_range.mpr (Nat.lt_succ_of_le hkN))
    have hfk_C : f k ≤ C := hfk_le.trans (by dsimp only [C]; linarith)
    exact (div_le_iff₀ hpos_rhs).mp hfk_C
  · have hNk : N ≤ k := by omega
    let m : ℕ := k - N
    rw [show k = N + m by omega, ascPochhammer_add_eq α N m, ascPochhammer_add_eq σ N m,
      ← div_mul_div_comm, abs_mul]
    exact (mul_le_mul_of_nonneg_left (htail m) hC1_nn).trans
      ((mul_le_mul_of_nonneg_left
          (ascPochhammer_div_factorial_mono (by linarith [abs_nonneg (α - σ)])
            (Nat.le_add_left m N)) hC1_nn).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (div_nonneg (ascPochhammer_pos (N + m) (|α - σ| + 1) (by positivity)).le
            (by positivity))))

private lemma hasSum_one_sub_rpow_neg_real (b : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * r ^ n) ((1 - r) ^ (-b)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := b) hr
  rw [Real.rpow_neg (by linarith [(abs_lt.mp hr).2]), ← one_div]
  refine h.congr_fun fun n ↦ ?_
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have heq : (ascPochhammer ℝ n).eval b / (n ! : ℝ) = Ring.multichoose b n := by
    rw [div_eq_iff hn, ← hmc, mul_comm]
  rw [heq]

private lemma summable_ascPochhammer_div_factorial_pow (A : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (ascPochhammer ℝ n).eval A / (n ! : ℝ) * r ^ n) :=
  (hasSum_one_sub_rpow_neg_real A (by rwa [abs_of_nonneg hr0])).summable

private lemma summable_norm_binom_mul (β : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun m : ℕ ↦ ‖(ascPochhammer ℝ m).eval β / (m ! : ℝ) * z ^ m‖) := by
  refine (summable_ascPochhammer_div_factorial_pow (|β| + 1) (abs_nonneg z) hz).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hmf : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hmf]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (abs_ascPochhammer_le β m) hmf.le) (pow_nonneg (abs_nonneg z) m)

private lemma exists_binom_pow_bound (β : ℝ) {r ρ : ℝ} (hr0 : 0 ≤ r) (hρ0 : 0 < ρ) (hrρ : r < ρ) :
    ∃ S ≥ 0, ∀ m : ℕ, ∀ z : ℝ, |z| ≤ r →
      |(ascPochhammer ℝ m).eval β| / (m ! : ℝ) * |z| ^ m ≤ S * ρ ^ m := by
  have hq0 : 0 ≤ r / ρ := div_nonneg hr0 hρ0.le
  have hq1 : r / ρ < 1 := (div_lt_one hρ0).mpr hrρ
  have hs := summable_ascPochhammer_div_factorial_pow (|β| + 1) hq0 hq1
  let S : ℝ := ∑' m : ℕ, (ascPochhammer ℝ m).eval (|β| + 1) / (m ! : ℝ) * (r / ρ) ^ m
  refine ⟨S, tsum_nonneg fun m ↦
    mul_nonneg (div_nonneg (ascPochhammer_pos m (|β| + 1) (by positivity)).le (by positivity))
      (pow_nonneg hq0 m), fun m z hz ↦ ?_⟩
  have hpow : |z| ^ m ≤ (r / ρ) ^ m * ρ ^ m := by
    rw [← mul_pow, div_mul_cancel₀ _ hρ0.ne']; exact pow_le_pow_left₀ (abs_nonneg z) hz m
  have hterm_le : (ascPochhammer ℝ m).eval (|β| + 1) / (m ! : ℝ) * (r / ρ) ^ m ≤ S :=
    hs.le_tsum m fun k _ ↦
      mul_nonneg (div_nonneg (ascPochhammer_pos k (|β| + 1) (by positivity)).le (by positivity))
        (pow_nonneg hq0 k)
  calc |(ascPochhammer ℝ m).eval β| / (m ! : ℝ) * |z| ^ m
      ≤ (ascPochhammer ℝ m).eval (|β| + 1) / (m ! : ℝ) * ((r / ρ) ^ m * ρ ^ m) :=
        mul_le_mul (div_le_div_of_nonneg_right (abs_ascPochhammer_le β m) (by positivity))
          hpow (pow_nonneg (abs_nonneg z) m)
          (div_nonneg (ascPochhammer_pos m (|β| + 1) (by positivity)).le (by positivity))
    _ = ((ascPochhammer ℝ m).eval (|β| + 1) / (m ! : ℝ) * (r / ρ) ^ m) * ρ ^ m := by ring
    _ ≤ S * ρ ^ m := mul_le_mul_of_nonneg_right hterm_le (pow_nonneg hρ0.le m)

private lemma summable_diag_pochhammer_prod {A ρ : ℝ} (hA : 1 ≤ A) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (K : ℝ) (hK : 0 ≤ K) :
    Summable (fun p : ℕ × ℕ ↦
      K * ((ascPochhammer ℝ (p.1 + p.2)).eval A / ((p.1 + p.2)! : ℝ) * ρ ^ (p.1 + p.2))) := by
  have hA_pos : 0 < A := by linarith
  have hdom_k : Summable (fun k : ℕ ↦
      (k + 1 : ℝ) * ((ascPochhammer ℝ k).eval A / (k ! : ℝ) * ρ ^ k)) := by
    have h1 := (summable_ascPochhammer_div_factorial_pow (A + 1) hρ0.le hρ1).mul_left A
    refine h1.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity)
        (mul_nonneg (div_nonneg (ascPochhammer_pos k A hA_pos).le (by positivity))
          (pow_nonneg hρ0.le k))) fun k ↦ ?_
    have hstep : A * (ascPochhammer ℝ k).eval (A + 1) = (A + k) * (ascPochhammer ℝ k).eval A := by
      rw [← Hypergeometric.ascPochhammer_eval_succ_left, ascPochhammer_succ_eval, mul_comm]
    calc (k + 1 : ℝ) * ((ascPochhammer ℝ k).eval A / (k ! : ℝ) * ρ ^ k)
        ≤ (A + k) * ((ascPochhammer ℝ k).eval A / (k ! : ℝ) * ρ ^ k) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (div_nonneg (ascPochhammer_pos k A hA_pos).le (by positivity))
              (pow_nonneg hρ0.le k))
      _ = A * ((ascPochhammer ℝ k).eval (A + 1) / (k ! : ℝ) * ρ ^ k) := by
          linear_combination -(ρ ^ k / (k ! : ℝ)) * hstep
  have hmaj_sig : Summable (fun s : Σ k : ℕ, Fin (k + 1) ↦
      K * ((ascPochhammer ℝ s.1).eval A / (s.1 ! : ℝ) * ρ ^ s.1)) := by
    rw [summable_sigma_of_nonneg fun s ↦ mul_nonneg hK
      (mul_nonneg (div_nonneg (ascPochhammer_pos s.1 A hA_pos).le (by positivity))
        (pow_nonneg hρ0.le s.1))]
    refine ⟨fun _ ↦ Summable.of_finite, (hdom_k.mul_left K).congr fun k ↦ ?_⟩
    dsimp only; rw [tsum_fintype, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  refine (Equiv.summable_iff antidiagSigmaEquiv).mp (hmaj_sig.congr fun ⟨k, ⟨m, hm⟩⟩ ↦ ?_)
  have hk : m + (k - m) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
  change K * ((ascPochhammer ℝ k).eval A / (k ! : ℝ) * ρ ^ k) =
    K * ((ascPochhammer ℝ (m + (k - m))).eval A / ((m + (k - m))! : ℝ) * ρ ^ (m + (k - m)))
  rw [hk]

private lemma beta_euler_cauchy_series {α σ : ℝ} (hα : 0 < α) (hασ : α < σ)
    {a b : ℕ → ℝ} (ha_norm : Summable (fun m ↦ ‖a m‖)) (hb_norm : Summable (fun n ↦ ‖b n‖))
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun m ↦ a m * u ^ m) (g₁ u))
    (hg₂ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n ↦ b n * u ^ n) (g₂ u)) :
    (Real.Gamma σ / (Real.Gamma α * Real.Gamma (σ - α))) *
        ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ (σ - α - 1) * g₁ u * g₂ u =
      ∑' k : ℕ, ((ascPochhammer ℝ k).eval α / (ascPochhammer ℝ k).eval σ) *
        ∑ m ∈ range (k + 1), a m * b (k - m) := by
  have hσα : 0 < σ - α := sub_pos.mpr hασ
  have hσ_pos : 0 < σ := hα.trans hασ
  let c : ℕ → ℝ := fun k ↦ ∑ m ∈ range (k + 1), a m * b (k - m)
  have hc_norm : Summable (fun k ↦ ‖c k‖) :=
    summable_norm_sum_mul_range_of_summable_norm ha_norm hb_norm
  have hbeta := hasSum_beta_power_series hα hσα hc_norm
    (f := fun u ↦ u ^ (α - 1) * (1 - u) ^ (σ - α - 1) * g₁ u * g₂ u)
    fun u ⟨hu0, hu1⟩ ↦ by
      let au : ℕ → ℝ := fun m ↦ a m * u ^ m
      let bu : ℕ → ℝ := fun n ↦ b n * u ^ n
      have hau_norm : Summable (fun m ↦ ‖au m‖) :=
        ha_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
          dsimp only [au]; rw [norm_mul, norm_pow, Real.norm_of_nonneg hu0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hu0.le hu1.le)
      have hbu_norm : Summable (fun n ↦ ‖bu n‖) :=
        hb_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          dsimp only [bu]; rw [norm_mul, norm_pow, Real.norm_of_nonneg hu0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hu0.le hu1.le)
      have hcauchy : HasSum (fun k ↦ ∑ m ∈ range (k + 1), au m * bu (k - m)) (g₁ u * g₂ u) := by
        have h := hasSum_sum_range_mul_of_summable_norm hau_norm hbu_norm
        rwa [(hg₁ u ⟨hu0, hu1⟩).tsum_eq, (hg₂ u ⟨hu0, hu1⟩).tsum_eq] at h
      rw [show u ^ (α - 1) * (1 - u) ^ (σ - α - 1) * g₁ u * g₂ u =
        (u ^ (α - 1) * (1 - u) ^ (σ - α - 1)) * (g₁ u * g₂ u) by ring]
      refine (hcauchy.mul_left (u ^ (α - 1) * (1 - u) ^ (σ - α - 1))).congr_fun fun k ↦ ?_
      simp only [smul_eq_mul, c]
      have hsum_u : (∑ m ∈ range (k + 1), a m * b (k - m)) * u ^ k =
          ∑ m ∈ range (k + 1), au m * bu (k - m) := by
        rw [sum_mul]; refine sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
        have hpow : u ^ k = u ^ m * u ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le hmk]
        dsimp only [au, bu]; rw [hpow]; ring
      rw [← hsum_u]; ring
  rw [← hbeta.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGσα : Real.Gamma (σ - α) ≠ 0 := (Real.Gamma_pos_of_pos hσα).ne'
  have hGσ : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ_pos).ne'
  have hGαk := (div_eq_iff hGα).mp
    (Real.Gamma_add_nat_div_Gamma_eq (n := k) α fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hGσk := (div_eq_iff hGσ).mp
    (Real.Gamma_add_nat_div_Gamma_eq (n := k) σ fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hpoch_σ := ascPochhammer_ne_zero_of_add_natCast_ne_zero (σ := σ) (fun j ↦ by positivity) k
  have hpref : Real.Gamma σ / (Real.Gamma α * Real.Gamma (σ - α)) *
      ProbabilityTheory.beta (α + k) (σ - α) =
      (ascPochhammer ℝ k).eval α / (ascPochhammer ℝ k).eval σ := by
    rw [ProbabilityTheory.beta, show α + (k : ℝ) + (σ - α) = σ + k by ring, hGαk, hGσk]
    field_simp [hGα, hGσα, hGσ, hpoch_σ]
  simp only [smul_eq_mul, ← mul_assoc, hpref, c]

end BivariateHelpers

/-! ### 4. Appell's First Hypergeometric Function `F₁` -/

section AppellF1

/-- The `(m, n)`-th series term of Appell's first hypergeometric function
`F₁[α, β₁, β₂; σ; x, y]`. -/
@[nolint defsWithUnderscore]
noncomputable def appellF1Coeff {K : Type*} [Field K] (α β₁ β₂ σ x y : K) (m n : ℕ) : K :=
  ((ascPochhammer K (m + n)).eval α * (ascPochhammer K m).eval β₁ *
      (ascPochhammer K n).eval β₂) /
    ((ascPochhammer K (m + n)).eval σ * (m ! : K) * (n ! : K)) * x ^ m * y ^ n

/-- Definitional expansion of `appellF1Coeff`. -/
theorem appellF1Coeff_def {K : Type*} [Field K] (α β₁ β₂ σ x y : K) (m n : ℕ) :
    appellF1Coeff α β₁ β₂ σ x y m n =
      ((ascPochhammer K (m + n)).eval α * (ascPochhammer K m).eval β₁ *
          (ascPochhammer K n).eval β₂) /
        ((ascPochhammer K (m + n)).eval σ * (m ! : K) * (n ! : K)) * x ^ m * y ^ n := by rfl

@[simp, grind =]
theorem appellF1Coeff_zero_zero {K : Type*} [Field K] (α β₁ β₂ σ x y : K) :
    appellF1Coeff α β₁ β₂ σ x y 0 0 = 1 := by simp [appellF1Coeff_def]

@[simp, grind =]
theorem appellF1Coeff_zero_x {K : Type*} [Field K] (α β₁ β₂ σ y : K) {m : ℕ} (hm : m ≠ 0)
    (n : ℕ) : appellF1Coeff α β₁ β₂ σ 0 y m n = 0 := by simp [appellF1Coeff_def, zero_pow hm]

@[simp, grind =]
theorem appellF1Coeff_zero_y {K : Type*} [Field K] (α β₁ β₂ σ x : K) (m : ℕ) {n : ℕ}
    (hn : n ≠ 0) : appellF1Coeff α β₁ β₂ σ x 0 m n = 0 := by simp [appellF1Coeff_def, zero_pow hn]

/-- Symmetry of `appellF1Coeff` under swapping `(β₁, x, m)` and `(β₂, y, n)`. -/
theorem appellF1Coeff_swap {K : Type*} [Field K] (α β₁ β₂ σ x y : K) (m n : ℕ) :
    appellF1Coeff α β₁ β₂ σ x y m n = appellF1Coeff α β₂ β₁ σ y x n m := by
  rw [appellF1Coeff_def, appellF1Coeff_def, Nat.add_comm m n]; ring

/-- Appell's first hypergeometric function `F₁[α, β₁, β₂; σ; x, y]` over `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def appellF1 (α β₁ β₂ σ x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, appellF1Coeff α β₁ β₂ σ x y p.1 p.2

/-- Definitional expansion of `appellF1`. -/
theorem appellF1_def (α β₁ β₂ σ x y : ℝ) :
    appellF1 α β₁ β₂ σ x y = ∑' p : ℕ × ℕ, appellF1Coeff α β₁ β₂ σ x y p.1 p.2 := by rfl

@[simp, grind =]
theorem appellF1_zero_zero (α β₁ β₂ σ : ℝ) : appellF1 α β₁ β₂ σ 0 0 = 1 := by
  rw [appellF1_def, tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨m, n⟩ hne
    by_cases hm : m = 0
    · subst hm; exact appellF1Coeff_zero_y α β₁ β₂ σ 0 0 (fun h ↦ hne (Prod.ext rfl h))
    · exact appellF1Coeff_zero_x α β₁ β₂ σ 0 hm n

@[simp, grind =]
theorem appellF1_zero_first (β₁ β₂ σ x y : ℝ) : appellF1 0 β₁ β₂ σ x y = 1 := by
  rw [appellF1_def, tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨m, n⟩ hne
    have hmn : m + n ≠ 0 := fun h ↦
      hne (Prod.ext (Nat.eq_zero_of_add_eq_zero_right h) (Nat.eq_zero_of_add_eq_zero_left h))
    simp [appellF1Coeff_def, ascPochhammer_ne_zero_eval_zero ℝ hmn]

/-- Symmetry of `appellF1` under swapping `(β₁, x)` and `(β₂, y)`. -/
theorem appellF1_swap (α β₁ β₂ σ x y : ℝ) :
    appellF1 α β₁ β₂ σ x y = appellF1 α β₂ β₁ σ y x := by
  rw [appellF1_def, appellF1_def, ← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
  exact tsum_congr fun ⟨m, n⟩ ↦ appellF1Coeff_swap α β₁ β₂ σ x y n m

/-- Total-degree `M` polynomial truncation `∑_{m + n ≤ M} appellF1Coeff α β₁ β₂ σ x y m n`. -/
noncomputable def terminatingAppellF1 {K : Type*} [Field K] (M : ℕ) (α β₁ β₂ σ x y : K) : K :=
  ∑ m ∈ range (M + 1), ∑ n ∈ range (M - m + 1), appellF1Coeff α β₁ β₂ σ x y m n

/-- Definitional expansion of `terminatingAppellF1`. -/
theorem terminatingAppellF1_def {K : Type*} [Field K] (M : ℕ) (α β₁ β₂ σ x y : K) :
    terminatingAppellF1 M α β₁ β₂ σ x y =
      ∑ m ∈ range (M + 1), ∑ n ∈ range (M - m + 1), appellF1Coeff α β₁ β₂ σ x y m n := by rfl

@[simp, grind =]
theorem terminatingAppellF1_zero {K : Type*} [Field K] (α β₁ β₂ σ x y : K) :
    terminatingAppellF1 0 α β₁ β₂ σ x y = 1 := by simp [terminatingAppellF1_def]

/-- Specialization `β₁ = 0` of `terminatingAppellF1`: collapses to the univariate partial sum. -/
theorem terminatingAppellF1_zero_beta1 {K : Type*} [Field K] (M : ℕ) (α β₂ σ x y : K) :
    terminatingAppellF1 M α 0 β₂ σ x y =
      ∑ n ∈ range (M + 1), ((ascPochhammer K n).eval α * (ascPochhammer K n).eval β₂) /
        ((ascPochhammer K n).eval σ * (n ! : K)) * y ^ n := by
  rw [terminatingAppellF1_def, sum_eq_single 0]
  · simp only [Nat.sub_zero]; exact sum_congr rfl fun n _ ↦ by simp [appellF1Coeff_def]
  · intro m _ hm
    exact sum_eq_zero fun n _ ↦ by simp [appellF1Coeff_def, ascPochhammer_ne_zero_eval_zero K hm]
  · simp

/-- Under totalized field division at `σ = -(M : ℝ)` (where `(-M)_{m+n} = 0` for `m + n > M`),
`appellF1` agrees with `terminatingAppellF1 M`, which evaluates `(-M)_{m+n}` only on `m + n ≤ M`. -/
theorem appellF1_neg_natCast_eq_terminatingAppellF1 (M : ℕ) (α β₁ β₂ x y : ℝ) :
    appellF1 α β₁ β₂ (-(M : ℝ)) x y = terminatingAppellF1 M α β₁ β₂ (-(M : ℝ)) x y := by
  let S : Finset (ℕ × ℕ) := (range (M + 1)).biUnion fun m ↦
    (range (M - m + 1)).map ⟨Prod.mk m, Prod.mk_right_injective m⟩
  rw [appellF1_def, terminatingAppellF1_def, tsum_eq_sum (s := S)]
  · rw [sum_biUnion]
    · exact sum_congr rfl fun m _ ↦ by rw [sum_map]; rfl
    · intro m₁ _ m₂ _ hne s hs₁ hs₂ p hp
      obtain ⟨_, _, hp₁⟩ := mem_map.mp (hs₁ hp)
      obtain ⟨_, _, hp₂⟩ := mem_map.mp (hs₂ hp)
      exact (hne (congrArg Prod.fst (hp₁.trans hp₂.symm))).elim
  · rintro ⟨m, n⟩ hp
    have hgt : M < m + n := by
      by_contra hle; push Not at hle; apply hp
      exact mem_biUnion.mpr ⟨m, mem_range.mpr (by omega),
        mem_map.mpr ⟨n, mem_range.mpr (by omega), rfl⟩⟩
    simp [appellF1Coeff_def, ascPochhammer_eval_neg_natCast_of_lt hgt]

/-- Absolute convergence of Appell's `F₁` double series on `|x| < 1`, `|y| < 1`. -/
theorem summable_norm_appellF1Coeff (α β₁ β₂ σ : ℝ) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖appellF1Coeff α β₁ β₂ σ x y p.1 p.2‖) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pochhammer_ratio_bound α σ
  let r : ℝ := max |x| |y|
  have hr0 : 0 ≤ r := le_trans (abs_nonneg x) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hx hy
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hrρ : r < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  obtain ⟨S₁, hS1_nn, hm_le⟩ := exists_binom_pow_bound β₁ hr0 hρ_pos hrρ
  obtain ⟨S₂, hS2_nn, hn_le⟩ := exists_binom_pow_bound β₂ hr0 hρ_pos hrρ
  let A : ℝ := |α - σ| + 1
  refine (summable_diag_pochhammer_prod (A := A)
    (by dsimp only [A]; linarith [abs_nonneg (α - σ)]) hρ_pos hρ1 (C * S₁ * S₂)
    (by positivity)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
  rw [Real.norm_eq_abs, appellF1Coeff_def]
  have hmf_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  have hnf_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  have halg : ((ascPochhammer ℝ (m + n)).eval α * (ascPochhammer ℝ m).eval β₁ *
        (ascPochhammer ℝ n).eval β₂) /
      ((ascPochhammer ℝ (m + n)).eval σ * (m ! : ℝ) * (n ! : ℝ)) * x ^ m * y ^ n =
      ((ascPochhammer ℝ (m + n)).eval α / (ascPochhammer ℝ (m + n)).eval σ) *
        ((ascPochhammer ℝ m).eval β₁ / (m ! : ℝ) * x ^ m) *
        ((ascPochhammer ℝ n).eval β₂ / (n ! : ℝ) * y ^ n) := by ring
  rw [halg, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_div ((ascPochhammer ℝ m).eval β₁), abs_div ((ascPochhammer ℝ n).eval β₂),
    abs_pow, abs_pow, abs_of_pos hmf_pos, abs_of_pos hnf_pos]
  have hnn12 : 0 ≤ (C * ((ascPochhammer ℝ (m + n)).eval A / ((m + n)! : ℝ))) * (S₁ * ρ ^ m) :=
    mul_nonneg (mul_nonneg hC_pos.le
      (div_nonneg (ascPochhammer_pos (m + n) A (by positivity)).le (by positivity)))
      (mul_nonneg hS1_nn (pow_nonneg hρ_pos.le m))
  rw [show (C * S₁ * S₂) * ((ascPochhammer ℝ (m + n)).eval A / ((m + n)! : ℝ) * ρ ^ (m + n)) =
    (C * ((ascPochhammer ℝ (m + n)).eval A / ((m + n)! : ℝ))) * (S₁ * ρ ^ m) * (S₂ * ρ ^ n) by
      rw [pow_add]; ring]
  exact mul_le_mul
    (mul_le_mul (hC (m + n)) (hm_le m x (le_max_left _ _)) (by positivity)
      (mul_nonneg hC_pos.le
        (div_nonneg (ascPochhammer_pos (m + n) A (by positivity)).le (by positivity))))
    (hn_le n y (le_max_right _ _)) (by positivity) hnn12

/-- Iterated double-series representation of `appellF1` on `|x| < 1`, `|y| < 1`. -/
theorem appellF1_eq_tsum_tsum (α β₁ β₂ σ : ℝ) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    appellF1 α β₁ β₂ σ x y = ∑' m : ℕ, ∑' n : ℕ, appellF1Coeff α β₁ β₂ σ x y m n := by
  have hsum := (summable_norm_appellF1Coeff α β₁ β₂ σ hx hy).of_norm
  rw [appellF1_def, hsum.tsum_prod' (fun m ↦ hsum.comp_injective (Prod.mk_right_injective m))]

/-- Iterated Gauss `₂F₁` expansion of Appell's `F₁` on `|x| < 1`, `|y| < 1` when
`σ + k ≠ 0` for all `k : ℕ`. -/
theorem appellF1_eq_tsum_ordinaryHypergeometric (α β₁ β₂ : ℝ) {σ x y : ℝ}
    (hσ : ∀ k : ℕ, σ + (k : ℝ) ≠ 0) (hx : |x| < 1) (hy : |y| < 1) :
    appellF1 α β₁ β₂ σ x y =
      ∑' m : ℕ, ((ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval β₁) /
          ((ascPochhammer ℝ m).eval σ * (m ! : ℝ)) *
        ordinaryHypergeometric (α + (m : ℝ)) β₂ (σ + (m : ℝ)) y * x ^ m := by
  rw [appellF1_eq_tsum_tsum α β₁ β₂ σ hx hy]
  refine tsum_congr fun m ↦ ?_
  have hσm := ascPochhammer_ne_zero_of_add_natCast_ne_zero hσ m
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hterm : ∀ n : ℕ, appellF1Coeff α β₁ β₂ σ x y m n =
      (((ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval β₁) /
          ((ascPochhammer ℝ m).eval σ * (m ! : ℝ)) * x ^ m) *
        (ordinaryHypergeometricCoefficient (α + (m : ℝ)) β₂ (σ + (m : ℝ)) n * y ^ n) := by
    intro n
    have hσmn := ascPochhammer_ne_zero_of_add_natCast_ne_zero (σ := σ + (m : ℝ))
      (fun k ↦ by simpa [add_assoc, ← Nat.cast_add] using hσ (m + k)) n
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [appellF1Coeff_def, ascPochhammer_add_eq α m n, ascPochhammer_add_eq σ m n]
    dsimp only [ordinaryHypergeometricCoefficient]; field_simp [hσm, hmf, hσmn, hnf]
  simp_rw [hterm, tsum_mul_left,
    (hasSum_ordinaryHypergeometric (α + (m : ℝ)) β₂ (σ + (m : ℝ))
      (by simpa [Real.norm_eq_abs] using hy)).tsum_eq]; ring

/-- Symmetric iterated Gauss `₂F₁` expansion of Appell's `F₁` summing `m` inside and `n` outside. -/
theorem appellF1_eq_tsum_ordinaryHypergeometric_symm (α β₁ β₂ : ℝ) {σ x y : ℝ}
    (hσ : ∀ k : ℕ, σ + (k : ℝ) ≠ 0) (hx : |x| < 1) (hy : |y| < 1) :
    appellF1 α β₁ β₂ σ x y =
      ∑' n : ℕ, ((ascPochhammer ℝ n).eval α * (ascPochhammer ℝ n).eval β₂) /
          ((ascPochhammer ℝ n).eval σ * (n ! : ℝ)) *
        ordinaryHypergeometric (α + (n : ℝ)) β₁ (σ + (n : ℝ)) x * y ^ n := by
  rw [appellF1_swap, appellF1_eq_tsum_ordinaryHypergeometric α β₂ β₁ hσ hy hx]

/-- Specialization `β₁ = 0`: `F₁[α, 0, β₂; σ; x, y] = ₂F₁(α, β₂; σ | y)`. -/
@[simp]
theorem appellF1_zero_beta1 (α β₂ σ x y : ℝ) :
    appellF1 α 0 β₂ σ x y = ordinaryHypergeometric α β₂ σ y := by
  rw [appellF1_def, ordinaryHypergeometric_eq_tsum]
  have hsupp : Function.support (fun p : ℕ × ℕ ↦ appellF1Coeff α 0 β₂ σ x y p.1 p.2) ⊆
      Set.range (fun n : ℕ ↦ ((0 : ℕ), n)) := by
    rintro ⟨m, n⟩ hp; rw [Function.mem_support] at hp
    rcases eq_or_ne m 0 with rfl | hm
    · exact ⟨n, rfl⟩
    · exact (hp (by simp [appellF1Coeff_def, ascPochhammer_ne_zero_eval_zero ℝ hm])).elim
  rw [← (Prod.mk_right_injective 0).tsum_eq hsupp]
  exact tsum_congr fun n ↦ by
    simp only [appellF1Coeff_def, zero_add, ascPochhammer_zero, eval_one, mul_one,
      Nat.factorial_zero, Nat.cast_one, pow_zero, smul_eq_mul, div_eq_mul_inv, mul_inv]; ring

/-- Specialization `β₂ = 0`: `F₁[α, β₁, 0; σ; x, y] = ₂F₁(α, β₁; σ | x)`. -/
@[simp]
theorem appellF1_zero_beta2 (α β₁ σ x y : ℝ) :
    appellF1 α β₁ 0 σ x y = ordinaryHypergeometric α β₁ σ x := by
  rw [appellF1_swap, appellF1_zero_beta1]

/-- Picard's single Euler-type integral functional for Appell's `F₁`. -/
@[nolint defsWithUnderscore]
noncomputable def appellF1PicardIntegral (α β₁ β₂ σ x y : ℝ) : ℝ :=
  (Real.Gamma σ / (Real.Gamma α * Real.Gamma (σ - α))) *
    ∫ u in (0 : ℝ)..1,
      u ^ (α - 1) * (1 - u) ^ (σ - α - 1) * (1 - x * u) ^ (-β₁) * (1 - y * u) ^ (-β₂)

/-- Definitional expansion of `appellF1PicardIntegral`. -/
theorem appellF1PicardIntegral_def (α β₁ β₂ σ x y : ℝ) :
    appellF1PicardIntegral α β₁ β₂ σ x y =
      (Real.Gamma σ / (Real.Gamma α * Real.Gamma (σ - α))) * ∫ u in (0 : ℝ)..1,
        u ^ (α - 1) * (1 - u) ^ (σ - α - 1) * (1 - x * u) ^ (-β₁) * (1 - y * u) ^ (-β₂) := by rfl

/-- Picard's Euler integral representation of Appell's `F₁` (`0 < α < σ`, `|x| < 1`, `|y| < 1`). -/
theorem appellF1_eq_appellF1PicardIntegral {α : ℝ} (β₁ β₂ : ℝ) {σ x y : ℝ}
    (hα : 0 < α) (hασ : α < σ) (hx : |x| < 1) (hy : |y| < 1) :
    appellF1 α β₁ β₂ σ x y = appellF1PicardIntegral α β₁ β₂ σ x y := by
  rw [appellF1PicardIntegral_def,
    beta_euler_cauchy_series hα hασ (summable_norm_binom_mul β₁ hx)
      (summable_norm_binom_mul β₂ hy)
      (fun u ⟨hu0, hu1⟩ ↦ by
        have hxu : |x * u| < 1 := by
          rw [abs_mul, abs_of_pos hu0]
          exact (mul_le_of_le_one_right (abs_nonneg x) hu1.le).trans_lt hx
        exact (hasSum_one_sub_rpow_neg_real β₁ hxu).congr_fun fun _ ↦ by rw [mul_pow]; ring)
      (fun u ⟨hu0, hu1⟩ ↦ by
        have hyu : |y * u| < 1 := by
          rw [abs_mul, abs_of_pos hu0]
          exact (mul_le_of_le_one_right (abs_nonneg y) hu1.le).trans_lt hy
        exact (hasSum_one_sub_rpow_neg_real β₂ hyu).congr_fun fun _ ↦ by rw [mul_pow]; ring)]
  have hF1_sum := summable_norm_appellF1Coeff α β₁ β₂ σ hx hy
  rw [appellF1_eq_tsum_tsum α β₁ β₂ σ hx hy, tsum_comm_of_summable_norm _ hF1_sum,
    tsum_cauchy_diag (fun m n ↦ appellF1Coeff α β₁ β₂ σ x y m n) hF1_sum]
  refine tsum_congr fun k ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
  rw [appellF1Coeff_def, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))]; ring

/-- Special case `σ = γ + 1` of Picard's Euler integral for Appell's `F₁` (`0 < γ`, `|x| < 1`,
`|y| < 1`). -/
theorem appellF1_add_one_eq_integral {γ : ℝ} (β₁ β₂ : ℝ) {x y : ℝ}
    (hγ : 0 < γ) (hx : |x| < 1) (hy : |y| < 1) :
    appellF1 γ β₁ β₂ (γ + 1) x y =
      γ * ∫ u in (0 : ℝ)..1, u ^ (γ - 1) * (1 - x * u) ^ (-β₁) * (1 - y * u) ^ (-β₂) := by
  rw [appellF1_eq_appellF1PicardIntegral β₁ β₂ hγ (by linarith) hx hy,
    appellF1PicardIntegral_def]
  have hGγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hpref : Real.Gamma (γ + 1) / (Real.Gamma γ * Real.Gamma (γ + 1 - γ)) = γ := by
    rw [add_sub_cancel_left, Real.Gamma_one, mul_one, Real.Gamma_add_one hγ.ne']; field_simp [hGγ]
  rw [hpref]; congr 1
  refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards with u _; rw [show γ + 1 - γ - 1 = (0 : ℝ) by ring, Real.rpow_zero, mul_one]

private lemma lt_one_half_of_abs_div_sub_one_lt_one {z : ℝ} (hz : |z| < 1)
    (hz' : |z / (z - 1)| < 1) : z < 1 / 2 := by
  have h1z_pos : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have hdiv : |z| / (1 - z) < 1 := by rwa [abs_div, abs_sub_comm, abs_of_pos h1z_pos] at hz'
  linarith [(div_lt_one h1z_pos).mp hdiv, le_abs_self z]

/-- Picard's transformation for Appell's `F₁` when `σ + k ≠ 0` for all `k : ℕ` and both `(x, y)`
and `(x / (x - 1), y / (y - 1))` lie in `(-1, 1)^2`. -/
theorem appellF1_picard_transform (α β₁ β₂ : ℝ) {σ x y : ℝ}
    (hσ : ∀ k : ℕ, σ + (k : ℝ) ≠ 0)
    (hx : |x| < 1) (hy : |y| < 1)
    (hx' : |x / (x - 1)| < 1) (hy' : |y / (y - 1)| < 1) :
    appellF1 α β₁ β₂ σ x y =
      (1 - x) ^ (-β₁) * (1 - y) ^ (-β₂) *
        appellF1 (σ - α) β₁ β₂ σ (x / (x - 1)) (y / (y - 1)) := by
  have hx_half := lt_one_half_of_abs_div_sub_one_lt_one hx hx'
  have hy_half := lt_one_half_of_abs_div_sub_one_lt_one hy hy'
  let y' : ℝ := y / (y - 1)
  have hy'_norm : ‖y'‖ < 1 := by rwa [Real.norm_eq_abs]
  let B : ℕ → ℕ → ℝ := fun m n ↦
    ((ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval β₁ *
        (ascPochhammer ℝ n).eval (σ - α) * (ascPochhammer ℝ n).eval β₂) /
      ((ascPochhammer ℝ (m + n)).eval σ * (m ! : ℝ) * (n ! : ℝ)) * x ^ m * y' ^ n
  have hB_step1 : appellF1 α β₁ β₂ σ x y =
      (1 - y) ^ (-β₂) * ∑' m : ℕ, ∑' n : ℕ, B m n := by
    rw [appellF1_eq_tsum_ordinaryHypergeometric α β₁ β₂ hσ hx hy, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hσm : ∀ k : ℕ, (σ + (m : ℝ)) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, ← Nat.cast_add] using hσ (m + k)
    have hpf_y : ordinaryHypergeometric (α + (m : ℝ)) β₂ (σ + (m : ℝ)) y =
        (1 - y) ^ (-β₂) * ordinaryHypergeometric (σ - α) β₂ (σ + (m : ℝ)) y' := by
      rw [ordinaryHypergeometric_symm (α + (m : ℝ)) β₂,
        Real.ordinaryHypergeometric_pfaff_transform β₂ (α + (m : ℝ)) hσm (abs_lt.mp hy).1 hy_half,
        show (σ + (m : ℝ)) - (α + (m : ℝ)) = σ - α by ring,
        ordinaryHypergeometric_symm β₂ (σ - α)]
    have hσm0 := ascPochhammer_ne_zero_of_add_natCast_ne_zero hσ m
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hB_row : ∀ n : ℕ, B m n =
        (((ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval β₁) /
            ((ascPochhammer ℝ m).eval σ * (m ! : ℝ)) * x ^ m) *
          (ordinaryHypergeometricCoefficient (σ - α) β₂ (σ + (m : ℝ)) n * y' ^ n) := fun n ↦ by
      have hσmn := ascPochhammer_ne_zero_of_add_natCast_ne_zero hσm n
      have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      dsimp only [B, ordinaryHypergeometricCoefficient]; rw [ascPochhammer_add_eq σ m n]
      field_simp [hσm0, hmf, hσmn, hnf]
    rw [hpf_y]; simp_rw [hB_row, tsum_mul_left,
      (hasSum_ordinaryHypergeometric (σ - α) β₂ (σ + (m : ℝ)) hy'_norm).tsum_eq]; ring
  have hB_norm : Summable (fun p : ℕ × ℕ ↦ ‖B p.1 p.2‖) := by
    let A : ℝ := |α| + |σ - α| + 2
    have hA_pos : 0 < A := by positivity
    have hle1 : |α| + 1 ≤ A := by linarith [abs_nonneg (σ - α)]
    have hle2 : |σ - α| + 1 ≤ A := by linarith [abs_nonneg α]
    refine (summable_norm_appellF1Coeff A (|β₁| + 1) (|β₂| + 1) σ
      (x := |x|) (y := |y'|) (by rwa [abs_abs]) (by rw [abs_abs]; exact hy')).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
    have hα_le := (abs_ascPochhammer_le α m).trans
      (ascPochhammer_mono_nonneg (by positivity) hle1 m)
    have hσα_le := (abs_ascPochhammer_le (σ - α) n).trans
      (ascPochhammer_mono_nonneg (by positivity) hle2 n)
    have hAn_shift := ascPochhammer_mono_nonneg hA_pos.le
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : A ≤ A + m) n
    have hprod_A : |(ascPochhammer ℝ m).eval α| * |(ascPochhammer ℝ n).eval (σ - α)| ≤
        (ascPochhammer ℝ (m + n)).eval A :=
      (mul_le_mul hα_le hσα_le (abs_nonneg _) (ascPochhammer_pos m A hA_pos).le).trans
        ((mul_le_mul_of_nonneg_left hAn_shift (ascPochhammer_pos m A hA_pos).le).trans_eq
          (ascPochhammer_add_eq A m n).symm)
    have hpos_A : 0 ≤ (ascPochhammer ℝ (m + n)).eval A := (ascPochhammer_pos (m + n) A hA_pos).le
    have hpos_β1 : 0 ≤ (ascPochhammer ℝ m).eval (|β₁| + 1) :=
      (ascPochhammer_pos m (|β₁| + 1) (by positivity)).le
    have hnum_le : |(ascPochhammer ℝ m).eval α| * |(ascPochhammer ℝ m).eval β₁| *
          |(ascPochhammer ℝ n).eval (σ - α)| * |(ascPochhammer ℝ n).eval β₂| ≤
        |(ascPochhammer ℝ (m + n)).eval A| * |(ascPochhammer ℝ m).eval (|β₁| + 1)| *
          |(ascPochhammer ℝ n).eval (|β₂| + 1)| := by
      rw [abs_of_nonneg hpos_A, abs_of_nonneg hpos_β1,
        abs_of_nonneg (ascPochhammer_pos n (|β₂| + 1) (by positivity)).le,
        show |(ascPochhammer ℝ m).eval α| * |(ascPochhammer ℝ m).eval β₁| *
          |(ascPochhammer ℝ n).eval (σ - α)| * |(ascPochhammer ℝ n).eval β₂| =
          (|(ascPochhammer ℝ m).eval α| * |(ascPochhammer ℝ n).eval (σ - α)|) *
          (|(ascPochhammer ℝ m).eval β₁| * |(ascPochhammer ℝ n).eval β₂|) by ring,
        mul_assoc ((ascPochhammer ℝ (m + n)).eval A)]
      exact mul_le_mul hprod_A
        (mul_le_mul (abs_ascPochhammer_le β₁ m) (abs_ascPochhammer_le β₂ n)
          (abs_nonneg _) hpos_β1) (by positivity) hpos_A
    rw [Real.norm_eq_abs, Real.norm_eq_abs, appellF1Coeff_def]
    dsimp only [B]
    simp only [abs_mul, abs_div, abs_pow, abs_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le (by positivity))
        (pow_nonneg (abs_nonneg x) m)) (pow_nonneg (abs_nonneg y') n)
  have hB_step2 : (∑' n : ℕ, ∑' m : ℕ, B m n) =
      (1 - x) ^ (-β₁) * appellF1 (σ - α) β₁ β₂ σ (x / (x - 1)) y' := by
    rw [appellF1_eq_tsum_ordinaryHypergeometric_symm (σ - α) β₁ β₂ hσ hx' hy', ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hσn : ∀ k : ℕ, (σ + (n : ℝ)) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, ← Nat.cast_add] using hσ (n + k)
    have hpf_x : ordinaryHypergeometric α β₁ (σ + (n : ℝ)) x =
        (1 - x) ^ (-β₁) *
          ordinaryHypergeometric (σ - α + (n : ℝ)) β₁ (σ + (n : ℝ)) (x / (x - 1)) := by
      rw [ordinaryHypergeometric_symm α β₁,
        Real.ordinaryHypergeometric_pfaff_transform β₁ α hσn (abs_lt.mp hx).1 hx_half,
        show (σ + (n : ℝ)) - α = σ - α + (n : ℝ) by ring,
        ordinaryHypergeometric_symm β₁ (σ - α + (n : ℝ))]
    have hσn0 := ascPochhammer_ne_zero_of_add_natCast_ne_zero hσ n
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hB_col : ∀ m : ℕ, B m n =
        (((ascPochhammer ℝ n).eval (σ - α) * (ascPochhammer ℝ n).eval β₂) /
            ((ascPochhammer ℝ n).eval σ * (n ! : ℝ)) * y' ^ n) *
          (ordinaryHypergeometricCoefficient α β₁ (σ + (n : ℝ)) m * x ^ m) := fun m ↦ by
      have hσnm := ascPochhammer_ne_zero_of_add_natCast_ne_zero hσn m
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      dsimp only [B, ordinaryHypergeometricCoefficient]; rw [ascPochhammer_add_eq_comm σ m n]
      field_simp [hσn0, hnf, hσnm, hmf]
    simp_rw [hB_col, tsum_mul_left,
      (hasSum_ordinaryHypergeometric α β₁ (σ + (n : ℝ))
        (by simpa [Real.norm_eq_abs] using hx)).tsum_eq, hpf_x]; ring
  rw [hB_step1, tsum_comm_of_summable_norm B hB_norm, hB_step2]; ring

end AppellF1

/-! ### 5. Humbert's Confluent Hypergeometric Function `Φ₁` -/

section HumbertPhi1

/-- The `(m, n)`-th series term of Humbert's confluent hypergeometric function
`Φ₁[α₁, λ; α₂; x, y]`. -/
@[nolint defsWithUnderscore]
noncomputable def humbertPhi1Coeff {K : Type*} [Field K] (α₁ lam α₂ x y : K) (m n : ℕ) : K :=
  ((ascPochhammer K (m + n)).eval α₁ * (ascPochhammer K m).eval lam) /
    ((ascPochhammer K (m + n)).eval α₂ * (m ! : K) * (n ! : K)) * x ^ m * y ^ n

/-- Definitional expansion of `humbertPhi1Coeff`. -/
theorem humbertPhi1Coeff_def {K : Type*} [Field K] (α₁ lam α₂ x y : K) (m n : ℕ) :
    humbertPhi1Coeff α₁ lam α₂ x y m n =
      ((ascPochhammer K (m + n)).eval α₁ * (ascPochhammer K m).eval lam) /
        ((ascPochhammer K (m + n)).eval α₂ * (m ! : K) * (n ! : K)) * x ^ m * y ^ n := by rfl

@[simp, grind =]
theorem humbertPhi1Coeff_zero_zero {K : Type*} [Field K] (α₁ lam α₂ x y : K) :
    humbertPhi1Coeff α₁ lam α₂ x y 0 0 = 1 := by simp [humbertPhi1Coeff_def]

/-- Humbert's confluent hypergeometric function `Φ₁[α₁, λ; α₂; x, y]` over `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def humbertPhi1 (α₁ lam α₂ x y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, humbertPhi1Coeff α₁ lam α₂ x y p.1 p.2

/-- Definitional expansion of `humbertPhi1`. -/
theorem humbertPhi1_def (α₁ lam α₂ x y : ℝ) :
    humbertPhi1 α₁ lam α₂ x y = ∑' p : ℕ × ℕ, humbertPhi1Coeff α₁ lam α₂ x y p.1 p.2 := by rfl

/-- Zero first-parameter evaluation `Φ₁[0, λ; α₂; x, y] = 1`. -/
@[simp, grind =]
theorem humbertPhi1_zero_first (lam α₂ x y : ℝ) : humbertPhi1 0 lam α₂ x y = 1 := by
  rw [humbertPhi1_def, tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨m, n⟩ hne
    have hmn : m + n ≠ 0 := fun h ↦
      hne (Prod.ext (Nat.eq_zero_of_add_eq_zero_right h) (Nat.eq_zero_of_add_eq_zero_left h))
    simp [humbertPhi1Coeff_def, ascPochhammer_ne_zero_eval_zero ℝ hmn]

@[simp, grind =]
theorem humbertPhi1_zero_zero (α₁ lam α₂ : ℝ) : humbertPhi1 α₁ lam α₂ 0 0 = 1 := by
  rw [humbertPhi1_def, tsum_eq_single (0, 0)]
  · simp
  · rintro ⟨m, n⟩ hne
    by_cases hm : m = 0
    · subst hm; simp [humbertPhi1Coeff_def, zero_pow (fun h : n = 0 ↦ hne (Prod.ext rfl h))]
    · simp [humbertPhi1Coeff_def, zero_pow hm]

/-- Absolute convergence of Humbert's `Φ₁` double series on `|x| < 1` and all `y : ℝ`. -/
theorem summable_norm_humbertPhi1Coeff (α₁ lam α₂ : ℝ) {x : ℝ} (hx : |x| < 1) (y : ℝ) :
    Summable (fun p : ℕ × ℕ ↦ ‖humbertPhi1Coeff α₁ lam α₂ x y p.1 p.2‖) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pochhammer_ratio_bound α₁ α₂
  let A : ℝ := |α₁ - α₂| + 1
  let ρ : ℝ := (|x| + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hxρ : |x| < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  obtain ⟨S₁, hS1_nn, hm_le⟩ := exists_binom_pow_bound lam (abs_nonneg x) hρ_pos hxρ
  let S₂ : ℝ := Real.exp (|y| / ρ)
  have hn_le : ∀ n : ℕ, |y| ^ n / (n ! : ℝ) ≤ S₂ * ρ ^ n := fun n ↦ by
    have hpow : |y| ^ n = (|y| / ρ) ^ n * ρ ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hρ_pos.ne']
    calc |y| ^ n / (n ! : ℝ) = ((|y| / ρ) ^ n / (n ! : ℝ)) * ρ ^ n := by rw [hpow]; ring
      _ ≤ S₂ * ρ ^ n := mul_le_mul_of_nonneg_right
          (Real.pow_div_factorial_le_exp (|y| / ρ) (div_nonneg (abs_nonneg y) hρ_pos.le) n)
          (pow_nonneg hρ_pos.le n)
  refine (summable_diag_pochhammer_prod (A := A)
    (by dsimp only [A]; linarith [abs_nonneg (α₁ - α₂)]) hρ_pos hρ1 (C * S₁ * S₂)
    (by positivity)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
  rw [Real.norm_eq_abs, humbertPhi1Coeff_def]
  have hmf_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  have hnf_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  have halg : ((ascPochhammer ℝ (m + n)).eval α₁ * (ascPochhammer ℝ m).eval lam) /
      ((ascPochhammer ℝ (m + n)).eval α₂ * (m ! : ℝ) * (n ! : ℝ)) * x ^ m * y ^ n =
      ((ascPochhammer ℝ (m + n)).eval α₁ / (ascPochhammer ℝ (m + n)).eval α₂) *
        ((ascPochhammer ℝ m).eval lam / (m ! : ℝ) * x ^ m) * (y ^ n / (n ! : ℝ)) := by ring
  rw [halg, abs_mul, abs_mul, abs_mul,
    abs_div ((ascPochhammer ℝ m).eval lam), abs_div (y ^ n),
    abs_pow, abs_pow, abs_of_pos hmf_pos, abs_of_pos hnf_pos]
  have hnn12 : 0 ≤ (C * ((ascPochhammer ℝ (m + n)).eval A / ((m + n)! : ℝ))) * (S₁ * ρ ^ m) :=
    mul_nonneg (mul_nonneg hC_pos.le
      (div_nonneg (ascPochhammer_pos (m + n) A (by positivity)).le (by positivity)))
      (mul_nonneg hS1_nn (pow_nonneg hρ_pos.le m))
  rw [show (C * S₁ * S₂) * ((ascPochhammer ℝ (m + n)).eval A / ((m + n)! : ℝ) * ρ ^ (m + n)) =
    (C * ((ascPochhammer ℝ (m + n)).eval A / ((m + n)! : ℝ))) * (S₁ * ρ ^ m) * (S₂ * ρ ^ n) by
      rw [pow_add]; ring]
  exact mul_le_mul
    (mul_le_mul (hC (m + n)) (hm_le m x le_rfl) (by positivity)
      (mul_nonneg hC_pos.le
        (div_nonneg (ascPochhammer_pos (m + n) A (by positivity)).le (by positivity))))
    (hn_le n) (by positivity) hnn12

/-- Iterated double-series representation of `humbertPhi1` on `|x| < 1` and `y : ℝ`. -/
theorem humbertPhi1_eq_tsum_tsum (α₁ lam α₂ : ℝ) {x : ℝ} (hx : |x| < 1) (y : ℝ) :
    humbertPhi1 α₁ lam α₂ x y = ∑' m : ℕ, ∑' n : ℕ, humbertPhi1Coeff α₁ lam α₂ x y m n := by
  have hsum := (summable_norm_humbertPhi1Coeff α₁ lam α₂ hx y).of_norm
  rw [humbertPhi1_def, hsum.tsum_prod' (fun m ↦ hsum.comp_injective (Prod.mk_right_injective m))]

/-- Iterated Gauss `₂F₁` expansion of Humbert's `Φ₁` on `|x| < 1` and `y : ℝ` when
`α₂ + k ≠ 0` for all `k : ℕ`. -/
theorem humbertPhi1_eq_tsum_ordinaryHypergeometric (α₁ lam : ℝ) {α₂ x : ℝ}
    (hα₂ : ∀ k : ℕ, α₂ + (k : ℝ) ≠ 0) (hx : |x| < 1) (y : ℝ) :
    humbertPhi1 α₁ lam α₂ x y =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval α₁ / ((ascPochhammer ℝ n).eval α₂ * (n ! : ℝ)) *
        ordinaryHypergeometric (α₁ + (n : ℝ)) lam (α₂ + (n : ℝ)) x * y ^ n := by
  rw [humbertPhi1_eq_tsum_tsum α₁ lam α₂ hx y,
    tsum_comm_of_summable_norm _ (summable_norm_humbertPhi1Coeff α₁ lam α₂ hx y)]
  refine tsum_congr fun n ↦ ?_
  have hα₂n := ascPochhammer_ne_zero_of_add_natCast_ne_zero hα₂ n
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hterm : ∀ m : ℕ, humbertPhi1Coeff α₁ lam α₂ x y m n =
      ((ascPochhammer ℝ n).eval α₁ / ((ascPochhammer ℝ n).eval α₂ * (n ! : ℝ)) * y ^ n) *
        (ordinaryHypergeometricCoefficient (α₁ + (n : ℝ)) lam (α₂ + (n : ℝ)) m * x ^ m) := by
    intro m
    have hα₂nm := ascPochhammer_ne_zero_of_add_natCast_ne_zero (σ := α₂ + (n : ℝ))
      (fun k ↦ by simpa [add_assoc, ← Nat.cast_add] using hα₂ (n + k)) m
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [humbertPhi1Coeff_def, ascPochhammer_add_eq_comm α₁ m n, ascPochhammer_add_eq_comm α₂ m n]
    dsimp only [ordinaryHypergeometricCoefficient]; field_simp [hα₂n, hnf, hα₂nm, hmf]
  simp_rw [hterm, tsum_mul_left,
    (hasSum_ordinaryHypergeometric (α₁ + (n : ℝ)) lam (α₂ + (n : ℝ))
      (by simpa [Real.norm_eq_abs] using hx)).tsum_eq]; ring

private lemma real_kummerM_eq_tsum (a b y : ℝ) :
    Real.kummerM a b y =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * y ^ n := by
  have hC := Real.complex_kummerM_ofReal a b y
  have hpoch : ∀ r : ℝ, ∀ n : ℕ,
      (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := fun r n ↦ by
    induction n with
    | zero => simp
    | succ _ ih => simp [ascPochhammer_succ_eval, ih]
  have hterm : (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
      ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (y : ℂ) ^ n) =
      fun n : ℕ ↦ ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * y ^ n : ℝ)) : ℂ) := by ext n; simp [hpoch]
  have htsum : Complex.kummerM (a : ℂ) (b : ℂ) (y : ℂ) =
      ((∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * y ^ n : ℝ) : ℂ) := by
    rw [Complex.kummerM_def, hterm, Complex.ofReal_tsum]
  exact Complex.ofReal_injective (hC.symm.trans htsum)

/-- Iterated Kummer `₁F₁` (`Real.kummerM`) expansion of Humbert's `Φ₁` on `|x| < 1` and `y : ℝ`
when `α₂ + k ≠ 0` for all `k : ℕ`. -/
theorem humbertPhi1_eq_tsum_kummerM (α₁ lam : ℝ) {α₂ x : ℝ}
    (hα₂ : ∀ k : ℕ, α₂ + (k : ℝ) ≠ 0) (hx : |x| < 1) (y : ℝ) :
    humbertPhi1 α₁ lam α₂ x y =
      ∑' m : ℕ, ((ascPochhammer ℝ m).eval α₁ * (ascPochhammer ℝ m).eval lam) /
          ((ascPochhammer ℝ m).eval α₂ * (m ! : ℝ)) *
        Real.kummerM (α₁ + (m : ℝ)) (α₂ + (m : ℝ)) y * x ^ m := by
  rw [humbertPhi1_eq_tsum_tsum α₁ lam α₂ hx y]
  refine tsum_congr fun m ↦ ?_
  have hα₂m := ascPochhammer_ne_zero_of_add_natCast_ne_zero hα₂ m
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hterm : ∀ n : ℕ, humbertPhi1Coeff α₁ lam α₂ x y m n =
      (((ascPochhammer ℝ m).eval α₁ * (ascPochhammer ℝ m).eval lam) /
          ((ascPochhammer ℝ m).eval α₂ * (m ! : ℝ)) * x ^ m) *
        ((ascPochhammer ℝ n).eval (α₁ + (m : ℝ)) /
          ((ascPochhammer ℝ n).eval (α₂ + (m : ℝ)) * (n ! : ℝ)) * y ^ n) := fun n ↦ by
    have hα₂mn := ascPochhammer_ne_zero_of_add_natCast_ne_zero (σ := α₂ + (m : ℝ))
      (fun k ↦ by simpa [add_assoc, ← Nat.cast_add] using hα₂ (m + k)) n
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [humbertPhi1Coeff_def, ascPochhammer_add_eq α₁ m n, ascPochhammer_add_eq α₂ m n]
    field_simp [hα₂m, hmf, hα₂mn, hnf]
  simp_rw [hterm, tsum_mul_left, ← real_kummerM_eq_tsum]; ring

/-- Euler's Beta integral representation of Humbert's `Φ₁` (`0 < α₁ < α₂`, `|x| < 1`, `y : ℝ`). -/
theorem humbertPhi1_eq_euler_integral {α₁ : ℝ} (lam : ℝ) {α₂ x : ℝ}
    (hα₁ : 0 < α₁) (hα : α₁ < α₂) (hx : |x| < 1) (y : ℝ) :
    humbertPhi1 α₁ lam α₂ x y =
      (Real.Gamma α₂ / (Real.Gamma α₁ * Real.Gamma (α₂ - α₁))) *
        ∫ u in (0 : ℝ)..1,
          u ^ (α₁ - 1) * (1 - u) ^ (α₂ - α₁ - 1) * (1 - x * u) ^ (-lam) * Real.exp (y * u) := by
  have hb_norm : Summable (fun n : ℕ ↦ ‖y ^ n / (n ! : ℝ)‖) :=
    (Real.summable_pow_div_factorial |y|).congr fun n ↦ by
      have hnf : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
      simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hnf]
  rw [beta_euler_cauchy_series hα₁ hα (summable_norm_binom_mul lam hx) hb_norm
    (fun u ⟨hu0, hu1⟩ ↦ by
      have hxu : |x * u| < 1 := by
        rw [abs_mul, abs_of_pos hu0]
        exact (mul_le_of_le_one_right (abs_nonneg x) hu1.le).trans_lt hx
      exact (hasSum_one_sub_rpow_neg_real lam hxu).congr_fun fun _ ↦ by rw [mul_pow]; ring)
    (fun u _ ↦ by
      have hexp : HasSum (fun n : ℕ ↦ (y * u) ^ n / (n ! : ℝ)) (Real.exp (y * u)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial (y * u)).hasSum
      exact hexp.congr_fun fun _ ↦ by rw [mul_pow]; ring)]
  have hPhi_sum := summable_norm_humbertPhi1Coeff α₁ lam α₂ hx y
  rw [humbertPhi1_eq_tsum_tsum α₁ lam α₂ hx y, tsum_comm_of_summable_norm _ hPhi_sum,
    tsum_cauchy_diag (fun m n ↦ humbertPhi1Coeff α₁ lam α₂ x y m n) hPhi_sum]
  refine tsum_congr fun k ↦ ?_; rw [mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
  rw [humbertPhi1Coeff_def, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hm))]; ring

/-- Special case `α₂ = γ + 1` of Euler's integral for Humbert's `Φ₁` (`0 < γ`, `|x| < 1`). -/
theorem humbertPhi1_add_one_eq_integral {γ : ℝ} (lam : ℝ) {x : ℝ}
    (hγ : 0 < γ) (hx : |x| < 1) (y : ℝ) :
    humbertPhi1 γ lam (γ + 1) x y =
      γ * ∫ u in (0 : ℝ)..1, u ^ (γ - 1) * (1 - x * u) ^ (-lam) * Real.exp (y * u) := by
  rw [humbertPhi1_eq_euler_integral lam hγ (by linarith) hx y]
  have hGγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hpref : Real.Gamma (γ + 1) / (Real.Gamma γ * Real.Gamma (γ + 1 - γ)) = γ := by
    rw [add_sub_cancel_left, Real.Gamma_one, mul_one, Real.Gamma_add_one hγ.ne']; field_simp [hGγ]
  rw [hpref]; congr 1
  refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le zero_le_one]
  filter_upwards with u _; rw [show γ + 1 - γ - 1 = (0 : ℝ) by ring, Real.rpow_zero, mul_one]

end HumbertPhi1

/-! ### 6. Taylor Partial-Sum Operator `[f(t)]_M` -/

section TaylorPartialSum

/-- The degree-`M` Maclaurin partial sum `[f(t)]_M = ∑ k ∈ range (M + 1), (f^(k)(0) / k!) * t^k`
of a real-valued function `f : ℝ → ℝ` around `0`. -/
@[nolint defsWithUnderscore]
noncomputable def taylorPartialSum (M : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (M + 1), iteratedDeriv k f 0 / (k ! : ℝ) * t ^ k

/-- Definitional expansion of `taylorPartialSum`. -/
theorem taylorPartialSum_def (M : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    taylorPartialSum M f t =
      ∑ k ∈ range (M + 1), iteratedDeriv k f 0 / (k ! : ℝ) * t ^ k := by rfl

@[simp, grind =]
theorem taylorPartialSum_zero (f : ℝ → ℝ) (t : ℝ) :
    taylorPartialSum 0 f t = f 0 := by simp [taylorPartialSum_def]

@[simp, grind =]
theorem taylorPartialSum_eval_zero (M : ℕ) (f : ℝ → ℝ) :
    taylorPartialSum M f 0 = f 0 := by
  rw [taylorPartialSum_def, sum_eq_single 0]
  · simp
  · intro _ _ hk; simp [zero_pow hk]
  · simp

/-- Local germ invariance: if `f` and `g` agree on a neighborhood of `0`, then
`taylorPartialSum M f t = taylorPartialSum M g t` for every `t : ℝ`. -/
theorem taylorPartialSum_congr_nhds (M : ℕ) {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝 0] g) (t : ℝ) :
    taylorPartialSum M f t = taylorPartialSum M g t := by
  rw [taylorPartialSum_def, taylorPartialSum_def]
  exact sum_congr rfl fun k _ ↦ by rw [hfg.iteratedDeriv_eq k]

/-- If `f` has formal power series `p` at `0`, then `[f(t)]_M` equals the degree-`M` partial sum
`∑ k ∈ range (M + 1), (p k fun _ ↦ 1) * t^k`. -/
theorem taylorPartialSum_eq_sum_of_hasFPowerSeriesAt (M : ℕ) {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hp : HasFPowerSeriesAt f p 0) (t : ℝ) :
    taylorPartialSum M f t = ∑ k ∈ range (M + 1), (p k fun _ ↦ 1) * t ^ k := by
  obtain ⟨r, hpr⟩ := hp; rw [taylorPartialSum_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hfac := hpr.factorial_smul (1 : ℝ) k
  rw [nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  rw [← hfac, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- If `f z = ∑' n, c n * z^n` on `|z| < r` for some `r > 0`, then for every `t : ℝ`,
`taylorPartialSum M f t = ∑ k ∈ range (M + 1), c k * t^k`. -/
theorem taylorPartialSum_of_hasSum_nhds_zero (M : ℕ) {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ z : ℝ, |z| < r → HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) (t : ℝ) :
    taylorPartialSum M f t = ∑ k ∈ range (M + 1), c k * t ^ k := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let r' : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hr'_pos : (0 : ℝ) < r' := by change 0 < r / 2; positivity
  have hr'_lt : (r' : ℝ) < r := by change r / 2 < r; linarith
  have htend0 : Tendsto (fun n : ℕ ↦ ‖p n‖ * (r' : ℝ) ^ n) atTop (𝓝 0) := by
    have hs := (hf (r' : ℝ) (by rw [abs_of_pos hr'_pos]; exact hr'_lt)).summable
    refine (show Tendsto (fun n : ℕ ↦ ‖c n * (r' : ℝ) ^ n‖) atTop (𝓝 0) by
      simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero.norm).congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hr'_pos.le,
      FormalMultilinearSeries.ofScalars_norm]
  have hball : HasFPowerSeriesOnBall f p 0 (r' : ENNReal) :=
    { r_le := p.le_radius_of_tendsto htend0
      r_pos := ENNReal.coe_pos.mpr (by exact_mod_cast hr'_pos)
      hasSum := fun {z} hz ↦ by
        rw [zero_add]
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs] at hz
        refine (hf z (((ENNReal.ofReal_lt_coe_iff (abs_nonneg z)).mp hz).trans hr'_lt)).congr_fun
          fun n ↦ ?_
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [taylorPartialSum_eq_sum_of_hasFPowerSeriesAt M hball.hasFPowerSeriesAt t]
  exact sum_congr rfl fun k _ ↦ by
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]

/-- On any finite polynomial `z ↦ ∑ k ∈ range (N + 1), c k * z^k` with `N ≤ M`, the degree-`M`
Taylor partial sum recovers the polynomial identically. -/
theorem taylorPartialSum_sum_pow {N M : ℕ} (hNM : N ≤ M) (c : ℕ → ℝ) (t : ℝ) :
    taylorPartialSum M (fun z : ℝ ↦ ∑ k ∈ range (N + 1), c k * z ^ k) t =
      ∑ k ∈ range (N + 1), c k * t ^ k := by
  let c' : ℕ → ℝ := fun k ↦ if k ≤ N then c k else 0
  have hf : ∀ z : ℝ, |z| < 1 →
      HasSum (fun n : ℕ ↦ c' n * z ^ n) (∑ k ∈ range (N + 1), c k * z ^ k) := fun z _ ↦ by
    have hfin : ∑ k ∈ range (N + 1), c k * z ^ k = ∑ k ∈ range (N + 1), c' k * z ^ k :=
      sum_congr rfl fun k hk ↦ by simp only [c', Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte]
    rw [hfin]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hgt : ¬ n ≤ N := fun hle ↦ hn (mem_range.mpr (Nat.lt_succ_of_le hle))
      simp only [c', hgt, ↓reduceIte, zero_mul]
  have hsub : ∑ k ∈ range (N + 1), c' k * t ^ k = ∑ k ∈ range (M + 1), c' k * t ^ k :=
    sum_subset (range_mono (Nat.succ_le_succ hNM)) fun k _ hnot ↦ by
      have hgt : ¬ k ≤ N := fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
      simp only [c', hgt, ↓reduceIte, zero_mul]
  rw [taylorPartialSum_of_hasSum_nhds_zero M zero_lt_one hf t, ← hsub]
  exact sum_congr rfl fun k hk ↦ by
    simp only [c', Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte]

end TaylorPartialSum

end Papers.arxiv_2306_05371
