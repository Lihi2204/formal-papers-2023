module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Cyclotomic Cosine Nodes and Beta--Logarithm Integrals

This module establishes the cyclotomic-logarithmic factorization and the Gamma, digamma, and
Beta--logarithm integral preliminaries under standard Lean axioms for Necdet Batir's evaluations
of logarithmic integrals and Euler--BBP-type sums (`arXiv:2302.06640v1`).

## Main declarations

* `batirCosNode`, `batirCosNode_def`, `neg_one_lt_batirCosNode`, `batirCosNode_lt_one`,
  `batirCosNode_add_one_pos`, `batirCosNode_add_one_lt_two`, `one_sub_two_mul_batirCosNode_pos`,
  `one_sub_div_pow_add_one_ne_zero`, `one_sub_div_pow_add_one_pos`,
  `one_sub_div_pow_add_one_neg_of_odd`, `batirCosNode_two_zero`, `batirCosNode_three_zero`,
  `batirCosNode_four_zero`, `batirCosNode_four_one`, `batirCosNode_five_zero`,
  `batirCosNode_five_one`, `log_abs_one_sub_div_pow_add_one`,
  `log_abs_one_sub_div_pow_add_one_of_even`, `log_abs_one_sub_div_pow_add_one_of_odd`,
  `log_one_sub_div_pow_add_one`, `log_one_sub_div_pow_add_one_of_even`,
  `log_one_sub_div_pow_add_one_of_odd`, `cyclotomic_log_even_complex_neg_one_ne`,
  `cyclotomic_log_odd_complex_neg_one_ne`.
* `Gamma_nat_add_one_half`, `digamma_nat_add_one_eq`, `digamma_sub_digamma_one_sub`,
  `digamma_nat_add_one_half`, `Gamma_add_one_third_mul_Gamma_add_two_thirds`,
  `Gamma_add_one_fourth_mul_Gamma_add_three_fourths`.
* `integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log`,
  `integral_Ioo_rpow_mul_one_sub_rpow_mul_log`,
  `integral_Ioo_one_sub_rpow_neg_inv_mul_rpow_mul_log`,
  `integrableOn_Ioi_rpow_mul_log_div_rpow_add_one`,
  `integral_Ioi_rpow_mul_log_div_rpow_add_one`,
  `intervalIntegrable_rpow_mul_log_div_rpow_add_one`,
  `integral_unit_rpow_mul_log_div_rpow_add_one`.

## Source correspondence

* `\label{e:5}`, `\label{e:10}`:
  `Gamma_nat_add_one_half`, `digamma_nat_add_one_eq`, `digamma_sub_digamma_one_sub`,
  `digamma_nat_add_one_half`.
* `\label{Lemma}`, `\label{e:13}`:
  `batirCosNode`, `batirCosNode_def`, `neg_one_lt_batirCosNode`, `batirCosNode_lt_one`,
  `batirCosNode_add_one_pos`, `batirCosNode_add_one_lt_two`, `one_sub_two_mul_batirCosNode_pos`,
  `one_sub_div_pow_add_one_ne_zero`, `one_sub_div_pow_add_one_pos`,
  `one_sub_div_pow_add_one_neg_of_odd`, `batirCosNode_two_zero`, `batirCosNode_three_zero`,
  `batirCosNode_four_zero`, `batirCosNode_four_one`, `batirCosNode_five_zero`,
  `batirCosNode_five_one`, `log_abs_one_sub_div_pow_add_one`,
  `log_abs_one_sub_div_pow_add_one_of_even`, `log_abs_one_sub_div_pow_add_one_of_odd`,
  `log_one_sub_div_pow_add_one`, `log_one_sub_div_pow_add_one_of_even`,
  `log_one_sub_div_pow_add_one_of_odd`, `cyclotomic_log_even_complex_neg_one_ne`,
  `cyclotomic_log_odd_complex_neg_one_ne`.
* `\label{e:21}`,
  `\label{e:43}`: `Gamma_add_one_third_mul_Gamma_add_two_thirds`,
  `Gamma_add_one_fourth_mul_Gamma_add_three_fourths`,
  `integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log`,
  `integral_Ioo_rpow_mul_one_sub_rpow_mul_log`,
  `integral_Ioo_one_sub_rpow_neg_inv_mul_rpow_mul_log`,
  `integrableOn_Ioi_rpow_mul_log_div_rpow_add_one`,
  `integral_Ioi_rpow_mul_log_div_rpow_add_one`,
  `intervalIntegrable_rpow_mul_log_div_rpow_add_one`,
  `integral_unit_rpow_mul_log_div_rpow_add_one`.

## Formalization Notes

* `\label{Lemma}`: stated for any nonzero real `x`, whereas the
  proof steps `\log(A / x^2) = \log A - 2\log x` and `\log(1 / x) = -\log x` omit moduli on `x < 0`
  (and for odd `m ≥ 1` and `x < 0`, `((1 - x) / x) ^ m + 1 < 0` is strictly negative as well; see
  `one_sub_div_pow_add_one_neg_of_odd`, `cyclotomic_log_even_complex_neg_one_ne`, and
  `cyclotomic_log_odd_complex_neg_one_ne`). Repaired both by restricting bare `Real.log` to `0 < x`
  (`log_one_sub_div_pow_add_one`, `log_one_sub_div_pow_add_one_of_even`,
  `log_one_sub_div_pow_add_one_of_odd`) and by inserting explicit moduli for general `x ≠ 0`
  (`log_abs_one_sub_div_pow_add_one`, `log_abs_one_sub_div_pow_add_one_of_even`,
  `log_abs_one_sub_div_pow_add_one_of_odd`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter Finset MeasureTheory Real Set
open scoped Nat Topology

/-! ### Cyclotomic cosine nodes and logarithmic factorization -/

/-- The cyclotomic cosine node $\varphi_{m,k} = \cos\bigl(\frac{(2k + 1)\pi}{m}\bigr)$ indexing the
quadratic factors of $z^m + 1$. -/
noncomputable def batirCosNode (m k : ℕ) : ℝ := cos ((2 * (k : ℝ) + 1) * π / (m : ℝ))

/-- Definitional unfolding of `batirCosNode`. -/
theorem batirCosNode_def (m k : ℕ) : batirCosNode m k = cos ((2 * (k : ℝ) + 1) * π / (m : ℝ)) :=
  (rfl)

private lemma angle_pos_and_lt_pi {m k : ℕ} (hk : k < m / 2) :
    0 < (2 * (k : ℝ) + 1) * π / (m : ℝ) ∧ (2 * (k : ℝ) + 1) * π / (m : ℝ) < π := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlt : 2 * (k : ℝ) + 1 < (m : ℝ) := by exact_mod_cast (show 2 * k + 1 < m by omega)
  exact ⟨by positivity, (div_lt_iff₀ hm_pos).mpr (by nlinarith [pi_pos])⟩

/-- For every `k < m / 2`, the cyclotomic cosine node `batirCosNode m k` strictly exceeds `-1`. -/
theorem neg_one_lt_batirCosNode {m k : ℕ} (hk : k < m / 2) : -1 < batirCosNode m k := by
  obtain ⟨h0, hpi⟩ := angle_pos_and_lt_pi hk; rw [batirCosNode_def]; conv_lhs => rw [← cos_pi]
  exact strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨pi_pos.le, le_rfl⟩ hpi

/-- For every `k < m / 2`, the cyclotomic cosine node `batirCosNode m k` is strictly below `1`. -/
theorem batirCosNode_lt_one {m k : ℕ} (hk : k < m / 2) : batirCosNode m k < 1 := by
  obtain ⟨h0, hpi⟩ := angle_pos_and_lt_pi hk; rw [batirCosNode_def]; conv_rhs => rw [← cos_zero]
  exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0

/-- For every `k < m / 2`, `batirCosNode m k + 1` is strictly positive. -/
theorem batirCosNode_add_one_pos {m k : ℕ} (hk : k < m / 2) : 0 < batirCosNode m k + 1 := by
  linarith [neg_one_lt_batirCosNode hk]

/-- For every `k < m / 2`, `batirCosNode m k + 1 < 2`. -/
theorem batirCosNode_add_one_lt_two {m k : ℕ} (hk : k < m / 2) : batirCosNode m k + 1 < 2 := by
  linarith [batirCosNode_lt_one hk]

/-- For every `k < m / 2` and every `x : ℝ`, the quadratic factor
`1 - 2 * x * (1 - x) * (batirCosNode m k + 1)` is strictly positive. -/
theorem one_sub_two_mul_batirCosNode_pos {m k : ℕ} (hk : k < m / 2) (x : ℝ) :
    0 < 1 - 2 * x * (1 - x) * (batirCosNode m k + 1) := by
  have h12 := mul_pos (sub_pos.mpr (batirCosNode_lt_one hk))
    (by linarith [neg_one_lt_batirCosNode hk] : 0 < 1 + batirCosNode m k)
  rw [show 1 - 2 * x * (1 - x) * (batirCosNode m k + 1) = (1 - x - x * batirCosNode m k) ^ 2 +
    x ^ 2 * ((1 - batirCosNode m k) * (1 + batirCosNode m k)) by ring]
  rcases eq_or_ne x 0 with rfl | hx; · norm_num
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (1 - x - x * batirCosNode m k)]

/-- Explicit value `batirCosNode 2 0 = 0`. -/
@[simp] theorem batirCosNode_two_zero : batirCosNode 2 0 = 0 := by rw [batirCosNode_def]; simp

/-- Explicit value `batirCosNode 3 0 = 1 / 2`. -/
@[simp] theorem batirCosNode_three_zero : batirCosNode 3 0 = 1 / 2 := by rw [batirCosNode_def]; simp

/-- Explicit value `batirCosNode 4 0 = √2 / 2`. -/
@[simp] theorem batirCosNode_four_zero : batirCosNode 4 0 = √2 / 2 := by rw [batirCosNode_def]; simp

/-- Explicit value `batirCosNode 4 1 = -√2 / 2`. -/
@[simp] theorem batirCosNode_four_one : batirCosNode 4 1 = -√2 / 2 := by
  rw [batirCosNode_def, show (2 * ((1 : ℕ) : ℝ) + 1) * π / ((4 : ℕ) : ℝ) = π - π / 4 by
    push_cast; ring, cos_pi_sub, cos_pi_div_four, neg_div]

/-- Explicit value `batirCosNode 5 0 = (√5 + 1) / 4`. -/
@[simp] theorem batirCosNode_five_zero : batirCosNode 5 0 = (√5 + 1) / 4 := by
  rw [batirCosNode_def, show (2 * ((0 : ℕ) : ℝ) + 1) * π / ((5 : ℕ) : ℝ) = π / 5 by
    push_cast; ring, cos_pi_div_five]; ring

/-- Explicit value `batirCosNode 5 1 = (1 - √5) / 4`. -/
@[simp] theorem batirCosNode_five_one : batirCosNode 5 1 = (1 - √5) / 4 := by
  rw [batirCosNode_def, show (2 * ((1 : ℕ) : ℝ) + 1) * π / ((5 : ℕ) : ℝ) = π - 2 * (π / 5) by
    push_cast; ring, cos_pi_sub, cos_two_mul, cos_pi_div_five]
  linear_combination -(1 / 8 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private noncomputable def batirRoot (m j : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * (j : ℂ) + 1) * Real.pi / (m : ℂ)))

private lemma batirRoot_pow_eq_neg_one {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : batirRoot m j ^ m = -1 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [batirRoot, ← Complex.exp_nat_mul, show (m : ℂ) *
    (Complex.I * ((2 * (j : ℂ) + 1) * Real.pi / (m : ℂ))) =
    (j : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by field_simp [hmC],
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private lemma batirRoot_injOn {m : ℕ} (hm : 1 ≤ m) : Set.InjOn (batirRoot m) (Finset.range m) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0), Complex.ofReal_ne_zero.mpr pi_ne_zero,
    Complex.I_ne_zero] at hn
  have hZ : 2 * (i : ℤ) + 1 = 2 * (j : ℤ) + 1 + 2 * ((m : ℤ) * n) := by
    simpa only [mul_assoc] using (by exact_mod_cast hn :
      2 * (i : ℤ) + 1 = 2 * (j : ℤ) + 1 + 2 * (m : ℤ) * n)
  have hiZ : (i : ℤ) < m := by exact_mod_cast hi
  have hjZ : (j : ℤ) < m := by exact_mod_cast hj
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have := mul_le_mul_of_nonneg_left (by omega : n ≤ -1) (by omega : (0 : ℤ) ≤ m)
    simp at this; omega
  · omega
  · have := mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ n) (by omega : (0 : ℤ) ≤ m)
    simp at this; omega

private lemma pow_add_one_eq_prod_batirRoot {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    z ^ m + 1 = ∏ j ∈ Finset.range m, (z - batirRoot m j) := by
  classical
  let P : Polynomial ℂ := Polynomial.X ^ m + Polynomial.C 1
  let Q : Polynomial ℂ := ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (batirRoot m j))
  suffices hPQ : P = Q by simpa [P, Q, Polynomial.eval_prod] using congrArg (Polynomial.eval z) hPQ
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_add_C
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (P - Q).degree < (m : WithBot ℕ) := by
    rw [← hP_deg, ← Polynomial.degree_eq_natDegree hP_monic.ne_zero]
    exact Polynomial.degree_sub_lt_left (by rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero,
      Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hP_deg, hQ_deg])
      hP_monic.ne_zero (hP_monic.trans hQ_monic.symm)
  have hS_sub : (Finset.range m).image (batirRoot m) ⊆ (P - Q).roots.toFinset := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, show P.eval (batirRoot m j) = 0 by simp [P, batirRoot_pow_eq_neg_one hm],
      Polynomial.eval_prod, Finset.prod_eq_zero hj (by simp), sub_self]
  have hcard_le : m ≤ (P - Q).natDegree :=
    (by rw [Finset.card_image_of_injOn (batirRoot_injOn hm), Finset.card_range] :
      m = ((Finset.range m).image (batirRoot m)).card).le
      |>.trans (Finset.card_le_card hS_sub)
      |>.trans (Multiset.toFinset_card_le _) |>.trans (Polynomial.card_roots' (P - Q))
  rw [Polynomial.degree_eq_natDegree hsub_ne] at hdeg_lt
  exact not_lt_of_ge (WithBot.coe_le_coe.mpr hcard_le) hdeg_lt

private lemma batirRoot_pair_mul {m k : ℕ} (hkm : k < m) (z : ℝ) :
    ((z : ℂ) - batirRoot m k) * ((z : ℂ) - batirRoot m (m - 1 - k)) =
      (z : ℂ) ^ 2 - 2 * (batirCosNode m k : ℂ) * (z : ℂ) + 1 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((m - 1 - k : ℕ) : ℂ) = (m : ℂ) - 1 - (k : ℂ) := by
    rw [Nat.cast_sub (by omega : k ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hrefl : batirRoot m (m - 1 - k) =
      Complex.exp (-Complex.I * ((2 * (k : ℂ) + 1) * Real.pi / (m : ℂ))) := by
    rw [batirRoot, hcast, show Complex.I * ((2 * ((m : ℂ) - 1 - (k : ℂ)) + 1) * Real.pi / (m : ℂ)) =
      2 * Real.pi * Complex.I + (-Complex.I * ((2 * (k : ℂ) + 1) * Real.pi / (m : ℂ))) by
        field_simp [hmC]; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [hrefl, batirRoot, batirCosNode_def]
  set θ : ℝ := (2 * (k : ℝ) + 1) * π / (m : ℝ)
  rw [show (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / (m : ℂ) = (θ : ℂ) by dsimp [θ]; push_cast; rfl,
    Complex.ofReal_cos, Complex.cos, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring]
  have hmul : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  linear_combination hmul

private lemma pow_add_one_eq_prod_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (z : ℝ) :
    z ^ m + 1 = ∏ k ∈ Finset.range (m / 2), (z ^ 2 - 2 * batirCosNode m k * z + 1) := by
  have h2m : 2 * (m / 2) = m := Nat.two_mul_div_two_of_even heven
  apply Complex.ofReal_injective
  have hc := pow_add_one_eq_prod_batirRoot (by omega : 1 ≤ m) (z : ℂ)
  conv_lhs at hc => rw [show (z : ℂ) ^ m + 1 = ((z ^ m + 1 : ℝ) : ℂ) by push_cast; rfl]
  rw [hc, ← Finset.prod_range_mul_prod_Ico _ (by omega : m / 2 ≤ m),
    Finset.prod_Ico_eq_prod_range, show m - m / 2 = m / 2 by omega,
    ← Finset.prod_range_reflect (fun i ↦ (z : ℂ) - batirRoot m (m / 2 + i)) (m / 2),
    ← Finset.prod_mul_distrib]
  push_cast
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [show m / 2 + (m / 2 - 1 - k) = m - 1 - k by have := Finset.mem_range.mp hk; omega]
    exact batirRoot_pair_mul (by have := Finset.mem_range.mp hk; omega) z

private lemma pow_add_one_eq_mul_prod_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (z : ℝ) :
    z ^ m + 1 =
      (z + 1) * ∏ k ∈ Finset.range ((m - 1) / 2), (z ^ 2 - 2 * batirCosNode m k * z + 1) := by
  set n := (m - 1) / 2
  have h2m : 2 * n + 1 = m := by
    dsimp [n]
    rw [Nat.two_mul_div_two_of_even (Nat.Odd.sub_odd hodd odd_one), Nat.sub_add_cancel hm]
  apply Complex.ofReal_injective
  have hc := pow_add_one_eq_prod_batirRoot hm (z : ℂ)
  conv_lhs at hc => rw [show (z : ℂ) ^ m + 1 = ((z ^ m + 1 : ℝ) : ℂ) by push_cast; rfl]
  rw [hc, ← (Finset.prod_range_mul_prod_Ico _ (by omega : n + 1 ≤ m)), Finset.prod_range_succ,
    Finset.prod_Ico_eq_prod_range, show m - (n + 1) = n by omega,
    ← Finset.prod_range_reflect (fun i ↦ (z : ℂ) - batirRoot m (n + 1 + i)) n,
    mul_right_comm _ ((z : ℂ) - batirRoot m n),
    mul_comm _ ((z : ℂ) - batirRoot m n), ← Finset.prod_mul_distrib]
  have hmid : batirRoot m n = -1 := by
    rw [batirRoot, show 2 * (n : ℂ) + 1 = (m : ℂ) by exact_mod_cast h2m,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), mul_comm, Complex.exp_pi_mul_I]
  rw [hmid, sub_neg_eq_add]; push_cast; congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [show n + 1 + (n - 1 - k) = m - 1 - k by have := Finset.mem_range.mp hk; omega]
    exact batirRoot_pair_mul (by have := Finset.mem_range.mp hk; omega) z

private lemma quad_sub_div_eq {m k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    ((1 - x) / x) ^ 2 - 2 * batirCosNode m k * ((1 - x) / x) + 1 =
      (1 - 2 * x * (1 - x) * (batirCosNode m k + 1)) / x ^ 2 := by field_simp [hx]; ring

private lemma quad_sub_div_ne_zero {m k : ℕ} (hk : k < m / 2) {x : ℝ} (hx : x ≠ 0) :
    ((1 - x) / x) ^ 2 - 2 * batirCosNode m k * ((1 - x) / x) + 1 ≠ 0 := by
  rw [quad_sub_div_eq hx]
  exact div_ne_zero (one_sub_two_mul_batirCosNode_pos hk x).ne' (pow_ne_zero 2 hx)

private lemma log_prod_quad_sub_div {m n : ℕ} (hn : n ≤ m / 2) {x : ℝ} (hx : x ≠ 0) :
    log (∏ k ∈ Finset.range n, (((1 - x) / x) ^ 2 - 2 * batirCosNode m k * ((1 - x) / x) + 1)) =
      (∑ k ∈ Finset.range n, log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1))) -
        2 * (n : ℝ) * log |x| := by
  have hx_abs : |x| ≠ 0 := abs_ne_zero.mpr hx
  rw [Real.log_prod fun k hk ↦ quad_sub_div_ne_zero ((Finset.mem_range.mp hk).trans_le hn) hx,
    Finset.sum_congr rfl (g := fun k ↦ log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1)) -
      2 * log |x|) fun k hk ↦ by
        have hk' := (Finset.mem_range.mp hk).trans_le hn
        rw [quad_sub_div_eq hx, ← sq_abs x,
          Real.log_div (one_sub_two_mul_batirCosNode_pos hk' x).ne' (pow_ne_zero 2 hx_abs),
          Real.log_pow]
        push_cast; ring,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- For `1 ≤ m` and every nonzero `x : ℝ`, `((1 - x) / x) ^ m + 1 ≠ 0`. -/
theorem one_sub_div_pow_add_one_ne_zero {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    ((1 - x) / x) ^ m + 1 ≠ 0 := by
  rcases Nat.even_or_odd m with heven | hodd
  · rw [pow_add_one_eq_prod_of_even (by obtain ⟨k, rfl⟩ := heven; omega) heven]
    exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ quad_sub_div_ne_zero (Finset.mem_range.mp hk) hx
  · rw [pow_add_one_eq_mul_prod_of_odd hm hodd,
      show (1 - x) / x + 1 = 1 / x by field_simp [hx]; ring]
    exact mul_ne_zero (one_div_ne_zero hx) (Finset.prod_ne_zero_iff.mpr fun k hk ↦
      quad_sub_div_ne_zero (by have := Finset.mem_range.mp hk; omega) hx)

/-- For every `m : ℕ` and `0 < x`, `((1 - x) / x) ^ m + 1` is strictly positive. -/
theorem one_sub_div_pow_add_one_pos {m : ℕ} {x : ℝ} (hx : 0 < x) : 0 < ((1 - x) / x) ^ m + 1 := by
  set z : ℝ := (1 - x) / x
  have hz_gt : -1 < z := (lt_div_iff₀ hx).mpr (by linarith)
  rcases le_or_gt 0 z with hz0 | hz0
  · linarith [pow_nonneg hz0 m]
  · rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    · have hpow : |z ^ m| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg z) (abs_lt.mpr ⟨hz_gt, hz0.trans zero_lt_one⟩) hm0
      linarith [(abs_lt.mp hpow).1]

/-- For odd `m` and every negative `x < 0`, `((1 - x) / x) ^ m + 1` is strictly negative. -/
theorem one_sub_div_pow_add_one_neg_of_odd {m : ℕ} (hodd : Odd m) {x : ℝ} (hx : x < 0) :
    ((1 - x) / x) ^ m + 1 < 0 := by
  have hz_eq : (1 - x) / x = x⁻¹ - 1 := by field_simp [hx.ne]
  have hneg_gt : 1 < -((1 - x) / x) := by linarith [inv_lt_zero.mpr hx]
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd
  have hpow : 1 < (-((1 - x) / x)) ^ m := one_lt_pow₀ hneg_gt hm0
  rw [hodd.neg_pow] at hpow
  linarith

/-- Modulus-guarded logarithmic cyclotomic factorization of `|((1 - x) / x) ^ m + 1|` for even
`m ≥ 2` and `x ≠ 0`. -/
theorem log_abs_one_sub_div_pow_add_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {x : ℝ}
    (hx : x ≠ 0) : log |((1 - x) / x) ^ m + 1| =
      (∑ k ∈ Finset.range (m / 2), log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1))) -
        (m : ℝ) * log |x| := by
  have hpos : 0 < ((1 - x) / x) ^ m + 1 :=
    add_pos_of_nonneg_of_pos (heven.pow_nonneg _) zero_lt_one
  have h2mR : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.two_mul_div_two_of_even heven
  rw [abs_of_pos hpos, pow_add_one_eq_prod_of_even hm heven, log_prod_quad_sub_div le_rfl hx]
  linear_combination -log |x| * h2mR

/-- Modulus-guarded logarithmic cyclotomic factorization of `|((1 - x) / x) ^ m + 1|` for odd
`m ≥ 1` and `x ≠ 0`. -/
theorem log_abs_one_sub_div_pow_add_one_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) {x : ℝ}
    (hx : x ≠ 0) : log |((1 - x) / x) ^ m + 1| =
      (∑ k ∈ Finset.range ((m - 1) / 2), log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1))) -
        (m : ℝ) * log |x| := by
  have h2m : 2 * ((m - 1) / 2) + 1 = m := by
    rw [Nat.two_mul_div_two_of_even (Nat.Odd.sub_odd hodd odd_one), Nat.sub_add_cancel hm]
  have hprod_pos : 0 < (∏ k ∈ Finset.range ((m - 1) / 2),
      (((1 - x) / x) ^ 2 - 2 * batirCosNode m k * ((1 - x) / x) + 1)) :=
    Finset.prod_pos fun k hk ↦ by
      rw [quad_sub_div_eq hx]
      exact div_pos (one_sub_two_mul_batirCosNode_pos
        (by have := Finset.mem_range.mp hk; omega) x) (sq_pos_of_ne_zero hx)
  rw [pow_add_one_eq_mul_prod_of_odd hm hodd, show (1 - x) / x + 1 = x⁻¹ by field_simp [hx]; ring,
    abs_mul, abs_inv, abs_of_pos hprod_pos,
    Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hx)) hprod_pos.ne', Real.log_inv,
    log_prod_quad_sub_div (by omega) hx]
  linear_combination -log |x| *
    (by exact_mod_cast h2m : 2 * (((m - 1) / 2 : ℕ) : ℝ) + 1 = (m : ℝ))

/-- Unified modulus-guarded logarithmic cyclotomic factorization of `|((1 - x) / x) ^ m + 1|` for
all `1 ≤ m` and `x ≠ 0`. -/
theorem log_abs_one_sub_div_pow_add_one {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 0) :
    log |((1 - x) / x) ^ m + 1| =
      (∑ k ∈ Finset.range (m / 2), log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1))) -
        (m : ℝ) * log |x| := by
  rcases Nat.even_or_odd m with heven | hodd
  · exact log_abs_one_sub_div_pow_add_one_of_even (by obtain ⟨k, rfl⟩ := heven; omega) heven hx
  · obtain ⟨n, hn⟩ := hodd; rw [← show (m - 1) / 2 = m / 2 by omega]
    exact log_abs_one_sub_div_pow_add_one_of_odd hm ⟨n, hn⟩ hx

/-- Logarithmic cyclotomic factorization of `((1 - x) / x) ^ m + 1` for even `m ≥ 2` and
`0 < x`. -/
theorem log_one_sub_div_pow_add_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {x : ℝ}
    (hx : 0 < x) : log (((1 - x) / x) ^ m + 1) =
      (∑ k ∈ Finset.range (m / 2), log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1))) -
        (m : ℝ) * log x := by
  simpa only [abs_of_pos (one_sub_div_pow_add_one_pos hx), abs_of_pos hx] using
    log_abs_one_sub_div_pow_add_one_of_even hm heven hx.ne'

/-- Logarithmic cyclotomic factorization of `((1 - x) / x) ^ m + 1` for odd `m ≥ 1` and
`0 < x`. -/
theorem log_one_sub_div_pow_add_one_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) {x : ℝ}
    (hx : 0 < x) : log (((1 - x) / x) ^ m + 1) =
      (∑ k ∈ Finset.range ((m - 1) / 2), log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1))) -
        (m : ℝ) * log x := by
  simpa only [abs_of_pos (one_sub_div_pow_add_one_pos hx), abs_of_pos hx] using
    log_abs_one_sub_div_pow_add_one_of_odd hm hodd hx.ne'

/-- Unified logarithmic cyclotomic factorization of `((1 - x) / x) ^ m + 1` for all `1 ≤ m` and
`0 < x`. -/
theorem log_one_sub_div_pow_add_one {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    log (((1 - x) / x) ^ m + 1) =
      (∑ k ∈ Finset.range (m / 2), log (1 - 2 * x * (1 - x) * (batirCosNode m k + 1))) -
        (m : ℝ) * log x := by
  simpa only [abs_of_pos (one_sub_div_pow_add_one_pos hx), abs_of_pos hx] using
    log_abs_one_sub_div_pow_add_one hm hx.ne'

/-- At `m = 2` and `x = -1 ≠ 0`, the complex principal-logarithm evaluation of the unguarded even
cyclotomic formula fails because `Complex.log (-1)` contributes `-2 * π * I`. -/
theorem cyclotomic_log_even_complex_neg_one_ne :
    Complex.log (((1 - (-1 : ℂ)) / (-1 : ℂ)) ^ 2 + 1) ≠
      (∑ k ∈ Finset.range (2 / 2),
        Complex.log (1 - 2 * (-1 : ℂ) * (1 - (-1 : ℂ)) * ((batirCosNode 2 k : ℂ) + 1))) -
        (2 : ℂ) * Complex.log (-1 : ℂ) := by
  intro heq
  have him := congrArg Complex.im heq
  simp only [show (2 : ℕ) / 2 = 1 by rfl, Finset.sum_range_one, batirCosNode_two_zero,
    Complex.ofReal_zero, zero_add] at him
  have h5_lhs : (((1 - (-1 : ℂ)) / (-1 : ℂ)) ^ 2 + 1 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
  have h5_rhs : (1 - 2 * (-1 : ℂ) * (1 - (-1 : ℂ)) * 1 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
  have hm1 : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h5_lhs, h5_rhs, hm1, h2, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.log_im, Complex.log_im,
    Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
    Complex.arg_ofReal_of_neg (by norm_num : (-1 : ℝ) < 0)] at him
  linarith [pi_pos]

/-- At `m = 1` and `x = -1 ≠ 0`, the complex principal-logarithm evaluation of the unguarded odd
cyclotomic formula fails because `π * I ≠ -π * I`. -/
theorem cyclotomic_log_odd_complex_neg_one_ne :
    Complex.log (((1 - (-1 : ℂ)) / (-1 : ℂ)) ^ 1 + 1) ≠
      (∑ k ∈ Finset.range ((1 - 1) / 2),
        Complex.log (1 - 2 * (-1 : ℂ) * (1 - (-1 : ℂ)) * ((batirCosNode 1 k : ℂ) + 1))) -
        (1 : ℂ) * Complex.log (-1 : ℂ) := by
  intro heq
  have him := congrArg Complex.im heq
  simp only [Nat.sub_self, Nat.zero_div, Finset.range_zero, Finset.sum_empty, zero_sub,
    one_mul, pow_one, Complex.neg_im] at him
  have hm1_lhs : ((1 - (-1 : ℂ)) / (-1 : ℂ) + 1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  have hm1_rhs : (-1 : ℂ) = ((-1 : ℝ) : ℂ) := by norm_num
  rw [hm1_lhs, hm1_rhs, Complex.log_im,
    Complex.arg_ofReal_of_neg (by norm_num : (-1 : ℝ) < 0)] at him
  linarith [pi_pos]

/-! ### Gamma, digamma, and Beta–logarithm integrals -/

/-- Factorial evaluation of the real Gamma function at half-integers `k + 1 / 2`. -/
theorem Gamma_nat_add_one_half (k : ℕ) :
    Gamma ((k : ℝ) + 1 / 2) = ((2 * k).factorial : ℝ) * √π / (4 ^ k * (k.factorial : ℝ)) :=
  Gamma_nat_add_half_eq_factorial k

/-- Evaluation of `Real.digamma` at positive integers `n + 1` in terms of `eulerMascheroniConstant`
and the harmonic number `harmonic n`. -/
theorem digamma_nat_add_one_eq (n : ℕ) :
    digamma ((n : ℝ) + 1) = -eulerMascheroniConstant + (harmonic n : ℝ) := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal]; push_cast; rw [Complex.digamma_nat_add_one]; ring

/-- Euler's reflection formula for `Real.digamma` away from the integers. -/
theorem digamma_sub_digamma_one_sub {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    digamma s - digamma (1 - s) = -π * cot (π * s) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← Complex.digamma_ofReal, ← Complex.digamma_ofReal,
    show ((1 - s : ℝ) : ℂ) = 1 - (s : ℂ) by push_cast; rfl,
    Complex.digamma_one_sub fun k hk ↦ hs k (by exact_mod_cast hk),
    Real.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin]; push_cast; ring

/-- Evaluation of `Real.digamma` at half-integers `k + 1 / 2` in terms of `harmonic (2 * k)`,
`harmonic k`, and `digamma (1 / 2)`. -/
theorem digamma_nat_add_one_half (k : ℕ) :
    digamma ((k : ℝ) + 1 / 2) =
      2 * (harmonic (2 * k) : ℝ) - (harmonic k : ℝ) + digamma (1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpoles : ∀ m : ℕ, (k : ℝ) + 1 / 2 ≠ -(m : ℝ) := fun m _ ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
    rw [show (((k + 1 : ℕ) : ℝ) + 1 / 2) = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
      digamma_apply_add_one hpoles, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      harmonic_succ, harmonic_succ, harmonic_succ]; push_cast
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show 2 * (k : ℝ) + 1 ≠ 0 by positivity,
      show 2 * (k : ℝ) + 2 ≠ 0 by positivity, show (k : ℝ) + 1 / 2 ≠ 0 by positivity]; ring

/-- Product evaluation of `Γ(p + 1 / 3) * Γ(p + 2 / 3)` in terms of `(3 * p)!` and `p!`. -/
theorem Gamma_add_one_third_mul_Gamma_add_two_thirds (p : ℕ) :
    Gamma ((p : ℝ) + 1 / 3) * Gamma ((p : ℝ) + 2 / 3) =
      2 * π * √3 * ((3 * p).factorial : ℝ) / (3 ^ (3 * p + 1) * (p.factorial : ℝ)) := by
  induction p with
  | zero =>
    have hrefl := Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by ring, show π * (1 / 3 : ℝ) = π / 3 by ring,
      sin_pi_div_three] at hrefl
    simp only [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      pow_one, hrefl]
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), pi_pos]
  | succ p ih =>
    rw [show ((p + 1 : ℕ) : ℝ) + 1 / 3 = ((p : ℝ) + 1 / 3) + 1 by push_cast; ring,
      show ((p + 1 : ℕ) : ℝ) + 2 / 3 = ((p : ℝ) + 2 / 3) + 1 by push_cast; ring,
      Gamma_add_one (by positivity), Gamma_add_one (by positivity), mul_mul_mul_comm, ih,
      show 3 * (p + 1) = 3 * p + 3 by omega, Nat.factorial_succ (3 * p + 2),
      Nat.factorial_succ (3 * p + 1), Nat.factorial_succ (3 * p), Nat.factorial_succ p,
      show 3 * p + 3 + 1 = (3 * p + 1) + 3 by omega, pow_add]; push_cast
    field_simp [Nat.cast_ne_zero.mpr p.factorial_ne_zero, show ((p : ℝ) + 1) ≠ 0 by positivity]
    ring

/-- Product evaluation of `Γ(p + 1 / 4) * Γ(p + 3 / 4)` in terms of `(4 * p)!` and `(2 * p)!`. -/
theorem Gamma_add_one_fourth_mul_Gamma_add_three_fourths (p : ℕ) :
    Gamma ((p : ℝ) + 1 / 4) * Gamma ((p : ℝ) + 3 / 4) =
      π * √2 * ((4 * p).factorial : ℝ) / (((2 * p).factorial : ℝ) * 4 ^ (3 * p)) := by
  induction p with
  | zero =>
    have hrefl := Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by ring, show π * (1 / 4 : ℝ) = π / 4 by ring,
      sin_pi_div_four] at hrefl
    simp only [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      pow_zero, div_one, hrefl]
    rw [div_eq_iff (by positivity)]; nlinarith [sq_sqrt zero_le_two, pi_pos]
  | succ p ih =>
    rw [show ((p + 1 : ℕ) : ℝ) + 1 / 4 = ((p : ℝ) + 1 / 4) + 1 by push_cast; ring,
      show ((p + 1 : ℕ) : ℝ) + 3 / 4 = ((p : ℝ) + 3 / 4) + 1 by push_cast; ring,
      Gamma_add_one (by positivity), Gamma_add_one (by positivity), mul_mul_mul_comm, ih,
      show 4 * (p + 1) = 4 * p + 4 by omega, show 2 * (p + 1) = 2 * p + 2 by omega,
      Nat.factorial_succ (4 * p + 3), Nat.factorial_succ (4 * p + 2),
      Nat.factorial_succ (4 * p + 1), Nat.factorial_succ (4 * p),
      Nat.factorial_succ (2 * p + 1), Nat.factorial_succ (2 * p),
      show 3 * (p + 1) = 3 * p + 3 by omega, pow_add]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (2 * p).factorial_ne_zero,
      show (2 * (p : ℝ) + 1) ≠ 0 by positivity, show (2 * (p : ℝ) + 2) ≠ 0 by positivity]; ring

private lemma beta_log_domination {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * log t) (Set.Ioo 0 1) ∧
      HasDerivAt (fun s : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t) ^ (b - 1))
        (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) * log t) a := by
  let ε : ℝ := a / 4; have hε : 0 < ε := by dsimp [ε]; positivity
  let bound : ℝ → ℝ := fun t ↦ ε⁻¹ * (t ^ (ε - 1) * (1 - t) ^ (b - 1))
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℝ) (t : ℝ) ↦ t ^ (s - 1) * (1 - t) ^ (b - 1))
    (F' := fun (s : ℝ) (t : ℝ) ↦ t ^ (s - 1) * (1 - t) ^ (b - 1) * log t)
    (bound := bound) (Metric.ball_mem_nhds a (half_pos ha))
    (Eventually.of_forall fun s ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩)
    (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_ge : 2 * ε ≤ s := by dsimp [ε]; linarith [(abs_lt.mp hs).1]
      have hlog_le : |log t| ≤ ε⁻¹ * t ^ (-ε) := by
        rw [abs_of_neg (log_neg ht.1 ht.2), le_inv_mul_iff₀ hε, rpow_def_of_pos ht.1,
          show log t * -ε = ε * -log t by ring]; linarith [add_one_le_exp (ε * -log t)]
      have hrpow_le := rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith : 2 * ε - 1 ≤ s - 1)
      have h1t_nn : 0 ≤ (1 - t) ^ (b - 1) := rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg ht.1.le _),
        abs_of_nonneg h1t_nn]
      calc t ^ (s - 1) * (1 - t) ^ (b - 1) * |log t|
          ≤ t ^ (2 * ε - 1) * (1 - t) ^ (b - 1) * (ε⁻¹ * t ^ (-ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hrpow_le h1t_nn) hlog_le (abs_nonneg _)
              (mul_nonneg (rpow_nonneg ht.1.le _) h1t_nn)
        _ = ε⁻¹ * ((t ^ (2 * ε - 1) * t ^ (-ε)) * (1 - t) ^ (b - 1)) := by ring
        _ = bound t := by dsimp [bound]; rw [← rpow_add ht.1, show 2 * ε - 1 + -ε = ε - 1 by ring])
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hε, hb⟩).const_mul ε⁻¹)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht s _ ↦
      ((((hasDerivAt_id s).sub_const 1).const_rpow ht.1).mul_const
        ((1 - t) ^ (b - 1))).congr_deriv (by dsimp only [id]; ring))

/-- Integrability of the Beta–logarithm kernel `t ^ (a - 1) * (1 - t) ^ (b - 1) * log t` on
`(0, 1)` for `0 < a` and `0 < b`. -/
theorem integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * log t)
      (Set.Ioo 0 1) := (beta_log_domination ha hb).1

/-- Parametric derivative of Euler's Beta integral on `(0, 1)`: for `0 < a` and `0 < b`,
`∫ t in (0, 1), t ^ (a - 1) * (1 - t) ^ (b - 1) * log t = B(a, b) * (ψ(a) - ψ(a + b))`. -/
theorem integral_Ioo_rpow_mul_one_sub_rpow_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) * log t) =
      Gamma a * Gamma b / Gamma (a + b) * (digamma a - digamma (a + b)) := by
  have hd_int := (beta_log_domination ha hb).2
  have ha_reg : ∀ m : ℕ, a ≠ -(m : ℝ) := fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hab_reg : ∀ m : ℕ, a + b ≠ -(m : ℝ) := fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd_log1 : HasDerivAt (fun s : ℝ ↦ log (Gamma s)) (digamma a) a := hasDerivAt_log_Gamma ha_reg
  have hd_log2 : HasDerivAt (fun s : ℝ ↦ log (Gamma (s + b))) (digamma (a + b)) a := by
    have hc := (hasDerivAt_log_Gamma (x := a + b) hab_reg).comp a ((hasDerivAt_id a).add_const b)
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Gamma b * exp (log (Gamma s) - log (Gamma (s + b))))
      (Gamma b * (exp (log (Gamma a) - log (Gamma (a + b))) * (digamma a - digamma (a + b)))) a :=
    ((hd_log1.sub hd_log2).exp).const_mul (Gamma b)
  have hev : (fun s : ℝ ↦ Gamma b * exp (log (Gamma s) - log (Gamma (s + b)))) =ᶠ[𝓝 a]
      fun s : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t) ^ (b - 1) := by
    filter_upwards [Ioi_mem_nhds ha] with s (hs : 0 < s)
    rw [exp_sub, exp_log (Gamma_pos_of_pos hs),
      exp_log (Gamma_pos_of_pos (by linarith : 0 < s + b)), betaIntegral_eq_gamma_div hs hb]; ring
  rw [show Gamma b * (exp (log (Gamma a) - log (Gamma (a + b))) * (digamma a - digamma (a + b))) =
      Gamma a * Gamma b / Gamma (a + b) * (digamma a - digamma (a + b)) by
    rw [exp_sub, exp_log (Gamma_pos_of_pos ha),
      exp_log (Gamma_pos_of_pos (by linarith : 0 < a + b))]; ring] at hd_exp
  exact hd_int.unique (hd_exp.congr_of_eventuallyEq hev.symm)

/-- Specialization of the Beta–logarithm integral at `a = 1 / q` and `b = 1 - 1 / q` for `1 < q`. -/
theorem integral_Ioo_one_sub_rpow_neg_inv_mul_rpow_mul_log {q : ℝ} (hq : 1 < q) :
    (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / q)) * t ^ (1 / q - 1) * log t) =
      π / sin (π / q) * (digamma (1 / q) - digamma 1) := by
  have ha : 0 < 1 / q := by positivity
  have hb : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one (by linarith)).mpr hq)
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun t : ℝ ↦
      t ^ (1 / q - 1) * (1 - t) ^ ((1 - 1 / q) - 1) * log t) (fun t _ ↦ by
        rw [show (1 - 1 / q) - 1 = -(1 / q) by ring]; ring),
    integral_Ioo_rpow_mul_one_sub_rpow_mul_log ha hb,
    show 1 / q + (1 - 1 / q) = 1 by ring, Gamma_one, div_one, Gamma_mul_Gamma_one_sub,
    show π * (1 / q) = π / q by ring]

private lemma integrableOn_and_integral_Ioi_rpow_log_div_one_add {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) : IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * log y / (1 + y)) (Set.Ioi 0) ∧
      (∫ y in Set.Ioi (0 : ℝ), y ^ (a - 1) * log y / (1 + y)) =
        π / sin (π * a) * (digamma a - digamma (1 - a)) := by
  let b : ℝ := 1 - a; have hb : 0 < b := sub_pos.mpr ha1
  have hchart : (fun t : ℝ ↦ t / (1 - t)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
  have hpull (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      |((1 - t) ^ 2)⁻¹| • (((t / (1 - t)) ^ (a - 1) * log (t / (1 - t)) / (1 + t / (1 - t)))) =
        t ^ (a - 1) * (1 - t) ^ (b - 1) * log t -
          t ^ (a - 1) * (1 - t) ^ (b - 1) * log (1 - t) := by
    have hjac := TauCeti.abs_deriv_smul_one_add_rpow a b ht.2
    rw [show -(a + b) = (-1 : ℝ) by dsimp [b]; ring, rpow_neg_one, smul_eq_mul] at hjac
    rw [smul_eq_mul, log_div ht.1.ne' (sub_pos.mpr ht.2).ne',
      show (t / (1 - t)) ^ (a - 1) * (log t - log (1 - t)) / (1 + t / (1 - t)) =
        ((t / (1 - t)) ^ (a - 1) * (1 + t / (1 - t))⁻¹) * (log t - log (1 - t)) by ring,
      ← mul_assoc, hjac]; ring
  have hint1 := integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log ha0 hb
  have hrefl_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) * log (1 - t))
      (Ioo 0 1) := by
    have hcomp := (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log hb ha0)).comp_sub_left 1).symm
    simp only [sub_self, sub_zero] at hcomp
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hcomp).congr_fun
      (fun t _ ↦ by simp only [sub_sub_cancel]; ring) measurableSet_Ioo
  have hint_y : IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * log y / (1 + y)) (Set.Ioi 0) := by
    rw [← hchart, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt ht.2)).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self)]
    exact (hint1.sub hrefl_int).congr_fun (fun t ht ↦ (hpull t ht).symm) measurableSet_Ioo
  refine ⟨hint_y, ?_⟩
  have hrefl_val : (∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) * log (1 - t)) =
      ∫ s in Ioo (0 : ℝ) 1, s ^ (b - 1) * (1 - s) ^ (a - 1) * log s := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ s ^ (b - 1) * (1 - s) ^ (a - 1) * log s) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    exact (intervalIntegral.integral_congr fun t _ ↦ by simp only [sub_sub_cancel]; ring).trans hsub
  rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt ht.2)).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
    setIntegral_congr_fun measurableSet_Ioo hpull, integral_sub hint1 hrefl_int, hrefl_val,
    integral_Ioo_rpow_mul_one_sub_rpow_mul_log ha0 hb,
    integral_Ioo_rpow_mul_one_sub_rpow_mul_log hb ha0,
    show a + b = 1 by dsimp [b]; ring, show b + a = 1 by dsimp [b]; ring,
    Gamma_one, div_one, div_one, mul_comm (Gamma b) (Gamma a),
    show Gamma a * Gamma b = π / sin (π * a) from Gamma_mul_Gamma_one_sub a]
  dsimp [b]; ring

private lemma rpow_log_pullback {q u : ℝ} (hq0 : 0 < q) (hu : 0 < u) :
    (1 / q ^ 2) * ((q * u ^ (q - 1)) * ((u ^ q) ^ ((1 - 1 / q) - 1) * log (u ^ q) / (1 + u ^ q))) =
      u ^ (q - 2) * log u / (u ^ q + 1) := by
  rw [log_rpow hu, ← rpow_mul hu.le, show q * (1 - 1 / q - 1) = -1 by field_simp [hq0.ne']; ring,
    add_comm 1 (u ^ q)]
  have hu_pow : u ^ (q - 1) * u ^ (-1 : ℝ) = u ^ (q - 2) := by rw [← rpow_add hu]; congr 1; ring
  calc 1 / q ^ 2 * (q * u ^ (q - 1) * (u ^ (-1 : ℝ) * (q * log u) / (u ^ q + 1)))
      = (1 / q ^ 2) * (q ^ 2 * (u ^ (q - 1) * u ^ (-1 : ℝ)) * log u / (u ^ q + 1)) := by ring
    _ = u ^ (q - 2) * log u / (u ^ q + 1) := by rw [hu_pow]; field_simp [hq0.ne']

/-- Integrability of the logarithmic Mellin kernel `u ^ (q - 2) * log u / (u ^ q + 1)` on `(0, ∞)`
for `1 < q`. -/
theorem integrableOn_Ioi_rpow_mul_log_div_rpow_add_one {q : ℝ} (hq : 1 < q) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ u ^ (q - 2) * log u / (u ^ q + 1)) (Set.Ioi 0) := by
  have hq0 : 0 < q := by linarith
  have hy := (integrableOn_and_integral_Ioi_rpow_log_div_one_add
    (sub_pos.mpr ((div_lt_one hq0).mpr hq)) (by linarith [div_pos zero_lt_one hq0])).1
  have himg : (· ^ q) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; rw [mem_image]; constructor
    · rintro ⟨u, hu, rfl⟩; exact rpow_pos_of_pos hu q
    · exact fun hy ↦ ⟨y ^ (1 / q), rpow_pos_of_pos hy _, by simp [← rpow_mul hy.le, hq0.ne']⟩
  rw [← himg] at hy
  have hpull : IntegrableOn
      (fun u : ℝ ↦ |q * u ^ (q - 1)| • ((u ^ q) ^ ((1 - 1 / q) - 1) * log (u ^ q) / (1 + u ^ q)))
      (Ioi 0) := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ (hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hu).ne')).hasDerivWithinAt)
      ((rpow_left_injOn hq0.ne').mono fun _ hu ↦ le_of_lt hu) _).mp hy
  refine IntegrableOn.congr_fun (hpull.const_mul (1 / q ^ 2)) (fun u (hu : 0 < u) ↦ ?_)
    measurableSet_Ioi
  rw [smul_eq_mul, abs_of_pos (mul_pos hq0 (rpow_pos_of_pos hu _)), rpow_log_pullback hq0 hu]

/-- Improper logarithmic Mellin integral evaluation on `(0, ∞)` for `1 < q`:
`∫ u in (0, ∞), u ^ (q - 2) * log u / (u ^ q + 1) =
  π / (q ^ 2 * sin (π / q)) * (ψ(1 - 1 / q) - ψ(1 / q))`. -/
theorem integral_Ioi_rpow_mul_log_div_rpow_add_one {q : ℝ} (hq : 1 < q) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (q - 2) * log u / (u ^ q + 1)) =
      π / (q ^ 2 * sin (π / q)) * (digamma (1 - 1 / q) - digamma (1 / q)) := by
  have hq0 : 0 < q := by linarith
  have hy := (integrableOn_and_integral_Ioi_rpow_log_div_one_add
    (sub_pos.mpr ((div_lt_one hq0).mpr hq)) (by linarith [div_pos zero_lt_one hq0])).2
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), u ^ (q - 2) * log u / (u ^ q + 1)) =
      (1 / q ^ 2) * ∫ u in Set.Ioi (0 : ℝ),
        (q * u ^ (q - 1)) • ((u ^ q) ^ ((1 - 1 / q) - 1) * log (u ^ q) / (1 + u ^ q)) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [smul_eq_mul, rpow_log_pullback hq0 hu]
  rw [hcongr,
    integral_comp_rpow_Ioi_of_pos (g := fun y : ℝ ↦ y ^ ((1 - 1 / q) - 1) * log y / (1 + y)) hq0,
    hy, show 1 - (1 - 1 / q) = 1 / q by ring, show sin (π * (1 - 1 / q)) = sin (π / q) by
      rw [show π * (1 - 1 / q) = π - π / q by ring, sin_pi_sub]]; ring

/-- Interval integrability of `u ^ (q - 2) * log u / (u ^ q + 1)` on `[0, 1]` for `1 < q`. -/
theorem intervalIntegrable_rpow_mul_log_div_rpow_add_one {q : ℝ} (hq : 1 < q) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 2) * log u / (u ^ q + 1)) MeasureTheory.volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_Ioi_rpow_mul_log_div_rpow_add_one hq).mono_set Ioc_subset_Ioi_self)

/-- Unit-interval logarithmic integral evaluation in terms of the trigamma function `polygamma 1`
for `1 < q`. -/
theorem integral_unit_rpow_mul_log_div_rpow_add_one {q : ℝ} (hq : 1 < q) :
    (∫ u in (0 : ℝ)..1, u ^ (q - 2) * log u / (u ^ q + 1)) =
      (polygamma 1 ((2 * q - 1) / (2 * q)) - polygamma 1 ((q - 1) / (2 * q))) / (4 * q ^ 2) := by
  have hq0 : 0 < q := by linarith
  let ψ : ℝ → ℝ := fun t ↦ exp (-(t / (2 * q)))
  have himg : ψ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext u; rw [mem_image]; constructor
    · rintro ⟨t, ht : 0 < t, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos ht (by positivity)))⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨(-2 * q) * log u, mul_pos_of_neg_of_neg (by linarith) (log_neg hu0 hu1), ?_⟩
      dsimp [ψ]
      rw [show -((-2 * q) * log u / (2 * q)) = log u by field_simp [hq0.ne'], exp_log hu0]
  have hinj : InjOn ψ (Ioi 0) := fun t₁ _ t₂ _ h ↦ by
    have he := exp_injective h; field_simp [show (2 * q : ℝ) ≠ 0 by positivity] at he; linarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (-(1 / (2 * q)) * ψ t) (Ioi 0) t :=
    fun t _ ↦ ((((hasDerivAt_id t).div_const (2 * q)).neg).exp.congr_deriv
      (by dsimp [ψ, id]; ring)).hasDerivWithinAt
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hx1 : 0 < (2 * q - 1) / (2 * q) := div_pos (by linarith) (by positivity)
  have hx2 : 0 < (q - 1) / (2 * q) := div_pos (by linarith) (by positivity)
  have hcongr : (∫ t in Ioi (0 : ℝ), |-(1 / (2 * q)) * ψ t| •
      ((ψ t) ^ (q - 2) * log (ψ t) / ((ψ t) ^ q + 1))) = (1 / (4 * q ^ 2)) * ∫ t in Ioi (0 : ℝ),
        (t ^ 1 * exp (-((2 * q - 1) / (2 * q)) * t) / (1 - exp (-t)) -
          t ^ 1 * exp (-((q - 1) / (2 * q)) * t) / (1 - exp (-t))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have habs : |-(1 / (2 * q)) * ψ t| = (1 / (2 * q)) * ψ t := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (exp_pos _)]
    have hψ_pow1 : ψ t * (ψ t) ^ (q - 2) = exp (-((q - 1) / (2 * q)) * t) := by
      dsimp [ψ]; rw [← exp_mul, ← exp_add]; congr 1; field_simp [hq0.ne']; ring
    have hψ_powq : (ψ t) ^ q = exp (-(t / 2)) := by
      dsimp [ψ]; rw [← exp_mul]; congr 1; field_simp [hq0.ne']
    have hsq : exp (-(t / 2)) ^ 2 = exp (-t) := by rw [sq, ← exp_add]; congr 1; ring
    have hden1 : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have hden2 : exp (-(t / 2)) + 1 ≠ 0 := by linarith [exp_pos (-(t / 2))]
    have hexp_prod : exp (-((q - 1) / (2 * q)) * t) * exp (-(t / 2)) =
        exp (-((2 * q - 1) / (2 * q)) * t) := by
      rw [← exp_add]; congr 1; field_simp [hq0.ne']; ring
    have hfrac : exp (-((q - 1) / (2 * q)) * t) / (exp (-(t / 2)) + 1) =
        (exp (-((q - 1) / (2 * q)) * t) - exp (-((2 * q - 1) / (2 * q)) * t)) / (1 - exp (-t)) := by
      rw [div_eq_div_iff hden2 hden1, ← hexp_prod, ← hsq]; ring
    rw [smul_eq_mul, habs, show log (ψ t) = -(t / (2 * q)) from log_exp _, hψ_powq, pow_one,
      show 1 / (2 * q) * ψ t * ((ψ t) ^ (q - 2) * -(t / (2 * q)) / (exp (-(t / 2)) + 1)) =
        -(t / (4 * q ^ 2)) * ((ψ t * (ψ t) ^ (q - 2)) / (exp (-(t / 2)) + 1)) by ring,
      hψ_pow1, hfrac]; ring
  rw [hcongr, integral_sub (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi le_rfl hx1)
      (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi le_rfl hx2),
    ← neg_one_pow_mul_polygamma_eq_integral le_rfl hx1,
    ← neg_one_pow_mul_polygamma_eq_integral le_rfl hx2]; ring


end Papers.arxiv_2302_06640
