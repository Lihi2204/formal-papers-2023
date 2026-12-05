module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, Mykola A. Shpot, "Two
   closed-form evaluations for the generalized hypergeometric function ${}_4F_3(\frac1{16})$",
   arXiv:2303.07664, https://arxiv.org/abs/2303.07664. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Hypergeometric Even–Odd Decomposition

This module formalizes Sections 1 and 2 of Rathie and Shpot, *"Two closed-form evaluations for the
generalized hypergeometric function ${}_4F_3(\frac{1}{16})$"* (`arXiv:2303.07664`), together with
the common-parameter cancellation and specialization to ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid
\pm z)$ used in Section 3:

1. **Section 1 background (`\eqref{A4}`)**: Gamma-ratio formulas for rising Pochhammer symbols over
   `ℂ` and `ℝ`, global convergence of `ₚF_q` for `p ≤ q`, and `ℝ`–`ℂ` series bridges.
2. **Section 2 duplication & even–odd split**: Pochhammer and factorial duplication formulas,
   interleaved parameter-doubling maps `evenDoubleParam` and `oddDoubleParam`, term-level and
   series-level even–odd identities (`\eqref{BMP}` and `\eqref{BMM}`) over `ℂ` and `ℝ`.
3. **Parameter cancellation & `q = 2` reduction**: Permutation invariance and common-parameter
   cancellation for `ₚF_q`, yielding the exact ${}_4F_3(z^2)$ reductions of ${}_3F_2(\pm z)$ on
   `|z| < 1`.

## Main declarations

* `complex_ascPochhammer_eq_gamma_div`, `real_ascPochhammer_eq_gamma_div`,
  `summable_generalizedCoeff_of_le`, `ofReal_generalizedCoeff`, `ofReal_generalized`,
  `summable_generalizedCoeff_real_of_abs_lt_one`, `hasSum_generalized_real_of_abs_lt_one`.
* `ascPochhammer_two_mul`, `ascPochhammer_two_mul_add_one`,
  `factorial_two_mul_eq_ascPochhammer`, `factorial_two_mul_add_one_eq_ascPochhammer`.
* `evenDoubleParam`, `oddDoubleParam`, `prod_ascPochhammer_evenDoubleParam`,
  `prod_ascPochhammer_oddDoubleParam`, `nonResonantLower_evenDoubleParam`,
  `nonResonantLower_oddDoubleParam`.
* `generalizedCoeff_even_add_neg`, `generalizedCoeff_odd_add_neg_eq_zero`,
  `generalizedCoeff_even_sub_neg_eq_zero`, `generalizedCoeff_odd_sub_neg`,
  `generalized_add_neg_eq`, `generalized_sub_neg_eq`,
  `generalized_add_neg_real_eq`, `generalized_sub_neg_real_eq`.
* `generalizedCoeff_cons_cancel`, `generalized_cons_cancel`,
  `generalized_comp_perm_upper`, `generalized_comp_perm_lower`,
  `threeF2_half_add_neg_eq_fourF3`, `threeF2_half_sub_neg_eq_fourF3`.

## Source correspondence

* `main.tex`:
  - Section 1 (`\eqref{A4}`): `complex_ascPochhammer_eq_gamma_div`,
    `real_ascPochhammer_eq_gamma_div`, `summable_generalizedCoeff_of_le`,
    `ofReal_generalizedCoeff`, `ofReal_generalized`,
    `summable_generalizedCoeff_real_of_abs_lt_one`, `hasSum_generalized_real_of_abs_lt_one`.
  - Section 2 (`main.tex:160-161`): `ascPochhammer_two_mul`, `ascPochhammer_two_mul_add_one`,
    `factorial_two_mul_eq_ascPochhammer`, `factorial_two_mul_add_one_eq_ascPochhammer`.
  - Section 2 (`\eqref{BMP}`, `\eqref{BMM}`): `evenDoubleParam`, `oddDoubleParam`,
    `generalizedCoeff_even_add_neg`, `generalizedCoeff_odd_add_neg_eq_zero`,
    `generalizedCoeff_even_sub_neg_eq_zero`, `generalizedCoeff_odd_sub_neg`,
    `generalized_add_neg_eq`, `generalized_sub_neg_eq`,
    `generalized_add_neg_real_eq`, `generalized_sub_neg_real_eq`.
  - Section 3 (`q = 2` reduction): `generalizedCoeff_cons_cancel`, `generalized_cons_cancel`,
    `threeF2_half_add_neg_eq_fourF3`, `threeF2_half_sub_neg_eq_fourF3`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07664

open Filter Finset Function Polynomial
open scoped Nat Topology

/-! ### 1. Section 1 Background: Gamma Ratios, Convergence, and Real–Complex Bridges -/

section SectionOne

private lemma complex_gamma_add_nat (a : ℂ) (n : ℕ) (ha : ∀ m : ℕ, a + (m : ℂ) ≠ 0) :
    Complex.Gamma (a + n) = Complex.Gamma a * (ascPochhammer ℂ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : a + ((n + 1 : ℕ) : ℂ) = (a + n) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (a + n) (ha n), ih, ascPochhammer_succ_eval]
    ring

/-- Over `ℂ`, the rising Pochhammer symbol `(a)_n` equals `Γ(a + n) / Γ(a)` when `a ∉ -ℕ`. -/
theorem complex_ascPochhammer_eq_gamma_div (a : ℂ) (n : ℕ)
    (ha : ∀ m : ℕ, a + (m : ℂ) ≠ 0) :
    (ascPochhammer ℂ n).eval a = Complex.Gamma (a + n) / Complex.Gamma a := by
  have hgamma : Complex.Gamma a ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ ha m (by rw [hm, neg_add_cancel])
  rw [complex_gamma_add_nat a n ha, mul_div_cancel_left₀ _ hgamma]

private lemma real_gamma_add_nat (a : ℝ) (n : ℕ) (ha : ∀ m : ℕ, a + (m : ℝ) ≠ 0) :
    Real.Gamma (a + n) = Real.Gamma a * (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : a + ((n + 1 : ℕ) : ℝ) = (a + n) + 1 := by push_cast; ring
    rw [hadd, Real.Gamma_add_one (ha n), ih, ascPochhammer_succ_eval]
    ring

/-- Over `ℝ`, the rising Pochhammer symbol `(a)_n` equals `Γ(a + n) / Γ(a)` when `a ∉ -ℕ`. -/
theorem real_ascPochhammer_eq_gamma_div (a : ℝ) (n : ℕ)
    (ha : ∀ m : ℕ, a + (m : ℝ) ≠ 0) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a := by
  have hgamma : Real.Gamma a ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ ha m (by rw [hm, neg_add_cancel])
  rw [real_gamma_add_nat a n ha, mul_div_cancel_left₀ _ hgamma]

/-- For `p ≤ q` and `NonResonantLower b`, the generalized hypergeometric series `ₚF_q(a; b; z)`
is summable for every `z : ℂ`. -/
theorem summable_generalizedCoeff_of_le {p q : ℕ} (hpq : p ≤ q) (a : Fin p → ℂ)
    {b : Fin q → ℂ} (hb : Hypergeometric.NonResonantLower b) (z : ℂ) :
    Summable (fun n : ℕ ↦ Hypergeometric.generalizedCoeff a b z n) := by
  have hca : (Multiset.ofList (List.ofFn a)).card = p := by simp
  have hcb : (Multiset.ofList (List.ofFn b)).card = q := by simp
  have hrad : (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius = ⊤ :=
    Complex.radius_regularizedHGFunSeries_eq_top (by rw [hca, hcb]; exact hpq)
  have hmem : z ∈ Metric.eball (0 : ℂ) (Complex.regularizedHGFunSeries
      (Multiset.ofList (List.ofFn a)) (Multiset.ofList (List.ofFn b))).radius := by
    rw [hrad, Metric.mem_eball]
    exact edist_lt_top z 0
  refine (((Complex.regularizedHGFunSeries _ _).summable hmem).mul_left
    (∏ j : Fin q, Complex.Gamma (b j))).congr fun m ↦ ?_
  rw [← Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff a b z m hb]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  ring

/-- Coercion from `ℝ` to `ℂ` commutes with `Hypergeometric.generalizedCoeff`. -/
theorem ofReal_generalizedCoeff {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) (k : ℕ) :
    ((Hypergeometric.generalizedCoeff a b z k : ℝ) : ℂ) =
      Hypergeometric.generalizedCoeff (Complex.ofReal ∘ a) (Complex.ofReal ∘ b) (z : ℂ) k := by
  have hcoe : (Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
  simpa only [← hcoe] using Hypergeometric.map_generalizedCoeff Complex.ofRealHom a b z k

/-- Coercion from `ℝ` to `ℂ` commutes with `Hypergeometric.generalized`. -/
theorem ofReal_generalized {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) :
    ((Hypergeometric.generalized a b z : ℝ) : ℂ) =
      Hypergeometric.generalized (Complex.ofReal ∘ a) (Complex.ofReal ∘ b) (z : ℂ) := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ ofReal_generalizedCoeff a b z k

/-- Over `ℝ`, when `p ≤ q + 1`, `|z| < 1`, and `NonResonantLower (Complex.ofReal ∘ b)`,
`Hypergeometric.generalizedCoeff a b z` is summable. -/
theorem summable_generalizedCoeff_real_of_abs_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) {b : Fin q → ℝ}
    (hb : Hypergeometric.NonResonantLower (Complex.ofReal ∘ b))
    {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ Hypergeometric.generalizedCoeff a b z n) := by
  rw [← Complex.summable_ofReal]
  have hz' : ‖(z : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hz
  exact (Hypergeometric.summable_generalizedCoeff_of_norm_lt_one hpq (Complex.ofReal ∘ a) hb
    hz').congr fun n ↦ (ofReal_generalizedCoeff a b z n).symm

/-- Over `ℝ`, `HasSum` representation of `Hypergeometric.generalized a b z` on `|z| < 1` for
`p ≤ q + 1`. -/
theorem hasSum_generalized_real_of_abs_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) {b : Fin q → ℝ}
    (hb : Hypergeometric.NonResonantLower (Complex.ofReal ∘ b))
    {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ Hypergeometric.generalizedCoeff a b 1 n * z ^ n)
      (Hypergeometric.generalized a b z) := by
  rw [Hypergeometric.generalized_def]
  exact (summable_generalizedCoeff_real_of_abs_lt_one hpq a hb hz).hasSum.congr_fun fun n ↦
    (Hypergeometric.generalizedCoeff_eq_mul_pow a b z n).symm

end SectionOne

/-! ### 2. Pochhammer and Factorial Duplication Formulas -/

section Duplication

/-- Duplication formula for even-index rising Pochhammer symbols:
`(a)_{2n} = 2^{2n} (a/2)_n (a/2 + 1/2)_n`. -/
theorem ascPochhammer_two_mul {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    (ascPochhammer K (2 * n)).eval a =
      (2 : K) ^ (2 * n) * (ascPochhammer K n).eval (a / 2) *
        (ascPochhammer K n).eval (a / 2 + 1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h1 : a + ((2 * n : ℕ) : K) = 2 * (a / 2 + (n : K)) := by push_cast; field_simp
    have h2 : a + ((2 * n + 1 : ℕ) : K) = 2 * (a / 2 + 1 / 2 + (n : K)) := by
      push_cast; field_simp; ring
    rw [h1, h2, pow_add, pow_add]
    ring

/-- Duplication formula for odd-index rising Pochhammer symbols:
`(a)_{2n+1} = a * 2^{2n} (a/2 + 1/2)_n (a/2 + 1)_n`. -/
theorem ascPochhammer_two_mul_add_one {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    (ascPochhammer K (2 * n + 1)).eval a =
      a * (2 : K) ^ (2 * n) * (ascPochhammer K n).eval (a / 2 + 1 / 2) *
        (ascPochhammer K n).eval (a / 2 + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
    ascPochhammer_two_mul]
  have h1 : (a + 1) / 2 = a / 2 + 1 / 2 := by ring
  have h2 : a / 2 + 1 / 2 + 1 / 2 = a / 2 + 1 := by field_simp; ring
  rw [h1, h2]
  ring

/-- Duplication formula for even factorials: `(2n)! = 2^{2n} n! (1/2)_n`. -/
theorem factorial_two_mul_eq_ascPochhammer {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((2 * n).factorial : K) =
      (2 : K) ^ (2 * n) * (n.factorial : K) * (ascPochhammer K n).eval (1 / 2 : K) := by
  rw [← ascPochhammer_eval_one K (2 * n), ascPochhammer_two_mul 1 n]
  have hhalf : (1 : K) / 2 + 1 / 2 = 1 := by field_simp; norm_num
  rw [hhalf, ascPochhammer_eval_one]
  ring

/-- Duplication formula for odd factorials: `(2n + 1)! = 2^{2n} n! (3/2)_n`. -/
theorem factorial_two_mul_add_one_eq_ascPochhammer {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((2 * n + 1).factorial : K) =
      (2 : K) ^ (2 * n) * (n.factorial : K) * (ascPochhammer K n).eval (3 / 2 : K) := by
  rw [← ascPochhammer_eval_one K (2 * n + 1), ascPochhammer_two_mul_add_one 1 n]
  have h1 : (1 : K) / 2 + 1 / 2 = 1 := by field_simp; norm_num
  have h2 : (1 : K) / 2 + 1 = (3 / 2 : K) := by field_simp; norm_num
  rw [h1, h2, ascPochhammer_eval_one]
  ring

end Duplication

/-! ### 3. Interleaved Parameter Doubling and Even–Odd Series Split -/

section EvenOddSplit

private def finDoubleEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

/-- Interleaved even-part parameter doubling `v_i ↦ (v_i / 2, v_i / 2 + 1 / 2)`. -/
@[expose] def evenDoubleParam {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) : Fin (2 * m) → K :=
  fun k ↦ if k.val % 2 = 0 then v ⟨k.val / 2, by omega⟩ / 2
    else v ⟨k.val / 2, by omega⟩ / 2 + 1 / 2

/-- Definitional expansion of `evenDoubleParam`. -/
theorem evenDoubleParam_def {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    evenDoubleParam v = fun k ↦ if k.val % 2 = 0 then v ⟨k.val / 2, by omega⟩ / 2
      else v ⟨k.val / 2, by omega⟩ / 2 + 1 / 2 := rfl

/-- Interleaved odd-part parameter doubling `v_i ↦ (v_i / 2 + 1 / 2, v_i / 2 + 1)`. -/
@[expose] def oddDoubleParam {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) : Fin (2 * m) → K :=
  fun k ↦ if k.val % 2 = 0 then v ⟨k.val / 2, by omega⟩ / 2 + 1 / 2
    else v ⟨k.val / 2, by omega⟩ / 2 + 1

/-- Definitional expansion of `oddDoubleParam`. -/
theorem oddDoubleParam_def {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) :
    oddDoubleParam v = fun k ↦ if k.val % 2 = 0 then v ⟨k.val / 2, by omega⟩ / 2 + 1 / 2
      else v ⟨k.val / 2, by omega⟩ / 2 + 1 := rfl

/-- Product of `n`-th Pochhammer symbols over `evenDoubleParam v`. -/
theorem prod_ascPochhammer_evenDoubleParam {K : Type*} [Field K] {m : ℕ}
    (v : Fin m → K) (n : ℕ) :
    ∏ k : Fin (2 * m), (ascPochhammer K n).eval (evenDoubleParam v k) =
      (∏ i : Fin m, (ascPochhammer K n).eval (v i / 2)) *
        (∏ i : Fin m, (ascPochhammer K n).eval (v i / 2 + 1 / 2)) := by
  rw [← Equiv.prod_comp (finDoubleEquiv m), Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two]
  rw [prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ ?_) (prod_congr rfl fun i _ ↦ ?_)
  · rw [evenDoubleParam_def]
    dsimp [finDoubleEquiv]
    split_ifs with h
    · refine congrArg (fun k ↦ (ascPochhammer K n).eval (v k / 2)) (Fin.ext ?_)
      dsimp; omega
    · exfalso; change (2 * i.val + (0 : Fin 2).val) % 2 ≠ 0 at h; omega
  · rw [evenDoubleParam_def]
    dsimp [finDoubleEquiv]
    split_ifs with h
    · exfalso; change (2 * i.val + (1 : Fin 2).val) % 2 = 0 at h; omega
    · refine congrArg (fun k ↦ (ascPochhammer K n).eval (v k / 2 + 1 / 2)) (Fin.ext ?_)
      dsimp; omega

/-- Product of `n`-th Pochhammer symbols over `oddDoubleParam v`. -/
theorem prod_ascPochhammer_oddDoubleParam {K : Type*} [Field K] {m : ℕ}
    (v : Fin m → K) (n : ℕ) :
    ∏ k : Fin (2 * m), (ascPochhammer K n).eval (oddDoubleParam v k) =
      (∏ i : Fin m, (ascPochhammer K n).eval (v i / 2 + 1 / 2)) *
        (∏ i : Fin m, (ascPochhammer K n).eval (v i / 2 + 1)) := by
  rw [← Equiv.prod_comp (finDoubleEquiv m), Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two]
  rw [prod_mul_distrib]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ ?_) (prod_congr rfl fun i _ ↦ ?_)
  · rw [oddDoubleParam_def]
    dsimp [finDoubleEquiv]
    split_ifs with h
    · refine congrArg (fun k ↦ (ascPochhammer K n).eval (v k / 2 + 1 / 2)) (Fin.ext ?_)
      dsimp; omega
    · exfalso; change (2 * i.val + (0 : Fin 2).val) % 2 ≠ 0 at h; omega
  · rw [oddDoubleParam_def]
    dsimp [finDoubleEquiv]
    split_ifs with h
    · exfalso; change (2 * i.val + (1 : Fin 2).val) % 2 = 0 at h; omega
    · refine congrArg (fun k ↦ (ascPochhammer K n).eval (v k / 2 + 1)) (Fin.ext ?_)
      dsimp; omega

/-- Product duplication formula for `∏ i, (v i)_{2n}` via `evenDoubleParam v`. -/
theorem prod_ascPochhammer_two_mul {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (v : Fin m → K) (n : ℕ) :
    ∏ i : Fin m, (ascPochhammer K (2 * n)).eval (v i) =
      (2 : K) ^ (2 * m * n) *
        ∏ k : Fin (2 * m), (ascPochhammer K n).eval (evenDoubleParam v k) := by
  simp_rw [ascPochhammer_two_mul, prod_mul_distrib, prod_const, card_fin]
  rw [prod_ascPochhammer_evenDoubleParam, ← pow_mul]
  have hpow : 2 * n * m = 2 * m * n := by ring
  rw [hpow]
  ring

/-- Product duplication formula for `∏ i, (v i)_{2n+1}` via `oddDoubleParam v`. -/
theorem prod_ascPochhammer_two_mul_add_one {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (v : Fin m → K) (n : ℕ) :
    ∏ i : Fin m, (ascPochhammer K (2 * n + 1)).eval (v i) =
      (∏ i : Fin m, v i) * (2 : K) ^ (2 * m * n) *
        ∏ k : Fin (2 * m), (ascPochhammer K n).eval (oddDoubleParam v k) := by
  simp_rw [ascPochhammer_two_mul_add_one, prod_mul_distrib, prod_const, card_fin]
  rw [prod_ascPochhammer_oddDoubleParam, ← pow_mul]
  have hpow : 2 * n * m = 2 * m * n := by ring
  rw [hpow]
  ring

/-- `Hypergeometric.NonResonantLower` is preserved under prepending a non-pole parameter `c`. -/
theorem nonResonantLower_cons {m : ℕ} {c : ℂ} {b : Fin m → ℂ}
    (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0) (hb : Hypergeometric.NonResonantLower b) :
    Hypergeometric.NonResonantLower (Fin.cons c b) := by
  intro j n
  refine Fin.cases ?_ ?_ j
  · simpa using hc n
  · intro k
    simpa using hb k n

/-- `Hypergeometric.NonResonantLower` is preserved by `evenDoubleParam`. -/
theorem nonResonantLower_evenDoubleParam {m : ℕ} {b : Fin m → ℂ}
    (hb : Hypergeometric.NonResonantLower b) :
    Hypergeometric.NonResonantLower (evenDoubleParam b) := by
  intro k n hk
  rw [evenDoubleParam_def] at hk
  dsimp only at hk
  split_ifs at hk with hmod
  · apply hb ⟨k.val / 2, by omega⟩ (2 * n)
    push_cast
    linear_combination 2 * hk
  · apply hb ⟨k.val / 2, by omega⟩ (2 * n + 1)
    push_cast
    linear_combination 2 * hk

/-- `Hypergeometric.NonResonantLower` is preserved by `oddDoubleParam`. -/
theorem nonResonantLower_oddDoubleParam {m : ℕ} {b : Fin m → ℂ}
    (hb : Hypergeometric.NonResonantLower b) :
    Hypergeometric.NonResonantLower (oddDoubleParam b) := by
  intro k n hk
  rw [oddDoubleParam_def] at hk
  dsimp only at hk
  split_ifs at hk with hmod
  · apply hb ⟨k.val / 2, by omega⟩ (2 * n + 1)
    push_cast
    linear_combination 2 * hk
  · apply hb ⟨k.val / 2, by omega⟩ (2 * n + 2)
    push_cast
    linear_combination 2 * hk

/-- Explicit evaluation of `evenDoubleParam` on a length-`2` parameter tuple. -/
theorem evenDoubleParam_two {K : Type*} [Field K] (v₀ v₁ : K) :
    evenDoubleParam ![v₀, v₁] = ![v₀ / 2, v₀ / 2 + 1 / 2, v₁ / 2, v₁ / 2 + 1 / 2] := by
  funext k
  fin_cases k <;> simp [evenDoubleParam_def]

/-- Explicit evaluation of `evenDoubleParam` on a length-`3` parameter tuple. -/
theorem evenDoubleParam_three {K : Type*} [Field K] (v₀ v₁ v₂ : K) :
    evenDoubleParam ![v₀, v₁, v₂] =
      ![v₀ / 2, v₀ / 2 + 1 / 2, v₁ / 2, v₁ / 2 + 1 / 2, v₂ / 2, v₂ / 2 + 1 / 2] := by
  funext k
  fin_cases k <;> simp [evenDoubleParam_def]

/-- Explicit evaluation of `oddDoubleParam` on a length-`2` parameter tuple. -/
theorem oddDoubleParam_two {K : Type*} [Field K] (v₀ v₁ : K) :
    oddDoubleParam ![v₀, v₁] = ![v₀ / 2 + 1 / 2, v₀ / 2 + 1, v₁ / 2 + 1 / 2, v₁ / 2 + 1] := by
  funext k
  fin_cases k <;> simp [oddDoubleParam_def]

/-- Explicit evaluation of `oddDoubleParam` on a length-`3` parameter tuple. -/
theorem oddDoubleParam_three {K : Type*} [Field K] (v₀ v₁ v₂ : K) :
    oddDoubleParam ![v₀, v₁, v₂] =
      ![v₀ / 2 + 1 / 2, v₀ / 2 + 1, v₁ / 2 + 1 / 2, v₁ / 2 + 1,
        v₂ / 2 + 1 / 2, v₂ / 2 + 1] := by
  funext k
  fin_cases k <;> simp [oddDoubleParam_def]

/-- Coercion from `ℝ` to `ℂ` commutes with `evenDoubleParam`. -/
theorem ofReal_comp_evenDoubleParam {m : ℕ} (v : Fin m → ℝ) :
    Complex.ofReal ∘ evenDoubleParam v = evenDoubleParam (Complex.ofReal ∘ v) := by
  funext k
  simp only [Function.comp_apply, evenDoubleParam_def]
  split_ifs <;> push_cast <;> rfl

/-- Coercion from `ℝ` to `ℂ` commutes with `oddDoubleParam`. -/
theorem ofReal_comp_oddDoubleParam {m : ℕ} (v : Fin m → ℝ) :
    Complex.ofReal ∘ oddDoubleParam v = oddDoubleParam (Complex.ofReal ∘ v) := by
  funext k
  simp only [Function.comp_apply, oddDoubleParam_def]
  split_ifs <;> push_cast <;> rfl

/-- Term-level cancellation of odd-index terms in `ₚF_q(a; b; z) + ₚF_q(a; b; -z)`. -/
theorem generalizedCoeff_odd_add_neg_eq_zero {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (n : ℕ) :
    Hypergeometric.generalizedCoeff a b z (2 * n + 1) +
        Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1) = 0 := by
  have hneg : (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]; ring
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, hneg,
    mul_neg, neg_div, add_neg_cancel]

/-- Term-level cancellation of even-index terms in `ₚF_q(a; b; z) - ₚF_q(a; b; -z)`. -/
theorem generalizedCoeff_even_sub_neg_eq_zero {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (n : ℕ) :
    Hypergeometric.generalizedCoeff a b z (2 * n) -
        Hypergeometric.generalizedCoeff a b (-z) (2 * n) = 0 := by
  have hneg : (-z) ^ (2 * n) = z ^ (2 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, hneg, sub_self]

/-- Even-index term identity for `{}_{q+1}F_q(a; b; z) + {}_{q+1}F_q(a; b; -z)`. -/
theorem generalizedCoeff_even_add_neg {K : Type*} [Field K] [CharZero K] {q : ℕ}
    (a : Fin (q + 1) → K) (b : Fin q → K) (z : K) (n : ℕ) :
    Hypergeometric.generalizedCoeff a b z (2 * n) +
        Hypergeometric.generalizedCoeff a b (-z) (2 * n) =
      2 * Hypergeometric.generalizedCoeff (evenDoubleParam a)
        (Fin.cons (1 / 2 : K) (evenDoubleParam b)) (z ^ 2) n := by
  have hneg : (-z) ^ (2 * n) = z ^ (2 * n) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hsum : Hypergeometric.generalizedCoeff a b z (2 * n) +
      Hypergeometric.generalizedCoeff a b (-z) (2 * n) =
      2 * Hypergeometric.generalizedCoeff a b z (2 * n) := by
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, hneg, ← two_mul]
  rw [hsum, Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    prod_ascPochhammer_two_mul a n, prod_ascPochhammer_two_mul b n,
    factorial_two_mul_eq_ascPochhammer n]
  have hcons : ∏ j : Fin (2 * q + 1), (ascPochhammer K n).eval
      (Fin.cons (1 / 2 : K) (evenDoubleParam b) j) =
      (ascPochhammer K n).eval (1 / 2 : K) *
        ∏ k : Fin (2 * q), (ascPochhammer K n).eval (evenDoubleParam b k) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hpow_split : (2 : K) ^ (2 * (q + 1) * n) =
      (2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n) := by
    rw [← pow_add]; congr 1; ring
  have hpow_z : z ^ (2 * n) = (z ^ 2) ^ n := by rw [pow_mul]
  rw [hcons, hpow_split, hpow_z]
  have hC : (2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
  have hnum : ((2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n) *
      ∏ k : Fin (2 * (q + 1)), (ascPochhammer K n).eval (evenDoubleParam a k)) * (z ^ 2) ^ n =
      ((2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n)) *
        ((∏ k : Fin (2 * (q + 1)), (ascPochhammer K n).eval (evenDoubleParam a k)) *
          (z ^ 2) ^ n) := by ring
  have hden : ((2 : K) ^ (2 * n) * (n.factorial : K) * (ascPochhammer K n).eval (1 / 2 : K)) *
      ((2 : K) ^ (2 * q * n) *
        ∏ k : Fin (2 * q), (ascPochhammer K n).eval (evenDoubleParam b k)) =
      ((2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n)) *
        ((n.factorial : K) * ((ascPochhammer K n).eval (1 / 2 : K) *
          ∏ k : Fin (2 * q), (ascPochhammer K n).eval (evenDoubleParam b k))) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hC]

/-- Odd-index term identity for `{}_{q+1}F_q(a; b; z) - {}_{q+1}F_q(a; b; -z)`. -/
theorem generalizedCoeff_odd_sub_neg {K : Type*} [Field K] [CharZero K] {q : ℕ}
    (a : Fin (q + 1) → K) (b : Fin q → K) (z : K) (n : ℕ) :
    Hypergeometric.generalizedCoeff a b z (2 * n + 1) -
        Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1) =
      2 * z * ((∏ i : Fin (q + 1), a i) / ∏ j : Fin q, b j) *
        Hypergeometric.generalizedCoeff (oddDoubleParam a)
          (Fin.cons (3 / 2 : K) (oddDoubleParam b)) (z ^ 2) n := by
  have hneg : (-z) ^ (2 * n + 1) = -(z ^ (2 * n + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]; ring
  have hsub : Hypergeometric.generalizedCoeff a b z (2 * n + 1) -
      Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1) =
      2 * Hypergeometric.generalizedCoeff a b z (2 * n + 1) := by
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, hneg,
      mul_neg, neg_div, sub_neg_eq_add, ← two_mul]
  rw [hsub, Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    prod_ascPochhammer_two_mul_add_one a n, prod_ascPochhammer_two_mul_add_one b n,
    factorial_two_mul_add_one_eq_ascPochhammer n]
  have hcons : ∏ j : Fin (2 * q + 1), (ascPochhammer K n).eval
      (Fin.cons (3 / 2 : K) (oddDoubleParam b) j) =
      (ascPochhammer K n).eval (3 / 2 : K) *
        ∏ k : Fin (2 * q), (ascPochhammer K n).eval (oddDoubleParam b k) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hpow_split : (2 : K) ^ (2 * (q + 1) * n) =
      (2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n) := by
    rw [← pow_add]; congr 1; ring
  have hpow_z : z ^ (2 * n + 1) = z * (z ^ 2) ^ n := by rw [pow_succ', pow_mul]
  rw [hcons, hpow_split, hpow_z]
  set A : K := ∏ i : Fin (q + 1), a i
  set B : K := ∏ j : Fin q, b j
  set P : K := ∏ k : Fin (2 * (q + 1)), (ascPochhammer K n).eval (oddDoubleParam a k)
  set Q : K := (ascPochhammer K n).eval (3 / 2 : K) *
    ∏ k : Fin (2 * q), (ascPochhammer K n).eval (oddDoubleParam b k)
  set C : K := (2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n)
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
  have hnum : (A * ((2 : K) ^ (2 * n) * (2 : K) ^ (2 * q * n)) * P) * (z * (z ^ 2) ^ n) =
      C * (z * (A * (P * (z ^ 2) ^ n))) := by dsimp [C]; ring
  have hden : ((2 : K) ^ (2 * n) * (n.factorial : K) * (ascPochhammer K n).eval (3 / 2 : K)) *
      (B * (2 : K) ^ (2 * q * n) *
        ∏ k : Fin (2 * q), (ascPochhammer K n).eval (oddDoubleParam b k)) =
      C * (B * ((n.factorial : K) * Q)) := by dsimp [C, Q]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hC, mul_div_assoc', ← div_mul_div_comm]
  ring

/-- Even-part decomposition over `ℂ` for `{}_{q+1}F_q` on `‖z‖ < 1`:
`{}_{q+1}F_q(a; b; z) + {}_{q+1}F_q(a; b; -z)` as `2 * {}_{2q+2}F_{2q+1}`. -/
theorem generalized_add_neg_eq {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : Hypergeometric.NonResonantLower b) {z : ℂ} (hz : ‖z‖ < 1) :
    Hypergeometric.generalized a b z + Hypergeometric.generalized a b (-z) =
      2 * Hypergeometric.generalized (evenDoubleParam a)
        (Fin.cons (1 / 2 : ℂ) (evenDoubleParam b)) (z ^ 2) := by
  have hf : Summable (fun n : ℕ ↦ Hypergeometric.generalizedCoeff a b z n) :=
    Hypergeometric.summable_generalizedCoeff_of_norm_lt_one (le_refl _) a hb hz
  have hg : Summable (fun n : ℕ ↦ Hypergeometric.generalizedCoeff a b (-z) n) :=
    Hypergeometric.summable_generalizedCoeff_of_norm_lt_one (le_refl _) a hb (by simpa using hz)
  have hsum : Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff a b z n + Hypergeometric.generalizedCoeff a b (-z) n) :=
    hf.add hg
  have heven : Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff a b z (2 * n) +
        Hypergeometric.generalizedCoeff a b (-z) (2 * n)) :=
    hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hodd : Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff a b z (2 * n + 1) +
        Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1)) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z n +
      Hypergeometric.generalizedCoeff a b (-z) n)) =
      (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n) +
        Hypergeometric.generalizedCoeff a b (-z) (2 * n))) +
      (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n + 1) +
        Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1))) :=
    (tsum_even_add_odd (f := fun n ↦ Hypergeometric.generalizedCoeff a b z n +
      Hypergeometric.generalizedCoeff a b (-z) n) heven hodd).symm
  have hodd0 : (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n + 1) +
      Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1))) = 0 := by
    rw [tsum_congr fun n ↦ generalizedCoeff_odd_add_neg_eq_zero a b z n, tsum_zero]
  have heven_eq : (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n) +
      Hypergeometric.generalizedCoeff a b (-z) (2 * n))) =
      ∑' n : ℕ, 2 * Hypergeometric.generalizedCoeff (evenDoubleParam a)
        (Fin.cons (1 / 2 : ℂ) (evenDoubleParam b)) (z ^ 2) n :=
    tsum_congr fun n ↦ generalizedCoeff_even_add_neg a b z n
  calc Hypergeometric.generalized a b z + Hypergeometric.generalized a b (-z)
      = ∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z n +
          Hypergeometric.generalizedCoeff a b (-z) n) := (hf.tsum_add hg).symm
    _ = (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n) +
          Hypergeometric.generalizedCoeff a b (-z) (2 * n))) +
        (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n + 1) +
          Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1))) := hsplit
    _ = (∑' n : ℕ, 2 * Hypergeometric.generalizedCoeff (evenDoubleParam a)
          (Fin.cons (1 / 2 : ℂ) (evenDoubleParam b)) (z ^ 2) n) + 0 := by rw [heven_eq, hodd0]
    _ = 2 * Hypergeometric.generalized (evenDoubleParam a)
          (Fin.cons (1 / 2 : ℂ) (evenDoubleParam b)) (z ^ 2) := by
        rw [add_zero, Hypergeometric.generalized_def]
        exact tsum_mul_left (a := (2 : ℂ)) (f := fun n ↦ Hypergeometric.generalizedCoeff
          (evenDoubleParam a) (Fin.cons (1 / 2 : ℂ) (evenDoubleParam b)) (z ^ 2) n)

/-- Odd-part decomposition over `ℂ` for `{}_{q+1}F_q` on `‖z‖ < 1`:
`{}_{q+1}F_q(a; b; z) - {}_{q+1}F_q(a; b; -z)` as a scaled `{}_{2q+2}F_{2q+1}`. -/
theorem generalized_sub_neg_eq {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : Hypergeometric.NonResonantLower b) {z : ℂ} (hz : ‖z‖ < 1) :
    Hypergeometric.generalized a b z - Hypergeometric.generalized a b (-z) =
      2 * z * ((∏ i : Fin (q + 1), a i) / ∏ j : Fin q, b j) *
        Hypergeometric.generalized (oddDoubleParam a)
          (Fin.cons (3 / 2 : ℂ) (oddDoubleParam b)) (z ^ 2) := by
  have hf : Summable (fun n : ℕ ↦ Hypergeometric.generalizedCoeff a b z n) :=
    Hypergeometric.summable_generalizedCoeff_of_norm_lt_one (le_refl _) a hb hz
  have hg : Summable (fun n : ℕ ↦ Hypergeometric.generalizedCoeff a b (-z) n) :=
    Hypergeometric.summable_generalizedCoeff_of_norm_lt_one (le_refl _) a hb (by simpa using hz)
  have hsum : Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff a b z n - Hypergeometric.generalizedCoeff a b (-z) n) :=
    hf.sub hg
  have heven : Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff a b z (2 * n) -
        Hypergeometric.generalizedCoeff a b (-z) (2 * n)) :=
    hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hodd : Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff a b z (2 * n + 1) -
        Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1)) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hsplit : (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z n -
      Hypergeometric.generalizedCoeff a b (-z) n)) =
      (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n) -
        Hypergeometric.generalizedCoeff a b (-z) (2 * n))) +
      (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n + 1) -
        Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1))) :=
    (tsum_even_add_odd (f := fun n ↦ Hypergeometric.generalizedCoeff a b z n -
      Hypergeometric.generalizedCoeff a b (-z) n) heven hodd).symm
  have heven0 : (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n) -
      Hypergeometric.generalizedCoeff a b (-z) (2 * n))) = 0 := by
    rw [tsum_congr fun n ↦ generalizedCoeff_even_sub_neg_eq_zero a b z n, tsum_zero]
  let c : ℂ := 2 * z * ((∏ i : Fin (q + 1), a i) / ∏ j : Fin q, b j)
  have hodd_eq : (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n + 1) -
      Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1))) =
      ∑' n : ℕ, c * Hypergeometric.generalizedCoeff (oddDoubleParam a)
        (Fin.cons (3 / 2 : ℂ) (oddDoubleParam b)) (z ^ 2) n :=
    tsum_congr fun n ↦ generalizedCoeff_odd_sub_neg a b z n
  calc Hypergeometric.generalized a b z - Hypergeometric.generalized a b (-z)
      = ∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z n -
          Hypergeometric.generalizedCoeff a b (-z) n) := (hf.tsum_sub hg).symm
    _ = (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n) -
          Hypergeometric.generalizedCoeff a b (-z) (2 * n))) +
        (∑' n : ℕ, (Hypergeometric.generalizedCoeff a b z (2 * n + 1) -
          Hypergeometric.generalizedCoeff a b (-z) (2 * n + 1))) := hsplit
    _ = 0 + ∑' n : ℕ, c * Hypergeometric.generalizedCoeff (oddDoubleParam a)
          (Fin.cons (3 / 2 : ℂ) (oddDoubleParam b)) (z ^ 2) n := by rw [heven0, hodd_eq]
    _ = c * Hypergeometric.generalized (oddDoubleParam a)
          (Fin.cons (3 / 2 : ℂ) (oddDoubleParam b)) (z ^ 2) := by
        rw [zero_add, Hypergeometric.generalized_def]
        exact tsum_mul_left (a := c) (f := fun n ↦ Hypergeometric.generalizedCoeff
          (oddDoubleParam a) (Fin.cons (3 / 2 : ℂ) (oddDoubleParam b)) (z ^ 2) n)

/-- Even-part decomposition over `ℝ` for `{}_{q+1}F_q` on `|z| < 1`. -/
theorem generalized_add_neg_real_eq {q : ℕ} (a : Fin (q + 1) → ℝ) {b : Fin q → ℝ}
    (hb : Hypergeometric.NonResonantLower (Complex.ofReal ∘ b))
    {z : ℝ} (hz : |z| < 1) :
    Hypergeometric.generalized a b z + Hypergeometric.generalized a b (-z) =
      2 * Hypergeometric.generalized (evenDoubleParam a)
        (Fin.cons (1 / 2 : ℝ) (evenDoubleParam b)) (z ^ 2) := by
  rw [← Complex.ofReal_inj]
  have hz' : ‖(z : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hz
  have hcons : Complex.ofReal ∘ Fin.cons (1 / 2 : ℝ) (evenDoubleParam b) =
      Fin.cons (1 / 2 : ℂ) (evenDoubleParam (Complex.ofReal ∘ b)) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      simp [← ofReal_comp_evenDoubleParam]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    ofReal_generalized, Complex.ofReal_neg, ofReal_comp_evenDoubleParam, hcons]
  exact generalized_add_neg_eq (Complex.ofReal ∘ a) hb hz'

/-- Odd-part decomposition over `ℝ` for `{}_{q+1}F_q` on `|z| < 1`. -/
theorem generalized_sub_neg_real_eq {q : ℕ} (a : Fin (q + 1) → ℝ) {b : Fin q → ℝ}
    (hb : Hypergeometric.NonResonantLower (Complex.ofReal ∘ b))
    {z : ℝ} (hz : |z| < 1) :
    Hypergeometric.generalized a b z - Hypergeometric.generalized a b (-z) =
      2 * z * ((∏ i : Fin (q + 1), a i) / ∏ j : Fin q, b j) *
        Hypergeometric.generalized (oddDoubleParam a)
          (Fin.cons (3 / 2 : ℝ) (oddDoubleParam b)) (z ^ 2) := by
  rw [← Complex.ofReal_inj]
  have hz' : ‖(z : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hz
  have hcons : Complex.ofReal ∘ Fin.cons (3 / 2 : ℝ) (oddDoubleParam b) =
      Fin.cons (3 / 2 : ℂ) (oddDoubleParam (Complex.ofReal ∘ b)) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      simp [← ofReal_comp_oddDoubleParam]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_prod,
    Complex.ofReal_ofNat, Complex.ofReal_pow, ofReal_generalized, Complex.ofReal_neg,
    ofReal_comp_oddDoubleParam, hcons]
  exact generalized_sub_neg_eq (Complex.ofReal ∘ a) hb hz'

end EvenOddSplit

/-! ### 4. Parameter Cancellation and `q = 2` Specialization -/

section ParameterCancellation

private lemma ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero {K : Type*} [Field K]
    {c : K} (hc : ∀ n : ℕ, c + (n : K) ≠ 0) (k : ℕ) :
    (ascPochhammer K k).eval c ≠ 0 := by
  intro h0
  rw [ascPochhammer_eval_eq_zero_iff] at h0
  rcases h0 with ⟨m, _, hm⟩
  exact hc m (by rw [hm, add_neg_cancel])

/-- Canceling a common leading upper and lower parameter `c` in `Hypergeometric.generalizedCoeff`
when `c ∉ -ℕ`. -/
theorem generalizedCoeff_cons_cancel {K : Type*} [Field K] {p q : ℕ}
    (c : K) (hc : ∀ n : ℕ, c + (n : K) ≠ 0)
    (a : Fin p → K) (b : Fin q → K) (z : K) (k : ℕ) :
    Hypergeometric.generalizedCoeff (Fin.cons c a) (Fin.cons c b) z k =
      Hypergeometric.generalizedCoeff a b z k := by
  have hPc : (ascPochhammer K k).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero hc k
  have ha : ∏ i : Fin (p + 1), (ascPochhammer K k).eval (Fin.cons c a i) =
      (ascPochhammer K k).eval c * ∏ i : Fin p, (ascPochhammer K k).eval (a i) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hb : ∏ j : Fin (q + 1), (ascPochhammer K k).eval (Fin.cons c b j) =
      (ascPochhammer K k).eval c * ∏ j : Fin q, (ascPochhammer K k).eval (b j) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, ha, hb]
  have hnum : ((ascPochhammer K k).eval c * ∏ i : Fin p, (ascPochhammer K k).eval (a i)) *
      z ^ k =
      (ascPochhammer K k).eval c *
        ((∏ i : Fin p, (ascPochhammer K k).eval (a i)) * z ^ k) := by ring
  have hden : (k.factorial : K) *
      ((ascPochhammer K k).eval c * ∏ j : Fin q, (ascPochhammer K k).eval (b j)) =
      (ascPochhammer K k).eval c *
        ((k.factorial : K) * ∏ j : Fin q, (ascPochhammer K k).eval (b j)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hPc]

/-- `Hypergeometric.generalized` is invariant under permuting upper parameters. -/
theorem generalized_comp_perm_upper {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (σ : Equiv.Perm (Fin p)) :
    Hypergeometric.generalized (a ∘ σ) b z = Hypergeometric.generalized a b z := by
  simp_rw [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_comp_perm_upper]

/-- `Hypergeometric.generalized` is invariant under permuting lower parameters. -/
theorem generalized_comp_perm_lower {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) (z : K) (τ : Equiv.Perm (Fin q)) :
    Hypergeometric.generalized a (b ∘ τ) z = Hypergeometric.generalized a b z := by
  simp_rw [Hypergeometric.generalized_def, Hypergeometric.generalizedCoeff_comp_perm_lower]

/-- Canceling a common leading upper and lower parameter `c` in `Hypergeometric.generalized`
when `c ∉ -ℕ`. -/
theorem generalized_cons_cancel {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (c : K) (hc : ∀ n : ℕ, c + (n : K) ≠ 0)
    (a : Fin p → K) (b : Fin q → K) (z : K) :
    Hypergeometric.generalized (Fin.cons c a) (Fin.cons c b) z =
      Hypergeometric.generalized a b z := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  exact tsum_congr fun k ↦ generalizedCoeff_cons_cancel c hc a b z k

/-- Canceling a common upper and lower parameter `c` after permuting parameters to the head. -/
theorem generalized_cancel_of_perm {K : Type*} [Field K] [TopologicalSpace K] {p q : ℕ}
    (c : K) (hc : ∀ n : ℕ, c + (n : K) ≠ 0)
    (a' : Fin (p + 1) → K) (b' : Fin (q + 1) → K)
    (a : Fin p → K) (b : Fin q → K)
    (σ : Equiv.Perm (Fin (p + 1))) (τ : Equiv.Perm (Fin (q + 1)))
    (ha : a' ∘ σ = Fin.cons c a) (hb : b' ∘ τ = Fin.cons c b) (z : K) :
    Hypergeometric.generalized a' b' z = Hypergeometric.generalized a b z := by
  rw [← generalized_comp_perm_upper a' b' z σ, ha,
    ← generalized_comp_perm_lower (Fin.cons c a) b' z τ, hb]
  exact generalized_cons_cancel c hc a b z

private lemma nonResonantLower_three_half :
    Hypergeometric.NonResonantLower (Complex.ofReal ∘ (![3 / 2, 3 / 2] : Fin 2 → ℝ)) := by
  intro j m h0
  have hre := congrArg Complex.re h0
  simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.zero_re] at hre
  have hv : (![(3 / 2 : ℝ), 3 / 2] : Fin 2 → ℝ) j = 3 / 2 := by fin_cases j <;> rfl
  rw [hv] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma real_pos_add_nat_ne_zero {c : ℝ} (hc : 0 < c) (n : ℕ) : c + (n : ℝ) ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Even-part `q = 2` hypergeometric reduction over `ℝ`:
`₃F₂(1/2, 1/2, 1/2; 3/2, 3/2; z) + ₃F₂(1/2, 1/2, 1/2; 3/2, 3/2; -z)` equals
`2 * ₄F₃(1/4, 1/4, 1/4, 3/4; 1/2, 5/4, 5/4; z^2)` for `|z| < 1`. -/
theorem threeF2_half_add_neg_eq_fourF3 (z : ℝ) (hz : |z| < 1) :
    Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] z +
        Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-z) =
      2 * Hypergeometric.generalized ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4]
        (z ^ 2) := by
  rw [generalized_add_neg_real_eq ![1 / 2, 1 / 2, 1 / 2] nonResonantLower_three_half hz]
  congr 1
  have hu : evenDoubleParam (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) =
      ![1 / 4, 3 / 4, 1 / 4, 3 / 4, 1 / 4, 3 / 4] := by
    rw [evenDoubleParam_three]
    funext i
    fin_cases i <;> norm_num
  have hl : Fin.cons (1 / 2 : ℝ) (evenDoubleParam (![3 / 2, 3 / 2] : Fin 2 → ℝ)) =
      ![1 / 2, 3 / 4, 5 / 4, 3 / 4, 5 / 4] := by
    rw [evenDoubleParam_two]
    funext j
    fin_cases j <;> norm_num
  rw [hu, hl]
  have hc : ∀ n : ℕ, (3 / 4 : ℝ) + (n : ℝ) ≠ 0 := real_pos_add_nat_ne_zero (by norm_num)
  have h1 := generalized_cancel_of_perm (3 / 4 : ℝ) hc
    ![1 / 4, 3 / 4, 1 / 4, 3 / 4, 1 / 4, 3 / 4] ![1 / 2, 3 / 4, 5 / 4, 3 / 4, 5 / 4]
    ![1 / 4, 1 / 4, 3 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 3 / 4, 5 / 4]
    (Equiv.swap 0 1) (Equiv.swap 0 1)
    (by funext i; fin_cases i <;> rfl) (by funext j; fin_cases j <;> rfl) (z ^ 2)
  have h2 := generalized_cancel_of_perm (3 / 4 : ℝ) hc
    ![1 / 4, 1 / 4, 3 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 3 / 4, 5 / 4]
    ![1 / 4, 1 / 4, 1 / 4, 3 / 4] ![1 / 2, 5 / 4, 5 / 4]
    (Equiv.swap 0 2) (Equiv.swap 1 2 * Equiv.swap 0 1)
    (by funext i; fin_cases i <;> rfl) (by funext j; fin_cases j <;> rfl) (z ^ 2)
  exact h1.trans h2

/-- Odd-part `q = 2` hypergeometric reduction over `ℝ`:
`₃F₂(1/2, 1/2, 1/2; 3/2, 3/2; z) - ₃F₂(1/2, 1/2, 1/2; 3/2, 3/2; -z)` equals
`(z / 9) * ₄F₃(3/4, 3/4, 3/4, 5/4; 3/2, 7/4, 7/4; z^2)` for `|z| < 1`. -/
theorem threeF2_half_sub_neg_eq_fourF3 (z : ℝ) (hz : |z| < 1) :
    Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] z -
        Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-z) =
      (z / 9) * Hypergeometric.generalized ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4]
        (z ^ 2) := by
  rw [generalized_sub_neg_real_eq ![1 / 2, 1 / 2, 1 / 2] nonResonantLower_three_half hz]
  have hpref : 2 * z * ((∏ i : Fin 3, (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) i) /
      ∏ j : Fin 2, (![3 / 2, 3 / 2] : Fin 2 → ℝ) j) = z / 9 := by
    rw [Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hpref]
  congr 1
  have hu : oddDoubleParam (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) =
      ![3 / 4, 5 / 4, 3 / 4, 5 / 4, 3 / 4, 5 / 4] := by
    rw [oddDoubleParam_three]
    funext i
    fin_cases i <;> norm_num
  have hl : Fin.cons (3 / 2 : ℝ) (oddDoubleParam (![3 / 2, 3 / 2] : Fin 2 → ℝ)) =
      ![3 / 2, 5 / 4, 7 / 4, 5 / 4, 7 / 4] := by
    rw [oddDoubleParam_two]
    funext j
    fin_cases j <;> norm_num
  rw [hu, hl]
  have hc : ∀ n : ℕ, (5 / 4 : ℝ) + (n : ℝ) ≠ 0 := real_pos_add_nat_ne_zero (by norm_num)
  have h1 := generalized_cancel_of_perm (5 / 4 : ℝ) hc
    ![3 / 4, 5 / 4, 3 / 4, 5 / 4, 3 / 4, 5 / 4] ![3 / 2, 5 / 4, 7 / 4, 5 / 4, 7 / 4]
    ![3 / 4, 3 / 4, 5 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 5 / 4, 7 / 4]
    (Equiv.swap 0 1) (Equiv.swap 0 1)
    (by funext i; fin_cases i <;> rfl) (by funext j; fin_cases j <;> rfl) (z ^ 2)
  have h2 := generalized_cancel_of_perm (5 / 4 : ℝ) hc
    ![3 / 4, 3 / 4, 5 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 5 / 4, 7 / 4]
    ![3 / 4, 3 / 4, 3 / 4, 5 / 4] ![3 / 2, 7 / 4, 7 / 4]
    (Equiv.swap 0 2) (Equiv.swap 1 2 * Equiv.swap 0 1)
    (by funext i; fin_cases i <;> rfl) (by funext j; fin_cases j <;> rfl) (z ^ 2)
  exact h1.trans h2

end ParameterCancellation

end Papers.arxiv_2303_07664

end
