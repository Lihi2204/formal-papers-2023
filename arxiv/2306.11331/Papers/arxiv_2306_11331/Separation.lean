module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On a
   conjecture of Levesque and Waldschmidt", arXiv:2306.11331, https://arxiv.org/abs/2306.11331v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11331.SimplestCubicUnits
public import Papers.arxiv_2306_11331.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental Units, Injectivity, and Root Separation

Formalization of Proposition 2 (Thomas's fundamental-unit theorem), the signed fundamental-unit
decomposition for $\beta_0, \beta_1, \beta_2$, strict separation of $|\alpha_p|$ and $|\alpha_q|$,
and repaired Lemma 2 with its compiling counterexample for Tobias
Hilgart and Volker Ziegler, *On a conjecture of Levesque and Waldschmidt* (`arXiv:2306.11331`).

## Main declarations

* `Papers.arxiv_2306_11331.prop_tho`: Proposition 2 (Thomas's fundamental unit theorem for
  $\mathbb{Z}[\lambda_0]$).
* `Papers.arxiv_2306_11331.beta_unit_zpow`: signed fundamental-unit representation of
  $\beta_0, \beta_1, \beta_2$ in terms of $\lambda_0, \lambda_2$ for solutions of
  $|F(x, y; n, s, t)| = 1$ with $n \ge 2$.
* `Papers.arxiv_2306_11331.beta_conj_of_beta_zero`: uniqueness of the conjugate
  fundamental-unit exponents for $\beta_1, \beta_2$ determined by $\beta_0$.
* `Papers.arxiv_2306_11331.beta_ne_zero`, `Papers.arxiv_2306_11331.alpha_abs_ne`,
  `Papers.arxiv_2306_11331.alpha_injective`: nonvanishing of $\beta_i$ and strict
  separation of $|\alpha_p|$ and $|\alpha_q|$ for $p \ne q$ when $(s, t) \ne (0, 0)$.
* `Papers.arxiv_2306_11331.lem_alphadiff_of_lt_eps`,
  `Papers.arxiv_2306_11331.lem_alphadiff`,
  `Papers.arxiv_2306_11331.lem_alphadiff_arbitrarily_close`,
  `Papers.arxiv_2306_11331.erratum_lem_alphadiff_counterexample`: repaired Lemma 2 with an
  explicit $n \ge N_0(\varepsilon)$ threshold, arbitrarily-close-to-$\varepsilon$ variant, and
  compiling counterexample at $(\varepsilon, n, s, t) = (1 / 5, 3, 7, 11)$.

## Source correspondence

* Section 3, Proposition 2: `prop_tho`, `beta_unit_zpow`,
  `Papers.arxiv_2306_11331.beta_conj_of_beta_zero`.
* Section 2 (nonvanishing of $\beta_i$ and distinctness of $\alpha_p, \alpha_q$):
  `beta_ne_zero`, `alpha_abs_ne`, `alpha_injective`.
* Section 3, Lemma 2: `lem_alphadiff_of_lt_eps`, `lem_alphadiff`,
  `lem_alphadiff_arbitrarily_close`, `erratum_lem_alphadiff_counterexample`.

## Formalization notes

In Lemma 2, the separation bound requires an explicit threshold
$n \ge N_0(\varepsilon)$ alongside the condition on $\tau$: at
$(\varepsilon, n, s, t) = (1 / 5, 3, 7, 11)$, `MainCondition (1 / 5) 7 11` holds while
$|\alpha_1 / \alpha_0| > 1 / 2$ (`erratum_lem_alphadiff_counterexample`), so the sharpened
statements (`lem_alphadiff_of_lt_eps`, `lem_alphadiff`) include this threshold explicitly.
-/

public section

namespace Papers.arxiv_2306_11331

open PaperLib.NumberField Polynomial

/-- Proposition 2 (`prop: Tho`, Thomas 1979): for `n ≥ 2`, `λ₀` and `λ₂` form a system of
fundamental units for the simplest cubic order `ℤ[λ₀]`. -/
theorem prop_tho {n : ℤ} (hn : 2 ≤ n) (u : (simplestCubicOrder n)ˣ) :
    ∃! p : {ε : ℤ // ε = 1 ∨ ε = -1} × ℤ × ℤ,
      ((u : simplestCubicOrder n) : ℝ) =
        (p.1.1 : ℝ) * root₀ n ^ p.2.1 * root₂ n ^ p.2.2 := by
  obtain ⟨ε, a, b, hε, hu⟩ := exists_simplestCubicOrder_unit_zpow hn u
  refine ⟨⟨⟨ε, hε⟩, a, b⟩, ?_, ?_⟩
  · simpa only [root₀_def, root₂_def] using hu
  · rintro ⟨⟨ε', hε'⟩, a', b'⟩ h'
    have h'' : ((ε' : ℤ) : ℝ) * simplestCubicRoot₀ n ^ a' * simplestCubicRoot₂ n ^ b' =
        ((ε : ℤ) : ℝ) * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b := by
      have h1 : ((u : simplestCubicOrder n) : ℝ) =
          (ε' : ℝ) * simplestCubicRoot₀ n ^ a' * simplestCubicRoot₂ n ^ b' := by
        simpa only [root₀_def, root₂_def] using h'
      exact h1.symm.trans hu
    obtain ⟨rfl, rfl, rfl⟩ := simplestCubicOrder_unit_zpow_inj hn hε' hε h''
    rfl

/-! ### 1. Fundamental Unit Decomposition of `β_i` and Injectivity of `α` -/

private lemma root₀_ne_zero' {n : ℤ} (hn : 2 ≤ n) : root₀ n ≠ 0 :=
  (root₀_pos hn).ne'

private lemma root₁_ne_zero' {n : ℤ} (hn : 2 ≤ n) : root₁ n ≠ 0 :=
  (root₁_neg hn).ne

private lemma root₂_ne_zero' {n : ℤ} (hn : 2 ≤ n) : root₂ n ≠ 0 :=
  ((root₂_lt_neg_one hn).trans (by norm_num)).ne

private lemma coe_units_inv_order {n : ℤ} (u : (simplestCubicOrder n)ˣ) :
    (((u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = (u : ℝ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]

private lemma coe_units_zpow_order {n : ℤ} (u : (simplestCubicOrder n)ˣ) (k : ℤ) :
    (((u ^ k : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) : ℝ) = (u : ℝ) ^ k := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      Subring.coe_pow]
  · rw [zpow_negSucc, zpow_negSucc, coe_units_inv_order, Units.val_pow_eq_pow_val,
      Subring.coe_pow]

private lemma simplestCubicConj₁_units_inv {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) :
    simplestCubicConj₁ hn (u⁻¹ : (simplestCubicOrder n)ˣ) = (simplestCubicConj₁ hn u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

private lemma simplestCubicConj₁_units_zpow {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) (k : ℤ) :
    simplestCubicConj₁ hn (u ^ k : (simplestCubicOrder n)ˣ) = (simplestCubicConj₁ hn u) ^ k := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  · rw [zpow_negSucc, zpow_negSucc, simplestCubicConj₁_units_inv, Units.val_pow_eq_pow_val,
      map_pow]

private lemma simplestCubicConj₂_units_inv {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) :
    simplestCubicConj₂ hn (u⁻¹ : (simplestCubicOrder n)ˣ) = (simplestCubicConj₂ hn u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

private lemma simplestCubicConj₂_units_zpow {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) (k : ℤ) :
    simplestCubicConj₂ hn (u ^ k : (simplestCubicOrder n)ˣ) = (simplestCubicConj₂ hn u) ^ k := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  · rw [zpow_negSucc, zpow_negSucc, simplestCubicConj₂_units_inv, Units.val_pow_eq_pow_val,
      map_pow]

private lemma simplestCubicConj₁_root₁ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₁ hn ⟨simplestCubicRoot₁ n, simplestCubicRoot₁_mem_order hn⟩ =
      simplestCubicRoot₂ n := by
  have hprod := simplestCubicRoot_prod_eq_one hn
  have heq : (⟨simplestCubicRoot₁ n, simplestCubicRoot₁_mem_order hn⟩ : simplestCubicOrder n) =
      (((simplestCubicUnit₀ n hn * simplestCubicUnit₂ n hn)⁻¹ :
        (simplestCubicOrder n)ˣ) : simplestCubicOrder n) := by
    ext
    rw [coe_units_inv_order, Units.val_mul, Subring.coe_mul, coe_simplestCubicUnit₀,
      coe_simplestCubicUnit₂]
    exact eq_inv_of_mul_eq_one_left (by linarith [hprod])
  rw [heq, simplestCubicConj₁_units_inv, Units.val_mul, map_mul]
  have h0' : (simplestCubicUnit₀ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₀ n hn)
  have h2' : (simplestCubicUnit₂ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₂ n hn)
  rw [h0', h2', simplestCubicConj₁_root₀ hn, simplestCubicConj₁_root₂ hn]
  exact inv_eq_of_mul_eq_one_right (by linarith [hprod])

private lemma simplestCubicConj₂_root₁ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₂ hn ⟨simplestCubicRoot₁ n, simplestCubicRoot₁_mem_order hn⟩ =
      simplestCubicRoot₀ n := by
  have hprod := simplestCubicRoot_prod_eq_one hn
  have heq : (⟨simplestCubicRoot₁ n, simplestCubicRoot₁_mem_order hn⟩ : simplestCubicOrder n) =
      (((simplestCubicUnit₀ n hn * simplestCubicUnit₂ n hn)⁻¹ :
        (simplestCubicOrder n)ˣ) : simplestCubicOrder n) := by
    ext
    rw [coe_units_inv_order, Units.val_mul, Subring.coe_mul, coe_simplestCubicUnit₀,
      coe_simplestCubicUnit₂]
    exact eq_inv_of_mul_eq_one_left (by linarith [hprod])
  rw [heq, simplestCubicConj₂_units_inv, Units.val_mul, map_mul]
  have h0' : (simplestCubicUnit₀ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₀ n hn)
  have h2' : (simplestCubicUnit₂ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₂ n hn)
  rw [h0', h2', simplestCubicConj₂_root₀ hn, simplestCubicConj₂_root₂ hn]
  exact inv_eq_of_mul_eq_one_right (by linarith [hprod])

private lemma beta_mem_order {n : ℤ} (hn : 2 ≤ n) (s t x y : ℤ) (i : Fin 3) :
    beta n s t x y i ∈ simplestCubicOrder n := by
  have hz0 : ∀ k : ℤ, simplestCubicRoot₀ n ^ k ∈ simplestCubicOrder n := fun k ↦ by
    have h := ((simplestCubicUnit₀ n hn ^ k : (simplestCubicOrder n)ˣ) : simplestCubicOrder n).2
    rwa [coe_units_zpow_order, coe_simplestCubicUnit₀] at h
  have hz1 : ∀ k : ℤ, simplestCubicRoot₁ n ^ k ∈ simplestCubicOrder n := fun k ↦ by
    have h := ((simplestCubicUnit₁ n hn ^ k : (simplestCubicOrder n)ˣ) : simplestCubicOrder n).2
    rwa [coe_units_zpow_order, coe_simplestCubicUnit₁] at h
  have hz2 : ∀ k : ℤ, simplestCubicRoot₂ n ^ k ∈ simplestCubicOrder n := fun k ↦ by
    have h := ((simplestCubicUnit₂ n hn ^ k : (simplestCubicOrder n)ˣ) : simplestCubicOrder n).2
    rwa [coe_units_zpow_order, coe_simplestCubicUnit₂] at h
  rw [beta_def]
  refine sub_mem (intCast_mem _ x) (mul_mem ?_ (intCast_mem _ y))
  fin_cases i
  · change alpha n s t 0 ∈ simplestCubicOrder n
    rw [alpha_zero, root₀_def, root₁_def]
    exact mul_mem (hz0 s) (hz1 t)
  · change alpha n s t 1 ∈ simplestCubicOrder n
    rw [alpha_one, root₁_def, root₂_def]
    exact mul_mem (hz1 s) (hz2 t)
  · change alpha n s t 2 ∈ simplestCubicOrder n
    rw [alpha_two, root₂_def, root₀_def]
    exact mul_mem (hz2 s) (hz0 t)

/-- Fundamental-unit power decomposition of `β₀, β₁, β₂` for a solution of
`|twistedThueForm n s t x y| = 1` with `n ≥ 2`. -/
theorem beta_unit_zpow {n : ℤ} (hn : 2 ≤ n) {s t x y : ℤ}
    (hF : |twistedThueForm n s t x y| = 1) :
    ∃ (ε : ℤ) (a b : ℤ), (ε = 1 ∨ ε = -1) ∧
      beta n s t x y 0 = (ε : ℝ) * root₀ n ^ a * root₂ n ^ b ∧
      beta n s t x y 1 = (ε : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a) ∧
      beta n s t x y 2 = (ε : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b) := by
  let w₀ : simplestCubicOrder n := ⟨beta n s t x y 0, beta_mem_order hn s t x y 0⟩
  let w₁ : simplestCubicOrder n := ⟨beta n s t x y 1, beta_mem_order hn s t x y 1⟩
  let w₂ : simplestCubicOrder n := ⟨beta n s t x y 2, beta_mem_order hn s t x y 2⟩
  have hprod : beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2 = 1 ∨
      beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2 = -1 := by
    rw [← twistedThueForm_eq_mul_beta]
    exact abs_eq (by positivity) |>.mp hF
  let η : ℤ := if beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2 = 1 then 1 else -1
  have hη : (η : ℝ) * (beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2) = 1 := by
    rcases hprod with h1 | h1
    · simp [η, h1]
    · simp only [η, h1]
      norm_num
  let u₀ : (simplestCubicOrder n)ˣ :=
    { val := w₀
      inv := (η : simplestCubicOrder n) * (w₁ * w₂)
      val_inv := Subtype.ext (by
        push_cast
        have : (w₀ : ℝ) * ((η : ℝ) * ((w₁ : ℝ) * (w₂ : ℝ))) =
            (η : ℝ) * (beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2) := by
          simp only [w₀, w₁, w₂]; ring
        rw [this, hη])
      inv_val := Subtype.ext (by
        push_cast
        have : (η : ℝ) * ((w₁ : ℝ) * (w₂ : ℝ)) * (w₀ : ℝ) =
            (η : ℝ) * (beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2) := by
          simp only [w₀, w₁, w₂]; ring
        rw [this, hη]) }
  obtain ⟨ε, a, b, hε, hu_eq⟩ := exists_simplestCubicOrder_unit_zpow hn u₀
  have h0' : (simplestCubicUnit₀ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₀ n hn)
  have h1' : (simplestCubicUnit₁ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₁ n, simplestCubicRoot₁_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₁ n hn)
  have h2' : (simplestCubicUnit₂ n hn : simplestCubicOrder n) =
      ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ :=
    Subtype.ext (coe_simplestCubicUnit₂ n hn)
  have hw₀_sub : w₀ = (ε : simplestCubicOrder n) *
      ((simplestCubicUnit₀ n hn ^ a * simplestCubicUnit₂ n hn ^ b :
        (simplestCubicOrder n)ˣ) : simplestCubicOrder n) := by
    ext
    simpa only [Subring.coe_mul, Subring.coe_intCast, Units.val_mul, coe_units_zpow_order,
      coe_simplestCubicUnit₀, coe_simplestCubicUnit₂, mul_assoc] using hu_eq
  have hw₀_form : w₀ = (x : simplestCubicOrder n) -
      ((simplestCubicUnit₀ n hn ^ s * simplestCubicUnit₁ n hn ^ t :
        (simplestCubicOrder n)ˣ) : simplestCubicOrder n) * (y : simplestCubicOrder n) := by
    ext
    simp only [w₀, AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_intCast, Units.val_mul,
      coe_units_zpow_order, coe_simplestCubicUnit₀, coe_simplestCubicUnit₁,
      ← root₀_def, ← root₁_def, ← alpha_zero, ← beta_def]
  have hconj1_lhs : simplestCubicConj₁ hn w₀ = beta n s t x y 1 := by
    rw [hw₀_form, map_sub, map_mul, map_intCast, map_intCast, Units.val_mul, map_mul,
      simplestCubicConj₁_units_zpow, simplestCubicConj₁_units_zpow, h0', h1',
      simplestCubicConj₁_root₀ hn, simplestCubicConj₁_root₁ hn, ← root₁_def, ← root₂_def,
      ← alpha_one, ← beta_def]
  have hconj2_lhs : simplestCubicConj₂ hn w₀ = beta n s t x y 2 := by
    rw [hw₀_form, map_sub, map_mul, map_intCast, map_intCast, Units.val_mul, map_mul,
      simplestCubicConj₂_units_zpow, simplestCubicConj₂_units_zpow, h0', h1',
      simplestCubicConj₂_root₀ hn, simplestCubicConj₂_root₁ hn, ← root₂_def, ← root₀_def,
      ← alpha_two, ← beta_def]
  have hconj1_rhs : simplestCubicConj₁ hn w₀ =
      (ε : ℝ) * root₁ n ^ a * root₀ n ^ b := by
    rw [hw₀_sub, map_mul, map_intCast, Units.val_mul, map_mul,
      simplestCubicConj₁_units_zpow, simplestCubicConj₁_units_zpow, h0', h2',
      simplestCubicConj₁_root₀ hn, simplestCubicConj₁_root₂ hn, ← root₁_def, ← root₀_def, mul_assoc]
  have hconj2_rhs : simplestCubicConj₂ hn w₀ =
      (ε : ℝ) * root₂ n ^ a * root₁ n ^ b := by
    rw [hw₀_sub, map_mul, map_intCast, Units.val_mul, map_mul,
      simplestCubicConj₂_units_zpow, simplestCubicConj₂_units_zpow, h0', h2',
      simplestCubicConj₂_root₀ hn, simplestCubicConj₂_root₂ hn, ← root₂_def, ← root₁_def, mul_assoc]
  have hr0 : root₀ n ≠ 0 := root₀_ne_zero' hn
  have hr2 : root₂ n ≠ 0 := root₂_ne_zero' hn
  have hr1_eq : root₁ n = (root₀ n * root₂ n)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linarith [root_prod_eq_one hn])
  refine ⟨ε, a, b, hε, ?_, ?_, ?_⟩
  · simpa [w₀, root₀_def, root₂_def, mul_assoc] using hu_eq
  · rw [← hconj1_lhs, hconj1_rhs, hr1_eq, mul_inv, mul_zpow, inv_zpow, inv_zpow]
    have hpow : root₀ n ^ (-a + b) = (root₀ n ^ a)⁻¹ * root₀ n ^ b := by
      rw [add_comm, zpow_add₀ hr0, zpow_neg, mul_comm]
    rw [hpow, zpow_neg]
    ring
  · rw [← hconj2_lhs, hconj2_rhs, hr1_eq, mul_inv, mul_zpow, inv_zpow, inv_zpow]
    have hpow : root₂ n ^ (a - b) = root₂ n ^ a * (root₂ n ^ b)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hr2, zpow_neg]
    rw [hpow, zpow_neg]
    ring

/-- Uniqueness of fundamental-unit conjugation: given `|twistedThueForm n s t x y| = 1` with
`n ≥ 2`, the decomposition `β₀ = ε₀ * λ₀^a * λ₂^b` uniquely determines the conjugate expressions
for `β₁` and `β₂`. -/
theorem beta_conj_of_beta_zero {n : ℤ} (hn : 2 ≤ n) {s t x y ε₀ a b : ℤ}
    (hF : |twistedThueForm n s t x y| = 1) (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hβ₀ : beta n s t x y 0 = (ε₀ : ℝ) * root₀ n ^ a * root₂ n ^ b) :
    beta n s t x y 1 = (ε₀ : ℝ) * root₀ n ^ (-a + b) * root₂ n ^ (-a) ∧
      beta n s t x y 2 = (ε₀ : ℝ) * root₀ n ^ (-b) * root₂ n ^ (a - b) := by
  obtain ⟨ε, a', b', hε, h0, h1, h2⟩ := beta_unit_zpow hn hF
  have heq : (ε₀ : ℝ) * simplestCubicRoot₀ n ^ a * simplestCubicRoot₂ n ^ b =
      (ε : ℝ) * simplestCubicRoot₀ n ^ a' * simplestCubicRoot₂ n ^ b' := by
    have h' := hβ₀.symm.trans h0
    rwa [root₀_def, root₂_def] at h'
  obtain ⟨rfl, rfl, rfl⟩ := simplestCubicOrder_unit_zpow_inj hn hε₀ hε heq
  exact ⟨h1, h2⟩

/-- Every `beta n s t x y i` is nonzero when `|twistedThueForm n s t x y| = 1`. -/
theorem beta_ne_zero (n s t x y : ℤ) (hF : |twistedThueForm n s t x y| = 1) (i : Fin 3) :
    beta n s t x y i ≠ 0 := by
  have hprod : beta n s t x y 0 * beta n s t x y 1 * beta n s t x y 2 ≠ 0 := by
    rw [← twistedThueForm_eq_mul_beta]
    intro h0
    rw [h0, abs_zero] at hF
    norm_num at hF
  fin_cases i
  · exact left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  · exact right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  · exact right_ne_zero_of_mul hprod

/-- For `n ≥ 2` and `(s, t) ≠ (0, 0)`, distinct indices `p ≠ q` satisfy `|α_p| ≠ |α_q|`. -/
theorem alpha_abs_ne {n : ℤ} (hn : 2 ≤ n) {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0)
    {p q : Fin 3} (hpq : p ≠ q) :
    |alpha n s t p| ≠ |alpha n s t q| := by
  intro habs
  have ha_ne : ∀ i : Fin 3, alpha n s t i ≠ 0 := alpha_ne_zero hn s t
  have hquot : Real.log |alpha n s t p / alpha n s t q| = 0 := by
    rw [abs_div, habs, div_self (abs_ne_zero.mpr (ha_ne q)), Real.log_one]
  obtain ⟨h01, h02, h21⟩ := eq_logalphaquotient hn s t
  have hswap : ∀ u v : Fin 3,
      Real.log |alpha n s t v / alpha n s t u| = -Real.log |alpha n s t u / alpha n s t v| := by
    intro u v
    rw [abs_div, abs_div, Real.log_div (abs_ne_zero.mpr (ha_ne v)) (abs_ne_zero.mpr (ha_ne u)),
      Real.log_div (abs_ne_zero.mpr (ha_ne u)) (abs_ne_zero.mpr (ha_ne v)), neg_sub]
  have hind := @log_simplestCubicRoot_int_linearIndependent n hn
  rw [← root₀_def, ← root₂_def] at hind
  fin_cases p <;> fin_cases q
  · exact (hpq rfl).elim
  · change Real.log |alpha n s t 0 / alpha n s t 1| = 0 at hquot
    rw [h01] at hquot
    obtain ⟨h1, h2⟩ := hind (a := 2 * s - t) (b := -(2 * t - s)) (by push_cast; linarith)
    omega
  · change Real.log |alpha n s t 0 / alpha n s t 2| = 0 at hquot
    rw [h02] at hquot
    obtain ⟨h1, h2⟩ := hind (a := s - 2 * t) (b := -(s + t)) (by push_cast; linarith)
    omega
  · change Real.log |alpha n s t 1 / alpha n s t 0| = 0 at hquot
    rw [hswap 0 1, h01, neg_eq_zero] at hquot
    obtain ⟨h1, h2⟩ := hind (a := 2 * s - t) (b := -(2 * t - s)) (by push_cast; linarith)
    omega
  · exact (hpq rfl).elim
  · change Real.log |alpha n s t 1 / alpha n s t 2| = 0 at hquot
    rw [hswap 2 1, h21, neg_eq_zero] at hquot
    obtain ⟨h1, h2⟩ := hind (a := s + t) (b := -(t - 2 * s)) (by push_cast; linarith)
    omega
  · change Real.log |alpha n s t 2 / alpha n s t 0| = 0 at hquot
    rw [hswap 0 2, h02, neg_eq_zero] at hquot
    obtain ⟨h1, h2⟩ := hind (a := s - 2 * t) (b := -(s + t)) (by push_cast; linarith)
    omega
  · change Real.log |alpha n s t 2 / alpha n s t 1| = 0 at hquot
    rw [h21] at hquot
    obtain ⟨h1, h2⟩ := hind (a := s + t) (b := -(t - 2 * s)) (by push_cast; linarith)
    omega
  · exact (hpq rfl).elim

/-- For `n ≥ 2` and `(s, t) ≠ (0, 0)`, the map `i ↦ alpha n s t i` is injective. -/
theorem alpha_injective {n : ℤ} (hn : 2 ≤ n) {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) :
    Function.Injective (alpha n s t) := by
  intro p q hpq
  by_contra hne
  exact alpha_abs_ne hn hst hne (congrArg abs hpq)

/-! ### 2. Repaired Lemma 2 (`lem: alphadiff`) and Counterexample -/

private lemma log_alpha_quotient_le_neg_diff {n : ℤ} (hn : 3 ≤ n) {ε : ℝ}
    {s t : ℤ} (hcond : MainCondition ε s t) {p q : Fin 3} (hpq : p ≠ q) :
    Real.log |alpha n s t p / alpha n s t q| <
        -(ε * (tau s t : ℝ) * Real.log (n : ℝ) -
          3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2)) ∨
      Real.log |alpha n s t p / alpha n s t q| >
        ε * (tau s t : ℝ) * Real.log (n : ℝ) -
          3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have ha_ne : ∀ i : Fin 3, alpha n s t i ≠ 0 := alpha_ne_zero hn2 s t
  obtain ⟨h01, h02, h21⟩ := eq_logalphaquotient hn2 s t
  obtain ⟨⟨hlog0_gt, _⟩, _, ⟨_, hlog2_lt⟩⟩ := cor_root_logs_repaired hn
  have hlog0_pos : 0 < Real.log (root₀ n) := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact (Real.log_pos hn1).trans hlog0_gt
  have hlog2_pos : 0 < Real.log |root₂ n| := by
    have hlt2 : root₂ n < -1 := root₂_lt_neg_one hn2
    exact Real.log_pos (by rw [abs_of_neg (by linarith)]; linarith)
  have hτ_eq : (tau s t : ℝ) = max |(s : ℝ)| |(t : ℝ)| := cast_tau_eq_max s t
  have hs_le : |(s : ℝ)| ≤ (tau s t : ℝ) := hτ_eq ▸ le_max_left _ _
  have ht_le : |(t : ℝ)| ≤ (tau s t : ℝ) := hτ_eq ▸ le_max_right _ _
  have hcond1 : (2 : ℝ) < ε * (tau s t : ℝ) := by
    have h := (mainCondition_def ε s t).mp hcond |>.1
    rwa [← hτ_eq] at h
  have hmin := (mainCondition_def ε s t).mp hcond |>.2
  rw [← hτ_eq] at hmin
  have h2st : ε * (tau s t : ℝ) < |(2 * (s : ℝ) - (t : ℝ))| :=
    hmin.trans_le (min_le_left _ _)
  have h2ts : ε * (tau s t : ℝ) < |(2 * (t : ℝ) - (s : ℝ))| :=
    hmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hst : ε * (tau s t : ℝ) < |((s : ℝ) + (t : ℝ))| :=
    hmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hswap : ∀ u v : Fin 3,
      Real.log |alpha n s t v / alpha n s t u| = -Real.log |alpha n s t u / alpha n s t v| := by
    intro u v
    rw [abs_div, abs_div, Real.log_div (abs_ne_zero.mpr (ha_ne v)) (abs_ne_zero.mpr (ha_ne u)),
      Real.log_div (abs_ne_zero.mpr (ha_ne u)) (abs_ne_zero.mpr (ha_ne v)), neg_sub]
  have hcore : ∀ (A B : ℝ), ε * (tau s t : ℝ) < |A| → |B| ≤ 3 * (tau s t : ℝ) →
      A * Real.log (root₀ n) - B * Real.log |root₂ n| <
        -(ε * (tau s t : ℝ) * Real.log (n : ℝ) -
          3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2)) ∨
      A * Real.log (root₀ n) - B * Real.log |root₂ n| >
        ε * (tau s t : ℝ) * Real.log (n : ℝ) -
          3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
    intro A B hA hB
    have hBlog : B * Real.log |root₂ n| ≤
        3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
      calc B * Real.log |root₂ n| ≤ |B| * Real.log |root₂ n| :=
            mul_le_mul_of_nonneg_right (le_abs_self B) hlog2_pos.le
        _ ≤ (3 * (tau s t : ℝ)) * Real.log |root₂ n| :=
            mul_le_mul_of_nonneg_right hB hlog2_pos.le
        _ ≤ (3 * (tau s t : ℝ)) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog2_lt.le (by positivity)
    have hBlog_neg : -B * Real.log |root₂ n| ≤
        3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
      calc -B * Real.log |root₂ n| ≤ |-B| * Real.log |root₂ n| :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hlog2_pos.le
        _ = |B| * Real.log |root₂ n| := by rw [abs_neg]
        _ ≤ (3 * (tau s t : ℝ)) * Real.log |root₂ n| :=
            mul_le_mul_of_nonneg_right hB hlog2_pos.le
        _ ≤ (3 * (tau s t : ℝ)) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog2_lt.le (by positivity)
    rcases lt_or_ge 0 A with hApos | hAneg
    · right
      rw [abs_of_pos hApos] at hA
      have h1 : ε * (tau s t : ℝ) * Real.log (n : ℝ) < A * Real.log (root₀ n) :=
        mul_lt_mul' hA.le hlog0_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le hApos
      linarith
    · left
      rw [abs_of_nonpos hAneg] at hA
      have h1 : ε * (tau s t : ℝ) * Real.log (n : ℝ) < (-A) * Real.log (root₀ n) :=
        mul_lt_mul' hA.le hlog0_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
          (by linarith)
      linarith
  have hc1 : |(2 * (t : ℝ) - (s : ℝ))| ≤ 3 * (tau s t : ℝ) := by
    calc |(2 * (t : ℝ) - (s : ℝ))| ≤ |2 * (t : ℝ)| + |(s : ℝ)| := abs_sub _ _
      _ = 2 * |(t : ℝ)| + |(s : ℝ)| := by rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (tau s t : ℝ) + (tau s t : ℝ) := by linarith
      _ = 3 * (tau s t : ℝ) := by ring
  have hc2 : |(2 * (s : ℝ) - (t : ℝ))| ≤ 3 * (tau s t : ℝ) := by
    calc |(2 * (s : ℝ) - (t : ℝ))| ≤ |2 * (s : ℝ)| + |(t : ℝ)| := abs_sub _ _
      _ = 2 * |(s : ℝ)| + |(t : ℝ)| := by rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * (tau s t : ℝ) + (tau s t : ℝ) := by linarith
      _ = 3 * (tau s t : ℝ) := by ring
  have hc3 : |((s : ℝ) + (t : ℝ))| ≤ 3 * (tau s t : ℝ) := by
    calc |((s : ℝ) + (t : ℝ))| ≤ |(s : ℝ)| + |(t : ℝ)| := abs_add_le _ _
      _ ≤ (tau s t : ℝ) + (tau s t : ℝ) := by linarith
      _ ≤ 3 * (tau s t : ℝ) := by linarith
  have hs2t : ε * (tau s t : ℝ) < |((s : ℝ) - 2 * (t : ℝ))| := by
    simpa [abs_sub_comm] using h2ts
  have hc2' : |((t : ℝ) - 2 * (s : ℝ))| ≤ 3 * (tau s t : ℝ) := by
    simpa [abs_sub_comm] using hc2
  fin_cases p <;> fin_cases q
  · exact (hpq rfl).elim
  · change Real.log |alpha n s t 0 / alpha n s t 1| < _ ∨
        Real.log |alpha n s t 0 / alpha n s t 1| > _
    rw [h01]; exact hcore _ _ h2st hc1
  · change Real.log |alpha n s t 0 / alpha n s t 2| < _ ∨
        Real.log |alpha n s t 0 / alpha n s t 2| > _
    rw [h02]; exact hcore _ _ hs2t hc3
  · change Real.log |alpha n s t 1 / alpha n s t 0| < _ ∨
        Real.log |alpha n s t 1 / alpha n s t 0| > _
    rw [hswap 0 1, h01]
    rcases hcore _ _ h2st hc1 with h | h <;> [right; left] <;> linarith
  · exact (hpq rfl).elim
  · change Real.log |alpha n s t 1 / alpha n s t 2| < _ ∨
        Real.log |alpha n s t 1 / alpha n s t 2| > _
    rw [hswap 2 1, h21]
    rcases hcore _ _ hst hc2' with h | h <;> [right; left] <;> linarith
  · change Real.log |alpha n s t 2 / alpha n s t 0| < _ ∨
        Real.log |alpha n s t 2 / alpha n s t 0| > _
    rw [hswap 0 2, h02]
    rcases hcore _ _ hs2t hc3 with h | h <;> [right; left] <;> linarith
  · change Real.log |alpha n s t 2 / alpha n s t 1| < _ ∨
        Real.log |alpha n s t 2 / alpha n s t 1| > _
    rw [h21]; exact hcore _ _ hst hc2'
  · exact (hpq rfl).elim

/-- Repaired Lemma 2 (`lem: alphadiff`): for any `ε > 0` and target ratio `0 < c₁ < ε`, there
exists an explicit integer threshold `N₀ ≥ 3` such that whenever `n ≥ N₀` and
`MainCondition ε s t` holds, any distinct `p, q : Fin 3` with `|α_q| > |α_p|` satisfy
`|α_p / α_q| < n ^ (-c₁ * τ) ≤ 1 / 2` and `|α_p - α_q| > (1 - n ^ (-c₁ * τ)) * |α_q| > |α_q| / 2`.
-/
theorem lem_alphadiff_of_lt_eps {ε c₁ : ℝ} (hε : 0 < ε) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < ε) :
    ∃ N₀ : ℤ, 3 ≤ N₀ ∧ ∀ {n s t : ℤ}, N₀ ≤ n → MainCondition ε s t →
      ∀ {p q : Fin 3}, p ≠ q → |alpha n s t p| < |alpha n s t q| →
        |alpha n s t p / alpha n s t q| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ∧
          (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / 2 ∧
          (1 - (n : ℝ) ^ (-c₁ * (tau s t : ℝ))) * |alpha n s t q| <
            |alpha n s t p - alpha n s t q| ∧
          (1 / 2 : ℝ) * |alpha n s t q| < |alpha n s t p - alpha n s t q| := by
  have hgap : 0 < ε - c₁ := sub_pos.mpr hc₁_lt
  set N₀ : ℤ := max 3 (Int.ceil (Real.exp (6 / (ε - c₁))) +
    Int.ceil (Real.exp (Real.log 2 / (3 * c₁))) + 2)
  refine ⟨N₀, le_max_left _ _, fun {n s t} hn hcond {p q} hpq hpq_lt ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hexp1 : Real.exp (6 / (ε - c₁)) < (n : ℝ) := by
    have hceil : Real.exp (6 / (ε - c₁)) ≤ Int.ceil (Real.exp (6 / (ε - c₁))) :=
      Int.le_ceil _
    have hpos_exp2 : (0 : ℝ) ≤ Int.ceil (Real.exp (Real.log 2 / (3 * c₁))) :=
      (Real.exp_pos _).le.trans (Int.le_ceil _)
    have hn_ge : (Int.ceil (Real.exp (6 / (ε - c₁))) +
        Int.ceil (Real.exp (Real.log 2 / (3 * c₁))) + 2 : ℝ) ≤ n := by
      exact_mod_cast (le_max_right _ _).trans hn
    linarith
  have hexp2 : Real.exp (Real.log 2 / (3 * c₁)) < (n : ℝ) := by
    have hceil : Real.exp (Real.log 2 / (3 * c₁)) ≤
        Int.ceil (Real.exp (Real.log 2 / (3 * c₁))) := Int.le_ceil _
    have hpos_exp1 : (0 : ℝ) ≤ Int.ceil (Real.exp (6 / (ε - c₁))) :=
      (Real.exp_pos _).le.trans (Int.le_ceil _)
    have hn_ge : (Int.ceil (Real.exp (6 / (ε - c₁))) +
        Int.ceil (Real.exp (Real.log 2 / (3 * c₁))) + 2 : ℝ) ≤ n := by
      exact_mod_cast (le_max_right _ _).trans hn
    linarith
  have hlog_n1 : 6 / (ε - c₁) < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hn_pos).mpr hexp1
  have hlog_n2 : Real.log 2 / (3 * c₁) < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hn_pos).mpr hexp2
  have hdiff_gt : 6 < (ε - c₁) * Real.log (n : ℝ) := (div_lt_iff₀' hgap).mp hlog_n1
  have hn_ge_one : (1 : ℝ) ≤ n := hn1.le
  have hinv_le : 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ 2 := by
    have h1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge_one hn_pos.le
    have h2 : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hτ3 : (3 : ℝ) ≤ (tau s t : ℝ) := by
    exact_mod_cast three_le_tau_of_mainCondition hε hcond
  have hτ_pos : (0 : ℝ) < (tau s t : ℝ) := by linarith
  have hstrict : c₁ * (tau s t : ℝ) * Real.log (n : ℝ) <
      ε * (tau s t : ℝ) * Real.log (n : ℝ) -
        3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
    have h3 : 3 * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) ≤ 6 := by linarith
    have h4 : 3 * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) < (ε - c₁) * Real.log (n : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_left h4 hτ_pos
    linarith
  have ha_ne : ∀ i : Fin 3, alpha n s t i ≠ 0 := alpha_ne_zero hn2 s t
  have hquot_lt_one : |alpha n s t p / alpha n s t q| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr (ha_ne q))]
    exact hpq_lt
  have hquot_pos : 0 < |alpha n s t p / alpha n s t q| :=
    abs_pos.mpr (div_ne_zero (ha_ne p) (ha_ne q))
  have hlog_neg : Real.log |alpha n s t p / alpha n s t q| < 0 :=
    Real.log_neg hquot_pos hquot_lt_one
  have hnonneg_rhs : 0 ≤ ε * (tau s t : ℝ) * Real.log (n : ℝ) -
      3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2) := by
    have : 0 < c₁ * (tau s t : ℝ) * Real.log (n : ℝ) := by
      exact mul_pos (mul_pos hc₁_pos hτ_pos) (Real.log_pos hn1)
    linarith
  have hlog_branch : Real.log |alpha n s t p / alpha n s t q| <
      -(ε * (tau s t : ℝ) * Real.log (n : ℝ) -
        3 * (tau s t : ℝ) * (1 / (n : ℝ) + 1 / (n : ℝ) ^ 2)) := by
    rcases log_alpha_quotient_le_neg_diff hn3 hcond hpq with h | h
    · exact h
    · exfalso; linarith
  have hlog_lt : Real.log |alpha n s t p / alpha n s t q| <
      -c₁ * (tau s t : ℝ) * Real.log (n : ℝ) := by
    linarith
  have hrpow1 : |alpha n s t p / alpha n s t q| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    rw [Real.log_lt_iff_lt_exp hquot_pos] at hlog_lt
    convert hlog_lt using 2
    ring
  have hlog2_le : Real.log 2 ≤ c₁ * (tau s t : ℝ) * Real.log (n : ℝ) := by
    have h1 : Real.log 2 < 3 * c₁ * Real.log (n : ℝ) := (div_lt_iff₀' (by positivity)).mp hlog_n2
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have h2 : 3 * (c₁ * Real.log (n : ℝ)) ≤ (tau s t : ℝ) * (c₁ * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hτ3 (by positivity)
    linarith
  have hrpow2 : (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_def_of_pos hn_pos]
    have hexp_le : Real.exp (Real.log (n : ℝ) * (-c₁ * (tau s t : ℝ))) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log zero_lt_two, ← one_div] at hexp_le
    exact hexp_le
  have hsub1 : (1 - (n : ℝ) ^ (-c₁ * (tau s t : ℝ))) * |alpha n s t q| <
      |alpha n s t p - alpha n s t q| := by
    have hrev : |alpha n s t q| - |alpha n s t p| ≤ |alpha n s t p - alpha n s t q| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have hmul : |alpha n s t p| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) * |alpha n s t q| := by
      rw [abs_div, div_lt_iff₀ (abs_pos.mpr (ha_ne q))] at hrpow1
      exact hrpow1
    linarith
  have hsub2 : (1 / 2 : ℝ) * |alpha n s t q| < |alpha n s t p - alpha n s t q| := by
    have hle : (1 / 2 : ℝ) * |alpha n s t q| ≤
        (1 - (n : ℝ) ^ (-c₁ * (tau s t : ℝ))) * |alpha n s t q| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    exact hle.trans_lt hsub1
  exact ⟨hrpow1, hrpow2, hsub1, hsub2⟩

/-- Effective choice of `c₁(ε) ∈ (0, ε)` in Lemma 2 (`lem: alphadiff`) with `(c₁ / 2) * τ ≥ 1 + η`
for a uniform `η > 0` across all `(s, t)` satisfying `MainCondition ε s t`, together with the
threshold `N₀(ε) ≥ 3`. -/
theorem lem_alphadiff {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₁ : ℝ) (η : ℝ) (N₀ : ℤ), 0 < c₁ ∧ c₁ < ε ∧ 0 < η ∧ 3 ≤ N₀ ∧
      (∀ {s t : ℤ}, MainCondition ε s t → 1 + η ≤ (c₁ / 2) * (tau s t : ℝ)) ∧
      (∀ {n s t : ℤ}, N₀ ≤ n → MainCondition ε s t →
        ∀ {p q : Fin 3}, p ≠ q → |alpha n s t p| < |alpha n s t q| →
          |alpha n s t p / alpha n s t q| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ∧
            (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / 2 ∧
            (1 - (n : ℝ) ^ (-c₁ * (tau s t : ℝ))) * |alpha n s t q| <
              |alpha n s t p - alpha n s t q| ∧
            (1 / 2 : ℝ) * |alpha n s t q| < |alpha n s t p - alpha n s t q|) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := eps_mul_tau_ge_one_add_delta hε
  set c₁ : ℝ := ε / (1 + δ / 2)
  have h1δ_gt : 1 < 1 + δ / 2 := by linarith
  have hc₁_pos : 0 < c₁ := div_pos hε (by linarith)
  have hc₁_lt : c₁ < ε := div_lt_self hε h1δ_gt
  obtain ⟨N₀, hN₀_ge, hsep⟩ := lem_alphadiff_of_lt_eps hε hc₁_pos hc₁_lt
  refine ⟨c₁, δ / (2 + δ), N₀, hc₁_pos, hc₁_lt, by positivity, hN₀_ge, ?_, hsep⟩
  intro s t hcond
  have h1 := hδ hcond
  have hmul : 1 + δ ≤ (1 + δ / 2) * ((c₁ / 2) * (tau s t : ℝ)) := by
    have heq : (1 + δ / 2) * (c₁ / 2) = ε / 2 := by
      simp only [c₁]
      field_simp
    calc 1 + δ ≤ (ε / 2) * (tau s t : ℝ) := h1
      _ = ((1 + δ / 2) * (c₁ / 2)) * (tau s t : ℝ) := by rw [heq]
      _ = (1 + δ / 2) * ((c₁ / 2) * (tau s t : ℝ)) := by ring
  have hdiv : (1 + δ) / (1 + δ / 2) ≤ (c₁ / 2) * (tau s t : ℝ) :=
    (div_le_iff₀' (by linarith)).mpr hmul
  have hid : (1 + δ) / (1 + δ / 2) = 1 + δ / (2 + δ) := by
    field_simp
    ring
  linarith

/-- Arbitrary closeness of `c₁` to `ε` in Lemma 2 (`lem: alphadiff`): for any `ε > 0` and any
`c₁' < ε`, there exist `c₁ ∈ (c₁', ε)` and `N₀ ≥ 3` satisfying Lemma 2. -/
theorem lem_alphadiff_arbitrarily_close {ε c₁' : ℝ} (hε : 0 < ε) (hc₁' : c₁' < ε) :
    ∃ (c₁ : ℝ) (N₀ : ℤ), 0 < c₁ ∧ c₁' < c₁ ∧ c₁ < ε ∧ 3 ≤ N₀ ∧
      ∀ {n s t : ℤ}, N₀ ≤ n → MainCondition ε s t →
        ∀ {p q : Fin 3}, p ≠ q → |alpha n s t p| < |alpha n s t q| →
          |alpha n s t p / alpha n s t q| < (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ∧
            (n : ℝ) ^ (-c₁ * (tau s t : ℝ)) ≤ 1 / 2 ∧
            (1 - (n : ℝ) ^ (-c₁ * (tau s t : ℝ))) * |alpha n s t q| <
              |alpha n s t p - alpha n s t q| ∧
            (1 / 2 : ℝ) * |alpha n s t q| < |alpha n s t p - alpha n s t q| := by
  have hmax0 : 0 ≤ max c₁' 0 := le_max_right c₁' 0
  have hmax1 : c₁' ≤ max c₁' 0 := le_max_left c₁' 0
  have hmax2 : max c₁' 0 < ε := max_lt hc₁' hε
  set c₁ : ℝ := (max c₁' 0 + ε) / 2 with hc₁_def
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₁'_lt : c₁' < c₁ := by linarith
  have hc₁_lt : c₁ < ε := by linarith
  obtain ⟨N₀, hN₀, hsep⟩ := lem_alphadiff_of_lt_eps hε hc₁_pos hc₁_lt
  exact ⟨c₁, N₀, hc₁_pos, hc₁'_lt, hc₁_lt, hN₀, hsep⟩

/-- Compiling counterexample at `(ε, n, s, t) = (1 / 5, 3, 7, 11)` showing that Lemma 2
(`lem: alphadiff`) cannot hold for all `n ≥ 3` without an `n ≥ N₀(ε)` threshold. -/
theorem erratum_lem_alphadiff_counterexample :
    (3 : ℤ) ≤ 3 ∧ (7 : ℤ) ≠ 0 ∧ (11 : ℤ) ≠ 0 ∧ MainCondition (1 / 5 : ℝ) 7 11 ∧
      |alpha 3 7 11 1| < |alpha 3 7 11 0| ∧
      ∀ c₁ : ℝ, 0 < c₁ →
        ¬ (|alpha 3 7 11 1 / alpha 3 7 11 0| < (3 : ℝ) ^ (-c₁ * (tau 7 11 : ℝ)) ∧
          (3 : ℝ) ^ (-c₁ * (tau 7 11 : ℝ)) ≤ 1 / 2) := by
  have hn2 : (2 : ℤ) ≤ 3 := by omega
  have hfactor := PaperLib.NumberField.simplestCubic_map_eq_prod hn2
  have hev_prod : ∀ x : ℝ,
      ((fPoly 3).map (Int.castRingHom ℝ)).eval x =
        (x - root₀ 3) * (x - root₁ 3) * (x - root₂ 3) := by
    intro x
    rw [fPoly_def, hfactor, root₀_def, root₁_def, root₂_def]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hr1_lt : root₁ 3 < -1 / 5 := by
    rw [root₁_def]
    have h := PaperLib.NumberField.simplestCubicRoot₁_lt hn2
    norm_num at h ⊢
    exact h
  have hr2_lt : root₂ 3 < -5 / 4 := by
    rw [root₂_def]
    have h := PaperLib.NumberField.simplestCubicRoot₂_lt hn2
    norm_num at h ⊢
    exact h
  have hlo : (3507018 / 1000000 : ℝ) < root₀ 3 := by
    have hev_val : ((fPoly 3).map (Int.castRingHom ℝ)).eval (3507018 / 1000000 : ℝ) < 0 := by
      rw [fPoly_eval]
      norm_num
    have hprod_neg : ((3507018 / 1000000 : ℝ) - root₀ 3) *
        (((3507018 / 1000000 : ℝ) - root₁ 3) * ((3507018 / 1000000 : ℝ) - root₂ 3)) < 0 := by
      have h1 := hev_prod (3507018 / 1000000 : ℝ)
      linarith
    have hpos12 : 0 < ((3507018 / 1000000 : ℝ) - root₁ 3) *
        ((3507018 / 1000000 : ℝ) - root₂ 3) :=
      mul_pos (by linarith) (by linarith)
    linarith [neg_of_mul_neg_left hprod_neg hpos12.le]
  have hhi : root₀ 3 < (350702 / 100000 : ℝ) := by
    have hev_val : 0 < ((fPoly 3).map (Int.castRingHom ℝ)).eval (350702 / 100000 : ℝ) := by
      rw [fPoly_eval]
      norm_num
    have hprod_pos : 0 < ((350702 / 100000 : ℝ) - root₀ 3) *
        (((350702 / 100000 : ℝ) - root₁ 3) * ((350702 / 100000 : ℝ) - root₂ 3)) := by
      have h1 := hev_prod (350702 / 100000 : ℝ)
      linarith
    have hpos12 : 0 < ((350702 / 100000 : ℝ) - root₁ 3) * ((350702 / 100000 : ℝ) - root₂ 3) :=
      mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left hprod_pos hpos12.le]
  have hr0_pos : 0 < root₀ 3 := root₀_pos hn2
  have hr01_pos : 0 < root₀ 3 + 1 := by linarith
  have hquot_abs : |alpha 3 7 11 0 / alpha 3 7 11 1| =
      root₀ 3 ^ (18 : ℕ) / (root₀ 3 + 1) ^ (15 : ℕ) := by
    have hr1_eq : root₁ 3 = -(root₀ 3 + 1)⁻¹ := by
      rw [root₁_def, root₀_def, PaperLib.NumberField.simplestCubicRoot₁_def, neg_div, one_div]
    have hr2_eq : root₂ 3 = -((root₀ 3 + 1) / root₀ 3) := by
      rw [root₂_def, root₀_def, PaperLib.NumberField.simplestCubicRoot₂_def, neg_div]
    rw [alpha_zero, alpha_one, hr1_eq, hr2_eq]
    have h0ne : root₀ 3 ≠ 0 := hr0_pos.ne'
    have h1ne : root₀ 3 + 1 ≠ 0 := hr01_pos.ne'
    have hneg1 : (-(root₀ 3 + 1)⁻¹) ^ (11 : ℤ) = -((root₀ 3 + 1) ^ (11 : ℕ))⁻¹ := by
      rw [show (11 : ℤ) = (11 : ℕ) by rfl, zpow_natCast, neg_pow, inv_pow]
      norm_num
    have hneg2 : (-(root₀ 3 + 1)⁻¹) ^ (7 : ℤ) = -((root₀ 3 + 1) ^ (7 : ℕ))⁻¹ := by
      rw [show (7 : ℤ) = (7 : ℕ) by rfl, zpow_natCast, neg_pow, inv_pow]
      norm_num
    have hneg3 : (-((root₀ 3 + 1) / root₀ 3)) ^ (11 : ℤ) =
        -((root₀ 3 + 1) ^ (11 : ℕ) / root₀ 3 ^ (11 : ℕ)) := by
      rw [show (11 : ℤ) = (11 : ℕ) by rfl, zpow_natCast, neg_pow, div_pow]
      norm_num
    have h07 : root₀ 3 ^ (7 : ℤ) = root₀ 3 ^ (7 : ℕ) := by rfl
    rw [h07, hneg1, hneg2, hneg3]
    have hcalc : (root₀ 3 ^ 7 * -((root₀ 3 + 1) ^ 11)⁻¹) /
        (-((root₀ 3 + 1) ^ 7)⁻¹ * -((root₀ 3 + 1) ^ 11 / root₀ 3 ^ 11)) =
        -(root₀ 3 ^ 18 / (root₀ 3 + 1) ^ 15) := by
      field_simp
    rw [hcalc, abs_neg, abs_of_pos (div_pos (pow_pos hr0_pos 18) (pow_pos hr01_pos 15))]
  have hgt1 : 1 < |alpha 3 7 11 0 / alpha 3 7 11 1| := by
    rw [hquot_abs, one_lt_div (pow_pos hr01_pos 15)]
    have hpow0 : (3507018 / 1000000 : ℝ) ^ 18 < root₀ 3 ^ 18 :=
      pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
    have hpow1 : (root₀ 3 + 1) ^ 15 < (450702 / 100000 : ℝ) ^ 15 :=
      pow_lt_pow_left₀ (by linarith) hr01_pos.le (by norm_num)
    have hnum : (450702 / 100000 : ℝ) ^ 15 < (3507018 / 1000000 : ℝ) ^ 18 := by norm_num
    linarith
  have hlt2 : |alpha 3 7 11 0 / alpha 3 7 11 1| < 2 := by
    rw [hquot_abs, div_lt_iff₀ (pow_pos hr01_pos 15)]
    have hpow0 : root₀ 3 ^ 18 < (350702 / 100000 : ℝ) ^ 18 :=
      pow_lt_pow_left₀ hhi hr0_pos.le (by norm_num)
    have hpow1 : (4507018 / 1000000 : ℝ) ^ 15 < (root₀ 3 + 1) ^ 15 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hnum : (350702 / 100000 : ℝ) ^ 18 < 2 * (4507018 / 1000000 : ℝ) ^ 15 := by norm_num
    linarith
  have ha1_ne : alpha 3 7 11 1 ≠ 0 := alpha_ne_zero hn2 7 11 1
  have ha0_ne : alpha 3 7 11 0 ≠ 0 := alpha_ne_zero hn2 7 11 0
  have hlt_abs : |alpha 3 7 11 1| < |alpha 3 7 11 0| := by
    rw [abs_div, one_lt_div (abs_pos.mpr ha1_ne)] at hgt1
    exact hgt1
  have hhalf_lt : 1 / 2 < |alpha 3 7 11 1 / alpha 3 7 11 0| := by
    have hinv : |alpha 3 7 11 1 / alpha 3 7 11 0| = (|alpha 3 7 11 0 / alpha 3 7 11 1|)⁻¹ := by
      rw [abs_div, abs_div, inv_div]
    rw [hinv, one_div]
    exact (inv_lt_inv₀ zero_lt_two (by linarith)).mpr hlt2
  refine ⟨le_rfl, by norm_num, by norm_num, ?_, hlt_abs, fun c₁ _ ⟨h1, h2⟩ ↦ ?_⟩
  · rw [mainCondition_def]
    norm_num
  · linarith

end Papers.arxiv_2306_11331

end
