module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09370.QuadraticOptimality
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Cubic Polynomials Lose to Quadratics (`arXiv:2311.09370`, §8)

This module formalizes Section 8 (`\label{sec:structured-cubic}`, `corr_may17.tex:2078-2302`):

* Fact 43: bias bound `|𝔼_x (-1)^{(s + ℓ)(x)}| ≤ 2^{-(n-1)/2}`
  for `s ∈ {e^2, e^2 + e^1}` and any linear polynomial `ℓ`.
* Proposition 44: small bias on `0`-variables after any
  restriction of `1`-variables implies `‖c_y(p)‖ ≤ δ`.
* Proposition 45: exact mod-`4` characterization of the directional
  derivative `e^3_y` across `V_1` and `V_0`.
* Lemmas 41 & 42:
  sharp directional contribution bounds for `e^3 + q` (`q` quadratic), paired with the three
  formalization-note witnesses (`w(y) = n` even, odd-weight `2^{-(n - w(y) - 1) / 2}` exponent, and
  `‖c_y(e^3 + e^2)‖ > ‖c_y(e^3)‖` at `n = 4, φ = 0`).
* **Theorem 40**: for every angle `φ` with `|sin φ| ≠ |cos φ|`
  (including all modular angles `2π k / m` for odd `m ≥ 3`) and all sufficiently large `n`,
  `C_φ(e^3 + q) ≤ (3 / 4) * max_{s ∈ {0, e^1, e^2, e^2 + e^1}} C_φ(s)` uniformly over all quadratic
  `q`, paired with the infinite-family equality `C_{π/4}(e^3) = C_{π/4}(0)` at `n = 8k + 2` showing
  `|sin φ| ≠ |cos φ|` is sharp.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

@[simp] private lemma zmod2_beq_zero_zero : ((0 : ZMod 2) == 0) = true := rfl

@[simp] private lemma zmod2_beq_one_zero : ((1 : ZMod 2) == 0) = false := rfl

/-! ### Fact 43 (`\label{fact:quadratic_symm_bias}`, `corr_may17.tex:2160-2164`) -/

/-- **Fact 43 (`\label{fact:quadratic_symm_bias}`, general finite index type `ι`)**
(`corr_may17.tex:2160-2164`): for `s = e^2` or `s = e^2 + e^1` and any linear polynomial `ℓ` on `n`
variables, `(𝔼_x polySign (s + ℓ) x) ^ 2 ≤ 2 / 2 ^ n`, and hence
`|𝔼_x polySign (s + ℓ) x| ≤ 2 ^ (-((n : ℝ) - 1) / 2)`. -/
theorem abs_expect_polySign_e2_add_linear_le {n : ℕ} {s ℓ : BoolPoly n}
    (hs : s = e2 n ∨ s = e2 n + e1 n) (hℓ : IsLinearPoly n ℓ) :
    (𝔼 x : Cslib.BitString n, polySign (s + ℓ) x) ^ 2 ≤ 2 / (2 : ℝ) ^ n ∧
      |𝔼 x : Cslib.BitString n, polySign (s + ℓ) x| ≤ (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) := by
  classical
  -- Notice `|𝔼 x, polySign (s + ℓ) x| = modCorr n 0 (s + ℓ)`!
  have hbias_eq : |𝔼 x : Cslib.BitString n, polySign (s + ℓ) x| = modCorr n 0 (s + ℓ) := by
    rw [← norm_modExp_eq_modCorr, modExp_eq_expect]
    have hpt : ∀ x : Cslib.BitString n,
        ((-1 : ℂ) ^ ((s + ℓ) x).val) * modPhase 0 x = (polySign (s + ℓ) x : ℂ) := fun x ↦ by
      rw [modPhase_zero, mul_one, ← polySignC_apply, polySignC_eq_ofReal]
    simp_rw [hpt]
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs]
  -- Compute `quadGraph (s + ℓ) = ⊤`.
  have hs_quad : IsQuadraticPoly n s := by
    rcases hs with rfl | rfl
    · exact isDegreeLE_esymmPoly n 2
    · exact Submodule.add_mem _ (isDegreeLE_esymmPoly n 2)
        (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
  have hp_quad : IsQuadraticPoly n (s + ℓ) :=
    Submodule.add_mem _ hs_quad (lowDegree_mono (by decide) hℓ)
  have htop : quadGraph (s + ℓ) = ⊤ := by
    rw [quadGraph_add_of_isLinearPoly s ℓ hℓ]
    rcases hs with rfl | rfl
    · exact quadGraph_e2 n
    · rw [quadGraph_add_of_isLinearPoly (e2 n) (e1 n) (isDegreeLE_esymmPoly n 1), quadGraph_e2]
  -- At `φ = 0`, `‖coordFactor 0 c yi‖ = if c = 0 then 1 else 0`, so `‖contrib n 0 (s + ℓ) y‖ = 0`
  -- unless `y = 0` or `y = fun _ ↦ true`!
  let allOnes : Cslib.BitString n := fun _ ↦ true
  have hvanish : ∀ y : Cslib.BitString n, y ≠ 0 → y ≠ allOnes →
      ‖contrib n 0 (s + ℓ) y‖ = 0 := by
    intro y hy0 hy1
    -- Since `y ≠ 0` and `y ≠ allOnes`, there exist `i₀, i₁` with `y i₀ = false` and `y i₁ = true`!
    have hex0 : ∃ i₀ : Fin n, y i₀ = false := by
      by_contra hall; push Not at hall
      exact hy1 (funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i))
    have hex1 : ∃ i₁ : Fin n, y i₁ = true := by
      by_contra hall; push Not at hall
      exact hy0 (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
    obtain ⟨i₀, hyi₀⟩ := hex0
    obtain ⟨i₁, hyi₁⟩ := hex1
    -- In `quadGraph (s + ℓ) = ⊤`, `derivLinCoeff (s + ℓ) y i = (weight y : ZMod 2) + bitVal (y i)`.
    have hcoeff : ∀ i : Fin n,
        derivLinCoeff (s + ℓ) y i = (weight y : ZMod 2) + bitVal (ZMod 2) (y i) := fun i ↦ by
      have hnb : (quadGraph (s + ℓ)).neighborFinset i = univ.erase i := by
        ext j
        simp only [SimpleGraph.mem_neighborFinset, htop, SimpleGraph.top_adj, mem_erase, mem_univ,
          and_true, ne_eq]
        tauto
      rw [derivLinCoeff_eq_sum, hnb]
      have hsum := sum_erase_add univ (fun j ↦ bitVal (ZMod 2) (y j)) (mem_univ i)
      have hall_sum : (∑ j : Fin n, bitVal (ZMod 2) (y j)) = (weight y : ZMod 2) := by
        rw [← e1_eq_sum, e1_eq_weight]
      calc (∑ j ∈ univ.erase i, bitVal (ZMod 2) (y j))
          = (∑ j ∈ univ.erase i, bitVal (ZMod 2) (y j)) + bitVal (ZMod 2) (y i) +
              bitVal (ZMod 2) (y i) := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (weight y : ZMod 2) + bitVal (ZMod 2) (y i) := by rw [hsum, hall_sum]
    -- Thus one of `i₀, i₁` has `derivLinCoeff = 1`, where `‖coordFactor 0 1 _‖ = 0`!
    rw [contrib_eq_prod_coordFactor 0 hp_quad y, norm_mul, norm_polySignC, one_mul, norm_prod]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (weight y : ZMod 2) with hw0 | hw1
    · refine prod_eq_zero (mem_univ i₁) ?_
      rw [hcoeff i₁, hw0, hyi₁, bitVal_true, zero_add, norm_coordFactor]
      simp
    · refine prod_eq_zero (mem_univ i₀) ?_
      rw [hcoeff i₀, hw1, hyi₀, bitVal_false, add_zero, norm_coordFactor]
      simp
  have hsq_le : (𝔼 x : Cslib.BitString n, polySign (s + ℓ) x) ^ 2 ≤ 2 / (2 : ℝ) ^ n := by
    rw [← sq_abs, hbias_eq]
    refine (modCorr_sq_le_expect_norm_contrib n 0 (s + ℓ)).trans ?_
    rw [expect_eq_sum_div_card, card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnorm_le1 : ∀ y : Cslib.BitString n, ‖contrib n 0 (s + ℓ) y‖ ≤ 1 := fun y ↦ by
      have hb := norm_contrib_le_max_abs_pow_weight 0 hp_quad y
      rw [Real.sin_zero, Real.cos_zero, abs_zero, abs_one, max_eq_right zero_le_one, one_pow] at hb
      exact hb
    calc
      (∑ y : Cslib.BitString n, ‖contrib n 0 (s + ℓ) y‖)
          = ∑ y ∈ ({0, allOnes} : Finset (Cslib.BitString n)), ‖contrib n 0 (s + ℓ) y‖ := by
            refine (sum_subset (subset_univ _) fun y _ hnot ↦ ?_).symm
            simp only [mem_insert, mem_singleton, not_or] at hnot
            exact hvanish y hnot.1 hnot.2
      _ ≤ ∑ _y ∈ ({0, allOnes} : Finset (Cslib.BitString n)), (1 : ℝ) :=
            sum_le_sum fun y _ ↦ hnorm_le1 y
      _ = #({0, allOnes} : Finset (Cslib.BitString n)) := by simp
      _ ≤ 2 := by exact_mod_cast card_le_two
  refine ⟨hsq_le, ?_⟩
  -- Deduce `|bias| ≤ 2 ^ (-((n : ℝ) - 1) / 2)` since `(2 ^ (-((n : ℝ) - 1) / 2)) ^ 2 = 2 / 2 ^ n`!
  have hrpow_sq : ((2 : ℝ) ^ (-((n : ℝ) - 1) / 2)) ^ 2 = 2 / (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    have hexp : -((n : ℝ) - 1) / 2 * (2 : ℕ) = (1 : ℝ) - (n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast]
  have hrpow_nn : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) := by positivity
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hrpow_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs, hrpow_sq]
  exact hsq_le

/-! ### Proposition 44 (`\label{prop:small_bias_small_corr}`, `corr_may17.tex:2173-2196`) -/

/-- `1`-variables `V_1 := {i | y i = true}` of a direction `y` (`corr_may17.tex:2166`). -/
def oneCoords {n : ℕ} (y : Cslib.BitString n) : Finset (Fin n) :=
  univ.filter fun i ↦ y i = true

/-- `0`-variables `V_0 := {i | y i = false}` of a direction `y` (`corr_may17.tex:2166`). -/
def zeroCoords {n : ℕ} (y : Cslib.BitString n) : Finset (Fin n) :=
  univ.filter fun i ↦ y i = false

/-- Equivalence splitting `x : BitString n` into `(x^{V_1}, x^{V_0})` (`corr_may17.tex:2175`). -/
def splitByDir {n : ℕ} (y : Cslib.BitString n) :
    ((oneCoords y → Bool) × (zeroCoords y → Bool)) ≃ Cslib.BitString n where
  toFun q i :=
    if hy : y i = true then q.1 ⟨i, mem_filter.mpr ⟨mem_univ i, hy⟩⟩
    else q.2 ⟨i, mem_filter.mpr ⟨mem_univ i, Bool.eq_false_iff.mpr hy⟩⟩
  invFun x := (fun a ↦ x a.1, fun b ↦ x b.1)
  left_inv q := by
    ext a
    · dsimp only; rw [dite_eq_left (mem_filter.mp a.2).2]
    · dsimp only
      have hnot : ¬ y a.1 = true := by rw [(mem_filter.mp a.2).2]; decide
      rw [dite_eq_right hnot]
  right_inv x := funext fun i ↦ by dsimp only; split_ifs <;> rfl

theorem card_oneCoords {n : ℕ} (y : Cslib.BitString n) : #(oneCoords y) = weight y := by
  rfl

theorem card_zeroCoords {n : ℕ} (y : Cslib.BitString n) : #(zeroCoords y) = n - weight y := by
  have hpart : (univ : Finset (Fin n)) = oneCoords y ∪ zeroCoords y := by
    ext i; simp only [mem_univ, mem_union, oneCoords, zeroCoords, mem_filter, true_and]
    cases y i <;> simp
  have hdisj : Disjoint (oneCoords y) (zeroCoords y) := by
    rw [disjoint_left]; intro i h1 h0
    have e1 := (mem_filter.mp h1).2; have e0 := (mem_filter.mp h0).2
    rw [e1] at e0; cases e0
  have hc := card_union_of_disjoint hdisj
  rw [← hpart, card_univ, Fintype.card_fin, card_oneCoords] at hc
  omega

/-- **Proposition 44** (`corr_may17.tex:2173-2196`):
if for every assignment `r : oneCoords y → Bool` to the `1`-variables,
`|𝔼_{x₀ : zeroCoords y → Bool} (-1)^{p_y(r, x₀)}| ≤ δ`, then `‖c_y(p)‖ ≤ δ`. -/
theorem norm_contrib_le_of_forall_oneCoords_bias_le {n : ℕ} (φ : ℝ) (p : BoolPoly n)
    (y : Cslib.BitString n) {δ : ℝ}
    (hbias : ∀ r : oneCoords y → Bool,
      |𝔼 x₀ : zeroCoords y → Bool, polySign (polyDeriv p y) (splitByDir y (r, x₀))| ≤ δ) :
    ‖contrib n φ p y‖ ≤ δ := by
  rw [contrib_eq_expect, ← Fintype.expect_equiv (splitByDir y) _ _ (fun _ ↦ rfl)]
  -- Show `(weight x : ℂ) - (weight (x + y) : ℂ)` depends only on `r = q.1`!
  let phase₁ (r : oneCoords y → Bool) : ℂ :=
    Complex.exp ((φ : ℂ) * Complex.I *
      ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
        (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ)))
  have hphase_indep : ∀ (r : oneCoords y → Bool) (x₀ : zeroCoords y → Bool),
      Complex.exp ((φ : ℂ) * Complex.I *
        ((weight (splitByDir y (r, x₀)) : ℂ) -
          (weight (splitByDir y (r, x₀) + y) : ℂ))) = phase₁ r := by
    intro r x₀
    dsimp only [phase₁]
    congr 2
    rw [weight_eq_sum_toNat, weight_eq_sum_toNat, weight_eq_sum_toNat, weight_eq_sum_toNat]
    push_cast
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hyi : y i = true
    · simp [splitByDir, hyi]
    · have hyf : y i = false := Bool.eq_false_iff.mpr hyi
      have hadd : ∀ b : Bool, b + false = b := by decide
      simp only [Pi.add_apply, hyf, hadd, sub_self]
  have hnorm_phase₁ : ∀ r : oneCoords y → Bool, ‖phase₁ r‖ = 1 := fun r ↦ by
    dsimp only [phase₁]
    set diff : ℝ := (weight (splitByDir y (r, fun _ ↦ false)) : ℝ) -
      (weight (splitByDir y (r, fun _ ↦ false) + y) : ℝ)
    have : (φ : ℂ) * Complex.I *
        ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
          (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ)) =
        ((φ * diff : ℝ) : ℂ) * Complex.I := by
      dsimp only [diff]; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hrew : (𝔼 q : (oneCoords y → Bool) × (zeroCoords y → Bool),
      polySignC (polyDeriv p y) (splitByDir y q) *
        Complex.exp ((φ : ℂ) * Complex.I *
          ((weight (splitByDir y q) : ℂ) - (weight (splitByDir y q + y) : ℂ)))) =
      𝔼 r : oneCoords y → Bool,
        phase₁ r *
          ((𝔼 x₀ : zeroCoords y → Bool,
            polySign (polyDeriv p y) (splitByDir y (r, x₀)) : ℝ) : ℂ) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      mul_comm (Fintype.card _ : ℂ), ← div_div, sum_div]
    simp_rw [Fintype.expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    have hpt : ∀ x₀ : zeroCoords y → Bool,
        polySignC (polyDeriv p y) (splitByDir y (r, x₀)) *
          Complex.exp ((φ : ℂ) * Complex.I *
            ((weight (splitByDir y (r, x₀)) : ℂ) -
              (weight (splitByDir y (r, x₀) + y) : ℂ))) =
        phase₁ r * (polySign (polyDeriv p y) (splitByDir y (r, x₀)) : ℂ) := fun x₀ ↦ by
      rw [hphase_indep r x₀, polySignC_eq_ofReal, mul_comm]
    simp_rw [hpt]
    rw [← mul_sum, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, mul_div_assoc]
  rw [hrew, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  calc
    ‖∑ r : oneCoords y → Bool,
        phase₁ r *
          ((𝔼 x₀ : zeroCoords y → Bool,
            polySign (polyDeriv p y) (splitByDir y (r, x₀)) : ℝ) : ℂ)‖
        ≤ ∑ r : oneCoords y → Bool,
            ‖phase₁ r *
              ((𝔼 x₀ : zeroCoords y → Bool,
                polySign (polyDeriv p y) (splitByDir y (r, x₀)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _r : oneCoords y → Bool, δ := by
          refine sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, hnorm_phase₁ r, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hbias r
    _ = δ * Fintype.card (oneCoords y → Bool) := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-! ### Proposition 45 (`\label{prop:derivative_e3}`, `corr_may17.tex:2201-2242`) -/

/-- Elementary symmetric polynomial `e^k(S)` restricted to a coordinate subset `S : Finset (Fin n)`
(`corr_may17.tex:2198-2200`). -/
def esymmOn {n : ℕ} (S : Finset (Fin n)) (k : ℕ) : BoolPoly n :=
  fun x ↦ ∑ A ∈ S.powersetCard k, monomial (ZMod 2) A x

theorem esymmOn_eq_choose_weight {n : ℕ} (S : Finset (Fin n)) (k : ℕ) (x : Cslib.BitString n) :
    esymmOn S k x = ((weight fun a : S ↦ x a.1).choose k : ZMod 2) := by
  have h := sum_powersetCard_monomial (R := ZMod 2) S k x
  rw [esymmOn, h]
  congr 2
  change #(S.filter fun i ↦ x i = true) = #(univ.filter fun a : S ↦ x a.1 = true)
  refine card_bij (fun i hi ↦ ⟨i, (mem_filter.mp hi).1⟩)
    (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  rintro ⟨i, hiS⟩ ha
  exact ⟨i, mem_filter.mpr ⟨hiS, (mem_filter.mp ha).2⟩, rfl⟩

/-- 1D binomial mod-2 identity powering Proposition 45 for all `w₁ ≤ W` and `w₀ : ℕ`! -/
private lemma choose_three_shift_zmod2 {W w₁ w₀ : ℕ} (hw₁ : w₁ ≤ W) :
    (((w₁ + w₀).choose 3 : ZMod 2) + ((W - w₁ + w₀).choose 3 : ZMod 2)) =
      match W % 4 with
      | 0 => (w₁ : ZMod 2) + (w₁ : ZMod 2) * (w₀ : ZMod 2)
      | 2 => (w₁ : ZMod 2) * (w₀ : ZMod 2) + (w₀ : ZMod 2)
      | 1 => (w₁.choose 2 : ZMod 2) + (w₀.choose 2 : ZMod 2)
      | _ => (w₁.choose 2 + w₁ : ZMod 2) + (w₀.choose 2 + w₀ : ZMod 2) + 1 := by
  -- Use Vandermonde `Nat.add_choose_eq`: `(a + b).choose 3 = ∑_{i=0}^3 a.choose i * b.choose (3 -
  -- i)`.
  have hvand2_nat : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      have h1 : (a + b).choose 1 = a + b := Nat.choose_one_right _
      rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ, ih, h1,
        Nat.choose_one_right]
      ring
  have hvand : ∀ a b : ℕ,
      ((a + b).choose 3 : ZMod 2) =
        (a.choose 3 : ZMod 2) + (a.choose 2 : ZMod 2) * (b : ZMod 2) +
          (a : ZMod 2) * (b.choose 2 : ZMod 2) + (b.choose 3 : ZMod 2) := by
    suffices hnat : ∀ a b : ℕ,
        (a + b).choose 3 = a.choose 3 + a.choose 2 * b + a * b.choose 2 + b.choose 3 from
      fun a b ↦ by rw [hnat a b]; push_cast; ring
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ, ih,
        hvand2_nat a b, Nat.choose_one_right]
      ring
  rw [hvand w₁ w₀, hvand (W - w₁) w₀]
  -- Simplify the `w₀.choose 3`, `w₀.choose 2`, and `w₀` coefficients in `ZMod 2`:
  have h1_sum : (w₁ : ZMod 2) + ((W - w₁ : ℕ) : ZMod 2) = (W : ZMod 2) := by
    rw [Nat.cast_sub hw₁]
    generalize (w₁ : ZMod 2) = u, (W : ZMod 2) = v
    revert u v; decide
  -- Vandermonde for `W.choose 2 = (w₁ + (W - w₁)).choose 2`:
  have hvand2 : (w₁.choose 2 : ZMod 2) + ((W - w₁).choose 2 : ZMod 2) =
      (W.choose 2 : ZMod 2) + ((W : ZMod 2) + 1) * (w₁ : ZMod 2) := by
    have hW2 : W.choose 2 = w₁.choose 2 + w₁ * (W - w₁) + (W - w₁).choose 2 := by
      rw [← hvand2_nat w₁ (W - w₁), Nat.add_sub_of_le hw₁]
    have hcast : (W.choose 2 : ZMod 2) =
        ((W - w₁).choose 2 : ZMod 2) + (w₁ : ZMod 2) * ((W - w₁ : ℕ) : ZMod 2) +
          (w₁.choose 2 : ZMod 2) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod 2) hW2
      push_cast at hc
      rw [hc]; ring
    rw [Nat.cast_sub hw₁] at hcast
    have hz2 : ∀ (c a b w u : ZMod 2), c = b + w * (u - w) + a →
        a + b = c + (u + 1) * w := by decide
    exact hz2 _ _ _ _ _ hcast
  have hlucas : ∀ m k : ℕ, k < 4 → ((m.choose k : ZMod 2)) = (((m % 4).choose k : ZMod 2)) := by
    intro m k hk
    have hmod2 : m.choose k % 2 = (m % 4).choose k % 2 :=
      (choose_mod_pow_prime_eq (δ := 2) Nat.prime_two hk m).symm
    exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod2
  have hsub_mod4 : (W - w₁) % 4 = (W % 4 + 4 - w₁ % 4) % 4 := by omega
  have hchoose3_sum : (w₁.choose 3 : ZMod 2) + ((W - w₁).choose 3 : ZMod 2) =
      match W % 4 with
      | 0 => (w₁ : ZMod 2)
      | 2 => 0
      | 1 => (w₁.choose 2 : ZMod 2)
      | _ => (w₁.choose 2 + w₁ : ZMod 2) + 1 := by
    have hw₁_cast : (w₁ : ZMod 2) = ((w₁ % 4 : ℕ) : ZMod 2) := by
      rw [ZMod.natCast_eq_natCast_iff']
      omega
    rw [hlucas w₁ 3 (by decide), hlucas (W - w₁) 3 (by decide), hsub_mod4,
      hlucas w₁ 2 (by decide), hw₁_cast]
    have hW4 : W % 4 < 4 := Nat.mod_lt W (by decide)
    have hw4 : w₁ % 4 < 4 := Nat.mod_lt w₁ (by decide)
    interval_cases W % 4 <;> interval_cases w₁ % 4 <;> decide
  have hW_choose2 : (W.choose 2 : ZMod 2) =
      match W % 4 with
      | 0 => 0
      | 1 => 0
      | _ => 1 := by
    rw [hlucas W 2 (by decide)]
    have hW4 : W % 4 < 4 := Nat.mod_lt W (by decide)
    interval_cases W % 4 <;> decide
  have hW_cast : (W : ZMod 2) = ((W % 4 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff']; omega
  -- Combine all 4 pieces!
  have hrearr :
      ((w₁.choose 3 : ZMod 2) + (w₁.choose 2 : ZMod 2) * (w₀ : ZMod 2) +
        (w₁ : ZMod 2) * (w₀.choose 2 : ZMod 2) + (w₀.choose 3 : ZMod 2)) +
      (((W - w₁).choose 3 : ZMod 2) + ((W - w₁).choose 2 : ZMod 2) * (w₀ : ZMod 2) +
        ((W - w₁ : ℕ) : ZMod 2) * (w₀.choose 2 : ZMod 2) + (w₀.choose 3 : ZMod 2)) =
      ((w₁.choose 3 : ZMod 2) + ((W - w₁).choose 3 : ZMod 2)) +
        ((w₁.choose 2 : ZMod 2) + ((W - w₁).choose 2 : ZMod 2)) * (w₀ : ZMod 2) +
        ((w₁ : ZMod 2) + ((W - w₁ : ℕ) : ZMod 2)) * (w₀.choose 2 : ZMod 2) +
        ((w₀.choose 3 : ZMod 2) + (w₀.choose 3 : ZMod 2)) := by ring
  rw [hrearr, CharTwo.add_self_eq_zero, add_zero, h1_sum, hvand2, hchoose3_sum, hW_choose2,
    hW_cast]
  generalize (w₁ : ZMod 2) = a, (w₀ : ZMod 2) = b,
    (w₁.choose 2 : ZMod 2) = c, (w₀.choose 2 : ZMod 2) = d
  have hW4 : W % 4 < 4 := Nat.mod_lt W (by decide)
  interval_cases W % 4 <;> (revert a b c d; decide)

/-- **Proposition 45** (`corr_may17.tex:2201-2222`):
exact characterization of the directional derivative `polyDeriv (e3 n) y` across `V_1 = oneCoords y`
and `V_0 = zeroCoords y` according to `weight y % 4`:
1. `weight y % 4 = 0`: `e^1(V_1) + e^1(V_1) * e^1(V_0)`,
2. `weight y % 4 = 2`: `e^1(V_1) * e^1(V_0) + e^1(V_0)`,
3. `weight y % 4 = 1`: `e^2(V_1) + e^2(V_0)`,
4. `weight y % 4 = 3`: `(e^2 + e^1)(V_1) + (e^2 + e^1)(V_0) + 1`. -/
theorem polyDeriv_e3_eq {n : ℕ} (y x : Cslib.BitString n) :
    let V₁ := oneCoords y
    let V₀ := zeroCoords y
    polyDeriv (e3 n) y x =
      match weight y % 4 with
      | 0 => esymmOn V₁ 1 x + esymmOn V₁ 1 x * esymmOn V₀ 1 x
      | 2 => esymmOn V₁ 1 x * esymmOn V₀ 1 x + esymmOn V₀ 1 x
      | 1 => esymmOn V₁ 2 x + esymmOn V₀ 2 x
      | _ => (esymmOn V₁ 2 x + esymmOn V₁ 1 x) + (esymmOn V₀ 2 x + esymmOn V₀ 1 x) + 1 := by
  intro V₁ V₀
  set w₁ := weight fun a : V₁ ↦ x a.1
  set w₀ := weight fun b : V₀ ↦ x b.1
  have hw₁_le : w₁ ≤ weight y := by
    dsimp only [w₁, weight]
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_coe]; rfl)
  -- Show `weight x = w₁ + w₀` and `weight (x + y) = (weight y - w₁) + w₀`!
  have hwx : weight x = w₁ + w₀ := by
    rw [weight_eq_sum_toNat, ← sum_sdiff (subset_univ V₁)]
    have hV₀ : univ \ V₁ = V₀ := by
      ext i; simp only [mem_sdiff, mem_univ, true_and, V₁, V₀, oneCoords, zeroCoords, mem_filter]
      cases y i <;> simp
    rw [hV₀, add_comm]
    congr 1
    · dsimp only [w₁]; rw [weight_eq_sum_toNat, ← sum_attach V₁ (fun i ↦ (x i).toNat)]; rfl
    · dsimp only [w₀]; rw [weight_eq_sum_toNat, ← sum_attach V₀ (fun i ↦ (x i).toNat)]; rfl
  have hwxy : weight (x + y) = weight y - w₁ + w₀ := by
    rw [weight_eq_sum_toNat, ← sum_sdiff (subset_univ V₁)]
    have hV₀ : univ \ V₁ = V₀ := by
      ext i; simp only [mem_sdiff, mem_univ, true_and, V₁, V₀, oneCoords, zeroCoords, mem_filter]
      cases y i <;> simp
    rw [hV₀, add_comm]
    congr 1
    · -- On `V₁` (`y i = true`), `(x i + true).toNat = 1 - (x i).toNat`!
      have hflip : (∑ i ∈ V₁, ((x + y) i).toNat) + w₁ = weight y := by
        dsimp only [w₁]
        rw [weight_eq_sum_toNat, ← sum_attach V₁ (fun i ↦ ((x + y) i).toNat),
          attach_eq_univ, ← sum_add_distrib]
        have h1 : ∀ a : V₁, ((x + y) a.1).toNat + (x a.1).toNat = 1 := fun a ↦ by
          have hy : y a.1 = true := (mem_filter.mp a.2).2
          simp only [Pi.add_apply, hy]
          cases x a.1 <;> rfl
        rw [sum_congr rfl fun a _ ↦ h1 a, sum_const, card_univ, Fintype.card_coe,
          smul_eq_mul, mul_one, card_oneCoords]
      omega
    · dsimp only [w₀]
      rw [weight_eq_sum_toNat, ← sum_attach V₀ (fun i ↦ ((x + y) i).toNat), attach_eq_univ]
      refine sum_congr rfl fun b _ ↦ ?_
      have hy : y b.1 = false := (mem_filter.mp b.2).2
      simp only [Pi.add_apply, hy]
      cases x b.1 <;> rfl
  rw [polyDeriv_apply, e3_eq_choose, e3_eq_choose, hwx, hwxy,
    choose_three_shift_zmod2 hw₁_le]
  simp only [esymmOn_eq_choose_weight, Nat.choose_one_right]
  rfl

/-! ### Lemmas 41 & 42 -/

/-- Unified sharp bound on `‖c_y(e^3 + q)‖` for any quadratic polynomial `q` (including `q = 0`,
i.e. `e^3`) (`corr_may17.tex:2104-2124, 2244-2301`):
1. If `Even (weight y)` and `weight y < n`, then
   `‖c_y(e^3 + q)‖ ≤ (|sin φ| ^ weight y + |cos φ| ^ weight y) / 2`.
2. If `Odd (weight y)`, then
   `‖c_y(e^3 + q)‖ ≤ 2 ^ (-((n - weight y : ℕ) : ℝ - 1) / 2)`. -/
theorem norm_contrib_e3_add_quadratic_le {n : ℕ} (φ : ℝ) {q : BoolPoly n}
    (hq : IsQuadraticPoly n q) (y : Cslib.BitString n) :
    (Even (weight y) → weight y < n →
      ‖contrib n φ (e3 n + q) y‖ ≤ (|Real.sin φ| ^ weight y + |Real.cos φ| ^ weight y) / 2) ∧
    (Odd (weight y) →
      ‖contrib n φ (e3 n + q) y‖ ≤ (2 : ℝ) ^ (-(((n - weight y : ℕ) : ℝ) - 1) / 2)) := by
  classical
  -- Note `q_y := polyDeriv q y` is affine-linear (`IsLinearPoly n q_y`), so by
  -- `linearPoly_eq_const_add_sum_support`, `q_y x = c₀ + ∑_{i ∈ T_q} x_i`!
  have hqy_lin : IsLinearPoly n (polyDeriv q y) := isDegreeLE_polyDeriv hq y
  let T_q := univ.filter fun i : Fin n ↦ polyDeriv q y (singleBit i) + polyDeriv q y 0 = 1
  have hqy_eq : ∀ x : Cslib.BitString n,
      polyDeriv q y x = polyDeriv q y 0 + ∑ i ∈ T_q, bitVal (ZMod 2) (x i) :=
    linearPoly_eq_const_add_sum_support hqy_lin
  set V₁ := oneCoords y
  set V₀ := zeroCoords y
  constructor
  · -- Case 1: `Even (weight y)` and `weight y < n` (`1 ≤ #V₀`).
    intro hev hlt
    have hV₀_pos : 1 ≤ #V₀ := by rw [card_zeroCoords]; omega
    -- Split `T_q` into `T₁ := T_q ∩ V₁` and `T₀ := T_q ∩ V₀`!
    let u₀ : (V₀ → Bool) → ZMod 2 := fun x₀ ↦
      ∑ b : V₀, (if b.1 ∈ T_q then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (x₀ b)
    let u₁ : (V₁ → Bool) → ZMod 2 := fun x₁ ↦
      ∑ a : V₁, (if a.1 ∈ T_q then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (x₁ a)
    have hqy_split : ∀ (r : V₁ → Bool) (x₀ : V₀ → Bool),
        polyDeriv q y (splitByDir y (r, x₀)) = polyDeriv q y 0 + u₁ r + u₀ x₀ := by
      intro r x₀
      rw [hqy_eq (splitByDir y (r, x₀))]
      have hpart_V : (univ : Finset (Fin n)) = V₁ ∪ V₀ := by
        ext i; simp [V₁, V₀, oneCoords, zeroCoords]
      have hdisj_V : Disjoint V₁ V₀ := by
        rw [disjoint_left]; intro i h1 h0
        have e1 := (mem_filter.mp h1).2; have e0 := (mem_filter.mp h0).2
        rw [e1] at e0; cases e0
      have hsum_T : (∑ i ∈ T_q, bitVal (ZMod 2) (splitByDir y (r, x₀) i)) = u₁ r + u₀ x₀ := by
        have hrew : (∑ i ∈ T_q, bitVal (ZMod 2) (splitByDir y (r, x₀) i)) =
            ∑ i : Fin n, (if i ∈ T_q then (1 : ZMod 2) else 0) *
              bitVal (ZMod 2) (splitByDir y (r, x₀) i) := by
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [hrew, hpart_V, sum_union hdisj_V, ← sum_attach V₁, ← sum_attach V₀]
        congr 1
        · refine sum_congr rfl fun a _ ↦ ?_
          have hy : y a.1 = true := (mem_filter.mp a.2).2
          simp [splitByDir, hy]; rfl
        · refine sum_congr rfl fun b _ ↦ ?_
          have hy : ¬ y b.1 = true := by rw [(mem_filter.mp b.2).2]; decide
          simp [splitByDir, hy]; rfl
      rw [hsum_T]; ring
    -- Since `Even (weight y)`, `weight y % 4 = 0 ∨ weight y % 4 = 2`!
    have hmod4 : weight y % 4 = 0 ∨ weight y % 4 = 2 := by
      rcases hev with ⟨k, hk⟩; omega
    -- Check whether `u₀` is `0` or `e^1(V₀)` (`fun x₀ ↦ (weight x₀ : ZMod 2)`)!
    let S₀ : Finset V₀ := univ.filter fun b : V₀ ↦ b.1 ∈ T_q
    by_cases hS₀_trivial : S₀ = ∅ ∨ S₀ = univ
    · -- `u₀ x₀ = 0` or `(weight x₀ : ZMod 2)`: switch to `x₀` outer, `r : V₁ → Bool` inner!
      -- First prove the inner `V₁` correlation bound: for any `c_const : ZMod 2` and `B ⊆ V₁`,
      -- `‖𝔼 r : V₁ → Bool, (-1)^(c_const + ∑_{a ∈ B} r a) * phase(r)‖ = |sin φ|^#B * |cos
      -- φ|^(weight y - #B)`!
      have hinner_norm : ∀ (c₀ : ZMod 2) (B : Finset V₁),
          ‖𝔼 r : V₁ → Bool,
              ((-1 : ℂ) ^ (c₀ + ∑ a ∈ B, bitVal (ZMod 2) (r a)).val) *
                Complex.exp ((φ : ℂ) * Complex.I *
                  ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
                    (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ)))‖ =
            |Real.sin φ| ^ #B * |Real.cos φ| ^ (weight y - #B) := by
        intro c₀ B
        -- Each coordinate `a : V₁` contributes `(r a).toNat - (1 - (r a).toNat)` to `w(x) - w(x +
        -- y)`!
        have hw_diff : ∀ r : V₁ → Bool,
            ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
              (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ)) =
              ∑ a : V₁, ((r a).toNat - ((r a + true).toNat) : ℂ) := by
          intro r
          rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
          push_cast
          rw [← sum_sub_distrib]
          have hpart_V : (univ : Finset (Fin n)) = V₁ ∪ V₀ := by
            ext i; simp [V₁, V₀, oneCoords, zeroCoords]
          have hdisj_V : Disjoint V₁ V₀ := by
            rw [disjoint_left]; intro i h1 h0
            have e1 := (mem_filter.mp h1).2; have e0 := (mem_filter.mp h0).2
            rw [e1] at e0; cases e0
          rw [hpart_V, sum_union hdisj_V]
          have hV₀_zero : (∑ i ∈ V₀,
              (((splitByDir y (r, fun _ ↦ false) i).toNat : ℂ) -
                (((splitByDir y (r, fun _ ↦ false) + y) i).toNat : ℂ))) = 0 := by
            refine sum_eq_zero fun i hi ↦ ?_
            have hyf : y i = false := (mem_filter.mp hi).2
            simp [splitByDir, hyf]
          rw [hV₀_zero, add_zero, ← sum_attach V₁]
          refine sum_congr rfl fun a _ ↦ ?_
          have hyt : y a.1 = true := (mem_filter.mp a.2).2
          simp [splitByDir, hyt]; rfl
        have hterm : ∀ r : V₁ → Bool,
            ((-1 : ℂ) ^ (c₀ + ∑ a ∈ B, bitVal (ZMod 2) (r a)).val) *
              Complex.exp ((φ : ℂ) * Complex.I *
                ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
                  (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ))) =
            ((-1 : ℂ) ^ c₀.val) *
              ∏ a : V₁,
                ((-1 : ℂ) ^ ((if a ∈ B then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (r a)).val) *
                  Complex.exp ((φ : ℂ) * Complex.I *
                    (((r a).toNat : ℂ) - (((r a + true).toNat : ℂ)))) := by
          intro r
          rw [zmod2_neg_one_pow_add, hw_diff r, mul_sum, Complex.exp_sum, mul_assoc]
          congr 1
          have hrew_B : (∑ a ∈ B, bitVal (ZMod 2) (r a)) =
              ∑ a : V₁, (if a ∈ B then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (r a) := by
            simp_rw [ite_mul, one_mul, zero_mul]
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
          have hsum_pow : ∀ s : Finset V₁,
              (-1 : ℂ) ^ (∑ a ∈ s, (if a ∈ B then (1 : ZMod 2) else 0) *
                bitVal (ZMod 2) (r a)).val =
                ∏ a ∈ s, (-1 : ℂ) ^ ((if a ∈ B then (1 : ZMod 2) else 0) *
                  bitVal (ZMod 2) (r a)).val := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zmod2_neg_one_pow_add, ih]
          rw [hrew_B, hsum_pow univ, ← prod_mul_distrib]
        simp_rw [hterm]
        rw [← mul_expect,
          ← Fintype.prod_expect
            (fun a : V₁ ↦ fun b : Bool ↦
              ((-1 : ℂ) ^ ((if a ∈ B then (1 : ZMod 2) else 0) * bitVal (ZMod 2) b).val) *
                Complex.exp ((φ : ℂ) * Complex.I * ((b.toNat : ℂ) - ((b + true).toNat : ℂ)))),
          norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
        -- Evaluate each Boolean coordinate expectation directly!
        have hcf : ∀ a : V₁,
            ‖𝔼 b : Bool,
                ((-1 : ℂ) ^ ((if a ∈ B then (1 : ZMod 2) else 0) * bitVal (ZMod 2) b).val) *
                  Complex.exp ((φ : ℂ) * Complex.I * ((b.toNat : ℂ) - ((b + true).toNat : ℂ)))‖ =
              if a ∈ B then |Real.sin φ| else |Real.cos φ| := fun a ↦ by
          rw [Fintype.expect_bool]
          have hfb : (false + true : Bool) = true := rfl
          have htb : (true + true : Bool) = false := rfl
          by_cases ha : a ∈ B
          · simp only [ha, ↓reduceIte, one_mul, bitVal_false, ZMod.val_zero, pow_zero,
              Bool.toNat_false, CharP.cast_eq_zero, hfb, Bool.toNat_true, Nat.cast_one, zero_sub,
              mul_neg, mul_one, bitVal_true, show (1 : ZMod 2).val = 1 from rfl, pow_one,
              neg_one_mul, htb, sub_zero]
            have hsin : (Complex.exp (-((φ : ℂ) * Complex.I)) +
                -Complex.exp ((φ : ℂ) * Complex.I)) / 2 = -(Real.sin φ : ℂ) * Complex.I := by
              rw [Complex.ofReal_sin, Complex.sin, neg_mul]
              field_simp [Complex.I_ne_zero]
              linear_combination (Complex.exp (-((φ : ℂ) * Complex.I)) -
                Complex.exp ((φ : ℂ) * Complex.I)) * Complex.I_mul_I
            rw [hsin, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
              mul_one]
          · simp only [ha, ↓reduceIte, zero_mul, ZMod.val_zero, pow_zero, one_mul,
              Bool.toNat_false, CharP.cast_eq_zero, hfb, Bool.toNat_true, Nat.cast_one, zero_sub,
              mul_neg, mul_one, htb, sub_zero]
            have hcos : (Complex.exp (-((φ : ℂ) * Complex.I)) +
                Complex.exp ((φ : ℂ) * Complex.I)) / 2 = (Real.cos φ : ℂ) := by
              rw [Complex.ofReal_cos, Complex.cos, neg_mul]; ring
            rw [hcos, Complex.norm_real, Real.norm_eq_abs]
        simp_rw [hcf]
        rw [← prod_sdiff (subset_univ B), mul_comm]
        have hp1 : (∏ a ∈ B, (if a ∈ B then |Real.sin φ| else |Real.cos φ|)) =
            |Real.sin φ| ^ #B := by
          rw [prod_congr rfl fun a ha ↦ ite_eq_left ha, prod_const]
        have hp2 : (∏ a ∈ univ \ B, (if a ∈ B then |Real.sin φ| else |Real.cos φ|)) =
            |Real.cos φ| ^ (weight y - #B) := by
          rw [prod_congr rfl fun a ha ↦ ite_eq_right (mem_sdiff.mp ha).2, prod_const]
          have hc : #(univ \ B) + #B = weight y := by
            have := card_sdiff_add_card_eq_card (subset_univ B)
            rwa [card_univ, Fintype.card_coe, card_oneCoords] at this
          congr 1; omega
        rw [hp1, hp2]
      -- Rearrangement inequality: `|σ|^k |γ|^(W-k) + |σ|^(W-k) |γ|^k ≤ |σ|^W + |γ|^W` for `k ≤ W`!
      have hrearr_pow : ∀ k ≤ weight y,
          |Real.sin φ| ^ k * |Real.cos φ| ^ (weight y - k) +
            |Real.sin φ| ^ (weight y - k) * |Real.cos φ| ^ k ≤
          |Real.sin φ| ^ weight y + |Real.cos φ| ^ weight y := by
        intro k hk
        have hfactor : |Real.sin φ| ^ weight y + |Real.cos φ| ^ weight y -
            (|Real.sin φ| ^ k * |Real.cos φ| ^ (weight y - k) +
              |Real.sin φ| ^ (weight y - k) * |Real.cos φ| ^ k) =
            (|Real.sin φ| ^ k - |Real.cos φ| ^ k) *
              (|Real.sin φ| ^ (weight y - k) - |Real.cos φ| ^ (weight y - k)) := by
          have hk_add : k + (weight y - k) = weight y := Nat.add_sub_of_le hk
          have hps : |Real.sin φ| ^ weight y =
              |Real.sin φ| ^ k * |Real.sin φ| ^ (weight y - k) := by rw [← pow_add, hk_add]
          have hpc : |Real.cos φ| ^ weight y =
              |Real.cos φ| ^ k * |Real.cos φ| ^ (weight y - k) := by rw [← pow_add, hk_add]
          rw [hps, hpc]; ring
        have hprod_nn : 0 ≤ (|Real.sin φ| ^ k - |Real.cos φ| ^ k) *
            (|Real.sin φ| ^ (weight y - k) - |Real.cos φ| ^ (weight y - k)) := by
          rcases le_total |Real.cos φ| |Real.sin φ| with hle | hle
          · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hle k))
              (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hle _))
          · exact mul_nonneg_of_nonpos_of_nonpos
              (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) hle k))
              (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) hle _))
        linarith
      -- Swap expectation in `contrib n φ (e3 n + q) y` to `𝔼 x₀ : V₀ → Bool, 𝔼 r : V₁ → Bool, ...`!
      rw [contrib_eq_expect, ← Fintype.expect_equiv (splitByDir y) _ _ (fun _ ↦ rfl),
        Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type_right, Fintype.card_prod,
        Nat.cast_mul, ← div_div, sum_div]
      simp_rw [← Fintype.expect_eq_sum_div_card]
      -- Note `#{x₀ : V₀ → Bool | Even (weight x₀)} = #{x₀ : V₀ → Bool | Odd (weight x₀)} = 2 ^ (#V₀
      -- - 1)`
      -- since `1 ≤ #V₀` (`sum_filter_even_weight_pow 1 = sum_filter_odd_weight_pow 1`)!
      have hcard_even_V₀ : (#(univ.filter fun x₀ : V₀ → Bool ↦ Even (weight x₀)) : ℝ) =
          (Fintype.card (V₀ → Bool) : ℝ) / 2 := by
        have h := sum_filter_even_weight_pow (ι := V₀) (1 : ℝ)
        simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, sub_self] at h
        rw [zero_pow (by rw [Fintype.card_coe]; omega), add_zero] at h
        have h11 : (1 + 1 : ℝ) = 2 := by norm_num
        rw [h11] at h
        rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
        exact h
      have hcard_odd_V₀ : (#(univ.filter fun x₀ : V₀ → Bool ↦ ¬Even (weight x₀)) : ℝ) =
          (Fintype.card (V₀ → Bool) : ℝ) / 2 := by
        have hpart := card_filter_add_card_filter_not (p := fun x₀ : V₀ → Bool ↦ Even (weight x₀))
          (s := univ)
        rw [card_univ] at hpart
        have hc : (#(univ.filter fun x₀ : V₀ → Bool ↦ Even (weight x₀)) : ℝ) +
            (#(univ.filter fun x₀ : V₀ → Bool ↦ ¬Even (weight x₀)) : ℝ) =
            (Fintype.card (V₀ → Bool) : ℝ) := by exact_mod_cast hpart
        linarith
      -- For each `x₀ : V₀ → Bool`, `(e3 n + q)_y (splitByDir y (r, x₀))` as a function of `r` is
      -- `c(x₀) + ∑_{a ∈ B(parity(w(x₀)))} r a` where `B_even` and `B_odd` are COMPLEMENTS in `V₁`!
      let B₁ : Finset V₁ := univ.filter fun a : V₁ ↦ a.1 ∈ T_q
      have hB₁_le : #B₁ ≤ weight y :=
        (card_le_univ B₁).trans_eq (by rw [Fintype.card_coe, card_oneCoords])
      have hB₁c_card : #(univ \ B₁) = weight y - #B₁ := by
        have hc := card_sdiff_add_card_eq_card (subset_univ B₁)
        rw [card_univ, Fintype.card_coe, card_oneCoords] at hc; omega
      have hphase_x₀ : ∀ (r : V₁ → Bool) (x₀ : V₀ → Bool),
          Complex.exp ((φ : ℂ) * Complex.I *
            ((weight (splitByDir y (r, x₀)) : ℂ) -
              (weight (splitByDir y (r, x₀) + y) : ℂ))) =
          Complex.exp ((φ : ℂ) * Complex.I *
            ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
              (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ))) := by
        intro r x₀
        congr 2
        rw [weight_eq_sum_toNat, weight_eq_sum_toNat, weight_eq_sum_toNat, weight_eq_sum_toNat]
        push_cast; rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hyi : y i = true
        · simp [splitByDir, hyi]
        · have hyf : y i = false := Bool.eq_false_iff.mpr hyi
          have hadd : ∀ b : Bool, b + false = b := by decide
          simp only [Pi.add_apply, hyf, hadd, sub_self]
      have hpt_x₀ : ∀ x₀ : V₀ → Bool,
          ‖𝔼 r : V₁ → Bool,
              polySignC (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀)) *
                Complex.exp ((φ : ℂ) * Complex.I *
                  ((weight (splitByDir y (r, x₀)) : ℂ) -
                    (weight (splitByDir y (r, x₀) + y) : ℂ)))‖ =
            if (weight y % 4 = 0 ∧ Even (weight x₀)) ∨ (weight y % 4 = 2 ∧ ¬Even (weight x₀)) then
              |Real.sin φ| ^ (weight y - #B₁) * |Real.cos φ| ^ #B₁
            else
              |Real.sin φ| ^ #B₁ * |Real.cos φ| ^ (weight y - #B₁) := by
        intro x₀
        simp_rw [hphase_x₀ _ x₀]
        -- Simplify `polyDeriv (e3 n + q) y (splitByDir y (r, x₀))`!
        have he1_V₁ : ∀ r : V₁ → Bool,
            esymmOn (oneCoords y) 1 (splitByDir y (r, x₀)) =
              ∑ a : V₁, bitVal (ZMod 2) (r a) := fun r ↦ by
          rw [esymmOn_eq_choose_weight, Nat.choose_one_right, weight_eq_sum_toNat, Nat.cast_sum]
          refine sum_congr rfl fun a _ ↦ ?_
          have hyt : y a.1 = true := (mem_filter.mp a.2).2
          simp only [splitByDir, Equiv.coe_fn_mk, hyt, ↓reduceDIte]
          cases r a <;> rfl
        have he1_V₀ : ∀ r : V₁ → Bool,
            esymmOn (zeroCoords y) 1 (splitByDir y (r, x₀)) =
              (weight x₀ : ZMod 2) := fun r ↦ by
          rw [esymmOn_eq_choose_weight, Nat.choose_one_right]
          congr 1; congr 1; funext b
          have hnot : ¬ y b.1 = true := by rw [(mem_filter.mp b.2).2]; decide
          simp only [splitByDir, Equiv.coe_fn_mk, hnot]
          exact congrArg x₀ (Subtype.ext rfl)
        have hu₁_sum : ∀ r : V₁ → Bool, u₁ r = ∑ a ∈ B₁, bitVal (ZMod 2) (r a) := fun r ↦ by
          dsimp only [u₁, B₁]
          rw [sum_filter]
          refine sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a.1 ∈ T_q <;> simp [ha]
        have hu₁_add_all : ∀ r : V₁ → Bool,
            (∑ a : V₁, bitVal (ZMod 2) (r a)) + u₁ r =
              ∑ a ∈ univ \ B₁, bitVal (ZMod 2) (r a) := fun r ↦ by
          rw [hu₁_sum r, ← sum_sdiff (subset_univ B₁)]
          have : ∀ a b : ZMod 2, (a + b) + b = a := fun a b ↦ by
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          exact this _ _
        -- Check the two parity branches!
        by_cases hcond : (weight y % 4 = 0 ∧ Even (weight x₀)) ∨
            (weight y % 4 = 2 ∧ ¬Even (weight x₀))
        · rw [ite_eq_left hcond]
          have hderiv_form : ∃ c₀ : ZMod 2, ∀ r : V₁ → Bool,
              polyDeriv (e3 n + q) y (splitByDir y (r, x₀)) =
                c₀ + ∑ a ∈ univ \ B₁, bitVal (ZMod 2) (r a) := by
            refine ⟨(if weight y % 4 = 2 then (weight x₀ : ZMod 2) else 0) +
              polyDeriv q y 0 + u₀ x₀, fun r ↦ ?_⟩
            rw [polyDeriv_add, Pi.add_apply, polyDeriv_e3_eq, hqy_split r x₀]
            rcases hcond with ⟨hm0, hevx₀⟩ | ⟨hm2, hoddx₀⟩
            · have hw0 : (weight x₀ : ZMod 2) = 0 := by
                rcases hevx₀ with ⟨k, hk⟩; rw [hk]; push_cast; exact CharTwo.add_self_eq_zero _
              simp only [hm0, he1_V₁ r, he1_V₀ r, hw0, mul_zero, add_zero, Nat.reduceEqDiff,
                ↓reduceIte, zero_add]
              rw [← hu₁_add_all r]; ring
            · have hw1 : (weight x₀ : ZMod 2) = 1 := by
                rcases Nat.not_even_iff_odd.mp hoddx₀ with ⟨k, hk⟩
                rw [hk, two_mul]
                push_cast
                rw [CharTwo.add_self_eq_zero, zero_add]
              simp only [hm2, he1_V₁ r, he1_V₀ r, hw1, mul_one, ↓reduceIte]
              rw [← hu₁_add_all r]; ring
          obtain ⟨c₀, hc₀⟩ := hderiv_form
          have hcongr : (𝔼 r : V₁ → Bool,
              polySignC (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀)) *
                Complex.exp ((φ : ℂ) * Complex.I *
                  ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
                    (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ)))) =
              𝔼 r : V₁ → Bool,
                ((-1 : ℂ) ^ (c₀ + ∑ a ∈ univ \ B₁, bitVal (ZMod 2) (r a)).val) *
                  Complex.exp ((φ : ℂ) * Complex.I *
                    ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
                      (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ))) := by
            refine expect_congr rfl fun r _ ↦ ?_
            rw [polySignC_apply, hc₀ r]
          rw [hcongr, hinner_norm c₀ (univ \ B₁), hB₁c_card, Nat.sub_sub_self hB₁_le]
        · rw [ite_eq_right hcond]
          have hderiv_form : ∃ c₀ : ZMod 2, ∀ r : V₁ → Bool,
              polyDeriv (e3 n + q) y (splitByDir y (r, x₀)) =
                c₀ + ∑ a ∈ B₁, bitVal (ZMod 2) (r a) := by
            refine ⟨(if weight y % 4 = 2 then (weight x₀ : ZMod 2) else 0) +
              polyDeriv q y 0 + u₀ x₀, fun r ↦ ?_⟩
            rw [polyDeriv_add, Pi.add_apply, polyDeriv_e3_eq, hqy_split r x₀]
            rcases hmod4 with hm0 | hm2
            · have hoddx₀ : ¬Even (weight x₀) := fun hev0 ↦ hcond (Or.inl ⟨hm0, hev0⟩)
              have hw1 : (weight x₀ : ZMod 2) = 1 := by
                rcases Nat.not_even_iff_odd.mp hoddx₀ with ⟨k, hk⟩
                rw [hk, two_mul]
                push_cast
                rw [CharTwo.add_self_eq_zero, zero_add]
              simp only [hm0, he1_V₁ r, he1_V₀ r, hw1, mul_one, CharTwo.add_self_eq_zero,
                zero_add, Nat.reduceEqDiff, ↓reduceIte]
              rw [← hu₁_sum r]; ring
            · have hevx₀ : Even (weight x₀) := by
                by_contra hnot; exact hcond (Or.inr ⟨hm2, hnot⟩)
              have hw0 : (weight x₀ : ZMod 2) = 0 := by
                rcases hevx₀ with ⟨k, hk⟩; rw [hk]; push_cast; exact CharTwo.add_self_eq_zero _
              simp only [hm2, he1_V₁ r, he1_V₀ r, hw0, mul_zero, add_zero, ↓reduceIte, zero_add]
              rw [← hu₁_sum r]; ring
          obtain ⟨c₀, hc₀⟩ := hderiv_form
          have hcongr : (𝔼 r : V₁ → Bool,
              polySignC (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀)) *
                Complex.exp ((φ : ℂ) * Complex.I *
                  ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
                    (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ)))) =
              𝔼 r : V₁ → Bool,
                ((-1 : ℂ) ^ (c₀ + ∑ a ∈ B₁, bitVal (ZMod 2) (r a)).val) *
                  Complex.exp ((φ : ℂ) * Complex.I *
                    ((weight (splitByDir y (r, fun _ ↦ false)) : ℂ) -
                      (weight (splitByDir y (r, fun _ ↦ false) + y) : ℂ))) := by
            refine expect_congr rfl fun r _ ↦ ?_
            rw [polySignC_apply, hc₀ r]
          rw [hcongr, hinner_norm c₀ B₁]
      -- Triangle inequality over `x₀ : V₀ → Bool`!
      dsimp only [V₁, V₀] at hpt_x₀ hcard_even_V₀ hcard_odd_V₀
      rw [Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
        div_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ?_
      simp_rw [hpt_x₀]
      rw [← sum_filter_add_sum_filter_not univ (fun x₀ : V₀ → Bool ↦ Even (weight x₀))]
      rcases hmod4 with hm0 | hm2
      · have h1 : (∑ x₀ ∈ univ.filter (fun x₀ : V₀ → Bool ↦ Even (weight x₀)),
            if (weight y % 4 = 0 ∧ Even (weight x₀)) ∨ (weight y % 4 = 2 ∧ ¬Even (weight x₀)) then
              |Real.sin φ| ^ (weight y - #B₁) * |Real.cos φ| ^ #B₁
            else |Real.sin φ| ^ #B₁ * |Real.cos φ| ^ (weight y - #B₁)) =
            ((Fintype.card (V₀ → Bool) : ℝ) / 2) *
              (|Real.sin φ| ^ (weight y - #B₁) * |Real.cos φ| ^ #B₁) := by
          rw [sum_congr rfl fun x₀ hx₀ ↦ ite_eq_left (Or.inl ⟨hm0, (mem_filter.mp hx₀).2⟩),
            sum_const, nsmul_eq_mul, hcard_even_V₀]
        have h2 : (∑ x₀ ∈ univ.filter (fun x₀ : V₀ → Bool ↦ ¬Even (weight x₀)),
            if (weight y % 4 = 0 ∧ Even (weight x₀)) ∨ (weight y % 4 = 2 ∧ ¬Even (weight x₀)) then
              |Real.sin φ| ^ (weight y - #B₁) * |Real.cos φ| ^ #B₁
            else |Real.sin φ| ^ #B₁ * |Real.cos φ| ^ (weight y - #B₁)) =
            ((Fintype.card (V₀ → Bool) : ℝ) / 2) *
              (|Real.sin φ| ^ #B₁ * |Real.cos φ| ^ (weight y - #B₁)) := by
          rw [sum_congr rfl fun x₀ hx₀ ↦ ite_eq_right (by
              rw [hm0]; simp [(mem_filter.mp hx₀).2]),
            sum_const, nsmul_eq_mul, hcard_odd_V₀]
        rw [h1, h2]
        nlinarith [hrearr_pow #B₁ hB₁_le, (by positivity : (0 : ℝ) < Fintype.card (V₀ → Bool))]
      · have h1 : (∑ x₀ ∈ univ.filter (fun x₀ : V₀ → Bool ↦ Even (weight x₀)),
            if (weight y % 4 = 0 ∧ Even (weight x₀)) ∨ (weight y % 4 = 2 ∧ ¬Even (weight x₀)) then
              |Real.sin φ| ^ (weight y - #B₁) * |Real.cos φ| ^ #B₁
            else |Real.sin φ| ^ #B₁ * |Real.cos φ| ^ (weight y - #B₁)) =
            ((Fintype.card (V₀ → Bool) : ℝ) / 2) *
              (|Real.sin φ| ^ #B₁ * |Real.cos φ| ^ (weight y - #B₁)) := by
          rw [sum_congr rfl fun x₀ hx₀ ↦ ite_eq_right (by
              rw [hm2]; simp [(mem_filter.mp hx₀).2]),
            sum_const, nsmul_eq_mul, hcard_even_V₀]
        have h2 : (∑ x₀ ∈ univ.filter (fun x₀ : V₀ → Bool ↦ ¬Even (weight x₀)),
            if (weight y % 4 = 0 ∧ Even (weight x₀)) ∨ (weight y % 4 = 2 ∧ ¬Even (weight x₀)) then
              |Real.sin φ| ^ (weight y - #B₁) * |Real.cos φ| ^ #B₁
            else |Real.sin φ| ^ #B₁ * |Real.cos φ| ^ (weight y - #B₁)) =
            ((Fintype.card (V₀ → Bool) : ℝ) / 2) *
              (|Real.sin φ| ^ (weight y - #B₁) * |Real.cos φ| ^ #B₁) := by
          rw [sum_congr rfl fun x₀ hx₀ ↦ ite_eq_left (Or.inr ⟨hm2, (mem_filter.mp hx₀).2⟩),
            sum_const, nsmul_eq_mul, hcard_odd_V₀]
        rw [h1, h2]
        nlinarith [hrearr_pow #B₁ hB₁_le, (by positivity : (0 : ℝ) < Fintype.card (V₀ → Bool))]
    · -- `S₀ ≠ ∅` and `S₀ ≠ univ`: for EVERY `r : V₁ → Bool`, the function of `x₀` on `V₀` is a
      -- non-empty linear parity, so its expectation over `x₀` is `0`, hence `‖contrib‖ = 0` by Prop
      -- 44!
      push Not at hS₀_trivial
      refine le_trans (norm_contrib_le_of_forall_oneCoords_bias_le φ (e3 n + q) y (δ := 0) ?_)
        (by positivity)
      intro r
      -- For fixed `r`, `(e3 n + q)_y (splitByDir y (r, x₀))` is `c_r + ∑_{b ∈ A_r} x₀ b` where
      -- `A_r` is either `S₀` or `univ \ S₀`, BOTH of which are non-empty!
      have he1_V₀ : ∀ x₀ : V₀ → Bool,
          esymmOn V₀ 1 (splitByDir y (r, x₀)) = ∑ b : V₀, bitVal (ZMod 2) (x₀ b) := fun x₀ ↦ by
        rw [esymmOn_eq_choose_weight, Nat.choose_one_right]
        have h1 : (fun a : V₀ ↦ splitByDir y (r, x₀) a.1) = x₀ := by
          funext b
          have hnot : ¬ y b.1 = true := by rw [(mem_filter.mp b.2).2]; decide
          simp [splitByDir, hnot]; rfl
        rw [h1, weight_eq_sum_toNat, Nat.cast_sum]
        exact sum_congr rfl fun b _ ↦ by cases x₀ b <;> rfl
      have he1_V₁_indep : ∀ x₀ : V₀ → Bool,
          esymmOn V₁ 1 (splitByDir y (r, x₀)) = (weight r : ZMod 2) := fun x₀ ↦ by
        rw [esymmOn_eq_choose_weight, Nat.choose_one_right]
        congr 1; congr 1; funext a
        have hyt : y a.1 = true := (mem_filter.mp a.2).2
        simp [splitByDir, hyt]; rfl
      have hu₀_sum : ∀ x₀ : V₀ → Bool, u₀ x₀ = ∑ b ∈ S₀, bitVal (ZMod 2) (x₀ b) := fun x₀ ↦ by
        dsimp only [u₀, S₀]
        simp_rw [ite_mul, one_mul, zero_mul]
        rw [← sum_filter]
      have hex_nonempty : ∃ (c_r : ZMod 2) (A : Finset V₀), A.Nonempty ∧
          ∀ x₀ : V₀ → Bool,
            polyDeriv (e3 n + q) y (splitByDir y (r, x₀)) =
              c_r + ∑ b ∈ A, bitVal (ZMod 2) (x₀ b) := by
        let coeff_e1 : ZMod 2 :=
          if weight y % 4 = 0 then weight r else (weight r : ZMod 2) + 1
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) coeff_e1 with hc0 | hc1
        · refine ⟨(if weight y % 4 = 0 then (weight r : ZMod 2) else 0) + polyDeriv q y 0 + u₁ r,
            S₀, hS₀_trivial.1, fun x₀ ↦ ?_⟩
          rw [polyDeriv_add, Pi.add_apply, polyDeriv_e3_eq, hqy_split r x₀]
          dsimp only [V₁, V₀] at he1_V₁_indep he1_V₀ ⊢
          rw [he1_V₁_indep x₀, he1_V₀ x₀, hu₀_sum x₀]
          rcases hmod4 with hm0 | hm2
          · have hwr0 : (weight r : ZMod 2) = 0 := by simpa [coeff_e1, hm0] using hc0
            simp only [hm0, hwr0, zero_mul, add_zero, ↓reduceIte]; ring
          · have hwr1 : (weight r : ZMod 2) = 1 := by
              have : (weight r : ZMod 2) + 1 = 0 := by simpa [coeff_e1, hm2] using hc0
              have hdec : ∀ z : ZMod 2, z + 1 = 0 → z = 1 := by decide
              exact hdec _ this
            simp only [hm2, hwr1, one_mul, CharTwo.add_self_eq_zero, Nat.reduceEqDiff,
              ↓reduceIte, zero_add]; ring
        · have hcompl_ne : (univ \ S₀).Nonempty := by
            rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty_iff_subset]
            exact fun hsub ↦ hS₀_trivial.2 (Subset.antisymm (subset_univ S₀) hsub)
          refine ⟨(if weight y % 4 = 0 then (weight r : ZMod 2) else 0) + polyDeriv q y 0 + u₁ r,
            univ \ S₀, hcompl_ne, fun x₀ ↦ ?_⟩
          rw [polyDeriv_add, Pi.add_apply, polyDeriv_e3_eq, hqy_split r x₀]
          dsimp only [V₁, V₀] at he1_V₁_indep he1_V₀ ⊢
          rw [he1_V₁_indep x₀, he1_V₀ x₀, hu₀_sum x₀]
          have hadd_compl : (∑ b : V₀, bitVal (ZMod 2) (x₀ b)) +
              (∑ b ∈ S₀, bitVal (ZMod 2) (x₀ b)) =
              ∑ b ∈ univ \ S₀, bitVal (ZMod 2) (x₀ b) := by
            rw [← sum_sdiff (subset_univ S₀)]
            have : ∀ a b : ZMod 2, (a + b) + b = a := fun a b ↦ by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            exact this _ _
          rcases hmod4 with hm0 | hm2
          · have hwr1 : (weight r : ZMod 2) = 1 := by simpa [coeff_e1, hm0] using hc1
            simp only [hm0, hwr1, one_mul, ↓reduceIte]
            rw [← hadd_compl]; ring
          · have hwr0 : (weight r : ZMod 2) = 0 := by
              have : (weight r : ZMod 2) + 1 = 1 := by simpa [coeff_e1, hm2] using hc1
              have hdec : ∀ z : ZMod 2, z + 1 = 1 → z = 0 := by decide
              exact hdec _ this
            simp only [hm2, hwr0, zero_mul, zero_add, Nat.reduceEqDiff, ↓reduceIte]
            rw [← hadd_compl]; ring
      obtain ⟨c_r, A, ⟨b₀, hb₀⟩, hform⟩ := hex_nonempty
      -- Pairing `x₀ ↦ x₀ + (fun b ↦ decide (b = b₀))` cancels `𝔼 x₀, polySign ...` to `0`!
      have hzero_exp : (𝔼 x₀ : V₀ → Bool,
          polySign (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀))) = 0 := by
        let flip : (V₀ → Bool) ≃ (V₀ → Bool) := Equiv.addRight (fun b : V₀ ↦ decide (b = b₀))
        have hneg_inv : ∀ x₀ : V₀ → Bool,
            polySign (polyDeriv (e3 n + q) y) (splitByDir y (r, flip x₀)) =
              -polySign (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀)) := fun x₀ ↦ by
          rw [polySign_apply, polySign_apply, hform (flip x₀), hform x₀]
          have hsum_flip : (∑ b ∈ A, bitVal (ZMod 2) (flip x₀ b)) =
              (∑ b ∈ A, bitVal (ZMod 2) (x₀ b)) + 1 := by
            rw [← sum_erase_add A _ hb₀, ← sum_erase_add A _ hb₀]
            have herase : (∑ b ∈ A.erase b₀, bitVal (ZMod 2) (flip x₀ b)) =
                ∑ b ∈ A.erase b₀, bitVal (ZMod 2) (x₀ b) :=
              sum_congr rfl fun b hb ↦ by
                change bitVal (ZMod 2) ((x₀ + fun b ↦ decide (b = b₀)) b) = _
                simp only [Pi.add_apply, bitVal_zmod2_add,
                  decide_eq_false (ne_of_mem_erase hb), bitVal_false, add_zero]
            have hsingle : bitVal (ZMod 2) (flip x₀ b₀) = bitVal (ZMod 2) (x₀ b₀) + 1 := by
              change bitVal (ZMod 2) ((x₀ + fun b ↦ decide (b = b₀)) b₀) = _
              simp only [Pi.add_apply, bitVal_zmod2_add, decide_true, bitVal_true]
            rw [herase, hsingle]; ring
          rw [hsum_flip, ← add_assoc, zmod2_neg_one_pow_add]
          simp
        have heq_neg : (𝔼 x₀ : V₀ → Bool,
            polySign (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀))) =
            -(𝔼 x₀ : V₀ → Bool,
              polySign (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀))) := by
          conv_lhs => rw [← Fintype.expect_equiv flip _ _ (fun _ ↦ rfl)]
          simp_rw [hneg_inv]
          rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_neg_distrib,
            neg_div]
        linarith
      rw [hzero_exp, abs_zero]
  · -- Case 2: `Odd (weight y)` — apply Proposition 45 Items 3–4 + Fact 43 + Proposition 44!
    intro hodd
    have hmod4 : weight y % 4 = 1 ∨ weight y % 4 = 3 := by
      rcases hodd with ⟨k, hk⟩; omega
    refine norm_contrib_le_of_forall_oneCoords_bias_le φ (e3 n + q) y ?_
    intro r
    -- Transfer `V₀ → Bool` to `Cslib.BitString (n - weight y)` via `Fintype.equivFin V₀`!
    set m₀ := n - weight y
    have hcard_V₀ : Fintype.card V₀ = m₀ := by rw [Fintype.card_coe, card_zeroCoords]
    let eFin : V₀ ≃ Fin m₀ := Fintype.equivOfCardEq (by rw [hcard_V₀, Fintype.card_fin])
    let eBits : (V₀ → Bool) ≃ Cslib.BitString m₀ := Equiv.arrowCongr eFin (Equiv.refl Bool)
    have hw_eBits : ∀ x₀ : V₀ → Bool, weight (eBits x₀) = weight x₀ := fun x₀ ↦ by
      rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
      exact Fintype.sum_equiv eFin.symm _ _ fun a ↦ by simp [eBits]
    -- Express `(e3 n + q)_y (splitByDir y (r, x₀))` as `(s₀ + ℓ₀) (eBits x₀)` on `BitString m₀`!
    let s₀ : BoolPoly m₀ := if weight y % 4 = 1 then e2 m₀ else e2 m₀ + e1 m₀
    have hs₀_or : s₀ = e2 m₀ ∨ s₀ = e2 m₀ + e1 m₀ := by
      dsimp only [s₀]; split_ifs <;> simp
    -- Linear part on `BitString m₀`:
    let c_r : ZMod 2 :=
      (if weight y % 4 = 1 then ((weight r).choose 2 : ZMod 2)
        else ((weight r).choose 2 + weight r : ZMod 2) + 1) +
      polyDeriv q y 0 +
      ∑ a : V₁, (if a.1 ∈ T_q then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (r a)
    let ℓ₀ : BoolPoly m₀ := fun z ↦
      c_r + ∑ i : Fin m₀,
        (if (eFin.symm i).1 ∈ T_q then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (z i)
    have hℓ₀_lin : IsLinearPoly m₀ ℓ₀ := by
      have hℓ₀_eq : ℓ₀ = constPoly m₀ c_r +
          ∑ i : Fin m₀, (if (eFin.symm i).1 ∈ T_q then (1 : ZMod 2) else 0) •
            (fun z : Cslib.BitString m₀ ↦ bitVal (ZMod 2) (z i)) := by
        funext z
        simp only [ℓ₀, constPoly_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [hℓ₀_eq]
      refine (lowDegree (ZMod 2) (Fin m₀) 1).add_mem (const_mem_lowDegree 1 c_r) ?_
      exact (lowDegree (ZMod 2) (Fin m₀) 1).sum_mem fun i _ ↦
        (lowDegree (ZMod 2) (Fin m₀) 1).smul_mem _ (bitVal_mem_lowDegree (R := ZMod 2) i)
    have hmatch : ∀ x₀ : V₀ → Bool,
        polyDeriv (e3 n + q) y (splitByDir y (r, x₀)) = (s₀ + ℓ₀) (eBits x₀) := by
      intro x₀
      rw [polyDeriv_add, Pi.add_apply, polyDeriv_e3_eq, hqy_eq (splitByDir y (r, x₀))]
      -- Split `∑ i ∈ T_q` across `V₁` and `V₀`.
      have hpart_V : (univ : Finset (Fin n)) = V₁ ∪ V₀ := by
        ext i; simp [V₁, V₀, oneCoords, zeroCoords]
      have hdisj_V : Disjoint V₁ V₀ := by
        rw [disjoint_left]; intro i h1 h0
        have e1 := (mem_filter.mp h1).2; have e0 := (mem_filter.mp h0).2
        rw [e1] at e0; cases e0
      have hsum_T : (∑ i ∈ T_q, bitVal (ZMod 2) (splitByDir y (r, x₀) i)) =
          (∑ a : V₁, (if a.1 ∈ T_q then (1 : ZMod 2) else 0) * bitVal (ZMod 2) (r a)) +
            ∑ i : Fin m₀,
              (if (eFin.symm i).1 ∈ T_q then (1 : ZMod 2) else 0) *
                bitVal (ZMod 2) (eBits x₀ i) := by
        have hrew : (∑ i ∈ T_q, bitVal (ZMod 2) (splitByDir y (r, x₀) i)) =
            ∑ i : Fin n, (if i ∈ T_q then (1 : ZMod 2) else 0) *
              bitVal (ZMod 2) (splitByDir y (r, x₀) i) := by
          simp_rw [ite_mul, one_mul, zero_mul]
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [hrew, hpart_V, sum_union hdisj_V, ← sum_attach V₁, ← sum_attach V₀]
        congr 1
        · refine sum_congr rfl fun a _ ↦ ?_
          have hyt : y a.1 = true := (mem_filter.mp a.2).2
          simp [splitByDir, hyt]; rfl
        · rw [attach_eq_univ]
          refine Fintype.sum_equiv eFin _ _ fun b ↦ ?_
          have hnot : ¬ y b.1 = true := by rw [(mem_filter.mp b.2).2]; decide
          simp [splitByDir, hnot, eBits]; rfl
      have hw_V₁ : ∀ k : ℕ, esymmOn (oneCoords y) k (splitByDir y (r, x₀)) =
        ((weight r).choose k : ZMod 2) := by
        intro k
        rw [esymmOn_eq_choose_weight]
        congr 3; funext a
        have hyt : y a.1 = true := (mem_filter.mp a.2).2
        simp [splitByDir, hyt]
      have hw_V₀ : ∀ k : ℕ,
          esymmOn (zeroCoords y) k (splitByDir y (r, x₀)) =
            ((weight (eBits x₀)).choose k : ZMod 2) := by
        intro k
        rw [esymmOn_eq_choose_weight, hw_eBits x₀]
        congr 3; funext b
        have hnot : ¬ y b.1 = true := by rw [(mem_filter.mp b.2).2]; decide
        simp [splitByDir, hnot]
      rw [hsum_T]
      rcases hmod4 with hm1 | hm3
      · simp only [hm1, s₀, ↓reduceIte, Pi.add_apply, e2_eq_choose, hw_V₁, hw_V₀,
          ℓ₀, c_r]
        ring
      · simp only [hm3, Nat.reduceEqDiff, s₀, ↓reduceIte, Pi.add_apply, e2_eq_choose,
          e1_eq_weight, hw_V₁, hw_V₀, ℓ₀, c_r, Nat.choose_one_right]
        ring
    have hexp_eq : (𝔼 x₀ : V₀ → Bool,
        polySign (polyDeriv (e3 n + q) y) (splitByDir y (r, x₀))) =
        𝔼 z : Cslib.BitString m₀, polySign (s₀ + ℓ₀) z := by
      refine Fintype.expect_equiv eBits _ _ fun x₀ ↦ ?_
      rw [polySign_apply, polySign_apply, hmatch x₀]
    rw [hexp_eq]
    exact (abs_expect_polySign_e2_add_linear_le hs₀_or hℓ₀_lin).2

/-- **Lemma 41** (`corr_may17.tex:2104-2116`):
specialization of `norm_contrib_e3_add_quadratic_le` to `q = 0` (`e^3`). -/
theorem norm_contrib_e3_le {n : ℕ} (φ : ℝ) (y : Cslib.BitString n) :
    (Even (weight y) → weight y < n →
      ‖contrib n φ (e3 n) y‖ ≤ (|Real.sin φ| ^ weight y + |Real.cos φ| ^ weight y) / 2) ∧
    (Odd (weight y) →
      ‖contrib n φ (e3 n) y‖ ≤ (2 : ℝ) ^ (-(((n - weight y : ℕ) : ℝ) - 1) / 2)) := by
  simpa using norm_contrib_e3_add_quadratic_le φ (Submodule.zero_mem _) y

/-! ### Section 8 Formalization-Note Witnesses (Lemmas 41(1), 41(2), 42, and `φ = π/4` in Thm 40) -/

/-- **Formalization-note witness for Lemma 41 Item 1 (`\label{lem:e3_contribution_bounds}`,
`corr_may17.tex:2107-2110`)**: at `n = 4`, `φ = π / 2`, and `y = (true, true, true, true)`
(`Even (weight y)` with `weight y = n = 4`),
`‖c_y(e^3)‖ = 1 > 1 / 2 = (|sin(π/2)|^4 + |cos(π/2)|^4) / 2`
(confirming that `(|σ|^{w(y)} + |γ|^{w(y)}) / 2` requires `weight y < n`, so `V_0 ≠ ∅`). -/
theorem e3_even_allOnes_counterexample :
    let y : Cslib.BitString 4 := fun _ ↦ true
    Even (weight y) ∧
      ‖contrib 4 (Real.pi / 2) (e3 4) y‖ = 1 ∧
      (|Real.sin (Real.pi / 2)| ^ weight y + |Real.cos (Real.pi / 2)| ^ weight y) / 2 = 1 / 2 ∧
      (|Real.sin (Real.pi / 2)| ^ weight y + |Real.cos (Real.pi / 2)| ^ weight y) / 2 <
        ‖contrib 4 (Real.pi / 2) (e3 4) y‖ := by
  intro y
  have hwy : weight y = 4 := by simp [y, weight]
  have hev : Even (weight y) := by rw [hwy]; exact ⟨2, rfl⟩
  -- For `y = allOnes` on `Fin 4`, `weight y % 4 = 0` and `V₀ = ∅`, so `polyDeriv (e3 4) y = e1 4`!
  have hderiv : polyDeriv (e3 4) y = e1 4 := by
    funext x
    rw [polyDeriv_e3_eq y x, hwy]
    have hV₁ : oneCoords y = univ := by ext i; simp [oneCoords, y]
    have hV₀ : zeroCoords y = ∅ := by ext i; simp [zeroCoords, y]
    have hw_univ : (weight fun a : (univ : Finset (Fin 4)) ↦ x a.1) = weight x := by
      rw [weight_eq_sum_toNat, weight_eq_sum_toNat, ← sum_attach univ (fun i ↦ (x i).toNat)]
      rfl
    have hw_empty : (weight fun a : (∅ : Finset (Fin 4)) ↦ x a.1) = 0 := by simp [weight]
    simp [hV₁, hV₀, esymmOn_eq_choose_weight, hw_univ, hw_empty, e1_eq_weight]
  have hcontrib : contrib 4 (Real.pi / 2) (e3 4) y = 1 := by
    rw [contrib_eq_expect, hderiv]
    have hpt : ∀ x : Cslib.BitString 4,
        polySignC (e1 4) x *
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I *
            ((weight x : ℂ) - (weight (x + y) : ℂ))) = 1 := by
      intro x
      have hw_add : weight (x + y) + weight x = 4 := by
        rw [weight_eq_sum_toNat, weight_eq_sum_toNat, ← sum_add_distrib]
        have h1 : ∀ i ∈ (univ : Finset (Fin 4)), ((x + y) i).toNat + (x i).toNat = 1 := fun i _ ↦ by
          simp only [Pi.add_apply, y]; cases x i <;> rfl
        rw [sum_congr rfl h1]; simp
      have hdiff : ((weight x : ℂ) - (weight (x + y) : ℂ)) = 2 * (weight x : ℂ) - 4 := by
        have hc : (weight (x + y) : ℂ) + (weight x : ℂ) = 4 := by exact_mod_cast hw_add
        linear_combination -hc
      rw [polySignC_apply, neg_one_pow_e1, hdiff]
      have hexp : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I * (2 * (weight x : ℂ) - 4) =
          (weight x : ℂ) * ((Real.pi : ℂ) * Complex.I) -
            (1 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, sub_eq_add_neg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
        Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one, ← mul_pow]
      simp
    simp_rw [hpt]
    simp
  refine ⟨hev, by rw [hcontrib, norm_one], ?_, ?_⟩
  · rw [hwy, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  · rw [hcontrib, norm_one, hwy, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num

/-- **Formalization-note witness for Lemma 41 Item 2 (`\label{lem:e3_contribution_bounds}`,
`corr_may17.tex:2113, 2258`)**: at `n = 5`, `φ = 0`, and `y = singleBit 0` (`Odd (weight y)` with
`weight y = 1`), `‖c_y(e^3)‖ = 1 / 4`, which exceeds `2^{w(y)} / 2^{n-1} = 2 / 16 = 1 / 8` and
attains the sharp Fact-43 bound `2^{-(n - w(y) - 1) / 2} = 2^{-3/2} > 1 / 4`. -/
theorem e3_odd_exponent_counterexample :
    let y : Cslib.BitString 5 := singleBit 0
    Odd (weight y) ∧
      ‖contrib 5 0 (e3 5) y‖ = 1 / 4 ∧
      (2 : ℝ) ^ weight y / (2 : ℝ) ^ (5 - 1) = 1 / 8 ∧
      (2 : ℝ) ^ weight y / (2 : ℝ) ^ (5 - 1) < ‖contrib 5 0 (e3 5) y‖ := by
  intro y
  have hwy : weight y = 1 := weight_singleBit 0
  have hodd : Odd (weight y) := by rw [hwy]; exact ⟨0, rfl⟩
  -- At `φ = 0` and `y = singleBit 0`, `w(y) = 1`, so `polyDeriv (e3 5) y = e^2(V_0)` where `#V_0 =
  -- 4`!
  -- On `#V_0 = 4`, `(-1)^{\binom{w₀}{2}}`: weights `0, 1, 2, 3, 4` have binomial counts `1, 4, 6,
  -- 4, 1`
  -- and signs `+1, +1, -1, -1, +1`, so sum is `1 + 4 - 6 - 4 + 1 = -4`, average `-4 / 16 = -1 / 4`!
  have hcontrib : contrib 5 0 (e3 5) y = (-1 / 4 : ℂ) := by
    rw [contrib_eq_expect]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    -- Use `splitByDir y`: `#(oneCoords y) = 1`, `#(zeroCoords y) = 4`.
    rw [← Fintype.expect_equiv (splitByDir y) _ _ (fun _ ↦ rfl)]
    have hpt : ∀ q : (oneCoords y → Bool) × (zeroCoords y → Bool),
        polySignC (polyDeriv (e3 5) y) (splitByDir y q) =
          (-1 : ℂ) ^ ((weight q.2).choose 2) := fun q ↦ by
      rw [polySignC_apply, polyDeriv_e3_eq, hwy, show (1 % 4 : ℕ) = 1 from rfl]
      change (-1 : ℂ) ^
        (esymmOn (oneCoords y) 2 (splitByDir y q) +
          esymmOn (zeroCoords y) 2 (splitByDir y q)).val = _
      have hV₁ : esymmOn (oneCoords y) 2 (splitByDir y q) = 0 := by
        rw [esymmOn_eq_choose_weight]
        have hle1 : weight (fun a : oneCoords y ↦ splitByDir y q a.1) ≤ 1 :=
          (card_le_univ _).trans_eq (by rw [Fintype.card_coe, card_oneCoords, hwy])
        have : (weight fun a : oneCoords y ↦ splitByDir y q a.1).choose 2 = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [this, Nat.cast_zero]
      have hV₀ : esymmOn (zeroCoords y) 2 (splitByDir y q) = ((weight q.2).choose 2 : ZMod 2) := by
        rw [esymmOn_eq_choose_weight]
        congr 3; funext b
        have hnot : ¬ y b.1 = true := by rw [(mem_filter.mp b.2).2]; decide
        simp [splitByDir, hnot]
      rw [hV₁, hV₀, zero_add, zmod2_neg_one_pow_natCast]
    simp_rw [hpt]
    have hcard_V₀ : Fintype.card (zeroCoords y) = 4 := by
      rw [Fintype.card_coe, card_zeroCoords, hwy]
    let eFin : zeroCoords y ≃ Fin 4 := Fintype.equivOfCardEq (by rw [hcard_V₀, Fintype.card_fin])
    let eBits : (zeroCoords y → Bool) ≃ Cslib.BitString 4 :=
      Equiv.arrowCongr eFin (Equiv.refl Bool)
    have hw_eq : ∀ x₀ : zeroCoords y → Bool, weight (eBits x₀) = weight x₀ := fun x₀ ↦ by
      rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
      exact Fintype.sum_equiv eFin.symm _ _ fun b ↦ by simp [eBits]
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp_rw [sum_const]
    have hc_ne : (Fintype.card (oneCoords y → Bool) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [card_univ, nsmul_eq_mul, mul_div_mul_left _ _ hc_ne]
    have hexp_bits : (𝔼 x₀ : zeroCoords y → Bool, (-1 : ℂ) ^ ((weight x₀).choose 2)) =
        𝔼 z : Cslib.BitString 4, (-1 : ℂ) ^ ((weight z).choose 2) :=
      Fintype.expect_equiv eBits _ _ fun x₀ ↦ by rw [hw_eq x₀]
    rw [← Fintype.expect_eq_sum_div_card, hexp_bits]
    -- Compute `𝔼 z : BitString 4, (-1)^((weight z).choose 2)` by Gaussian sum `(1 + i)*(1 - i)^4 +
    -- (1 - i)*(1 + i)^4`!
    have hgauss : ∀ w : ℕ,
        ((-1 : ℂ) ^ (w.choose 2)) =
          ((1 + Complex.I) / 2) * (-Complex.I) ^ w +
            ((1 - Complex.I) / 2) * Complex.I ^ w := fun w ↦ by
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ w = 4 * q + r :=
        ⟨w / 4, w % 4, Nat.mod_lt w (by decide), (Nat.div_add_mod w 4).symm⟩
      have hI4 : Complex.I ^ 4 = 1 := by
        linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
      have hnI4 : (-Complex.I) ^ 4 = 1 := by
        linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
      rw [pow_add, pow_mul, hnI4, one_pow, one_mul, pow_add, pow_mul, hI4, one_pow, one_mul]
      interval_cases r
      · have hch : Even ((4 * q + 0).choose 2) := by
          rw [add_zero, Nat.choose_two_right]
          rcases q with _ | q
          · simp
          · have h1 : 4 * (q + 1) * (4 * (q + 1) - 1) =
                2 * ((2 * (q + 1)) * (4 * (q + 1) - 1)) := by
              have : 4 * (q + 1) - 1 = 4 * q + 3 := by omega
              rw [this]; ring
            rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
            exact ⟨(q + 1) * (4 * (q + 1) - 1), by ring⟩
        rw [hch.neg_one_pow]; simp; ring
      · have hch : Even ((4 * q + 1).choose 2) := by
          rw [Nat.choose_two_right]
          have h1 : (4 * q + 1) * (4 * q + 1 - 1) = 2 * (2 * q * (4 * q + 1)) := by
            have : 4 * q + 1 - 1 = 4 * q := by omega
            rw [this]; ring
          rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          exact ⟨q * (4 * q + 1), by ring⟩
        rw [hch.neg_one_pow]; simp only [pow_one]
        rw [show ((1 + Complex.I) / 2) * (-Complex.I) + ((1 - Complex.I) / 2) * Complex.I =
          -Complex.I ^ 2 by ring, Complex.I_sq]; ring
      · have hch : Odd ((4 * q + 2).choose 2) := by
          rw [Nat.choose_two_right]
          have h1 : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
            have : 4 * q + 2 - 1 = 4 * q + 1 := by omega
            rw [this]; ring
          rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          exact ⟨4 * q ^ 2 + 3 * q, by ring⟩
        rw [hch.neg_one_pow]
        rw [show ((1 + Complex.I) / 2) * (-Complex.I) ^ 2 + ((1 - Complex.I) / 2) * Complex.I ^ 2 =
          Complex.I ^ 2 by ring, Complex.I_sq]
      · have hch : Odd ((4 * q + 3).choose 2) := by
          rw [Nat.choose_two_right]
          have h1 : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
            have : 4 * q + 3 - 1 = 4 * q + 2 := by omega
            rw [this]; ring
          rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          exact ⟨4 * q ^ 2 + 5 * q + 1, by ring⟩
        rw [hch.neg_one_pow]
        rw [show ((1 + Complex.I) / 2) * (-Complex.I) ^ 3 + ((1 - Complex.I) / 2) * Complex.I ^ 3 =
          -Complex.I ^ 4 by ring, hI4]
    simp_rw [hgauss]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect]
    have hexp_pow : ∀ u : ℂ, (𝔼 z : Cslib.BitString 4, u ^ weight z) = ((1 + u) / 2) ^ 4 :=
      fun u ↦ by
      rw [Fintype.expect_eq_sum_div_card, sum_pow_weight, Fintype.card_fin, card_bitString,
        Nat.cast_pow, Nat.cast_ofNat, div_pow]
    rw [hexp_pow, hexp_pow]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1_sub4 : ((1 + -Complex.I) / 2 : ℂ) ^ 4 = -1 / 4 := by
      have hsq : ((1 + -Complex.I) / 2 : ℂ) ^ 2 = -Complex.I / 2 := by
        linear_combination (1 / 4 : ℂ) * hI2
      have h4 : ((1 + -Complex.I) / 2 : ℂ) ^ 4 = (((1 + -Complex.I) / 2 : ℂ) ^ 2) ^ 2 := by ring
      rw [h4, hsq]
      linear_combination (1 / 4 : ℂ) * hI2
    have h1_add4 : ((1 + Complex.I) / 2 : ℂ) ^ 4 = -1 / 4 := by
      have hsq : ((1 + Complex.I) / 2 : ℂ) ^ 2 = Complex.I / 2 := by
        linear_combination (1 / 4 : ℂ) * hI2
      have h4 : ((1 + Complex.I) / 2 : ℂ) ^ 4 = (((1 + Complex.I) / 2 : ℂ) ^ 2) ^ 2 := by ring
      rw [h4, hsq]
      linear_combination (1 / 4 : ℂ) * hI2
    rw [h1_sub4, h1_add4]; ring
  have hnorm_c : ‖contrib 5 0 (e3 5) y‖ = 1 / 4 := by
    rw [hcontrib]; norm_num
  refine ⟨hodd, hnorm_c, ?_, ?_⟩
  · rw [hwy]; norm_num
  · rw [hnorm_c, hwy]; norm_num

/-- **Formalization-note witness for Lemma 42 (`\label{lem:cubic_symmmetric_wins}`,
`corr_may17.tex:2119-2123`)**: at `n = 4`, `φ = 0`, quadratic `q = e2 4`, and
`y = (true, true, true, true)`, `‖c_y(e^3 + e^2)‖ = 1 > 0 = ‖c_y(e^3)‖` (confirming that adding
quadratic `q` preserves the Lemma-41 upper bound rather than pointwise `≤ ‖c_y(e^3)‖`). -/
theorem cubic_symmetric_wins_literal_counterexample :
    let y : Cslib.BitString 4 := fun _ ↦ true
    IsQuadraticPoly 4 (e2 4) ∧
      ‖contrib 4 0 (e3 4 + e2 4) y‖ = 1 ∧
      ‖contrib 4 0 (e3 4) y‖ = 0 ∧
      ‖contrib 4 0 (e3 4) y‖ < ‖contrib 4 0 (e3 4 + e2 4) y‖ := by
  intro y
  have hwy : weight y = 4 := by simp [y, weight]
  have hderiv_e3 : polyDeriv (e3 4) y = e1 4 := by
    funext x
    rw [polyDeriv_e3_eq y x, hwy]
    have hV₁ : oneCoords y = univ := by ext i; simp [oneCoords, y]
    have hV₀ : zeroCoords y = ∅ := by ext i; simp [zeroCoords, y]
    have hw_univ : (weight fun a : (univ : Finset (Fin 4)) ↦ x a.1) = weight x := by
      rw [weight_eq_sum_toNat, weight_eq_sum_toNat, ← sum_attach univ (fun i ↦ (x i).toNat)]
      rfl
    have hw_empty : (weight fun a : (∅ : Finset (Fin 4)) ↦ x a.1) = 0 := by simp [weight]
    simp [hV₁, hV₀, esymmOn_eq_choose_weight, hw_univ, hw_empty, e1_eq_weight]
  have hderiv_e2 : polyDeriv (e2 4) y = e1 4 := by
    funext x
    -- `weight (x + y) = 4 - weight x`, and `w.choose 2 + (4 - w).choose 2 = w` in `ZMod 2`!
    have hw_add : weight (x + y) = 4 - weight x := by
      have hsum : weight (x + y) + weight x = 4 := by
        rw [weight_eq_sum_toNat, weight_eq_sum_toNat, ← sum_add_distrib]
        have h1 : ∀ i ∈ (univ : Finset (Fin 4)), ((x + y) i).toNat + (x i).toNat = 1 := fun i _ ↦ by
          simp only [Pi.add_apply, y]; cases x i <;> rfl
        rw [sum_congr rfl h1]; simp
      omega
    rw [polyDeriv_apply, e2_eq_choose, e2_eq_choose, e1_eq_weight, hw_add]
    have hw_le4 : weight x ≤ 4 := weight_le_length x
    interval_cases weight x <;> decide
  have hc_sum : contrib 4 0 (e3 4 + e2 4) y = 1 := by
    rw [contrib_eq_expect, polyDeriv_add, hderiv_e3, hderiv_e2]
    have h0 : e1 4 + e1 4 = 0 := funext fun x ↦ CharTwo.add_self_eq_zero _
    rw [h0]
    simp
  have hc_e3 : contrib 4 0 (e3 4) y = 0 := by
    rw [contrib_eq_expect, hderiv_e3]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    have hexp := modExp_e1 4 0
    rw [modExp_eq_expect] at hexp
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, zero_div,
      zero_pow (by decide : 4 ≠ 0), modPhase_zero, mul_one] at hexp
    simpa [← polySignC_apply] using hexp
  refine ⟨isDegreeLE_esymmPoly 4 2, by rw [hc_sum, norm_one], by rw [hc_e3, norm_zero], ?_⟩
  rw [hc_e3, hc_sum, norm_zero, norm_one]; norm_num

end Papers.arxiv_2311_09370
