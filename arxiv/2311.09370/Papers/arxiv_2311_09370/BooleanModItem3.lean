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

public import Papers.arxiv_2311_09370.BooleanModItems12
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 6 Item 3, Combined Theorem 6, and Section 7 (`arXiv:2311.09370`, §§6.3–7)

This module completes Section 6 and formalizes Section 7 (`corr_may17.tex:476-481, 1955-2077`):

* **Theorem 6, Item 3**:
  * Literal `x_1 + s'(x_2, ..., x_n)` optimality separation for all odd `m ≥ 3` with `m % 4 = 3`
    (`boolean_modm_item3_mod4_eq_3`).
  * Formalization-note counterexample (`boolean_modm_item3_literal_x1_counterexample` and
    `boolean_modm_item3_five_counterexample`): for `m % 4 = 1` (e.g. `m = 5`),
    `x_1 + s'(x_2, ..., x_n)` has strictly smaller `B_m` correlation than symmetric quadratics,
    whereas `s'(x_2, ..., x_n)` (as used in line 2020 of the paper's proof) achieves the
    `(1 + tan(π / (4m))) / √2` separation.
  * Sharp repaired Theorem 6 Item 3 (`boolean_modm_item3`) and full combined Theorem 6
    (`boolean_modm_main`) holding for all odd `m ≥ 3`.
* **Section 7**: modular weight equidistribution claim
  (`abs_prob_weight_mod_sub_inv_le`, `corr_may17.tex:2061`) and **Theorem 38
  (`\label{thm:symm_corr_mod3}`, `symm_poly_modCorr_le`)**.
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Non-symmetric tail quadratics `b • x_1 + s'(x_2, ..., x_n)` -/

/-- First coordinate variable `x_1` (`x₀`) as a `BoolPoly n` (`0` when `n = 0`). -/
def x1Poly (n : ℕ) : BoolPoly n :=
  fun x ↦ if h : 0 < n then bitVal (ZMod 2) (x ⟨0, h⟩) else 0

/-- Tail embedding `s'(x_2, ..., x_n)` lifting `s' : BoolPoly (n - 1)` to `BoolPoly n`
(`corr_may17.tex:478`). -/
def tailPoly {n : ℕ} (s' : BoolPoly (n - 1)) : BoolPoly n :=
  fun x ↦ if h : 1 ≤ n then s' (fun i : Fin (n - 1) ↦ x ⟨i.1 + 1, by omega⟩) else 0

theorem isQuadraticPoly_x1Poly (n : ℕ) : IsQuadraticPoly n (x1Poly n) := by
  by_cases hn : 0 < n
  · have heq : x1Poly n = monomial (ZMod 2) ({(⟨0, hn⟩ : Fin n)} : Finset (Fin n)) := by
      funext x; simp [x1Poly, hn, monomial]
    rw [heq]
    exact monomial_mem_lowDegree (by simp)
  · have heq : x1Poly n = 0 := by funext x; simp [x1Poly, hn]
    rw [heq]; exact Submodule.zero_mem _

theorem isDegreeLE_tailPoly {n d : ℕ} {s' : BoolPoly (n - 1)} (hs' : IsDegreeLE (n - 1) d s') :
    IsDegreeLE n d (tailPoly s') := by
  by_cases hn : 1 ≤ n
  · let emb : Fin (n - 1) ↪ Fin n :=
      ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun i₁ i₂ h ↦ Fin.ext (by simpa using Fin.mk.inj h)⟩
    let L : BoolPoly (n - 1) →ₗ[ZMod 2] BoolPoly n :=
      { toFun := tailPoly
        map_add' := fun f g ↦ funext fun x ↦ by simp [tailPoly, hn]
        map_smul' := fun c f ↦ funext fun x ↦ by simp [tailPoly, hn] }
    suffices hspan : lowDegree (ZMod 2) (Fin (n - 1)) d ≤
        (lowDegree (ZMod 2) (Fin n) d).comap L from hspan hs'
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hS, rfl⟩
    change tailPoly (monomial (ZMod 2) S) ∈ lowDegree (ZMod 2) (Fin n) d
    have heq : tailPoly (monomial (ZMod 2) S) = monomial (ZMod 2) (S.map emb) := by
      funext x
      simp only [tailPoly, hn, ↓reduceDIte, monomial, prod_map]
      rfl
    rw [heq]
    exact monomial_mem_lowDegree ((card_map _).trans_le hS)
  · have heq : tailPoly s' = 0 := by funext x; simp [tailPoly, hn]
    rw [heq]; exact Submodule.zero_mem _

/-- Both `b • x1Poly n + tailPoly (e2 (n - 1))` and
`b • x1Poly n + tailPoly (e2 (n - 1) + e1 (n - 1))` are genuinely **non-symmetric** quadratic
polynomials for all `n ≥ 3` and `b : ZMod 2` (`corr_may17.tex:483`). -/
theorem not_isSymmetricPoly_x1_add_tail_e2 {n : ℕ} (hn : 3 ≤ n) (b : ZMod 2) :
    ¬ IsSymmetricPoly n (b • x1Poly n + tailPoly (e2 (n - 1))) ∧
      ¬ IsSymmetricPoly n (b • x1Poly n + tailPoly (e2 (n - 1) + e1 (n - 1))) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne zero_ne_one
  have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by norm_num : (1 : ℕ) ≠ 2)
  have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by norm_num : (0 : ℕ) ≠ 2)
  have hw_single : ∀ k : Fin n, weight (singleBit k) = 1 := weight_singleBit
  have hw_pair : ∀ {a c : Fin n}, a ≠ c → weight (singleBit a + singleBit c) = 2 :=
    fun hac ↦ weight_singleBit_add hac
  have htail_w_0 : weight (fun j : Fin (n - 1) ↦ singleBit i0 ⟨j.1 + 1, by omega⟩) = 0 := by
    rw [weight, card_eq_zero, filter_eq_empty_iff]
    intro j _
    have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i0 := by simp [i0, Fin.ext_iff]
    simp [singleBit_of_ne hne]
  have htail_w_1 : weight (fun j : Fin (n - 1) ↦ singleBit i1 ⟨j.1 + 1, by omega⟩) = 1 := by
    rw [weight]
    let j0 : Fin (n - 1) := ⟨0, by omega⟩
    have hflt : (univ.filter fun j : Fin (n - 1) ↦ singleBit i1 ⟨j.1 + 1, by omega⟩ = true) =
        {j0} := by
      ext j
      by_cases hj0 : j = j0
      · subst hj0
        have heq1 : (⟨j0.1 + 1, by omega⟩ : Fin n) = i1 := rfl
        simp [heq1, singleBit_self]
      · have hv0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hne1 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i1 := by simp [i1, Fin.ext_iff]; omega
        simp [singleBit_of_ne hne1, hj0]
    rw [hflt, card_singleton]
  have htail_w_01 : weight (fun j : Fin (n - 1) ↦
      (singleBit i0 + singleBit i1) ⟨j.1 + 1, by omega⟩) = 1 := by
    have heq : (fun j : Fin (n - 1) ↦ (singleBit i0 + singleBit i1) ⟨j.1 + 1, by omega⟩) =
        (fun j : Fin (n - 1) ↦ singleBit i1 ⟨j.1 + 1, by omega⟩) := by
      funext j
      have hne : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i0 := by simp [i0, Fin.ext_iff]
      simp [singleBit_of_ne hne]
    rw [heq, htail_w_1]
  have htail_w_12 : weight (fun j : Fin (n - 1) ↦
      (singleBit i1 + singleBit i2) ⟨j.1 + 1, by omega⟩) = 2 := by
    rw [weight]
    let j0 : Fin (n - 1) := ⟨0, by omega⟩
    let j1 : Fin (n - 1) := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := Fin.ne_of_val_ne zero_ne_one
    have hflt : (univ.filter fun j : Fin (n - 1) ↦
        (singleBit i1 + singleBit i2) ⟨j.1 + 1, by omega⟩ = true) = {j0, j1} := by
      ext j
      by_cases hj_0 : j = j0
      · subst hj_0
        have heq1 : (⟨j0.1 + 1, by omega⟩ : Fin n) = i1 := rfl
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, true_or, iff_true,
          Pi.add_apply, heq1, singleBit_self, singleBit_of_ne h12]
        decide
      · by_cases hj_1 : j = j1
        · subst hj_1
          have heq2 : (⟨j1.1 + 1, by omega⟩ : Fin n) = i2 := rfl
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, or_true, iff_true,
            Pi.add_apply, singleBit_of_ne h12.symm, heq2, singleBit_self]
          decide
        · have hv0 : j.1 ≠ 0 := fun h ↦ hj_0 (Fin.ext h)
          have hv1 : j.1 ≠ 1 := fun h ↦ hj_1 (Fin.ext h)
          have hne1 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i1 := by simp [i1, Fin.ext_iff]; omega
          have hne2 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i2 := by simp [i2, Fin.ext_iff]; omega
          simp [Pi.add_apply, singleBit_of_ne hne1, singleBit_of_ne hne2, hj_0, hj_1]
    rw [hflt, card_pair hj01]
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have happ : ∀ {m : ℕ} (f g : BoolPoly m) (x : Cslib.BitString m), (f + g) x = f x + g x :=
    fun _ _ _ ↦ rfl
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl
  · constructor
    · intro hsym
      have heq := isWeightSymmetric_iff.mp hsym _ _ (hw_pair h01 |>.trans (hw_pair h12).symm)
      simp only [zero_smul, zero_add, tailPoly, hn1, ↓reduceDIte, e2_eq_choose,
        htail_w_01, htail_w_12] at heq
      exact absurd heq (by decide)
    · intro hsym
      have heq := isWeightSymmetric_iff.mp hsym _ _ (hw_single i0 |>.trans (hw_single i1).symm)
      rw [zero_smul, zero_add] at heq
      simp only [tailPoly, hn1, ↓reduceDIte, happ, e2_eq_choose,
        e1_eq_weight, htail_w_0, htail_w_1] at heq
      exact absurd heq (by decide)
  · constructor
    · intro hsym
      have heq := isWeightSymmetric_iff.mp hsym _ _ (hw_single i0 |>.trans (hw_single i1).symm)
      simp only [one_smul, happ, x1Poly, hn0, ↓reduceDIte, tailPoly, hn1, e2_eq_choose,
        htail_w_0, htail_w_1] at heq
      have hx0 : singleBit i0 ⟨0, hn0⟩ = true := singleBit_self i0
      have hx1 : singleBit i1 ⟨0, hn0⟩ = false := singleBit_of_ne h01
      rw [hx0, hx1] at heq
      exact absurd heq (by decide)
    · intro hsym
      have heq := isWeightSymmetric_iff.mp hsym _ _ (hw_pair h01 |>.trans (hw_pair h12).symm)
      simp only [one_smul, happ, x1Poly, hn0, ↓reduceDIte, tailPoly, hn1, e2_eq_choose,
        e1_eq_weight, htail_w_01, htail_w_12] at heq
      have hx01 : (singleBit i0 + singleBit i1) ⟨0, hn0⟩ = true := by
        simp [Pi.add_apply, show (⟨0, hn0⟩ : Fin n) = i0 from rfl, singleBit_self,
          singleBit_of_ne h01]
      have hx12 : (singleBit i1 + singleBit i2) ⟨0, hn0⟩ = false := by
        simp [Pi.add_apply, show (⟨0, hn0⟩ : Fin n) = i0 from rfl, singleBit_of_ne h01,
          singleBit_of_ne h02]
      rw [hx01, hx12] at heq
      exact absurd heq (by decide)

/-- Conditioning identity `E_θ(b • x_1 + s'(x_2, ..., x_n)) = ((1 + (-1)^b exp(i θ)) / 2) * E_θ(s')`
(`corr_may17.tex:1995`). -/
theorem modExp_x1_add_tailPoly {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (b : ZMod 2)
    (s' : BoolPoly (n - 1)) :
    modExp n θ (b • x1Poly n + tailPoly s') =
      ((1 + ((-1 : ℂ) ^ b.val) * Complex.exp ((θ : ℂ) * Complex.I)) / 2) *
        modExp (n - 1) θ s' := by
  have hn0 : 0 < n := by omega
  let e : Bool × Cslib.BitString (n - 1) ≃ Cslib.BitString n :=
    { toFun := fun q i ↦ if _hi : i.1 = 0 then q.1 else q.2 ⟨i.1 - 1, by omega⟩
      invFun := fun x ↦ (x ⟨0, hn0⟩, fun j ↦ x ⟨j.1 + 1, by omega⟩)
      left_inv := fun q ↦ by
        ext
        · simp
        · rename_i j; dsimp only; simp
      right_inv := fun x ↦ funext fun i ↦ by
        dsimp only
        by_cases hi : i.1 = 0
        · have : i = ⟨0, hn0⟩ := Fin.ext hi
          subst this; simp
        · simp only [hi, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega) }
  have hw_e : ∀ q : Bool × Cslib.BitString (n - 1),
      weight (e q) = q.1.toNat + weight q.2 := fun q ↦ by
    rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
    have hbij : (∑ i : Fin n, (e q i).toNat) =
        (e q ⟨0, hn0⟩).toNat + ∑ j : Fin (n - 1), (e q ⟨j.1 + 1, by omega⟩).toNat := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Fin.sum_univ_succ]
      congr 1
    rw [hbij]
    simp [e]
  rw [modExp_eq_expect, modExp_eq_expect, ← Fintype.expect_equiv e _ _ (fun _ ↦ rfl)]
  have hpt : ∀ q : Bool × Cslib.BitString (n - 1),
      ((-1 : ℂ) ^ ((b • x1Poly n + tailPoly s') (e q)).val) * modPhase θ (e q) =
        (((-1 : ℂ) ^ (b * bitVal (ZMod 2) q.1).val) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ q.1.toNat) *
        (((-1 : ℂ) ^ (s' q.2).val) * modPhase θ q.2) := fun q ↦ by
    have hval : (b • x1Poly n + tailPoly s') (e q) = b * bitVal (ZMod 2) q.1 + s' q.2 := by
      simp [x1Poly, tailPoly, hn, hn0, e]
    rw [hval, zmod2_neg_one_pow_add, modPhase_eq_pow, modPhase_eq_pow, hw_e q, pow_add]
    ring
  simp_rw [hpt]
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, Fintype.card_prod,
    Nat.cast_mul, ← div_mul_div_comm, ← Fintype.expect_eq_sum_div_card,
    ← Fintype.expect_eq_sum_div_card, Fintype.expect_bool]
  congr 1
  simp [bitVal_false, bitVal_true]

/-! ### Upper bound on symmetric quadratics for `n % (2 * m) = 0` -/

private lemma gamma_bounds_helper {n m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    gammaAmp n m ≤ (2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m)) ∧
      Real.sqrt 2 ≤ gammaAmp n m := by
  have hnorm := (one_sub_I_exp_domAngle hm_odd hm3).1
  have hγ_ge : Real.sqrt 2 ≤ gammaAmp n m := by
    rw [gammaAmp_eq, hnorm]
    have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hlt3 : Real.pi / (4 * m) ≤ Real.pi / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) hlt3
    rw [Real.cos_pi_div_three] at hc
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hγ_le : gammaAmp n m ≤ (2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m)) := by
    have hdouble : (2 * Real.cos (Real.pi / (4 * m))) ^ 2 = 2 * (1 + Real.sin (domAngle m)) := by
      rw [sin_domAngle hm_odd hm3]
      have harg : Real.pi / (2 * m) = 2 * (Real.pi / (4 * m)) := by ring
      rw [harg, Real.cos_two_mul]; ring
    have hsq : gammaAmp n m ^ 2 ≤
        ((2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m))) ^ 2 := by
      rw [gammaAmp_eq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (vPhi_pos _ _).le, hnorm, ← pow_mul, mul_comm n 2, pow_mul, hdouble,
        vPhi_eq_div]
      have hc : ((2 : ℝ) ^ (n + 1)) ^ 2 *
          (((1 + Real.sin (domAngle m)) ^ n + (1 - Real.sin (domAngle m)) ^ n) /
            2 ^ (n + 1)) =
          2 * (2 * (1 + Real.sin (domAngle m))) ^ n +
            (2 : ℝ) ^ (n + 1) * (1 - Real.sin (domAngle m)) ^ n := by
        have h2pow : ((2 : ℝ) ^ (n + 1)) ^ 2 = (2 * (2 : ℝ) ^ n) * (2 : ℝ) ^ (n + 1) := by
          rw [sq, pow_succ]; ring
        rw [h2pow, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_pow]; ring
      rw [hc]
      exact le_add_of_nonneg_right
        (mul_nonneg (by positivity)
          (pow_nonneg (by linarith [Real.sin_le_one (domAngle m)]) n))
    rw [← Real.sqrt_sq (gammaAmp_nonneg n m),
      ← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1) * Real.sqrt (vPhi n (domAngle m)))]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hγ_le, hγ_ge⟩

private lemma modScale_pos {m : ℕ} (hm3 : 3 ≤ m) :
    (0 : ℝ) < m ∧ (3 : ℝ) ≤ m ∧ (0 : ℝ) < (m : ℝ) - 1 ∧
      0 < 2 * (m : ℝ) / ((m : ℝ) - 1) := by
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  refine ⟨by positivity, hm_ge3, by linarith, div_pos (by positivity) (by linarith)⟩

private lemma max_symm_bmodCorr_le_of_dvd_two_mul {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, n % (2 * m) = 0 →
      ∀ s : BoolPoly n, IsQuadraticPoly n s → IsSymmetricPoly n s →
        bmodCorr n m s ≤ (1 / Real.sqrt 2 + δ) * psiBound n m := by
  let C_m : ℝ := 2 * (m : ℝ) / ((m : ℝ) - 1)
  obtain ⟨hm_pos, _, _, hCm_pos⟩ := modScale_pos hm3
  obtain ⟨N₃₅, hN₃₅⟩ := abs_bmodCorr_sub_re_domAngle_le hm_odd hm3
    (by positivity : 0 < δ * C_m / 2)
  let φ_red := Real.pi / 2 - Real.pi / (2 * m)
  obtain ⟨hred_lo, hred_hi⟩ := domAngle_reduced_bounds hm3
  obtain ⟨hcos_nn, hcos_lt_sin, _, _, _⟩ := sin_cos_bounds_high hred_lo hred_hi.le
  let q₀ : ℝ := (1 + Real.cos φ_red) / (1 + Real.sin φ_red)
  have hq₀_nn : 0 ≤ q₀ := by
    dsimp only [q₀, φ_red] at *; exact div_nonneg (by linarith) (by linarith)
  have hq₀_lt1 : q₀ < 1 := by
    dsimp only [q₀, φ_red] at *
    exact (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hq₀_lt1
  let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
  have ⟨hr_pos, hr_lt1, _, _, _⟩ := cor_e_phi_bounds_explicit (n := 0) hm_odd hm3
  obtain ⟨N_r, hN_r⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / 4) hr_lt1
  refine ⟨max N₃₅ (max N₀ N_r), fun n hn hdvd s hs_quad hs_sym ↦ ?_⟩
  have hn35 : N₃₅ ≤ n := (le_max_left _ _).trans hn
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)
  have hnr : N_r ≤ n := le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)
  set v := Real.sqrt (vPhi n (domAngle m))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (vPhi_pos n _)
  obtain ⟨a, ha⟩ := hs_sym.exists_sum_choose hs_quad
  have hs_decomp : s = (a 1 • e1 n + a 2 • e2 n) + constPoly n (a 0) := by
    funext x
    rw [ha x, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, constPoly_apply, e1_eq_weight, e2_eq_choose, Nat.choose_one_right]
    ring
  rw [hs_decomp, bmodCorr_add_constPoly]
  set s₀ := a 1 • e1 n + a 2 • e2 n
  have hs₀_quad : IsQuadraticPoly n s₀ :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1)))
      (Submodule.smul_mem _ _ (isDegreeLE_esymmPoly n 2))
  have hre_ub : |(modExp n (domAngle m) s₀).re| ≤ (1 / Real.sqrt 2 + δ / 2) * v := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a 2) with ha2 | ha2
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_modExp_eq_modCorr]
      obtain ⟨hv_eq, hred_cases⟩ := modCorr_domAngle_eq_reduced hm_odd hm3 s₀
      have hsq_le : modCorr n (domAngle m) s₀ ^ 2 ≤ ((1 + Real.cos φ_red) / 2) ^ n := by
        have hlin_sq : ∀ u : BoolPoly n, (u = 0 ∨ u = e1 n) →
            modCorr n φ_red u ^ 2 ≤ ((1 + Real.cos φ_red) / 2) ^ n := by
          rintro u (rfl | rfl)
          · rw [modCorr_zero_sq]
          · rw [modCorr_e1_sq]
            exact pow_le_pow_left₀ (by linarith [Real.cos_le_one φ_red]) (by linarith) n
        rcases hred_cases with ⟨_, heq⟩ | ⟨_, heq⟩
        · rw [heq]
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a 1) with ha1 | ha1
          · refine hlin_sq _ (Or.inr ?_); dsimp only [s₀]; simp [ha1, ha2]
          · refine hlin_sq _ (Or.inl ?_)
            dsimp only [s₀]; simp only [ha1, ha2, one_smul, zero_smul, add_zero]
            funext x; exact CharTwo.add_self_eq_zero _
        · rw [heq]
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a 1) with ha1 | ha1
          · refine hlin_sq _ (Or.inl ?_); dsimp only [s₀]; simp [ha1, ha2]
          · refine hlin_sq _ (Or.inr ?_); dsimp only [s₀]; simp [ha1, ha2]
      have hq₀_pow : q₀ ^ n ≤ 1 / 4 :=
        (pow_le_pow_of_le_one hq₀_nn hq₀_lt1.le hn0).trans hN₀.le
      dsimp only [q₀, φ_red] at hq₀_pow hcos_nn hcos_lt_sin hv_eq hsq_le ⊢
      rw [div_pow, div_le_iff₀ (pow_pos (by linarith) n)] at hq₀_pow
      have hv_lb : ((1 + Real.sin (Real.pi / 2 - Real.pi / (2 * m))) / 2) ^ n / 2 ≤ v ^ 2 := by
        dsimp only [v]; rw [Real.sq_sqrt (vPhi_pos n _).le, hv_eq, vPhi_eq_div, div_pow, pow_succ,
          div_div]
        have hnn : 0 ≤ (1 - Real.sin (Real.pi / 2 - Real.pi / (2 * m))) ^ n :=
          pow_nonneg (by linarith [Real.sin_le_one (Real.pi / 2 - Real.pi / (2 * m))]) n
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hnn) (by positivity)
      have hsq2 : modCorr n (domAngle m) s₀ ^ 2 ≤ ((1 / Real.sqrt 2) * v) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hdiv2 : ((1 + Real.cos (Real.pi / 2 - Real.pi / (2 * m))) / 2) ^ n ≤
            (1 / 4) * ((1 + Real.sin (Real.pi / 2 - Real.pi / (2 * m))) / 2) ^ n := by
          rw [div_pow, div_pow, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hq₀_pow (by positivity)
        linarith
      have hle_rt2 : modCorr n (domAngle m) s₀ ≤ (1 / Real.sqrt 2) * v := by
        rw [← Real.sqrt_sq (show 0 ≤ modCorr n (domAngle m) s₀ from modCorrelation_nonneg _ _),
          ← Real.sqrt_sq (by positivity : 0 ≤ (1 / Real.sqrt 2) * v)]
        exact Real.sqrt_le_sqrt hsq2
      have hadd_pos : 0 ≤ (δ / 2) * v := by positivity
      have hid_lin : (1 / Real.sqrt 2 + δ / 2) * v = (1 / Real.sqrt 2) * v + (δ / 2) * v := by ring
      linarith
    · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hdvd
      have hchi_cos : |Real.cos (chiAngle (2 * m * q) m + Real.pi / 4)| = 1 / Real.sqrt 2 ∧
          |Real.cos (chiAngle (2 * m * q) m - Real.pi / 4)| = 1 / Real.sqrt 2 := by
        rw [chiAngle_eq_ite]
        have hdiv : ((2 * m * q : ℕ) : ℝ) * Real.pi / (4 * m) = (q : ℝ) * (Real.pi / 2) := by
          push_cast; rw [div_eq_iff (by positivity)]; ring
        rw [hdiv]
        split_ifs
        · simpa using abs_cos_int_half_pi_pm_quarter (q : ℤ)
        · simpa [neg_mul] using abs_cos_int_half_pi_pm_quarter (-(q : ℤ))
      obtain ⟨_, _, hc1, hc2, _⟩ := cor_e_phi_bounds_explicit (n := 2 * m * q) hm_odd hm3
      obtain ⟨hγ_le_2v, hγ_ge_rt2⟩ := gamma_bounds_helper (n := 2 * m * q) hm_odd hm3
      have h2v_ge_rt2 : Real.sqrt 2 ≤ (2 : ℝ) ^ (2 * m * q + 1) * v := hγ_ge_rt2.trans hγ_le_2v
      have hr_n : r_err ^ (2 * m * q) ≤ δ / 4 :=
        (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hnr).trans hN_r.le
      have herr : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * m * q) ≤
          (δ / 2) * ((2 : ℝ) ^ (2 * m * q + 1) * v) := by
        calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * m * q)
            ≤ Real.sqrt 2 * (δ / 4) := mul_le_mul_of_nonneg_left hr_n (by positivity)
          _ ≤ ((2 : ℝ) ^ (2 * m * q + 1) * v) * (δ / 4) :=
              mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
          _ ≤ (δ / 2) * ((2 : ℝ) ^ (2 * m * q + 1) * v) := by
              nlinarith [mul_pos (by positivity : 0 < (2 : ℝ) ^ (2 * m * q + 1)) hv_pos]
      have hrearr : (1 / Real.sqrt 2) * ((2 : ℝ) ^ (2 * m * q + 1) * v) +
          (δ / 2) * ((2 : ℝ) ^ (2 * m * q + 1) * v) =
          (2 : ℝ) ^ (2 * m * q + 1) * ((1 / Real.sqrt 2 + δ / 2) * v) := by ring
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a 1) with ha1 | ha1
      · have hs₀_eq : s₀ = e2 (2 * m * q) := by dsimp only [s₀]; simp [ha1, ha2]
        rw [hs₀_eq]
        have hhi := (abs_le.mp hc1).2
        rw [hchi_cos.1] at hhi
        have hprod := mul_le_mul_of_nonneg_left hγ_le_2v (by positivity : 0 ≤ 1 / Real.sqrt 2)
        have h2 : (2 : ℝ) ^ (2 * m * q + 1) * |(modExp (2 * m * q) (domAngle m)
            (e2 (2 * m * q))).re| ≤
            (2 : ℝ) ^ (2 * m * q + 1) * ((1 / Real.sqrt 2 + δ / 2) * v) := by
          dsimp only [v] at *; linarith
        exact le_of_mul_le_mul_left h2 (by positivity)
      · have hs₀_eq : s₀ = e2 (2 * m * q) + e1 (2 * m * q) := by
          dsimp only [s₀]; simp [ha1, ha2, add_comm]
        rw [hs₀_eq]
        have hhi := (abs_le.mp hc2).2
        rw [hchi_cos.2] at hhi
        have hprod := mul_le_mul_of_nonneg_left hγ_le_2v (by positivity : 0 ≤ 1 / Real.sqrt 2)
        have h2 : (2 : ℝ) ^ (2 * m * q + 1) * |(modExp (2 * m * q) (domAngle m)
            (e2 (2 * m * q) + e1 (2 * m * q))).re| ≤
            (2 : ℝ) ^ (2 * m * q + 1) * ((1 / Real.sqrt 2 + δ / 2) * v) := by
          dsimp only [v] at *; linarith
        exact le_of_mul_le_mul_left h2 (by positivity)
  have h35 := (abs_le.mp (hN₃₅ n hn35 s₀ hs₀_quad)).2
  rw [psiBound_eq]
  have hm1 := mul_le_mul_of_nonneg_left hre_ub hCm_pos.le
  have halg : C_m * ((1 / Real.sqrt 2 + δ / 2) * v) + δ * C_m / 2 * v =
      (1 / Real.sqrt 2 + δ) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) := by
    dsimp only [C_m]; ring
  dsimp only [C_m, v] at *
  linarith

/-! ### Formalization-note counterexample for literal `x_1 + s'` when `m % 4 = 1` (`m = 5`) -/

/-- **Formalization-note counterexample for Theorem 6 Item 3 (`\label{thm:boolean-theorem-modm}`,
`corr_may17.tex:478` vs `2020-2021`)**: for every odd `m ≥ 3` with `m % 4 = 1` (e.g. `m = 5`),
for all sufficiently large `n` with `n % (4 * m) = 0`, the literal polynomial family
`x_1 + s'(x_2, ..., x_n)` (`s' ∈ {e^2, e^2 + e^1}`) has **strictly smaller** `B_m` correlation
than `max_{s ∈ {e^2, e^2 + e^1}} B_m(s)`. -/
theorem boolean_modm_item3_literal_x1_counterexample {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hm1 : m % 4 = 1) :
    ∃ N : ℕ, ∀ n ≥ N, n % (4 * m) = 0 →
      max (bmodCorr n m (x1Poly n + tailPoly (e2 (n - 1))))
        (bmodCorr n m (x1Poly n + tailPoly (e2 (n - 1) + e1 (n - 1)))) <
        max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n)) := by
  let C_m : ℝ := 2 * (m : ℝ) / ((m : ℝ) - 1)
  obtain ⟨hm_pos, hm_ge3, _, hCm_pos⟩ := modScale_pos hm3
  have htan_pos : 0 < Real.tan (Real.pi / (4 * m)) := by
    refine Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  let gap : ℝ := Real.tan (Real.pi / (4 * m)) / (4 * Real.sqrt 2)
  have hgap_pos : 0 < gap := by positivity
  obtain ⟨N₃₅, hN₃₅⟩ := abs_bmodCorr_sub_re_domAngle_le hm_odd hm3
    (by positivity : 0 < gap * C_m / 2)
  let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
  have ⟨hr_pos, hr_lt1, _, _, _⟩ := cor_e_phi_bounds_explicit (n := 0) hm_odd hm3
  obtain ⟨N_r, hN_r⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < gap / 4) hr_lt1
  refine ⟨max N₃₅ (max (N_r + 1) 2), fun n hn hmod0 ↦ ?_⟩
  have hn35 : N₃₅ ≤ n := (le_max_left _ _).trans hn
  have hnr1 : N_r + 1 ≤ n := le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)
  have hn_ge2 : 2 ≤ n := le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)
  set v := Real.sqrt (vPhi n (domAngle m))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (vPhi_pos n _)
  obtain ⟨hγ_le_2v, hγ_ge_rt2⟩ := gamma_bounds_helper (n := n) hm_odd hm3
  have h2v_ge_rt2 : Real.sqrt 2 ≤ (2 : ℝ) ^ (n + 1) * v := hγ_ge_rt2.trans hγ_le_2v
  have hsym_lb : (1 / Real.sqrt 2 - gap) * psiBound n m ≤
      max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n)) := by
    obtain ⟨q, hnq⟩ := Nat.dvd_of_mod_eq_zero hmod0
    have hchi_cos : |Real.cos (chiAngle n m + Real.pi / 4)| = 1 / Real.sqrt 2 := by
      rw [hnq, chiAngle_eq_ite]
      have hdiv : ((4 * m * q : ℕ) : ℝ) * Real.pi / (4 * m) = (2 * q : ℝ) * (Real.pi / 2) := by
        push_cast; rw [div_eq_iff (by positivity)]; ring
      rw [hdiv]; split_ifs
      · simpa using (abs_cos_int_half_pi_pm_quarter (2 * (q : ℤ))).1
      · simpa [neg_mul] using (abs_cos_int_half_pi_pm_quarter (-(2 * (q : ℤ)))).1
    obtain ⟨_, _, hc1, _, hc3⟩ := cor_e_phi_bounds_explicit (n := n) hm_odd hm3
    have hr_n : r_err ^ n ≤ gap / 4 :=
      (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans hN_r.le
    have hr_2n : r_err ^ (2 * n) ≤ gap / 4 :=
      (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans hN_r.le
    have herr_n : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ n ≤
        (gap / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
      calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ n
          ≤ Real.sqrt 2 * (gap / 4) := mul_le_mul_of_nonneg_left hr_n (by positivity)
        _ ≤ ((2 : ℝ) ^ (n + 1) * v) * (gap / 4) :=
            mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
        _ = (gap / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
    have herr_2n : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n) ≤
        (gap / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
      calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n)
          ≤ Real.sqrt 2 * (gap / 4) := mul_le_mul_of_nonneg_left hr_2n (by positivity)
        _ ≤ ((2 : ℝ) ^ (n + 1) * v) * (gap / 4) :=
            mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
        _ = (gap / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
    have hγ_lb : (1 - gap / 4) * ((2 : ℝ) ^ (n + 1) * v) ≤ gammaAmp n m := by
      have h3 := (abs_le.mp hc3).2
      dsimp only [v] at *
      linarith
    have hlo := (abs_le.mp hc1).1
    rw [hchi_cos] at hlo
    have h1rt2_le1 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (by positivity), ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hprod := mul_le_mul_of_nonneg_left hγ_lb (by positivity : 0 ≤ 1 / Real.sqrt 2)
    have hmul_le : (1 / Real.sqrt 2) * ((gap / 4) * ((2 : ℝ) ^ (n + 1) * v)) ≤
        1 * ((gap / 4) * ((2 : ℝ) ^ (n + 1) * v)) :=
      mul_le_mul_of_nonneg_right h1rt2_le1 (by positivity)
    have hid1 : (1 / Real.sqrt 2) * ((1 - gap / 4) * ((2 : ℝ) ^ (n + 1) * v)) =
        (1 / Real.sqrt 2) * ((2 : ℝ) ^ (n + 1) * v) -
          (1 / Real.sqrt 2) * ((gap / 4) * ((2 : ℝ) ^ (n + 1) * v)) := by ring
    have hid2 : (2 : ℝ) ^ (n + 1) * ((1 / Real.sqrt 2 - gap / 2) * v) =
        (1 / Real.sqrt 2) * ((2 : ℝ) ^ (n + 1) * v) -
          2 * ((gap / 4) * ((2 : ℝ) ^ (n + 1) * v)) := by ring
    have h2 : (2 : ℝ) ^ (n + 1) * ((1 / Real.sqrt 2 - gap / 2) * v) ≤
        (2 : ℝ) ^ (n + 1) * |(modExp n (domAngle m) (e2 n)).re| := by linarith
    have hre_lb := le_of_mul_le_mul_left h2 (by positivity)
    have h35_e2 := (abs_le.mp (hN₃₅ n hn35 (e2 n) (isDegreeLE_esymmPoly n 2))).1
    refine le_trans ?_ (le_max_left _ _)
    rw [psiBound_eq]
    have hm1_mul := mul_le_mul_of_nonneg_left hre_lb hCm_pos.le
    have halg : (1 / Real.sqrt 2 - gap) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) =
        C_m * ((1 / Real.sqrt 2 - gap / 2) * v) - gap * C_m / 2 * v := by
      dsimp only [C_m]; ring
    dsimp only [C_m, v] at *
    linarith
  -- Upper bound `x1Poly n + tailPoly s'` for both `s' ∈ {e2 (n-1), e2 (n-1) + e1 (n-1)}`.
  have hdom_eq : domAngle m = Real.pi / 2 - Real.pi / (2 * m) := by
    obtain ⟨_, _, hcases⟩ := closestQuarter_spec hm_odd hm3
    rcases hcases with ⟨hm3', _⟩ | ⟨_, h4⟩
    · omega
    · have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) - 1) / 4 := by
        have hc : 4 * (closestQuarter m : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h4
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hc; linarith
      rw [domAngle_eq, hℓ]; field_simp [hm_pos.ne']; ring
  have hlt4 : Real.pi / (4 * m) < Real.pi / 4 :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hcos_gt_sin : Real.sin (Real.pi / (4 * m)) < Real.cos (Real.pi / (4 * m)) := by
    have hdiv_pos : 0 < Real.pi / (4 * (m : ℝ)) := by positivity
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hlt4
    have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hlt4
    rw [Real.cos_pi_div_four] at hc
    rw [Real.sin_pi_div_four] at hs
    linarith
  have hnorm_x1 : ‖(1 - Complex.exp ((domAngle m : ℂ) * Complex.I)) / 2‖ =
      (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) / Real.sqrt 2 := by
    have h1 := modCorr_e1_sq 1 (domAngle m)
    rw [← norm_modExp_eq_modCorr, modExp_e1, pow_one, pow_one] at h1
    have hrhs_nn : 0 ≤ (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) /
        Real.sqrt 2 := div_nonneg (by linarith) (by positivity)
    have hsq_eq : ((Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) /
        Real.sqrt 2) ^ 2 = (1 - Real.cos (domAngle m)) / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), hdom_eq, Real.cos_pi_div_two_sub]
      have harg : Real.pi / (2 * m) = 2 * (Real.pi / (4 * m)) := by ring
      rw [harg, Real.sin_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / (4 * m))
      calc
        (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) ^ 2 / 2
            = (Real.sin (Real.pi / (4 * m)) ^ 2 + Real.cos (Real.pi / (4 * m)) ^ 2 -
                2 * Real.sin (Real.pi / (4 * m)) * Real.cos (Real.pi / (4 * m))) / 2 := by ring
        _ = (1 - 2 * Real.sin (Real.pi / (4 * m)) * Real.cos (Real.pi / (4 * m))) / 2 := by
              rw [hsc]
    rw [← hsq_eq] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn, h1]
  have hub_each : ∀ s' : BoolPoly (n - 1),
      (s' = e2 (n - 1) ∨ s' = e2 (n - 1) + e1 (n - 1)) →
      bmodCorr n m (x1Poly n + tailPoly s') < (1 / Real.sqrt 2 - gap) * psiBound n m := by
    intro s' hs'_or
    have hq_s' : IsQuadraticPoly n (x1Poly n + tailPoly s') := by
      refine Submodule.add_mem _ (isQuadraticPoly_x1Poly n) (isDegreeLE_tailPoly ?_)
      rcases hs'_or with rfl | rfl
      · exact isDegreeLE_esymmPoly _ 2
      · exact Submodule.add_mem _ (isDegreeLE_esymmPoly _ 2)
          (lowDegree_mono (by decide) (isDegreeLE_esymmPoly _ 1))
    have hexp_q : modExp n (domAngle m) (x1Poly n + tailPoly s') =
        ((1 - Complex.exp ((domAngle m : ℂ) * Complex.I)) / 2) *
          modExp (n - 1) (domAngle m) s' := by
      have h1 := modExp_x1_add_tailPoly (by omega : 1 ≤ n) (domAngle m) 1 s'
      simpa [sub_eq_add_neg] using h1
    obtain ⟨he2_ex, he21_ex⟩ := modExp_e2_exact (n - 1) (domAngle m)
    obtain ⟨hnorm_sub, _, hnorm_add⟩ := one_sub_I_exp_domAngle hm_odd hm3
    have hnorm_s' : ‖modExp (n - 1) (domAngle m) s'‖ ≤
        (Real.sqrt 2 * (2 * Real.cos (Real.pi / (4 * m))) ^ (n - 1) +
          Real.sqrt 2 * r_err ^ (n - 1)) / (2 : ℝ) ^ n := by
      have hn_sub : n - 1 + 1 = n := by omega
      have h1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 ∧ ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
        have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 ∧ ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply]; norm_num
        exact ⟨by rw [← Real.sqrt_sq (norm_nonneg _), hsq.1],
          by rw [← Real.sqrt_sq (norm_nonneg _), hsq.2]⟩
      rcases hs'_or with rfl | rfl
      · rw [he2_ex, hn_sub, norm_div, norm_pow, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_mul, norm_mul, h1I.1, h1I.2, norm_pow, norm_pow, hnorm_sub, hnorm_add]
      · rw [he21_ex, hn_sub, norm_div, norm_pow, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
        rw [norm_mul, norm_mul, h1I.2, h1I.1, norm_pow, norm_pow, hnorm_sub, hnorm_add]
    have hcos_pos : 0 < Real.cos (Real.pi / (4 * m)) := by
      have hdiv_pos : 0 < Real.pi / (4 * (m : ℝ)) := by positivity
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        hlt4.trans (by linarith [Real.pi_pos])⟩
    have hre_lt : |(modExp n (domAngle m) (x1Poly n + tailPoly s')).re| <
        (1 / Real.sqrt 2 - 2 * gap) * v := by
      refine (Complex.abs_re_le_norm _).trans_lt ?_
      rw [hexp_q, norm_mul, hnorm_x1]
      refine (mul_le_mul_of_nonneg_left hnorm_s'
        (div_nonneg (by linarith [hcos_gt_sin]) (by positivity))).trans_lt ?_
      have htan_eq : (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) / Real.sqrt 2 *
          (Real.sqrt 2 * (2 * Real.cos (Real.pi / (4 * m))) ^ (n - 1) / (2 : ℝ) ^ n) =
          (1 / Real.sqrt 2 - 4 * gap) * (gammaAmp n m / (2 : ℝ) ^ (n + 1)) := by
        rw [gammaAmp_eq]; dsimp only [gap]
        rw [hnorm_sub, Real.tan_eq_sin_div_cos]
        have hn1 : (2 * Real.cos (Real.pi / (4 * m))) ^ n =
            2 * Real.cos (Real.pi / (4 * m)) * (2 * Real.cos (Real.pi / (4 * m))) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
        rw [hn1, pow_succ]
        field_simp [hcos_pos.ne']
      have hmain_term : (1 / Real.sqrt 2 - 4 * gap) * (gammaAmp n m / (2 : ℝ) ^ (n + 1)) ≤
          (1 / Real.sqrt 2 - 4 * gap) * v := by
        have hcoeff_nn : 0 ≤ 1 / Real.sqrt 2 - 4 * gap := by
          dsimp only [gap]
          have htan_lt1 : Real.tan (Real.pi / (4 * m)) < 1 := by
            rw [Real.tan_eq_sin_div_cos, div_lt_one hcos_pos]; exact hcos_gt_sin
          have : 1 / Real.sqrt 2 - 4 * (Real.tan (Real.pi / (4 * m)) / (4 * Real.sqrt 2)) =
              (1 - Real.tan (Real.pi / (4 * m))) / Real.sqrt 2 := by ring
          rw [this]; exact div_nonneg (by linarith) (by positivity)
        have hdiv_le : gammaAmp n m / (2 : ℝ) ^ (n + 1) ≤ v := by
          rw [div_le_iff₀ (by positivity)]; linarith [hγ_le_2v]
        exact mul_le_mul_of_nonneg_left hdiv_le hcoeff_nn
      have herr_term : (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) /
          Real.sqrt 2 * (Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n) ≤ gap * v := by
        have hcs_le1 : Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m)) ≤ 1 := by
          have hs_pos : 0 < Real.sin (Real.pi / (4 * m)) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity)
              (hlt4.trans (by linarith [Real.pi_pos]))
          linarith [Real.cos_le_one (Real.pi / (4 * m))]
        have hr_nm1 : r_err ^ (n - 1) ≤ gap / 4 :=
          (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans hN_r.le
        have hinv2 : 1 / (2 : ℝ) ^ n ≤ Real.sqrt 2 * v := by
          rw [div_le_iff₀ (by positivity)]
          calc
            (1 : ℝ) = Real.sqrt 2 * (Real.sqrt 2 / 2) := by
              rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num), div_self two_ne_zero]
            _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ (n + 1) * v / 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2v_ge_rt2 zero_le_two)
                (by positivity)
            _ = Real.sqrt 2 * v * (2 : ℝ) ^ n := by rw [pow_succ]; ring
        have hrt2_lt4 : Real.sqrt 2 ≤ 4 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hsimp : (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) / Real.sqrt 2 *
            (Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n) =
            (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) *
              r_err ^ (n - 1) * (1 / (2 : ℝ) ^ n) := by field_simp
        rw [hsimp]
        calc
          (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) *
              r_err ^ (n - 1) * (1 / (2 : ℝ) ^ n)
              ≤ 1 * (gap / 4) * (Real.sqrt 2 * v) := by
                refine mul_le_mul (mul_le_mul hcs_le1 hr_nm1 (by positivity) zero_le_one)
                  hinv2 (by positivity) (by positivity)
          _ = (Real.sqrt 2 / 4) * (gap * v) := by ring
          _ ≤ 1 * (gap * v) :=
                mul_le_mul_of_nonneg_right (by linarith [hrt2_lt4])
                  (mul_nonneg hgap_pos.le hv_pos.le)
          _ = gap * v := one_mul _
      have hsplit_sum : (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) /
          Real.sqrt 2 * ((Real.sqrt 2 * (2 * Real.cos (Real.pi / (4 * m))) ^ (n - 1) +
            Real.sqrt 2 * r_err ^ (n - 1)) / (2 : ℝ) ^ n) =
          (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) / Real.sqrt 2 *
            (Real.sqrt 2 * (2 * Real.cos (Real.pi / (4 * m))) ^ (n - 1) / (2 : ℝ) ^ n) +
          (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) / Real.sqrt 2 *
            (Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n) := by ring
      rw [hsplit_sum, htan_eq]
      calc
        (1 / Real.sqrt 2 - 4 * gap) * (gammaAmp n m / (2 : ℝ) ^ (n + 1)) +
            (Real.cos (Real.pi / (4 * m)) - Real.sin (Real.pi / (4 * m))) / Real.sqrt 2 *
              (Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n)
            ≤ (1 / Real.sqrt 2 - 4 * gap) * v + gap * v := add_le_add hmain_term herr_term
        _ = (1 / Real.sqrt 2 - 3 * gap) * v := by ring
        _ < (1 / Real.sqrt 2 - 2 * gap) * v :=
              mul_lt_mul_of_pos_right (by linarith) hv_pos
    have h35 := (abs_le.mp (hN₃₅ n hn35 _ hq_s')).2
    rw [psiBound_eq]
    have hm_lt := mul_lt_mul_of_pos_left hre_lt hCm_pos
    have halg : C_m * ((1 / Real.sqrt 2 - 2 * gap) * v) + gap * C_m / 2 * v <
        (1 / Real.sqrt 2 - gap) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) := by
      calc
        C_m * ((1 / Real.sqrt 2 - 2 * gap) * v) + gap * C_m / 2 * v
            = (1 / Real.sqrt 2 - 3 * gap / 2) * (C_m * v) := by ring
        _ < (1 / Real.sqrt 2 - gap) * (C_m * v) :=
              mul_lt_mul_of_pos_right (by linarith) (mul_pos hCm_pos hv_pos)
        _ = (1 / Real.sqrt 2 - gap) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) := rfl
    dsimp only [C_m, v] at *
    linarith
  exact (max_lt (hub_each _ (Or.inl rfl)) (hub_each _ (Or.inr rfl))).trans_le hsym_lb

/-- Specialization of `boolean_modm_item3_literal_x1_counterexample` to `m = 5` (`n = 20 k`). -/
theorem boolean_modm_item3_five_counterexample :
    ∃ N : ℕ, ∀ n ≥ N, n % 20 = 0 →
      max (bmodCorr n 5 (x1Poly n + tailPoly (e2 (n - 1))))
        (bmodCorr n 5 (x1Poly n + tailPoly (e2 (n - 1) + e1 (n - 1)))) <
        max (bmodCorr n 5 (e2 n)) (bmodCorr n 5 (e2 n + e1 n)) := by
  simpa using boolean_modm_item3_literal_x1_counterexample (m := 5) ⟨2, rfl⟩ (by decide) rfl

/-! ### Sharp Theorem 6 Item 3 (`m % 4 = 3` literal & general odd `m ≥ 3`) -/

/-- Polar evaluation of `modExp n (domAngle m) (b_opt • x1Poly n + tailPoly s')` when
`n % (4 * m) = 0 ∨ n % (4 * m) = 2 * m`: choosing `b_opt = 1` when `m % 4 = 3` and `b_opt = 0`
when `m % 4 = 1`, one of `s' ∈ {e2 (n - 1), e2 (n - 1) + e1 (n - 1)}` achieves
`|(modExp).re| ≥ ((1 + tan(π / (4m))) / √2) * (gammaAmp n m / 2^(n + 1))`
`- √2 * r_err^(n - 1) / 2^n`.
-/
private lemma exists_tail_re_modExp_lb {n m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hn : 2 ≤ n)
    (hmod : n % (4 * m) = 0 ∨ n % (4 * m) = 2 * m) :
    let b_opt : ZMod 2 := if m % 4 = 3 then 1 else 0
    let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
    ∃ s' : BoolPoly (n - 1),
      (s' = e2 (n - 1) ∨ s' = e2 (n - 1) + e1 (n - 1)) ∧
      ((1 + Real.tan (Real.pi / (4 * m))) / Real.sqrt 2) *
          (gammaAmp n m / (2 : ℝ) ^ (n + 1)) -
        Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n ≤
      |(modExp n (domAngle m) (b_opt • x1Poly n + tailPoly s')).re| := by
  intro b_opt r_err
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  set β : ℝ := Real.pi / (4 * m)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_lt4 : β < Real.pi / 4 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  have hcos_β_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ_lt4.trans (by linarith [Real.pi_pos])⟩
  -- Half-angle identity `1 + exp(i (2 θ)) = 2 cos θ * exp(i θ)`.
  have hhalf_add : ∀ θ : ℝ,
      1 + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.cos θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun θ ↦ by
    rw [Complex.ofReal_mul 2 (Real.cos θ), Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
      neg_mul]
    have h1 : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -h1 - h2
  have hsq2_c : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
    have hr : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_self two_ne_zero]
    exact_mod_cast hr
  have h1_add_I : (1 + Complex.I : ℂ) =
      (Real.sqrt 2 : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rw [mul_add, ← mul_assoc, hsq2_c, one_mul]
  have h1_sub_I : (1 - Complex.I : ℂ) =
      (Real.sqrt 2 : ℂ) * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    have hrew : (Real.sqrt 2 : ℂ) *
        ((Real.sqrt 2 : ℂ) / 2 + -((Real.sqrt 2 : ℂ) / 2) * Complex.I) =
        (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) -
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2)) * Complex.I := by ring
    rw [hrew, hsq2_c, one_mul]
  obtain ⟨hnorm_sub, hpol_sub, hnorm_add⟩ := one_sub_I_exp_domAngle hm_odd hm3
  set ω_ℓ : ℂ := Complex.exp ((domAngle m : ℂ) * Complex.I)
  -- Polar form of `(1 + (-1)^b_opt * ω_ℓ) / 2 = cos(π/4 - β) * exp(i (± (π/4 - β)))`!
  have hfront : (1 + ((-1 : ℂ) ^ b_opt.val) * ω_ℓ) / 2 =
      (Real.cos (Real.pi / 4 - β) : ℂ) *
        Complex.exp (((if m % 4 = 3 then -(Real.pi / 4 - β) else Real.pi / 4 - β : ℝ) : ℂ) *
          Complex.I) := by
    obtain ⟨_, _, hcases⟩ := closestQuarter_spec hm_odd hm3
    rcases hcases with ⟨hm4, h4⟩ | ⟨hm4, h4⟩
    · dsimp only [b_opt]
      simp only [hm4, ↓reduceIte, show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_mul]
      have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) + 1) / 4 := by
        have : 4 * (closestQuarter m : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h4
        linarith
      have hdom : domAngle m = Real.pi + 2 * (-(Real.pi / 4 - β)) := by
        rw [domAngle_eq]; dsimp only [β]; rw [hℓ]; field_simp [hm_pos.ne']; ring
      have hneg_ω : -ω_ℓ = Complex.exp (((2 * (-(Real.pi / 4 - β)) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ω_ℓ]
        have hpi : (-1 : ℂ) = Complex.exp ((-Real.pi : ℝ) * Complex.I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
            Real.sin_neg, Real.cos_pi, Real.sin_pi]; simp
        calc -Complex.exp ((domAngle m : ℂ) * Complex.I)
            = Complex.exp ((-Real.pi : ℝ) * Complex.I) *
                Complex.exp ((domAngle m : ℂ) * Complex.I) := by rw [← hpi]; ring
          _ = _ := by rw [← Complex.exp_add, hdom]; congr 1; push_cast; ring
      rw [hneg_ω, hhalf_add, Real.cos_neg]
      push_cast; ring
    · have hno3 : m % 4 ≠ 3 := by omega
      dsimp only [b_opt]; simp only [hno3, ↓reduceIte, ZMod.val_zero, pow_zero, one_mul]
      have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) - 1) / 4 := by
        have hc : 4 * (closestQuarter m : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h4
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hc; linarith
      have hdom : domAngle m = 2 * (Real.pi / 4 - β) := by
        rw [domAngle_eq]; dsimp only [β]; rw [hℓ]; field_simp [hm_pos.ne']
      have hpos_ω : ω_ℓ = Complex.exp (((2 * (Real.pi / 4 - β) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ω_ℓ]; rw [hdom]
      rw [hpos_ω, hhalf_add]
      push_cast; ring
  -- Amplitude identity `cos(π/4 - β) * √2 * (2 cos β)^(n - 1) / 2^n = ((1 + tan β) / √2) *
  -- (gammaAmp n m / 2^(n + 1))`!
  have hamp_eq : Real.cos (Real.pi / 4 - β) * Real.sqrt 2 *
      (2 * Real.cos β) ^ (n - 1) / (2 : ℝ) ^ n =
      ((1 + Real.tan β) / Real.sqrt 2) * (gammaAmp n m / (2 : ℝ) ^ (n + 1)) := by
    have hcos_sub : Real.cos (Real.pi / 4 - β) = (Real.cos β + Real.sin β) / Real.sqrt 2 := by
      rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff (by positivity)]
      calc
        (Real.sqrt 2 / 2 * Real.cos β + Real.sqrt 2 / 2 * Real.sin β) * Real.sqrt 2
            = (Real.cos β + Real.sin β) * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
        _ = Real.cos β + Real.sin β := by rw [Real.mul_self_sqrt (by norm_num)]; ring
    rw [gammaAmp_eq, hnorm_sub, hcos_sub, Real.tan_eq_sin_div_cos]
    change (Real.cos β + Real.sin β) / Real.sqrt 2 * Real.sqrt 2 *
      (2 * Real.cos β) ^ (n - 1) / (2 : ℝ) ^ n =
      ((1 + Real.sin β / Real.cos β) / Real.sqrt 2) *
        (Real.sqrt 2 * (2 * Real.cos β) ^ n / (2 : ℝ) ^ (n + 1))
    have hn1 : (2 * Real.cos β) ^ n = 2 * Real.cos β * (2 * Real.cos β) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    rw [hn1, pow_succ]
    field_simp [hcos_β_pos.ne']
  obtain ⟨he2_ex, he21_ex⟩ := modExp_e2_exact (n - 1) (domAngle m)
  have hn_sub : n - 1 + 1 = n := by omega
  have h1I_norm : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 ∧ ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [h1_add_I, h1_sub_I, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr two_pos), Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨rfl, rfl⟩
  -- Choose `s'` among `e2 (n - 1)` and `e2 (n - 1) + e1 (n - 1)` so the total phase is an integer
  -- multiple of `π`!
  -- Specifically:
  -- * `(m % 4 = 3, n % (4m) = 0)` -> `e2 (n - 1)`
  -- * `(m % 4 = 3, n % (4m) = 2m)` -> `e2 (n - 1) + e1 (n - 1)`
  -- * `(m % 4 ≠ 3, n % (4m) = 0)` -> `e2 (n - 1) + e1 (n - 1)`
  -- * `(m % 4 ≠ 3, n % (4m) = 2m)` -> `e2 (n - 1)`
  obtain ⟨q, hnq⟩ : ∃ q : ℕ, n = 4 * m * q + n % (4 * m) :=
    ⟨n / (4 * m), (Nat.div_add_mod n (4 * m)).symm⟩
  -- Helper: for any `c_pm : ℂ`, `θ_pm : ℝ`, and `z_int : ℤ`, if `c_pm = √2 * exp(i θ_pm)` and the
  -- combined phase equals `z_int * π`, then `|(front * ((c_pm * (1 - i ω_ℓ)^(n-1) + c_other * (1 +
  -- i ω_ℓ)^(n-1)) / 2^n)).re| ≥ amp - √2 * r_err^(n-1) / 2^n`!
  have hphase_eval : ∀ (s' : BoolPoly (n - 1)) (c₁ c₂ : ℂ) (θ₁ : ℝ) (z : ℤ),
      modExp (n - 1) (domAngle m) s' =
        (c₁ * (1 - Complex.I * ω_ℓ) ^ (n - 1) + c₂ * (1 + Complex.I * ω_ℓ) ^ (n - 1)) /
          (2 : ℂ) ^ n →
      c₁ = (Real.sqrt 2 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) →
      ‖c₂‖ = Real.sqrt 2 →
      (if m % 4 = 3 then -(Real.pi / 4 - β) else Real.pi / 4 - β) + θ₁ +
        ((n - 1 : ℕ) : ℝ) * (if m % 4 = 3 then β else -β) = (z : ℝ) * Real.pi →
      ((1 + Real.tan β) / Real.sqrt 2) * (gammaAmp n m / (2 : ℝ) ^ (n + 1)) -
          Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n ≤
        |(modExp n (domAngle m) (b_opt • x1Poly n + tailPoly s')).re| := by
    intro s' c₁ c₂ θ₁ z hs'_ex hc₁ hc₂_norm htot_ang
    rw [modExp_x1_add_tailPoly (by omega : 1 ≤ n) (domAngle m) b_opt s', hs'_ex, hfront]
    set φ₀ : ℝ := if m % 4 = 3 then -(Real.pi / 4 - β) else Real.pi / 4 - β
    set α : ℝ := if m % 4 = 3 then β else -β
    have hpol_pow : (1 - Complex.I * ω_ℓ) ^ (n - 1) =
        (((2 * Real.cos β) ^ (n - 1) : ℝ) : ℂ) *
          Complex.exp (((((n - 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
      have hpol' : 1 - Complex.I * ω_ℓ =
          ((2 * Real.cos β : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := hpol_sub
      rw [hpol', mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 1; congr 1; push_cast; ring
    -- Split into dominant term + error term!
    set domC : ℂ := (Real.cos (Real.pi / 4 - β) : ℂ) *
      Complex.exp ((φ₀ : ℂ) * Complex.I) * (c₁ * (1 - Complex.I * ω_ℓ) ^ (n - 1)) / (2 : ℂ) ^ n
    set errC : ℂ := (Real.cos (Real.pi / 4 - β) : ℂ) *
      Complex.exp ((φ₀ : ℂ) * Complex.I) * (c₂ * (1 + Complex.I * ω_ℓ) ^ (n - 1)) / (2 : ℂ) ^ n
    have hsplit : (Real.cos (Real.pi / 4 - β) : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) *
        ((c₁ * (1 - Complex.I * ω_ℓ) ^ (n - 1) + c₂ * (1 + Complex.I * ω_ℓ) ^ (n - 1)) /
          (2 : ℂ) ^ n) = domC + errC := by
      dsimp only [domC, errC]; ring
    rw [hsplit, Complex.add_re]
    -- Compute `|domC.re|`:
    have hdom_re : |domC.re| =
        ((1 + Real.tan β) / Real.sqrt 2) * (gammaAmp n m / (2 : ℝ) ^ (n + 1)) := by
      dsimp only [domC]
      rw [hc₁, hpol_pow]
      have hcomb : (Real.cos (Real.pi / 4 - β) : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) *
          ((Real.sqrt 2 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) *
            ((((2 * Real.cos β) ^ (n - 1) : ℝ) : ℂ) *
              Complex.exp (((((n - 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I))) / (2 : ℂ) ^ n =
          ((Real.cos (Real.pi / 4 - β) * Real.sqrt 2 * (2 * Real.cos β) ^ (n - 1) /
              (2 : ℝ) ^ n : ℝ) : ℂ) *
            Complex.exp ((((z : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
        have hexp_sum : Complex.exp ((φ₀ : ℂ) * Complex.I) *
            (Complex.exp ((θ₁ : ℂ) * Complex.I) *
              Complex.exp (((((n - 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I)) =
            Complex.exp ((((z : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← htot_ang]
          congr 1; push_cast; ring
        calc
          (Real.cos (Real.pi / 4 - β) : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) *
              ((Real.sqrt 2 : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) *
                ((((2 * Real.cos β) ^ (n - 1) : ℝ) : ℂ) *
                  Complex.exp (((((n - 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I))) / (2 : ℂ) ^ n
              = ((Real.cos (Real.pi / 4 - β) : ℂ) * (Real.sqrt 2 : ℂ) *
                  (((2 * Real.cos β) ^ (n - 1) : ℝ) : ℂ) / (2 : ℂ) ^ n) *
                (Complex.exp ((φ₀ : ℂ) * Complex.I) *
                  (Complex.exp ((θ₁ : ℂ) * Complex.I) *
                    Complex.exp (((((n - 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I))) := by ring
          _ = ((Real.cos (Real.pi / 4 - β) * Real.sqrt 2 * (2 * Real.cos β) ^ (n - 1) /
                (2 : ℝ) ^ n : ℝ) : ℂ) *
              Complex.exp ((((z : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
                rw [hexp_sum]; push_cast; ring
      rw [hcomb, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      have hamp_nn : 0 ≤ Real.cos (Real.pi / 4 - β) * Real.sqrt 2 *
          (2 * Real.cos β) ^ (n - 1) / (2 : ℝ) ^ n := by
        have hc_pos : 0 ≤ Real.cos (Real.pi / 4 - β) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        positivity
      rw [abs_mul, abs_of_nonneg hamp_nn, abs_cos_int_mul_pi z, mul_one, hamp_eq]
    -- Bound `|errC.re| ≤ √2 * r_err ^ (n - 1) / 2 ^ n`!
    have herr_re : |errC.re| ≤ Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n := by
      refine (Complex.abs_re_le_norm _).trans ?_
      dsimp only [errC]
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one, hc₂_norm, norm_pow, hnorm_add, norm_pow,
        Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hc_le1 : |Real.cos (Real.pi / 4 - β)| ≤ 1 := Real.abs_cos_le_one _
      have hsin_β_pos : 0 < Real.sin β :=
        Real.sin_pos_of_pos_of_lt_pi hβ_pos (hβ_lt4.trans (by linarith [Real.pi_pos]))
      have hr_nn : 0 ≤ r_err := by
        change 0 ≤ 2 * Real.sin β
        positivity
      calc |Real.cos (Real.pi / 4 - β)| * (Real.sqrt 2 * r_err ^ (n - 1))
          ≤ 1 * (Real.sqrt 2 * r_err ^ (n - 1)) :=
            mul_le_mul_of_nonneg_right hc_le1 (by positivity)
        _ = Real.sqrt 2 * r_err ^ (n - 1) := one_mul _
    have hrev := abs_abs_sub_abs_le_abs_sub domC.re (-errC.re)
    rw [sub_neg_eq_add, abs_neg] at hrev
    have hlo : |domC.re| - |errC.re| ≤ |domC.re + errC.re| := by
      linarith [(le_abs_self (|domC.re| - |errC.re|)).trans hrev]
    linarith [hdom_re, herr_re]
  -- Dispatch the 4 parity/mod cases!
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h4mβ : 4 * (m : ℝ) * β = Real.pi := by dsimp only [β]; field_simp [hm_pos.ne']
  by_cases hm4 : m % 4 = 3
  · rcases hmod with hrem | hrem
    · refine ⟨e2 (n - 1), Or.inl rfl, hphase_eval (e2 (n - 1)) (1 + Complex.I) (1 - Complex.I)
        (Real.pi / 4) (q : ℤ) (by rwa [hn_sub] at he2_ex) h1_add_I h1I_norm.2 ?_⟩
      simp only [hm4, ↓reduceIte, hn1_cast]; rw [hrem, add_zero] at hnq
      rw [hnq]; push_cast; linear_combination (q : ℝ) * h4mβ
    · refine ⟨e2 (n - 1) + e1 (n - 1), Or.inr rfl, hphase_eval (e2 (n - 1) + e1 (n - 1))
        (1 - Complex.I) (1 + Complex.I) (-(Real.pi / 4)) (q : ℤ) (by rwa [hn_sub] at he21_ex)
        h1_sub_I h1I_norm.1 ?_⟩
      simp only [hm4, ↓reduceIte, hn1_cast]; rw [hrem] at hnq
      rw [hnq]; push_cast; linear_combination ((q : ℝ) + 1 / 2) * h4mβ
  · rcases hmod with hrem | hrem
    · refine ⟨e2 (n - 1) + e1 (n - 1), Or.inr rfl, hphase_eval (e2 (n - 1) + e1 (n - 1))
        (1 - Complex.I) (1 + Complex.I) (-(Real.pi / 4)) (-(q : ℤ)) (by rwa [hn_sub] at he21_ex)
        h1_sub_I h1I_norm.1 ?_⟩
      simp only [hm4, ↓reduceIte, hn1_cast]; rw [hrem, add_zero] at hnq
      rw [hnq]; push_cast; linear_combination -(q : ℝ) * h4mβ
    · refine ⟨e2 (n - 1), Or.inl rfl, hphase_eval (e2 (n - 1)) (1 + Complex.I) (1 - Complex.I)
        (Real.pi / 4) (-(q : ℤ)) (by rwa [hn_sub] at he2_ex) h1_add_I h1I_norm.2 ?_⟩
      simp only [hm4, ↓reduceIte, hn1_cast]; rw [hrem] at hnq
      rw [hnq]; push_cast; linear_combination -((q : ℝ) + 1 / 2) * h4mβ

/-- **Theorem 6, Item 3 (`\label{thm:boolean-theorem-modm}`, sharp general odd `m ≥ 3` version)**
(`corr_may17.tex:476-479, 1955-2022`): for any odd `m ≥ 3` and all sufficiently large `n` with
`n % (4 * m) = 0 ∨ n % (4 * m) = 2 * m`, setting `b_opt := 1` when `m % 4 = 3` and `b_opt := 0`
when `m % 4 = 1`, for every symmetric quadratic polynomial `s`,
`(1 + tan(π / (4 * m)) / 2) * B_m(s) <`
`max_{s' ∈ {e^2, e^2 + e^1}} B_m(b_opt • x_1 + s'(x_2, ..., x_n))`.
-/
theorem boolean_modm_item3 {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    let b_opt : ZMod 2 := if m % 4 = 3 then 1 else 0
    ∃ N : ℕ, ∀ n ≥ N, (n % (4 * m) = 0 ∨ n % (4 * m) = 2 * m) →
      ∀ s : BoolPoly n, IsQuadraticPoly n s → IsSymmetricPoly n s →
        (1 + Real.tan (Real.pi / (4 * m)) / 2) * bmodCorr n m s <
          max (bmodCorr n m (b_opt • x1Poly n + tailPoly (e2 (n - 1))))
            (bmodCorr n m (b_opt • x1Poly n + tailPoly (e2 (n - 1) + e1 (n - 1)))) := by
  intro b_opt
  let C_m : ℝ := 2 * (m : ℝ) / ((m : ℝ) - 1)
  obtain ⟨hm_pos, hm_ge3, _, hCm_pos⟩ := modScale_pos hm3
  set t_m : ℝ := Real.tan (Real.pi / (4 * m))
  have hlt4 : Real.pi / (4 * m) < Real.pi / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
  have htm_pos : 0 < t_m := Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    (hlt4.trans (by linarith [Real.pi_pos]))
  have htm_lt1 : t_m < 1 := by
    dsimp only [t_m]
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
      (by linarith [Real.pi_pos]) hlt4
  -- Choose `δ > 0` small enough that
  -- `(1 + t_m / 2) * (1 / √2 + δ) < (1 + t_m) / √2 - 3 * δ`!
  -- Note LHS = `1 / √2 + t_m / (2 √2) + (1 + t_m / 2) * δ ≤ 1 / √2 + t_m / (2 √2) + 2 * δ`,
  -- while RHS = `1 / √2 + t_m / √2 - 3 * δ`, so `5 * δ < t_m / (2 √2)` (`δ := t_m / (12 * √2)`)
  -- works!
  let δ : ℝ := t_m / (12 * Real.sqrt 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N_sym, hN_sym⟩ := max_symm_bmodCorr_le_of_dvd_two_mul hm_odd hm3 hδ_pos
  obtain ⟨N₃₅, hN₃₅⟩ := abs_bmodCorr_sub_re_domAngle_le hm_odd hm3
    (by positivity : 0 < δ * C_m)
  let r_err : ℝ := 2 * Real.sin (Real.pi / (4 * m))
  have ⟨hr_pos, hr_lt1, _, _, _⟩ := cor_e_phi_bounds_explicit (n := 0) hm_odd hm3
  obtain ⟨N_r, hN_r⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / 4) hr_lt1
  refine ⟨max N_sym (max N₃₅ (max (N_r + 1) 3)), fun n hn hmod s hs_quad hs_sym ↦ ?_⟩
  have hnsym : N_sym ≤ n := (le_max_left _ _).trans hn
  have hn35 : N₃₅ ≤ n := le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)
  have hnr1 : N_r + 1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hn))
  have hn3 : 3 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hn))
  set v := Real.sqrt (vPhi n (domAngle m))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (vPhi_pos n _)
  have hdvd2 : n % (2 * m) = 0 := by
    set q := n / (4 * m)
    have hnq : n = 4 * m * q + n % (4 * m) := (Nat.div_add_mod n (4 * m)).symm
    have hdvd : 2 * m ∣ n := by
      rcases hmod with hrem | hrem
      · exact ⟨2 * q, by rw [hnq, hrem]; ring⟩
      · exact ⟨2 * q + 1, by rw [hnq, hrem]; ring⟩
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hsym_ub := hN_sym n hnsym hdvd2 s hs_quad hs_sym
  obtain ⟨s', hs'_or, hs'_re_lb⟩ := exists_tail_re_modExp_lb hm_odd hm3 (by omega) hmod
  -- Convert `gammaAmp n m / 2^(n + 1)` to `v` via `cor_e_phi_bounds_explicit`!
  obtain ⟨_, _, _, _, hc3⟩ := cor_e_phi_bounds_explicit (n := n) hm_odd hm3
  obtain ⟨hγ_le_2v, hγ_ge_rt2⟩ := gamma_bounds_helper (n := n) hm_odd hm3
  have h2v_ge_rt2 : Real.sqrt 2 ≤ (2 : ℝ) ^ (n + 1) * v := hγ_ge_rt2.trans hγ_le_2v
  have hr_2n : r_err ^ (2 * n) ≤ δ / 4 :=
    (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans hN_r.le
  have hγ_div_lb : (1 - δ / 4) * v ≤ gammaAmp n m / (2 : ℝ) ^ (n + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have herr : Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n) ≤
        (δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by
      calc Real.sqrt 2 * (2 * Real.sin (Real.pi / (4 * m))) ^ (2 * n)
          ≤ Real.sqrt 2 * (δ / 4) := mul_le_mul_of_nonneg_left hr_2n (by positivity)
        _ ≤ ((2 : ℝ) ^ (n + 1) * v) * (δ / 4) :=
            mul_le_mul_of_nonneg_right h2v_ge_rt2 (by positivity)
        _ = (δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
    have h3 := (abs_le.mp hc3).2
    have hmul_assoc : (1 - δ / 4) * v * (2 : ℝ) ^ (n + 1) =
        (1 - δ / 4) * ((2 : ℝ) ^ (n + 1) * v) := by ring
    rw [hmul_assoc]
    dsimp only [v] at *
    linarith
  have herr_tail : Real.sqrt 2 * r_err ^ (n - 1) / (2 : ℝ) ^ n ≤ (δ / 2) * v := by
    have hr_nm1 : r_err ^ (n - 1) ≤ δ / 4 :=
      (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)).trans hN_r.le
    rw [div_le_iff₀ (by positivity)]
    have hrt2_gt1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrt2_le2 : Real.sqrt 2 ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2n_v : 1 ≤ (2 : ℝ) ^ n * v := by
      have h2cos : (3 / 2 : ℝ) ≤ 2 * Real.cos (Real.pi / (4 * m)) := by
        have hlt6 : Real.pi / (4 * m) ≤ Real.pi / 6 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
        have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [Real.pi_pos]) hlt6
        rw [Real.cos_pi_div_six] at hc
        have h32_le : (3 / 2 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith
      have hγ_gt2 : 2 ≤ gammaAmp n m := by
        rw [gammaAmp_eq, (one_sub_I_exp_domAngle hm_odd hm3).1]
        have hp : (3 / 2 : ℝ) ^ 3 ≤ (2 * Real.cos (Real.pi / (4 * m))) ^ n :=
          le_trans (pow_le_pow_left₀ (by norm_num) h2cos 3)
            (pow_le_pow_right₀ (by linarith) hn3)
        calc
          (2 : ℝ) ≤ 1 * (3 / 2 : ℝ) ^ 3 := by norm_num
          _ ≤ Real.sqrt 2 * (2 * Real.cos (Real.pi / (4 * m))) ^ n :=
            mul_le_mul hrt2_gt1 hp (by norm_num) (by positivity)
      have : 2 ≤ (2 : ℝ) ^ (n + 1) * v := hγ_gt2.trans hγ_le_2v
      rw [pow_succ] at this; linarith
    calc Real.sqrt 2 * r_err ^ (n - 1) ≤ 2 * (δ / 4) :=
      mul_le_mul hrt2_le2 hr_nm1 (by positivity) two_pos.le
      _ = (δ / 2) * 1 := by ring
      _ ≤ (δ / 2) * ((2 : ℝ) ^ n * v) := mul_le_mul_of_nonneg_left h2n_v (by positivity)
      _ = δ / 2 * v * (2 : ℝ) ^ n := by ring
  -- Combine to get `|(modExp).re| ≥ ((1 + t_m) / √2 - 2 * δ) * v`!
  have h1tm_le2 : (1 + t_m) / Real.sqrt 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hrt2_gt1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hre_lb : ((1 + t_m) / Real.sqrt 2 - 2 * δ) * v ≤
      |(modExp n (domAngle m) (b_opt • x1Poly n + tailPoly s')).re| := by
    have hmain := mul_le_mul_of_nonneg_left hγ_div_lb
      (by positivity : 0 ≤ (1 + t_m) / Real.sqrt 2)
    have h1 : ((1 + t_m) / Real.sqrt 2 - δ) * v ≤
        ((1 + t_m) / Real.sqrt 2) * ((1 - δ / 4) * v) := by
      calc
        ((1 + t_m) / Real.sqrt 2 - δ) * v
            ≤ ((1 + t_m) / Real.sqrt 2 - ((1 + t_m) / Real.sqrt 2) * (δ / 4)) * v := by
              refine mul_le_mul_of_nonneg_right ?_ hv_pos.le
              have hm2 := mul_le_mul_of_nonneg_right h1tm_le2 (by positivity : 0 ≤ δ / 4)
              linarith
        _ = ((1 + t_m) / Real.sqrt 2) * ((1 - δ / 4) * v) := by ring
    have h2 : ((1 + t_m) / Real.sqrt 2 - 2 * δ) * v ≤
        ((1 + t_m) / Real.sqrt 2 - δ) * v - (δ / 2) * v := by
      calc
        ((1 + t_m) / Real.sqrt 2 - 2 * δ) * v
            ≤ ((1 + t_m) / Real.sqrt 2 - 3 * δ / 2) * v :=
              mul_le_mul_of_nonneg_right (by linarith) hv_pos.le
        _ = ((1 + t_m) / Real.sqrt 2 - δ) * v - (δ / 2) * v := by ring
    dsimp only [t_m, r_err, b_opt] at hs'_re_lb hmain herr_tail h1 h2 ⊢
    linarith
  have hq_cand : IsQuadraticPoly n (b_opt • x1Poly n + tailPoly s') := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (isQuadraticPoly_x1Poly n))
      (isDegreeLE_tailPoly ?_)
    rcases hs'_or with rfl | rfl
    · exact isDegreeLE_esymmPoly _ 2
    · exact Submodule.add_mem _ (isDegreeLE_esymmPoly _ 2)
        (lowDegree_mono (by decide) (isDegreeLE_esymmPoly _ 1))
  have h35 := (abs_le.mp (hN₃₅ n hn35 _ hq_cand)).1
  have hcand_lb : ((1 + t_m) / Real.sqrt 2 - 3 * δ) * psiBound n m ≤
      bmodCorr n m (b_opt • x1Poly n + tailPoly s') := by
    rw [psiBound_eq]
    have hm1 := mul_le_mul_of_nonneg_left hre_lb hCm_pos.le
    have halg : ((1 + t_m) / Real.sqrt 2 - 3 * δ) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) * v) =
        C_m * (((1 + t_m) / Real.sqrt 2 - 2 * δ) * v) - δ * C_m * v := by
      dsimp only [C_m]; ring
    dsimp only [C_m, v] at *
    linarith
  have hstrict_gap : (1 + t_m / 2) * ((1 / Real.sqrt 2 + δ) * psiBound n m) <
      ((1 + t_m) / Real.sqrt 2 - 3 * δ) * psiBound n m := by
    have hpsi_pos : 0 < psiBound n m := by rw [psiBound_eq]; exact mul_pos hCm_pos hv_pos
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hpsi_pos
    -- Expand with `δ = t_m / (12 * √2)` and `t_m < 1`!
    dsimp only [δ]
    have hdiff : ((1 + t_m) / Real.sqrt 2 - 3 * (t_m / (12 * Real.sqrt 2))) -
        (1 + t_m / 2) * (1 / Real.sqrt 2 + t_m / (12 * Real.sqrt 2)) =
        t_m * (4 - t_m) / (24 * Real.sqrt 2) := by ring
    have hpos_diff : 0 < t_m * (4 - t_m) / (24 * Real.sqrt 2) :=
      div_pos (mul_pos htm_pos (by linarith)) (by positivity)
    linarith
  have hlt_s' : (1 + t_m / 2) * bmodCorr n m s <
      bmodCorr n m (b_opt • x1Poly n + tailPoly s') :=
    (mul_le_mul_of_nonneg_left hsym_ub (by positivity)).trans_lt (hstrict_gap.trans_le hcand_lb)
  rcases hs'_or with rfl | rfl
  · exact hlt_s'.trans_le (le_max_left _ _)
  · exact hlt_s'.trans_le (le_max_right _ _)

/-- **Theorem 6, Item 3 (`\label{thm:boolean-theorem-modm}`, literal `x_1 + s'(x_2, ..., x_n)` form
for `m % 4 = 3`)** (`corr_may17.tex:476-479`): holds verbatim as printed for every odd `m ≥ 3` with
`m % 4 = 3` (including `m = 3, 7, 11, ...`)! -/
theorem boolean_modm_item3_mod4_eq_3 {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (hm4 : m % 4 = 3) :
    ∃ N : ℕ, ∀ n ≥ N, (n % (4 * m) = 0 ∨ n % (4 * m) = 2 * m) →
      ∀ s : BoolPoly n, IsQuadraticPoly n s → IsSymmetricPoly n s →
        (1 + Real.tan (Real.pi / (4 * m)) / 2) * bmodCorr n m s <
          max (bmodCorr n m (x1Poly n + tailPoly (e2 (n - 1))))
            (bmodCorr n m (x1Poly n + tailPoly (e2 (n - 1) + e1 (n - 1)))) := by
  have h := boolean_modm_item3 hm_odd hm3
  simpa [hm4] using h

/-- **Theorem 6 (`\label{thm:boolean-theorem-modm}`, combined statement)**
(`corr_may17.tex:461-481`). -/
theorem boolean_modm_main {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    let b_opt : ZMod 2 := if m % 4 = 3 then 1 else 0
    ∃ N : ℕ, ∀ n ≥ N,
      ((1 / Real.sqrt 2 - ε) * psiBound n m ≤ maxQuadBModCorr n m ∧
        maxQuadBModCorr n m ≤ (1 + ε) * psiBound n m) ∧
      ((n % (4 * m) = m ∨ n % (4 * m) = 3 * m) →
        maxQuadBModCorr n m = max (bmodCorr n m (e2 n)) (bmodCorr n m (e2 n + e1 n)) ∧
          (1 - ε) * psiBound n m ≤ maxQuadBModCorr n m) ∧
      ((n % (4 * m) = 0 ∨ n % (4 * m) = 2 * m) →
        ∀ s : BoolPoly n, IsQuadraticPoly n s → IsSymmetricPoly n s →
          (1 + Real.tan (Real.pi / (4 * m)) / 2) * bmodCorr n m s <
            max (bmodCorr n m (b_opt • x1Poly n + tailPoly (e2 (n - 1))))
              (bmodCorr n m (b_opt • x1Poly n + tailPoly (e2 (n - 1) + e1 (n - 1))))) := by
  intro b_opt
  obtain ⟨N₁, hN₁⟩ := boolean_modm_item1 hm_odd hm3 hε
  obtain ⟨N₂, hN₂⟩ := boolean_modm_item2 hm_odd hm3 hε
  obtain ⟨N₃, hN₃⟩ := boolean_modm_item3 hm_odd hm3
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ⟨hN₁ n ((le_max_left _ _).trans hn),
    fun hmod ↦ ⟨(hN₂ n (le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)) hmod).1,
      (hN₂ n (le_trans (le_max_left _ _) ((le_max_right _ _).trans hn)) hmod).2.1⟩,
    hN₃ n (le_trans (le_max_right _ _) ((le_max_right _ _).trans hn))⟩⟩

/-! ### Section 7: Symmetric Polynomials vs `Mod_m` -/

/-- **Unnumbered Claim (`corr_may17.tex:2061-2063`)**: for any `m ≥ 2` and `k, n : ℕ`,
`|ℙ_{x ∈ {0, 1}^n}[weight x ≡ k (mod m)] - 1 / m| ≤ cos(π / m) ^ n`. -/
theorem abs_prob_weight_mod_sub_inv_le {n m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    |(𝔼 x : Cslib.BitString n, if weight x % m = k % m then (1 : ℝ) else 0) - 1 / (m : ℝ)| ≤
      Real.cos (Real.pi / m) ^ n := by
  have h := abs_expect_weight_mod_sub_inv_le_cos_pow (ι := Fin n) hm k
  rw [Fintype.card_fin, ← one_div] at h
  exact h

/-- **Theorem 38** (`corr_may17.tex:2033-2040`):
for any odd `m`, `k ∈ {1, ..., m - 1}`, `d ≥ 1`, and symmetric polynomial `s : BoolPoly n` of
degree at most `d`,
`C_{2π k / m}(s) ≤ 2 m d * cos(π / (2 m d)) ^ n`. -/
theorem symm_poly_modCorr_le {n m k d : ℕ} (hm_odd : Odd m) (hk1 : 1 ≤ k) (hkm : k < m)
    (hd : 1 ≤ d) {s : BoolPoly n} (hs_deg : IsDegreeLE n d s) (hs_sym : IsSymmetricPoly n s) :
    modCorr n (2 * Real.pi * k / m) s ≤
      2 * m * d * Real.cos (Real.pi / (2 * m * d)) ^ n := by
  have h := modCorrelation_symmetric_le hm_odd hk1 hkm hd hs_deg hs_sym
  rwa [Fintype.card_fin] at h

end Papers.arxiv_2311_09370
