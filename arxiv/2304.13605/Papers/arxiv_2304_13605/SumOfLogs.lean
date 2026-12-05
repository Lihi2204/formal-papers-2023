module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2304_13605.DiffEqOrder

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Order Bounds and Polynomial-Integer Lower Bounds for Sums of Logarithms

Formalizes Section 5 (`prop:log`, `thm:sumlog`, `arxiv.tex:234-247, 471-564`) from
Louis Gaillard and Gorav Jindal, *On the Order of Power Series and the Sum of Square Roots
Problem* (`arXiv:2304.13605`), proved unconditionally under standard Lean axioms.

## Main results

- `order_sum_log_poly` (`prop:log`, `arxiv.tex:234-236, 471-481`): if $f_i \in \mathbb{R}[x]$ have
  degree $\le d$ and $f_i(0) > 0$, and $S(x) = \sum_{i=1}^n c_i \log f_i(x) \neq 0$, then
  $\mathrm{ord}(S) \le d n$.
- `abs_sum_log_poly_int_ge` (`thm:sumlog`, `arxiv.tex:242-247, 486-564`): polynomial-integer gap
  lower bound $|E| \ge X^{-p_2(n, d)}$ for nonzero linear forms in logarithms
  $E = \sum_{i=1}^n c_i \log a_i$ when $X > \max(C^2, (B + 1)^{p_1(n, d)})$.
-/

public section

namespace Papers.arxiv_2304_13605

open PowerSeries Finset
open scoped Polynomial BigOperators

/-! ### Section 5.1: Proposition 2 (`prop:log`) -/

private lemma derivative_logPoly_mul (f : ℝ[X]) (hf0 : f.eval 0 ≠ 0) :
    PowerSeries.derivative (logPoly f) * (f : ℝ⟦X⟧) =
      ((Polynomial.derivative f : ℝ[X]) : ℝ⟦X⟧) := by
  let c : ℝ := (f.eval 0)⁻¹
  let u : ℝ⟦X⟧ := PowerSeries.C c * (f : ℝ⟦X⟧)
  have hu0 : PowerSeries.constantCoeff u = 1 := by
    simp [u, c, Polynomial.coeff_zero_eq_eval_zero, inv_mul_cancel₀ hf0]
  have hsub : PowerSeries.HasSubst (u - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hu0])
  have h1X : (1 + PowerSeries.X : ℝ⟦X⟧).subst (u - 1) = u := by
    rw [PowerSeries.subst_add hsub, ← PowerSeries.coe_substAlgHom hsub, map_one,
      PowerSeries.substAlgHom_X hsub]
    ring
  have hdu : PowerSeries.derivative (PowerSeries.logOf u) * u = PowerSeries.derivative u := by
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst (hg := hsub)]
    calc ((PowerSeries.derivative (PowerSeries.log ℝ)).subst (u - 1) *
            PowerSeries.derivative (u - 1)) * u
        = ((PowerSeries.derivative (PowerSeries.log ℝ)).subst (u - 1) *
            (1 + PowerSeries.X : ℝ⟦X⟧).subst (u - 1)) * PowerSeries.derivative (u - 1) := by
          rw [h1X]; ring
      _ = (PowerSeries.derivative (PowerSeries.log ℝ) * (1 + PowerSeries.X)).subst (u - 1) *
            PowerSeries.derivative (u - 1) := by
          rw [PowerSeries.subst_mul hsub]
      _ = PowerSeries.derivative u := by
          rw [PowerSeries.derivative_log_mul_one_add_X, ← PowerSeries.coe_substAlgHom hsub,
            map_one, one_mul, map_sub, PowerSeries.derivative_one, sub_zero]
  have hlog :
      PowerSeries.derivative (logPoly f) = PowerSeries.derivative (PowerSeries.logOf u) :=
    derivative_logPoly f
  have hdu' : PowerSeries.derivative u = PowerSeries.C c * PowerSeries.derivative (f : ℝ⟦X⟧) := by
    simp [u, Derivation.leibniz]
  have hcancel : PowerSeries.C c * (PowerSeries.derivative (logPoly f) * (f : ℝ⟦X⟧)) =
      PowerSeries.C c * ((Polynomial.derivative f : ℝ[X]) : ℝ⟦X⟧) := by
    calc PowerSeries.C c * (PowerSeries.derivative (logPoly f) * (f : ℝ⟦X⟧))
        = PowerSeries.derivative (PowerSeries.logOf u) * u := by rw [hlog]; simp only [u]; ring
      _ = PowerSeries.derivative u := hdu
      _ = PowerSeries.C c * ((Polynomial.derivative f : ℝ[X]) : ℝ⟦X⟧) := by
          rw [hdu', PowerSeries.derivative_coe]
  have hcinv : PowerSeries.C (f.eval 0) * PowerSeries.C c = (1 : ℝ⟦X⟧) := by
    rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
  calc PowerSeries.derivative (logPoly f) * (f : ℝ⟦X⟧)
      = (PowerSeries.C (f.eval 0) * PowerSeries.C c) *
          (PowerSeries.derivative (logPoly f) * (f : ℝ⟦X⟧)) := by rw [hcinv, one_mul]
    _ = PowerSeries.C (f.eval 0) *
          (PowerSeries.C c * (PowerSeries.derivative (logPoly f) * (f : ℝ⟦X⟧))) := by ring
    _ = PowerSeries.C (f.eval 0) *
          (PowerSeries.C c * ((Polynomial.derivative f : ℝ[X]) : ℝ⟦X⟧)) := by rw [hcancel]
    _ = (PowerSeries.C (f.eval 0) * PowerSeries.C c) *
          ((Polynomial.derivative f : ℝ[X]) : ℝ⟦X⟧) := by ring
    _ = ((Polynomial.derivative f : ℝ[X]) : ℝ⟦X⟧) := by rw [hcinv, one_mul]

private lemma order_mul_real (f g : ℝ⟦X⟧) : (f * g).order = f.order + g.order := by
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · apply le_antisymm _ (PowerSeries.le_order_mul f g)
      have hcoeff : PowerSeries.coeff (f.order.toNat + g.order.toNat) (f * g) =
          PowerSeries.coeff f.order.toNat f * PowerSeries.coeff g.order.toNat g := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (f.order.toNat, g.order.toNat)]
        · intro p hp hne
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : p.1 < f.order.toNat
          · rw [PowerSeries.coeff_of_lt_order_toNat p.1 hp1, zero_mul]
          · have hp2 : p.2 < g.order.toNat := by
              by_contra hge
              apply hne
              ext <;> omega
            rw [PowerSeries.coeff_of_lt_order_toNat p.2 hp2, mul_zero]
        · intro hnot
          exact absurd
            (Finset.mem_antidiagonal.mpr (rfl : f.order.toNat + g.order.toNat = _)) hnot
      have hne0 : PowerSeries.coeff (f.order.toNat + g.order.toNat) (f * g) ≠ 0 := by
        rw [hcoeff]
        exact mul_ne_zero (PowerSeries.coeff_order hf) (PowerSeries.coeff_order hg)
      have hle := PowerSeries.order_le (f.order.toNat + g.order.toNat) hne0
      rwa [Nat.cast_add, PowerSeries.coe_toNat_order hf, PowerSeries.coe_toNat_order hg] at hle

private lemma order_le_order_derivative_add_one (S : ℝ⟦X⟧) (hS' : PowerSeries.derivative S ≠ 0) :
    S.order ≤ (PowerSeries.derivative S).order + 1 := by
  let k : ℕ := (PowerSeries.derivative S).order.toNat
  have hk : PowerSeries.coeff k (PowerSeries.derivative S) ≠ 0 := PowerSeries.coeff_order hS'
  rw [PowerSeries.coeff_derivative] at hk
  have hSk1 : PowerSeries.coeff (k + 1) S ≠ 0 := fun h0 ↦ hk (by simp [h0])
  have hle : S.order ≤ ((k + 1 : ℕ) : ℕ∞) := PowerSeries.order_le (k + 1) hSk1
  rwa [Nat.cast_add, Nat.cast_one, PowerSeries.coe_toNat_order hS'] at hle

/-- Proposition 2 (`prop:log`, `arxiv.tex:234-236, 471-481`): if $c_1, \dots, c_n \in \mathbb{R}$
and $f_1, \dots, f_n \in \mathbb{R}[x]$ have degree at most $d$ with $f_i(0) > 0$, and the formal
power series $S(x) = \sum_{i=1}^n c_i \log f_i(x)$ is nonzero, then
$\mathrm{ord}(S) \le d n$. -/
theorem order_sum_log_poly {n d : ℕ} (c : Fin n → ℝ) (f : Fin n → ℝ[X])
    (hdeg : ∀ i, (f i).natDegree ≤ d) (hf0 : ∀ i, 0 < (f i).eval 0)
    (hS : ∑ i, PowerSeries.C (c i) * logPoly (f i) ≠ 0) :
    (∑ i, PowerSeries.C (c i) * logPoly (f i)).order ≤ ((d * n : ℕ) : ℕ∞) := by
  set S : ℝ⟦X⟧ := ∑ i, PowerSeries.C (c i) * logPoly (f i)
  by_cases hS' : PowerSeries.derivative S = 0
  · have hcoeff0 : PowerSeries.coeff 0 S ≠ 0 := by
      intro hc0
      apply hS
      ext m
      cases m with
      | zero => exact hc0
      | succ k =>
        have hdk := congrArg (PowerSeries.coeff k) hS'
        rw [PowerSeries.coeff_derivative, map_zero] at hdk
        have hknz : (k : ℝ) + 1 ≠ 0 := by positivity
        exact (mul_eq_zero.mp hdk).resolve_right hknz
    exact (PowerSeries.order_le 0 hcoeff0).trans bot_le
  · have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      exact hS (by simp [S])
    let P : ℝ[X] := ∏ i : Fin n, f i
    let F : Fin n → ℝ[X] := fun i ↦
      Polynomial.derivative (f i) * ∏ j ∈ Finset.univ.erase i, f j
    let num : ℝ[X] := ∑ i : Fin n, Polynomial.C (c i) * F i
    have hP0 : P.eval 0 ≠ 0 := by
      simp only [P, Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf0 i).ne'
    have hprod_eq : PowerSeries.derivative S * (P : ℝ⟦X⟧) = (num : ℝ⟦X⟧) := by
      have hderivS : PowerSeries.derivative S =
          ∑ i : Fin n, PowerSeries.C (c i) * PowerSeries.derivative (logPoly (f i)) := by
        simp only [S, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero,
          add_zero]
      have hnum_coe : (num : ℝ⟦X⟧) =
          ∑ i : Fin n, ((Polynomial.C (c i) * F i : ℝ[X]) : ℝ⟦X⟧) := by
        exact map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℝ))
          (fun i : Fin n ↦ Polynomial.C (c i) * F i) Finset.univ
      rw [hderivS, Finset.sum_mul, hnum_coe]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsplit : P = f i * ∏ j ∈ Finset.univ.erase i, f j :=
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
      rw [hsplit, Polynomial.coe_mul, ← mul_assoc, mul_assoc (PowerSeries.C (c i)),
        derivative_logPoly_mul (f i) (hf0 i).ne']
      simp only [F, Polynomial.coe_mul, Polynomial.coe_C]
      ring
    have hP_ord : (P : ℝ⟦X⟧).order = 0 := by
      apply le_antisymm _ bot_le
      refine PowerSeries.order_le 0 ?_
      rwa [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    have hnum_ne : num ≠ 0 := by
      intro hnum0
      have hmul0 : PowerSeries.derivative S * (P : ℝ⟦X⟧) = 0 := by
        rw [hprod_eq, hnum0, Polynomial.coe_zero]
      have hPne : (P : ℝ⟦X⟧) ≠ 0 := fun h0 ↦
        hP0 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using congrArg (PowerSeries.coeff 0) h0)
      exact (mul_eq_zero.mp hmul0).elim hS' hPne
    have hnum_deg : num.natDegree ≤ d * n - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
      by_cases hfi' : Polynomial.derivative (f i) = 0
      · simp [F, hfi']
      · have hd_pos : 1 ≤ d := by
          have h1 : 1 ≤ (f i).natDegree := by
            by_contra h0
            have hdeg0 : (f i).natDegree = 0 := by omega
            have hder0 : Polynomial.derivative (f i) = 0 := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
            exact hfi' hder0
          exact h1.trans (hdeg i)
        have hFi_deg : (F i).natDegree ≤ d * n - 1 := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          have hder : (Polynomial.derivative (f i)).natDegree ≤ d - 1 :=
            (Polynomial.natDegree_derivative_le (f i)).trans (Nat.sub_le_sub_right (hdeg i) 1)
          have hprod : (∏ j ∈ Finset.univ.erase i, f j).natDegree ≤ (n - 1) * d := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            calc ∑ j ∈ Finset.univ.erase i, (f j).natDegree
                ≤ ∑ _j ∈ Finset.univ.erase i, d := Finset.sum_le_sum fun j _ ↦ hdeg j
              _ = (Finset.univ.erase i).card * d := by simp
              _ = (n - 1) * d := by simp [Finset.card_erase_of_mem]
          have hmul_eq : (n - 1) * d + d = d * n := by
            cases n with
            | zero => omega
            | succ k =>
              simp only [Nat.add_sub_cancel]
              ring
          omega
        exact (Polynomial.natDegree_C_mul_le (c i) (F i)).trans hFi_deg
    have hnum_ord : (num : ℝ⟦X⟧).order ≤ ((d * n - 1 : ℕ) : ℕ∞) := by
      refine (PowerSeries.order_le num.natDegree ?_).trans (Nat.cast_le.mpr hnum_deg)
      rw [Polynomial.coeff_coe]
      exact Polynomial.leadingCoeff_ne_zero.mpr hnum_ne
    have hS'_ord : (PowerSeries.derivative S).order ≤ ((d * n - 1 : ℕ) : ℕ∞) := by
      have h := order_mul_real (PowerSeries.derivative S) (P : ℝ⟦X⟧)
      rw [hprod_eq, hP_ord, add_zero] at h
      rwa [← h]
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      apply hS'
      have hmul0 : PowerSeries.derivative S * (P : ℝ⟦X⟧) = 0 := by
        rw [hprod_eq]
        suffices hnum0 : num = 0 by simp [hnum0]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hdeg0 : (f i).natDegree = 0 := by have := hdeg i; omega
        have hder0 : Polynomial.derivative (f i) = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
        simp [F, hder0]
      have hPne : (P : ℝ⟦X⟧) ≠ 0 := fun h0 ↦
        hP0 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using congrArg (PowerSeries.coeff 0) h0)
      exact (mul_eq_zero.mp hmul0).resolve_right hPne
    have hdn_pos : 1 ≤ d * n := Nat.mul_pos hd_pos hn_pos
    have hadd_eq : ((d * n - 1 : ℕ) : ℕ∞) + 1 = ((d * n : ℕ) : ℕ∞) := by
      rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, ← Nat.cast_add, Nat.sub_add_cancel hdn_pos]
    calc S.order ≤ (PowerSeries.derivative S).order + 1 :=
          order_le_order_derivative_add_one S hS'
      _ ≤ ((d * n - 1 : ℕ) : ℕ∞) + 1 := add_le_add_left hS'_ord 1
      _ = ((d * n : ℕ) : ℕ∞) := hadd_eq

/-! ### Shared Power Series Majorization & Fubini Helpers -/

private lemma abs_log_one_add_le_two_mul_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1u : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0, abs_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos h1u_pos]
  · rw [abs_of_neg hu0, abs_of_nonpos (Real.log_nonpos h1u_pos.le (by linarith))]
    have hinv : -Real.log (1 + u) = Real.log ((1 + u)⁻¹) := (Real.log_inv (1 + u)).symm
    rw [hinv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    have h2 : (1 + u)⁻¹ - 1 = (-u) / (1 + u) := by field_simp; ring
    rw [h2] at h1
    have h3 : (-u) / (1 + u) ≤ (-u) / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h1u
    linarith

/-- Geometric sum upper bound $\sum_{k=0}^j r^k \le r^{j+1}$ for $r \ge 2$. -/
theorem sum_range_pow_le_pow_succ {r : ℝ} (hr : 2 ≤ r) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), r ^ k ≤ r ^ (j + 1) := by
  suffices h : ∑ k ∈ Finset.range (j + 1), r ^ k ≤ 2 * r ^ j by
    calc ∑ k ∈ Finset.range (j + 1), r ^ k ≤ 2 * r ^ j := h
      _ ≤ r * r ^ j := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = r ^ (j + 1) := (pow_succ' r j).symm
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hrm : 2 * r ^ m ≤ r ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hr (by positivity)
    linarith

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {q : R[X]}
    (hq0 : q.coeff 0 = 0) {k j : ℕ} (hjk : j < k) :
    (q ^ k).coeff j = 0 := by
  have hX : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hq0
  obtain ⟨r, rfl⟩ := hX
  rw [mul_pow, Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le.mpr hjk]

/-- Finite-sum formula for coefficients of `F.subst (q : R⟦X⟧)` when `q.coeff 0 = 0`. -/
theorem coeff_subst_poly_of_coeff_zero {R : Type*} [CommRing R] (F : R⟦X⟧) (q : R[X])
    (hq0 : q.coeff 0 = 0) (j : ℕ) :
    PowerSeries.coeff j (F.subst (q : R⟦X⟧)) =
      ∑ k ∈ Finset.range (j + 1), PowerSeries.coeff k F * (q ^ k).coeff j := by
  have hsub : PowerSeries.HasSubst (q : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, hq0])
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    apply hk
    rw [smul_eq_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe,
      coeff_pow_eq_zero_of_lt hq0 (by omega), mul_zero]

/-- Coefficient majorization for powers of a real polynomial by a nonnegative-coefficient
majorant. -/
theorem abs_coeff_pow_le_majorant (q qpos : ℝ[X])
    (hmaj : ∀ m, |q.coeff m| ≤ qpos.coeff m) :
    ∀ k m, |(q ^ k).coeff m| ≤ (qpos ^ k).coeff m := by
  intro k
  induction k with
  | zero =>
    intro m
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    intro m
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (ih p.1) (hmaj p.2) (abs_nonneg _)
      ((abs_nonneg _).trans (ih p.1))

/-- Powers of a polynomial with nonnegative coefficients have nonnegative coefficients. -/
theorem coeff_nonneg_pow_of_nonneg (qpos : ℝ[X]) (hnn : ∀ m, 0 ≤ qpos.coeff m) :
    ∀ k m, 0 ≤ (qpos ^ k).coeff m := by
  intro k m
  have h := abs_coeff_pow_le_majorant 0 qpos (fun j ↦ by simpa using hnn j) k m
  exact (abs_nonneg _).trans h

/-- Each coefficient of a polynomial with nonnegative coefficients is at most its value at `1`. -/
theorem coeff_le_eval_one_of_nonneg (p : ℝ[X]) (hnn : ∀ m, 0 ≤ p.coeff m) (m : ℕ) :
    p.coeff m ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max (p.natDegree + 1) (m + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_range.mpr (by omega))

/-- General Fubini rearrangement for substituted power series $\sum_k a_k q(y)^k = \sum_j c_j y^j$
when $q(0) = 0$, $|a_k| \le 1$, and the majorant satisfies $q_{\mathrm{pos}}(y) \le 1/2$. -/
theorem hasSum_subst_eval_of_majorant {a : ℕ → ℝ} {q qpos : ℝ[X]} {y L : ℝ}
    (hq0 : q.coeff 0 = 0)
    (hmaj : ∀ m, |q.coeff m| ≤ qpos.coeff m) (ha : ∀ k, |a k| ≤ 1)
    (hy : 0 ≤ y) (hqy : qpos.eval y ≤ 1 / 2)
    (hL : HasSum (fun k ↦ a k * (q.eval y) ^ k) L) :
    HasSum (fun j ↦ (∑ k ∈ Finset.range (j + 1), a k * (q ^ k).coeff j) * y ^ j) L := by
  have hnn : ∀ m, 0 ≤ qpos.coeff m := fun m ↦ (abs_nonneg _).trans (hmaj m)
  have hqpos_nn : 0 ≤ qpos.eval y := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn m) (pow_nonneg hy m)
  let f : ℕ × ℕ → ℝ := fun p ↦ a p.1 * (q ^ p.1).coeff p.2 * y ^ p.2
  have hrow_sum : ∀ k : ℕ, HasSum (fun j ↦ f (k, j)) (a k * (q.eval y) ^ k) := by
    intro k
    have hfin : ∀ j, (q ^ k).natDegree + 1 ≤ j → f (k, j) = 0 := by
      intro j hj
      simp only [f, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (q ^ k).natDegree < j),
        mul_zero, zero_mul]
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hev : ∀ᶠ N in Filter.atTop,
          ∑ j ∈ Finset.range N, f (k, j) = a k * (q.eval y) ^ k := by
        filter_upwards [Filter.eventually_ge_atTop ((q ^ k).natDegree + 1)] with N hN
        have hcut : ∑ j ∈ Finset.range N, f (k, j) =
            ∑ j ∈ Finset.range ((q ^ k).natDegree + 1), f (k, j) := by
          refine (Finset.sum_subset (Finset.range_mono hN) ?_).symm
          intro j _ hjnot
          exact hfin j (Nat.not_lt.mp (by simpa using hjnot))
        rw [hcut]
        simp only [f, mul_assoc, ← Finset.mul_sum, ← Polynomial.eval_eq_sum_range,
          Polynomial.eval_pow]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · refine summable_of_ne_finset_zero (s := Finset.range ((q ^ k).natDegree + 1)) fun j hj ↦ ?_
      rw [Real.norm_eq_abs, hfin j (Nat.not_lt.mp (by simpa using hj)), abs_zero]
  have hcol_sum : ∀ j : ℕ,
      HasSum (fun k ↦ f (k, j)) ((∑ k ∈ Finset.range (j + 1), a k * (q ^ k).coeff j) * y ^ j) := by
    intro j
    rw [Finset.sum_mul]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (j + 1)) fun k hk ↦ ?_
    have hlt : j < k := by
      rw [Finset.mem_range] at hk
      omega
    simp [f, coeff_pow_eq_zero_of_lt hq0 hlt]
  have hprod_summable : Summable (fun p : ℕ × ℕ ↦ ‖f p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range ((q ^ k).natDegree + 1)) fun j hj ↦ ?_
      have hlt : (q ^ k).natDegree < j := by rw [Finset.mem_range] at hj; omega
      simp [f, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine hgeom.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hle_row : ∑' j : ℕ, ‖f (k, j)‖ ≤ (qpos.eval y) ^ k := by
        have hfin_pos : HasSum (fun j ↦ (qpos ^ k).coeff j * y ^ j) ((qpos.eval y) ^ k) := by
          rw [← Polynomial.eval_pow, Polynomial.eval_eq_sum_range]
          refine hasSum_sum_of_ne_finset_zero (s := Finset.range ((qpos ^ k).natDegree + 1))
            fun j hj ↦ ?_
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hj; omega),
            zero_mul]
        have hsum_k : Summable (fun j ↦ ‖f (k, j)‖) := by
          refine summable_of_ne_finset_zero (s :=
            Finset.range ((q ^ k).natDegree + 1)) fun j hj ↦ ?_
          have hlt : (q ^ k).natDegree < j := by rw [Finset.mem_range] at hj; omega
          simp [f, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        rw [← hfin_pos.tsum_eq]
        refine hsum_k.tsum_le_tsum (fun j ↦ ?_) hfin_pos.summable
        simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hy]
        calc |a k| * |(q ^ k).coeff j| * y ^ j
            ≤ 1 * (qpos ^ k).coeff j * y ^ j := by
              gcongr
              · exact ha k
              · exact abs_coeff_pow_le_majorant q qpos hmaj k j
          _ = (qpos ^ k).coeff j * y ^ j := by ring
      exact hle_row.trans (pow_le_pow_left₀ hqpos_nn hqy k)
  have hf_summable : Summable f := hprod_summable.of_norm
  have hcol_summable : Summable (fun j ↦
      (∑ k ∈ Finset.range (j + 1), a k * (q ^ k).coeff j) * y ^ j) := by
    have h1 : Summable (fun j ↦ ∑' k, f (k, j)) := hf_summable.prod_symm.prod
    exact h1.congr fun j ↦ (hcol_sum j).tsum_eq
  have hcomm : ∑' j : ℕ, ∑' k : ℕ, f (k, j) = ∑' k : ℕ, ∑' j : ℕ, f (k, j) := by
    have hu : Summable (Function.uncurry fun k j : ℕ ↦ f (k, j)) := hf_summable
    exact hu.tsum_comm
  have htsum_eq :
      ∑' j : ℕ, (∑ k ∈ Finset.range (j + 1), a k * (q ^ k).coeff j) * y ^ j = L := by
    calc ∑' j : ℕ, (∑ k ∈ Finset.range (j + 1), a k * (q ^ k).coeff j) * y ^ j
        = ∑' j : ℕ, ∑' k : ℕ, f (k, j) := tsum_congr fun j ↦ (hcol_sum j).tsum_eq.symm
      _ = ∑' k : ℕ, ∑' j : ℕ, f (k, j) := hcomm
      _ = ∑' k : ℕ, a k * (q.eval y) ^ k := tsum_congr fun k ↦ (hrow_sum k).tsum_eq
      _ = L := hL.tsum_eq
  exact htsum_eq ▸ hcol_summable.hasSum

/-- Leading-term lower bound $|E| \ge |S_\ell| / 2$ when terms below $\ell$ vanish and the tail
is geometrically dominated by $|S_{\ell+t}| \le |S_\ell| / 2^{t+1}$. -/
theorem abs_ge_half_lead_of_geom_tail {S : ℕ → ℝ} {E : ℝ} {ℓ : ℕ}
    (hsum : HasSum S E) (hzero : ∀ j < ℓ, S j = 0)
    (htail : ∀ t : ℕ, 1 ≤ t → |S (ℓ + t)| ≤ |S ℓ| / 2 ^ (t + 1)) :
    |S ℓ| / 2 ≤ |E| := by
  have hshift : HasSum (fun m ↦ S (ℓ + m)) E := by
    have h1 := (hasSum_nat_add_iff' (f := S) ℓ).mpr hsum
    have hpre : ∑ i ∈ Finset.range ℓ, S i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_range.mp hi)
    simpa [hpre, add_comm] using h1
  have hshift1 : HasSum (fun m ↦ S (ℓ + (m + 1))) (E - S ℓ) := by
    have h1 := (hasSum_nat_add_iff' (f := fun m ↦ S (ℓ + m)) 1).mpr hshift
    simpa [Finset.sum_range_one, add_comm] using h1
  have hgeom : HasSum (fun m : ℕ ↦ |S ℓ| / 2 ^ (m + 2)) (|S ℓ| / 2) := by
    have hg : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
      have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at this
      exact this
    have hmul : HasSum (fun m : ℕ ↦ |S ℓ| / 4 * (1 / 2 : ℝ) ^ m) (|S ℓ| / 2) := by
      simpa [show |S ℓ| / 4 * (2 : ℝ) = |S ℓ| / 2 by ring] using hg.mul_left (|S ℓ| / 4)
    refine hmul.congr_fun fun m ↦ ?_
    rw [one_div_pow, pow_add]
    norm_num
    ring
  have htail_norm : Summable (fun m : ℕ ↦ ‖S (ℓ + (m + 1))‖) := by
    refine hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [Real.norm_eq_abs]
    simpa [Nat.add_assoc] using htail (m + 1) (by omega)
  have htail_le : |E - S ℓ| ≤ |S ℓ| / 2 := by
    rw [← hshift1.tsum_eq, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
    refine (htail_norm.tsum_le_tsum (fun m ↦ ?_) hgeom.summable).trans hgeom.tsum_eq.le
    rw [Real.norm_eq_abs]
    simpa [Nat.add_assoc] using htail (m + 1) (by omega)
  have htri : |S ℓ| - |E| ≤ |E - S ℓ| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub (S ℓ) E
  linarith

/-- Elementary growth bound $m \le k^m$ for $k \ge 2$. -/
private lemma nat_le_pow_of_two_le {k m : ℕ} (hk : 2 ≤ k) : m ≤ k ^ m :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk m)

/-- Elementary factorial bound $m! \le k^{m^2}$ for $k \ge 2$. -/
theorem nat_factorial_le_pow_sq {k m : ℕ} (hk : 2 ≤ k) : m.factorial ≤ k ^ (m ^ 2) := by
  calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
    _ ≤ (k ^ m) ^ m := Nat.pow_le_pow_left (nat_le_pow_of_two_le hk) m
    _ = k ^ (m ^ 2) := by rw [← pow_mul, sq]

private lemma sumlog_exp_bounds (N : ℕ) :
    N + 2 ≤ 20 * (N + 2) ^ 2 ∧
      4 * N + 4 ≤ 20 * (N + 2) ^ 2 ∧
      N ^ 2 + 1 ≤ 20 * (N + 2) ^ 2 ∧
      N + 1 ≤ 2 * (N + 2) ^ 2 ∧
      4 ≤ 20 * (N + 2) ^ 2 := by
  have hsq : (N + 2) ^ 2 = N ^ 2 + 4 * N + 4 := by ring
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma sumlog_tail_exp_le (N t : ℕ) (ht : 1 ≤ t) :
    2 * ((t + 1) + N + (N + 1) * (N + t + 1) + N ^ 2) ≤ 20 * (N + 2) ^ 2 * (2 * t - 1) := by
  have ht1 : t ≤ 2 * t - 1 := by omega
  have h1 : (t + 1) + N + (N + 1) * (N + t + 1) + N ^ 2 ≤ 2 * (N + 2) ^ 2 * t := by nlinarith
  have h2 : 2 * (2 * (N + 2) ^ 2 * t) ≤ 20 * (N + 2) ^ 2 * (2 * t - 1) := by nlinarith
  omega

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private lemma abs_intCast_le_of_natAbs_le {z : ℤ} {M : ℕ} (h : z.natAbs ≤ M) :
    |(z : ℝ)| ≤ (M : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr h

/-! ### Section 5.2: Theorem 6 (`thm:sumlog`) -/

/-- Theorem 6 (`thm:sumlog`, `arxiv.tex:242-247, 486-564`): polynomial-integer lower bound for
nonzero linear forms in logarithms. There exist fixed bivariate integer polynomials $p_1(n, d)$
and $p_2(n, d)$ such that whenever $E = \sum_{i=1}^n c_i \log a_i \neq 0$ with
$a_i = X^{d_i} + \sum_{j=1}^{d_i} b_{j, i} X^{d_i - j} > 0$, $d_i > 0$, $B \ge \max(|b_{j,i}|, 1)$,
$d > d_i$, $C \ge |c_i|$, and $X > \max(C^2, (B + 1)^{p_1(n, d)})$, we have
$|E| \ge X^{-p_2(n, d)}$. -/
theorem abs_sum_log_poly_int_ge :
    ∃ p₁ p₂ : MvPolynomial (Fin 2) ℤ,
      ∀ (n : ℕ) (c : Fin n → ℤ) (deg : Fin n → ℕ) (b : (i : Fin n) → Fin (deg i) → ℤ)
        (X : ℕ) (a : Fin n → ℕ) (B C d : ℕ),
        (∀ i, 0 < deg i) →
        0 < X →
        (∀ i, 0 < a i) →
        (∀ i, (a i : ℤ) = (X : ℤ) ^ deg i +
          ∑ j : Fin (deg i), b i j * (X : ℤ) ^ (deg i - 1 - j.val)) →
        1 ≤ B →
        (∀ i (j : Fin (deg i)), (b i j).natAbs ≤ B) →
        (∀ i, deg i < d) →
        (∀ i, (c i).natAbs ≤ C) →
        (C : ℝ) ^ 2 < (X : ℝ) →
        ((B + 1 : ℕ) : ℝ) ^ (MvPolynomial.eval ![(n : ℤ), (d : ℤ)] p₁) < (X : ℝ) →
        (∑ i : Fin n, (c i : ℝ) * Real.log (a i : ℝ)) ≠ 0 →
        1 / (X : ℝ) ^ (MvPolynomial.eval ![(n : ℤ), (d : ℤ)] p₂) ≤
          |∑ i : Fin n, (c i : ℝ) * Real.log (a i : ℝ)| := by
  let p₁ : MvPolynomial (Fin 2) ℤ := 20 * (MvPolynomial.X 0 * MvPolynomial.X 1 + 2) ^ 2
  let p₂ : MvPolynomial (Fin 2) ℤ := 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 + 2) ^ 2
  refine ⟨p₁, p₂, fun n c deg b X a B C d hdeg_pos hX_pos ha_pos ha_eq hB1 hb_le hd_gt hc_le
      hX_C hX_B hE ↦ ?_⟩
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hE (by simp)
  have hd_ge2 : 2 ≤ d := by
    have h0 := hdeg_pos ⟨0, hn_pos⟩
    have h1 := hd_gt ⟨0, hn_pos⟩
    omega
  set N : ℕ := d * n
  have hN_ge2 : 2 ≤ N := by
    calc 2 ≤ d := hd_ge2
      _ = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * n := Nat.mul_le_mul_left d hn_pos
  have hp₁_eval : MvPolynomial.eval ![(n : ℤ), (d : ℤ)] p₁ = ((20 * (N + 2) ^ 2 : ℕ) : ℤ) := by
    simp only [p₁, map_mul, map_pow, map_add, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [N]; ring
  have hp₂_eval : MvPolynomial.eval ![(n : ℤ), (d : ℤ)] p₂ = ((2 * (N + 2) ^ 2 : ℕ) : ℤ) := by
    simp only [p₂, map_mul, map_pow, map_add, map_ofNat, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [N]; ring
  rw [hp₁_eval, zpow_natCast] at hX_B
  rw [hp₂_eval, zpow_natCast]
  set P1 : ℕ := 20 * (N + 2) ^ 2
  set P2 : ℕ := 2 * (N + 2) ^ 2
  set K : ℕ := B + 1
  have hK2 : 2 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hexpb := sumlog_exp_bounds N
  have hX_gt_K : (K : ℝ) ^ P1 < (X : ℝ) := hX_B
  have hX_ge_K_nat : K ^ P1 ≤ X := by
    have h1 : ((K ^ P1 : ℕ) : ℝ) < (X : ℝ) := by
      rw [Nat.cast_pow]
      exact hX_gt_K
    exact (Nat.cast_lt.mp h1).le
  have hX_rpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  set y : ℝ := 1 / (X : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy_le1 : y ≤ 1 := by
    rw [show y = 1 / (X : ℝ) from rfl, div_le_one hX_rpos]
    exact hX_ge1_r
  let qInt : Fin n → ℤ[X] := fun i ↦
    ∑ r : Fin (deg i), Polynomial.C (b i r) * Polynomial.X ^ (r.val + 1)
  let q : Fin n → ℝ[X] := fun i ↦
    ∑ r : Fin (deg i), Polynomial.C (b i r : ℝ) * Polynomial.X ^ (r.val + 1)
  let qpos : Fin n → ℝ[X] := fun i ↦
    ∑ r : Fin (deg i), Polynomial.C |(b i r : ℝ)| * Polynomial.X ^ (r.val + 1)
  let f : Fin n → ℝ[X] := fun i ↦ 1 + q i
  have hq_map : ∀ i, q i = (qInt i).map (Int.castRingHom ℝ) := by
    intro i
    simp only [q, qInt, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom]
  have hq_coeff : ∀ i m, (q i).coeff m =
      ∑ r : Fin (deg i), (b i r : ℝ) * (if m = r.val + 1 then 1 else 0) := by
    intro i m
    change Polynomial.lcoeff ℝ m (q i) = _
    simp only [q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hqpos_coeff : ∀ i m, (qpos i).coeff m =
      ∑ r : Fin (deg i), |(b i r : ℝ)| * (if m = r.val + 1 then 1 else 0) := by
    intro i m
    change Polynomial.lcoeff ℝ m (qpos i) = _
    simp only [qpos, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
  have hq_eval : ∀ i z, (q i).eval z = ∑ r : Fin (deg i), (b i r : ℝ) * z ^ (r.val + 1) := by
    intro i z
    change Polynomial.evalRingHom z (q i) = _
    simp only [q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
  have hqpos_eval : ∀ i z, (qpos i).eval z =
      ∑ r : Fin (deg i), |(b i r : ℝ)| * z ^ (r.val + 1) := by
    intro i z
    change Polynomial.evalRingHom z (qpos i) = _
    simp only [qpos, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
  have hq0 : ∀ i, (q i).coeff 0 = 0 := by
    intro i
    rw [hq_coeff]
    exact Finset.sum_eq_zero fun r _ ↦ by simp
  have hmaj : ∀ i m, |(q i).coeff m| ≤ (qpos i).coeff m := by
    intro i m
    rw [hq_coeff, hqpos_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    split_ifs <;> simp
  have hqpos_eval_le : ∀ i, (qpos i).eval y ≤ (B : ℝ) * (d : ℝ) / (X : ℝ) := by
    intro i
    rw [hqpos_eval]
    have hterm : ∀ r : Fin (deg i), |(b i r : ℝ)| * y ^ (r.val + 1) ≤ (B : ℝ) * y := by
      intro r
      have hbr : |(b i r : ℝ)| ≤ (B : ℝ) := abs_intCast_le_of_natAbs_le (hb_le i r)
      have hypow : y ^ (r.val + 1) ≤ y := by
        calc y ^ (r.val + 1) = y ^ r.val * y := pow_succ y r.val
          _ ≤ 1 * y := mul_le_mul_of_nonneg_right (pow_le_one₀ hy_pos.le hy_le1) hy_pos.le
          _ = y := one_mul y
      exact mul_le_mul hbr hypow (pow_nonneg hy_pos.le _) (Nat.cast_nonneg B)
    calc ∑ r : Fin (deg i), |(b i r : ℝ)| * y ^ (r.val + 1)
        ≤ ∑ _r : Fin (deg i), (B : ℝ) * y := Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (deg i : ℝ) * ((B : ℝ) * y) := by simp
      _ ≤ (d : ℝ) * ((B : ℝ) * y) := by
          gcongr; exact_mod_cast (hd_gt i).le
      _ = (B : ℝ) * (d : ℝ) / (X : ℝ) := by simp only [y]; ring
  have hd_le_N : d ≤ N := Nat.le_mul_of_pos_right d hn_pos
  have hn_le_N : n ≤ N := Nat.le_mul_of_pos_left n (by omega)
  have hBd_le_K : B * d ≤ K ^ (N + 1) := by
    calc B * d ≤ K * K ^ N := Nat.mul_le_mul (by omega) (hd_le_N.trans (nat_le_pow_of_two_le hK2))
      _ = K ^ (N + 1) := (pow_succ' K N).symm
  have h2Bd_le_X : 2 * (B * d) ≤ X := by
    calc 2 * (B * d) ≤ K * K ^ (N + 1) := Nat.mul_le_mul hK2 hBd_le_K
      _ = K ^ (N + 2) := (pow_succ' K (N + 1)).symm
      _ ≤ K ^ P1 := Nat.pow_le_pow_right hK1 hexpb.1
      _ ≤ X := hX_ge_K_nat
  have hqpos_half : ∀ i, (qpos i).eval y ≤ 1 / 2 := by
    intro i
    refine (hqpos_eval_le i).trans ?_
    rw [div_le_div_iff₀ hX_rpos (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 * (B * d) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2Bd_le_X
    linarith
  have hq_abs_le_qpos : ∀ i, |(q i).eval y| ≤ (qpos i).eval y := by
    intro i
    rw [hq_eval, hqpos_eval]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_of_nonneg hy_pos.le]
  have hf_eval_eq : ∀ i, (f i).eval y = (a i : ℝ) / (X : ℝ) ^ deg i := by
    intro i
    have hXpow_ne : (X : ℝ) ^ deg i ≠ 0 := pow_ne_zero _ hX_rpos.ne'
    have hai : (a i : ℝ) = (X : ℝ) ^ deg i +
        ∑ r : Fin (deg i), (b i r : ℝ) * (X : ℝ) ^ (deg i - 1 - r.val) := by
      exact_mod_cast ha_eq i
    rw [hai, add_div, div_self hXpow_ne, Finset.sum_div]
    simp only [f, Polynomial.eval_add, Polynomial.eval_one]
    rw [hq_eval]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : (r.val + 1) + (deg i - 1 - r.val) = deg i := by omega
    rw [mul_div_assoc, show y ^ (r.val + 1) = 1 / (X : ℝ) ^ (r.val + 1) by simp [y]]
    congr 1
    rw [eq_div_iff hXpow_ne, one_div, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hX_rpos.ne'),
      ← pow_add, hexp]
  have hlog_ai : ∀ i, Real.log (a i : ℝ) =
      (deg i : ℝ) * Real.log (X : ℝ) + Real.log ((f i).eval y) := by
    intro i
    rw [hf_eval_eq i, Real.log_div (Nat.cast_pos.mpr (ha_pos i)).ne' (pow_ne_zero _ hX_rpos.ne'),
      Real.log_pow]
    ring
  let A_int : ℤ := ∑ i : Fin n, c i * (deg i : ℤ)
  let A : ℝ := (A_int : ℝ) * Real.log (X : ℝ)
  let S_val : ℝ := ∑ i : Fin n, (c i : ℝ) * Real.log ((f i).eval y)
  have hE_split : ∑ i : Fin n, (c i : ℝ) * Real.log (a i : ℝ) = A + S_val := by
    have h1 : ∑ i : Fin n, (c i : ℝ) * Real.log (a i : ℝ) =
        ∑ i : Fin n, ((c i : ℝ) * (deg i : ℝ) * Real.log (X : ℝ) +
          (c i : ℝ) * Real.log ((f i).eval y)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hlog_ai i]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [A, A_int, S_val, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [hE_split]
  by_cases hA : A_int ≠ 0
  · have hA_ge : Real.log (X : ℝ) ≤ |A| := by
      have h1 : (1 : ℝ) ≤ |(A_int : ℝ)| := by exact_mod_cast Int.one_le_abs hA
      rw [show |A| = |(A_int : ℝ)| * |Real.log (X : ℝ)| from abs_mul _ _,
        abs_of_nonneg (Real.log_nonneg hX_ge1_r)]
      exact le_mul_of_one_le_left (Real.log_nonneg hX_ge1_r) h1
    have hS_le : |S_val| ≤ 2 * (n : ℝ) * (C : ℝ) * (B : ℝ) * (d : ℝ) / (X : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : Fin n, |(c i : ℝ) * Real.log ((f i).eval y)| ≤
          (C : ℝ) * (2 * ((B : ℝ) * (d : ℝ) / (X : ℝ))) := by
        intro i
        rw [abs_mul]
        have hci : |(c i : ℝ)| ≤ (C : ℝ) := abs_intCast_le_of_natAbs_le (hc_le i)
        have hlogf : |Real.log ((f i).eval y)| ≤ 2 * ((B : ℝ) * (d : ℝ) / (X : ℝ)) := by
          have hfeq : (f i).eval y = 1 + (q i).eval y := by simp [f]
          rw [hfeq]
          have habs_le : |(q i).eval y| ≤ 1 / 2 := (hq_abs_le_qpos i).trans (hqpos_half i)
          exact (abs_log_one_add_le_two_mul_abs habs_le).trans
            (mul_le_mul_of_nonneg_left ((hq_abs_le_qpos i).trans (hqpos_eval_le i)) (by norm_num))
        exact mul_le_mul hci hlogf (abs_nonneg _) (Nat.cast_nonneg C)
      calc ∑ i : Fin n, |(c i : ℝ) * Real.log ((f i).eval y)|
          ≤ ∑ _i : Fin n, (C : ℝ) * (2 * ((B : ℝ) * (d : ℝ) / (X : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * (n : ℝ) * (C : ℝ) * (B : ℝ) * (d : ℝ) / (X : ℝ) := by simp; ring
    have hC_lt_sqrt : (C : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg C)]
      exact Real.sqrt_le_sqrt hX_C.le
    have h4nBd_le : (2 * n * (B * d)) ^ 2 ≤ X := by
      have h1 : 2 * n * (B * d) ≤ K ^ (2 * N + 2) := by
        calc 2 * n * (B * d) ≤ K * K ^ N * K ^ (N + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul hK2 (hn_le_N.trans (nat_le_pow_of_two_le hK2)))
                hBd_le_K
          _ = K ^ (2 * N + 2) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      calc (2 * n * (B * d)) ^ 2 ≤ (K ^ (2 * N + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = K ^ (4 * N + 4) := by rw [← pow_mul]; congr 1; omega
        _ ≤ K ^ P1 := Nat.pow_le_pow_right hK1 hexpb.2.1
        _ ≤ X := hX_ge_K_nat
    have hS_le_1 : |S_val| ≤ 1 := by
      have hsq : (2 * (n : ℝ) * (B : ℝ) * (d : ℝ)) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) * (B : ℝ) * (d : ℝ))]
        refine Real.sqrt_le_sqrt ?_
        have hcast : ((2 * n * (B * d)) ^ 2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h4nBd_le
        linarith
      calc |S_val| ≤ 2 * (n : ℝ) * (C : ℝ) * (B : ℝ) * (d : ℝ) / (X : ℝ) := hS_le
        _ = (2 * (n : ℝ) * (B : ℝ) * (d : ℝ)) * (C : ℝ) / (X : ℝ) := by ring
        _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) / (X : ℝ) := by gcongr
        _ = (X : ℝ) / (X : ℝ) := by rw [Real.mul_self_sqrt hX_rpos.le]
        _ = 1 := div_self hX_rpos.ne'
    have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
      have hX_ge_16 : (16 : ℝ) ≤ (X : ℝ) := by
        have : 16 ≤ X := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ K ^ P1 := (Nat.pow_le_pow_left hK2 4).trans (Nat.pow_le_pow_right hK1 hexpb.2.2.2.2)
            _ ≤ X := hX_ge_K_nat
        exact_mod_cast this
      calc (2 : ℝ) = 4 * (1 / 2) := by norm_num
        _ ≤ 4 * Real.log 2 := by linarith [half_le_log_two]
        _ = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (by positivity)
            ((show (2 : ℝ) ^ 4 = 16 by norm_num).le.trans hX_ge_16)
    have hE_ge1 : (1 : ℝ) ≤ |A + S_val| := by
      have htri : |A| - |S_val| ≤ |A + S_val| := by
        have := abs_sub_abs_le_abs_sub A (-S_val)
        simpa [sub_neg_eq_add] using this
      linarith
    have h1_ge : 1 / (X : ℝ) ^ P2 ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ hX_ge1_r) (by positivity)
    exact h1_ge.trans hE_ge1
  · push Not at hA
    have hA0 : A = 0 := by simp [A, hA]
    rw [hA0, zero_add]
    rw [hE_split, hA0, zero_add] at hE
    let P_ser : ℝ⟦X⟧ := ∑ i : Fin n, PowerSeries.C (c i : ℝ) * logPoly (f i)
    let logCoeff : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (-1 : ℝ) ^ (k + 1) / (k : ℝ)
    have hcoeff_logPoly : ∀ i j, PowerSeries.coeff j (logPoly (f i)) =
        ∑ k ∈ Finset.range (j + 1), logCoeff k * ((q i) ^ k).coeff j := by
      intro i j
      have hf0 : (f i).eval 0 = 1 := by
        simp [f, ← Polynomial.coeff_zero_eq_eval_zero, hq0 i]
      have hlogeq : logPoly (f i) = (PowerSeries.log ℝ).subst (q i : ℝ⟦X⟧) := by
        rw [logPoly_eq_subst_of_eval_zero_eq_one hf0]
        simp [f]
      rw [hlogeq, coeff_subst_poly_of_coeff_zero (PowerSeries.log ℝ) (q i) (hq0 i) j]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_log]
      congr 1
      dsimp only [logCoeff]
      split_ifs <;> simp
    have hhasSum_i : ∀ i : Fin n,
        HasSum (fun j ↦ PowerSeries.coeff j (logPoly (f i)) * y ^ j) (Real.log ((f i).eval y)) := by
      intro i
      have hlog_series : HasSum (fun k ↦ logCoeff k * ((q i).eval y) ^ k)
          (Real.log ((f i).eval y)) := by
        have hlt1 : |-(q i).eval y| < 1 := by
          rw [abs_neg]
          exact ((hq_abs_le_qpos i).trans (hqpos_half i)).trans_lt (by norm_num)
        have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one hlt1).neg
        rw [neg_neg, sub_neg_eq_add] at h1
        have h2 : HasSum (fun k ↦ logCoeff (k + 1) * ((q i).eval y) ^ (k + 1))
            (Real.log (1 + (q i).eval y) -
              ∑ k ∈ Finset.range 1, logCoeff k * ((q i).eval y) ^ k) := by
          rw [Finset.sum_range_one]
          simp only [logCoeff, ↓reduceIte, zero_mul, sub_zero]
          refine h1.congr_fun fun k ↦ ?_
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          rw [neg_eq_neg_one_mul ((q i).eval y), mul_pow, pow_succ (-1 : ℝ) (k + 1)]
          ring
        have h3 := (hasSum_nat_add_iff' 1 (f := fun k ↦ logCoeff k * ((q i).eval y) ^ k)).mp h2
        simpa [f] using h3
      have hres := hasSum_subst_eval_of_majorant (hq0 i) (hmaj i)
        (fun k ↦ by
          dsimp only [logCoeff]
          split_ifs with hk0
          · norm_num
          · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (Nat.cast_pos.mpr
              (Nat.pos_of_ne_zero hk0))]
            exact div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by positivity))
        hy_pos.le (hqpos_half i) hlog_series
      exact hres.congr_fun fun j ↦ by rw [hcoeff_logPoly i j]
    have hhasSum_P : HasSum (fun j ↦ PowerSeries.coeff j P_ser * y ^ j) S_val := by
      have hsum_all := hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
        (hhasSum_i i).mul_left (c i : ℝ)
      refine hsum_all.congr_fun fun j ↦ ?_
      simp only [P_ser, map_sum, PowerSeries.coeff_C_mul, Finset.sum_mul, mul_assoc]
    have hP_ne : P_ser ≠ 0 := by
      intro h0
      have hS0 : S_val = 0 := hhasSum_P.unique (by simp [h0])
      exact hE hS0
    have hf_deg : ∀ i, (f i).natDegree ≤ d := by
      intro i
      refine (Polynomial.natDegree_add_le 1 (q i)).trans ?_
      simp only [Polynomial.natDegree_one, max_le_iff]
      refine ⟨by omega, Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by
        rw [Polynomial.natDegree_X_pow]; have := hd_gt i; omega)
    have hf0_pos : ∀ i, 0 < (f i).eval 0 := by
      intro i
      simp [f, ← Polynomial.coeff_zero_eq_eval_zero, hq0 i]
    have hord_le : P_ser.order ≤ (N : ℕ∞) :=
      order_sum_log_poly (fun i ↦ (c i : ℝ)) f hf_deg hf0_pos hP_ne
    set ℓ : ℕ := P_ser.order.toNat
    have hℓ_le : ℓ ≤ N := by
      have hcast : (ℓ : ℕ∞) ≤ (N : ℕ∞) := by
        rw [PowerSeries.coe_toNat_order hP_ne]
        exact hord_le
      exact_mod_cast hcast
    have hℓ_coeff_ne : PowerSeries.coeff ℓ P_ser ≠ 0 := PowerSeries.coeff_order hP_ne
    have hlead_int : ∃ M : ℤ, (ℓ.factorial : ℝ) * PowerSeries.coeff ℓ P_ser = (M : ℝ) := by
      refine ⟨∑ i : Fin n, c i * ∑ k ∈ Finset.range (ℓ + 1),
          (if k = 0 then (0 : ℤ) else (-1 : ℤ) ^ (k + 1) * ((ℓ.factorial / k : ℕ) : ℤ)) *
            ((qInt i) ^ k).coeff ℓ, ?_⟩
      simp only [P_ser, map_sum, PowerSeries.coeff_C_mul, hcoeff_logPoly, Finset.mul_sum,
        Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hq_cast : ((q i) ^ k).coeff ℓ = ((((qInt i) ^ k).coeff ℓ : ℤ) : ℝ) := by
        rw [hq_map i, ← Polynomial.map_pow, Polynomial.coeff_map, Int.coe_castRingHom]
      rw [hq_cast]
      dsimp only [logCoeff]
      split_ifs with hk0
      · simp
      · have hkdvd : k ∣ ℓ.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hk0) hk_le
        have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        have hfac : ((ℓ.factorial / k : ℕ) : ℝ) * (k : ℝ) = (ℓ.factorial : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hkdvd
        rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
        field_simp [hkpos]
        rw [← hfac]
        ring
    have hSℓ_lb : y ^ ℓ / (ℓ.factorial : ℝ) ≤ |PowerSeries.coeff ℓ P_ser * y ^ ℓ| := by
      obtain ⟨M, hM⟩ := hlead_int
      have hM_ne : M ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero] at hM
        exact (mul_eq_zero.mp hM).elim (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)) hℓ_coeff_ne
      have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast Int.one_le_abs hM_ne
      have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
      have hcoeff_lb : 1 / (ℓ.factorial : ℝ) ≤ |PowerSeries.coeff ℓ P_ser| := by
        rw [div_le_iff₀ hfac_pos, mul_comm]
        calc (1 : ℝ) ≤ |(M : ℝ)| := hM1
          _ = |(ℓ.factorial : ℝ) * PowerSeries.coeff ℓ P_ser| := by rw [← hM]
          _ = (ℓ.factorial : ℝ) * |PowerSeries.coeff ℓ P_ser| := by
              rw [abs_mul, abs_of_pos hfac_pos]
      rw [abs_mul, abs_of_pos (pow_pos hy_pos ℓ)]
      calc y ^ ℓ / (ℓ.factorial : ℝ) = (1 / (ℓ.factorial : ℝ)) * y ^ ℓ := by ring
        _ ≤ |PowerSeries.coeff ℓ P_ser| * y ^ ℓ :=
            mul_le_mul_of_nonneg_right hcoeff_lb (pow_nonneg hy_pos.le ℓ)
    have hBd_ge2_nat : 2 ≤ B * d := by
      calc 2 ≤ d := hd_ge2
        _ = 1 * d := (Nat.one_mul d).symm
        _ ≤ B * d := Nat.mul_le_mul_right d hB1
    have hBd_ge2 : (2 : ℝ) ≤ (B : ℝ) * (d : ℝ) := by exact_mod_cast hBd_ge2_nat
    have hcoeff_ub : ∀ j : ℕ,
        |PowerSeries.coeff j P_ser| ≤ (n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (j + 1) := by
      intro j
      simp only [P_ser, map_sum, PowerSeries.coeff_C_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : Fin n,
          |(c i : ℝ) * PowerSeries.coeff j (logPoly (f i))| ≤
            (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (j + 1) := by
        intro i
        rw [abs_mul, hcoeff_logPoly i j]
        have hci : |(c i : ℝ)| ≤ (C : ℝ) := abs_intCast_le_of_natAbs_le (hc_le i)
        have hqpos1 : (qpos i).eval 1 ≤ (B : ℝ) * (d : ℝ) := by
          rw [hqpos_eval]
          simp only [one_pow, mul_one]
          calc ∑ r : Fin (deg i), |(b i r : ℝ)|
              ≤ ∑ _r : Fin (deg i), (B : ℝ) := Finset.sum_le_sum fun r _ ↦
                abs_intCast_le_of_natAbs_le (hb_le i r)
            _ = (deg i : ℝ) * (B : ℝ) := by simp
            _ ≤ (d : ℝ) * (B : ℝ) := by gcongr; exact_mod_cast (hd_gt i).le
            _ = (B : ℝ) * (d : ℝ) := by ring
        have hnn : ∀ m, 0 ≤ (qpos i).coeff m := fun m ↦ (abs_nonneg _).trans (hmaj i m)
        have hlog_ub : |∑ k ∈ Finset.range (j + 1), logCoeff k * ((q i) ^ k).coeff j| ≤
            ((B : ℝ) * (d : ℝ)) ^ (j + 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_range_pow_le_pow_succ hBd_ge2 j)
          rw [abs_mul]
          have hlc : |logCoeff k| ≤ 1 := by
            dsimp only [logCoeff]
            split_ifs with hk0
            · norm_num
            · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
                abs_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))]
              exact div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by positivity)
          have hqpow : |((q i) ^ k).coeff j| ≤ ((B : ℝ) * (d : ℝ)) ^ k := by
            calc |((q i) ^ k).coeff j| ≤ ((qpos i) ^ k).coeff j :=
                  abs_coeff_pow_le_majorant (q i) (qpos i) (hmaj i) k j
              _ ≤ ((qpos i) ^ k).eval 1 :=
                  coeff_le_eval_one_of_nonneg _ (coeff_nonneg_pow_of_nonneg _ hnn k) j
              _ = ((qpos i).eval 1) ^ k := by rw [Polynomial.eval_pow]
              _ ≤ ((B : ℝ) * (d : ℝ)) ^ k := by
                  gcongr
                  rw [hqpos_eval]
                  exact Finset.sum_nonneg fun _ _ ↦ by positivity
          exact (mul_le_mul hlc hqpow (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        exact mul_le_mul hci hlog_ub (abs_nonneg _) (Nat.cast_nonneg C)
      calc ∑ i : Fin n, |(c i : ℝ) * PowerSeries.coeff j (logPoly (f i))|
          ≤ ∑ _i : Fin n, (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (j + 1) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (j + 1) := by simp; ring
    have htail : ∀ t : ℕ, 1 ≤ t →
        |PowerSeries.coeff (ℓ + t) P_ser * y ^ (ℓ + t)| ≤
          |PowerSeries.coeff ℓ P_ser * y ^ ℓ| / 2 ^ (t + 1) := by
      intro t ht
      have hbase_nat :
          (2 ^ (t + 1) * n * (B * d) ^ (ℓ + t + 1) * ℓ.factorial) ^ 2 ≤ X ^ (2 * t - 1) := by
        have hfac_le : ℓ.factorial ≤ K ^ (N ^ 2) :=
          (Nat.factorial_le hℓ_le).trans (nat_factorial_le_pow_sq hK2)
        have hinner : 2 ^ (t + 1) * n * (B * d) ^ (ℓ + t + 1) * ℓ.factorial ≤
            K ^ ((t + 1) + N + (N + 1) * (N + t + 1) + N ^ 2) := by
          have h1 : 2 ^ (t + 1) ≤ K ^ (t + 1) := Nat.pow_le_pow_left hK2 (t + 1)
          have h2 : n ≤ K ^ N := hn_le_N.trans (nat_le_pow_of_two_le hK2)
          have h3 : (B * d) ^ (ℓ + t + 1) ≤ K ^ ((N + 1) * (N + t + 1)) := by
            calc (B * d) ^ (ℓ + t + 1) ≤ (B * d) ^ (N + t + 1) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ (K ^ (N + 1)) ^ (N + t + 1) := Nat.pow_le_pow_left hBd_le_K _
              _ = K ^ ((N + 1) * (N + t + 1)) := (pow_mul K _ _).symm
          calc 2 ^ (t + 1) * n * (B * d) ^ (ℓ + t + 1) * ℓ.factorial
              ≤ K ^ (t + 1) * K ^ N * K ^ ((N + 1) * (N + t + 1)) * K ^ (N ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) hfac_le
            _ = K ^ ((t + 1) + N + (N + 1) * (N + t + 1) + N ^ 2) := by
                simp only [← pow_add]
        calc (2 ^ (t + 1) * n * (B * d) ^ (ℓ + t + 1) * ℓ.factorial) ^ 2
            ≤ (K ^ ((t + 1) + N + (N + 1) * (N + t + 1) + N ^ 2)) ^ 2 :=
              Nat.pow_le_pow_left hinner 2
          _ = K ^ (2 * ((t + 1) + N + (N + 1) * (N + t + 1) + N ^ 2)) := by
              rw [← pow_mul, mul_comm]
          _ ≤ K ^ (P1 * (2 * t - 1)) :=
              Nat.pow_le_pow_right hK1 (sumlog_tail_exp_le N t ht)
          _ = (K ^ P1) ^ (2 * t - 1) := pow_mul K P1 (2 * t - 1)
          _ ≤ X ^ (2 * t - 1) := Nat.pow_le_pow_left hX_ge_K_nat _
      have hmul_le :
          (2 : ℝ) ^ (t + 1) * (n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1) *
            (ℓ.factorial : ℝ) ≤ (X : ℝ) ^ t := by
        have hsq :
            ((2 : ℝ) ^ (t + 1) * (n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1) *
              (ℓ.factorial : ℝ)) ^ 2 ≤ ((X : ℝ) ^ t) ^ 2 := by
          have hnat_r :
              ((2 : ℝ) ^ (t + 1) * (n : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1) *
                (ℓ.factorial : ℝ)) ^ 2 ≤ (X : ℝ) ^ (2 * t - 1) := by
            exact_mod_cast hbase_nat
          calc ((2 : ℝ) ^ (t + 1) * (n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1) *
                (ℓ.factorial : ℝ)) ^ 2
              = ((2 : ℝ) ^ (t + 1) * (n : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1) *
                  (ℓ.factorial : ℝ)) ^ 2 * (C : ℝ) ^ 2 := by ring
            _ ≤ (X : ℝ) ^ (2 * t - 1) * (X : ℝ) := by gcongr
            _ = (X : ℝ) ^ (2 * t) := by
                rw [← pow_succ, show 2 * t - 1 + 1 = 2 * t by omega]
            _ = ((X : ℝ) ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
        exact le_of_sq_le_sq hsq (by positivity)
      calc |PowerSeries.coeff (ℓ + t) P_ser * y ^ (ℓ + t)|
          = |PowerSeries.coeff (ℓ + t) P_ser| * y ^ (ℓ + t) := by
              rw [abs_mul, abs_of_pos (pow_pos hy_pos _)]
        _ ≤ ((n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1)) * (y ^ ℓ * y ^ t) := by
              rw [pow_add]; gcongr; exact hcoeff_ub (ℓ + t)
        _ ≤ (y ^ ℓ / (ℓ.factorial : ℝ)) / 2 ^ (t + 1) := by
              have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
              rw [show y ^ t = 1 / (X : ℝ) ^ t by simp [y]]
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (t + 1)),
                le_div_iff₀ hfac_pos]
              have hXt_pos : (0 : ℝ) < (X : ℝ) ^ t := pow_pos hX_rpos t
              calc (n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1) *
                    (y ^ ℓ * (1 / (X : ℝ) ^ t)) * 2 ^ (t + 1) * (ℓ.factorial : ℝ)
                  = ((2 : ℝ) ^ (t + 1) * (n : ℝ) * (C : ℝ) * ((B : ℝ) * (d : ℝ)) ^ (ℓ + t + 1) *
                      (ℓ.factorial : ℝ)) / (X : ℝ) ^ t * y ^ ℓ := by ring
                _ ≤ (X : ℝ) ^ t / (X : ℝ) ^ t * y ^ ℓ := by gcongr
                _ = y ^ ℓ := by rw [div_self hXt_pos.ne', one_mul]
        _ ≤ |PowerSeries.coeff ℓ P_ser * y ^ ℓ| / 2 ^ (t + 1) := by gcongr
    have hE_ge_half : |PowerSeries.coeff ℓ P_ser * y ^ ℓ| / 2 ≤ |S_val| :=
      abs_ge_half_lead_of_geom_tail hhasSum_P
        (fun j hj ↦ by rw [PowerSeries.coeff_of_lt_order_toNat j hj, zero_mul]) htail
    have hdenom_le : 2 * ℓ.factorial * X ^ ℓ ≤ X ^ P2 := by
      have h2fac : 2 * ℓ.factorial ≤ X := by
        calc 2 * ℓ.factorial ≤ K * K ^ (N ^ 2) :=
              Nat.mul_le_mul hK2 ((Nat.factorial_le hℓ_le).trans (nat_factorial_le_pow_sq hK2))
          _ = K ^ (N ^ 2 + 1) := (pow_succ' K (N ^ 2)).symm
          _ ≤ K ^ P1 := Nat.pow_le_pow_right hK1 hexpb.2.2.1
          _ ≤ X := hX_ge_K_nat
      calc 2 * ℓ.factorial * X ^ ℓ ≤ X * X ^ N :=
            Nat.mul_le_mul h2fac (Nat.pow_le_pow_right hX_pos hℓ_le)
        _ = X ^ (N + 1) := (pow_succ' X N).symm
        _ ≤ X ^ P2 := Nat.pow_le_pow_right hX_pos hexpb.2.2.2.1
    calc 1 / (X : ℝ) ^ P2 ≤ 1 / ((2 : ℝ) * (ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) := by
          gcongr; exact_mod_cast hdenom_le
      _ = (y ^ ℓ / (ℓ.factorial : ℝ)) / 2 := by
          simp only [y, one_div_pow]; ring
      _ ≤ |PowerSeries.coeff ℓ P_ser * y ^ ℓ| / 2 := by gcongr
      _ ≤ |S_val| := hE_ge_half

end Papers.arxiv_2304_13605
