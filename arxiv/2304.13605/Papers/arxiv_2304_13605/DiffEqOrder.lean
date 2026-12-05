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

public import Papers.arxiv_2304_13605.Wronskian

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Order Bounds for Sums of Solutions of First-Order Linear Differential Equations

Formalizes Section 3 (`sec:diffeqs`: Theorem 5 / `thm:diffeq1` and Corollary 1 /
`coro:exp_proot_etc`) together with Theorem 1 (`thm:order_SSR`, Kayal–Saha 2012) from
Louis Gaillard and Gorav Jindal, *On the Order of Power Series and the Sum of Square Roots
Problem* (`arXiv:2304.13605`), all proved unconditionally under standard Lean axioms.

## Formalization Notes on Corollary 1(i)–(ii)

In Corollary 1 (`arxiv.tex:319-325`), the statement assumes $\deg g_i \le d$ and
$\deg f_i \le d$, while the proof (`arxiv.tex:328-332`) applies Theorem 5 with degree parameter
$d - 1$ (from $\deg f_i' \le d - 1$), overlooking that $g_i$ can still have degree $d$.
Consequently, the literal printed bounds $n^2(d-1) + n - 1$ (Part (i)) and
$4n^2(d-1) + 2n - 1$ (Part (ii)) are refuted at $n = 1, d = 1$ (indeed for all $d \ge 1$ in
Part (i)) by `counterexample_coro_exp_literal` and `counterexample_coro_sincos_literal`.
We prove both sharp repairs:
- Under $\deg g_i \le d - 1$ (and $d \ge 1$), the paper's exact bounds hold
  (`order_sum_exp_poly_of_deg_lt`, `order_sum_trig_hyp_poly_of_deg_lt`).
- Under the paper's original hypothesis $\deg g_i \le d$, the sharp bounds
  $n d + \binom{n}{2}(d - 1) + n - 1 \le n^2 d + n - 1$ and
  $2 n d + \binom{2n}{2}(d - 1) + 2 n - 1 \le 4 n^2 d + 2 n - 1$ hold
  (`order_sum_exp_poly`, `order_sum_trig_hyp_poly`).
Part (iii) (`order_sum_rational_real_pow`) holds verbatim as stated.

## Main results

- `order_sum_linear_diffeq_one` (`thm:diffeq1`, `arxiv.tex:208-214, 304-315`)
- `order_sum_sqrt_poly` (`thm:order_SSR`, `arxiv.tex:158-161`)
- `counterexample_coro_exp_literal`, `counterexample_coro_sincos_literal`
- `order_sum_exp_poly_of_deg_lt`, `order_sum_exp_poly` (`coro:exp_proot_etc` Part (i))
- `order_sum_trig_hyp_poly_of_deg_lt`, `order_sum_trig_hyp_poly` (`coro:exp_proot_etc` Part (ii))
- `order_sum_rational_real_pow` (`coro:exp_proot_etc` Part (iii))
-/

public section

namespace Papers.arxiv_2304_13605

open PowerSeries
open scoped Polynomial BigOperators

/-! ### Helper lemmas for polynomial order, Leibniz rule, and ODE derivatives -/

private lemma order_mul_field {K : Type*} [Field K] (f g : K⟦X⟧) :
    (f * g).order = f.order + g.order := by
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
          exact absurd (Finset.mem_antidiagonal.mpr (rfl : f.order.toNat + g.order.toNat = _)) hnot
      have hne0 : PowerSeries.coeff (f.order.toNat + g.order.toNat) (f * g) ≠ 0 := by
        rw [hcoeff]
        exact mul_ne_zero (PowerSeries.coeff_order hf) (PowerSeries.coeff_order hg)
      have hle := PowerSeries.order_le (f.order.toNat + g.order.toNat) hne0
      rwa [Nat.cast_add, PowerSeries.coe_toNat_order hf, PowerSeries.coe_toNat_order hg] at hle

private lemma order_prod_field {K ι : Type*} [Field K] (s : Finset ι) (f : ι → K⟦X⟧) :
    (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, order_mul_field, ih]

private lemma order_poly_le_natDegree {K : Type*} [Semiring K] {p : K[X]} (hp : p ≠ 0) :
    (p : K⟦X⟧).order ≤ p.natDegree := by
  refine PowerSeries.order_le p.natDegree ?_
  rw [Polynomial.coeff_coe]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp

private lemma order_poly_eq_zero_of_eval_zero_ne {K : Type*} [CommRing K] {p : K[X]}
    (hp : p.eval 0 ≠ 0) : (p : K⟦X⟧).order = 0 := by
  apply le_antisymm _ bot_le
  refine PowerSeries.order_le 0 ?_
  rwa [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]

private lemma iterate_derivative_mul_leibniz {K : Type*} [CommRing K] (u v : K⟦X⟧) (j : ℕ) :
    (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[j] (u * v) =
      ∑ k ∈ Finset.range (j + 1),
        (j.choose k : K) •
          ((PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[j - k] u *
            (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[k] v) := by
  let D : Derivation K K⟦X⟧ K⟦X⟧ := PowerSeries.derivative
  change D^[j] (u * v) = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (j + 1),
        D ((j.choose k : K) • (D^[j - k] u * D^[k] v)) =
          (j.choose k : K) • (D^[j + 1 - k] u * D^[k] v) +
          (j.choose k : K) • (D^[j - k] u * D^[k + 1] v) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Derivation.map_smul, D.leibniz, smul_eq_mul, smul_eq_mul, smul_add]
      have h1 : D (D^[j - k] u) = D^[j + 1 - k] u := by
        rw [← Function.iterate_succ_apply' D (j - k) u, Nat.sub_add_comm hkj]
      have h2 : D (D^[k] v) = D^[k + 1] v := (Function.iterate_succ_apply' D k v).symm
      rw [h1, h2, mul_comm (D^[k] v), add_comm]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hA : ∑ k ∈ Finset.range (j + 1), (j.choose k : K) • (D^[j + 1 - k] u * D^[k] v) =
        (1 : K) • (D^[j + 1] u * v) +
        ∑ k ∈ Finset.range j, (j.choose (k + 1) : K) • (D^[j - k] u * D^[k + 1] v) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, Function.iterate_zero,
        id_eq, Nat.add_sub_add_right, add_comm]
    have hB : ∑ k ∈ Finset.range (j + 1), (j.choose k : K) • (D^[j - k] u * D^[k + 1] v) =
        (∑ k ∈ Finset.range j, (j.choose k : K) • (D^[j - k] u * D^[k + 1] v)) +
        (1 : K) • (u * D^[j + 1] v) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Function.iterate_zero, id_eq]
    rw [hA, hB]
    have hRHS :
        ∑ k ∈ Finset.range (j + 2), ((j + 1).choose k : K) • (D^[j + 1 - k] u * D^[k] v) =
        (1 : K) • (D^[j + 1] u * v) +
        (∑ k ∈ Finset.range j,
          ((j.choose (k + 1) : K) + (j.choose k : K)) • (D^[j - k] u * D^[k + 1] v)) +
        (1 : K) • (u * D^[j + 1] v) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.sub_zero,
        Function.iterate_zero, id_eq, Nat.add_sub_add_right]
      have hmid :
          ∑ k ∈ Finset.range j,
              ((j + 1).choose (k + 1) : K) • (D^[j - k] u * D^[k + 1] v) =
            ∑ k ∈ Finset.range j,
              ((j.choose (k + 1) : K) + (j.choose k : K)) • (D^[j - k] u * D^[k + 1] v) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_comm (j.choose k : K)]
      rw [hmid]
      abel
    rw [hRHS]
    simp only [add_smul, Finset.sum_add_distrib]
    abel

private lemma iterate_derivative_poly {K : Type*} [CommRing K] (g : K[X]) (k : ℕ) :
    (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[k] (g : K⟦X⟧) =
      ((Polynomial.derivative^[k] g : K[X]) : K⟦X⟧) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, PowerSeries.derivative_coe,
      Function.iterate_succ_apply']

private lemma natDegree_iterate_derivative_le {K : Type*} [CommRing K] (g : K[X]) (k : ℕ) :
    (Polynomial.derivative^[k] g).natDegree ≤ g.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)).trans ih

/-- Recursive numerator polynomials `P_{j}` satisfying `q^j * y^{(j)} = P_j * y` whenever
`q * y' = p * y`. -/
private noncomputable def odeNumPoly {K : Type*} [CommRing K] (p q : K[X]) : ℕ → K[X]
  | 0 => 1
  | j + 1 =>
      (odeNumPoly p q j).derivative * q -
        (j : K[X]) * (odeNumPoly p q j) * q.derivative +
        (odeNumPoly p q j) * p

private lemma odeNumPoly_spec {K : Type*} [CommRing K] {p q : K[X]} {y : K⟦X⟧}
    (hode : (q : K⟦X⟧) * PowerSeries.derivative y = (p : K⟦X⟧) * y) (j : ℕ) :
    (q : K⟦X⟧) ^ j * (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[j] y =
      (odeNumPoly p q j : K⟦X⟧) * y := by
  let D : Derivation K K⟦X⟧ K⟦X⟧ := PowerSeries.derivative
  change (q : K⟦X⟧) ^ j * D^[j] y = _
  induction j with
  | zero => simp [odeNumPoly]
  | succ j ih =>
    have hd := congrArg D ih
    rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hd
    have hD_succ : D (D^[j] y) = D^[j + 1] y := (Function.iterate_succ_apply' D j y).symm
    rw [hD_succ] at hd
    have hmul := congrArg ((q : K⟦X⟧) * ·) hd
    have hcoe_nat : ∀ k : ℕ, ((k : K[X]) : K⟦X⟧) = (k : K⟦X⟧) := fun k ↦
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := K)) k
    have h1 : (q : K⟦X⟧) * ((q : K⟦X⟧) ^ j * D^[j + 1] y + D^[j] y * D ((q : K⟦X⟧) ^ j)) =
        (q : K⟦X⟧) ^ (j + 1) * D^[j + 1] y +
          ((j : K[X]) : K⟦X⟧) * (q.derivative : K⟦X⟧) * ((q : K⟦X⟧) ^ j * D^[j] y) := by
      cases j with
      | zero => simp [pow_one]
      | succ m =>
        rw [Derivation.leibniz_pow, PowerSeries.derivative_coe, hcoe_nat]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
        ring
    have h2 : (q : K⟦X⟧) * ((odeNumPoly p q j : K⟦X⟧) * D y + y * D (odeNumPoly p q j : K⟦X⟧)) =
        (odeNumPoly p q j : K⟦X⟧) * ((q : K⟦X⟧) * D y) +
          (q : K⟦X⟧) * ((odeNumPoly p q j).derivative : K⟦X⟧) * y := by
      rw [PowerSeries.derivative_coe]
      ring
    rw [h1, h2, ih, hode] at hmul
    simp only [odeNumPoly, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul]
    linear_combination hmul

private lemma natDegree_odeNumPoly_le {K : Type*} [CommRing K] {p q : K[X]} {dp dq : ℕ}
    (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) (j : ℕ) :
    (odeNumPoly p q j).natDegree ≤ j * max dp dq := by
  induction j with
  | zero => simp [odeNumPoly]
  | succ j ih =>
    simp only [odeNumPoly]
    have h1 : ((odeNumPoly p q j).derivative * q).natDegree ≤ (j + 1) * max dp dq := by
      calc ((odeNumPoly p q j).derivative * q).natDegree
          ≤ (odeNumPoly p q j).derivative.natDegree + q.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (odeNumPoly p q j).natDegree + q.natDegree :=
            Nat.add_le_add_right
              ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)) _
        _ ≤ j * max dp dq + dq := Nat.add_le_add ih hq
        _ ≤ (j + 1) * max dp dq := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_le_add_left (le_max_right dp dq) _
    have h2 : (((j : K[X]) * odeNumPoly p q j) * q.derivative).natDegree ≤
        (j + 1) * max dp dq := by
      calc (((j : K[X]) * odeNumPoly p q j) * q.derivative).natDegree
          ≤ ((j : K[X]) * odeNumPoly p q j).natDegree + q.derivative.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ ((j : K[X]).natDegree + (odeNumPoly p q j).natDegree) + q.natDegree :=
            Nat.add_le_add Polynomial.natDegree_mul_le
              ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1))
        _ ≤ (0 + j * max dp dq) + dq := by
            have hj0 : (j : K[X]).natDegree = 0 := Polynomial.natDegree_natCast j
            rw [hj0]
            exact Nat.add_le_add (Nat.add_le_add_left ih 0) hq
        _ ≤ (j + 1) * max dp dq := by
            rw [zero_add, Nat.add_mul, one_mul]
            exact Nat.add_le_add_left (le_max_right dp dq) _
    have h3 : (odeNumPoly p q j * p).natDegree ≤ (j + 1) * max dp dq := by
      calc (odeNumPoly p q j * p).natDegree
          ≤ (odeNumPoly p q j).natDegree + p.natDegree := Polynomial.natDegree_mul_le
        _ ≤ j * max dp dq + dp := Nat.add_le_add ih hp
        _ ≤ (j + 1) * max dp dq := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_le_add_left (le_max_left dp dq) _
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)

private lemma natDegree_det_le_sum_row_bounds {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K[X]) (B : Fin n → ℕ)
    (hM : ∀ i j : Fin n, (M i j).natDegree ≤ B i) :
    M.det.natDegree ≤ ∑ i : Fin n, B i := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have h1 : (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natDegree ≤
      (∏ i : Fin n, M (σ i) i).natDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    calc (((Equiv.Perm.sign σ : ℤ) : K[X]) * ∏ i : Fin n, M (σ i) i).natDegree
        ≤ ((Equiv.Perm.sign σ : ℤ) : K[X]).natDegree + (∏ i : Fin n, M (σ i) i).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (∏ i : Fin n, M (σ i) i).natDegree := by
          rw [Polynomial.natDegree_intCast, zero_add]
  refine h1.trans ?_
  calc (∏ i : Fin n, M (σ i) i).natDegree
      ≤ ∑ i : Fin n, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i : Fin n, B (σ i) := Finset.sum_le_sum fun i _ ↦ hM (σ i) i
    _ = ∑ i : Fin n, B i := Equiv.sum_comp σ B

/-! ### Core Refined Order Bound for First-Order Linear Differential Equations -/

/-- Refined form of **Theorem 5 (`thm:diffeq1`)** tracking separate degree bounds `dg` (for `g_i`),
`dp` (for `p_i`), and `dq` (for `q_i`), with a sharper row-sum bound when `dq = 0`. -/
theorem order_sum_linear_diffeq_one_refined {K : Type*} [Field K] [CharZero K] :
    ∀ {n : ℕ} {dg dp dq : ℕ}
      (c : Fin n → K) (g p q : Fin n → K[X]) (y : Fin n → K⟦X⟧),
      (∀ i, (g i).natDegree ≤ dg) →
      (∀ i, (p i).natDegree ≤ dp) →
      (∀ i, (q i).natDegree ≤ dq) →
      (∀ i, (q i).eval 0 ≠ 0) →
      (∀ i, (q i : K⟦X⟧) * PowerSeries.derivative (y i) = (p i : K⟦X⟧) * y i) →
      (∑ i : Fin n, c i • ((g i : K⟦X⟧) * y i)) ≠ 0 →
      (∑ i : Fin n, c i • ((g i : K⟦X⟧) * y i)).order ≤
        (∑ i : Fin n, (y i).order) +
          ((n * dg + (∑ j : Fin n, ((n - 1 - j.val) * dq + j.val * max dp dq)) + (n - 1) : ℕ) : ℕ∞)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hS => by simp at hS
  | n + 1, dg, dp, dq, c, g, p, q, y, hdg, hdp, hdq, hq0, hode, hS => by
    classical
    let h : Fin (n + 1) → K⟦X⟧ := fun i ↦ (g i : K⟦X⟧) * y i
    by_cases hli : LinearIndependent K h
    · -- All `h_i` are linearly independent: compute the Wronskian matrix polynomial factorization.
      let B : Fin (n + 1) → ℕ := fun j ↦ dg + ((n - j.val) * dq + j.val * max dp dq)
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X] :=
        Matrix.of fun j i ↦
          ∑ k ∈ Finset.range (j.val + 1),
            Polynomial.C (j.val.choose k : K) *
              (Polynomial.derivative^[j.val - k] (g i)) *
              (q i) ^ (n - k) * odeNumPoly (p i) (q i) k
      have hM_deg : ∀ j i : Fin (n + 1), (M j i).natDegree ≤ B j := by
        intro j i
        dsimp only [M, Matrix.of_apply]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
        have hkj : k ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hjn : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
        have hdeg_C : (Polynomial.C (j.val.choose k : K)).natDegree = 0 :=
          Polynomial.natDegree_C _
        have hdeg_g : (Polynomial.derivative^[j.val - k] (g i)).natDegree ≤ dg :=
          (natDegree_iterate_derivative_le (g i) (j.val - k)).trans (hdg i)
        have hdeg_q : ((q i) ^ (n - k)).natDegree ≤ (n - k) * dq :=
          (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hdq i))
        have hdeg_P : (odeNumPoly (p i) (q i) k).natDegree ≤ k * max dp dq :=
          natDegree_odeNumPoly_le (hdp i) (hdq i) k
        have hterm :
            (Polynomial.C (j.val.choose k : K) * Polynomial.derivative^[j.val - k] (g i) *
              (q i) ^ (n - k) * odeNumPoly (p i) (q i) k).natDegree ≤
            dg + (n - k) * dq + k * max dp dq := by
          calc _ ≤ (Polynomial.C (j.val.choose k : K) * Polynomial.derivative^[j.val - k] (g i) *
                    (q i) ^ (n - k)).natDegree + (odeNumPoly (p i) (q i) k).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ ((Polynomial.C (j.val.choose k : K) *
                    Polynomial.derivative^[j.val - k] (g i)).natDegree +
                  ((q i) ^ (n - k)).natDegree) + (odeNumPoly (p i) (q i) k).natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ (((Polynomial.C (j.val.choose k : K)).natDegree +
                    (Polynomial.derivative^[j.val - k] (g i)).natDegree) +
                  ((q i) ^ (n - k)).natDegree) + (odeNumPoly (p i) (q i) k).natDegree :=
                Nat.add_le_add_right (Nat.add_le_add_right Polynomial.natDegree_mul_le _) _
            _ ≤ ((0 + dg) + (n - k) * dq) + k * max dp dq := by
                rw [hdeg_C]
                exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hdeg_g 0) hdeg_q) hdeg_P
            _ = dg + (n - k) * dq + k * max dp dq := by omega
        -- Compare `(n - k) * dq + k * max dp dq` with `(n - j) * dq + j * max dp dq`:
        have hcmp : (n - k) * dq + k * max dp dq ≤ (n - j.val) * dq + j.val * max dp dq := by
          have hsub : n - k = (n - j.val) + (j.val - k) := by omega
          have hadd : j.val = k + (j.val - k) := by omega
          calc (n - k) * dq + k * max dp dq
              = (n - j.val) * dq + (j.val - k) * dq + k * max dp dq := by
                  rw [hsub, Nat.add_mul]
            _ ≤ (n - j.val) * dq + (j.val - k) * max dp dq + k * max dp dq := by
                  have hmul_le := Nat.mul_le_mul_left (j.val - k) (le_max_right dp dq)
                  omega
            _ = (n - j.val) * dq + (k + (j.val - k)) * max dp dq := by ring
            _ = (n - j.val) * dq + j.val * max dp dq := by rw [← hadd]
        exact hterm.trans (by dsimp only [B]; omega)
      have hM_entry : ∀ j i : Fin (n + 1),
          (q i : K⟦X⟧) ^ n *
            (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[j.val] (h i) =
          (M j i : K⟦X⟧) * y i := by
        intro j i
        dsimp only [h, M, Matrix.of_apply]
        rw [iterate_derivative_mul_leibniz, Finset.mul_sum]
        have hcoe_sum :
            ((∑ k ∈ Finset.range (j.val + 1),
                Polynomial.C (j.val.choose k : K) *
                  (Polynomial.derivative^[j.val - k] (g i)) *
                  (q i) ^ (n - k) * odeNumPoly (p i) (q i) k : K[X]) : K⟦X⟧) =
              ∑ k ∈ Finset.range (j.val + 1),
                ((Polynomial.C (j.val.choose k : K) *
                  (Polynomial.derivative^[j.val - k] (g i)) *
                  (q i) ^ (n - k) * odeNumPoly (p i) (q i) k : K[X]) : K⟦X⟧) :=
          map_sum (Polynomial.coeToPowerSeries.ringHom (R := K)) _ _
        rw [hcoe_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkn : k ≤ n := le_trans hkj (Nat.lt_succ_iff.mp j.isLt)
        rw [iterate_derivative_poly, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow]
        have hqsplit : (q i : K⟦X⟧) ^ n = (q i : K⟦X⟧) ^ (n - k) * (q i : K⟦X⟧) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        have hsmul : ∀ (a : K) (z : K⟦X⟧), a • z = PowerSeries.C a * z := fun a z ↦ by
          ext m; simp
        rw [hsmul, hqsplit]
        calc (q i : K⟦X⟧) ^ (n - k) * (q i : K⟦X⟧) ^ k *
              (PowerSeries.C (j.val.choose k : K) *
                (((Polynomial.derivative^[j.val - k] (g i) : K[X]) : K⟦X⟧) *
                  (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[k] (y i)))
            = PowerSeries.C (j.val.choose k : K) *
                ((Polynomial.derivative^[j.val - k] (g i) : K[X]) : K⟦X⟧) *
                (q i : K⟦X⟧) ^ (n - k) *
                ((q i : K⟦X⟧) ^ k *
                  (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[k] (y i)) := by ring
          _ = PowerSeries.C (j.val.choose k : K) *
                ((Polynomial.derivative^[j.val - k] (g i) : K[X]) : K⟦X⟧) *
                (q i : K⟦X⟧) ^ (n - k) *
                ((odeNumPoly (p i) (q i) k : K⟦X⟧) * y i) := by rw [odeNumPoly_spec (hode i) k]
          _ = PowerSeries.C (j.val.choose k : K) *
                ((Polynomial.derivative^[j.val - k] (g i) : K[X]) : K⟦X⟧) *
                (q i : K⟦X⟧) ^ (n - k) * (odeNumPoly (p i) (q i) k : K⟦X⟧) * y i := by ring
      have hdet_eq :
          (∏ i : Fin (n + 1), (q i : K⟦X⟧) ^ n) * psWronskian h =
            (∏ i : Fin (n + 1), y i) * (M.det : K⟦X⟧) := by
        have h1 : (∏ i : Fin (n + 1), (q i : K⟦X⟧) ^ n) * psWronskian h =
            Matrix.det (Matrix.of fun j i : Fin (n + 1) ↦
              (q i : K⟦X⟧) ^ n *
                (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[j.val] (h i)) := by
          rw [psWronskian_eq_det, ← Matrix.det_mul_row]
          rfl
        have h2 : Matrix.det (Matrix.of fun j i : Fin (n + 1) ↦
              (q i : K⟦X⟧) ^ n *
                (PowerSeries.derivative (R := K) : K⟦X⟧ → K⟦X⟧)^[j.val] (h i)) =
            Matrix.det (Matrix.of fun j i : Fin (n + 1) ↦ y i * (M j i : K⟦X⟧)) := by
          congr 1
          refine Matrix.ext fun j i ↦ ?_
          dsimp only [Matrix.of_apply]
          rw [hM_entry, mul_comm]
        have hdet_row :
            Matrix.det (Matrix.of fun j i : Fin (n + 1) ↦ y i * (M j i : K⟦X⟧)) =
              (∏ i : Fin (n + 1), y i) *
                Matrix.det (Matrix.of fun j i : Fin (n + 1) ↦ (M j i : K⟦X⟧)) :=
          Matrix.det_mul_row y (Matrix.of fun j i ↦ (M j i : K⟦X⟧))
        rw [h1, h2, hdet_row]
        congr 1
        have hcoe_det :
            Matrix.det (Matrix.of fun j i : Fin (n + 1) ↦ (M j i : K⟦X⟧)) =
              ((Polynomial.coeToPowerSeries.ringHom (R := K)).mapMatrix M).det := rfl
        rw [hcoe_det, ← RingHom.map_det]
        rfl
      -- Nonvanishing of `psWronskian h` via Lemma 5 + Lemma 6
      obtain ⟨A, hA_det, hg'_ne, hg'_inj⟩ := exists_invertible_distinct_orders hli
      have hW_ne : psWronskian h ≠ 0 := by
        have hWg_ne := (wronskian_order_of_distinct_orders hg'_ne hg'_inj).1
        exact ((PowerSeries.derivative (R := K)).wronskian_sum_smul_ne_zero_iff
          h A hA_det).mp hWg_ne
      have hq_ord : (∏ i : Fin (n + 1), (q i : K⟦X⟧) ^ n).order = 0 := by
        rw [order_prod_field]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hqi : ((q i : K⟦X⟧) ^ n).order = 0 := by
          have : (q i : K⟦X⟧) ^ n = ((q i ^ n : K[X]) : K⟦X⟧) := by rw [Polynomial.coe_pow]
          rw [this]
          exact order_poly_eq_zero_of_eval_zero_ne (by simp [hq0 i])
        exact hqi
      have hq_ne : (∏ i : Fin (n + 1), (q i : K⟦X⟧) ^ n) ≠ 0 := by
        intro h0
        have := congrArg PowerSeries.order h0
        rw [hq_ord, PowerSeries.order_zero] at this
        exact absurd this (by simp)
      have hM_det_ne : M.det ≠ 0 := by
        intro h0
        have hprod0 : (∏ i : Fin (n + 1), (q i : K⟦X⟧) ^ n) * psWronskian h = 0 := by
          rw [hdet_eq, h0, Polynomial.coe_zero, mul_zero]
        exact mul_ne_zero hq_ne hW_ne hprod0
      have hW_ord : (psWronskian h).order ≤
          (∑ i : Fin (n + 1), (y i).order) + ↑(∑ j : Fin (n + 1), B j) := by
        have hord_eq := congrArg PowerSeries.order hdet_eq
        rw [order_mul_field, order_mul_field, hq_ord, zero_add, order_prod_field] at hord_eq
        rw [hord_eq]
        gcongr
        exact (order_poly_le_natDegree hM_det_ne).trans
          (by exact_mod_cast natDegree_det_le_sum_row_bounds M B hM_deg)
      -- Apply Theorem 3 (`order_le_wronskianOrder_add_sub_one`) to `F = span(h)`
      let F : Submodule K K⟦X⟧ := Submodule.span K (Set.range h)
      have hF_fin : Module.Finite K F := Module.Finite.span_of_finite K (Set.finite_range h)
      have hF_dim : Module.finrank K F = n + 1 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      let bF : Module.Basis (Fin (n + 1)) K F := Module.Basis.span hli
      have hW_F : wronskianOrder F = (psWronskian h).order := by
        rw [wronskianOrder_eq_of_basis bF]
        have hfun : (fun j : Fin (n + 1) ↦ (bF j : K⟦X⟧)) = h := funext fun j ↦
          congrArg Subtype.val (Module.Basis.span_apply hli j)
        rw [hfun]
      have hS_mem : (∑ i : Fin (n + 1), c i • h i) ∈ F :=
        F.sum_mem fun i _ ↦ F.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩)
      have hbound := order_le_wronskianOrder_add_sub_one F hF_dim hS_mem hS
      rw [hW_F] at hbound
      have hsumB : ∑ j : Fin (n + 1), B j =
          (n + 1) * dg + ∑ j : Fin (n + 1), ((n + 1 - 1 - j.val) * dq + j.val * max dp dq) := by
        simp only [B, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          Nat.add_sub_cancel]
      calc (∑ i : Fin (n + 1), c i • h i).order
          ≤ (psWronskian h).order + ↑(n + 1 - 1) := hbound
        _ ≤ ((∑ i : Fin (n + 1), (y i).order) + ↑(∑ j : Fin (n + 1), B j)) + ↑(n + 1 - 1) := by
            gcongr
        _ = (∑ i : Fin (n + 1), (y i).order) +
              ((n + 1) * dg +
                (∑ j : Fin (n + 1), ((n + 1 - 1 - j.val) * dq + j.val * max dp dq)) +
                (n + 1 - 1) : ℕ) := by
            rw [add_assoc, ← Nat.cast_add, hsumB]
    · -- Linearly dependent case: eliminate one term and apply the induction hypothesis.
      rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨a, ha_sum, j₀, haj₀⟩ := hli
      let e : Fin n ↪ Fin (n + 1) := j₀.succAboveEmb
      let c' : Fin n → K := fun k ↦ c (e k) - (c j₀ / a j₀) * a (e k)
      have hS_eq : ∑ k : Fin n, c' k • h (e k) = ∑ i : Fin (n + 1), c i • h i := by
        have hsplit : ∑ i : Fin (n + 1), c i • h i =
            c j₀ • h j₀ + ∑ k : Fin n, c (e k) • h (e k) :=
          Fin.sum_univ_succAbove (fun i ↦ c i • h i) j₀
        have hrel : ∑ i : Fin (n + 1), a i • h i =
            a j₀ • h j₀ + ∑ k : Fin n, a (e k) • h (e k) :=
          Fin.sum_univ_succAbove (fun i ↦ a i • h i) j₀
        rw [ha_sum] at hrel
        have hj₀_eq : h j₀ = -(a j₀)⁻¹ • ∑ k : Fin n, a (e k) • h (e k) := by
          have h1 : a j₀ • h j₀ = -∑ k : Fin n, a (e k) • h (e k) :=
            eq_neg_of_add_eq_zero_left hrel.symm
          calc h j₀ = (a j₀)⁻¹ • (a j₀ • h j₀) := by rw [inv_smul_smul₀ haj₀]
            _ = (a j₀)⁻¹ • (-∑ k : Fin n, a (e k) • h (e k)) := by rw [h1]
            _ = -(a j₀)⁻¹ • ∑ k : Fin n, a (e k) • h (e k) := by rw [smul_neg, neg_smul]
        rw [hsplit, hj₀_eq, smul_smul, mul_neg, neg_smul, Finset.smul_sum]
        simp only [c', sub_smul, Finset.sum_sub_distrib, div_eq_mul_inv, smul_smul]
        abel
      have hS' : ∑ k : Fin n, c' k • ((g (e k) : K⟦X⟧) * y (e k)) ≠ 0 := by
        change ∑ k : Fin n, c' k • h (e k) ≠ 0
        rw [hS_eq]
        exact hS
      have hih := order_sum_linear_diffeq_one_refined c' (g ∘ e) (p ∘ e) (q ∘ e) (y ∘ e)
        (fun k ↦ hdg (e k)) (fun k ↦ hdp (e k)) (fun k ↦ hdq (e k)) (fun k ↦ hq0 (e k))
        (fun k ↦ hode (e k)) hS'
      simp only [Function.comp_apply] at hih
      rw [show (∑ k : Fin n, c' k • ((g (e k) : K⟦X⟧) * y (e k))) =
          ∑ i : Fin (n + 1), c i • ((g i : K⟦X⟧) * y i) from hS_eq] at hih
      have hy_le : ∑ k : Fin n, (y (e k)).order ≤ ∑ i : Fin (n + 1), (y i).order := by
        rw [Fin.sum_univ_succAbove (fun i ↦ (y i).order) j₀]
        exact le_add_self
      have hsum_mono :
          n * dg + (∑ j : Fin n, ((n - 1 - j.val) * dq + j.val * max dp dq)) + (n - 1) ≤
          (n + 1) * dg +
            (∑ j : Fin (n + 1), ((n + 1 - 1 - j.val) * dq + j.val * max dp dq)) +
            (n + 1 - 1) := by
        have h1 : n * dg ≤ (n + 1) * dg := Nat.mul_le_mul_right dg (Nat.le_succ n)
        have h2 : ∑ j : Fin n, ((n - 1 - j.val) * dq + j.val * max dp dq) ≤
            ∑ j : Fin (n + 1), ((n + 1 - 1 - j.val) * dq + j.val * max dp dq) := by
          rw [Fin.sum_univ_castSucc]
          refine le_trans ?_ (Nat.le_add_right _ _)
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Fin.val_castSucc, Nat.add_sub_cancel]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right dq (by omega)) _
        omega
      exact hih.trans (add_le_add hy_le (by exact_mod_cast hsum_mono))

/-! ### Theorem 5 (`thm:diffeq1`) -/

/-- **Theorem 5 (`thm:diffeq1`, `arxiv.tex:208-214, 304-315`)**: Let
$S(x) = \sum_{i=1}^n c_i g_i(x) y_i(x)$ with $q_i y_i' = p_i y_i$ (equivalently
$y_i' - \frac{p_i}{q_i} y_i = 0$), where $c_i \in K$ ($\mathrm{char}(K) = 0$),
$g_i, p_i, q_i \in K[X]$ have degree at most $d$, and $q_i(0) \neq 0$. If $S \neq 0$, then
$$\mathrm{ord}(S) \le \sum_{i=1}^n \mathrm{ord}(y_i) + n^2 d + n - 1.$$ -/
theorem order_sum_linear_diffeq_one {K : Type*} [Field K] [CharZero K] {n d : ℕ}
    (c : Fin n → K) (g p q : Fin n → K[X]) (y : Fin n → K⟦X⟧)
    (hdg : ∀ i, (g i).natDegree ≤ d) (hdp : ∀ i, (p i).natDegree ≤ d)
    (hdq : ∀ i, (q i).natDegree ≤ d) (hq0 : ∀ i, (q i).eval 0 ≠ 0)
    (hode : ∀ i, (q i : K⟦X⟧) * PowerSeries.derivative (y i) = (p i : K⟦X⟧) * y i)
    (hS : (∑ i : Fin n, c i • ((g i : K⟦X⟧) * y i)) ≠ 0) :
    (∑ i : Fin n, c i • ((g i : K⟦X⟧) * y i)).order ≤
      (∑ i : Fin n, (y i).order) + ((n ^ 2 * d + n - 1 : ℕ) : ℕ∞) := by
  have h1 := order_sum_linear_diffeq_one_refined c g p q y hdg hdp hdq hq0 hode hS
  refine h1.trans ?_
  gcongr
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hS
  have hsum : ∑ j : Fin n, ((n - 1 - j.val) * d + j.val * max d d) = n * (n - 1) * d := by
    rw [max_self]
    calc ∑ j : Fin n, ((n - 1 - j.val) * d + j.val * d)
        = ∑ j : Fin n, ((n - 1) * d) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      _ = n * ((n - 1) * d) := by simp
      _ = n * (n - 1) * d := by ring
  have hle : n * d + (∑ j : Fin n, ((n - 1 - j.val) * d + j.val * max d d)) + (n - 1) ≤
      n ^ 2 * d + n - 1 := by
    rw [hsum]
    have hmul : n * d + n * (n - 1) * d = n ^ 2 * d := by
      have : 1 + (n - 1) = n := by omega
      calc n * d + n * (n - 1) * d = n * (1 + (n - 1)) * d := by ring
        _ = n * n * d := by rw [this]
        _ = n ^ 2 * d := by ring
    omega
  exact_mod_cast hle

/-! ### Theorem 1 (`thm:order_SSR`, Kayal–Saha 2012) -/

/-- **Theorem 1 (`thm:order_SSR`, `arxiv.tex:158-161`; Kayal–Saha 2012)**: Let
$c_i \in \mathbb{C}$, $f_i, g_i \in \mathbb{C}[X]$ of degree at most $d$ with $f_i(0) \neq 0$,
and let $y_i \in \mathbb{C}\llbracket X \rrbracket$ satisfy $y_i^2 = f_i$. If
$S(x) = \sum_{i=1}^n c_i g_i(x) y_i(x)$ is nonzero, then $\mathrm{ord}(S) \le d n^2 + n$. -/
theorem order_sum_sqrt_poly {n d : ℕ} (c : Fin n → ℂ) (f g : Fin n → ℂ[X]) (y : Fin n → ℂ⟦X⟧)
    (hdf : ∀ i, (f i).natDegree ≤ d) (hdg : ∀ i, (g i).natDegree ≤ d)
    (hf0 : ∀ i, (f i).eval 0 ≠ 0) (hy : ∀ i, y i ^ 2 = (f i : ℂ⟦X⟧))
    (hS : (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * y i)) ≠ 0) :
    (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * y i)).order ≤ ↑(d * n ^ 2 + n) := by
  have hode : ∀ i, ((Polynomial.C (2 : ℂ) * f i : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.derivative (y i) =
      ((f i).derivative : ℂ⟦X⟧) * y i := by
    intro i
    have hd := congrArg (PowerSeries.derivative (R := ℂ)) (hy i)
    rw [PowerSeries.derivative_coe, sq, Derivation.leibniz, smul_eq_mul] at hd
    have hmul := congrArg (y i * ·) hd
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    have hsq : y i * y i = (f i : ℂ⟦X⟧) := by simpa [sq] using hy i
    calc PowerSeries.C (2 : ℂ) * (f i : ℂ⟦X⟧) * PowerSeries.derivative (y i)
        = (2 : ℂ⟦X⟧) * (y i * y i) * PowerSeries.derivative (y i) := by
          rw [map_ofNat, hsq]
      _ = y i * (y i * PowerSeries.derivative (y i) + y i * PowerSeries.derivative (y i)) := by
          ring
      _ = y i * ((f i).derivative : ℂ⟦X⟧) := hmul
      _ = ((f i).derivative : ℂ⟦X⟧) * y i := mul_comm _ _
  have hy_ord : ∀ i, (y i).order = 0 := by
    intro i
    have h0 : PowerSeries.constantCoeff (y i) ≠ 0 := by
      intro hc0
      have hsq := congrArg PowerSeries.constantCoeff (hy i)
      rw [map_pow, hc0, zero_pow two_ne_zero] at hsq
      have hf0' : PowerSeries.constantCoeff (f i : ℂ⟦X⟧) = (f i).eval 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
          Polynomial.coeff_zero_eq_eval_zero]
      exact hf0 i (hf0'.symm.trans hsq.symm)
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by simpa using h0)
  have hbound := order_sum_linear_diffeq_one c g (fun i ↦ (f i).derivative)
    (fun i ↦ Polynomial.C (2 : ℂ) * f i) y hdg
    (fun i ↦ ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)).trans (hdf i))
    (fun i ↦ (Polynomial.natDegree_C_mul_le _ _).trans (hdf i))
    (fun i ↦ by simp [hf0 i]) hode hS
  simp only [hy_ord, Finset.sum_const_zero, zero_add] at hbound
  exact hbound.trans (by exact_mod_cast (show n ^ 2 * d + n - 1 ≤ d * n ^ 2 + n by
    rw [mul_comm (n ^ 2) d]; omega))

/-! ### Corollary 1 (`coro:exp_proot_etc`): Counterexamples & Sharp Repairs -/

/-- **Counterexample to literal Corollary 1(i) (`arxiv.tex:319-321`)**: For any $d \ge 1$ with
$n = 1$, $c_1 = 1$, $g_1(x) = x^d$, $f_1(x) = x^d$, we have $\deg g_1 = \deg f_1 = d$ and
$S(x) = x^d \exp(x^d) \neq 0$, yet $\mathrm{ord}(S) = d > d - 1 = 1^2 (d - 1) + 1 - 1$. -/
theorem counterexample_coro_exp_literal (d : ℕ) (hd : 1 ≤ d) :
    let c : Fin 1 → ℂ := fun _ ↦ 1
    let g : Fin 1 → ℂ[X] := fun _ ↦ Polynomial.X ^ d
    let f : Fin 1 → ℂ[X] := fun _ ↦ Polynomial.X ^ d
    let S : ℂ⟦X⟧ := ∑ i : Fin 1, c i • ((g i : ℂ⟦X⟧) * expPoly (f i))
    (∀ i, (g i).natDegree ≤ d) ∧ (∀ i, (f i).natDegree ≤ d) ∧
      S ≠ 0 ∧ ((1 ^ 2 * (d - 1) + 1 - 1 : ℕ) : ℕ∞) < S.order := by
  intro c g f S
  have hS_eq : S = (PowerSeries.X : ℂ⟦X⟧) ^ d * expPoly (Polynomial.X ^ d) := by
    simp [S, c, g, f]
  have hS_ord : S.order = d := by
    rw [hS_eq, order_mul_field, order_expPoly, add_zero]
    induction d with
    | zero => omega
    | succ k _ =>
      have hXpow : ∀ m : ℕ, ((PowerSeries.X : ℂ⟦X⟧) ^ m).order = m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, order_mul_field, ih, PowerSeries.order_X]; norm_cast
      exact hXpow (k + 1)
  have hS_ne : S ≠ 0 := by
    intro h0
    rw [h0, PowerSeries.order_zero] at hS_ord
    exact absurd hS_ord.symm (by simp)
  refine ⟨fun _ ↦ by simp [g], fun _ ↦ by simp [f], hS_ne, ?_⟩
  rw [hS_ord]
  norm_cast
  simp only [one_pow, one_mul]
  omega

/-- **Counterexample to literal Corollary 1(ii) (`arxiv.tex:319-322`)**: At $n = 1, d = 1$,
$c_1 = 1$, $g_1(x) = x$, $f_1(x) = x$, $\varphi = \sin$, we have $\deg g_1 = \deg f_1 = 1$ and
$S(x) = x \sin(x) \neq 0$, yet
$\mathrm{ord}(S) = 2 > 1 = 4 \cdot 1^2 (1 - 1) + 2 \cdot 1 - 1$. -/
theorem counterexample_coro_sincos_literal :
    let c : Fin 1 → ℂ := fun _ ↦ 1
    let g : Fin 1 → ℂ[X] := fun _ ↦ Polynomial.X
    let f : Fin 1 → ℂ[X] := fun _ ↦ Polynomial.X
    let S : ℂ⟦X⟧ := ∑ i : Fin 1, c i • ((g i : ℂ⟦X⟧) * trigHypPoly .sin (f i))
    (∀ i, (g i).natDegree ≤ 1) ∧ (∀ i, (f i).natDegree ≤ 1) ∧
      S ≠ 0 ∧ ((4 * 1 ^ 2 * (1 - 1) + 2 * 1 - 1 : ℕ) : ℕ∞) < S.order := by
  intro c g f S
  have hS_eq : S = PowerSeries.X * sinPoly Polynomial.X := by simp [S, c, g, f]
  have hsin_c0 : PowerSeries.coeff 0 (sinPoly Polynomial.X) = 0 := by
    rw [sinPoly_eq_linear_comb, expPoly_C_mul_X Complex.I, expPoly_C_mul_X (-Complex.I)]
    simp only [map_add, map_smul, PowerSeries.coeff_rescale, pow_zero, one_mul, smul_eq_mul]
    ring
  have hsin_c1 : PowerSeries.coeff 1 (sinPoly Polynomial.X) = 1 := by
    rw [sinPoly_eq_linear_comb, expPoly_C_mul_X Complex.I, expPoly_C_mul_X (-Complex.I)]
    simp only [map_add, map_smul, PowerSeries.coeff_rescale, pow_one, PowerSeries.coeff_exp,
      Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one, smul_eq_mul]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]
    ring
  have hS_c0 : PowerSeries.coeff 0 S = 0 := by rw [hS_eq]; simp
  have hS_c1 : PowerSeries.coeff 1 S = 0 := by
    rw [hS_eq, PowerSeries.coeff_succ_X_mul, hsin_c0]
  have hS_c2 : PowerSeries.coeff 2 S = 1 := by
    rw [hS_eq, PowerSeries.coeff_succ_X_mul, hsin_c1]
  have hS_ord : S.order = ((2 : ℕ) : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨by rw [hS_c2]; exact one_ne_zero, fun i hi ↦ ?_⟩
    interval_cases i
    · exact hS_c0
    · exact hS_c1
  have hS_ne : S ≠ 0 := by
    intro h0; rw [h0, map_zero] at hS_c2; exact zero_ne_one hS_c2
  refine ⟨fun _ ↦ by simp [g], fun _ ↦ by simp [f], hS_ne, ?_⟩
  rw [hS_ord]
  norm_cast

/-- **Sharp repair A of Corollary 1(i) (`coro:exp_proot_etc`, `it:exp`)**: When
$\deg g_i \le d - 1$ and $\deg f_i \le d$, the paper's exact bound
$\mathrm{ord}(S) \le n^2(d - 1) + n - 1$ holds. -/
theorem order_sum_exp_poly_of_deg_lt {n d : ℕ} (c : Fin n → ℂ) (g f : Fin n → ℂ[X])
    (hdg : ∀ i, (g i).natDegree ≤ d - 1) (hdf : ∀ i, (f i).natDegree ≤ d)
    (hS : (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * expPoly (f i))) ≠ 0) :
    (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * expPoly (f i))).order ≤
      ((n ^ 2 * (d - 1) + n - 1 : ℕ) : ℕ∞) := by
  have hbound := order_sum_linear_diffeq_one c g (fun i ↦ (f i).derivative) (fun _ ↦ 1)
    (fun i ↦ expPoly (f i)) hdg
    (fun i ↦ (Polynomial.natDegree_derivative_le (f i)).trans
      (Nat.sub_le_sub_right (hdf i) 1))
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun i ↦ by simpa using derivative_expPoly (f i)) hS
  simpa [order_expPoly] using hbound

/-- **Sharp repair B of Corollary 1(i) (`coro:exp_proot_etc`, `it:exp`)**: Under the paper's
original hypotheses $\deg g_i \le d$ and $\deg f_i \le d$,
$\mathrm{ord}(S) \le n d + \binom{n}{2}(d - 1) + n - 1 \le n^2 d + n - 1$. -/
theorem order_sum_exp_poly {n d : ℕ} (c : Fin n → ℂ) (g f : Fin n → ℂ[X])
    (hdg : ∀ i, (g i).natDegree ≤ d) (hdf : ∀ i, (f i).natDegree ≤ d)
    (hS : (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * expPoly (f i))) ≠ 0) :
    (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * expPoly (f i))).order ≤
      ((n * d + n.choose 2 * (d - 1) + (n - 1) : ℕ) : ℕ∞) := by
  have hdp : ∀ i, (f i).derivative.natDegree ≤ d - 1 := fun i ↦
    (Polynomial.natDegree_derivative_le (f i)).trans (Nat.sub_le_sub_right (hdf i) 1)
  have hbound := order_sum_linear_diffeq_one_refined (dg := d) (dp := d - 1) (dq := 0)
    c g (fun i ↦ (f i).derivative) (fun _ ↦ 1) (fun i ↦ expPoly (f i))
    hdg hdp (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun i ↦ by simpa using derivative_expPoly (f i)) hS
  have hsum : ∑ j : Fin n, ((n - 1 - j.val) * 0 + j.val * max (d - 1) 0) =
      n.choose 2 * (d - 1) := by
    simp only [mul_zero, zero_add, Nat.max_zero, ← Finset.sum_mul]
    congr 1
    clear hbound hdp hdg hdf hS c g f
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hsum] at hbound
  simpa [order_expPoly] using hbound

/-- Helper rewriting a sum of `trigHypPoly` terms as a sum of `2 * n` `expPoly` terms. -/
private lemma sum_trigHypPoly_eq_sum_expPoly {n : ℕ} (c : Fin n → ℂ) (g f : Fin n → ℂ[X])
    (φ : Fin n → TrigHypKind) :
    ∃ (c' : Fin (2 * n) → ℂ) (g' f' : Fin (2 * n) → ℂ[X]),
      (∀ j, (g' j).natDegree ≤ Finset.univ.sup (fun i ↦ (g i).natDegree)) ∧
      (∀ j, (f' j).natDegree ≤ Finset.univ.sup (fun i ↦ (f i).natDegree)) ∧
      (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * trigHypPoly (φ i) (f i))) =
        ∑ j : Fin (2 * n), c' j • ((g' j : ℂ⟦X⟧) * expPoly (f' j)) := by
  let coeff1 : TrigHypKind → ℂ
    | .cosh => 1 / 2
    | .sinh => 1 / 2
    | .cos => 1 / 2
    | .sin => 1 / (2 * Complex.I)
  let coeff2 : TrigHypKind → ℂ
    | .cosh => 1 / 2
    | .sinh => -(1 / 2)
    | .cos => 1 / 2
    | .sin => -(1 / (2 * Complex.I))
  let scale1 : TrigHypKind → ℂ
    | .cosh => 1
    | .sinh => 1
    | .cos => Complex.I
    | .sin => Complex.I
  let scale2 : TrigHypKind → ℂ
    | .cosh => -1
    | .sinh => -1
    | .cos => -Complex.I
    | .sin => -Complex.I
  have hdecomp : ∀ (k : TrigHypKind) (p : ℂ[X]),
      trigHypPoly k p =
        coeff1 k • expPoly (Polynomial.C (scale1 k) * p) +
        coeff2 k • expPoly (Polynomial.C (scale2 k) * p) := by
    intro k p
    cases k <;> simp [coshPoly_eq_linear_comb, sinhPoly_eq_linear_comb,
      cosPoly_eq_linear_comb, sinPoly_eq_linear_comb, coeff1, coeff2, scale1, scale2]
  let idx : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finCongr (two_mul n)).trans finSumFinEquiv.symm
  let c' : Fin (2 * n) → ℂ := fun j ↦
    match idx j with
    | Sum.inl i => c i * coeff1 (φ i)
    | Sum.inr i => c i * coeff2 (φ i)
  let g' : Fin (2 * n) → ℂ[X] := fun j ↦
    match idx j with
    | Sum.inl i => g i
    | Sum.inr i => g i
  let f' : Fin (2 * n) → ℂ[X] := fun j ↦
    match idx j with
    | Sum.inl i => Polynomial.C (scale1 (φ i)) * f i
    | Sum.inr i => Polynomial.C (scale2 (φ i)) * f i
  refine ⟨c', g', f', ?_, ?_, ?_⟩
  · intro j
    cases h : idx j with
    | inl i =>
      simp only [g', h]
      exact Finset.le_sup (f := fun i ↦ (g i).natDegree) (Finset.mem_univ i)
    | inr i =>
      simp only [g', h]
      exact Finset.le_sup (f := fun i ↦ (g i).natDegree) (Finset.mem_univ i)
  · intro j
    cases h : idx j with
    | inl i =>
      simp only [f', h]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Finset.le_sup (f := fun i ↦ (f i).natDegree) (Finset.mem_univ i))
    | inr i =>
      simp only [f', h]
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Finset.le_sup (f := fun i ↦ (f i).natDegree) (Finset.mem_univ i))
  · rw [← Equiv.sum_comp idx.symm]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c', g', f', Equiv.apply_symm_apply, hdecomp (φ i) (f i), mul_add, smul_add,
      mul_smul_comm, smul_smul]

/-- **Sharp repair A of Corollary 1(ii) (`coro:exp_proot_etc`, `it:sincos`)**: When
$\deg g_i \le d - 1$ and $\deg f_i \le d$, the paper's exact bound
$\mathrm{ord}(S) \le 4 n^2 (d - 1) + 2 n - 1$ holds. -/
theorem order_sum_trig_hyp_poly_of_deg_lt {n d : ℕ} (c : Fin n → ℂ) (g f : Fin n → ℂ[X])
    (φ : Fin n → TrigHypKind)
    (hdg : ∀ i, (g i).natDegree ≤ d - 1) (hdf : ∀ i, (f i).natDegree ≤ d)
    (hS : (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * trigHypPoly (φ i) (f i))) ≠ 0) :
    (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * trigHypPoly (φ i) (f i))).order ≤
      ((4 * n ^ 2 * (d - 1) + 2 * n - 1 : ℕ) : ℕ∞) := by
  obtain ⟨c', g', f', hg', hf', heq⟩ := sum_trigHypPoly_eq_sum_expPoly c g f φ
  rw [heq] at hS ⊢
  have hg_le : ∀ j, (g' j).natDegree ≤ d - 1 := fun j ↦
    (hg' j).trans (Finset.sup_le fun i _ ↦ hdg i)
  have hf_le : ∀ j, (f' j).natDegree ≤ d := fun j ↦
    (hf' j).trans (Finset.sup_le fun i _ ↦ hdf i)
  have hbound := order_sum_exp_poly_of_deg_lt c' g' f' hg_le hf_le hS
  have heq_nat : (2 * n) ^ 2 * (d - 1) + 2 * n - 1 = 4 * n ^ 2 * (d - 1) + 2 * n - 1 := by
    congr 1; ring
  rwa [heq_nat] at hbound

/-- **Sharp repair B of Corollary 1(ii) (`coro:exp_proot_etc`, `it:sincos`)**: Under the paper's
original hypotheses $\deg g_i \le d$ and $\deg f_i \le d$,
$\mathrm{ord}(S) \le 2 n d + \binom{2n}{2}(d - 1) + 2 n - 1 \le 4 n^2 d + 2 n - 1$. -/
theorem order_sum_trig_hyp_poly {n d : ℕ} (c : Fin n → ℂ) (g f : Fin n → ℂ[X])
    (φ : Fin n → TrigHypKind)
    (hdg : ∀ i, (g i).natDegree ≤ d) (hdf : ∀ i, (f i).natDegree ≤ d)
    (hS : (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * trigHypPoly (φ i) (f i))) ≠ 0) :
    (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * trigHypPoly (φ i) (f i))).order ≤
      ↑(2 * n * d + (2 * n).choose 2 * (d - 1) + (2 * n - 1)) := by
  obtain ⟨c', g', f', hg', hf', heq⟩ := sum_trigHypPoly_eq_sum_expPoly c g f φ
  rw [heq] at hS ⊢
  have hg_le : ∀ j, (g' j).natDegree ≤ d := fun j ↦
    (hg' j).trans (Finset.sup_le fun i _ ↦ hdg i)
  have hf_le : ∀ j, (f' j).natDegree ≤ d := fun j ↦
    (hf' j).trans (Finset.sup_le fun i _ ↦ hdf i)
  exact order_sum_exp_poly c' g' f' hg_le hf_le hS

/-- **Corollary 1(iii) (`coro:exp_proot_etc`, `it:rationalrealpower`, `arxiv.tex:323-324`)**:
If $S(x) = \sum_{i=1}^n c_i g_i(x) (p_i(x)/q_i(x))^{\alpha_i} \neq 0$ with
$g_i, p_i, q_i \in \mathbb{C}[X]$ of degree at most $d$, $\alpha_i \in \mathbb{R}$, and
$p_i(0), q_i(0) \neq 0$, then $\mathrm{ord}(S) \le 2 n^2 d + n - 1$. -/
theorem order_sum_rational_real_pow {n d : ℕ} (c : Fin n → ℂ) (g p q : Fin n → ℂ[X])
    (α : Fin n → ℝ)
    (hdg : ∀ i, (g i).natDegree ≤ d) (hdp : ∀ i, (p i).natDegree ≤ d)
    (hdq : ∀ i, (q i).natDegree ≤ d) (hp0 : ∀ i, (p i).eval 0 ≠ 0)
    (hq0 : ∀ i, (q i).eval 0 ≠ 0)
    (hS : (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * rationalRealPow (p i) (q i) (α i))) ≠ 0) :
    (∑ i : Fin n, c i • ((g i : ℂ⟦X⟧) * rationalRealPow (p i) (q i) (α i))).order ≤
      ((2 * n ^ 2 * d + n - 1 : ℕ) : ℕ∞) := by
  have hbound := order_sum_linear_diffeq_one (d := 2 * d) c g
    (fun i ↦ Polynomial.C (α i : ℂ) * ((p i).derivative * q i - p i * (q i).derivative))
    (fun i ↦ p i * q i)
    (fun i ↦ rationalRealPow (p i) (q i) (α i))
    (fun i ↦ (hdg i).trans (by omega))
    (fun i ↦ by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by
          have := ((Polynomial.natDegree_derivative_le (p i)).trans (Nat.sub_le _ 1)).trans (hdp i)
          have := hdq i
          omega)
      · exact (Polynomial.natDegree_mul_le).trans (by
          have := ((Polynomial.natDegree_derivative_le (q i)).trans (Nat.sub_le _ 1)).trans (hdq i)
          have := hdp i
          omega))
    (fun i ↦ (Polynomial.natDegree_mul_le).trans (by have := hdp i; have := hdq i; omega))
    (fun i ↦ by simp [hp0 i, hq0 i])
    (fun i ↦ derivative_rationalRealPow (hp0 i) (hq0 i) (α i))
    hS
  have hord0 : ∀ i, (rationalRealPow (p i) (q i) (α i)).order = 0 := fun i ↦
    order_rationalRealPow (hp0 i) (hq0 i) (α i)
  simp only [hord0, Finset.sum_const_zero, zero_add] at hbound
  have heq_nat : n ^ 2 * (2 * d) + n - 1 = 2 * n ^ 2 * d + n - 1 := by
    congr 1; ring
  rwa [heq_nat] at hbound

end Papers.arxiv_2304_13605
