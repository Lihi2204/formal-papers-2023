module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer L. Gordon, Manav Kant, Eric Ma,
   Leonard J. Schulman, Andrei Staicu, "Identifiability of Product of Experts Models",
   arXiv:2310.09397 (v1), https://arxiv.org/abs/2310.09397. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2310_09397.GeneralRecurrence

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Atomic Polynomials, Möbius Degree Formula, and Atomic Roots

Formalizes Section 3.5 of the paper under standard Lean axioms:

* `atomicPoly`: the atomic polynomials $h_n(\mathbf{y}) \in \mathbb{R}[X]$ defined recursively so
  that $s_n = \prod_{d \mid n} h_d$ (`lineS_eq_prod_atomicPoly`, `hprods`).
* `atomicPoly_ne_zero`, `atomicPoly_splits`, `atomicPoly_leadingCoeff_pos`,
  `atomicPoly_roots_simple_neg`, and `atomicPoly_coprime`: each $h_n$ ($n \ge 1$, $\gamma > 0$)
  splits over $\mathbb{R}$ with positive leading coefficient, simple strictly negative roots, and
  pairwise coprimality $\gcd(h_n, h_m) = 1$ for $n \ne m$.
* `sum_divisors_atomicPoly_natDegree`, `atomicPoly_natDegree_one`, `atomicPoly_natDegree_two`,
  `atomicPoly_natDegree_eq_totient_div_two`, `atomicPoly_natDegree_formula`, and
  `atomicPoly_natDegree_pos`: degree formula $\deg h_n = \varphi(n) / 2$ via Möbius inversion.
* `atomicRoot`, `atomicRoot_neg`, `atomicRoot_eval_atomicPoly`, `atomicRoot_eval_lineS_iff`,
  `atomicRoot_rootMultiplicity_lineS`, `atomicRoot_derivative_lineS_ne_zero`, and
  `fig_gcd_degree_check`: atomic roots of $h_n$ ($n \ge 3$) and divisibility characterization
  $s_m(\beta) = 0 \iff n \mid m$.
-/

noncomputable section

public section

namespace Papers.arxiv_2310_09397

open Polynomial

/-! ### Atomic polynomials `atomicPoly` and factorization of `lineS` -/

/-- Atomic polynomial $h_n(\mathbf{y}) \in \mathbb{R}[X]$ obtained by dividing $s_n(\mathbf{y})$
by $\prod_{d \mid n,\, d < n} h_d(\mathbf{y})$ for $n \ge 2$, with $h_0 = 0$ and $h_1 = 1$. -/
def atomicPoly (γ : ℝ) (n : ℕ) : ℝ[X] :=
  if n = 0 then 0
  else if n = 1 then 1
  else lineS γ n / ∏ d ∈ n.properDivisors.attach, atomicPoly γ d.1
termination_by n
decreasing_by
  exact (Nat.mem_properDivisors.mp d.2).2

/-- Base case $h_0 = 0$. -/
@[simp] theorem atomicPoly_zero (γ : ℝ) : atomicPoly γ 0 = 0 := by
  rw [atomicPoly]; simp

/-- Base case $h_1 = 1$. -/
@[simp] theorem atomicPoly_one (γ : ℝ) : atomicPoly γ 1 = 1 := by
  rw [atomicPoly]; simp

/-- Recursive quotient identity for `atomicPoly` when $n \ge 2$. -/
theorem atomicPoly_of_two_le (γ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    atomicPoly γ n = lineS γ n / ∏ d ∈ n.properDivisors, atomicPoly γ d := by
  rw [atomicPoly, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    Finset.prod_attach n.properDivisors (atomicPoly γ)]

/-- Explicit value $h_2 = \gamma$. -/
@[simp] theorem atomicPoly_two (γ : ℝ) : atomicPoly γ 2 = C γ := by
  rw [atomicPoly_of_two_le γ (by omega)]
  have h2 : (2 : ℕ).properDivisors = {1} := by decide
  rw [h2, Finset.prod_singleton, atomicPoly_one, EuclideanDomain.div_one]
  simp [lineS_succ_succ]

private lemma isCoprime_of_splits_of_eval_ne_zero {p q : ℝ[X]} (hp0 : p ≠ 0)
    (hp_splits : p.Splits) (hne : ∀ x : ℝ, p.eval x = 0 → q.eval x ≠ 0) :
    IsCoprime p q := by
  have hmem : ∀ a ∈ p.roots, IsCoprime (X - C a) q := fun a ha ↦
    ((Polynomial.irreducible_X_sub_C a).isCoprime_or_dvd q).resolve_right fun hdvd ↦
      hne a ((Polynomial.mem_roots hp0).mp ha) (Polynomial.dvd_iff_isRoot.mp hdvd)
  have hprod_aux : ∀ s : Multiset ℝ, (∀ a ∈ s, IsCoprime (X - C a) q) →
      IsCoprime (s.map fun a ↦ X - C a).prod q := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp [isCoprime_one_left]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (hs a (Multiset.mem_cons_self a s)).mul_left
        (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
  rw [hp_splits.eq_prod_roots]
  have hunit : IsCoprime (C p.leadingCoeff) q :=
    ⟨C (p.leadingCoeff⁻¹), 0, by
      rw [← C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), C_1, zero_mul,
        add_zero]⟩
  exact hunit.mul_left (hprod_aux p.roots hmem)

private lemma not_eval_eq_zero_of_isCoprime {p q : ℝ[X]} (h : IsCoprime p q) (x : ℝ)
    (hp : p.eval x = 0) : q.eval x ≠ 0 := by
  intro hq
  rcases h with ⟨u, v, huv⟩
  have h1 := congrArg (Polynomial.eval x) huv
  simp only [eval_add, eval_mul, eval_one, hp, hq, mul_zero, add_zero] at h1
  exact zero_ne_one h1

private lemma atomicPoly_spec {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (hn : 1 ≤ n) :
    lineS γ n = ∏ d ∈ n.divisors, atomicPoly γ d ∧
    atomicPoly γ n ≠ 0 ∧
    (atomicPoly γ n).Splits ∧
    0 < (atomicPoly γ n).leadingCoeff ∧
    (∀ x : ℝ, (atomicPoly γ n).eval x = 0 →
      x < 0 ∧ (atomicPoly γ n).rootMultiplicity x = 1) ∧
    (∀ m : ℕ, 1 ≤ m → m < n → IsCoprime (atomicPoly γ n) (atomicPoly γ m)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨by simp, by simp, ?_, by simp, ?_, fun m hm hmlt ↦ by omega⟩
      · rw [atomicPoly_one, ← C_1]; exact Polynomial.Splits.C 1
      · intro x hx; simp at hx
    · set D : ℝ[X] := ∏ d ∈ n.properDivisors, atomicPoly γ d
      have hd_ge : ∀ d ∈ n.properDivisors, 1 ≤ d := fun d hd ↦
        Nat.pos_of_ne_zero fun h0 ↦ by
          have := (Nat.mem_properDivisors.mp hd).1
          rw [h0, zero_dvd_iff] at this
          omega
      have hd_lt : ∀ d ∈ n.properDivisors, d < n := fun d hd ↦
        (Nat.mem_properDivisors.mp hd).2
      have hD_ne : D ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun d hd ↦ (ih d (hd_lt d hd) (hd_ge d hd)).2.1
      have hD_lc : 0 < D.leadingCoeff := by
        rw [Polynomial.leadingCoeff_prod]
        exact Finset.prod_pos fun d hd ↦ (ih d (hd_lt d hd) (hd_ge d hd)).2.2.2.1
      have hD_pair : (n.properDivisors : Set ℕ).Pairwise
          (fun a b ↦ IsCoprime (atomicPoly γ a) (atomicPoly γ b)) := by
        intro a ha b hb hab
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · exact ((ih b (hd_lt b hb) (hd_ge b hb)).2.2.2.2.2 a (hd_ge a ha) hlt).symm
        · exact (ih a (hd_lt a ha) (hd_ge a ha)).2.2.2.2.2 b (hd_ge b hb) hlt
      have hD_dvd : D ∣ lineS γ n := by
        refine Finset.prod_dvd_of_coprime hD_pair fun d hd ↦ ?_
        have hd_dvd_sd : atomicPoly γ d ∣ lineS γ d := by
          rw [(ih d (hd_lt d hd) (hd_ge d hd)).1]
          exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by
            have := hd_ge d hd; omega⟩)
        have hsd_dvd_sn : lineS γ d ∣ lineS γ n := by
          have hgcd : Nat.gcd d n = d := Nat.gcd_eq_left (Nat.mem_properDivisors.mp hd).1
          have ht := (T422_dvd_iff (ne_of_gt hγ) d n (lineS γ d)).mpr
          rw [hgcd] at ht
          exact (ht dvd_rfl).2
        exact hd_dvd_sd.trans hsd_dvd_sn
      have hmul : lineS γ n = atomicPoly γ n * D := by
        rw [atomicPoly_of_two_le γ (by omega), mul_comm]
        exact (EuclideanDomain.mul_div_cancel' hD_ne hD_dvd).symm
      have hprod : lineS γ n = ∏ d ∈ n.divisors, atomicPoly γ d := by
        rw [← Nat.insert_self_properDivisors (by omega : n ≠ 0),
          Finset.prod_insert (by simp)]
        exact hmul
      have hne0 : atomicPoly γ n ≠ 0 := by
        intro h0
        apply lineS_ne_zero hγ (by omega : 1 ≤ n)
        rw [hmul, h0, zero_mul]
      have hsplits : (atomicPoly γ n).Splits := by
        rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · rw [atomicPoly_two]; exact Polynomial.Splits.C γ
        · exact (lineS_splits hγ n hn3).of_dvd (lineS_ne_zero hγ (by omega)) ⟨D, hmul⟩
      have hlc : 0 < (atomicPoly γ n).leadingCoeff := by
        have hlc_sn := lsn_leadingCoeff_pos hγ (by omega : 1 ≤ n)
        rw [hmul, Polynomial.leadingCoeff_mul] at hlc_sn
        exact pos_of_mul_pos_left hlc_sn (le_of_lt hD_lc)
      have hroots : ∀ x : ℝ, (atomicPoly γ n).eval x = 0 →
          x < 0 ∧ (atomicPoly γ n).rootMultiplicity x = 1 ∧ D.eval x ≠ 0 := by
        intro x hx
        rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
        · rw [atomicPoly_two, eval_C] at hx
          exact absurd hx (ne_of_gt hγ)
        · have hx_sn : (lineS γ n).eval x = 0 := by rw [hmul, eval_mul, hx, zero_mul]
          have hx_mem : x ∈ (lineS γ n).roots :=
            (Polynomial.mem_roots (lineS_ne_zero hγ (by omega))).mpr hx_sn
          rw [lineS_roots hγ n hn3, Multiset.mem_coe, List.mem_ofFn] at hx_mem
          rcases hx_mem with ⟨i, rfl⟩
          have hmult_sn : (lineS γ n).rootMultiplicity (lineRoot hγ n hn3 i) = 1 :=
            lineRoot_rootMultiplicity hγ n hn3 i
          rw [hmul, Polynomial.rootMultiplicity_mul (mul_ne_zero hne0 hD_ne)] at hmult_sn
          have hpos_mult : 1 ≤ (atomicPoly γ n).rootMultiplicity (lineRoot hγ n hn3 i) :=
            Polynomial.rootMultiplicity_pos hne0 |>.mpr hx
          have hmult_h : (atomicPoly γ n).rootMultiplicity (lineRoot hγ n hn3 i) = 1 := by
            omega
          have hmult_D : D.rootMultiplicity (lineRoot hγ n hn3 i) = 0 := by omega
          refine ⟨lineRoot_neg hγ n hn3 i, hmult_h, ?_⟩
          intro hDx
          have := (Polynomial.rootMultiplicity_pos hD_ne).mpr hDx
          omega
      refine ⟨hprod, hne0, hsplits, hlc, fun x hx ↦ ⟨(hroots x hx).1, (hroots x hx).2.1⟩, ?_⟩
      intro m hm hmn
      refine isCoprime_of_splits_of_eval_ne_zero hne0 hsplits fun x hx hmx ↦ ?_
      by_cases hmd : m ∣ n
      · have hm_mem : m ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hmd, hmn⟩
        have hm_dvd_D : atomicPoly γ m ∣ D := Finset.dvd_prod_of_mem _ hm_mem
        rcases hm_dvd_D with ⟨q, hq⟩
        have hDx : D.eval x = 0 := by rw [hq, eval_mul, hmx, zero_mul]
        exact (hroots x hx).2.2 hDx
      · set g := Nat.gcd n m
        have hg_le : g ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n m)
        have hg_lt : g < m := lt_of_le_of_ne hg_le fun heq ↦
          hmd (by rw [← heq]; exact Nat.gcd_dvd_left n m)
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right n (by omega)
        have hdvd_sn : X - C x ∣ lineS γ n := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hmul, eval_mul, hx, zero_mul]
        have hm_dvd_sm : atomicPoly γ m ∣ lineS γ m := by
          rw [(ih m hmn hm).1]
          exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
        have hdvd_sm : X - C x ∣ lineS γ m := by
          rcases hm_dvd_sm with ⟨q, hq⟩
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hq, eval_mul, hmx, zero_mul]
        have hdvd_sg : X - C x ∣ lineS γ g :=
          (T422_dvd_iff (ne_of_gt hγ) n m (X - C x)).mp ⟨hdvd_sn, hdvd_sm⟩
        have hx_sg : (lineS γ g).eval x = 0 := Polynomial.dvd_iff_isRoot.mp hdvd_sg
        rw [(ih g (by omega) hg_pos).1, eval_prod, Finset.prod_eq_zero_iff] at hx_sg
        rcases hx_sg with ⟨d, hd_mem, hdx⟩
        have hd_dvd : d ∣ g := (Nat.mem_divisors.mp hd_mem).1
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, zero_dvd_iff] at hd_dvd; omega
        have hd_lt_m : d < m := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd_dvd) hg_lt
        have hcop_md := (ih m hmn hm).2.2.2.2.2 d hd_pos hd_lt_m
        exact not_eval_eq_zero_of_isCoprime hcop_md x hmx hdx

/-- Lemma `hprods`: for $\gamma > 0$ and $n \ge 1$, $s_n(\mathbf{y}) = \prod_{d \mid n}
h_d(\mathbf{y})$. -/
theorem lineS_eq_prod_atomicPoly {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    lineS γ n = ∏ d ∈ n.divisors, atomicPoly γ d :=
  (atomicPoly_spec hγ n hn).1

/-- For $\gamma > 0$ and $n \ge 1$, the atomic polynomial $h_n$ is nonzero. -/
theorem atomicPoly_ne_zero {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) : atomicPoly γ n ≠ 0 :=
  (atomicPoly_spec hγ n hn).2.1

/-- For $\gamma > 0$ and $n \ge 1$, the atomic polynomial $h_n$ splits over $\mathbb{R}$. -/
theorem atomicPoly_splits {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) : (atomicPoly γ n).Splits :=
  (atomicPoly_spec hγ n hn).2.2.1

/-- For $\gamma > 0$ and $n \ge 1$, the leading coefficient of $h_n$ is strictly positive. -/
theorem atomicPoly_leadingCoeff_pos {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    0 < (atomicPoly γ n).leadingCoeff :=
  (atomicPoly_spec hγ n hn).2.2.2.1

/-- For $\gamma > 0$ and $n \ge 1$, every real root of $h_n$ is strictly negative and simple
(`rootMultiplicity = 1`). -/
theorem atomicPoly_roots_simple_neg {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ x : ℝ, (atomicPoly γ n).eval x = 0 →
      x < 0 ∧ (atomicPoly γ n).rootMultiplicity x = 1 :=
  (atomicPoly_spec hγ n hn).2.2.2.2.1

/-- For $\gamma > 0$ and distinct $n, m \ge 1$, $h_n$ and $h_m$ are coprime in $\mathbb{R}[X]$. -/
theorem atomicPoly_coprime {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : n ≠ m) : IsCoprime (atomicPoly γ n) (atomicPoly γ m) := by
  rcases lt_or_gt_of_ne hnm with hlt | hlt
  · exact ((atomicPoly_spec hγ m hm).2.2.2.2.2 n hn hlt).symm
  · exact (atomicPoly_spec hγ n hn).2.2.2.2.2 m hm hlt

/-- For $\gamma > 0$ and $1 \le d$ dividing $n$, $h_d \mid s_n$ in $\mathbb{R}[X]$. -/
theorem atomicPoly_dvd_lineS {γ : ℝ} (hγ : 0 < γ) {d n : ℕ} (hn : 1 ≤ n) (hdn : d ∣ n) :
    atomicPoly γ d ∣ lineS γ n := by
  rw [lineS_eq_prod_atomicPoly hγ hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hdn, by omega⟩)

/-! ### Degree formula via Möbius inversion and Euler totient -/

/-- Sum of degrees over divisors: $\sum_{d \mid n} \deg h_d = \lfloor (n - 1) / 2 \rfloor$. -/
theorem sum_divisors_atomicPoly_natDegree {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (atomicPoly γ d).natDegree = (n - 1) / 2 := by
  have hprod := lineS_eq_prod_atomicPoly hγ hn
  have hdeg := lsn_natDegree hγ hn
  rw [hprod, Polynomial.natDegree_prod _ _ fun d hd ↦
    atomicPoly_ne_zero hγ (Nat.pos_of_ne_zero fun h0 ↦ by
      have hdv := (Nat.mem_divisors.mp hd).1
      rw [h0, zero_dvd_iff] at hdv; omega)] at hdeg
  exact hdeg

/-- Degree of $h_1$: $\deg h_1 = 0$. -/
theorem atomicPoly_natDegree_one (γ : ℝ) : (atomicPoly γ 1).natDegree = 0 := by
  rw [atomicPoly_one, natDegree_one]

/-- Degree of $h_2$: $\deg h_2 = 0$. -/
theorem atomicPoly_natDegree_two (γ : ℝ) : (atomicPoly γ 2).natDegree = 0 := by
  rw [atomicPoly_two, natDegree_C]

private def totHalf (d : ℕ) : ℕ := if d ≤ 2 then 0 else d.totient / 2

private lemma sum_divisors_totHalf {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, totHalf d = (n - 1) / 2 := by
  have hterm : ∀ d ∈ n.divisors,
      2 * totHalf d + (if d ≤ 2 then 1 else 0) = d.totient := by
    intro d hd
    have hd0 : d ≠ 0 := fun h0 ↦ by
      have hdv := (Nat.mem_divisors.mp hd).1
      rw [h0, zero_dvd_iff] at hdv; omega
    dsimp [totHalf]
    rcases eq_or_lt_of_le (by omega : 1 ≤ d) with rfl | hd1
    · simp
    · rcases eq_or_lt_of_le (by omega : 2 ≤ d) with rfl | hd2
      · simp
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
        rcases Nat.totient_even hd2 with ⟨k, hk⟩
        rw [hk]; omega
  have hsum : 2 * (∑ d ∈ n.divisors, totHalf d) +
      ∑ d ∈ n.divisors, (if d ≤ 2 then 1 else 0) = n := by
    calc 2 * (∑ d ∈ n.divisors, totHalf d) + ∑ d ∈ n.divisors, (if d ≤ 2 then 1 else 0)
        = (∑ d ∈ n.divisors, 2 * totHalf d) + ∑ d ∈ n.divisors, (if d ≤ 2 then 1 else 0) := by
            rw [Finset.mul_sum]
      _ = ∑ d ∈ n.divisors, (2 * totHalf d + (if d ≤ 2 then 1 else 0)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ d ∈ n.divisors, d.totient := Finset.sum_congr rfl hterm
      _ = n := Nat.sum_totient n
  have hcard : ∑ d ∈ n.divisors, (if d ≤ 2 then 1 else 0) = if 2 ∣ n then 2 else 1 := by
    rw [Finset.sum_boole, Nat.cast_id]
    by_cases h2 : 2 ∣ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      have hfilt : n.divisors.filter (· ≤ 2) = {1, 2} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdn, _⟩, hd2⟩
          have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hdn; omega
          omega
        · rintro (rfl | rfl)
          · exact ⟨⟨one_dvd n, by omega⟩, by omega⟩
          · exact ⟨⟨h2, by omega⟩, by omega⟩
      rw [hfilt, Finset.card_pair (by decide)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hfilt : n.divisors.filter (· ≤ 2) = {1} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdn, _⟩, hd2⟩
          have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_dvd_iff] at hdn; omega
          rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
          · rfl
          · exact absurd hdn h2
        · rintro rfl; exact ⟨⟨one_dvd n, by omega⟩, by omega⟩
      rw [hfilt, Finset.card_singleton]
  rw [hcard] at hsum
  by_cases h2 : 2 ∣ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hsum; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hsum; omega

private lemma atomicPoly_natDegree_eq_totHalf {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    (atomicPoly γ n).natDegree = totHalf n := by
  let f : ℕ → ℤ := fun d ↦ ((atomicPoly γ d).natDegree : ℤ)
  let g : ℕ → ℤ := fun d ↦ (totHalf d : ℤ)
  let F : ℕ → ℤ := fun d ↦ (((d - 1) / 2 : ℕ) : ℤ)
  have hf : ∀ m > 0, ∑ i ∈ m.divisors, f i = F m := fun m hm ↦ by
    dsimp [f, F]; exact_mod_cast sum_divisors_atomicPoly_natDegree hγ hm
  have hg : ∀ m > 0, ∑ i ∈ m.divisors, g i = F m := fun m hm ↦ by
    dsimp [g, F]; exact_mod_cast sum_divisors_totHalf hm
  have hmf := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp hf n hn
  have hmg := ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp hg n hn
  have hEq : f n = g n := hmf.symm.trans hmg
  exact Int.ofNat.inj hEq

/-- Degree of $h_n$ in terms of Euler's totient: $2 \deg h_n = \varphi(n)$ for $\gamma > 0$ and
$n \ge 3$. -/
theorem two_mul_atomicPoly_natDegree_eq_totient {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    2 * (atomicPoly γ n).natDegree = n.totient := by
  rw [atomicPoly_natDegree_eq_totHalf hγ (by omega)]
  dsimp [totHalf]
  rw [ite_eq_right_iff.mpr (by omega)]
  rcases Nat.totient_even (by omega : 2 < n) with ⟨k, hk⟩
  rw [hk]; omega

/-- Degree formula $\deg h_n = \varphi(n) / 2$ for $\gamma > 0$ and $n \ge 3$. -/
theorem atomicPoly_natDegree_eq_totient_div_two {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    (atomicPoly γ n).natDegree = n.totient / 2 := by
  have h := two_mul_atomicPoly_natDegree_eq_totient hγ hn
  omega

/-- Exact paper degree formula $\deg h_n = \frac{n}{2} \prod_{q \mid n,\, q\text{ prime}}
(1 - 1/q)$ for $\gamma > 0$ and $n \ge 3$. -/
theorem atomicPoly_natDegree_formula {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    ((atomicPoly γ n).natDegree : ℚ) =
      (n : ℚ) / 2 * ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) := by
  have h2 : (2 : ℚ) * ((atomicPoly γ n).natDegree : ℚ) = (n.totient : ℚ) := by
    exact_mod_cast two_mul_atomicPoly_natDegree_eq_totient hγ hn
  rw [Nat.totient_eq_mul_prod_factors] at h2
  linarith

/-- Strict positivity $\deg h_n > 0$ for $\gamma > 0$ and $n \ge 3$. -/
theorem atomicPoly_natDegree_pos {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    0 < (atomicPoly γ n).natDegree := by
  have h2 := two_mul_atomicPoly_natDegree_eq_totient hγ hn
  rcases Nat.totient_even (by omega : 2 < n) with ⟨k, hk⟩
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  omega

/-! ### Atomic roots and divisibility characterization -/

private lemma exists_atomicRoot {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : ℝ, (atomicPoly γ n).eval x = 0 := by
  have hcard : 0 < (atomicPoly γ n).roots.card := by
    rw [(Polynomial.splits_iff_card_roots).mp (atomicPoly_splits hγ (by omega))]
    exact atomicPoly_natDegree_pos hγ hn
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact ⟨x, (Polynomial.mem_roots (atomicPoly_ne_zero hγ (by omega))).mp hx⟩

/-- A chosen real atomic root of $h_n$ for $\gamma > 0$ and $n \ge 3$. -/
def atomicRoot {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) : ℝ :=
  Classical.choose (exists_atomicRoot hγ hn)

/-- Any atomic root `atomicRoot hγ hn` is a root of `atomicPoly γ n`. -/
theorem atomicRoot_eval_atomicPoly {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    (atomicPoly γ n).eval (atomicRoot hγ hn) = 0 :=
  Classical.choose_spec (exists_atomicRoot hγ hn)

/-- Any atomic root `atomicRoot hγ hn` is strictly negative. -/
theorem atomicRoot_neg {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 3 ≤ n) :
    atomicRoot hγ hn < 0 :=
  (atomicPoly_roots_simple_neg hγ (by omega) (atomicRoot hγ hn)
    (atomicRoot_eval_atomicPoly hγ hn)).1

/-- Any root of $h_n$ ($n \ge 3$) is a root of $s_m$ ($m \ge 1$) if and only if $n \mid m$. -/
theorem eval_lineS_eq_zero_iff_of_eval_atomicPoly {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (hn : 3 ≤ n)
    (hm : 1 ≤ m) {x : ℝ} (hx : (atomicPoly γ n).eval x = 0) :
    (lineS γ m).eval x = 0 ↔ n ∣ m := by
  constructor
  · intro hsm
    rw [lineS_eq_prod_atomicPoly hγ hm, eval_prod, Finset.prod_eq_zero_iff] at hsm
    rcases hsm with ⟨d, hd_mem, hdx⟩
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hdm; omega
    by_cases hdn : d = n
    · rwa [← hdn]
    · exact False.elim (not_eval_eq_zero_of_isCoprime
        (atomicPoly_coprime hγ (by omega) hd_pos (Ne.symm hdn)) x hx hdx)
  · intro hnm
    rcases atomicPoly_dvd_lineS hγ hm hnm with ⟨q, hq⟩
    rw [hq, eval_mul, hx, zero_mul]

/-- Divisibility characterization for the chosen atomic root:
$s_m(\text{atomicRoot}) = 0 \iff n \mid m$. -/
theorem atomicRoot_eval_lineS_iff {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m) :
    (lineS γ m).eval (atomicRoot hγ hn) = 0 ↔ n ∣ m :=
  eval_lineS_eq_zero_iff_of_eval_atomicPoly hγ hn hm (atomicRoot_eval_atomicPoly hγ hn)

/-- Simplicity in $s_m$ of any root of $h_n$ when $n \mid m$: `rootMultiplicity = 1`. -/
theorem rootMultiplicity_lineS_of_eval_atomicPoly {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (hn : 3 ≤ n)
    (hm : 1 ≤ m) (hnm : n ∣ m) {x : ℝ} (hx : (atomicPoly γ n).eval x = 0) :
    (lineS γ m).rootMultiplicity x = 1 := by
  have hm3 : 3 ≤ m := le_trans hn (Nat.le_of_dvd (by omega) hnm)
  have hx_sm : (lineS γ m).eval x = 0 :=
    (eval_lineS_eq_zero_iff_of_eval_atomicPoly hγ hn hm hx).mpr hnm
  have hx_mem : x ∈ (lineS γ m).roots :=
    (Polynomial.mem_roots (lineS_ne_zero hγ hm)).mpr hx_sm
  rw [lineS_roots hγ m hm3, Multiset.mem_coe, List.mem_ofFn] at hx_mem
  rcases hx_mem with ⟨i, rfl⟩
  exact lineRoot_rootMultiplicity hγ m hm3 i

/-- Simplicity of the chosen atomic root in $s_m$ whenever $n \mid m$. -/
theorem atomicRoot_rootMultiplicity_lineS {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (hn : 3 ≤ n)
    (hm : 1 ≤ m) (hnm : n ∣ m) :
    (lineS γ m).rootMultiplicity (atomicRoot hγ hn) = 1 :=
  rootMultiplicity_lineS_of_eval_atomicPoly hγ hn hm hnm (atomicRoot_eval_atomicPoly hγ hn)

/-- Nonvanishing of $s_m'$ at an atomic root of $h_n$ whenever $n \mid m$. -/
theorem atomicRoot_derivative_lineS_ne_zero {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (hn : 3 ≤ n)
    (hm : 1 ≤ m) (hnm : n ∣ m) :
    (Polynomial.derivative (lineS γ m)).eval (atomicRoot hγ hn) ≠ 0 := by
  have hm0 : lineS γ m ≠ 0 := lineS_ne_zero hγ hm
  obtain ⟨q, hq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (lineS γ m)
    hm0 (atomicRoot hγ hn)
  rw [atomicRoot_rootMultiplicity_lineS hγ hn hm hnm, pow_one] at hq
  have hderiv : Polynomial.derivative (lineS γ m) =
      q + (X - C (atomicRoot hγ hn)) * Polynomial.derivative q := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  rw [hderiv, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  exact mt Polynomial.dvd_iff_isRoot.mpr hndvd

/-- Degree check matching Figure `fig:gcd` (`roots.pdf`):
$\deg h_3 = 1$, $\deg h_5 = 2$, $\deg h_{15} = 4$, and $\deg s_{15} = 7$. -/
theorem fig_gcd_degree_check {γ : ℝ} (hγ : 0 < γ) :
    (atomicPoly γ 3).natDegree = 1 ∧ (atomicPoly γ 5).natDegree = 2 ∧
      (atomicPoly γ 15).natDegree = 4 ∧ (lineS γ 15).natDegree = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [atomicPoly_natDegree_eq_totient_div_two hγ (by decide)]; decide
  · rw [atomicPoly_natDegree_eq_totient_div_two hγ (by decide)]; decide
  · rw [atomicPoly_natDegree_eq_totient_div_two hγ (by decide)]; decide
  · rw [lsn_natDegree hγ (by decide)]

end Papers.arxiv_2310_09397
