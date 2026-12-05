module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2302_02654.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Regime Simulation Cost Bounds (Section 4.1)

This module formalizes Section 4.1 (*Bounds for polynomial regime*, `main.tex:646-710`) of
*Extending Matchgate Simulation Methods to Universal Quantum Circuits* (`arXiv:2302.02654`):

* **Lemma 6** (`evenBinomPartialSum_lt`, `weightedEvenBinomPartialSum_lt`, `main.tex:650-658`):
  geometric-series upper bounds on the partial sums of even binomial coefficients for
  $m \le m_c = \lfloor n / 2 \rfloor - 1$, together with the full-subspace variants including the
  $\binom{2n}{2}$ term (`fullEvenBinomSum_lt`, `weightedFullEvenBinomSum_lt`).
* **Theorem 7** (`chiGeneral_lt_bound`, `chiLayered_lt_bound`, `main.tex:682-697`):
  closed-form upper bounds on $\chi_t^{(general)}(N, n, m)$ and $\chi_t^{(layered)}(N, n, m)$.
* **Euler binomial bound** (`choose_two_mul_lt_euler`, `main.tex:699`):
  $\binom{2n}{2m+2} < (n e / (m + 1))^{2m+2}$.
* **Corollaries 1 and 2** (`chiGeneral_isBigO_poly`, `chiLayered_isBigO_poly`,
  `main.tex:702-708`): asymptotic polynomial-in-$n$ scaling for fixed $m$.
-/

public section

namespace Papers.arxiv_2302_02654

open Filter Topology Asymptotics

/-! ### Geometric ratio properties and binomial step-down bound -/

/-- Under $m + 1 \le \lfloor n / 2 \rfloor$, the denominator $2n - 2m - 1$ is strictly larger than
$2m + 2$. -/
theorem two_mul_add_two_lt_denom {n m : ℕ} (hm : m + 1 ≤ n / 2) :
    2 * (m : ℝ) + 2 < 2 * (n : ℝ) - 2 * (m : ℝ) - 1 := by
  have hnat : 2 * m + 2 ≤ n := by omega
  have hreal : (2 * m + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
  linarith

/-- Under $m + 1 \le \lfloor n / 2 \rfloor$, the geometric ratio satisfies $0 < r(n, m) < 1$. -/
theorem geomRatio_mem_Ioo {n m : ℕ} (hm : m + 1 ≤ n / 2) :
    0 < geomRatio n m ∧ geomRatio n m < 1 := by
  have hlt := two_mul_add_two_lt_denom hm
  have hnum : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 2 * (m : ℝ) - 1 := by linarith
  have hfrac_pos : 0 < (2 * (m : ℝ) + 2) / (2 * (n : ℝ) - 2 * (m : ℝ) - 1) :=
    div_pos hnum hden
  have hfrac_lt : (2 * (m : ℝ) + 2) / (2 * (n : ℝ) - 2 * (m : ℝ) - 1) < 1 :=
    (div_lt_one hden).mpr hlt
  rw [geomRatio_eq_sq]
  refine ⟨sq_pos_of_pos hfrac_pos, ?_⟩
  nlinarith

/-- For fixed $m$, the geometric ratio $r(n, m) \to 0$ as $n \to \infty$ (`main.tex:699`). -/
theorem tendsto_geomRatio_zero (m : ℕ) :
    Tendsto (fun n : ℕ ↦ geomRatio n m) atTop (𝓝 0) := by
  simp_rw [geomRatio_eq_sq]
  have hbase : Tendsto (fun n : ℕ ↦ (2 * (m : ℝ) + 2) / (2 * (n : ℝ) - 2 * (m : ℝ) - 1))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) - 2 * (m : ℝ) - 1) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact (h1.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  simpa using hbase.pow 2

private theorem choose_sub_two_mul_le {p k a : ℕ} (ha2 : 2 ≤ a) (hak : a ≤ k) (hkp : k ≤ p) :
    (p.choose (a - 2) : ℝ) * ((p : ℝ) - (k : ℝ) + 1) ^ 2 ≤
      (p.choose a : ℝ) * (k : ℝ) ^ 2 := by
  have h1 : p.choose (a - 1) * (p - (a - 1)) = p.choose a * a := by
    have h := Nat.choose_succ_right_eq p (a - 1)
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1] at h
    linarith
  have h2 : p.choose (a - 2) * (p - (a - 2)) = p.choose (a - 1) * (a - 1) := by
    have h := Nat.choose_succ_right_eq p (a - 2)
    have ha2' : a - 2 + 1 = a - 1 := by omega
    rw [ha2'] at h
    linarith
  have hmul :
      p.choose (a - 2) * ((p - (a - 2)) * (p - (a - 1))) = p.choose a * (a * (a - 1)) := by
    calc
      p.choose (a - 2) * ((p - (a - 2)) * (p - (a - 1)))
        = (p.choose (a - 2) * (p - (a - 2))) * (p - (a - 1)) := by ring
      _ = (p.choose (a - 1) * (a - 1)) * (p - (a - 1)) := by rw [h2]
      _ = (p.choose (a - 1) * (p - (a - 1))) * (a - 1) := by ring
      _ = (p.choose a * a) * (a - 1) := by rw [h1]
      _ = p.choose a * (a * (a - 1)) := by ring
  have hmulR :
      (p.choose (a - 2) : ℝ) * (((p - (a - 2) : ℕ) : ℝ) * ((p - (a - 1) : ℕ) : ℝ)) =
        (p.choose a : ℝ) * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hmul
  have hpk1 : (p : ℝ) - (k : ℝ) + 1 ≤ ((p - (a - 1) : ℕ) : ℝ) := by
    have hle : p - k + 1 ≤ p - (a - 1) := by omega
    have hcast : ((p - k + 1 : ℕ) : ℝ) ≤ ((p - (a - 1) : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_add, Nat.cast_sub hkp, Nat.cast_one] at hcast
    exact hcast
  have hpk2 : (p : ℝ) - (k : ℝ) + 1 ≤ ((p - (a - 2) : ℕ) : ℝ) := by
    have hle : p - k + 1 ≤ p - (a - 2) := by omega
    have hcast : ((p - k + 1 : ℕ) : ℝ) ≤ ((p - (a - 2) : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_add, Nat.cast_sub hkp, Nat.cast_one] at hcast
    exact hcast
  have hpk_nonneg : 0 ≤ (p : ℝ) - (k : ℝ) + 1 := by
    have hkpR : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkp
    linarith
  have hden_le :
      ((p : ℝ) - (k : ℝ) + 1) ^ 2 ≤
        ((p - (a - 2) : ℕ) : ℝ) * ((p - (a - 1) : ℕ) : ℝ) := by
    rw [sq]
    exact mul_le_mul hpk2 hpk1 hpk_nonneg (by positivity)
  have hnum_le : (a : ℝ) * ((a - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have ha1_le : ((a - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show a - 1 ≤ k by omega)
    have ha_le : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
    rw [sq]
    exact mul_le_mul ha_le ha1_le (by positivity) (by positivity)
  calc
    (p.choose (a - 2) : ℝ) * ((p : ℝ) - (k : ℝ) + 1) ^ 2
      ≤ (p.choose (a - 2) : ℝ) * (((p - (a - 2) : ℕ) : ℝ) * ((p - (a - 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ = (p.choose a : ℝ) * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := hmulR
    _ ≤ (p.choose a : ℝ) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hnum_le (by positivity)

private theorem choose_sub_two_mul_j_le {p k : ℕ} (hkp : k ≤ p) :
    ∀ j : ℕ, 2 * j ≤ k →
      (p.choose (k - 2 * j) : ℝ) ≤
        (p.choose k : ℝ) * (((k : ℝ) / ((p : ℝ) - (k : ℝ) + 1)) ^ 2) ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hden_pos : (0 : ℝ) < (p : ℝ) - (k : ℝ) + 1 := by
      have hkpR : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkp
      linarith
    have ha2 : 2 ≤ k - 2 * j := by omega
    have hak : k - 2 * j ≤ k := Nat.sub_le k (2 * j)
    have hstep :
        (p.choose (k - 2 * (j + 1)) : ℝ) ≤
          (p.choose (k - 2 * j) : ℝ) * ((k : ℝ) / ((p : ℝ) - (k : ℝ) + 1)) ^ 2 := by
      have heq : k - 2 * (j + 1) = (k - 2 * j) - 2 := by omega
      rw [heq, div_pow, mul_div_assoc']
      refine (le_div_iff₀ (sq_pos_of_pos hden_pos)).mpr ?_
      exact choose_sub_two_mul_le ha2 hak hkp
    calc
      (p.choose (k - 2 * (j + 1)) : ℝ)
        ≤ (p.choose (k - 2 * j) : ℝ) * ((k : ℝ) / ((p : ℝ) - (k : ℝ) + 1)) ^ 2 := hstep
      _ ≤ ((p.choose k : ℝ) * (((k : ℝ) / ((p : ℝ) - (k : ℝ) + 1)) ^ 2) ^ j) *
            ((k : ℝ) / ((p : ℝ) - (k : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ = (p.choose k : ℝ) * (((k : ℝ) / ((p : ℝ) - (k : ℝ) + 1)) ^ 2) ^ (j + 1) := by
          rw [mul_assoc, ← pow_succ]

/-! ### Finite geometric series bounds -/

private theorem sum_geom_lt_inv' {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (M : ℕ) :
    ∑ j ∈ Finset.range M, r ^ j < (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (∑ j ∈ Finset.range M, r ^ j) * (1 - r) = 1 - r ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hlt : (∑ j ∈ Finset.range M, r ^ j) * (1 - r) < 1 := by
    rw [hid]
    have hpow : 0 < r ^ M := pow_pos hr0 M
    linarith
  simpa [one_div] using (lt_div_iff₀ h1r).mpr hlt

private theorem sum_weighted_geom_lt_inv_sq' {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1) * r ^ j < ((1 - r) ^ 2)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rsq : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r
  have hid : (∑ j ∈ Finset.range M, ((j : ℝ) + 1) * r ^ j) * (1 - r) ^ 2 =
      1 - r ^ M * ((M : ℝ) * (1 - r) + 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_succ, pow_succ]
      ring
  have hlt : (∑ j ∈ Finset.range M, ((j : ℝ) + 1) * r ^ j) * (1 - r) ^ 2 < 1 := by
    rw [hid]
    have hpow : 0 < r ^ M := pow_pos hr0 M
    have hfac : (0 : ℝ) < (M : ℝ) * (1 - r) + 1 := by
      have hm : (0 : ℝ) ≤ (M : ℝ) * (1 - r) := mul_nonneg (Nat.cast_nonneg M) (le_of_lt h1r)
      linarith
    have hprod : 0 < r ^ M * ((M : ℝ) * (1 - r) + 1) := mul_pos hpow hfac
    linarith
  simpa [one_div] using (lt_div_iff₀ h1rsq).mpr hlt

/-! ### Lemma 6 (Partial sums of even binomial coefficients, `main.tex:650-658`) -/

private theorem evenBinom_range_sum_lt {n m M : ℕ} (hm : m + 1 ≤ n / 2) (hM : M ≤ m + 2) :
    (∑ j ∈ Finset.range M, ((2 * n).choose (2 * m + 2 - 2 * j) : ℝ)) <
      ((2 * n).choose (2 * m + 2) : ℝ) * (1 - geomRatio n m)⁻¹ := by
  have hkp : 2 * m + 2 ≤ 2 * n := by omega
  have hchoose_pos : (0 : ℝ) < ((2 * n).choose (2 * m + 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkp
  have hratio_eq :
      (((2 * m + 2 : ℕ) : ℝ) / (((2 * n : ℕ) : ℝ) - ((2 * m + 2 : ℕ) : ℝ) + 1)) ^ 2 =
        geomRatio n m := by
    rw [geomRatio_eq_sq]
    push_cast
    ring
  have hterm : ∀ j ∈ Finset.range M,
      ((2 * n).choose (2 * m + 2 - 2 * j) : ℝ) ≤
        ((2 * n).choose (2 * m + 2) : ℝ) * (geomRatio n m) ^ j := by
    intro j hj
    have hjlt : j < M := Finset.mem_range.mp hj
    have h2j : 2 * j ≤ 2 * m + 2 := by omega
    have h1 := choose_sub_two_mul_j_le hkp j h2j
    rwa [hratio_eq] at h1
  have hle : (∑ j ∈ Finset.range M, ((2 * n).choose (2 * m + 2 - 2 * j) : ℝ)) ≤
      ((2 * n).choose (2 * m + 2) : ℝ) * ∑ j ∈ Finset.range M, (geomRatio n m) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  obtain ⟨hr0, hr1⟩ := geomRatio_mem_Ioo hm
  exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_left (sum_geom_lt_inv' hr0 hr1 M) hchoose_pos)

private theorem weightedEvenBinom_range_sum_lt {n m M : ℕ} (hm : m + 1 ≤ n / 2) (hM : M ≤ m + 2) :
    (∑ j ∈ Finset.range M, ((j : ℝ) + 1) * ((2 * n).choose (2 * m + 2 - 2 * j) : ℝ)) <
      ((2 * n).choose (2 * m + 2) : ℝ) * ((1 - geomRatio n m) ^ 2)⁻¹ := by
  have hkp : 2 * m + 2 ≤ 2 * n := by omega
  have hchoose_pos : (0 : ℝ) < ((2 * n).choose (2 * m + 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkp
  have hratio_eq :
      (((2 * m + 2 : ℕ) : ℝ) / (((2 * n : ℕ) : ℝ) - ((2 * m + 2 : ℕ) : ℝ) + 1)) ^ 2 =
        geomRatio n m := by
    rw [geomRatio_eq_sq]
    push_cast
    ring
  have hterm : ∀ j ∈ Finset.range M,
      ((j : ℝ) + 1) * ((2 * n).choose (2 * m + 2 - 2 * j) : ℝ) ≤
        ((2 * n).choose (2 * m + 2) : ℝ) * (((j : ℝ) + 1) * (geomRatio n m) ^ j) := by
    intro j hj
    have hjlt : j < M := Finset.mem_range.mp hj
    have h2j : 2 * j ≤ 2 * m + 2 := by omega
    have h1 := choose_sub_two_mul_j_le hkp j h2j
    rw [hratio_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
    linarith
  have hle :
      (∑ j ∈ Finset.range M, ((j : ℝ) + 1) * ((2 * n).choose (2 * m + 2 - 2 * j) : ℝ)) ≤
        ((2 * n).choose (2 * m + 2) : ℝ) *
          ∑ j ∈ Finset.range M, ((j : ℝ) + 1) * (geomRatio n m) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  obtain ⟨hr0, hr1⟩ := geomRatio_mem_Ioo hm
  exact lt_of_le_of_lt hle
    (mul_lt_mul_of_pos_left (sum_weighted_geom_lt_inv_sq' hr0 hr1 M) hchoose_pos)

/-- Reindexing `evenBinomPartialSum n m` onto `Finset.range m`. -/
theorem evenBinomPartialSum_eq_sum_range (n m : ℕ) :
    evenBinomPartialSum n m = ∑ j ∈ Finset.range m, (2 * n).choose (2 * m + 2 - 2 * j) := by
  rw [evenBinomPartialSum_eq_sum]
  refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    exact Finset.mem_range.mpr (by omega)
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_Icc] at hs₁ hs₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    congr 1
    omega

/-- Reindexing `weightedEvenBinomPartialSum n m` onto `Finset.range m`. -/
theorem weightedEvenBinomPartialSum_eq_sum_range (n m : ℕ) :
    weightedEvenBinomPartialSum n m =
      ∑ j ∈ Finset.range m, (j + 1) * (2 * n).choose (2 * m + 2 - 2 * j) := by
  rw [weightedEvenBinomPartialSum_eq_sum]
  refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    exact Finset.mem_range.mpr (by omega)
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_Icc] at hs₁ hs₂
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s - 1 + 1 = s := by omega
    have h2 : 2 * m + 2 - 2 * (s - 1) = 2 * m + 4 - 2 * s := by omega
    rw [h1, h2]

/-- **Lemma 6, Equation (16)** (`main.tex:650-654`): for $m \le m_c = \lfloor n / 2 \rfloor - 1$,
$\sum_{s=1}^{m} \binom{2n}{2m + 4 - 2s} < \binom{2n}{2m + 2} \frac{1}{1 - r}$. -/
theorem evenBinomPartialSum_lt {n m : ℕ} (hm : m + 1 ≤ n / 2) :
    (evenBinomPartialSum n m : ℝ) <
      ((2 * n).choose (2 * m + 2) : ℝ) / (1 - geomRatio n m) := by
  rw [evenBinomPartialSum_eq_sum_range, Nat.cast_sum, div_eq_mul_inv]
  exact evenBinom_range_sum_lt hm (by omega)

/-- **Lemma 6, Equation (17)** (`main.tex:650-656`): for $m \le m_c = \lfloor n / 2 \rfloor - 1$,
$\sum_{s=1}^{m} s \binom{2n}{2m + 4 - 2s} < \binom{2n}{2m + 2} \frac{1}{(1 - r)^2}$. -/
theorem weightedEvenBinomPartialSum_lt {n m : ℕ} (hm : m + 1 ≤ n / 2) :
    (weightedEvenBinomPartialSum n m : ℝ) <
      ((2 * n).choose (2 * m + 2) : ℝ) / (1 - geomRatio n m) ^ 2 := by
  rw [weightedEvenBinomPartialSum_eq_sum_range, Nat.cast_sum, div_eq_mul_inv]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
    weightedEvenBinom_range_sum_lt hm (by omega)

/-- Strengthened version of Lemma 6 (Eq. 16) including the $k = 2$ span $\binom{2n}{2}$, i.e.
summing over all $m + 1$ even degrees $k = 2, 4, \dots, 2m + 2$ accessed by $m$ $U_{ZZ}$ gates. -/
theorem fullEvenBinomSum_lt {n m : ℕ} (hm : m + 1 ≤ n / 2) :
    (∑ r ∈ Finset.Icc 1 (m + 1), ((2 * n).choose (2 * r) : ℝ)) <
      ((2 * n).choose (2 * m + 2) : ℝ) / (1 - geomRatio n m) := by
  have hrew :
      (∑ r ∈ Finset.Icc 1 (m + 1), ((2 * n).choose (2 * r) : ℝ)) =
        ∑ j ∈ Finset.range (m + 1), ((2 * n).choose (2 * m + 2 - 2 * j) : ℝ) := by
    refine Finset.sum_bij (fun r _ ↦ m + 1 - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      refine ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      congr 2
      omega
  rw [hrew, div_eq_mul_inv]
  exact evenBinom_range_sum_lt hm (by omega)

/-! ### Theorem 7 (Polynomial-regime closed-form bounds, `main.tex:682-697`) -/

/-- **Theorem 7, Equation (18)** (`Theorem 6: Bound`, `main.tex:682-686`): for $N > 0$ and
$m \le m_c = \lfloor n / 2 \rfloor - 1$,
$\chi_t^{(general)}(N, n, m) < N \binom{2n}{2m + 2} \frac{1}{1 - r}$. -/
theorem chiGeneral_lt_bound {N : ℝ} (hN : 0 < N) {n m : ℕ} (hm : m + 1 ≤ n / 2) :
    chiGeneral N n m <
      N * ((2 * n).choose (2 * m + 2) : ℝ) / (1 - geomRatio n m) := by
  rw [chiGeneral_eq_mul_sum, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (evenBinomPartialSum_lt hm) hN

/-- **Theorem 7, Equation (19)** (`Theorem 6: Bound`, `main.tex:687-693`): for $N > 0$ and
$m \le m_c = \lfloor n / 2 \rfloor - 1$,
$\chi_t^{(layered)}(N, n, m) < \frac{N}{m + 1} \binom{2n}{2m + 2} \frac{1}{(1 - r)^2}$. -/
theorem chiLayered_lt_bound {N : ℝ} (hN : 0 < N) {n m : ℕ} (hm : m + 1 ≤ n / 2) :
    chiLayered N n m <
      N / ((m : ℝ) + 1) * ((2 * n).choose (2 * m + 2) : ℝ) / (1 - geomRatio n m) ^ 2 := by
  rw [chiLayered_eq_div_mul_sum, mul_div_assoc]
  have hNm : 0 < N / ((m : ℝ) + 1) := div_pos hN (by positivity)
  exact mul_lt_mul_of_pos_left (weightedEvenBinomPartialSum_lt hm) hNm

/-! ### Euler binomial bound and Corollaries 1 & 2 (`main.tex:699-708`) -/

/-- Euler's upper bound on the binomial coefficient (`main.tex:699`): for all $n \ge 1$ and $m$,
$\binom{2n}{2m + 2} < \left(\frac{n e}{m + 1}\right)^{2m + 2}$. -/
theorem choose_two_mul_lt_euler {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((2 * n).choose (2 * m + 2) : ℝ) <
      ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2) := by
  set k : ℕ := 2 * m + 2
  have hk_pos : 0 < k := by positivity
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdesc : ((2 * n).choose k : ℝ) * (k.factorial : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ k := by
    have hnat : (2 * n).choose k * k.factorial ≤ (2 * n) ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (2 * n) k
    exact_mod_cast hnat
  have hexp_gt : ((k : ℝ) ^ k) / (k.factorial : ℝ) < Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity) (k + 1)
    have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hkmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have h0k : (0 : ℕ) ≠ k := ne_of_lt hk_pos
    have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0mem
      · exact hkmem
    have hpair : ∑ i ∈ ({0, k} : Finset ℕ), (k : ℝ) ^ i / (i.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
    rw [Finset.sum_pair h0k] at hpair
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hpair
    linarith
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hinv_fac : ((k.factorial : ℝ))⁻¹ < (Real.exp 1) ^ k / (k : ℝ) ^ k := by
    have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
    rw [lt_div_iff₀ hkpow_pos, inv_mul_eq_div, ← hexp_k]
    exact hexp_gt
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) ^ k := by
    have h1 : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
    exact pow_pos h1 k
  have hstep1 : ((2 * n).choose k : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ k * (k.factorial : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hfac_pos).mpr hdesc
  have hstep2 : ((2 * n : ℕ) : ℝ) ^ k * (k.factorial : ℝ)⁻¹ <
      ((2 * n : ℕ) : ℝ) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ k) :=
    mul_lt_mul_of_pos_left hinv_fac h2n_pos
  have hrhs :
      ((2 * n : ℕ) : ℝ) ^ k * ((Real.exp 1) ^ k / (k : ℝ) ^ k) =
        ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ k := by
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hk_eq : (k : ℝ) = 2 * ((m : ℝ) + 1) := by
      simp only [k]
      push_cast
      ring
    rw [mul_div_assoc', ← mul_pow, ← div_pow, Nat.cast_mul, Nat.cast_ofNat, hk_eq]
    congr 1
    field_simp [hm1]
  exact lt_of_le_of_lt hstep1 (hrhs ▸ hstep2)

/-- **Corollary 1** (`main.tex:702-704`): for fixed $m$ and any nonnegative gate count $N(n)$,
as $n \to \infty$, $\chi_t^{(general)}(N(n), n, m) = \mathcal{O}(N(n) (ne / (m+1))^{2m+2})$. -/
theorem chiGeneral_isBigO_poly (m : ℕ) {N : ℕ → ℝ} (hN : ∀ n, 0 ≤ N n) :
    (fun n : ℕ ↦ chiGeneral (N n) n m) =O[atTop]
      (fun n : ℕ ↦ N n * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  have hlim := tendsto_geomRatio_zero m
  have hev_r : ∀ᶠ n : ℕ in atTop, geomRatio n m < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  have hev_n : ∀ᶠ n : ℕ in atTop, 2 * (m + 1) ≤ n :=
    eventually_ge_atTop (2 * (m + 1))
  filter_upwards [hev_r, hev_n] with n hr hn
  have hm : m + 1 ≤ n / 2 := by omega
  have hn1 : 1 ≤ n := by omega
  have hchi_nonneg : 0 ≤ chiGeneral (N n) n m :=
    chiGeneral_nonneg (hN n) n m
  have hbound_nonneg : 0 ≤ N n * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2) :=
    mul_nonneg (hN n) (by positivity)
  rw [Real.norm_of_nonneg hchi_nonneg, Real.norm_of_nonneg hbound_nonneg]
  have h1r_ge : (1 / 2 : ℝ) ≤ 1 - geomRatio n m := by linarith
  have hinv_le : (1 - geomRatio n m)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsum_le : (evenBinomPartialSum n m : ℝ) ≤
      2 * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2) := by
    have h1 := le_of_lt (evenBinomPartialSum_lt hm)
    have h2 := le_of_lt (choose_two_mul_lt_euler hn1 m)
    rw [div_eq_mul_inv] at h1
    calc
      (evenBinomPartialSum n m : ℝ)
        ≤ ((2 * n).choose (2 * m + 2) : ℝ) * (1 - geomRatio n m)⁻¹ := h1
      _ ≤ (((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) * 2 :=
          mul_le_mul h2 hinv_le (by positivity) (by positivity)
      _ = 2 * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2) := by ring
  rw [chiGeneral_eq_mul_sum]
  calc
    N n * (evenBinomPartialSum n m : ℝ)
      ≤ N n * (2 * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (hN n)
    _ = 2 * (N n * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) := by ring

/-- **Corollary 2** (`main.tex:706-708`): for fixed $m$ and any nonnegative gate count $N(n)$,
as $n \to \infty$,
$\chi_t^{(layered)}(N(n), n, m) = \mathcal{O}((N(n)/(m+1)) (ne / (m+1))^{2m+2})$. -/
theorem chiLayered_isBigO_poly (m : ℕ) {N : ℕ → ℝ} (hN : ∀ n, 0 ≤ N n) :
    (fun n : ℕ ↦ chiLayered (N n) n m) =O[atTop]
      (fun n : ℕ ↦
        N n / ((m : ℝ) + 1) * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  have hlim := tendsto_geomRatio_zero m
  have hev_r : ∀ᶠ n : ℕ in atTop, geomRatio n m < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  have hev_n : ∀ᶠ n : ℕ in atTop, 2 * (m + 1) ≤ n :=
    eventually_ge_atTop (2 * (m + 1))
  filter_upwards [hev_r, hev_n] with n hr hn
  have hm : m + 1 ≤ n / 2 := by omega
  have hn1 : 1 ≤ n := by omega
  have hNm : 0 ≤ N n / ((m : ℝ) + 1) := div_nonneg (hN n) (by positivity)
  have hchi_nonneg : 0 ≤ chiLayered (N n) n m :=
    chiLayered_nonneg (hN n) n m
  have hbound_nonneg :
      0 ≤ N n / ((m : ℝ) + 1) * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2) :=
    mul_nonneg hNm (by positivity)
  rw [Real.norm_of_nonneg hchi_nonneg, Real.norm_of_nonneg hbound_nonneg]
  have h1r_ge : (1 / 2 : ℝ) ≤ 1 - geomRatio n m := by linarith
  have hinv_le : ((1 - geomRatio n m) ^ 2)⁻¹ ≤ 4 := by
    have hsq : (1 / 4 : ℝ) ≤ (1 - geomRatio n m) ^ 2 := by nlinarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsum_le : (weightedEvenBinomPartialSum n m : ℝ) ≤
      4 * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2) := by
    have h1 := le_of_lt (weightedEvenBinomPartialSum_lt hm)
    have h2 := le_of_lt (choose_two_mul_lt_euler hn1 m)
    rw [div_eq_mul_inv] at h1
    calc
      (weightedEvenBinomPartialSum n m : ℝ)
        ≤ ((2 * n).choose (2 * m + 2) : ℝ) * ((1 - geomRatio n m) ^ 2)⁻¹ := h1
      _ ≤ (((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) * 4 :=
          mul_le_mul h2 hinv_le (by positivity) (by positivity)
      _ = 4 * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2) := by ring
  rw [chiLayered_eq_div_mul_sum]
  calc
    N n / ((m : ℝ) + 1) * (weightedEvenBinomPartialSum n m : ℝ)
      ≤ N n / ((m : ℝ) + 1) * (4 * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left hsum_le hNm
    _ = 4 * (N n / ((m : ℝ) + 1) * ((n : ℝ) * Real.exp 1 / ((m : ℝ) + 1)) ^ (2 * m + 2)) := by
        ring

end Papers.arxiv_2302_02654
