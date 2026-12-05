module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Heath-Brown, "Bounds for the quartic
   Weyl sum", arXiv:2312.14531, https://arxiv.org/abs/2312.14531, DOI:
   https://doi.org/10.1016/j.jnt.2024.01.015. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14531.BProcess
public import PaperLib.NumberTheory.DiophantineApproximation.SmoothQuadratic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the Quartic Weyl Sum Bound for Quadratic Irrationals

This module formalizes Section 4 and Theorem 1 of D. R. Heath-Brown, *Bounds for the Quartic
Weyl Sum* (`arXiv:2312.14531`, Journal of Number Theory, 2024), built under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_14531.theorem3`: Theorem 3, smooth rational
  approximations to a real quadratic irrational $\alpha$ across all scales $Q \ge 1$.
- `Papers.arxiv_2312_14531.exists_smooth_factorization`: greedy prime-factor splitting of a
  $q^\varepsilon$-smooth positive integer $q$ into $q = q_1 q_2$ with
  $q^{1/3} \le q_1 \le q^{1/3 + \varepsilon}$ and $q^{2/3 - \varepsilon} \le q_2 \le q^{2/3}$.
- `Papers.arxiv_2312_14531.theorem1`: Theorem 1, the unconditional quartic
  Weyl sum estimate $|S_4(\alpha, N)| \ll_{\varepsilon, \alpha} N^{5/6 + \varepsilon}$ for every
  real quadratic irrational $\alpha$ and every $\varepsilon > 0$.
- `Papers.arxiv_2312_14531.theorem1_real`: real-cutoff version over $\lfloor X \rfloor$ for
  $X \ge 0$.
- `Papers.arxiv_2312_14531.theorem1_sqrt_two`: non-vacuity instantiation at $\alpha = \sqrt{2}$.

## Source correspondence

- `main.tex`:
  - Section 4, Theorem 3 (`\label{smden}`, lines 288–295): `theorem3`.
  - Section 4, greedy factorization (lines 302–306): `exists_smooth_factorization`.
  - Section 1 & Section 4, Theorem 1 (`\label{sqrt2}`, lines 89–93, 300–314): `theorem1`,
    `theorem1_real`, `theorem1_sqrt_two`.
-/

public section

namespace Papers.arxiv_2312_14531

/-! ### Smooth Rational Approximation and Greedy Factorization -/

/-- Smooth-denominator rational approximations to a real quadratic irrational: for every real
quadratic irrational $\alpha$ and every $\varepsilon > 0$, there exist $c, C > 0$ such that for
all integers $Q \ge 1$, there exists a reduced fraction $a / q$ satisfying $1 \le q \le Q$,
$c Q \le q$, $|\alpha - a/q| \le C / (q Q)$, and every prime factor $p \mid q$ satisfies
$p \le q^\varepsilon$. -/
theorem theorem3 {α : ℝ} (hα : Real.IsQuadraticIrrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime a.natAbs q ∧
        c * (Q : ℝ) ≤ (q : ℝ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ C / ((q : ℝ) * (Q : ℝ)) ∧
        (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ (q : ℝ) ^ ε) := by
  obtain ⟨c, C, hc, hC, happrox⟩ := hα.exists_smooth_rat_approx hε
  refine ⟨c, C, hc, hC, fun Q hQ ↦ ?_⟩
  obtain ⟨a, q, hq1, hqQ, hcop, hcq, herr, hsmooth, -⟩ := happrox Q hQ
  exact ⟨a, q, hq1, hqQ, hcop, hcq, herr, hsmooth⟩

private lemma rpow_sq {x r : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

/-- **Greedy prime-factor splitting**: if $q \ge 1$ has all prime factors $p \le q^\varepsilon$,
then $q$ factors as $q = q_1 q_2$ with $q_1, q_2 \ge 1$,
$q^{1/3} \le q_1 \le q^{1/3+\varepsilon}$, and $q^{2/3-\varepsilon} \le q_2 \le q^{2/3}$. -/
theorem exists_smooth_factorization {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ (q : ℝ) ^ ε) :
    ∃ q₁ q₂ : ℕ, 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ q = q₁ * q₂ ∧
      (q : ℝ) ^ (1 / 3 : ℝ) ≤ (q₁ : ℝ) ∧
      (q₁ : ℝ) ≤ (q : ℝ) ^ (1 / 3 + ε) ∧
      (q : ℝ) ^ (2 / 3 - ε) ≤ (q₂ : ℝ) ∧
      (q₂ : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  set L : List ℕ := q.primeFactorsList
  set S : Finset ℕ := (Finset.range (L.length + 1)).filter
    fun k ↦ (q : ℝ) ^ (1 / 3 : ℝ) ≤ ((L.take k).prod : ℝ)
  have hq_ne : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hS_ne : S.Nonempty := by
    refine ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
    rw [List.take_length, Nat.prod_primeFactorsList hq_ne]
    calc (q : ℝ) ^ (1 / 3 : ℝ) ≤ (q : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
      _ = (q : ℝ) := Real.rpow_one (q : ℝ)
  set k : ℕ := S.min' hS_ne
  have hk_mem : k ∈ S := Finset.min'_mem S hS_ne
  have hk_lt : k < L.length + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_ge : (q : ℝ) ^ (1 / 3 : ℝ) ≤ ((L.take k).prod : ℝ) := (Finset.mem_filter.mp hk_mem).2
  set q₁ : ℕ := (L.take k).prod
  set q₂ : ℕ := (L.drop k).prod
  have hL_pos : ∀ p ∈ L, 0 < p := fun _ hp ↦ Nat.pos_of_mem_primeFactorsList hp
  have hq₁_pos_nat : 0 < q₁ := List.prod_pos fun p hp ↦ hL_pos p (List.mem_of_mem_take hp)
  have hq₂_pos_nat : 0 < q₂ := List.prod_pos fun p hp ↦ hL_pos p (List.mem_of_mem_drop hp)
  have hq_eq : q = q₁ * q₂ := by
    dsimp only [q₁, q₂]
    rw [← List.prod_append, List.take_append_drop, Nat.prod_primeFactorsList hq_ne]
  have hq₁_le : (q₁ : ℝ) ≤ (q : ℝ) ^ (1 / 3 + ε) := by
    cases hk : k with
    | zero =>
      have htake : q₁ = 1 := by dsimp only [q₁]; rw [hk]; simp
      rw [htake, Nat.cast_one]
      exact Real.one_le_rpow hq_ge1 (by linarith)
    | succ m =>
      have hm_lt_k : m < k := by omega
      have hm_lt_len : m < L.length := by omega
      have hm_not_mem : m ∉ S := fun hmS ↦ by
        have hle : k ≤ m := Finset.min'_le S m hmS
        omega
      have hm_lt_rpow : ((L.take m).prod : ℝ) < (q : ℝ) ^ (1 / 3 : ℝ) := by
        by_contra! hge
        exact hm_not_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hge⟩)
      have htake : L.take (m + 1) = L.take m ++ [L[m]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm_lt_len]
        simp
      have hq₁_prod : q₁ = (L.take m).prod * L[m] := by
        dsimp only [q₁]
        rw [hk, htake, List.prod_append, List.prod_singleton]
      have hp_mem : L[m] ∈ L := List.getElem_mem hm_lt_len
      have hp_le : (L[m] : ℝ) ≤ (q : ℝ) ^ ε :=
        hsmooth L[m] (Nat.prime_of_mem_primeFactorsList hp_mem)
          (Nat.dvd_of_mem_primeFactorsList hp_mem)
      rw [hq₁_prod, Nat.cast_mul]
      calc ((L.take m).prod : ℝ) * (L[m] : ℝ)
          ≤ (q : ℝ) ^ (1 / 3 : ℝ) * (q : ℝ) ^ ε :=
            mul_le_mul hm_lt_rpow.le hp_le (Nat.cast_nonneg _) (Real.rpow_nonneg hq_pos.le _)
        _ = (q : ℝ) ^ (1 / 3 + ε) := (Real.rpow_add hq_pos (1 / 3) ε).symm
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_pos_nat
  have hq₂_eq_div : (q₂ : ℝ) = (q : ℝ) / (q₁ : ℝ) := by
    have hcast : (q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq_eq
    field_simp [hq₁_pos.ne']
    linarith
  have hq₂_lo : (q : ℝ) ^ (2 / 3 - ε) ≤ (q₂ : ℝ) := by
    have hexp : (2 / 3 - ε : ℝ) = 1 - (1 / 3 + ε) := by ring
    rw [hexp, Real.rpow_sub hq_pos 1 (1 / 3 + ε), Real.rpow_one, hq₂_eq_div]
    exact div_le_div_of_nonneg_left hq_pos.le hq₁_pos hq₁_le
  have hq₂_hi : (q₂ : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ) := by
    have hexp : (2 / 3 : ℝ) = 1 - 1 / 3 := by ring
    rw [hexp, Real.rpow_sub hq_pos 1 (1 / 3), Real.rpow_one, hq₂_eq_div]
    exact div_le_div_of_nonneg_left hq_pos.le (Real.rpow_pos_of_pos hq_pos _) hk_ge
  exact ⟨q₁, q₂, hq₁_pos_nat, hq₂_pos_nat, hq_eq, hk_ge, hq₁_le, hq₂_lo, hq₂_hi⟩

/-! ### Deduction of Theorem 1 -/

private lemma large_N_two_mul_q₁_le {N q q₁ : ℕ} {δ : ℝ} (hN : 64 ≤ N)
    (hq_le : q ≤ N ^ 2) (hq₁_le : (q₁ : ℝ) ≤ (q : ℝ) ^ (1 / 3 + δ))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 12) :
    2 * (q₁ : ℝ) ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_ge64 : (2 : ℝ) ^ 6 ≤ (N : ℝ) := by
    have : ((64 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    norm_num at this ⊢
    exact this
  have hq_real_le : (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hq_le
  have hq₁_N : (q₁ : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
    calc (q₁ : ℝ) ≤ (q : ℝ) ^ (1 / 3 + δ) := hq₁_le
      _ ≤ ((N : ℝ) ^ 2) ^ (1 / 3 + δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hq_real_le (by linarith)
      _ = (N : ℝ) ^ (2 / 3 + 2 * δ) := by
          rw [rpow_sq hN_pos.le]
          congr 1
          ring
      _ ≤ (N : ℝ) ^ (5 / 6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ 6) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hN_ge64 (by positivity)
  calc 2 * (q₁ : ℝ)
      ≤ (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) :=
        mul_le_mul h2_le hq₁_N (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (1 / 6 + 5 / 6 : ℝ) := (Real.rpow_add hN_pos (1 / 6) (5 / 6)).symm
    _ = (N : ℝ) := by norm_num

private lemma large_N_main_terms_le {N q q₁ q₂ : ℕ} {c δ : ℝ} (hc_pos : 0 < c)
    (hN : 1 ≤ N) (hq_pos : 0 < q) (hq_le : q ≤ N ^ 2)
    (hcq : c * (N : ℝ) ^ 2 ≤ (q : ℝ)) (hq₁_hi : (q₁ : ℝ) ≤ (q : ℝ) ^ (1 / 3 + δ))
    (hq₂_lo : (q : ℝ) ^ (2 / 3 - δ) ≤ (q₂ : ℝ)) (hq₂_hi : (q₂ : ℝ) ≤ (q : ℝ) ^ (2 / 3 : ℝ))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 12) :
    (N : ℝ) ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) +
        (N : ℝ) * (q₂ : ℝ) ^ (-(1 / 6 : ℝ)) ≤
      3 * max 1 (c ^ (-(1 / 9 : ℝ) + δ / 6)) * (N : ℝ) ^ (5 / 6 + δ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_real_le : (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hq_le
  set B_c : ℝ := max 1 (c ^ (-(1 / 9 : ℝ) + δ / 6))
  have hB_ge1 : 1 ≤ B_c := le_max_left 1 _
  have hterm1 :
      (N : ℝ) ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) ≤ B_c * (N : ℝ) ^ (5 / 6 + δ) := by
    have hq₁_rpow : (q₁ : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 + δ) := by
      calc (q₁ : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((q : ℝ) ^ (1 / 3 + δ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq₁_hi (by positivity)
        _ = (q : ℝ) ^ (1 / 6 + δ / 2) := by
            rw [← Real.rpow_mul hq_pos_real.le]
            congr 1
            ring
        _ ≤ ((N : ℝ) ^ 2) ^ (1 / 6 + δ / 2) :=
            Real.rpow_le_rpow hq_pos_real.le hq_real_le (by linarith)
        _ = (N : ℝ) ^ (1 / 3 + δ) := by
            rw [rpow_sq hN_pos.le]
            congr 1
            ring
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3 + δ) :=
          mul_le_mul_of_nonneg_left hq₁_rpow (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (5 / 6 + δ) := by
          rw [← Real.rpow_add hN_pos]
          congr 1
          ring
      _ ≤ B_c * (N : ℝ) ^ (5 / 6 + δ) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hN_pos.le _) hB_ge1
  have hterm2 :
      (N : ℝ) ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) ≤ B_c * (N : ℝ) ^ (5 / 6 + δ) := by
    have hq₂_rpow : (q₂ : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      calc (q₂ : ℝ) ^ (1 / 4 : ℝ)
          ≤ ((q : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq₂_hi (by positivity)
        _ = (q : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul hq_pos_real.le]
            norm_num
        _ ≤ ((N : ℝ) ^ 2) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hq_pos_real.le hq_real_le (by positivity)
        _ = (N : ℝ) ^ (1 / 3 : ℝ) := by
            rw [rpow_sq hN_pos.le]
            norm_num
    calc (N : ℝ) ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hq₂_rpow (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (5 / 6 : ℝ) := by
          rw [← Real.rpow_add hN_pos]
          norm_num
      _ ≤ (N : ℝ) ^ (5 / 6 + δ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ ≤ B_c * (N : ℝ) ^ (5 / 6 + δ) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hN_pos.le _) hB_ge1
  have hterm3 :
      (N : ℝ) * (q₂ : ℝ) ^ (-(1 / 6 : ℝ)) ≤ B_c * (N : ℝ) ^ (5 / 6 + δ) := by
    set γ : ℝ := -(1 / 9 : ℝ) + δ / 6
    have hγ_nonpos : γ ≤ 0 := by dsimp only [γ]; linarith
    have hcN_pos : 0 < c * (N : ℝ) ^ 2 := by positivity
    have hq₂_rpow : (q₂ : ℝ) ^ (-(1 / 6 : ℝ)) ≤ c ^ γ * (N : ℝ) ^ (-(2 / 9 : ℝ) + δ / 3) := by
      calc (q₂ : ℝ) ^ (-(1 / 6 : ℝ))
          ≤ ((q : ℝ) ^ (2 / 3 - δ)) ^ (-(1 / 6 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq_pos_real _) hq₂_lo
              (by norm_num)
        _ = (q : ℝ) ^ γ := by
            rw [← Real.rpow_mul hq_pos_real.le]
            congr 1
            dsimp only [γ]
            ring
        _ ≤ (c * (N : ℝ) ^ 2) ^ γ :=
            Real.rpow_le_rpow_of_nonpos hcN_pos hcq hγ_nonpos
        _ = c ^ γ * ((N : ℝ) ^ 2) ^ γ := Real.mul_rpow hc_pos.le (sq_nonneg _)
        _ = c ^ γ * (N : ℝ) ^ (-(2 / 9 : ℝ) + δ / 3) := by
            rw [rpow_sq hN_pos.le]
            congr 2
            dsimp only [γ]
            ring
    have hcγ_le : c ^ γ ≤ B_c := le_max_right 1 _
    calc (N : ℝ) * (q₂ : ℝ) ^ (-(1 / 6 : ℝ))
        ≤ (N : ℝ) * (c ^ γ * (N : ℝ) ^ (-(2 / 9 : ℝ) + δ / 3)) :=
          mul_le_mul_of_nonneg_left hq₂_rpow hN_pos.le
      _ = c ^ γ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 / 9 : ℝ) + δ / 3)) := by
          rw [Real.rpow_one]
          ring
      _ = c ^ γ * (N : ℝ) ^ (7 / 9 + δ / 3) := by
          rw [← Real.rpow_add hN_pos]
          congr 2
          ring
      _ ≤ B_c * (N : ℝ) ^ (5 / 6 + δ) :=
          mul_le_mul hcγ_le (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
            (Real.rpow_nonneg hN_pos.le _) (by positivity)
  linarith

/-- Unconditional quartic Weyl sum estimate for quadratic irrationals: for every real quadratic
irrational $\alpha$ and every $\varepsilon > 0$,
$$
  S_4(\alpha, N) \ll_{\varepsilon, \alpha} N^{5/6 + \varepsilon}.
$$ -/
theorem theorem1 {α : ℝ} (hα : Real.IsQuadraticIrrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ‖CircleMethod.weylSum 4 N α‖ ≤ C * (N : ℝ) ^ (5 / 6 + ε) := by
  set δ : ℝ := min (ε / 4) (1 / 12)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_twelfth : δ ≤ 1 / 12 := min_le_right _ _
  obtain ⟨c, C₃, hc_pos, hC₃_pos, hthm3⟩ := theorem3 hα hδ_pos
  obtain ⟨C₂, hC₂_pos, hthm2⟩ := theorem2 hδ_pos
  set B_c : ℝ := max 1 (c ^ (-(1 / 9 : ℝ) + δ / 6))
  set C_large : ℝ := C₂ * (1 + C₃ / c) * (3 * B_c)
  set C : ℝ := max 64 C_large
  have hB_pos : 0 < B_c := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hC_large_pos : 0 < C_large := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_large_pos (le_max_right 64 _)
  refine ⟨C, hC_pos, fun N ↦ ?_⟩
  by_cases hN_small : N < 64
  · cases N with
    | zero =>
      rw [CircleMethod.weylSum_zero_bound, norm_zero]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
    | succ m =>
      have hN_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hN_le : ((m + 1 : ℕ) : ℝ) ≤ C := by
        have h64 : ((m + 1 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (by omega : m + 1 ≤ 64)
        exact h64.trans (le_max_left 64 _)
      have hpow_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (5 / 6 + ε) :=
        Real.one_le_rpow hN_ge1 (by positivity)
      calc ‖CircleMethod.weylSum 4 (m + 1) α‖
          ≤ ((m + 1 : ℕ) : ℝ) := CircleMethod.norm_weylSum_le 4 (m + 1) α
        _ ≤ C * 1 := by linarith
        _ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (5 / 6 + ε) := mul_le_mul_of_nonneg_left hpow_ge1 hC_pos.le
  · have hN64 : 64 ≤ N := Nat.le_of_not_lt hN_small
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hQ1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    obtain ⟨a, q, hq1, hqQ, hcop, hcq, herr, hsmooth⟩ := hthm3 (N ^ 2) hQ1
    obtain ⟨q₁, q₂, hq₁, hq₂, hq_eq, -, hq₁_hi, hq₂_lo, hq₂_hi⟩ :=
      exists_smooth_factorization hq1 hδ_pos hsmooth
    have hcq' : c * (N : ℝ) ^ 2 ≤ (q : ℝ) := by simpa using hcq
    have h2q₁ : 2 * (q₁ : ℝ) ≤ (N : ℝ) :=
      large_N_two_mul_q₁_le hN64 hqQ hq₁_hi hδ_pos hδ_twelfth
    have h2 := hthm2 α a q₁ q₂ (N : ℝ) hq₁ hq₂ (hq_eq ▸ hcop) h2q₁
    rw [Nat.floor_natCast] at h2
    have hq_cast : ((q₁ * q₂ : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq.symm
    rw [hq_cast] at h2
    have herr_prod : (N : ℝ) ^ 4 * |α - (a : ℝ) / (q : ℝ)| ≤ C₃ / c := by
      have hqN_ge : c * (N : ℝ) ^ 4 ≤ (q : ℝ) * ((N ^ 2 : ℕ) : ℝ) := by
        have hcast : ((N ^ 2 : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
        rw [hcast]
        calc c * (N : ℝ) ^ 4 = (c * (N : ℝ) ^ 2) * (N : ℝ) ^ 2 := by ring
          _ ≤ (q : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcq' (sq_nonneg _)
      have hcN4_pos : 0 < c * (N : ℝ) ^ 4 := by positivity
      calc (N : ℝ) ^ 4 * |α - (a : ℝ) / (q : ℝ)|
          ≤ (N : ℝ) ^ 4 * (C₃ / ((q : ℝ) * ((N ^ 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left herr (by positivity)
        _ ≤ (N : ℝ) ^ 4 * (C₃ / (c * (N : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hC₃_pos.le hcN4_pos hqN_ge) (by positivity)
        _ = C₃ / c := by field_simp [hc_pos.ne', hN_pos.ne']
    have h1_err : 1 + (N : ℝ) ^ 4 * |α - (a : ℝ) / (q : ℝ)| ≤ 1 + C₃ / c := by linarith
    have hterms := large_N_main_terms_le hc_pos hN1 hq1 hqQ hcq' hq₁_hi hq₂_lo hq₂_hi hδ_pos
      hδ_twelfth
    have hq_rpow : (q : ℝ) ^ δ ≤ (N : ℝ) ^ (2 * δ) := by
      have hq_real_le : (q : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hqQ
      calc (q : ℝ) ^ δ ≤ ((N : ℝ) ^ 2) ^ δ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq_real_le hδ_pos.le
        _ = (N : ℝ) ^ (2 * δ) := rpow_sq hN_pos.le
    calc ‖CircleMethod.weylSum 4 N α‖
        ≤ C₂ * (1 + (N : ℝ) ^ 4 * |α - (a : ℝ) / (q : ℝ)|) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) +
              (N : ℝ) ^ (1 / 2 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) +
              (N : ℝ) * (q₂ : ℝ) ^ (-(1 / 6 : ℝ))) * (q : ℝ) ^ δ := h2
      _ ≤ C₂ * (1 + C₃ / c) * (3 * B_c * (N : ℝ) ^ (5 / 6 + δ)) * (N : ℝ) ^ (2 * δ) := by
          refine mul_le_mul ?_ hq_rpow (by positivity) (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1_err hC₂_pos.le) hterms (by positivity)
            (by positivity)
      _ = C_large * ((N : ℝ) ^ (5 / 6 + δ) * (N : ℝ) ^ (2 * δ)) := by
          dsimp only [C_large]
          ring
      _ = C_large * (N : ℝ) ^ (5 / 6 + 3 * δ) := by
          rw [← Real.rpow_add hN_pos]
          congr 2
          ring
      _ ≤ C * (N : ℝ) ^ (5 / 6 + ε) :=
          mul_le_mul (le_max_right 64 _)
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
            (Real.rpow_nonneg hN_pos.le _) hC_pos.le

/-- Real-cutoff quartic Weyl sum estimate for quadratic irrationals: for every real quadratic
irrational $\alpha$ and every $\varepsilon > 0$,
$|S_4(\alpha, \lfloor X \rfloor)| \ll_{\varepsilon, \alpha} X^{5/6 + \varepsilon}$ uniformly
over $X \ge 0$. -/
theorem theorem1_real {α : ℝ} (hα : Real.IsQuadraticIrrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X →
      ‖CircleMethod.weylSum 4 ⌊X⌋₊ α‖ ≤ C * X ^ (5 / 6 + ε) := by
  obtain ⟨C, hC_pos, hthm⟩ := theorem1 hα hε
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  by_cases hX1 : X < 1
  · have hfloor : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX1
    rw [hfloor, CircleMethod.weylSum_zero_bound, norm_zero]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg hX _)
  · have hfloor_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
    have hpow_le : ((⌊X⌋₊ : ℝ)) ^ (5 / 6 + ε) ≤ X ^ (5 / 6 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor_le (by positivity)
    exact (hthm ⌊X⌋₊).trans (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)

/-- Concrete non-vacuity instantiation of the quartic Weyl sum bound at $\alpha = \sqrt{2}$:
for every $\varepsilon > 0$, $S_4(\sqrt{2}, N) \ll_\varepsilon N^{5/6 + \varepsilon}$. -/
theorem theorem1_sqrt_two {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ‖CircleMethod.weylSum 4 N √2‖ ≤ C * (N : ℝ) ^ (5 / 6 + ε) :=
  theorem1 Real.isQuadraticIrrational_sqrt_two hε

end Papers.arxiv_2312_14531
