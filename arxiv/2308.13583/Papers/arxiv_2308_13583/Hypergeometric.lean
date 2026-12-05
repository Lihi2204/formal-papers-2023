module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Roberto S. Costas-Santos,
   "Orthogonality of the big $-1$ Jacobi polynomials for non-standard parameters",
   arXiv:2308.13583, https://arxiv.org/abs/2308.13583. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_13583/README.md.
-/

public import Papers.arxiv_2308_13583.Defs

/-!
# Factorization and Contiguous Identities for the Terminating Gauss Hypergeometric Function

This module formalizes Lemma 3.2 (`\label{lem:1}`, factorization of the terminating Gauss
hypergeometric function at negative integer lower parameter $-N + 1$, together with intermediate
Equations (3.9) `\label{id:fact-3}` and (3.10) `\label{id:factinit}`) and the contiguous and
argument-reflection identities for `clearedHypergeometric` needed in Section 3 of Cohl and
Costas-Santos (`arXiv:2308.13583v1`).

## Main Results

- `clearedHypergeometric_shift_index`, `clearedHypergeometric_fact_intermediate`,
  `clearedHypergeometric_shift_neg_nat`, `clearedHypergeometric_eq_fact3`: the intermediate steps
  and Equation (3.9) in the proof of Lemma 3.2:
  $$F_{n + N}(a, -N + 1; x) = (N + 1)_n (a)_N (-x)^N \, {}_2F_1(-n, a + N; N + 1; x).$$
- `clearedHypergeometric_eq_factinit`: Equation (3.10):
  $$F_N(a, -N + 1; x) = (a)_N (-x)^N.$$
- `clearedHypergeometric_genfact`: Lemma 3.2 (`\label{lem:1}`, Equation (3.8) `\label{id:genfact}`):
  $$F_{n + N}(a, -N + 1; x) = (N + 1)_n F_N(a, -N + 1; x) \, {}_2F_1(-n, a + N; N + 1; x).$$
- `clearedHypergeometric_contiguous_r1` .. `clearedHypergeometric_contiguous_r6`: six polynomial
  contiguous relations for $F_m(b, c; z)$.
- `clearedHypergeometric_one_sub` and `clearedHypergeometric_add_eq_mul_one_sub_pow`: the
  $z \leftrightarrow 1 - z$ reflection transformation
  $F_m(b, c; 1 - w) = (-1)^m F_m(b, b - c - m + 1; w)$ and resulting factorization
  $F_{N + M}(d + M, d; z) = (d + M)_N (1 - z)^N F_M(d + M + N, d; z)$.
-/

public section

namespace Papers.arxiv_2308_13583

open Polynomial Finset
open scoped Nat

/-! ### Helper Pochhammer Identities for Terminating Series -/

private theorem ascPochhammer_eval_neg_nat_add (n N : ℕ) :
    (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) =
      (-1 : ℂ) ^ N * (ascPochhammer ℂ N).eval ((n + 1 : ℕ) : ℂ) := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer (R := ℂ) ((n + N : ℕ) : ℂ) N
  have h2 := descPochhammer_eval_eq_ascPochhammer (R := ℂ) ((n + N : ℕ) : ℂ) N
  have hsub : ((n + N : ℕ) : ℂ) - (N : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, hsub]

private theorem ascPochhammer_eval_neg_nat_mul_factorial (n N : ℕ) :
    (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (n.factorial : ℂ) =
      (-1 : ℂ) ^ N * (N.factorial : ℂ) * (ascPochhammer ℂ n).eval ((N + 1 : ℕ) : ℂ) := by
  rw [ascPochhammer_eval_neg_nat_add]
  have h1 : (n.factorial : ℂ) * (ascPochhammer ℂ N).eval ((n + 1 : ℕ) : ℂ) =
      ((n + N).factorial : ℂ) := by
    simpa [Nat.cast_add] using factorial_mul_ascPochhammer ℂ n N
  have h2 : (N.factorial : ℂ) * (ascPochhammer ℂ n).eval ((N + 1 : ℕ) : ℂ) =
      ((N + n).factorial : ℂ) := by
    simpa [Nat.cast_add] using factorial_mul_ascPochhammer ℂ N n
  rw [add_comm N n] at h2
  calc
    (-1 : ℂ) ^ N * (ascPochhammer ℂ N).eval ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)
        = (-1 : ℂ) ^ N * ((n.factorial : ℂ) * (ascPochhammer ℂ N).eval ((n + 1 : ℕ) : ℂ)) := by
          ring
    _ = (-1 : ℂ) ^ N * ((n + N).factorial : ℂ) := by rw [h1]
    _ = (-1 : ℂ) ^ N * ((N.factorial : ℂ) * (ascPochhammer ℂ n).eval ((N + 1 : ℕ) : ℂ)) := by
          rw [← h2]
    _ = (-1 : ℂ) ^ N * (N.factorial : ℂ) * (ascPochhammer ℂ n).eval ((N + 1 : ℕ) : ℂ) := by
          ring

/-! ### Lemma 3.2: Factorization of the Gauss Hypergeometric Function -/

/-- Vanishing of the lower terms $0 \le k < N$ in the proof of Lemma 3.2 (lines 535–539):
for $k < N$, $(-N + 1 + k)_{n + N - k} = 0$, so
`clearedHypergeometricCoeff (n + N) a (-N + 1) k = 0`. -/
theorem clearedHypergeometricCoeff_eq_zero_of_lt {n N k : ℕ} (hk : k < N) (a : ℂ) :
    clearedHypergeometricCoeff (n + N) a (-(N : ℂ) + 1) k = 0 := by
  rw [clearedHypergeometricCoeff_def]
  have hlt : N - 1 - k < n + N - k := by omega
  have hcast : -(N : ℂ) + 1 + (k : ℂ) = -(((N - 1 - k : ℕ) : ℂ)) := by
    have hk1 : k ≤ N - 1 := by omega
    have hN1 : 1 ≤ N := by omega
    rw [Nat.cast_sub hk1, Nat.cast_sub hN1, Nat.cast_one]
    ring
  rw [hcast, ascPochhammer_eval_neg_natCast_of_lt hlt]
  ring

/-- First proof step of Lemma 3.2 (lines 539–542): shifting the summation index by $k \mapsto k + N$
after dropping the vanishing terms $0 \le k < N$. -/
theorem clearedHypergeometric_shift_index (n N : ℕ) (a x : ℂ) :
    clearedHypergeometric (n + N) a (-(N : ℂ) + 1) x =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℂ (k + N)).eval (-((n + N : ℕ) : ℂ)) *
          (ascPochhammer ℂ (k + N)).eval a *
          (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + 1)) /
          ((k + N).factorial : ℂ) * x ^ (k + N) := by
  rw [clearedHypergeometric_def, show n + N + 1 = N + (n + 1) by omega, sum_range_add]
  have hzero :
      ∑ k ∈ range N, clearedHypergeometricCoeff (n + N) a (-(N : ℂ) + 1) k * x ^ k = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    rw [clearedHypergeometricCoeff_eq_zero_of_lt (mem_range.mp hk), zero_mul]
  rw [hzero, zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [clearedHypergeometricCoeff_def]
  have hsub : n + N - (N + k) = n - k := by omega
  have harg : -(N : ℂ) + 1 + ((N + k : ℕ) : ℂ) = (k : ℂ) + 1 := by
    push_cast; ring
  rw [hsub, harg, add_comm N k]

/-- Second proof step of Lemma 3.2 (line 544): factoring out $\frac{(-n-N)_N (a)_N n!}{N!} x^N$
from the shifted sum. -/
theorem clearedHypergeometric_fact_intermediate (n N : ℕ) (a x : ℂ) :
    clearedHypergeometric (n + N) a (-(N : ℂ) + 1) x =
      ((ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (ascPochhammer ℂ N).eval a *
        (n.factorial : ℂ) / (N.factorial : ℂ)) * x ^ N *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + (N : ℂ))) /
            ((ascPochhammer ℂ k).eval ((N : ℂ) + 1) * (k.factorial : ℂ)) * x ^ k := by
  rw [clearedHypergeometric_shift_index, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range_succ_iff] at hk
  have hp1 : (ascPochhammer ℂ (k + N)).eval (-((n + N : ℕ) : ℂ)) =
      (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (ascPochhammer ℂ k).eval (-(n : ℂ)) := by
    rw [add_comm k N, ascPochhammer_eval_add]
    have hcast : -((n + N : ℕ) : ℂ) + (N : ℂ) = -(n : ℂ) := by
      push_cast; ring
    rw [hcast]
  have hp2 : (ascPochhammer ℂ (k + N)).eval a =
      (ascPochhammer ℂ N).eval a * (ascPochhammer ℂ k).eval (a + (N : ℂ)) := by
    rw [add_comm k N, ascPochhammer_eval_add]
  have hfac1 : (k.factorial : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + 1) =
      (n.factorial : ℂ) := by
    have h := factorial_mul_ascPochhammer ℂ k (n - k)
    rwa [Nat.add_sub_of_le hk] at h
  have hfac2 : ((k + N).factorial : ℂ) =
      (N.factorial : ℂ) * (ascPochhammer ℂ k).eval ((N : ℂ) + 1) := by
    have h := (factorial_mul_ascPochhammer ℂ N k).symm
    rwa [add_comm N k] at h
  have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hNk : (ascPochhammer ℂ k).eval ((N : ℂ) + 1) ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    have hnat : ((j + N + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination hj
    have hpos : j + N + 1 ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr hpos hnat
  rw [hp1, hp2, hfac2, pow_add]
  calc
    (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (ascPochhammer ℂ k).eval (-(n : ℂ)) *
        ((ascPochhammer ℂ N).eval a * (ascPochhammer ℂ k).eval (a + (N : ℂ))) *
        (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + 1) /
        ((N.factorial : ℂ) * (ascPochhammer ℂ k).eval ((N : ℂ) + 1)) * (x ^ k * x ^ N)
        = (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (ascPochhammer ℂ N).eval a *
            ((k.factorial : ℂ) * (ascPochhammer ℂ (n - k)).eval ((k : ℂ) + 1)) /
            (N.factorial : ℂ) * x ^ N *
            ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + (N : ℂ)) /
              ((ascPochhammer ℂ k).eval ((N : ℂ) + 1) * (k.factorial : ℂ)) * x ^ k) := by
          field_simp [hNfac, hkfac, hNk]
    _ = _ := by rw [hfac1]

/-- Cleared-denominator form of Equation (3.9):
$$F_{n + N}(a, -N + 1; x) = (a)_N (-x)^N F_n(a + N, N + 1; x).$$ -/
theorem clearedHypergeometric_shift_neg_nat (n N : ℕ) (a x : ℂ) :
    clearedHypergeometric (n + N) a (-(N : ℂ) + 1) x =
      (ascPochhammer ℂ N).eval a * (-x) ^ N *
        clearedHypergeometric n (a + (N : ℂ)) ((N : ℂ) + 1) x := by
  have hpos : ∀ k < n, ((N : ℂ) + 1) + (k : ℂ) ≠ 0 := by
    intro k _
    have : (0 : ℕ) < N + 1 + k := by omega
    exact_mod_cast ne_of_gt this
  rw [clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric n
    (a + (N : ℂ)) ((N : ℂ) + 1) x hpos,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer,
    clearedHypergeometric_fact_intermediate]
  have hfac : (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (n.factorial : ℂ) /
      (N.factorial : ℂ) * x ^ N =
      (-x) ^ N * (ascPochhammer ℂ n).eval ((N : ℂ) + 1) := by
    have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have h1 := ascPochhammer_eval_neg_nat_mul_factorial n N
    have hpow : (-1 : ℂ) ^ N * x ^ N = (-x) ^ N := by
      rw [← mul_pow, neg_one_mul]
    calc
      (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (n.factorial : ℂ) / (N.factorial : ℂ) * x ^ N
          = ((-1 : ℂ) ^ N * (N.factorial : ℂ) *
              (ascPochhammer ℂ n).eval ((N + 1 : ℕ) : ℂ)) / (N.factorial : ℂ) * x ^ N := by
            rw [h1]
      _ = ((-1 : ℂ) ^ N * x ^ N) * (ascPochhammer ℂ n).eval ((N : ℂ) + 1) := by
            push_cast
            field_simp [hNfac]
      _ = (-x) ^ N * (ascPochhammer ℂ n).eval ((N : ℂ) + 1) := by rw [hpow]
  have hsum_eq :
      (∑ k ∈ range (n + 1),
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + (N : ℂ))) /
          ((ascPochhammer ℂ k).eval ((N : ℂ) + 1) * (k.factorial : ℂ)) * x ^ k) =
      (∑ k ∈ range (n + 1),
        ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + (N : ℂ))) /
          ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval ((N : ℂ) + 1)) * x ^ k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm ((ascPochhammer ℂ k).eval ((N : ℂ) + 1)) (k.factorial : ℂ)]
  rw [hsum_eq]
  calc
    (ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (ascPochhammer ℂ N).eval a *
        (n.factorial : ℂ) / (N.factorial : ℂ) * x ^ N *
        ∑ k ∈ range (n + 1),
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + (N : ℂ))) /
            ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval ((N : ℂ) + 1)) * x ^ k
        = (ascPochhammer ℂ N).eval a *
            ((ascPochhammer ℂ N).eval (-((n + N : ℕ) : ℂ)) * (n.factorial : ℂ) /
              (N.factorial : ℂ) * x ^ N) *
            ∑ k ∈ range (n + 1),
              ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + (N : ℂ))) /
                ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval ((N : ℂ) + 1)) * x ^ k := by ring
    _ = (ascPochhammer ℂ N).eval a * (-x) ^ N *
          ((ascPochhammer ℂ n).eval ((N : ℂ) + 1) *
            ∑ k ∈ range (n + 1),
              ((ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval (a + (N : ℂ))) /
                ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval ((N : ℂ) + 1)) * x ^ k) := by
          rw [hfac]; ring

/-- Equation (3.9):
$$(-N + 1)_{n + N} \, {}_2F_1(-n - N, a; -N + 1; x) =
  (N + 1)_n (a)_N (-x)^N \, {}_2F_1(-n, a + N; N + 1; x).$$ -/
theorem clearedHypergeometric_eq_fact3 (n N : ℕ) (a x : ℂ) :
    clearedHypergeometric (n + N) a (-(N : ℂ) + 1) x =
      (ascPochhammer ℂ n).eval ((N : ℂ) + 1) * (ascPochhammer ℂ N).eval a * (-x) ^ N *
        ordinaryHypergeometric (-(n : ℂ)) (a + (N : ℂ)) ((N : ℂ) + 1) x := by
  have hpos : ∀ k < n, ((N : ℂ) + 1) + (k : ℂ) ≠ 0 := by
    intro k _
    have : (0 : ℕ) < N + 1 + k := by omega
    exact_mod_cast ne_of_gt this
  rw [clearedHypergeometric_shift_neg_nat,
    clearedHypergeometric_eq_ascPochhammer_mul_ordinaryHypergeometric n
      (a + (N : ℂ)) ((N : ℂ) + 1) x hpos]
  ring

/-- Equation (3.10), obtained by setting $n = 0$ in Equation (3.9):
$$(-N + 1)_N \, {}_2F_1(-N, a; -N + 1; x) = (a)_N (-x)^N.$$ -/
theorem clearedHypergeometric_eq_factinit (N : ℕ) (a x : ℂ) :
    clearedHypergeometric N a (-(N : ℂ) + 1) x =
      (ascPochhammer ℂ N).eval a * (-x) ^ N := by
  simpa using clearedHypergeometric_shift_neg_nat 0 N a x

/-- Lemma 3.2 (`\label{lem:1}`, Equation (3.8) `\label{id:genfact}`): for any $n, N \in \mathbb{N}$
and $a, x \in \mathbb{C}$,
$$(-N + 1)_{n + N} \, {}_2F_1(-n - N, a; -N + 1; x) =
  (N + 1)_n (-N + 1)_N \, {}_2F_1(-N, a; -N + 1; x) \, {}_2F_1(-n, a + N; N + 1; x).$$ -/
theorem clearedHypergeometric_genfact (n N : ℕ) (a x : ℂ) :
    clearedHypergeometric (n + N) a (-(N : ℂ) + 1) x =
      (ascPochhammer ℂ n).eval ((N : ℂ) + 1) *
        clearedHypergeometric N a (-(N : ℂ) + 1) x *
        ordinaryHypergeometric (-(n : ℂ)) (a + (N : ℂ)) ((N : ℂ) + 1) x := by
  rw [clearedHypergeometric_eq_fact3, clearedHypergeometric_eq_factinit]
  ring

/-! ### Contiguous Identities and $z \leftrightarrow 1 - z$ Reflection -/

/-- Coefficient step identity:
$(j + 1) C_{m + 1, j + 1}(b, c) = -(m + 1)(b + j) C_{m, j}(b, c + 1)$. -/
theorem mul_clearedHypergeometricCoeff_succ (m j : ℕ) (b c : ℂ) :
    ((j : ℂ) + 1) * clearedHypergeometricCoeff (m + 1) b c (j + 1) =
      -((m : ℂ) + 1) * (b + (j : ℂ)) * clearedHypergeometricCoeff m b (c + 1) j := by
  simp only [clearedHypergeometricCoeff_def]
  have hp1 : (ascPochhammer ℂ (j + 1)).eval (-((m + 1 : ℕ) : ℂ)) =
      -((m : ℂ) + 1) * (ascPochhammer ℂ j).eval (-(m : ℂ)) := by
    rw [ascPochhammer_eval_succ_left]
    have hcast : -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) := by push_cast; ring
    rw [hcast]
    push_cast
    ring
  have hp2 : (ascPochhammer ℂ (j + 1)).eval b =
      (ascPochhammer ℂ j).eval b * (b + (j : ℂ)) :=
    ascPochhammer_succ_eval j b
  have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
  have harg : c + ((j + 1 : ℕ) : ℂ) = c + 1 + (j : ℂ) := by push_cast; ring
  have hfac : ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hj1 : (j : ℂ) + 1 ≠ 0 := by
    have : (0 : ℕ) < j + 1 := Nat.succ_pos j
    exact_mod_cast ne_of_gt this
  have hjfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hp1, hp2, hsub, harg, hfac]
  field_simp [hj1, hjfac]

/-- Contiguous Relation 1 (`r1`):
$$F_{m + 1}(b + 1, c; z) + (m + 1) z F_m(b + 1, c + 1; z) = F_{m + 1}(b, c; z).$$ -/
theorem clearedHypergeometric_contiguous_r1 (m : ℕ) (b c z : ℂ) :
    clearedHypergeometric (m + 1) (b + 1) c z +
      ((m : ℂ) + 1) * z * clearedHypergeometric m (b + 1) (c + 1) z =
      clearedHypergeometric (m + 1) b c z := by
  rw [clearedHypergeometric_def (m + 1) (b + 1) c z,
    clearedHypergeometric_def (m + 1) b c z,
    clearedHypergeometric_def m (b + 1) (c + 1) z,
    sum_range_succ' _ (m + 1), sum_range_succ' _ (m + 1),
    clearedHypergeometricCoeff_zero, clearedHypergeometricCoeff_zero,
    mul_sum]
  have hsum :
      (∑ k ∈ range (m + 1), clearedHypergeometricCoeff (m + 1) (b + 1) c (k + 1) * z ^ (k + 1)) +
        (∑ k ∈ range (m + 1), ((m : ℂ) + 1) * z *
          (clearedHypergeometricCoeff m (b + 1) (c + 1) k * z ^ k)) =
      ∑ k ∈ range (m + 1), clearedHypergeometricCoeff (m + 1) b c (k + 1) * z ^ (k + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj1 : (j : ℂ) + 1 ≠ 0 := by
      have : (0 : ℕ) < j + 1 := Nat.succ_pos j
      exact_mod_cast ne_of_gt this
    have hpoch : (ascPochhammer ℂ (j + 1)).eval (b + 1) -
        ((j : ℂ) + 1) * (ascPochhammer ℂ j).eval (b + 1) =
        (ascPochhammer ℂ (j + 1)).eval b := by
      rw [ascPochhammer_succ_eval j (b + 1), ascPochhammer_eval_succ_left b j]
      ring
    have hcoeff : clearedHypergeometricCoeff (m + 1) (b + 1) c (j + 1) +
        ((m : ℂ) + 1) * clearedHypergeometricCoeff m (b + 1) (c + 1) j =
        clearedHypergeometricCoeff (m + 1) b c (j + 1) := by
      simp only [clearedHypergeometricCoeff_def]
      have hp_neg : (ascPochhammer ℂ (j + 1)).eval (-((m + 1 : ℕ) : ℂ)) =
          -((m : ℂ) + 1) * (ascPochhammer ℂ j).eval (-(m : ℂ)) := by
        rw [ascPochhammer_eval_succ_left]
        have hcast : -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) := by push_cast; ring
        rw [hcast]; push_cast; ring
      have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
      have harg : c + ((j + 1 : ℕ) : ℂ) = c + 1 + (j : ℂ) := by push_cast; ring
      have hfac : ((j + 1).factorial : ℂ) = ((j : ℂ) + 1) * (j.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hjfac0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [hp_neg, hsub, harg, hfac, ← hpoch]
      field_simp [hj1, hjfac0]
      ring
    rw [pow_succ', ← hcoeff]
    ring
  linear_combination hsum

/-- Contiguous Relation 2 (`r2`):
$$b F_{m + 1}(b + 1, c; z) - (b + m + 1) F_{m + 1}(b, c; z) +
  (m + 1)(c + m) F_m(b, c; z) = 0.$$ -/
theorem clearedHypergeometric_contiguous_r2 (m : ℕ) (b c z : ℂ) :
    b * clearedHypergeometric (m + 1) (b + 1) c z -
      (b + (m : ℂ) + 1) * clearedHypergeometric (m + 1) b c z +
      ((m : ℂ) + 1) * (c + (m : ℂ)) * clearedHypergeometric m b c z = 0 := by
  rw [clearedHypergeometric_def (m + 1) (b + 1) c z,
    clearedHypergeometric_def (m + 1) b c z,
    clearedHypergeometric_def m b c z,
    sum_range_succ _ (m + 1), sum_range_succ _ (m + 1)]
  have htop : b * (clearedHypergeometricCoeff (m + 1) (b + 1) c (m + 1) * z ^ (m + 1)) -
      (b + (m : ℂ) + 1) * (clearedHypergeometricCoeff (m + 1) b c (m + 1) * z ^ (m + 1)) = 0 := by
    simp only [clearedHypergeometricCoeff_def]
    have h1 := ascPochhammer_eval_succ (m + 1) b
    have h2 : (b + (m : ℂ) + 1) = b + ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h2]
    linear_combination ((ascPochhammer ℂ (m + 1)).eval (-((m + 1 : ℕ) : ℂ)) *
      (ascPochhammer ℂ (m + 1 - (m + 1))).eval (c + ((m + 1 : ℕ) : ℂ)) /
      ((m + 1).factorial : ℂ) * z ^ (m + 1)) * h1
  have hsum : (∑ k ∈ range (m + 1),
      (b * (clearedHypergeometricCoeff (m + 1) (b + 1) c k * z ^ k) -
        (b + (m : ℂ) + 1) * (clearedHypergeometricCoeff (m + 1) b c k * z ^ k) +
        ((m : ℂ) + 1) * (c + (m : ℂ)) * (clearedHypergeometricCoeff m b c k * z ^ k))) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range_succ_iff] at hk
    simp only [clearedHypergeometricCoeff_def]
    have hb : b * (ascPochhammer ℂ k).eval (b + 1) =
        (ascPochhammer ℂ k).eval b * (b + (k : ℂ)) :=
      ascPochhammer_eval_succ k b
    have hm_shift : (((m : ℂ) + 1 - (k : ℂ)) *
        (ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ))) =
        ((m : ℂ) + 1) * (ascPochhammer ℂ k).eval (-(m : ℂ)) := by
      have h := ascPochhammer_eval_succ k (-((m + 1 : ℕ) : ℂ))
      have hcast1 : -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) := by push_cast; ring
      have hcast2 : -((m + 1 : ℕ) : ℂ) + (k : ℂ) = -((m : ℂ) + 1 - (k : ℂ)) := by
        push_cast; ring
      rw [hcast1, hcast2] at h
      have h' : (-((m + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ k).eval (-(m : ℂ)) =
          -((m : ℂ) + 1) * (ascPochhammer ℂ k).eval (-(m : ℂ)) := by
        congr 1; push_cast; ring
      rw [h'] at h
      linear_combination h
    have hc_shift : (ascPochhammer ℂ (m + 1 - k)).eval (c + (k : ℂ)) =
        (ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) * (c + (m : ℂ)) := by
      have hsub : m + 1 - k = (m - k) + 1 := Nat.succ_sub hk
      rw [hsub, ascPochhammer_succ_eval]
      have hcast : c + (k : ℂ) + ((m - k : ℕ) : ℂ) = c + (m : ℂ) := by
        rw [Nat.cast_sub hk]; ring
      rw [hcast]
    rw [hc_shift]
    calc
      b * ((ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ)) *
          (ascPochhammer ℂ k).eval (b + 1) *
          ((ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) * (c + (m : ℂ))) /
          (k.factorial : ℂ) * z ^ k) -
        (b + (m : ℂ) + 1) * ((ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ)) *
          (ascPochhammer ℂ k).eval b *
          ((ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) * (c + (m : ℂ))) /
          (k.factorial : ℂ) * z ^ k) +
        ((m : ℂ) + 1) * (c + (m : ℂ)) *
          ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
            (ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) / (k.factorial : ℂ) * z ^ k)
          = ((ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ)) *
              (b * (ascPochhammer ℂ k).eval (b + 1) -
                (b + (m : ℂ) + 1) * (ascPochhammer ℂ k).eval b) +
              ((m : ℂ) + 1) * (ascPochhammer ℂ k).eval (-(m : ℂ)) *
                (ascPochhammer ℂ k).eval b) *
            ((ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) * (c + (m : ℂ)) /
              (k.factorial : ℂ) * z ^ k) := by ring
      _ = ((-(((m : ℂ) + 1 - (k : ℂ)) *
              (ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ))) +
            ((m : ℂ) + 1) * (ascPochhammer ℂ k).eval (-(m : ℂ))) *
            (ascPochhammer ℂ k).eval b) *
          ((ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) * (c + (m : ℂ)) /
            (k.factorial : ℂ) * z ^ k) := by
          rw [hb]; ring
      _ = 0 := by rw [hm_shift]; ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  linear_combination hsum + htop

/-- Contiguous Relation 3 (`r3`):
$$F_{m + 1}(b, c + 1; z) - F_{m + 1}(b, c; z) = (m + 1) F_m(b, c + 1; z).$$ -/
theorem clearedHypergeometric_contiguous_r3 (m : ℕ) (b c z : ℂ) :
    clearedHypergeometric (m + 1) b (c + 1) z - clearedHypergeometric (m + 1) b c z =
      ((m : ℂ) + 1) * clearedHypergeometric m b (c + 1) z := by
  rw [clearedHypergeometric_def (m + 1) b (c + 1) z,
    clearedHypergeometric_def (m + 1) b c z,
    clearedHypergeometric_def m b (c + 1) z,
    sum_range_succ _ (m + 1), sum_range_succ _ (m + 1)]
  have htop : clearedHypergeometricCoeff (m + 1) b (c + 1) (m + 1) =
      clearedHypergeometricCoeff (m + 1) b c (m + 1) := by
    simp [clearedHypergeometricCoeff_def]
  rw [htop, add_sub_add_right_eq_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range_succ_iff] at hk
  simp only [clearedHypergeometricCoeff_def]
  have hsub : m + 1 - k = (m - k) + 1 := Nat.succ_sub hk
  have hc1 : (ascPochhammer ℂ (m + 1 - k)).eval (c + 1 + (k : ℂ)) -
      (ascPochhammer ℂ (m + 1 - k)).eval (c + (k : ℂ)) =
      (((m : ℂ) + 1 - (k : ℂ)) * (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ))) := by
    rw [hsub, ascPochhammer_succ_eval (m - k) (c + 1 + (k : ℂ)),
      ascPochhammer_eval_succ_left (c + (k : ℂ)) (m - k)]
    have harg : c + (k : ℂ) + 1 = c + 1 + (k : ℂ) := by ring
    have hcast : c + 1 + (k : ℂ) + ((m - k : ℕ) : ℂ) = c + 1 + (m : ℂ) := by
      rw [Nat.cast_sub hk]; ring
    rw [harg, hcast]
    ring
  have hm_shift : (((m : ℂ) + 1 - (k : ℂ)) *
      (ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ))) =
      ((m : ℂ) + 1) * (ascPochhammer ℂ k).eval (-(m : ℂ)) := by
    have h := ascPochhammer_eval_succ k (-((m + 1 : ℕ) : ℂ))
    have hcast1 : -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) := by push_cast; ring
    have hcast2 : -((m + 1 : ℕ) : ℂ) + (k : ℂ) = -((m : ℂ) + 1 - (k : ℂ)) := by
      push_cast; ring
    rw [hcast1, hcast2] at h
    have h' : (-((m + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ k).eval (-(m : ℂ)) =
        -((m : ℂ) + 1) * (ascPochhammer ℂ k).eval (-(m : ℂ)) := by
      congr 1; push_cast; ring
    rw [h'] at h
    linear_combination h
  calc
    (ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ (m + 1 - k)).eval (c + 1 + (k : ℂ)) / (k.factorial : ℂ) * z ^ k -
      (ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ (m + 1 - k)).eval (c + (k : ℂ)) / (k.factorial : ℂ) * z ^ k
        = (ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ)) * (ascPochhammer ℂ k).eval b *
            ((ascPochhammer ℂ (m + 1 - k)).eval (c + 1 + (k : ℂ)) -
              (ascPochhammer ℂ (m + 1 - k)).eval (c + (k : ℂ))) / (k.factorial : ℂ) * z ^ k := by
          ring
    _ = (((m : ℂ) + 1 - (k : ℂ)) * (ascPochhammer ℂ k).eval (-((m + 1 : ℕ) : ℂ))) *
          (ascPochhammer ℂ k).eval b *
          (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ)) / (k.factorial : ℂ) * z ^ k := by
          rw [hc1]; ring
    _ = ((m : ℂ) + 1) * ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
          (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ)) / (k.factorial : ℂ) * z ^ k) := by
          rw [hm_shift]; ring

/-- Contiguous Relation 4 (`r4`):
$$b F_m(b + 1, c + 1; z) - (b - c) F_m(b, c + 1; z) = (c + m) F_m(b, c; z).$$ -/
theorem clearedHypergeometric_contiguous_r4 (m : ℕ) (b c z : ℂ) :
    b * clearedHypergeometric m (b + 1) (c + 1) z -
      (b - c) * clearedHypergeometric m b (c + 1) z =
      (c + (m : ℂ)) * clearedHypergeometric m b c z := by
  rw [clearedHypergeometric_def m (b + 1) (c + 1) z,
    clearedHypergeometric_def m b (c + 1) z,
    clearedHypergeometric_def m b c z,
    mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range_succ_iff] at hk
  simp only [clearedHypergeometricCoeff_def]
  have hb : b * (ascPochhammer ℂ k).eval (b + 1) - (b - c) * (ascPochhammer ℂ k).eval b =
      (c + (k : ℂ)) * (ascPochhammer ℂ k).eval b := by
    rw [ascPochhammer_eval_succ k b]
    ring
  have hc : (c + (k : ℂ)) * (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ)) =
      (c + (m : ℂ)) * (ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) := by
    have h := ascPochhammer_eval_succ (m - k) (c + (k : ℂ))
    have harg : c + (k : ℂ) + 1 = c + 1 + (k : ℂ) := by ring
    have hcast : c + (k : ℂ) + ((m - k : ℕ) : ℂ) = c + (m : ℂ) := by
      rw [Nat.cast_sub hk]; ring
    rw [harg, hcast] at h
    linear_combination h
  calc
    b * ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval (b + 1) *
        (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ)) / (k.factorial : ℂ) * z ^ k) -
      (b - c) * ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ)) / (k.factorial : ℂ) * z ^ k)
        = (ascPochhammer ℂ k).eval (-(m : ℂ)) *
            (b * (ascPochhammer ℂ k).eval (b + 1) - (b - c) * (ascPochhammer ℂ k).eval b) *
            (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ)) / (k.factorial : ℂ) * z ^ k := by
          ring
    _ = (ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
          ((c + (k : ℂ)) * (ascPochhammer ℂ (m - k)).eval (c + 1 + (k : ℂ))) /
          (k.factorial : ℂ) * z ^ k := by
          rw [hb]; ring
    _ = (c + (m : ℂ)) * ((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval b *
          (ascPochhammer ℂ (m - k)).eval (c + (k : ℂ)) / (k.factorial : ℂ) * z ^ k) := by
          rw [hc]; ring

/-- Contiguous Relation 5 (`r5`), obtained by eliminating $F_{m+1}(b + 1, c; z)$ between `r1` and
`r2`:
$$F_{m + 1}(b, c; z) = (c + m) F_m(b, c; z) - b z F_m(b + 1, c + 1; z).$$ -/
theorem clearedHypergeometric_contiguous_r5 (m : ℕ) (b c z : ℂ) :
    clearedHypergeometric (m + 1) b c z =
      (c + (m : ℂ)) * clearedHypergeometric m b c z -
        b * z * clearedHypergeometric m (b + 1) (c + 1) z := by
  have hr1 := clearedHypergeometric_contiguous_r1 m b c z
  have hr2 := clearedHypergeometric_contiguous_r2 m b c z
  have hm1 : (m : ℂ) + 1 ≠ 0 := by
    have : (0 : ℕ) < m + 1 := Nat.succ_pos m
    exact_mod_cast ne_of_gt this
  apply mul_left_cancel₀ hm1
  linear_combination b * hr1 - hr2

/-- Contiguous Relation 6 (`r6`), obtained by substituting `r4` into `r5`:
$$F_{m + 1}(b, c; z) = b (1 - z) F_m(b + 1, c + 1; z) - (b - c) F_m(b, c + 1; z).$$ -/
theorem clearedHypergeometric_contiguous_r6 (m : ℕ) (b c z : ℂ) :
    clearedHypergeometric (m + 1) b c z =
      b * (1 - z) * clearedHypergeometric m (b + 1) (c + 1) z -
        (b - c) * clearedHypergeometric m b (c + 1) z := by
  have hr4 := clearedHypergeometric_contiguous_r4 m b c z
  have hr5 := clearedHypergeometric_contiguous_r5 m b c z
  linear_combination hr5 - hr4

/-- Argument reflection identity $z \leftrightarrow 1 - z$ for `clearedHypergeometric`:
$$F_m(b, c; 1 - w) = (-1)^m F_m(b, b - c - m + 1; w).$$ -/
theorem clearedHypergeometric_one_sub (m : ℕ) (b c w : ℂ) :
    clearedHypergeometric m b c (1 - w) =
      (-1 : ℂ) ^ m * clearedHypergeometric m b (b - c - (m : ℂ) + 1) w := by
  induction m generalizing b c with
  | zero => simp
  | succ k ih =>
    rw [clearedHypergeometric_contiguous_r6 k b c (1 - w),
      ih (b + 1) (c + 1), ih b (c + 1)]
    have harg1 : b + 1 - (c + 1) - (k : ℂ) + 1 = b - c - ((k + 1 : ℕ) : ℂ) + 1 + 1 := by
      push_cast; ring
    have harg2 : b - (c + 1) - (k : ℂ) + 1 = b - c - ((k + 1 : ℕ) : ℂ) + 1 := by
      push_cast; ring
    rw [harg1, harg2]
    have hr5 := clearedHypergeometric_contiguous_r5 k b (b - c - ((k + 1 : ℕ) : ℂ) + 1) w
    have hcoeff : b - c - ((k + 1 : ℕ) : ℂ) + 1 + (k : ℂ) = b - c := by
      push_cast; ring
    rw [hcoeff] at hr5
    rw [pow_succ, hr5]
    ring

/-- Power-factorization identity for `clearedHypergeometric` when the upper and lower parameters
differ by $M$ (combining `clearedHypergeometric_one_sub` with Lemma 3.2):
$$F_{N + M}(d + M, d; z) = (d + M)_N (1 - z)^N F_M(d + M + N, d; z).$$ -/
theorem clearedHypergeometric_add_eq_mul_one_sub_pow (N M : ℕ) (d z : ℂ) :
    clearedHypergeometric (N + M) (d + (M : ℂ)) d z =
      (ascPochhammer ℂ N).eval (d + (M : ℂ)) * (1 - z) ^ N *
        clearedHypergeometric M (d + (M : ℂ) + (N : ℂ)) d z := by
  have h1 := clearedHypergeometric_one_sub (N + M) (d + (M : ℂ)) d (1 - z)
  rw [sub_sub_cancel] at h1
  have harg1 : d + (M : ℂ) - d - ((N + M : ℕ) : ℂ) + 1 = -(N : ℂ) + 1 := by
    push_cast; ring
  rw [harg1] at h1
  have h2 : clearedHypergeometric (N + M) (d + (M : ℂ)) (-(N : ℂ) + 1) (1 - z) =
      (ascPochhammer ℂ N).eval (d + (M : ℂ)) * (-(1 - z)) ^ N *
        clearedHypergeometric M (d + (M : ℂ) + (N : ℂ)) ((N : ℂ) + 1) (1 - z) := by
    rw [add_comm N M]
    exact clearedHypergeometric_shift_neg_nat M N (d + (M : ℂ)) (1 - z)
  have h3 := clearedHypergeometric_one_sub M (d + (M : ℂ) + (N : ℂ)) ((N : ℂ) + 1) z
  have harg3 : d + (M : ℂ) + (N : ℂ) - ((N : ℂ) + 1) - (M : ℂ) + 1 = d := by ring
  rw [harg3] at h3
  have hsign : (-1 : ℂ) ^ (N + M) * (-(1 - z)) ^ N * (-1 : ℂ) ^ M = (1 - z) ^ N := by
    have hneg : (-(1 - z)) ^ N = (-1 : ℂ) ^ N * (1 - z) ^ N := by
      rw [← mul_pow, neg_one_mul]
    have hpow : (-1 : ℂ) ^ (N + M) * (-1 : ℂ) ^ N * (-1 : ℂ) ^ M = 1 := by
      rw [← pow_add, ← pow_add, show N + M + N + M = 2 * (N + M) by omega,
        pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℂ) ^ (N + M) * (-(1 - z)) ^ N * (-1 : ℂ) ^ M
          = ((-1 : ℂ) ^ (N + M) * (-1 : ℂ) ^ N * (-1 : ℂ) ^ M) * (1 - z) ^ N := by
            rw [hneg]; ring
      _ = (1 - z) ^ N := by rw [hpow, one_mul]
  rw [h1, h2, h3]
  linear_combination (ascPochhammer ℂ N).eval (d + (M : ℂ)) *
    clearedHypergeometric M (d + (M : ℂ) + (N : ℂ)) d z * hsign

end Papers.arxiv_2308_13583
