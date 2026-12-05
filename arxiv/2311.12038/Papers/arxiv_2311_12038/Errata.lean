module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyo Jin Ihn, "Modular Arithmetic Study on
   Ascending and Descending Operations Related with Collatz Conjecture", arXiv:2311.12038 (v1),
   https://arxiv.org/abs/2311.12038v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12038.CyclesAndEstimation

/-!
# Counterexamples and Verification Witnesses for Source Discrepancies (`arXiv:2311.12038v1`)

This module provides compiling Lean 4 counterexamples accompanying
`README.md#formalization-notes` for Kyo Jin Ihn,
*Modular Arithmetic Study on Ascending and Descending Operations Related with Collatz Conjecture
and Origin of the Operation* (`arXiv:2311.12038v1`):

1. `errata_lemma10_printed_modulus_counterexample`: exhibits valid $1$-step ascending chains
   $1 \Rightarrow 5$ and $7 \Rightarrow 37$ with identical doubling count $m_0 = 4$ ($b_0 = 0$,
   $b_1 = 4$) satisfying $7 \equiv 1 \pmod{2 \cdot 3^1}$ and $37 \equiv 5 \pmod{2^{b_0 + 1} 3^0}$,
   for which the printed modulus $2^{b_{k+1}} 3^{n-k} = 48$ at $k = 0$ fails
   ($7 \not\equiv 1 \pmod{48}$).
2. `errata_negative_odd_cycles_counterexample`: exhibits the integer solutions $x_0 = -1$ ($1$-step,
   $m_0 = 1$) and $(x_0, x_1) = (-5, -7)$ ($2$-step, $(m_0, m_1) = (1, 2)$) to the algebraic cycle
   equations $(2^{b_n} - 3^n) x_0 = C_n$ and $\prod (3 + 1/x_i) = 2^{b_n}$, showing that positivity
   and number-theoretic bounds beyond the algebraic cycle identities are essential.
3. `errata_injective_map_without_convergence_counterexample`: exhibits an odd-preserving self-map
   $f : \mathbb{N} \to \mathbb{N}$ whose only periodic orbit is $\{1\}$ and which never repeats a
   value other than $1$, yet whose orbit starting at $3$ diverges and never reaches $1$.
-/

@[expose] public section

namespace Papers.arxiv_2311_12038

/-- **Erratum 1 counterexample (`main.tex` line 297, Lemma 10 modulus typography)**:
for $n = 1$, $k = 0$, $x_0 = 1$, $m_0 = 4$ ($b_0 = 0$, $b_1 = 4$) and $y_0 = 7$, both
$1 \Rightarrow 5$ and $7 \Rightarrow 37$ are valid $1$-step ascending chains with doubling pattern
$m = (\lambda \_ \mapsto 4)$, yet $y_0 \not\equiv x_0 \pmod{2^{b_1} 3^{1 - 0}}$. -/
theorem errata_lemma10_printed_modulus_counterexample :
    let m : ℕ → ℕ := fun _ ↦ 4
    let x : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 5
    let y : ℕ → ℕ := fun k ↦ if k = 0 then 7 else 37
    IsAscendingChain 1 m x ∧
      IsAscendingChain 1 m y ∧
      y 0 ≡ x 0 [MOD 2 * 3 ^ 1] ∧
      ¬ (y 0 ≡ x 0 [MOD 2 ^ (Nat.collatzExponentSum m (0 + 1)) * 3 ^ (1 - 0)]) := by
  intro m x y
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    dsimp only [m, x]
    refine ⟨⟨by decide, by decide, by omega, by decide⟩, by decide⟩
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    dsimp only [m, y]
    refine ⟨⟨by decide, by decide, by omega, by decide⟩, by decide⟩
  · dsimp only [m, x, y]
    simp only [Nat.collatzExponentSum_def]
    decide

/-- **Erratum 2 counterexample (`main.tex` line 372, Section 5.5 general $n$-cycle uniqueness)**:
extending the cycle equations $(2^{b_n} - 3^n) x_0 = C_n$ and $\prod (3 + 1/x_i) = 2^{b_n}$ from
positive odds to negative odd integers admits non-trivial cycles of lengths $1$ ($x_0 = -1$,
$m_0 = 1$) and $2$ ($(x_0, x_1) = (-5, -7)$, $(m_0, m_1) = (1, 2)$). -/
theorem errata_negative_odd_cycles_counterexample :
    ((2 : ℤ) ^ 1 - 3 ^ 1) * (-1 : ℤ) = 1 ∧
      (3 + 1 / (-1 : ℝ) = (2 : ℝ) ^ (1 : ℕ)) ∧
      ((2 : ℤ) ^ (1 + 2) - 3 ^ 2) * (-5 : ℤ) = (2 : ℤ) ^ 1 + 3 ∧
      ((3 + 1 / (-5 : ℝ)) * (3 + 1 / (-7 : ℝ)) = (2 : ℝ) ^ (1 + 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Erratum 3 counterexample (`main.tex` line 402, Section 7 convergence without boundedness)**:
the map $f(1) = 1$ and $f(x) = x + 2$ ($x \ne 1$) preserves oddness, has $1$ as its unique
periodic point, and repeats no value $\ne 1$ along any orbit, yet the trajectory from $3$ never
reaches $1$. -/
theorem errata_injective_map_without_convergence_counterexample :
    let f : ℕ → ℕ := fun x ↦ if x = 1 then 1 else x + 2
    (∀ x : ℕ, Odd x → Odd (f x)) ∧
      (∀ n x : ℕ, Odd x → 1 ≤ n → f^[n] x = x → x = 1) ∧
      (∀ k : ℕ, f^[k] 3 ≠ 1) := by
  intro f
  have horbit : ∀ k x : ℕ, x ≠ 1 → f^[k] x = x + 2 * k := by
    intro k x hx
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hne : x + 2 * k ≠ 1 := by omega
      simp only [f, hne, ↓reduceIte]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hx1 : x = 1
    · subst hx1; simp [f]
    · simp only [f, hx1, ↓reduceIte]
      obtain ⟨r, rfl⟩ := hx
      exact ⟨r + 1, by ring⟩
  · intro n x _ hn hfix
    by_contra hx1
    have h1 := horbit n x hx1
    omega
  · intro k
    rw [horbit k 3 (by decide)]
    omega

end Papers.arxiv_2311_12038
