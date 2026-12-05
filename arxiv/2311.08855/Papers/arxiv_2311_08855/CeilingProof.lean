module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max von Hippel, Panagiotis Manolios,
   Kenneth L. McMillan, Cristina Nita-Rotaru, Lenore Zuck, "A Case Study in Analytic Protocol
   Analysis in ACL2", arXiv:2311.08855, https://arxiv.org/abs/2311.08855, DOI:
   https://doi.org/10.4204/EPTCS.393.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08855.Defs

/-!
# Ceiling Proof of Exponential Decay (`arXiv:2311.08855`)

Formalization under standard Lean axioms of the ceiling-based rational $\varepsilon/\delta$
proof that $\lim_{n \to \infty} \alpha^n = 0$ for $\alpha \in [0, 1)$, following Subsection 3.1
of *A Case Study in Analytic Protocol Analysis in ACL2* (`arXiv:2311.08855`).

## Main declarations

* `Papers.arxiv_2311_08855.self_le_ceil_and_ceil_lt_of_ceil_lt`,
  `Papers.arxiv_2311_08855.ceil_div_mul_eq_ceil_ceil_div`,
  `Papers.arxiv_2311_08855.le_ceil_div_one_sub_succ`,
  `Papers.arxiv_2311_08855.mul_pow_div_self`,
  `Papers.arxiv_2311_08855.div_one_add_mono`,
  `Papers.arxiv_2311_08855.div_natCeil_div_le`: elementary rational and ceiling lemmas.
* `Papers.arxiv_2311_08855.ceilCutoff`, `Papers.arxiv_2311_08855.ceilCutoff_def`,
  `Papers.arxiv_2311_08855.ceilCutoff_pos`: cutoff $k = \lceil \alpha / (1 - \alpha) \rceil$.
* `Papers.arxiv_2311_08855.ceilBoundFn`, `Papers.arxiv_2311_08855.ceilBoundFn_def`:
  hyperbolic envelope $f_\alpha(n) = k \alpha^k / n$.
* `Papers.arxiv_2311_08855.ceilDelta`, `Papers.arxiv_2311_08855.ceilDelta_def`,
  `Papers.arxiv_2311_08855.ceilDelta_pos`: witness cutoff
  $\delta_\alpha(\varepsilon) = \max\{k, \lceil k \alpha^k / \varepsilon \rceil\}$.
* `Papers.arxiv_2311_08855.ikn`, `Papers.arxiv_2311_08855.ikn_of_lt`,
  `Papers.arxiv_2311_08855.ikn_of_le`: recursion-depth measure for the inductive step.
* `Papers.arxiv_2311_08855.ceilBoundFn_ceilCutoff`,
  `Papers.arxiv_2311_08855.pow_succ_le_div_succ_of_le`,
  `Papers.arxiv_2311_08855.pow_succ_le_div_succ_of_le_counterexample`,
  `Papers.arxiv_2311_08855.pow_succ_le_ceilBoundFn_succ`,
  `Papers.arxiv_2311_08855.pow_le_ceilBoundFn_of_le`: intermediary bound
  $\alpha^n \le f_\alpha(n)$ for all $n \ge k$.
* `Papers.arxiv_2311_08855.ceilCutoff_le_of_ceilDelta_le`,
  `Papers.arxiv_2311_08855.pow_le_ceilBoundFn_of_ceilDelta_le`,
  `Papers.arxiv_2311_08855.ceilBoundFn_le_of_ceilDelta_le`,
  `Papers.arxiv_2311_08855.pow_le_of_ceilDelta_le`,
  `Papers.arxiv_2311_08855.ratPow_seqLimit_zero_ceil`: asymptotic decay $\alpha^n \to 0$ over
  `ℚ` via `ceilDelta`.

## Source correspondence

* `sections/rational.tex` (Subsection 3.1):
  - Subsection 3.1.1: arithmetic Lemmas C1–C6.
  - Subsection 3.1.2: definitions of $f_\alpha$ and `ikn`, and Lemmas C7–C10.
  - Subsection 3.1.3: definition of $\delta_\alpha$, Lemmas C11–C14, and Theorem 1.
* See `README.md` (`## Formalization Notes`) for notes on Lemma C8, Lemma C9, and Subsection 3.1.
-/

@[expose] public section

namespace Papers.arxiv_2311_08855

/-! ### Arithmetic lemmas -/

/-- If `⌈x⌉ < ⌈y⌉` for rational numbers `x` and `y`, then `x ≤ (⌈x⌉ : ℚ)` and
`(⌈x⌉ : ℚ) < y`. -/
theorem self_le_ceil_and_ceil_lt_of_ceil_lt {x y : ℚ} (h : ⌈x⌉ < ⌈y⌉) :
    x ≤ (⌈x⌉ : ℚ) ∧ (⌈x⌉ : ℚ) < y := by
  refine ⟨Int.le_ceil x, lt_of_not_ge fun hy ↦ ?_⟩
  exact h.not_ge (Int.ceil_le.mpr hy)

/-- For positive natural numbers `m, n` and any rational `x`,
`⌈x / ((m : ℚ) * (n : ℚ))⌉ = ⌈(⌈x / (m : ℚ)⌉ : ℚ) / (n : ℚ)⌉`. -/
theorem ceil_div_mul_eq_ceil_ceil_div {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : ℚ) :
    ⌈x / ((m : ℚ) * (n : ℚ))⌉ = ⌈(⌈x / (m : ℚ)⌉ : ℚ) / (n : ℚ)⌉ := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hle : ⌈x / ((m : ℚ) * (n : ℚ))⌉ ≤ ⌈(⌈x / (m : ℚ)⌉ : ℚ) / (n : ℚ)⌉ := by
    rw [Int.ceil_le, div_le_iff₀ (mul_pos hm_pos hn_pos)]
    have hxm : x ≤ (⌈x / (m : ℚ)⌉ : ℚ) * (m : ℚ) :=
      (div_le_iff₀ hm_pos).mp (Int.le_ceil (x / (m : ℚ)))
    have hceil : (⌈x / (m : ℚ)⌉ : ℚ) ≤ (⌈(⌈x / (m : ℚ)⌉ : ℚ) / (n : ℚ)⌉ : ℚ) * (n : ℚ) :=
      (div_le_iff₀ hn_pos).mp (Int.le_ceil ((⌈x / (m : ℚ)⌉ : ℚ) / (n : ℚ)))
    calc
      x ≤ (⌈x / (m : ℚ)⌉ : ℚ) * (m : ℚ) := hxm
      _ ≤ ((⌈(⌈x / (m : ℚ)⌉ : ℚ) / (n : ℚ)⌉ : ℚ) * (n : ℚ)) * (m : ℚ) :=
        mul_le_mul_of_nonneg_right hceil hm_pos.le
      _ = (⌈(⌈x / (m : ℚ)⌉ : ℚ) / (n : ℚ)⌉ : ℚ) * ((m : ℚ) * (n : ℚ)) := by ring
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨hself, hlt'⟩ := self_le_ceil_and_ceil_lt_of_ceil_lt hlt
  have hx_mul : x ≤ ((⌈x / ((m : ℚ) * (n : ℚ))⌉ : ℚ) * (n : ℚ)) * (m : ℚ) := by
    calc
      x ≤ (⌈x / ((m : ℚ) * (n : ℚ))⌉ : ℚ) * ((m : ℚ) * (n : ℚ)) :=
        (div_le_iff₀ (mul_pos hm_pos hn_pos)).mp hself
      _ = ((⌈x / ((m : ℚ) * (n : ℚ))⌉ : ℚ) * (n : ℚ)) * (m : ℚ) := by ring
  have hxm_le : x / (m : ℚ) ≤ ((⌈x / ((m : ℚ) * (n : ℚ))⌉ * (n : ℤ) : ℤ) : ℚ) := by
    push_cast
    exact (div_le_iff₀ hm_pos).mpr hx_mul
  have hceil_le : (⌈x / (m : ℚ)⌉ : ℚ) ≤ (⌈x / ((m : ℚ) * (n : ℚ))⌉ : ℚ) * (n : ℚ) := by
    have hZ : ⌈x / (m : ℚ)⌉ ≤ ⌈x / ((m : ℚ) * (n : ℚ))⌉ * (n : ℤ) := Int.ceil_le.mpr hxm_le
    have hQ : (⌈x / (m : ℚ)⌉ : ℚ) ≤ ((⌈x / ((m : ℚ) * (n : ℚ))⌉ * (n : ℤ) : ℤ) : ℚ) :=
      Int.cast_le.mpr hZ
    simpa using hQ
  have hlt_mul : (⌈x / ((m : ℚ) * (n : ℚ))⌉ : ℚ) * (n : ℚ) < (⌈x / (m : ℚ)⌉ : ℚ) :=
    (lt_div_iff₀ hn_pos).mp hlt'
  exact hlt_mul.not_ge hceil_le

/-- For any rational `α < 1`, `α ≤ (⌈α / (1 - α)⌉₊ : ℚ) / (1 + (⌈α / (1 - α)⌉₊ : ℚ))`. -/
theorem le_ceil_div_one_sub_succ {α : ℚ} (hα₁ : α < 1) :
    α ≤ (⌈α / (1 - α)⌉₊ : ℚ) / (1 + (⌈α / (1 - α)⌉₊ : ℚ)) := by
  have hsub : 0 < 1 - α := sub_pos.mpr hα₁
  have hceil : α / (1 - α) ≤ (⌈α / (1 - α)⌉₊ : ℚ) := Nat.le_ceil (α / (1 - α))
  have hmul : α ≤ (⌈α / (1 - α)⌉₊ : ℚ) * (1 - α) := (div_le_iff₀ hsub).mp hceil
  have hden : (0 : ℚ) < 1 + (⌈α / (1 - α)⌉₊ : ℚ) := by positivity
  rw [le_div_iff₀ hden]
  linarith

/-- For any positive natural number `k` and rational `α`,
`(k : ℚ) * α ^ k / (k : ℚ) = α ^ k`. -/
theorem mul_pow_div_self {k : ℕ} (hk : 0 < k) (α : ℚ) :
    (k : ℚ) * α ^ k / (k : ℚ) = α ^ k := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact mul_div_cancel_left₀ (α ^ k) hk0

/-- Monotonicity of `n ↦ (n : ℚ) / (1 + (n : ℚ))`: if `k ≤ n`, then
`(k : ℚ) / (1 + (k : ℚ)) ≤ (n : ℚ) / (1 + (n : ℚ))`. -/
theorem div_one_add_mono {k n : ℕ} (hkn : k ≤ n) :
    (k : ℚ) / (1 + (k : ℚ)) ≤ (n : ℚ) / (1 + (n : ℚ)) := by
  have hk_pos : (0 : ℚ) < 1 + (k : ℚ) := by positivity
  have hn_pos : (0 : ℚ) < 1 + (n : ℚ) := by positivity
  rw [div_le_div_iff₀ hk_pos hn_pos]
  have hcast : (k : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hkn
  nlinarith

/-- For positive rationals `x` and `y`, `x / (⌈x / y⌉₊ : ℚ) ≤ y`. -/
theorem div_natCeil_div_le {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    x / (⌈x / y⌉₊ : ℚ) ≤ y := by
  have hceil_pos : (0 : ℚ) < (⌈x / y⌉₊ : ℚ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos hx hy))
  rw [div_le_iff₀ hceil_pos, mul_comm, ← div_le_iff₀ hy]
  exact Nat.le_ceil (x / y)

/-! ### Cutoff functions and recursion depth scheme -/

/-- Ceiling cutoff `⌈α / (1 - α)⌉₊` for `α : ℚ`. -/
def ceilCutoff (α : ℚ) : ℕ :=
  ⌈α / (1 - α)⌉₊

/-- Definitional unfolding lemma for `ceilCutoff`. -/
theorem ceilCutoff_def (α : ℚ) : ceilCutoff α = ⌈α / (1 - α)⌉₊ :=
  rfl

/-- For `0 < α < 1` in `ℚ`, `ceilCutoff α` is strictly positive. -/
theorem ceilCutoff_pos {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1) : 0 < ceilCutoff α := by
  rw [ceilCutoff_def]
  exact Nat.ceil_pos.mpr (div_pos hα₀ (sub_pos.mpr hα₁))

/-- Rational upper-bound function `ceilBoundFn α n = k * α ^ k / n` where `k = ceilCutoff α`. -/
def ceilBoundFn (α : ℚ) (n : ℕ) : ℚ :=
  (ceilCutoff α : ℚ) * α ^ ceilCutoff α / (n : ℚ)

/-- Definitional unfolding lemma for `ceilBoundFn`. -/
theorem ceilBoundFn_def (α : ℚ) (n : ℕ) :
    ceilBoundFn α n = (ceilCutoff α : ℚ) * α ^ ceilCutoff α / (n : ℚ) :=
  rfl

/-- Explicit cutoff `ceilDelta α ε = max k ⌈k * α ^ k / ε⌉₊` where `k = ceilCutoff α`. -/
def ceilDelta (α ε : ℚ) : ℕ :=
  max (ceilCutoff α) ⌈(ceilCutoff α : ℚ) * α ^ ceilCutoff α / ε⌉₊

/-- Definitional unfolding lemma for `ceilDelta`. -/
theorem ceilDelta_def (α ε : ℚ) :
    ceilDelta α ε = max (ceilCutoff α) ⌈(ceilCutoff α : ℚ) * α ^ ceilCutoff α / ε⌉₊ :=
  rfl

/-- For `0 < α < 1` and any `ε` in `ℚ`, `ceilDelta α ε` is strictly positive. -/
theorem ceilDelta_pos {α : ℚ} (ε : ℚ) (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < ceilDelta α ε := by
  rw [ceilDelta_def]
  exact lt_of_lt_of_le (ceilCutoff_pos hα₀ hα₁) (le_max_left _ _)

/-- Recursion-depth measure `ikn α n` measuring the number of steps from `n` down below
`ceilCutoff α`. -/
def ikn (α : ℚ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n + 1 < ceilCutoff α then 0 else 1 + ikn α n

/-- Base simplification of `ikn α n` when `n < ceilCutoff α`. -/
theorem ikn_of_lt {α : ℚ} {n : ℕ} (h : n < ceilCutoff α) : ikn α n = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact ite_eq_left h

/-- Step equation for `ikn α n` when `0 < α < 1` and `ceilCutoff α ≤ n`. -/
theorem ikn_of_le {α : ℚ} {n : ℕ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (h : ceilCutoff α ≤ n) : ikn α n = 1 + ikn α (n - 1) := by
  have hpos : 0 < ceilCutoff α := ceilCutoff_pos hα₀ hα₁
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ite_eq_right (by omega)

/-! ### Intermediary lemma and ceiling limit proof -/

/-- At `n = ceilCutoff α`, `ceilBoundFn α (ceilCutoff α) = α ^ ceilCutoff α`. -/
theorem ceilBoundFn_ceilCutoff {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ceilBoundFn α (ceilCutoff α) = α ^ ceilCutoff α := by
  rw [ceilBoundFn_def]
  exact mul_pow_div_self (ceilCutoff_pos hα₀ hα₁) α

/-- Repaired denominator-increment inequality: for positive naturals `n, k` and `0 < α : ℚ`
with `α ≤ (n : ℚ) / (1 + (n : ℚ))`, if `α ^ (n + 1) ≤ α * ((k : ℚ) * α ^ k / (n : ℚ))`,
then `α ^ (n + 1) ≤ (k : ℚ) * α ^ k / (1 + (n : ℚ))`. -/
theorem pow_succ_le_div_succ_of_le {n k : ℕ} {α : ℚ} (hn : 0 < n) (hk : 0 < k)
    (hα : 0 < α) (hαn : α ≤ (n : ℚ) / (1 + (n : ℚ)))
    (h : α ^ (n + 1) ≤ α * ((k : ℚ) * α ^ k / (n : ℚ))) :
    α ^ (n + 1) ≤ (k : ℚ) * α ^ k / (1 + (n : ℚ)) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hnum_pos : 0 < (k : ℚ) * α ^ k := mul_pos (Nat.cast_pos.mpr hk) (pow_pos hα k)
  have hfrac_pos : 0 < (k : ℚ) * α ^ k / (n : ℚ) := div_pos hnum_pos hn_pos
  calc
    α ^ (n + 1) ≤ α * ((k : ℚ) * α ^ k / (n : ℚ)) := h
    _ ≤ ((n : ℚ) / (1 + (n : ℚ))) * ((k : ℚ) * α ^ k / (n : ℚ)) :=
      mul_le_mul_of_nonneg_right hαn hfrac_pos.le
    _ = (k : ℚ) * α ^ k / (1 + (n : ℚ)) := by
      have hn0 : (n : ℚ) ≠ 0 := hn_pos.ne'
      field_simp

/-- Counterexample showing that the unguarded implication
`α ^ (n + 1) ≤ α * (k * α ^ k / n) → α ^ (n + 1) ≤ k * α ^ k / (1 + n)` fails when
`α ≤ n / (1 + n)` is omitted, even under `0 < α < 1` (e.g. `n = 1`, `k = 1`, `α = 3 / 4`). -/
theorem pow_succ_le_div_succ_of_le_counterexample :
    ∃ (n k : ℕ) (α : ℚ), 0 < n ∧ 0 < k ∧ 0 < α ∧ α < 1 ∧
      α ^ (n + 1) ≤ α * ((k : ℚ) * α ^ k / (n : ℚ)) ∧
      ¬ (α ^ (n + 1) ≤ (k : ℚ) * α ^ k / (1 + (n : ℚ))) :=
  ⟨1, 1, 3 / 4, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Inductive step for the ceiling bound: for `0 < α < 1` and `ceilCutoff α ≤ n`, if
`α ^ n ≤ ceilBoundFn α n`, then `α ^ (1 + n) ≤ ceilBoundFn α (1 + n)`. -/
theorem pow_succ_le_ceilBoundFn_succ {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {n : ℕ} (hkn : ceilCutoff α ≤ n) (hn : α ^ n ≤ ceilBoundFn α n) :
    α ^ (1 + n) ≤ ceilBoundFn α (1 + n) := by
  have hk_pos : 0 < ceilCutoff α := ceilCutoff_pos hα₀ hα₁
  have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hkn
  have hαk : α ≤ (ceilCutoff α : ℚ) / (1 + (ceilCutoff α : ℚ)) :=
    le_ceil_div_one_sub_succ hα₁
  have hkn_div : (ceilCutoff α : ℚ) / (1 + (ceilCutoff α : ℚ)) ≤ (n : ℚ) / (1 + (n : ℚ)) :=
    div_one_add_mono hkn
  have hαn : α ≤ (n : ℚ) / (1 + (n : ℚ)) := le_trans hαk hkn_div
  have hpow : α ^ (n + 1) ≤ α * ((ceilCutoff α : ℚ) * α ^ ceilCutoff α / (n : ℚ)) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hn hα₀.le
  have hstep := pow_succ_le_div_succ_of_le hn_pos hk_pos hα₀ hαn hpow
  rw [ceilBoundFn_def, Nat.cast_add, Nat.cast_one, add_comm 1 n]
  exact hstep

/-- Intermediary lemma: for `0 < α < 1` in `ℚ` and `ceilCutoff α ≤ n`,
`α ^ n ≤ ceilBoundFn α n`, proved via induction on `ikn α n`. -/
theorem pow_le_ceilBoundFn_of_le {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {n : ℕ} (hkn : ceilCutoff α ≤ n) : α ^ n ≤ ceilBoundFn α n := by
  have hind : ∀ d m : ℕ, ikn α m = d → ceilCutoff α ≤ m → α ^ m ≤ ceilBoundFn α m := by
    intro d
    induction d with
    | zero =>
      intro m hm_eq hm_le
      rw [ikn_of_le hα₀ hα₁ hm_le] at hm_eq
      omega
    | succ d ih =>
      intro m hm_eq hm_le
      have hk_pos : 0 < ceilCutoff α := ceilCutoff_pos hα₀ hα₁
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [ikn_of_le hα₀ hα₁ hm_le, Nat.add_sub_cancel] at hm_eq
      have hm'_eq : ikn α m' = d := by omega
      by_cases hm'_lt : m' < ceilCutoff α
      · have heq : m' + 1 = ceilCutoff α := by omega
        rw [heq]
        exact le_of_eq (ceilBoundFn_ceilCutoff hα₀ hα₁).symm
      · have hm'_le : ceilCutoff α ≤ m' := Nat.le_of_not_lt hm'_lt
        have hprev : α ^ m' ≤ ceilBoundFn α m' := ih m' hm'_eq hm'_le
        rw [add_comm m' 1]
        exact pow_succ_le_ceilBoundFn_succ hα₀ hα₁ hm'_le hprev
  exact hind (ikn α n) n rfl hkn

/-- If `ceilDelta α ε ≤ n`, then `ceilCutoff α ≤ n`. -/
theorem ceilCutoff_le_of_ceilDelta_le {α ε : ℚ} {n : ℕ} (h : ceilDelta α ε ≤ n) :
    ceilCutoff α ≤ n :=
  le_trans (le_max_left _ _) h

/-- For `0 < α < 1` in `ℚ`, if `ceilDelta α ε ≤ n`, then `α ^ n ≤ ceilBoundFn α n`. -/
theorem pow_le_ceilBoundFn_of_ceilDelta_le {α ε : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {n : ℕ} (h : ceilDelta α ε ≤ n) : α ^ n ≤ ceilBoundFn α n :=
  pow_le_ceilBoundFn_of_le hα₀ hα₁ (ceilCutoff_le_of_ceilDelta_le h)

/-- For `0 < α < 1` and `0 < ε` in `ℚ`, if `ceilDelta α ε ≤ n`, then `ceilBoundFn α n ≤ ε`. -/
theorem ceilBoundFn_le_of_ceilDelta_le {α ε : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε : 0 < ε) {n : ℕ} (h : ceilDelta α ε ≤ n) : ceilBoundFn α n ≤ ε := by
  have hk_pos : 0 < ceilCutoff α := ceilCutoff_pos hα₀ hα₁
  have hx_pos : 0 < (ceilCutoff α : ℚ) * α ^ ceilCutoff α :=
    mul_pos (Nat.cast_pos.mpr hk_pos) (pow_pos hα₀ _)
  let d : ℕ := ⌈(ceilCutoff α : ℚ) * α ^ ceilCutoff α / ε⌉₊
  have hd_pos : 0 < d := Nat.ceil_pos.mpr (div_pos hx_pos hε)
  have hd_le : d ≤ n := le_trans (le_max_right _ _) h
  have hdiv_le :
      (ceilCutoff α : ℚ) * α ^ ceilCutoff α / (n : ℚ) ≤
        (ceilCutoff α : ℚ) * α ^ ceilCutoff α / (d : ℚ) :=
    div_le_div_of_nonneg_left hx_pos.le (Nat.cast_pos.mpr hd_pos) (Nat.cast_le.mpr hd_le)
  rw [ceilBoundFn_def]
  exact le_trans hdiv_le (div_natCeil_div_le hx_pos hε)

/-- For `0 < α < 1` and `0 < ε` in `ℚ`, if `ceilDelta α ε ≤ n`, then `α ^ n ≤ ε`. -/
theorem pow_le_of_ceilDelta_le {α ε : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε : 0 < ε) {n : ℕ} (h : ceilDelta α ε ≤ n) : α ^ n ≤ ε :=
  le_trans (pow_le_ceilBoundFn_of_ceilDelta_le hα₀ hα₁ h)
    (ceilBoundFn_le_of_ceilDelta_le hα₀ hα₁ hε h)

/-- Ceiling proof of exponential decay: for every rational `0 ≤ α < 1`, `α ^ n → 0`. -/
theorem ratPow_seqLimit_zero_ceil {α : ℚ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    RatSeqLimit (fun n ↦ α ^ n) 0 := by
  rw [ratSeqLimit_zero_iff]
  intro ε hε
  by_cases hα : α = 0
  · refine ⟨0, fun n hn ↦ ?_⟩
    subst hα
    rw [zero_pow hn.ne', abs_zero]
    exact hε
  · have hα_pos : 0 < α := lt_of_le_of_ne hα₀ (Ne.symm hα)
    have hε2 : 0 < ε / 2 := half_pos hε
    refine ⟨ceilDelta α (ε / 2), fun n hn ↦ ?_⟩
    rw [abs_of_nonneg (pow_nonneg hα₀ n)]
    exact lt_of_le_of_lt (pow_le_of_ceilDelta_le hα_pos hα₁ hε2 hn.le) (half_lt_self hε)

end Papers.arxiv_2311_08855
