module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v1), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2306_07431.Defs

/-!
# Generalized $(s,t)$-Fibonomial Coefficients

This module formalizes Section 2.2 (lines 191–249) of Ronald Orozco López, *Deformed Newton's
$(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
and Generalized Catalan Numbers* (`arXiv:2306.07431v1`).

## Main declarations

- `genFibFactorial`, `genLucasFactorial`, `fibonomial`: $(s,t)$-fibotorials, $(s,t)$-lucatorials,
  and generalized $(s,t)$-fibonomial coefficients (`def_fibo_real`).
- `fibonomial_nat_eq_div`, `fibonomial_nat_symm`: factorial quotient and symmetry at integer
  arguments.
- `fibonomial_pascal₁`, `fibonomial_pascal₂`: generalized $(s,t)$-Pascal recurrences
  (`prop_pascal1`, `prop_pascal2`).
- `fibonomial_scale`, `fibonomial_scale_of_compat`, `fibonomial_scale_natCast`: rescaling law
  (`prop_fibo_def`) for positive real $a > 0$, branch-compatible complex $a \ne 0$, and arbitrary
  nonzero $a \in \mathbb{C}$ at integer order $m \in \mathbb{N}$.
- `fibonomial_neg`: negative-index reflection (`prop_neg_bino`).

## Source correspondence

- Section 2.2 (`def_fibo_real`, `prop_pascal1`, `prop_pascal2`, `prop_fibo_def`, `prop_neg_bino`,
  lines 193–249): `genFibFactorial`, `fibonomial`, `fibonomial_pascal₁`, `fibonomial_pascal₂`,
  `fibonomial_scale`, `fibonomial_scale_of_compat`, `fibonomial_scale_natCast`, `fibonomial_neg`.
-/

namespace Papers.arxiv_2306_07431

public section

/-! ### Section 2.2: Generalized $(s,t)$-Fibonomial Coefficients -/

/-- The $(s,t)$-fibotorial $\{k\}_{s,t}! = \prod_{j=1}^k \{j\}_{s,t}$ (line 196). -/
noncomputable def genFibFactorial (s t : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, genFib s t (j + 1)

/-- The $(s,t)$-lucatorial $\langle k \rangle_{s,t}! = \prod_{j=1}^k \langle j \rangle_{s,t}$
(line 588). -/
noncomputable def genLucasFactorial (s t : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, genLucas s t (j + 1)

/-- The generalized $(s,t)$-fibonomial coefficient
$\fibonomial{\alpha}{k}_{s,t} = \frac{\prod_{j=0}^{k-1}\{\alpha - j\}_{s,t}}{\{k\}_{s,t}!}$
(`def_fibo_real`, line 208). -/
noncomputable def fibonomial (s t α : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, genFib s t (α - j)) / genFibFactorial s t k

lemma genFibFactorial_def (s t : ℂ) (k : ℕ) :
    genFibFactorial s t k = ∏ j ∈ Finset.range k, genFib s t (j + 1) := by rfl

lemma genLucasFactorial_def (s t : ℂ) (k : ℕ) :
    genLucasFactorial s t k = ∏ j ∈ Finset.range k, genLucas s t (j + 1) := by rfl

lemma fibonomial_def (s t α : ℂ) (k : ℕ) :
    fibonomial s t α k = (∏ j ∈ Finset.range k, genFib s t (α - j)) / genFibFactorial s t k := by
  rfl

@[simp]
lemma genFibFactorial_zero (s t : ℂ) : genFibFactorial s t 0 = 1 := by
  simp [genFibFactorial_def]

@[simp]
lemma genFibFactorial_succ (s t : ℂ) (k : ℕ) :
    genFibFactorial s t (k + 1) = genFibFactorial s t k * genFib s t (k + 1) := by
  simp [genFibFactorial_def, Finset.prod_range_succ]

@[simp]
lemma genLucasFactorial_zero (s t : ℂ) : genLucasFactorial s t 0 = 1 := by
  simp [genLucasFactorial_def]

@[simp]
lemma genLucasFactorial_succ (s t : ℂ) (k : ℕ) :
    genLucasFactorial s t (k + 1) = genLucasFactorial s t k * genLucas s t (k + 1) := by
  simp [genLucasFactorial_def, Finset.prod_range_succ]

@[simp]
lemma fibonomial_zero (s t α : ℂ) : fibonomial s t α 0 = 1 := by
  simp [fibonomial_def]

lemma fibonomial_succ (s t α : ℂ) (k : ℕ) :
    fibonomial s t α (k + 1) =
      fibonomial s t α k * (genFib s t (α - k) / genFib s t (k + 1)) := by
  simp only [fibonomial_def, Finset.prod_range_succ, genFibFactorial_succ]
  ring

lemma fibonomial_one {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (α : ℂ) :
    fibonomial s t α 1 = genFib s t α := by
  simp [fibonomial_def, genFib_one hd]

/-- Vanishing of $\fibonomial{n}{k}_{s,t}$ when $n < k$ ($n, k \in \mathbb{N}$). -/
theorem fibonomial_nat_of_lt (s t : ℂ) {n k : ℕ} (hnk : n < k) :
    fibonomial s t n k = 0 := by
  simp only [fibonomial_def]
  have hmem : n ∈ Finset.range k := Finset.mem_range.mpr hnk
  have hprod : ∏ j ∈ Finset.range k, genFib s t ((n : ℂ) - j) = 0 :=
    Finset.prod_eq_zero hmem (by simp)
  rw [hprod, zero_div]

/-- Self-fibonomial $\fibonomial{n}{n}_{s,t} = 1$ when $\{n\}_{s,t}! \ne 0$. -/
theorem fibonomial_self {s t : ℂ} {n : ℕ} (hn : genFibFactorial s t n ≠ 0) :
    fibonomial s t n n = 1 := by
  simp only [fibonomial_def]
  have hprod : ∏ j ∈ Finset.range n, genFib s t ((n : ℂ) - j) = genFibFactorial s t n := by
    rw [genFibFactorial_def, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hidx : n - (n - 1 - j) = j + 1 := by omega
    have hsub : (n : ℂ) - ((n - 1 - j : ℕ) : ℂ) = (j : ℂ) + 1 := by
      rw [← Nat.cast_sub (by omega), hidx]
      push_cast
      ring
    rw [hsub]
  rw [hprod, div_self hn]

/-- Factorial quotient formula $\fibonomial{n}{k}_{s,t} =
\frac{\{n\}_{s,t}!}{\{k\}_{s,t}!\{n-k\}_{s,t}!}$ for $k \le n$ (line 194). -/
theorem fibonomial_nat_eq_div {s t : ℂ} {n k : ℕ} (hkn : k ≤ n)
    (hnk : genFibFactorial s t (n - k) ≠ 0) :
    fibonomial s t n k =
      genFibFactorial s t n / (genFibFactorial s t k * genFibFactorial s t (n - k)) := by
  simp only [fibonomial_def]
  have hsplit : genFibFactorial s t n =
      genFibFactorial s t (n - k) * ∏ j ∈ Finset.range k, genFib s t ((n : ℂ) - j) := by
    have hadd : (n - k) + k = n := Nat.sub_add_cancel hkn
    calc
      genFibFactorial s t n =
          ∏ i ∈ Finset.range ((n - k) + k), genFib s t (i + 1) := by
            rw [genFibFactorial_def, hadd]
      _ = (∏ i ∈ Finset.range (n - k), genFib s t (i + 1)) *
            ∏ j ∈ Finset.range k, genFib s t (((n - k + j : ℕ) : ℂ) + 1) := by
          rw [Finset.prod_range_add]
      _ = genFibFactorial s t (n - k) * ∏ j ∈ Finset.range k, genFib s t ((n : ℂ) - j) := by
          rw [genFibFactorial_def]
          congr 1
          rw [← Finset.prod_range_reflect]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjlt : j < k := Finset.mem_range.mp hj
          have hidx : (n - k + (k - 1 - j) : ℕ) + 1 = n - j := by omega
          have hcast : ((n - j : ℕ) : ℂ) = (n : ℂ) - j := Nat.cast_sub (by omega)
          rw [← hcast]
          congr 1
          exact_mod_cast hidx
  rw [hsplit, mul_comm (genFibFactorial s t k) (genFibFactorial s t (n - k)),
    mul_div_mul_left _ _ hnk]

/-- Symmetry $\fibonomial{n}{n-k}_{s,t} = \fibonomial{n}{k}_{s,t}$ for $k \le n$. -/
theorem fibonomial_nat_symm {s t : ℂ} {n k : ℕ} (hkn : k ≤ n)
    (hk : genFibFactorial s t k ≠ 0) (hnk : genFibFactorial s t (n - k) ≠ 0) :
    fibonomial s t n (n - k) = fibonomial s t n k := by
  have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [fibonomial_nat_eq_div (Nat.sub_le n k) (by rwa [hsub]),
    fibonomial_nat_eq_div hkn hnk, hsub, mul_comm]

/-- First generalized Pascal recurrence (`prop_pascal1`, line 213):
$\fibonomial{\alpha+1}{k}_{s,t} = \varphi_{s,t}^k \fibonomial{\alpha}{k}_{s,t} +
(\varphi'_{s,t})^{\alpha+1-k} \fibonomial{\alpha}{k-1}_{s,t}$. -/
theorem fibonomial_pascal₁ {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (α : ℂ) {k : ℕ} (hk : 1 ≤ k) (hfk : genFib s t k ≠ 0) :
    fibonomial s t (α + 1) k =
      phi s t ^ k * fibonomial s t α k +
        phi' s t ^ (α + 1 - k) * fibonomial s t α (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnum1 : (∏ j ∈ Finset.range (m + 1), genFib s t (α + 1 - j)) =
      genFib s t (α + 1) * ∏ j ∈ Finset.range m, genFib s t (α - j) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring_nf
  have hnum2 : (∏ j ∈ Finset.range (m + 1), genFib s t (α - j)) =
      (∏ j ∈ Finset.range m, genFib s t (α - j)) * genFib s t (α - m) := by
    rw [Finset.prod_range_succ]
  have hfac : genFibFactorial s t (m + 1) = genFibFactorial s t m * genFib s t (m + 1) :=
    genFibFactorial_succ s t m
  have hkey : genFib s t (α + 1) =
      phi s t ^ (m + 1) * genFib s t (α - m) +
        phi' s t ^ (α + 1 - (m + 1)) * genFib s t (m + 1) := by
    have hφ := phi_ne_zero s ht
    have hφ' := phi'_ne_zero s ht
    have hdiff := phi_sub_phi'_ne_zero hd
    simp only [genFib_def, ← Complex.cpow_natCast]
    field_simp [hdiff]
    push_cast
    have hp1 : phi s t ^ ((m : ℂ) + 1) * phi s t ^ (α - m) = phi s t ^ (α + 1) := by
      rw [← Complex.cpow_add _ _ hφ]
      congr 1
      ring
    have hp2 : phi' s t ^ (α + 1 - ((m : ℂ) + 1)) * phi' s t ^ ((m : ℂ) + 1) =
        phi' s t ^ (α + 1) := by
      rw [← Complex.cpow_add _ _ hφ']
      congr 1
      ring
    have hcross1 : phi s t ^ ((m : ℂ) + 1) * phi' s t ^ (α - m) =
        phi' s t ^ (α + 1 - ((m : ℂ) + 1)) * phi s t ^ ((m : ℂ) + 1) := by
      have hexp : α + 1 - ((m : ℂ) + 1) = α - m := by ring
      rw [hexp, mul_comm]
    rw [mul_sub, mul_sub, hp1, hp2, hcross1]
    ring
  simp only [Nat.succ_sub_one, Nat.cast_succ, fibonomial_def, hnum1, hnum2, hfac]
  rw [hkey]
  have hfk' : genFib s t ((m : ℂ) + 1) ≠ 0 := by simpa [Nat.cast_succ] using hfk
  field_simp [hfk']

/-- Second generalized Pascal recurrence (`prop_pascal2`, line 214):
$\fibonomial{\alpha+1}{k}_{s,t} = (\varphi'_{s,t})^k \fibonomial{\alpha}{k}_{s,t} +
\varphi_{s,t}^{\alpha+1-k} \fibonomial{\alpha}{k-1}_{s,t}$. -/
theorem fibonomial_pascal₂ {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (α : ℂ) {k : ℕ} (hk : 1 ≤ k) (hfk : genFib s t k ≠ 0) :
    fibonomial s t (α + 1) k =
      phi' s t ^ k * fibonomial s t α k +
        phi s t ^ (α + 1 - k) * fibonomial s t α (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnum1 : (∏ j ∈ Finset.range (m + 1), genFib s t (α + 1 - j)) =
      genFib s t (α + 1) * ∏ j ∈ Finset.range m, genFib s t (α - j) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring_nf
  have hnum2 : (∏ j ∈ Finset.range (m + 1), genFib s t (α - j)) =
      (∏ j ∈ Finset.range m, genFib s t (α - j)) * genFib s t (α - m) := by
    rw [Finset.prod_range_succ]
  have hfac : genFibFactorial s t (m + 1) = genFibFactorial s t m * genFib s t (m + 1) :=
    genFibFactorial_succ s t m
  have hkey : genFib s t (α + 1) =
      phi' s t ^ (m + 1) * genFib s t (α - m) +
        phi s t ^ (α + 1 - (m + 1)) * genFib s t (m + 1) := by
    have hφ := phi_ne_zero s ht
    have hφ' := phi'_ne_zero s ht
    have hdiff := phi_sub_phi'_ne_zero hd
    simp only [genFib_def, ← Complex.cpow_natCast]
    field_simp [hdiff]
    push_cast
    have hp1 : phi' s t ^ ((m : ℂ) + 1) * phi' s t ^ (α - m) = phi' s t ^ (α + 1) := by
      rw [← Complex.cpow_add _ _ hφ']
      congr 1
      ring
    have hp2 : phi s t ^ (α + 1 - ((m : ℂ) + 1)) * phi s t ^ ((m : ℂ) + 1) =
        phi s t ^ (α + 1) := by
      rw [← Complex.cpow_add _ _ hφ]
      congr 1
      ring
    have hcross1 : phi' s t ^ ((m : ℂ) + 1) * phi s t ^ (α - m) =
        phi s t ^ (α + 1 - ((m : ℂ) + 1)) * phi' s t ^ ((m : ℂ) + 1) := by
      have hexp : α + 1 - ((m : ℂ) + 1) = α - m := by ring
      rw [hexp, mul_comm]
    rw [mul_sub, mul_sub, hp1, hp2, hcross1]
    ring
  simp only [Nat.succ_sub_one, Nat.cast_succ, fibonomial_def, hnum1, hnum2, hfac]
  rw [hkey]
  have hfk' : genFib s t ((m : ℂ) + 1) ≠ 0 := by simpa [Nat.cast_succ] using hfk
  field_simp [hfk']

private lemma posReal_mul_cpow {a : ℝ} (ha : 0 < a) (z β : ℂ) :
    ((a : ℂ) * z) ^ β = (a : ℂ) ^ β * z ^ β := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  by_cases hβ : β = 0
  · simp [hβ]
  by_cases hz : z = 0
  · simp [hz, Complex.zero_cpow hβ]
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hz),
    Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  congr 1
  have harg : (a : ℂ).arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [Complex.log_mul ha0 hz harg]
  ring

private lemma prod_cpow_eq_cpow_sum {z : ℂ} (hz : z ≠ 0) (f : ℕ → ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range n, z ^ f j) = z ^ (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, Complex.cpow_add _ _ hz]

private lemma sum_sub_range_eq (α : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (α - j - 1)) -
        (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1)) =
      (n : ℂ) * (α - n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    linear_combination ih

/-- Scaling law for generalized Fibonacci functions under positive real scaling $a > 0$:
$\{\beta\}_{as, a^2 t} = a^{\beta - 1} \{\beta\}_{s,t}$. -/
lemma genFib_scale_pos (s t : ℂ) {a : ℝ} (ha : 0 < a) (β : ℂ) :
    genFib (a * s) ((a : ℂ) ^ 2 * t) β = (a : ℂ) ^ (β - 1) * genFib s t β := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hdisc : ((a : ℂ) * s) ^ 2 + 4 * ((a : ℂ) ^ 2 * t) =
      ((a ^ 2 : ℝ) : ℂ) * (s ^ 2 + 4 * t) := by
    push_cast
    ring
  have hsqrt : (((a : ℂ) * s) ^ 2 + 4 * ((a : ℂ) ^ 2 * t)) ^ ((1 : ℂ) / 2) =
      (a : ℂ) * (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2) := by
    rw [hdisc, posReal_mul_cpow (sq_pos_of_pos ha), Complex.ofReal_pow, one_div]
    congr 1
    exact Complex.pow_cpow_nat_inv
      (by rw [Complex.arg_ofReal_of_nonneg ha.le]; linarith [Real.pi_pos])
      (by rw [Complex.arg_ofReal_of_nonneg ha.le]; positivity)
  have hφ : phi (a * s) ((a : ℂ) ^ 2 * t) = (a : ℂ) * phi s t := by
    simp only [phi_def, hsqrt]
    ring
  have hφ' : phi' (a * s) ((a : ℂ) ^ 2 * t) = (a : ℂ) * phi' s t := by
    simp only [phi'_def, hsqrt]
    ring
  simp only [genFib_def, hφ, hφ', posReal_mul_cpow ha]
  rw [← mul_sub, ← mul_sub, mul_div_mul_comm,
    Complex.cpow_sub _ _ ha0, Complex.cpow_one]

/-- Complex branch-compatible scaling law for generalized Fibonacci functions:
$\{\beta\}_{as, a^2 t} = a^{\beta - 1} \{\beta\}_{s,t}$ whenever $a \ne 0$,
$\arg(a) + \arg(\varphi_{s,t}) \in (-\pi, \pi]$, $\arg(a) + \arg(\varphi'_{s,t}) \in (-\pi, \pi]$,
and $(a^2(s^2 + 4t))^{1/2} = a(s^2 + 4t)^{1/2}$. -/
lemma genFib_scale_of_compat (s t : ℂ) {a : ℂ} (ha : a ≠ 0)
    (hsqrt : ((a * s) ^ 2 + 4 * (a ^ 2 * t)) ^ ((1 : ℂ) / 2) =
      a * (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2))
    (harg1 : a.arg + (phi s t).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : a.arg + (phi' s t).arg ∈ Set.Ioc (-Real.pi) Real.pi) (β : ℂ) :
    genFib (a * s) (a ^ 2 * t) β = a ^ (β - 1) * genFib s t β := by
  have hφ : phi (a * s) (a ^ 2 * t) = a * phi s t := by
    simp only [phi_def, hsqrt]
    ring
  have hφ' : phi' (a * s) (a ^ 2 * t) = a * phi' s t := by
    simp only [phi'_def, hsqrt]
    ring
  have hcpow : ∀ (z : ℂ), a.arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi →
      (a * z) ^ β = a ^ β * z ^ β := by
    intro z hzarg
    by_cases hβ : β = 0
    · simp [hβ]
    by_cases hz : z = 0
    · simp [hz, Complex.zero_cpow hβ]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha hz), Complex.cpow_def_of_ne_zero ha,
      Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_mul ha hz hzarg]
    congr 1
    ring
  simp only [genFib_def, hφ, hφ', hcpow _ harg1, hcpow _ harg2]
  rw [← mul_sub, ← mul_sub, mul_div_mul_comm, Complex.cpow_sub _ _ ha, Complex.cpow_one]

/-- Integer-order scaling law $\{m\}_{as, a^2 t} = a^{m - 1} \{m\}_{s,t}$ for ALL nonzero
$a \in \mathbb{C}$ and $m \in \mathbb{N}$ when $s^2 + 4t \ne 0$. -/
lemma genFib_scale_natCast {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (m : ℕ) :
    genFib (a * s) (a ^ 2 * t) m = a ^ ((m : ℂ) - 1) * genFib s t m := by
  have hd_a : (a * s) ^ 2 + 4 * (a ^ 2 * t) ≠ 0 := by
    rw [show (a * s) ^ 2 + 4 * (a ^ 2 * t) = a ^ 2 * (s ^ 2 + 4 * t) by ring]
    exact mul_ne_zero (pow_ne_zero 2 ha) hd
  rw [genFib_natCast hd_a m, genFib_natCast hd m]
  have hseq : ∀ k : ℕ, genFibSeq (a * s) (a ^ 2 * t) k = a ^ (k - 1) * genFibSeq s t k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih1 ih2 =>
      rw [genFibSeq_succ_succ, genFibSeq_succ_succ, ih1, ih2]
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_sub_one]
        rw [pow_succ' a j, pow_succ' a (j + 1)]
        ring
  rw [hseq m]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ, add_sub_cancel_right, Complex.cpow_natCast]

/-- Proposition 1 (`prop_fibo_def`, line 220): rescaling law
$\fibonomial{\alpha}{n}_{as, a^2 t} = a^{n(\alpha - n)} \fibonomial{\alpha}{n}_{s,t}$
for positive real scaling $a > 0$. -/
theorem fibonomial_scale (s t : ℂ) {a : ℝ} (ha : 0 < a) (α : ℂ) (n : ℕ) :
    fibonomial (a * s) ((a : ℂ) ^ 2 * t) α n =
      (a : ℂ) ^ ((n : ℂ) * (α - n)) * fibonomial s t α n := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp only [fibonomial_def, genFibFactorial_def, genFib_scale_pos s t ha]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_cpow_eq_cpow_sum ha0 (fun j : ℕ => α - j - 1) n,
    prod_cpow_eq_cpow_sum ha0 (fun j : ℕ => (j : ℂ) + 1 - 1) n]
  calc
    ((a : ℂ) ^ (∑ j ∈ Finset.range n, (α - j - 1)) * ∏ x ∈ Finset.range n, genFib s t (α - ↑x)) /
        ((a : ℂ) ^ (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1)) *
          ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) =
      ((a : ℂ) ^ (∑ j ∈ Finset.range n, (α - j - 1)) /
          (a : ℂ) ^ (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1))) *
        ((∏ x ∈ Finset.range n, genFib s t (α - ↑x)) /
          ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) := by ring
    _ = (a : ℂ) ^ ((n : ℂ) * (α - n)) *
        ((∏ x ∈ Finset.range n, genFib s t (α - ↑x)) /
          ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) := by
      rw [← Complex.cpow_sub _ _ ha0, sum_sub_range_eq]

/-- Proposition 1 (`prop_fibo_def`, line 220) for arbitrary nonzero $a \in \mathbb{C}$ under
branch compatibility. -/
theorem fibonomial_scale_of_compat (s t : ℂ) {a : ℂ} (ha : a ≠ 0)
    (hsqrt : ((a * s) ^ 2 + 4 * (a ^ 2 * t)) ^ ((1 : ℂ) / 2) =
      a * (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2))
    (harg1 : a.arg + (phi s t).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (harg2 : a.arg + (phi' s t).arg ∈ Set.Ioc (-Real.pi) Real.pi) (α : ℂ) (n : ℕ) :
    fibonomial (a * s) (a ^ 2 * t) α n =
      a ^ ((n : ℂ) * (α - n)) * fibonomial s t α n := by
  simp only [fibonomial_def, genFibFactorial_def,
    genFib_scale_of_compat s t ha hsqrt harg1 harg2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_cpow_eq_cpow_sum ha (fun j : ℕ => α - j - 1) n,
    prod_cpow_eq_cpow_sum ha (fun j : ℕ => (j : ℂ) + 1 - 1) n]
  calc
    (a ^ (∑ j ∈ Finset.range n, (α - j - 1)) * ∏ x ∈ Finset.range n, genFib s t (α - ↑x)) /
        (a ^ (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1)) *
          ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) =
      (a ^ (∑ j ∈ Finset.range n, (α - j - 1)) /
          a ^ (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1))) *
        ((∏ x ∈ Finset.range n, genFib s t (α - ↑x)) /
          ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) := by ring
    _ = a ^ ((n : ℂ) * (α - n)) *
        ((∏ x ∈ Finset.range n, genFib s t (α - ↑x)) /
          ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) := by
      rw [← Complex.cpow_sub _ _ ha, sum_sub_range_eq]

/-- Proposition 1 (`prop_fibo_def`, line 220) at integer orders $m \in \mathbb{N}$ for ALL
nonzero $a \in \mathbb{C}$ when $s^2 + 4t \ne 0$. -/
theorem fibonomial_scale_natCast {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (m n : ℕ) :
    fibonomial (a * s) (a ^ 2 * t) m n =
      a ^ ((n : ℂ) * ((m : ℂ) - n)) * fibonomial s t m n := by
  by_cases hnm : m < n
  · rw [fibonomial_nat_of_lt _ _ hnm, fibonomial_nat_of_lt _ _ hnm, mul_zero]
  · have hle : n ≤ m := Nat.le_of_not_lt hnm
    simp only [fibonomial_def, genFibFactorial_def]
    have hnum : (∏ j ∈ Finset.range n, genFib (a * s) (a ^ 2 * t) ((m : ℂ) - j)) =
        a ^ (∑ j ∈ Finset.range n, ((m : ℂ) - j - 1)) *
          ∏ j ∈ Finset.range n, genFib s t ((m : ℂ) - j) := by
      have hterm : ∀ j ∈ Finset.range n,
          genFib (a * s) (a ^ 2 * t) ((m : ℂ) - j) =
            a ^ ((m : ℂ) - j - 1) * genFib s t ((m : ℂ) - j) := by
        intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        have hsub : ((m - j : ℕ) : ℂ) = (m : ℂ) - j := Nat.cast_sub (by omega)
        rw [← hsub, genFib_scale_natCast hd ha (m - j)]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
        prod_cpow_eq_cpow_sum ha (fun j : ℕ => (m : ℂ) - j - 1) n]
    have hden : (∏ j ∈ Finset.range n, genFib (a * s) (a ^ 2 * t) ((j : ℂ) + 1)) =
        a ^ (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1)) *
          ∏ j ∈ Finset.range n, genFib s t ((j : ℂ) + 1) := by
      have hterm : ∀ j ∈ Finset.range n,
          genFib (a * s) (a ^ 2 * t) ((j : ℂ) + 1) =
            a ^ ((j : ℂ) + 1 - 1) * genFib s t ((j : ℂ) + 1) := by
        intro j _
        have hadd : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by push_cast; rfl
        rw [← hadd, genFib_scale_natCast hd ha (j + 1)]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
        prod_cpow_eq_cpow_sum ha (fun j : ℕ => (j : ℂ) + 1 - 1) n]
    rw [hnum, hden]
    calc
      (a ^ (∑ j ∈ Finset.range n, ((m : ℂ) - j - 1)) *
            ∏ x ∈ Finset.range n, genFib s t ((m : ℂ) - ↑x)) /
          (a ^ (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1)) *
            ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) =
        (a ^ (∑ j ∈ Finset.range n, ((m : ℂ) - j - 1)) /
            a ^ (∑ j ∈ Finset.range n, ((j : ℂ) + 1 - 1))) *
          ((∏ x ∈ Finset.range n, genFib s t ((m : ℂ) - ↑x)) /
            ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) := by ring
      _ = a ^ ((n : ℂ) * ((m : ℂ) - n)) *
          ((∏ x ∈ Finset.range n, genFib s t ((m : ℂ) - ↑x)) /
            ∏ x ∈ Finset.range n, genFib s t (↑x + 1)) := by
        rw [← Complex.cpow_sub _ _ ha, sum_sub_range_eq]

private lemma sum_neg_add_eq (α : ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range k, -(α + j)) = -α * k - (k.choose 2 : ℕ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    push_cast
    ring

/-- Proposition 2 (`prop_neg_bino`, line 237): negative-index reflection
$\fibonomial{-\alpha}{k}_{s,t} = (-1)^k (-t)^{-\alpha k - \binom{k}{2}}
\fibonomial{\alpha + k - 1}{k}_{s,t}$. -/
theorem fibonomial_neg {s t : ℂ} (ht : t ≠ 0)
    (harg : -Real.pi < (phi s t).arg + (phi' s t).arg ∧
      (phi s t).arg + (phi' s t).arg ≤ Real.pi) (α : ℂ) (k : ℕ) :
    fibonomial s t (-α) k =
      (-1 : ℂ) ^ k * (-t) ^ (-α * k - (k.choose 2 : ℕ)) *
        fibonomial s t (α + k - 1) k := by
  have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
  simp only [fibonomial_def]
  have hterm : ∀ j ∈ Finset.range k,
      genFib s t (-α - j) = (-1 : ℂ) * (-t) ^ (-(α + j)) * genFib s t (α + j) := by
    intro j _
    have heq : -α - (j : ℂ) = -(α + j) := by ring
    rw [heq, genFib_neg ht harg (α + j)]
    ring
  have hpow : (∏ j ∈ Finset.range k, (-t) ^ (-(α + j))) =
      (-t) ^ (-α * k - (k.choose 2 : ℕ)) := by
    rw [prod_cpow_eq_cpow_sum hnt (fun j : ℕ => -(α + j)) k, sum_neg_add_eq]
  have href : (∏ j ∈ Finset.range k, genFib s t (α + j)) =
      ∏ j ∈ Finset.range k, genFib s t (α + k - 1 - j) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsub : ((k - 1 - j : ℕ) : ℂ) = (k : ℂ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [hsub]
    congr 1
    ring
  have hprod : (∏ j ∈ Finset.range k, genFib s t (-α - j)) =
      (-1 : ℂ) ^ k * (-t) ^ (-α * k - (k.choose 2 : ℕ)) *
        ∏ j ∈ Finset.range k, genFib s t (α + k - 1 - j) := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, hpow, href]
  rw [hprod, mul_div_assoc]

end

end Papers.arxiv_2306_07431
