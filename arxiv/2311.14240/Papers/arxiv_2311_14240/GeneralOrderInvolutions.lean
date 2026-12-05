module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anitha G, P Vanchinathan, "Involutary
   pemutations over finite fields given by trinomials and quadrinomials", arXiv:2311.14240v1,
   https://arxiv.org/abs/2311.14240v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14240.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Dual $2d$-Term Involutory Polynomials in Arbitrary Characteristic

This module formalizes the first part of Section 4 (`\label{t5}`, `\label{t6}`, the duality
remark, and Examples 4.1–4.2) of Anitha G and P Vanchinathan, *Involutary pemutations over finite
fields given by trinomials and quadrinomials* (`arXiv:2311.14240v1`):

1. **First $2d$-term involution (`dualInvolutionPoly1`, Theorem 4 / `\label{t5}`)**:
   for a finite field $F$ of arbitrary characteristic (including characteristic $2$) with
   $|F| - 1 = m d$ and $m \ge 2$, the polynomial
   $h_1(X) = m \sum_{i=0}^{d-1} (X^{im+1} - X^{(d-i)m - 1}) + X$ sends $0 \mapsto 0$,
   $x \mapsto x^{-1}$ for $x \in \mu_m := \{a \in F : a^m = 1\}$, and $x \mapsto x$ for
   $x \notin \mu_m$, hence is an involutory permutation polynomial over $F$.
2. **Dual $2d$-term involution (`dualInvolutionPoly2`, Theorem 5 / `\label{t6}`)**:
   under the same hypotheses,
   $h_2(X) = X^{dm - 1} + m \sum_{i=0}^{d-1} (X^{(d-i)m - 1} - X^{im + 1})$ sends $0 \mapsto 0$,
   $x \mapsto x$ for $x \in \mu_m$, and $x \mapsto x^{-1}$ for $x \in F^\times \setminus \mu_m$,
   hence is an involutory permutation polynomial over $F$.
3. **Duality properties and Examples 4.1 & 4.2**:
   complementary inversion behavior on $\mu_m$ versus $F^\times \setminus \mu_m$, the reciprocal
   identity $h_2(x) = x^{dm - 1} h_1(x^{-1})$ for $x \neq 0$, the Sophie Germain prime family
   ($d = 2, m = (q - 1)/2$, including $q = 23$), and the characteristic-$2$ five-term family
   ($q = 2^{2n}, n > 1, d = 3, m = (q - 1)/3$).

## Main declarations

- `rootsOfUnitySet`, `mem_rootsOfUnitySet_iff`: the $m$-th roots of unity $\mu_m \subseteq F$.
- `dualInvolutionPoly1`, `dualInvolutionPoly1_def`, `dualInvolutionPoly2`,
  `dualInvolutionPoly2_def`: the dual $2d$-term polynomials $h_1$ and $h_2$.
- `eval_dualInvolutionPoly1_of_zero`, `eval_dualInvolutionPoly1_of_mem_rootsOfUnitySet`,
  `eval_dualInvolutionPoly1_of_notMem_rootsOfUnitySet`, `isInvolutivePoly_dualInvolutionPoly1`,
  `isPermutation_dualInvolutionPoly1`: piecewise evaluation and involutivity of $h_1$
  (`\label{t5}`, with $m \ge 2$).
- `eval_dualInvolutionPoly2_of_zero`, `eval_dualInvolutionPoly2_of_mem_rootsOfUnitySet`,
  `eval_dualInvolutionPoly2_of_notMem_rootsOfUnitySet`, `isInvolutivePoly_dualInvolutionPoly2`,
  `isPermutation_dualInvolutionPoly2`: piecewise evaluation and involutivity of $h_2$
  (`\label{t6}`, with $m \ge 2$).
- `eval_dualInvolutionPoly2_eq_pow_mul_eval_dualInvolutionPoly1_inv`,
  `example4_1_dualInvolutionPoly1`, `example4_1_dualInvolutionPoly2`,
  `example4_2_dualInvolutionPoly1`, `example4_2_dualInvolutionPoly2`: reciprocal duality and
  the two worked examples of Section 4.

## Source correspondence

- `main.tex`:
  - Section 4, Theorem 4 (`\label{t5}`, lines 315–347): `rootsOfUnitySet`,
    `dualInvolutionPoly1`, `isInvolutivePoly_dualInvolutionPoly1`.
  - Section 4, Theorem 5 (`\label{t6}`, lines 349–364): `dualInvolutionPoly2`,
    `isInvolutivePoly_dualInvolutionPoly2`.
  - Section 4, Remark (lines 368–381):
    `eval_dualInvolutionPoly2_eq_pow_mul_eval_dualInvolutionPoly1_inv`.
  - Section 4, Examples 4.1–4.2 (lines 382–403): `example4_1_dualInvolutionPoly1`,
    `example4_1_dualInvolutionPoly2`, `example4_2_dualInvolutionPoly1`,
    `example4_2_dualInvolutionPoly2`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2311_14240

section Definitions

variable (F : Type*) [Field F]

/-- The set $\mu_m := \{a \in F : a^m = 1\}$ of $m$-th roots of unity in $F$ (line 315). -/
def rootsOfUnitySet (m : ℕ) : Set F :=
  {a : F | a ^ m = 1}

/-- Membership characterization for `rootsOfUnitySet`. -/
@[simp, grind =]
theorem mem_rootsOfUnitySet_iff {m : ℕ} {a : F} :
    a ∈ rootsOfUnitySet F m ↔ a ^ m = 1 :=
  Iff.rfl

/-- The polynomial $h_1(X) = m \sum_{i=0}^{d-1} (X^{im + 1} - X^{(d - i)m - 1}) + X$ of
Theorem 4 (`\label{t5}`). -/
noncomputable def dualInvolutionPoly1 (m d : ℕ) : F[X] :=
  C (m : F) * ∑ i ∈ Finset.range d, (X ^ (i * m + 1) - X ^ ((d - i) * m - 1)) + X

/-- Definitional unfolding of `dualInvolutionPoly1`. -/
theorem dualInvolutionPoly1_def (m d : ℕ) :
    dualInvolutionPoly1 F m d =
      C (m : F) * ∑ i ∈ Finset.range d, (X ^ (i * m + 1) - X ^ ((d - i) * m - 1)) + X :=
  rfl

/-- The dual polynomial $h_2(X) = X^{dm - 1} + m \sum_{i=0}^{d-1} (X^{(d - i)m - 1} - X^{im + 1})$
of Theorem 5 (`\label{t6}`). -/
noncomputable def dualInvolutionPoly2 (m d : ℕ) : F[X] :=
  X ^ (d * m - 1) +
    C (m : F) * ∑ i ∈ Finset.range d, (X ^ ((d - i) * m - 1) - X ^ (i * m + 1))

/-- Definitional unfolding of `dualInvolutionPoly2`. -/
theorem dualInvolutionPoly2_def (m d : ℕ) :
    dualInvolutionPoly2 F m d =
      X ^ (d * m - 1) +
        C (m : F) * ∑ i ∈ Finset.range d, (X ^ ((d - i) * m - 1) - X ^ (i * m + 1)) :=
  rfl

end Definitions

section Proofs

variable {F : Type*} [Field F] [Finite F]

private lemma natCard_cast_eq_zero :
    (Nat.card F : F) = 0 := by
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  simp

omit [Finite F] in
private lemma eval_range_sum (x : F) (d : ℕ) (f : ℕ → F[X]) :
    (∑ i ∈ Finset.range d, f i).eval x = ∑ i ∈ Finset.range d, (f i).eval x := by
  induction d with
  | zero => simp
  | succ d ih => simp [Finset.sum_range_succ, ih]

private lemma cast_m_mul_d_eq_neg_one {m d : ℕ} (hmd : m * d = Nat.card F - 1) :
    (m : F) * (d : F) = -1 := by
  have hpos : 0 < Nat.card F := Nat.card_pos
  have hcard : (Nat.card F : F) = 0 := natCard_cast_eq_zero
  have hsum : (m * d + 1 : ℕ) = Nat.card F := by omega
  have hcast : ((m * d + 1 : ℕ) : F) = 0 := by rw [hsum, hcard]
  push_cast at hcast
  linear_combination hcast

private lemma sum_dual_terms_factor {m d : ℕ} (hmd : m * d = Nat.card F - 1)
    {b : F} (hb : b ≠ 0) :
    (∑ i ∈ Finset.range d, (b ^ (i * m + 1) - b ^ ((d - i) * m - 1))) =
      (b - b⁻¹) * ∑ i ∈ Finset.range d, (b ^ m) ^ i := by
  have : Fintype F := Fintype.ofFinite F
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := Finite.one_lt_card (α := F)
      omega
    · exact hm
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have := Finite.one_lt_card (α := F)
      omega
    · exact hd
  have hbm_pow_d : (b ^ m) ^ d = 1 := by
    rw [← pow_mul, hmd, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hterm1 : ∀ i ∈ Finset.range d, b ^ (i * m + 1) = b * (b ^ m) ^ i := by
    intro i _
    rw [pow_add, pow_one, mul_comm i m, pow_mul, mul_comm]
  have hterm2 : ∀ i ∈ Finset.range d, b ^ ((d - i) * m - 1) = b⁻¹ * (b ^ m) ^ (d - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hge : 1 ≤ (d - i) * m := Nat.mul_pos (by omega) hm_pos
    have hmul : b * b ^ ((d - i) * m - 1) = (b ^ m) ^ (d - i) := by
      calc
        b * b ^ ((d - i) * m - 1) = b ^ (1 + ((d - i) * m - 1)) := by rw [pow_add, pow_one]
        _ = b ^ ((d - i) * m) := by congr 1; omega
        _ = (b ^ m) ^ (d - i) := by rw [mul_comm (d - i) m, pow_mul]
    calc
      b ^ ((d - i) * m - 1) = b⁻¹ * (b * b ^ ((d - i) * m - 1)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      _ = b⁻¹ * (b ^ m) ^ (d - i) := by rw [hmul]
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_eq :
      (∑ i ∈ Finset.range d, (b ^ m) ^ (d - i)) = ∑ i ∈ Finset.range d, (b ^ m) ^ i := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hrefl :
        (∑ x ∈ Finset.range d', (b ^ m) ^ (d' + 1 - (x + 1))) =
          ∑ x ∈ Finset.range d', (b ^ m) ^ (x + 1) := by
      have h1 :
          (∑ x ∈ Finset.range d', (b ^ m) ^ (d' - x)) =
            ∑ x ∈ Finset.range d', (b ^ m) ^ (x + 1) := by
        have hr := Finset.sum_range_reflect (fun x ↦ (b ^ m) ^ (x + 1)) d'
        refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans hr
        rw [Finset.mem_range] at hx
        congr 1
        omega
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans h1
      congr 1
      omega
    simp only [Nat.sub_zero, hbm_pow_d, hrefl]
    have hshift :
        (∑ x ∈ Finset.range d', (b ^ m) ^ (x + 1)) + 1 =
          (∑ x ∈ Finset.range d', (b ^ m) ^ x) + (b ^ m) ^ d' := by
      calc
        (∑ x ∈ Finset.range d', (b ^ m) ^ (x + 1)) + 1
            = (∑ x ∈ Finset.range d', (b ^ m) ^ (x + 1)) + (b ^ m) ^ 0 := by rw [pow_zero]
        _ = ∑ x ∈ Finset.range (d' + 1), (b ^ m) ^ x :=
            (Finset.sum_range_succ' (fun x ↦ (b ^ m) ^ x) d').symm
        _ = (∑ x ∈ Finset.range d', (b ^ m) ^ x) + (b ^ m) ^ d' :=
            Finset.sum_range_succ (fun x ↦ (b ^ m) ^ x) d'
    exact hshift
  rw [hsum_eq]
  ring

omit [Finite F] in
/-- Evaluation of `dualInvolutionPoly1` at `0` when $m \ge 2$. -/
theorem eval_dualInvolutionPoly1_of_zero {m d : ℕ} (hm : 2 ≤ m) :
    (dualInvolutionPoly1 F m d).eval 0 = 0 := by
  rw [dualInvolutionPoly1_def]
  simp only [eval_add, eval_mul, eval_C, eval_range_sum, eval_sub, eval_pow, eval_X]
  have hsum :
      (∑ i ∈ Finset.range d, ((0 : F) ^ (i * m + 1) - (0 : F) ^ ((d - i) * m - 1))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h2 : (d - i) * m - 1 ≠ 0 := by
      have hge : 2 ≤ (d - i) * m := le_trans hm (Nat.le_mul_of_pos_left m (by omega))
      omega
    simp [h2]
  rw [hsum, mul_zero, zero_add]

/-- Evaluation of `dualInvolutionPoly1` on $b \in \mu_m$ ($b \neq 0$): $h_1(b) = b^{-1}$. -/
theorem eval_dualInvolutionPoly1_of_mem_rootsOfUnitySet {m d : ℕ}
    (hmd : m * d = Nat.card F - 1) {b : F} (hb : b ≠ 0) (hmu : b ∈ rootsOfUnitySet F m) :
    (dualInvolutionPoly1 F m d).eval b = b⁻¹ := by
  rw [dualInvolutionPoly1_def]
  simp only [eval_add, eval_mul, eval_C, eval_range_sum, eval_sub, eval_pow, eval_X]
  rw [sum_dual_terms_factor hmd hb]
  rw [mem_rootsOfUnitySet_iff] at hmu
  simp only [hmu, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hneg1 := cast_m_mul_d_eq_neg_one (F := F) hmd
  calc
    (m : F) * ((b - b⁻¹) * (d : F)) + b
        = ((m : F) * (d : F)) * (b - b⁻¹) + b := by ring
    _ = -1 * (b - b⁻¹) + b := by rw [hneg1]
    _ = b⁻¹ := by ring

/-- Evaluation of `dualInvolutionPoly1` on $b \notin \mu_m$ ($b \neq 0$): $h_1(b) = b$. -/
theorem eval_dualInvolutionPoly1_of_notMem_rootsOfUnitySet {m d : ℕ}
    (hmd : m * d = Nat.card F - 1) {b : F} (hb : b ≠ 0) (hmu : b ∉ rootsOfUnitySet F m) :
    (dualInvolutionPoly1 F m d).eval b = b := by
  have : Fintype F := Fintype.ofFinite F
  rw [dualInvolutionPoly1_def]
  simp only [eval_add, eval_mul, eval_C, eval_range_sum, eval_sub, eval_pow, eval_X]
  rw [sum_dual_terms_factor hmd hb]
  rw [mem_rootsOfUnitySet_iff] at hmu
  have hbm_pow_d : (b ^ m) ^ d = 1 := by
    rw [← pow_mul, hmd, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hgeom : (∑ i ∈ Finset.range d, (b ^ m) ^ i) * (b ^ m - 1) = 0 := by
    rw [geom_sum_mul, hbm_pow_d, sub_self]
  have hsum0 : (∑ i ∈ Finset.range d, (b ^ m) ^ i) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hmu)
  rw [hsum0, mul_zero, mul_zero, zero_add]

/-- **Theorem 4 (`\label{t5}`)**: Over a finite field $F$ of arbitrary characteristic with
$|F| - 1 = m d$ and $m \ge 2$, the polynomial `dualInvolutionPoly1 F m d` is an involution on $F$.
-/
theorem isInvolutivePoly_dualInvolutionPoly1 {m d : ℕ} (hm : 2 ≤ m)
    (hmd : m * d = Nat.card F - 1) :
    IsInvolutivePoly (dualInvolutionPoly1 F m d) := by
  intro x
  dsimp only
  by_cases hx : x = 0
  · subst hx
    rw [eval_dualInvolutionPoly1_of_zero hm, eval_dualInvolutionPoly1_of_zero hm]
  · by_cases hmu : x ∈ rootsOfUnitySet F m
    · rw [eval_dualInvolutionPoly1_of_mem_rootsOfUnitySet hmd hx hmu]
      have hinv_mu : x⁻¹ ∈ rootsOfUnitySet F m := by
        rw [mem_rootsOfUnitySet_iff, inv_pow, (mem_rootsOfUnitySet_iff (F := F)).mp hmu, inv_one]
      rw [eval_dualInvolutionPoly1_of_mem_rootsOfUnitySet hmd (inv_ne_zero hx) hinv_mu, inv_inv]
    · rw [eval_dualInvolutionPoly1_of_notMem_rootsOfUnitySet hmd hx hmu,
        eval_dualInvolutionPoly1_of_notMem_rootsOfUnitySet hmd hx hmu]

/-- **Theorem 4 (`\label{t5}`)**: `dualInvolutionPoly1 F m d` is a permutation polynomial over $F$
when $m \ge 2$ and $m d = |F| - 1$. -/
theorem isPermutation_dualInvolutionPoly1 {m d : ℕ} (hm : 2 ≤ m)
    (hmd : m * d = Nat.card F - 1) :
    (dualInvolutionPoly1 F m d).IsPermutation :=
  (isInvolutivePoly_dualInvolutionPoly1 hm hmd).isPermutation

/-- Evaluation of `dualInvolutionPoly2` at `0` when $m \ge 2$ and $m d = |F| - 1$. -/
theorem eval_dualInvolutionPoly2_of_zero {m d : ℕ} (hm : 2 ≤ m)
    (hmd : m * d = Nat.card F - 1) :
    (dualInvolutionPoly2 F m d).eval 0 = 0 := by
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have := Finite.one_lt_card (α := F)
      omega
    · exact hd
  have hdm : d * m - 1 ≠ 0 := by
    have hge : 2 ≤ d * m := le_trans hm (Nat.le_mul_of_pos_left m hd_pos)
    omega
  rw [dualInvolutionPoly2_def]
  simp only [eval_add, eval_mul, eval_C, eval_range_sum, eval_sub, eval_pow, eval_X]
  have hsum :
      (∑ i ∈ Finset.range d, ((0 : F) ^ ((d - i) * m - 1) - (0 : F) ^ (i * m + 1))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h2 : (d - i) * m - 1 ≠ 0 := by
      have hge : 2 ≤ (d - i) * m := le_trans hm (Nat.le_mul_of_pos_left m (by omega))
      omega
    simp [h2]
  rw [zero_pow hdm, hsum, mul_zero, add_zero]

private lemma pow_d_mul_m_sub_one_eq_inv {m d : ℕ} (hmd : m * d = Nat.card F - 1)
    {b : F} (hb : b ≠ 0) :
    b ^ (d * m - 1) = b⁻¹ := by
  have : Fintype F := Fintype.ofFinite F
  have hpos : 0 < Nat.card F := Nat.card_pos
  have hdm_eq : d * m = Nat.card F - 1 := by linarith [mul_comm d m]
  have hge : 1 ≤ d * m := by
    have := Finite.one_lt_card (α := F)
    omega
  have hmul : b * b ^ (d * m - 1) = 1 := by
    calc
      b * b ^ (d * m - 1) = b ^ (1 + (d * m - 1)) := by rw [pow_add, pow_one]
      _ = b ^ (Fintype.card F - 1) := by
            rw [← Nat.card_eq_fintype_card]
            congr 1
            omega
      _ = 1 := FiniteField.pow_card_sub_one_eq_one b hb
  calc
    b ^ (d * m - 1) = b⁻¹ * (b * b ^ (d * m - 1)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
    _ = b⁻¹ := by rw [hmul, mul_one]

/-- Evaluation of `dualInvolutionPoly2` on $b \in \mu_m$ ($b \neq 0$): $h_2(b) = b$. -/
theorem eval_dualInvolutionPoly2_of_mem_rootsOfUnitySet {m d : ℕ}
    (hmd : m * d = Nat.card F - 1) {b : F} (hb : b ≠ 0) (hmu : b ∈ rootsOfUnitySet F m) :
    (dualInvolutionPoly2 F m d).eval b = b := by
  rw [dualInvolutionPoly2_def]
  simp only [eval_add, eval_mul, eval_C, eval_range_sum, eval_sub, eval_pow, eval_X]
  have hsub :
      (∑ i ∈ Finset.range d, (b ^ ((d - i) * m - 1) - b ^ (i * m + 1))) =
        -(∑ i ∈ Finset.range d, (b ^ (i * m + 1) - b ^ ((d - i) * m - 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub, sum_dual_terms_factor hmd hb, pow_d_mul_m_sub_one_eq_inv hmd hb]
  rw [mem_rootsOfUnitySet_iff] at hmu
  simp only [hmu, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hneg1 := cast_m_mul_d_eq_neg_one (F := F) hmd
  calc
    b⁻¹ + (m : F) * -((b - b⁻¹) * (d : F))
        = b⁻¹ - ((m : F) * (d : F)) * (b - b⁻¹) := by ring
    _ = b⁻¹ - -1 * (b - b⁻¹) := by rw [hneg1]
    _ = b := by ring

/-- Evaluation of `dualInvolutionPoly2` on $b \notin \mu_m$ ($b \neq 0$): $h_2(b) = b^{-1}$. -/
theorem eval_dualInvolutionPoly2_of_notMem_rootsOfUnitySet {m d : ℕ}
    (hmd : m * d = Nat.card F - 1) {b : F} (hb : b ≠ 0) (hmu : b ∉ rootsOfUnitySet F m) :
    (dualInvolutionPoly2 F m d).eval b = b⁻¹ := by
  have : Fintype F := Fintype.ofFinite F
  rw [dualInvolutionPoly2_def]
  simp only [eval_add, eval_mul, eval_C, eval_range_sum, eval_sub, eval_pow, eval_X]
  have hsub :
      (∑ i ∈ Finset.range d, (b ^ ((d - i) * m - 1) - b ^ (i * m + 1))) =
        -(∑ i ∈ Finset.range d, (b ^ (i * m + 1) - b ^ ((d - i) * m - 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub, sum_dual_terms_factor hmd hb, pow_d_mul_m_sub_one_eq_inv hmd hb]
  rw [mem_rootsOfUnitySet_iff] at hmu
  have hbm_pow_d : (b ^ m) ^ d = 1 := by
    rw [← pow_mul, hmd, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one b hb
  have hgeom : (∑ i ∈ Finset.range d, (b ^ m) ^ i) * (b ^ m - 1) = 0 := by
    rw [geom_sum_mul, hbm_pow_d, sub_self]
  have hsum0 : (∑ i ∈ Finset.range d, (b ^ m) ^ i) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hmu)
  rw [hsum0, mul_zero, neg_zero, mul_zero, add_zero]

/-- **Theorem 5 (`\label{t6}`)**: Over a finite field $F$ of arbitrary characteristic with
$|F| - 1 = m d$ and $m \ge 2$, the dual polynomial `dualInvolutionPoly2 F m d` is an involution
on $F$. -/
theorem isInvolutivePoly_dualInvolutionPoly2 {m d : ℕ} (hm : 2 ≤ m)
    (hmd : m * d = Nat.card F - 1) :
    IsInvolutivePoly (dualInvolutionPoly2 F m d) := by
  intro x
  dsimp only
  by_cases hx : x = 0
  · subst hx
    rw [eval_dualInvolutionPoly2_of_zero hm hmd, eval_dualInvolutionPoly2_of_zero hm hmd]
  · by_cases hmu : x ∈ rootsOfUnitySet F m
    · rw [eval_dualInvolutionPoly2_of_mem_rootsOfUnitySet hmd hx hmu,
        eval_dualInvolutionPoly2_of_mem_rootsOfUnitySet hmd hx hmu]
    · rw [eval_dualInvolutionPoly2_of_notMem_rootsOfUnitySet hmd hx hmu]
      have hinv_mu : x⁻¹ ∉ rootsOfUnitySet F m := by
        intro hinv
        rw [mem_rootsOfUnitySet_iff, inv_pow, inv_eq_one] at hinv
        exact hmu hinv
      rw [eval_dualInvolutionPoly2_of_notMem_rootsOfUnitySet hmd (inv_ne_zero hx) hinv_mu, inv_inv]

/-- **Theorem 5 (`\label{t6}`)**: `dualInvolutionPoly2 F m d` is a permutation polynomial over $F$
when $m \ge 2$ and $m d = |F| - 1$. -/
theorem isPermutation_dualInvolutionPoly2 {m d : ℕ} (hm : 2 ≤ m)
    (hmd : m * d = Nat.card F - 1) :
    (dualInvolutionPoly2 F m d).IsPermutation :=
  (isInvolutivePoly_dualInvolutionPoly2 hm hmd).isPermutation

/-- **Section 4 Remark (ii) (lines 377–381)**: For $x \neq 0$, $h_2$ is the reciprocal polynomial
of $h_1$ of degree $dm$: $h_2(x) = x^{dm} h_1(x^{-1})$. -/
theorem eval_dualInvolutionPoly2_eq_pow_mul_eval_dualInvolutionPoly1_inv {m d : ℕ}
    (hmd : m * d = Nat.card F - 1) {x : F} (hx : x ≠ 0) :
    (dualInvolutionPoly2 F m d).eval x =
      x ^ (d * m) * (dualInvolutionPoly1 F m d).eval x⁻¹ := by
  have : Fintype F := Fintype.ofFinite F
  have hxdm : x ^ (d * m) = 1 := by
    rw [mul_comm d m, hmd, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  rw [hxdm, one_mul]
  by_cases hmu : x ∈ rootsOfUnitySet F m
  · have hinv_mu : x⁻¹ ∈ rootsOfUnitySet F m := by
      rw [mem_rootsOfUnitySet_iff, inv_pow, (mem_rootsOfUnitySet_iff (F := F)).mp hmu, inv_one]
    rw [eval_dualInvolutionPoly2_of_mem_rootsOfUnitySet hmd hx hmu,
      eval_dualInvolutionPoly1_of_mem_rootsOfUnitySet hmd (inv_ne_zero hx) hinv_mu, inv_inv]
  · have hinv_mu : x⁻¹ ∉ rootsOfUnitySet F m := by
      intro hinv
      rw [mem_rootsOfUnitySet_iff, inv_pow, inv_eq_one] at hinv
      exact hmu hinv
    rw [eval_dualInvolutionPoly2_of_notMem_rootsOfUnitySet hmd hx hmu,
      eval_dualInvolutionPoly1_of_notMem_rootsOfUnitySet hmd (inv_ne_zero hx) hinv_mu]

/-- **Section 4, Example 4.1 (lines 382–388)**: For a finite field $F$ with $|F| = 2m + 1$ and
$m \ge 2$ (such as a Sophie Germain prime $q = 2p + 1$, $m = p = (q - 1)/2$, $d = 2$),
`dualInvolutionPoly1 F m 2` simplifies to the quadrinomial
$(m+1)X^{2m-1} + m X^{m+1} + (m+1)X^{m-1} + (m+1)X$ and is an involution. -/
theorem example4_1_dualInvolutionPoly1 {m : ℕ} (hm : 2 ≤ m)
    (hq : Nat.card F = 2 * m + 1) :
    dualInvolutionPoly1 F m 2 =
        C ((m : F) + 1) * X ^ (2 * m - 1) + C (m : F) * X ^ (m + 1) +
          C ((m : F) + 1) * X ^ (m - 1) + C ((m : F) + 1) * X ∧
      IsInvolutivePoly (dualInvolutionPoly1 F m 2) := by
  have hmd : m * 2 = Nat.card F - 1 := by omega
  have hcard : (Nat.card F : F) = 0 := natCard_cast_eq_zero (F := F)
  have hm_neg : -(m : F) = (m : F) + 1 := by
    have hcast : ((2 * m + 1 : ℕ) : F) = 0 := by rw [← hq, hcard]
    push_cast at hcast
    linear_combination -hcast
  refine ⟨?_, isInvolutivePoly_dualInvolutionPoly1 hm hmd⟩
  rw [dualInvolutionPoly1_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, zero_add, Nat.sub_zero, one_mul, pow_one]
  have h2m : 2 * m - 1 = m * 2 - 1 := by omega
  have h1m : (2 - 1) * m - 1 = m - 1 := by omega
  rw [h2m, h1m]
  calc
    C (m : F) * (X - X ^ (m * 2 - 1) + (X ^ (m + 1) - X ^ (m - 1))) + X
        = C (-(m : F)) * X ^ (m * 2 - 1) + C (m : F) * X ^ (m + 1) +
            C (-(m : F)) * X ^ (m - 1) + C ((m : F) + 1) * X := by
          simp only [map_neg, map_add, map_one]
          ring
    _ = C ((m : F) + 1) * X ^ (m * 2 - 1) + C (m : F) * X ^ (m + 1) +
          C ((m : F) + 1) * X ^ (m - 1) + C ((m : F) + 1) * X := by
          rw [hm_neg]

/-- **Section 4, Example 4.1 (lines 382–388)**: Under the same hypotheses ($|F| = 2m + 1$,
$m \ge 2$), `dualInvolutionPoly2 F m 2` simplifies to the dual quadrinomial
$(m+1)X^{2m-1} + (m+1)X^{m+1} + m X^{m-1} + (m+1)X$ and is an involution. -/
theorem example4_1_dualInvolutionPoly2 {m : ℕ} (hm : 2 ≤ m)
    (hq : Nat.card F = 2 * m + 1) :
    dualInvolutionPoly2 F m 2 =
        C ((m : F) + 1) * X ^ (2 * m - 1) + C ((m : F) + 1) * X ^ (m + 1) +
          C (m : F) * X ^ (m - 1) + C ((m : F) + 1) * X ∧
      IsInvolutivePoly (dualInvolutionPoly2 F m 2) := by
  have hmd : m * 2 = Nat.card F - 1 := by omega
  have hcard : (Nat.card F : F) = 0 := natCard_cast_eq_zero (F := F)
  have hm_neg : -(m : F) = (m : F) + 1 := by
    have hcast : ((2 * m + 1 : ℕ) : F) = 0 := by rw [← hq, hcard]
    push_cast at hcast
    linear_combination -hcast
  refine ⟨?_, isInvolutivePoly_dualInvolutionPoly2 hm hmd⟩
  rw [dualInvolutionPoly2_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, zero_add, Nat.sub_zero, one_mul, pow_one]
  have h2m : 2 * m - 1 = m * 2 - 1 := by omega
  have h1m : (2 - 1) * m - 1 = m - 1 := by omega
  rw [h2m, h1m]
  calc
    X ^ (m * 2 - 1) + C (m : F) * (X ^ (m * 2 - 1) - X + (X ^ (m - 1) - X ^ (m + 1)))
        = C ((m : F) + 1) * X ^ (m * 2 - 1) + C (-(m : F)) * X ^ (m + 1) +
            C (m : F) * X ^ (m - 1) + C (-(m : F)) * X := by
          simp only [map_neg, map_add, map_one]
          ring
    _ = C ((m : F) + 1) * X ^ (m * 2 - 1) + C ((m : F) + 1) * X ^ (m + 1) +
          C (m : F) * X ^ (m - 1) + C ((m : F) + 1) * X := by
          rw [hm_neg]

/-- **Section 4, Example 4.2 (lines 395–403)**: Over a finite field $F$ of characteristic $2$
with $|F| = 3m + 1$ and $m \ge 2$ (such as $|F| = 2^{2n}$ with $n > 1$ and $m = (|F| - 1)/3$),
`dualInvolutionPoly1 F m 3` simplifies to the $5$-term involution
$X^{3m-1} + X^{2m+1} + X^{2m-1} + X^{m+1} + X^{m-1}$. -/
theorem example4_2_dualInvolutionPoly1 (hchar : ringChar F = 2) {m : ℕ} (hm : 2 ≤ m)
    (hq : Nat.card F = 3 * m + 1) :
    dualInvolutionPoly1 F m 3 =
        X ^ (3 * m - 1) + X ^ (2 * m + 1) + X ^ (2 * m - 1) + X ^ (m + 1) + X ^ (m - 1) ∧
      IsInvolutivePoly (dualInvolutionPoly1 F m 3) := by
  have hmd : m * 3 = Nat.card F - 1 := by omega
  have h2zero : (2 : F) = 0 := by
    have h := (ringChar.spec F 2).mpr (by rw [hchar])
    simpa using h
  have hcard : (Nat.card F : F) = 0 := natCard_cast_eq_zero (F := F)
  have hm_one : (m : F) = 1 := by
    have hcast : ((3 * m + 1 : ℕ) : F) = 0 := by rw [← hq, hcard]
    push_cast at hcast
    linear_combination hcast - (m : F) * h2zero - h2zero
  refine ⟨?_, isInvolutivePoly_dualInvolutionPoly1 hm hmd⟩
  rw [dualInvolutionPoly1_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, zero_add, Nat.sub_zero, one_mul, show 3 - 1 = 2 by decide,
    show 3 - 2 = 1 by decide, pow_one]
  rw [hm_one, map_one, one_mul]
  have h2p : ∀ q : F[X], q + q = 0 := fun q ↦ by
    have h2c : (2 : F[X]) = C (2 : F) := map_ofNat C 2
    have hmul : (2 : F[X]) * q = 0 := by rw [h2c, h2zero, map_zero, zero_mul]
    linear_combination hmul
  have hneg : ∀ q : F[X], -q = q := fun q ↦ by
    linear_combination -h2p q
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, hneg]
  calc
    X + X ^ (3 * m - 1) + (X ^ (m + 1) + X ^ (2 * m - 1)) +
        (X ^ (2 * m + 1) + X ^ (m - 1)) + X
      = (X + X) + X ^ (3 * m - 1) + X ^ (2 * m + 1) +
          X ^ (2 * m - 1) + X ^ (m + 1) + X ^ (m - 1) := by
          ring
    _ = X ^ (3 * m - 1) + X ^ (2 * m + 1) + X ^ (2 * m - 1) + X ^ (m + 1) + X ^ (m - 1) := by
          rw [h2p X, zero_add]

/-- **Section 4, Example 4.2 (lines 395–403)**: Under the same hypotheses ($\mathrm{char}(F) = 2$,
$|F| = 3m + 1$, $m \ge 2$), `dualInvolutionPoly2 F m 3` simplifies to the $5$-term involution
$X^{2m+1} + X^{2m-1} + X^{m+1} + X^{m-1} + X$. -/
theorem example4_2_dualInvolutionPoly2 (hchar : ringChar F = 2) {m : ℕ} (hm : 2 ≤ m)
    (hq : Nat.card F = 3 * m + 1) :
    dualInvolutionPoly2 F m 3 =
        X ^ (2 * m + 1) + X ^ (2 * m - 1) + X ^ (m + 1) + X ^ (m - 1) + X ∧
      IsInvolutivePoly (dualInvolutionPoly2 F m 3) := by
  have hmd : m * 3 = Nat.card F - 1 := by omega
  have h2zero : (2 : F) = 0 := by
    have h := (ringChar.spec F 2).mpr (by rw [hchar])
    simpa using h
  have hcard : (Nat.card F : F) = 0 := natCard_cast_eq_zero (F := F)
  have hm_one : (m : F) = 1 := by
    have hcast : ((3 * m + 1 : ℕ) : F) = 0 := by rw [← hq, hcard]
    push_cast at hcast
    linear_combination hcast - (m : F) * h2zero - h2zero
  refine ⟨?_, isInvolutivePoly_dualInvolutionPoly2 hm hmd⟩
  rw [dualInvolutionPoly2_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_mul, zero_add, Nat.sub_zero, one_mul, show 3 - 1 = 2 by decide,
    show 3 - 2 = 1 by decide, pow_one]
  rw [hm_one, map_one, one_mul]
  have h2p : ∀ q : F[X], q + q = 0 := fun q ↦ by
    have h2c : (2 : F[X]) = C (2 : F) := map_ofNat C 2
    have hmul : (2 : F[X]) * q = 0 := by rw [h2c, h2zero, map_zero, zero_mul]
    linear_combination hmul
  have hneg : ∀ q : F[X], -q = q := fun q ↦ by
    linear_combination -h2p q
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg, hneg]
  calc
    X ^ (3 * m - 1) +
        (X ^ (3 * m - 1) + X + (X ^ (2 * m - 1) + X ^ (m + 1)) +
          (X ^ (m - 1) + X ^ (2 * m + 1)))
      = (X ^ (3 * m - 1) + X ^ (3 * m - 1)) +
          X ^ (2 * m + 1) + X ^ (2 * m - 1) + X ^ (m + 1) + X ^ (m - 1) + X := by
          ring
    _ = X ^ (2 * m + 1) + X ^ (2 * m - 1) + X ^ (m + 1) + X ^ (m - 1) + X := by
          rw [h2p _, zero_add]

end Proofs

end Papers.arxiv_2311_14240
