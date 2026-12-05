module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Lu Yan, "Generating functions
   of multiple $t$-star values of general level", arXiv:2305.14031,
   https://arxiv.org/abs/2305.14031, DOI: https://doi.org/10.1016/j.aam.2025.102853. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14031.Defs
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite Generating Functions of Multiple $t$-Star Values of General Level

This module formalizes Section 2 of Li and Yan's paper *Generating functions of multiple
$t$-star values of general level* (`arXiv:2305.14031`):
* **Lemma 2.1** (`lemma_2_1_pos`, `lemma_2_1_alt`): telescoping Pochhammer summation identities;
* **Lemma 2.2** (`lemma_2_2`): alternating Pochhammer weighted sum with $W_{k,l}^\#(\{1\}^c)$;
* **Theorem 2.3** (`theorem_2_3`): explicit formula for the finite generating function
  $D_n(\boldsymbol{c}; \boldsymbol{z})$, proved via summability (`summable_finiteGenFun_term`),
  the depth-$0$ product and partial fraction decomposition (`finiteGenFun_d_zero`,
  `finiteGenFun_d_zero_eq_rhs`), the recurrence eq. (2.10) (`finiteGenFun_recurrence`), and
  induction on $n + d$;
* **Corollary 2.4** (`corollary_2_4`): explicit coefficient formula for
  ${}_n t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})$.

## Main declarations

- `lemma_2_1_pos`, `lemma_2_1_alt`
- `lemma_2_2`
- `summable_finiteGenFun_term`, `finiteGenFun_d_zero`, `finiteGenFun_d_zero_eq_rhs`,
  `finiteGenFun_recurrence`, `theorem_2_3`
- `corollary_2_4`
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Finset

/-! ### Elementary Helpers for Pochhammer Symbols, Sums, and Tuples -/

private def piFinSuccEquiv (α : Type*) (k : ℕ) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext fun i => by cases i using Fin.cases <;> rfl
  right_inv _ := rfl

private theorem finiteGenFun_eq (N a n : ℕ) {d : ℕ} (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) :
    finiteGenFun N a n c z = ∑' b : Fin (d + 1) → ℕ,
      (finiteTStarLevelN N a n (twoBlockList c b) : ℂ) * ∏ i : Fin (d + 1), (z i) ^ (2 * b i) := rfl

private theorem deltaIdx_eq {d : ℕ} (c : Fin d → ℕ) (i : Fin (d + 1)) :
    deltaIdx c i = delta (cExt c i.castSucc) + delta (cExt c i.succ) := rfl

private theorem betaKernel_eq (N a k n : ℕ) : betaKernel N a k n =
    (N : ℝ) * ((ascPochhammer ℝ (n + 1)).eval ((a : ℝ) / N)) ^ 2 /
      (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N)) := rfl

private theorem prevIndex_succ {d k₀ : ℕ} (k : AntitoneChain d k₀) (j : Fin d) :
    prevIndex k j.succ = ((k.1 j.castSucc : ℕ) : ℤ) := rfl

private noncomputable def tildeDLead (N a k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) / ((k.factorial : ℝ) * (N * k + a : ℝ))

private noncomputable def tildeDFac (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ)
    {k₀ : ℕ} (k : AntitoneChain d k₀) (i : Fin (d + 1)) : ℂ :=
  ((-1 : ℂ) ^ ((k.1 i : ℕ) * deltaIdx c i) *
    ((N * (k.1 i : ℕ) + a : ℂ) ^ ((deltaIdx c i : ℤ) - 1)) /
      ((N * (k.1 i : ℕ) + a : ℂ) ^ 2 - (z i) ^ 2)) *
    (wHash N a (prevIndex k i) (k.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1) : ℂ)

private theorem tildeD_eq (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) (k₀ : ℕ) :
    tildeD N a c z k₀ = ∑ k : AntitoneChain d k₀,
      (tildeDLead N a (k.1 (Fin.last d) : ℕ) : ℂ) * ∏ i : Fin (d + 1), tildeDFac N a c z k i := rfl

private theorem tildeDCoef_eq (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) (k₀ : ℕ) :
    tildeDCoef N a c b k₀ = ∑ k : AntitoneChain d k₀, tildeDLead N a (k.1 (Fin.last d) : ℕ) *
      ∏ i : Fin (d + 1), ((-1 : ℝ) ^ ((k.1 i : ℕ) * deltaIdx c i) /
        ((N * (k.1 i : ℕ) + a : ℝ) ^ (2 * b i + 3 - deltaIdx c i))) *
        wHash N a (prevIndex k i) (k.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1) := rfl

private theorem finiteGenFunRHS_eq (N a n : ℕ) {d : ℕ} (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) :
    finiteGenFunRHS N a n c z =
      ∑ k₀ ∈ Finset.range (n + 1), (betaKernel N a k₀ n : ℂ) * tildeD N a c z k₀ := rfl

private theorem finiteCoefRHS_eq (N a n : ℕ) {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    finiteCoefRHS N a n c b =
      ∑ k₀ ∈ Finset.range (n + 1), betaKernel N a k₀ n * tildeDCoef N a c b k₀ := rfl

private theorem nat_pos_of_le {a N : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) : (0 : ℝ) < N := by
  have : 1 ≤ N := le_trans ha haN; positivity

private theorem two_a_div_N_pos {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    (0 : ℝ) < (2 * a : ℝ) / N := by have := nat_pos_of_le ha haN; positivity

private theorem a_div_N_pos {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    (0 : ℝ) < (a : ℝ) / N := by have := nat_pos_of_le ha haN; positivity

private theorem N_mul_add_a_pos (N : ℕ) {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (0 : ℝ) < (N * k + a : ℝ) := by positivity

private theorem sq_sub_sq_ne_zero (N : ℕ) {a : ℕ} (ha : 1 ≤ a) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (N * k + a : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  intro h
  have hnorm := congrArg norm (sub_eq_zero.1 h); simp only [norm_pow] at hnorm
  have hge : (1 : ℝ) ≤ ‖(N * k + a : ℂ)‖ := by
    rw [show (N * k + a : ℂ) = ((N * k + a : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact_mod_cast (show 1 ≤ N * k + a by omega)
  nlinarith [norm_nonneg z]

private theorem sum_Icc_sub_succ {α : Type*} [AddCommGroup α] (f : ℕ → α) :
    ∀ {m n : ℕ}, m ≤ n + 1 → ∑ k ∈ Finset.Icc m n, (f (k + 1) - f k) = f (n + 1) - f m
  | m, 0, hmn => by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hmn with rfl | rfl <;> simp
  | m, n + 1, hmn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hsplit : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), sum_Icc_sub_succ f (Nat.le_of_lt_succ hlt)]; abel

private theorem sum_Icc_sum_Icc_swap {α : Type*} [AddCommMonoid α] {l n : ℕ} (f : ℕ → ℕ → α) :
    ∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l k, f k j =
      ∑ j ∈ Finset.Icc l n, ∑ k ∈ Finset.Icc j n, f k j := by
  calc
    ∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l k, f k j
      = ∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l n, if j ≤ k then f k j else 0 :=
        Finset.sum_congr rfl fun k hk => by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp only [mem_Icc, mem_filter]; have := (mem_Icc.1 hk).2; omega
    _ = ∑ j ∈ Finset.Icc l n, ∑ k ∈ Finset.Icc l n, if j ≤ k then f k j else 0 := Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc l n, ∑ k ∈ Finset.Icc j n, f k j :=
        Finset.sum_congr rfl fun j hj => by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k; simp only [mem_Icc, mem_filter]; have := (mem_Icc.1 hj).1; omega

private theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {a : ℂ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

/-! ### Lemma 2.1 (`main.tex:180-211`) -/

/-- Lemma 2.1, eq. (2.1) (`main.tex:183`): telescoping positive Pochhammer sum. -/
theorem lemma_2_1_pos (N a n l : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc (l + 1) n,
      (2 * ((k : ℝ) + (a : ℝ) / N)) /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N)) =
      (n - l : ℝ) /
        (((n - l).factorial : ℝ) * (ascPochhammer ℝ (n + l + 1)).eval ((2 * a : ℝ) / N)) := by
  have hx := two_a_div_N_pos ha haN; have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'
  rcases eq_or_lt_of_le hln with rfl | hlt
  · simp
  let I : ℕ → ℝ := fun j => if j ≤ n then
    -1 / (((n - j).factorial : ℝ) * (ascPochhammer ℝ (n + j)).eval ((2 * a : ℝ) / N)) else 0
  have hstep : ∀ k ∈ Finset.Icc (l + 1) n,
      (2 * ((k : ℝ) + (a : ℝ) / N)) /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N)) =
      I (k + 1) - I k := fun k hk => by
    have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
    have hP0 := ascPochhammer_eval_ne_zero hx (n + k)
    have hP1 := ascPochhammer_succ_eval (n + k) ((2 * a : ℝ) / N)
    have hden : ((2 * a : ℝ) / N + (n + k : ℕ)) ≠ 0 := by positivity
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · simp only [I, show ¬ k + 1 ≤ k by omega, ↓reduceIte, le_rfl, Nat.sub_self,
        Nat.factorial_zero, Nat.cast_one, one_mul, zero_sub, neg_div, neg_neg, hP1]
      push_cast; field_simp [hP0, hden, hN]; ring
    · have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
      have hf1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hnk : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [I, show k + 1 ≤ n by omega, hkn, ↓reduceIte, show n + (k + 1) = n + k + 1 by omega]
      rw [hfac, Nat.cast_mul, hP1]; field_simp [hP0, hden, hf1, hnk, hN]
      rw [Nat.cast_sub hkn]; push_cast; ring
  rw [Finset.sum_congr rfl hstep, sum_Icc_sub_succ I (by omega)]
  simp only [I, show ¬ n + 1 ≤ n by omega, show l + 1 ≤ n by omega, ↓reduceIte,
    show n + (l + 1) = n + l + 1 by omega, zero_sub, neg_div, neg_neg]
  have hfac : (n - l).factorial = (n - l) * (n - (l + 1)).factorial := by
    rw [show n - l = (n - (l + 1)) + 1 by omega, Nat.factorial_succ]
  have hnl : ((n - l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf1 : ((n - (l + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [hfac, Nat.cast_mul, ← Nat.cast_sub hln]
  field_simp [hnl, hf1, ascPochhammer_eval_ne_zero hx (n + l + 1)]

/-- Lemma 2.1, eq. (2.2) (`main.tex:187`): telescoping alternating Pochhammer sum. -/
theorem lemma_2_1_alt (N a n l : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc (l + 1) n,
      (2 * (-1 : ℝ) ^ k) /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N)) =
      ((-1 : ℝ) ^ (l + 1) * (n - l : ℝ)) /
        (((n : ℝ) + (a : ℝ) / N) * ((n - l).factorial : ℝ) *
          (ascPochhammer ℝ (n + l + 1)).eval ((2 * a : ℝ) / N)) := by
  have hx := two_a_div_N_pos ha haN; have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'
  have hna : (0 : ℝ) < (n : ℝ) + (a : ℝ) / N := by have := a_div_N_pos ha haN; positivity
  rcases eq_or_lt_of_le hln with rfl | hlt
  · simp
  let J : ℕ → ℝ := fun j => if j ≤ n then (-1 : ℝ) ^ (j + 1) / (((n : ℝ) + (a : ℝ) / N) *
    ((n - j).factorial : ℝ) * (ascPochhammer ℝ (n + j)).eval ((2 * a : ℝ) / N)) else 0
  have hstep : ∀ k ∈ Finset.Icc (l + 1) n,
      (2 * (-1 : ℝ) ^ k) /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N)) =
      J (k + 1) - J k := fun k hk => by
    have hkn : k ≤ n := (Finset.mem_Icc.1 hk).2
    have hP0 := ascPochhammer_eval_ne_zero hx (n + k)
    have hP1 := ascPochhammer_succ_eval (n + k) ((2 * a : ℝ) / N)
    have hden : ((2 * a : ℝ) / N + (n + k : ℕ)) ≠ 0 := by positivity
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · simp only [J, show ¬ k + 1 ≤ k by omega, ↓reduceIte, le_rfl, Nat.sub_self,
        Nat.factorial_zero, Nat.cast_one, mul_one, zero_sub, hP1]
      rw [pow_succ]; push_cast; field_simp [hP0, hden, hna.ne', hN]; ring
    · have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
      have hf1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hnk : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simp only [J, show k + 1 ≤ n by omega, hkn, ↓reduceIte, show n + (k + 1) = n + k + 1 by omega]
      rw [hfac, Nat.cast_mul, hP1, pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k]
      field_simp [hP0, hden, hf1, hnk, hna.ne', hN]; rw [Nat.cast_sub hkn]; push_cast; ring
  rw [Finset.sum_congr rfl hstep, sum_Icc_sub_succ J (by omega)]
  simp only [J, show ¬ n + 1 ≤ n by omega, show l + 1 ≤ n by omega, ↓reduceIte,
    show n + (l + 1) = n + l + 1 by omega, zero_sub]
  have hfac : (n - l).factorial = (n - l) * (n - (l + 1)).factorial := by
    rw [show n - l = (n - (l + 1)) + 1 by omega, Nat.factorial_succ]
  have hnl : ((n - l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf1 : ((n - (l + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [hfac, Nat.cast_mul, ← Nat.cast_sub hln, pow_succ (-1 : ℝ) (l + 1)]
  field_simp [hnl, hf1, ascPochhammer_eval_ne_zero hx (n + l + 1), hna.ne']

/-! ### Lemma 2.2 (`main.tex:213-244`) -/

private theorem lemma_2_2_base (N a n l : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l n,
      ((-1 : ℝ) ^ k /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N))) *
      (2 : ℝ) ^ tri k l =
    ((-1 : ℝ) ^ l * (N * l + a : ℝ)) /
      ((N * n + a : ℝ) * ((n - l).factorial : ℝ) *
        (ascPochhammer ℝ (n + l + 1)).eval ((2 * a : ℝ) / N)) := by
  have hx := two_a_div_N_pos ha haN; have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'
  have hna : (0 : ℝ) < (n : ℝ) + (a : ℝ) / N := by have := a_div_N_pos ha haN; positivity
  have hNna : (N * n + a : ℝ) ≠ 0 := (N_mul_add_a_pos N ha n).ne'
  have hfac : ((n - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hP := ascPochhammer_eval_ne_zero hx (n + l + 1)
  have hsplit : Finset.Icc l n = insert l (Finset.Icc (l + 1) n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp only [tri_self, pow_zero, mul_one]
  have hrest :
      ∑ k ∈ Finset.Icc (l + 1) n,
        ((-1 : ℝ) ^ k /
          (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N))) *
        (2 : ℝ) ^ tri k l =
      ∑ k ∈ Finset.Icc (l + 1) n,
        (2 * (-1 : ℝ) ^ k) /
          (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N)) :=
    Finset.sum_congr rfl fun k hk => by
      rw [tri_of_ne (by have := (Finset.mem_Icc.1 hk).1; omega), pow_one]; ring
  rw [hrest, lemma_2_1_alt N a n l ha haN hln, pow_succ (-1 : ℝ) l]
  field_simp [hfac, hP, hna.ne', hNna, hN]; ring

/-- Lemma 2.2 (`main.tex:213-244`): alternating Pochhammer weighted sum
with $W_{k,l}^\#(\{1\}^c)$. -/
theorem lemma_2_2 (N a n l c : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc l n,
      ((-1 : ℝ) ^ k /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N))) *
      wHash N a k l (List.replicate c 1) =
    ((-1 : ℝ) ^ l * (N * l + a : ℝ)) /
      ((N * n + a : ℝ) ^ (c + 1) * ((n - l).factorial : ℝ) *
        (ascPochhammer ℝ (n + l + 1)).eval ((2 * a : ℝ) / N)) := by
  induction c generalizing l with
  | zero =>
    simpa [List.replicate_zero, wHash_nil, pow_one] using lemma_2_2_base N a n l ha haN hln
  | succ c ih =>
    have hNna : (N * n + a : ℝ) ≠ 0 := (N_mul_add_a_pos N ha n).ne'
    let P : ℕ → ℝ := fun k => (-1 : ℝ) ^ k /
      (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N))
    change ∑ k ∈ Finset.Icc l n, P k * wHash N a k l (List.replicate (c + 1) 1) = _
    have hrewrite :
        ∑ k ∈ Finset.Icc l n, P k * wHash N a k l (List.replicate (c + 1) 1) =
        ∑ k ∈ Finset.Icc l n, ∑ j ∈ Finset.Icc l k,
          (P k * (2 : ℝ) ^ tri k j) * (wHash N a j l (List.replicate c 1) / (N * j + a : ℝ)) :=
      Finset.sum_congr rfl fun k hk => by
        rw [wHash_replicate_one_succ N a (Finset.mem_Icc.1 hk).1 c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrewrite, sum_Icc_sum_Icc_swap]
    have hinner :
        ∑ j ∈ Finset.Icc l n, ∑ k ∈ Finset.Icc j n,
          (P k * (2 : ℝ) ^ tri k j) * (wHash N a j l (List.replicate c 1) / (N * j + a : ℝ)) =
        (1 / (N * n + a : ℝ)) *
          ∑ j ∈ Finset.Icc l n, P j * wHash N a j l (List.replicate c 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hNja : (N * j + a : ℝ) ≠ 0 := (N_mul_add_a_pos N ha j).ne'
      rw [← Finset.sum_mul, lemma_2_2_base N a n j ha haN (Finset.mem_Icc.1 hj).2]
      dsimp only [P]; field_simp [hNja, hNna]
    rw [hinner, ih l hln, pow_succ (N * n + a : ℝ) (c + 1)]; field_simp [hNna]

/-! ### Summability and Multivariate Series Helpers -/

private theorem finiteTStarLevelN_le_length_add_one_pow (N : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    ∀ (n : ℕ) (s : List ℕ), finiteTStarLevelN N a n s ≤ ((s.length + 1 : ℕ) : ℝ) ^ n
  | 0, s => by
    rw [finiteTStarLevelN_zero, pow_zero]
    exact div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast ha)) (by positivity)
  | n + 1, [] => by simp
  | n + 1, r :: rest => by
    rw [finiteTStarLevelN_cons]
    have h1 := finiteTStarLevelN_le_length_add_one_pow N ha n (r :: rest)
    have h2 := finiteTStarLevelN_le_length_add_one_pow N ha (n + 1) rest
    have hdiv : 1 / ((N * (n + 1) + a : ℝ) ^ r) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (show 1 ≤ N * (n + 1) + a by omega)))
        (by positivity)
    have hmul := mul_le_of_le_one_left (finiteTStarLevelN_nonneg N a (n + 1) rest) hdiv
    have hstep : ((rest.length + 1 : ℕ) : ℝ) ^ (n + 1) ≤
        ((rest.length + 1 : ℕ) : ℝ) * (((rest.length + 2 : ℕ) : ℝ) ^ n) := by
      rw [pow_succ']; gcongr; norm_cast
    have hlen : ((r :: rest).length + 1 : ℕ) = rest.length + 2 := by simp
    rw [hlen] at h1 ⊢
    calc
      finiteTStarLevelN N a n (r :: rest) +
          (1 / ((N * (n + 1) + a : ℝ) ^ r)) * finiteTStarLevelN N a (n + 1) rest
        ≤ ((rest.length + 2 : ℕ) : ℝ) ^ n +
            ((rest.length + 1 : ℕ) : ℝ) * (((rest.length + 2 : ℕ) : ℝ) ^ n) := by linarith
      _ = ((rest.length + 2 : ℕ) : ℝ) * (((rest.length + 2 : ℕ) : ℝ) ^ n) := by push_cast; ring
      _ = ((rest.length + 2 : ℕ) : ℝ) ^ (n + 1) := (pow_succ' _ _).symm

private theorem twoBlockList_length {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    (twoBlockList c b).length = d + ∑ i : Fin (d + 1), b i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [twoBlockList_succ, List.length_append, List.length_cons, List.length_replicate,
      ih, Fin.sum_univ_succ (f := b)]; omega

private theorem one_add_sum_le_prod_add_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hprod : 1 ≤ ∏ i ∈ s, (f i + 1) := Finset.one_le_prod fun _ _ => by omega
    nlinarith

private theorem summable_norm_pi_prod {k : ℕ} {f : Fin k → ℕ → ℂ}
    (hf : ∀ i, Summable (fun m => ‖f i m‖)) :
    Summable (fun b : Fin k → ℕ => ‖∏ i : Fin k, f i (b i)‖) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    have hprod := Summable.mul_of_nonneg (hf 0) (ih fun i => hf i.succ)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine ((piFinSuccEquiv ℕ k).summable_iff.2 hprod).congr fun b => ?_
    change ‖f 0 (b 0)‖ * ‖∏ i : Fin k, f i.succ (b i.succ)‖ = ‖∏ i : Fin (k + 1), f i (b i)‖
    rw [Fin.prod_univ_succ, norm_mul]

private theorem tsum_pi_prod {k : ℕ} {f : Fin k → ℕ → ℂ}
    (hf : ∀ i, Summable (fun m => ‖f i m‖)) :
    ∑' b : Fin k → ℕ, ∏ i : Fin k, f i (b i) = ∏ i : Fin k, ∑' m : ℕ, f i m := by
  induction k with
  | zero => rw [tsum_fintype, Fintype.sum_unique]; simp
  | succ k ih =>
    have hrest := summable_norm_pi_prod (fun i => hf i.succ)
    rw [Fin.prod_univ_succ, ← ih (fun i => hf i.succ),
      tsum_mul_tsum_of_summable_norm (hf 0) hrest, ← (piFinSuccEquiv ℕ k).tsum_eq]
    exact tsum_congr fun b => Fin.prod_univ_succ (fun i => f i (b i))

private theorem hasSum_pi_prod_real {k : ℕ} {f : Fin k → ℕ → ℝ} {s : Fin k → ℝ}
    (hf : ∀ i, HasSum (f i) (s i)) (hnorm : ∀ i, Summable (fun m => ‖f i m‖)) :
    HasSum (fun b : Fin k → ℕ => ∏ i : Fin k, f i (b i)) (∏ i : Fin k, s i) := by
  have hC : ∀ i, Summable (fun m => ‖(f i m : ℂ)‖) := fun i => by simpa using hnorm i
  have hsum_norm : Summable (fun b : Fin k → ℕ => ‖∏ i : Fin k, f i (b i)‖) := by
    simpa [Complex.norm_real] using summable_norm_pi_prod hC
  have htsum : ∑' b : Fin k → ℕ, ∏ i : Fin k, f i (b i) = ∏ i : Fin k, s i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, Complex.ofReal_prod]
    simp_rw [Complex.ofReal_prod]
    rw [tsum_pi_prod hC]
    exact Finset.prod_congr rfl fun i _ => by rw [← Complex.ofReal_tsum, (hf i).tsum_eq]
  rw [← htsum]
  exact (Summable.of_norm hsum_norm).hasSum

private theorem summable_succ_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ n * r ^ m) := by
  have h1 : Summable (fun m : ℕ => ((m : ℝ) ^ n) * r ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one n (by rwa [Real.norm_of_nonneg hr0])
  have hdom : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ n * r ^ (m + 1)) :=
    (summable_nat_add_iff 1).2 h1
  by_cases hr : r = 0
  · exact summable_of_ne_finset_zero (s := {0}) fun m hm => by
      simp [hr, zero_pow (by simpa using hm : m ≠ 0)]
  · exact (hdom.mul_left r⁻¹).congr fun m => by rw [pow_succ']; field_simp [hr]

private theorem summable_norm_finiteGenFun_term (N a n : ℕ) (ha : 1 ≤ a) {d : ℕ}
    (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    Summable (fun b : Fin (d + 1) → ℕ =>
      ‖(finiteTStarLevelN N a n (twoBlockList c b) : ℂ) *
        ∏ i : Fin (d + 1), (z i) ^ (2 * b i)‖) := by
  let g : Fin (d + 1) → ℕ → ℂ := fun i m => (((m + 1 : ℕ) : ℝ) ^ n * (‖z i‖ ^ 2) ^ m : ℝ)
  have hg : ∀ i, Summable (fun m => ‖g i m‖) := fun i => by
    have hsq1 : ‖z i‖ ^ 2 < 1 := by nlinarith [hz i, norm_nonneg (z i)]
    refine (summable_succ_pow_mul_geom (sq_nonneg _) hsq1 n).congr fun m => ?_
    have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ n * (‖z i‖ ^ 2) ^ m :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _)
    simp only [g, Complex.norm_real, Real.norm_of_nonneg hnn]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
    ((summable_norm_pi_prod hg).mul_left (((d + 1 : ℕ) : ℝ) ^ n))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (finiteTStarLevelN_nonneg N a n _),
    norm_prod]
  have hbound := finiteTStarLevelN_le_length_add_one_pow N ha n (twoBlockList c b)
  have hlen : (twoBlockList c b).length + 1 ≤ (d + 1) * ∏ i : Fin (d + 1), (b i + 1) := by
    rw [twoBlockList_length]
    calc
      d + ∑ i : Fin (d + 1), b i + 1 ≤ (d + 1) * (1 + ∑ i : Fin (d + 1), b i) := by
        have := Nat.zero_le (d * ∑ i : Fin (d + 1), b i); nlinarith
      _ ≤ (d + 1) * ∏ i : Fin (d + 1), (b i + 1) :=
        Nat.mul_le_mul_left _ (one_add_sum_le_prod_add_one Finset.univ b)
  have hpow_le : (((twoBlockList c b).length + 1 : ℕ) : ℝ) ^ n ≤
      (((d + 1 : ℕ) : ℝ) ^ n) * ∏ i : Fin (d + 1), (((b i + 1 : ℕ) : ℝ) ^ n) := by
    rw [Finset.prod_pow, ← mul_pow]; gcongr; exact_mod_cast hlen
  have hprod_g : ‖∏ i : Fin (d + 1), g i (b i)‖ =
      (∏ i : Fin (d + 1), (((b i + 1 : ℕ) : ℝ) ^ n)) *
        (∏ i : Fin (d + 1), ‖(z i) ^ (2 * b i)‖) := by
    rw [norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnn : 0 ≤ ((b i + 1 : ℕ) : ℝ) ^ n * (‖z i‖ ^ 2) ^ (b i) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (sq_nonneg _) _)
    simp only [g, Complex.norm_real, Real.norm_of_nonneg hnn, norm_pow, pow_mul]
  rw [hprod_g, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound.trans hpow_le)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- Summability of the defining series of `finiteGenFun N a n c z` on the unit polydisc. -/
theorem summable_finiteGenFun_term (N a n : ℕ) (ha : 1 ≤ a) {d : ℕ}
    (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    Summable (fun b : Fin (d + 1) → ℕ =>
      (finiteTStarLevelN N a n (twoBlockList c b) : ℂ) *
        ∏ i : Fin (d + 1), (z i) ^ (2 * b i)) :=
  Summable.of_norm (summable_norm_finiteGenFun_term N a n ha c z hz)

private theorem geom_sq_norm_lt_one {M : ℝ} (hM : 1 ≤ M) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(z / (M : ℂ)) ^ 2‖ < 1 := by
  have hMnn : 0 ≤ M := by linarith
  rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hMnn]
  have hdiv : ‖z‖ / M < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith [div_nonneg (norm_nonneg z) hMnn]

private theorem geom_sq_hasSum {M : ℝ} (hM : 1 ≤ M) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => (z ^ (2 * m)) / (M : ℂ) ^ (2 * m))
      ((M : ℂ) ^ 2 / ((M : ℂ) ^ 2 - z ^ 2)) := by
  have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hgeom := hasSum_geometric_of_norm_lt_one (geom_sq_norm_lt_one hM hz)
  have hval : (1 - (z / (M : ℂ)) ^ 2)⁻¹ = (M : ℂ) ^ 2 / ((M : ℂ) ^ 2 - z ^ 2) := by
    have hden : (M : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
      intro h; have heq := congrArg norm (sub_eq_zero.1 h)
      simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ M)] at heq
      nlinarith [norm_nonneg z]
    field_simp [hM0, hden]
  rw [hval] at hgeom
  exact hgeom.congr_fun fun m => by rw [div_pow, div_pow, ← pow_mul, ← pow_mul]

private theorem geom_sq_summable_norm {M : ℝ} (hM : 1 ≤ M) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ => ‖(z ^ (2 * m)) / (M : ℂ) ^ (2 * m)‖) :=
  (summable_geometric_of_norm_lt_one (geom_sq_norm_lt_one hM hz)).norm.congr fun m => by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul]

private theorem finiteGenFun_zero (N a : ℕ) (ha : 1 ≤ a) {d : ℕ}
    (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    finiteGenFun N a 0 c z =
      (1 / (a : ℂ) ^ (∑ i : Fin d, c i)) *
        ∏ i : Fin (d + 1), ((a : ℂ) ^ 2 / ((a : ℂ) ^ 2 - (z i) ^ 2)) := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  rw [finiteGenFun_eq]
  have hterm : ∀ b : Fin (d + 1) → ℕ,
      (finiteTStarLevelN N a 0 (twoBlockList c b) : ℂ) *
        ∏ i : Fin (d + 1), (z i) ^ (2 * b i) =
      (1 / (a : ℂ) ^ (∑ i : Fin d, c i)) *
        ∏ i : Fin (d + 1), ((z i) ^ (2 * b i) / (a : ℂ) ^ (2 * b i)) := fun b => by
    rw [finiteTStarLevelN_zero, twoBlockList_sum]; push_cast
    rw [pow_add, Finset.mul_sum, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]; ring
  simp_rw [hterm]; rw [tsum_mul_left]; congr 1
  have hsn : ∀ i : Fin (d + 1), Summable (fun m => ‖(z i) ^ (2 * m) / (a : ℂ) ^ (2 * m)‖) :=
    fun i => by simpa using geom_sq_summable_norm ha1 (hz i)
  rw [tsum_pi_prod hsn]
  exact Finset.prod_congr rfl fun i _ => by simpa using (geom_sq_hasSum ha1 (hz i)).tsum_eq

/-! ### Cauchy-Product Convolution Lemma and Depth-$0$ Product Formula -/

private theorem tsum_cauchy_prod_step {α : Type*} {M : ℝ} (hM : 1 ≤ M) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ < 1) {g : ℕ → α → ℂ}
    (hg : Summable (fun p : ℕ × α => ‖g p.1 p.2‖)) :
    Summable (fun p : ℕ × α =>
      ∑ k ∈ Finset.range (p.1 + 1),
        (z₀ ^ (2 * (p.1 - k)) / (M : ℂ) ^ (2 * (p.1 - k))) * g k p.2) ∧
    (∑' p : ℕ × α,
      ∑ k ∈ Finset.range (p.1 + 1),
        (z₀ ^ (2 * (p.1 - k)) / (M : ℂ) ^ (2 * (p.1 - k))) * g k p.2) =
      ((M : ℂ) ^ 2 / ((M : ℂ) ^ 2 - z₀ ^ 2)) * ∑' p : ℕ × α, g p.1 p.2 := by
  let f : ℕ → ℂ := fun m => z₀ ^ (2 * m) / (M : ℂ) ^ (2 * m)
  have hf_norm : Summable (fun m => ‖f m‖) := geom_sq_summable_norm hM hz₀
  have hprod_norm : Summable (fun q : ℕ × (ℕ × α) => ‖f q.1 * g q.2.1 q.2.2‖) := by
    simpa [norm_mul] using Summable.mul_of_nonneg hf_norm hg
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let e : (Σ p : ℕ × α, Fin (p.1 + 1)) ≃ ℕ × (ℕ × α) :=
    { toFun := fun ⟨p, k⟩ => (p.1 - k.1, (k.1, p.2))
      invFun := fun ⟨m, ⟨k, y⟩⟩ => ⟨(m + k, y), ⟨k, by omega⟩⟩
      left_inv := fun ⟨⟨b₀, y⟩, ⟨k, hk⟩⟩ =>
        Sigma.ext (Prod.ext (by dsimp only; omega) rfl)
          ((Fin.heq_ext_iff (by dsimp only; omega)).2 rfl)
      right_inv := fun ⟨m, ⟨k, y⟩⟩ => Prod.ext (by dsimp only; omega) rfl }
  have hsig : Summable (fun s : Σ p : ℕ × α, Fin (p.1 + 1) =>
      f (s.1.1 - s.2.1) * g s.2.1 s.1.2) :=
    Summable.of_norm (e.summable_iff.2 hprod_norm)
  have houter_hasSum : HasSum
      (fun p : ℕ × α => ∑ k ∈ Finset.range (p.1 + 1), f (p.1 - k) * g k p.2)
      (∑' s : Σ p : ℕ × α, Fin (p.1 + 1), f (s.1.1 - s.2.1) * g s.2.1 s.1.2) :=
    (hsig.hasSum.sigma (fun p => hasSum_fintype (fun k : Fin (p.1 + 1) =>
      f (p.1 - k.1) * g k.1 p.2))).congr_fun fun p =>
      (Fin.sum_univ_eq_sum_range (fun k => f (p.1 - k) * g k p.2) (p.1 + 1)).symm
  refine ⟨houter_hasSum.summable, ?_⟩
  have heq : ∑' s : Σ p : ℕ × α, Fin (p.1 + 1), f (s.1.1 - s.2.1) * g s.2.1 s.1.2 =
      ∑' q : ℕ × (ℕ × α), f q.1 * g q.2.1 q.2.2 :=
    e.tsum_eq (fun q : ℕ × (ℕ × α) => f q.1 * g q.2.1 q.2.2)
  rw [houter_hasSum.tsum_eq, heq, ← tsum_mul_tsum_of_summable_norm hf_norm hg,
    (geom_sq_hasSum hM hz₀).tsum_eq]

/-- Depth-$0$ product formula for `finiteGenFun` (`main.tex:294-297`). -/
theorem finiteGenFun_d_zero (N a n : ℕ) (ha : 1 ≤ a)
    (c : Fin 0 → ℕ) (z : Fin 1 → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    finiteGenFun N a n c z =
      ∏ j ∈ Finset.range (n + 1),
        ((N * j + a : ℂ) ^ 2 / ((N * j + a : ℂ) ^ 2 - (z 0) ^ 2)) := by
  induction n with
  | zero => rw [finiteGenFun_zero N a ha c z hz]; simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm, ← ih]
    let e : (Fin 1 → ℕ) ≃ ℕ × Unit :=
      { toFun := fun b => (b 0, ()), invFun := fun p _ => p.1,
        left_inv := fun b => funext fun i => by fin_cases i; rfl,
        right_inv := fun ⟨_, ()⟩ => rfl }
    have hM : (1 : ℝ) ≤ (N * (n + 1) + a : ℝ) := by
      exact_mod_cast (show 1 ≤ N * (n + 1) + a by omega)
    let g : ℕ → Unit → ℂ := fun k _ =>
      (finiteTStarLevelN N a n (List.replicate k 2) : ℂ) * (z 0) ^ (2 * k)
    have hg : Summable (fun p : ℕ × Unit => ‖g p.1 p.2‖) :=
      (e.symm.summable_iff.2 (summable_norm_finiteGenFun_term N a n ha c z hz)).congr fun p => by
        simp [g, e]
    have hcauchy := (tsum_cauchy_prod_step hM (hz 0) hg).2
    have hMn : ((N * (n + 1) + a : ℝ) : ℂ) = (N * (n + 1) + a : ℂ) := by push_cast; rfl
    rw [hMn] at hcauchy
    have hLHS : finiteGenFun N a (n + 1) c z =
        ∑' p : ℕ × Unit, ∑ k ∈ Finset.range (p.1 + 1),
          ((z 0) ^ (2 * (p.1 - k)) / (N * (n + 1) + a : ℂ) ^ (2 * (p.1 - k))) * g k p.2 := by
      rw [finiteGenFun_eq, ← e.tsum_eq]
      refine tsum_congr fun b => ?_
      change (finiteTStarLevelN N a (n + 1) (List.replicate (b 0) 2) : ℂ) *
          (∏ i : Fin 1, (z i) ^ (2 * b i)) = _
      rw [Fin.prod_univ_one, finiteTStarLevelN_replicate_two, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkb : k ≤ b 0 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hexp : 2 * (b 0) = 2 * (b 0 - k) + 2 * k := by omega
      change ((1 / (N * (n + 1) + a : ℝ) ^ (2 * (b 0 - k)) *
          finiteTStarLevelN N a n (List.replicate k 2) : ℝ) : ℂ) * (z 0) ^ (2 * b 0) =
        ((z 0) ^ (2 * (b 0 - k)) / (N * (n + 1) + a : ℂ) ^ (2 * (b 0 - k))) *
          ((finiteTStarLevelN N a n (List.replicate k 2) : ℂ) * (z 0) ^ (2 * k))
      rw [hexp, pow_add]; push_cast; ring
    have hRHS : ∑' p : ℕ × Unit, g p.1 p.2 = finiteGenFun N a n c z := by
      rw [finiteGenFun_eq, ← e.tsum_eq]; exact tsum_congr fun b => by simp [e, g]
    rw [hLHS, hcauchy, hRHS]; push_cast; rfl

/-! ### Partial Fraction Decomposition for $d = 0$ (`main.tex:298-304`) -/

private theorem prod_linear_eq_pochhammer {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (N * j + a : ℝ) =
      (N : ℝ) ^ (n + 1) * (ascPochhammer ℝ (n + 1)).eval ((a : ℝ) / N) := by
  have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'
  induction n with
  | zero =>
    simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, mul_zero, zero_add,
      pow_one, ascPochhammer_one, Polynomial.eval_X]
    field_simp [hN]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval (n + 1), pow_succ]
    push_cast; field_simp [hN]; ring

private theorem prod_erase_sub_eq_factorial (n k : ℕ) (hk : k ≤ n) :
    ∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) - k) =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
  have hpart : (Finset.range (n + 1)).erase k = Finset.range k ∪ Finset.Icc (k + 1) n := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc (k + 1) n) :=
    Finset.disjoint_left.2 fun _ h1 h2 => by
      have := mem_range.1 h1; have := (mem_Icc.1 h2).1; omega
  rw [hpart, Finset.prod_union hdisj]
  have hleft : ∏ j ∈ Finset.range k, ((j : ℝ) - k) = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
    clear hpart hdisj hk n
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ', Nat.cast_zero, zero_sub]
      have hshift : ∏ i ∈ Finset.range k, (((i + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) =
          ∏ i ∈ Finset.range k, ((i : ℝ) - k) := Finset.prod_congr rfl fun _ _ => by push_cast; ring
      rw [hshift, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
  have hright : ∏ j ∈ Finset.Icc (k + 1) n, ((j : ℝ) - k) = ((n - k).factorial : ℝ) := by
    have hbij : ∏ j ∈ Finset.Icc (k + 1) n, ((j : ℝ) - k) =
        ∏ m ∈ Finset.range (n - k), ((m + 1 : ℕ) : ℝ) :=
      Finset.prod_bij (fun j _ => j - (k + 1))
        (fun _ hj => mem_range.2 (by have := mem_Icc.1 hj; omega))
        (fun _ h1 _ h2 h => by have := mem_Icc.1 h1; have := mem_Icc.1 h2; omega)
        (fun m hm => ⟨m + (k + 1), mem_Icc.2 (by have := mem_range.1 hm; omega), by omega⟩)
        (fun j hj => by
          have := mem_Icc.1 hj
          have hcast : (((j - (k + 1) + 1 : ℕ) : ℝ) + (k : ℝ)) = (j : ℝ) := by
            exact_mod_cast (show j - (k + 1) + 1 + k = j by omega)
          linarith)
    rw [hbij]
    have hfac : ∀ m : ℕ, ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := fun m => by
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.prod_range_succ, ihm, Nat.factorial_succ]; push_cast; ring
    exact hfac (n - k)
  rw [hleft, hright, mul_assoc]

private theorem prod_add_eq_pochhammer_div {x : ℝ} (hx : 0 < x) (n k : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (x + (k : ℝ) + j) =
      (ascPochhammer ℝ (n + k + 1)).eval x / (ascPochhammer ℝ k).eval x := by
  rw [eq_div_iff (ascPochhammer_eval_ne_zero hx k)]
  induction n with
  | zero =>
    simp only [range_one, prod_singleton, Nat.cast_zero, add_zero, zero_add]
    rw [ascPochhammer_succ_eval]; ring
  | succ n ih =>
    rw [prod_range_succ, show n + 1 + k + 1 = (n + k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ← ih]; push_cast; ring

private theorem partial_fraction_residue {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    {n k : ℕ} (hk : k ≤ n) :
    (∏ j ∈ Finset.range (n + 1), (N * j + a : ℝ) ^ 2) /
      (∏ j ∈ (Finset.range (n + 1)).erase k, ((N * j + a : ℝ) ^ 2 - (N * k + a : ℝ) ^ 2)) =
    betaKernel N a k n * tildeDLead N a k * (2 * (-1 : ℝ) ^ k * (N * k + a : ℝ) ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'; have hx := two_a_div_N_pos ha haN
  have hPk := ascPochhammer_eval_ne_zero hx k
  have hPnk := ascPochhammer_eval_ne_zero hx (n + k + 1)
  have hNka : (N * k + a : ℝ) ≠ 0 := (N_mul_add_a_pos N ha k).ne'
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - k))
  have hnum : ∏ j ∈ Finset.range (n + 1), (N * j + a : ℝ) ^ 2 =
      ((N : ℝ) ^ (n + 1) * (ascPochhammer ℝ (n + 1)).eval ((a : ℝ) / N)) ^ 2 := by
    rw [Finset.prod_pow, prod_linear_eq_pochhammer ha haN n]
  have hden_factor :
      ∏ j ∈ (Finset.range (n + 1)).erase k, ((N * j + a : ℝ) ^ 2 - (N * k + a : ℝ) ^ 2) =
      (N : ℝ) ^ (2 * n) * (∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℝ) - k)) *
        (∏ j ∈ (Finset.range (n + 1)).erase k, ((2 * a : ℝ) / N + (k : ℝ) + j)) := by
    have hcard : ((Finset.range (n + 1)).erase k).card = n := by
      rw [card_erase_of_mem (mem_range.2 (by omega)), card_range]; omega
    have hsplit : ∀ j ∈ (Finset.range (n + 1)).erase k,
        (N * j + a : ℝ) ^ 2 - (N * k + a : ℝ) ^ 2 =
          ((N : ℝ) ^ 2 * ((j : ℝ) - k)) * ((2 * a : ℝ) / N + (k : ℝ) + j) := fun _ _ => by
      field_simp [hN]; ring
    rw [prod_congr rfl hsplit, prod_mul_distrib, prod_mul_distrib, prod_const, hcard, ← pow_mul]
  have h2k : (2 * a : ℝ) / N + (k : ℝ) + k = 2 * (N * k + a : ℝ) / N := by field_simp [hN]; ring
  have hadd_val :
      ∏ j ∈ (Finset.range (n + 1)).erase k, ((2 * a : ℝ) / N + (k : ℝ) + j) =
      (N : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N) /
        (2 * (N * k + a : ℝ) * (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N)) := by
    have herase :
        (∏ j ∈ (Finset.range (n + 1)).erase k, ((2 * a : ℝ) / N + (k : ℝ) + j)) *
          ((2 * a : ℝ) / N + (k : ℝ) + k) =
        (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N) /
          (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) := by
      rw [prod_erase_mul _ _ (mem_range.2 (by omega))]; exact prod_add_eq_pochhammer_div hx n k
    have h2k_ne : (2 * a : ℝ) / N + (k : ℝ) + k ≠ 0 := by rw [h2k]; positivity
    rw [eq_div_of_mul_eq h2k_ne herase, h2k]; field_simp [hN, hNka, hPk]
  rw [hnum, hden_factor, prod_erase_sub_eq_factorial n k hk, hadd_val, betaKernel_eq]
  unfold tildeDLead
  have hsign_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hinv : (-1 : ℝ) ^ k = 1 / (-1 : ℝ) ^ k := by rw [eq_div_iff hsign_ne, ← mul_pow]; norm_num
  have hpowN2 : ((N : ℝ) ^ (n + 1)) ^ 2 = (N : ℝ) ^ (2 * n) * (N : ℝ) ^ 2 := by
    rw [← pow_mul, show (n + 1) * 2 = 2 * n + 2 by omega, pow_add]
  rw [mul_pow, hpowN2, show 2 * (-1 : ℝ) ^ k * (N * k + a : ℝ) ^ 2 =
    2 * (1 / (-1 : ℝ) ^ k) * (N * k + a : ℝ) ^ 2 by rw [← hinv]]
  field_simp [hN, hPk, hPnk, hNka, hkf, hnkf, hsign_ne]

private theorem poly_partial_fraction {n : ℕ} {x : ℕ → ℂ} {w : ℂ}
    (hinj : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), x i = x j → i = j)
    (hw : ∀ j ∈ Finset.range (n + 1), x j - w ≠ 0) :
    ∏ j ∈ Finset.range (n + 1), (x j / (x j - w)) =
      ∑ k ∈ Finset.range (n + 1),
        ((∏ j ∈ Finset.range (n + 1), x j) /
          ∏ j ∈ (Finset.range (n + 1)).erase k, (x j - x k)) * (1 / (x k - w)) := by
  let S := Finset.range (n + 1); let c : ℂ := ∏ j ∈ S, x j
  let Q : Polynomial ℂ := ∑ k ∈ S, Polynomial.C (c / ∏ j ∈ S.erase k, (x j - x k)) *
    ∏ j ∈ S.erase k, (Polynomial.C (x j) - Polynomial.X)
  have hQ_eval : ∀ a : ℂ, Q.eval a =
      ∑ k ∈ S, (c / ∏ j ∈ S.erase k, (x j - x k)) * ∏ j ∈ S.erase k, (x j - a) := fun a => by
    change Polynomial.evalRingHom a Q = _
    simp only [Q, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  have hQ_eq : Q = Polynomial.C c := by
    by_contra hne
    let R := Q - Polynomial.C c; have hR_ne : R ≠ 0 := sub_ne_zero.2 hne
    have hdegQ : Q.natDegree ≤ n := by
      refine (Polynomial.natDegree_sum_le _ _).trans
        ((fold_max_le _).2 ⟨Nat.zero_le n, fun k hk => ?_⟩)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
      have hsum1 : ∑ j ∈ S.erase k, (Polynomial.C (x j) - Polynomial.X).natDegree ≤
          ∑ _j ∈ S.erase k, 1 :=
        sum_le_sum fun _ _ => (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact hsum1.trans (by simp [S, card_erase_of_mem hk])
    have hdegR : R.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans (by simp [hdegQ])
    have hroots : ∀ m ∈ S, R.IsRoot (x m) := fun m hm => by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, hQ_eval, Polynomial.eval_C]
      have hterm : ∀ k ∈ S, k ≠ m →
          (c / ∏ j ∈ S.erase k, (x j - x k)) * ∏ j ∈ S.erase k, (x j - x m) = 0 := fun k _ hkm => by
        have h0 : ∏ j ∈ S.erase k, (x j - x m) = 0 :=
          prod_eq_zero (mem_erase.2 ⟨hkm.symm, hm⟩) (sub_self (x m))
        rw [h0, mul_zero]
      rw [sum_eq_single m hterm (fun h => absurd hm h)]
      have hden : ∏ j ∈ S.erase m, (x j - x m) ≠ 0 := prod_ne_zero_iff.2 fun j hj => by
        have ⟨hjm, hjS⟩ := mem_erase.1 hj; exact sub_ne_zero.2 fun h => hjm (hinj j hjS m hm h)
      rw [div_mul_cancel₀ _ hden, sub_self]
    have hsub : S.image x ⊆ R.roots.toFinset := fun _ hy => by
      rcases mem_image.1 hy with ⟨m, hm, rfl⟩
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hR_ne).2 (hroots m hm))
    have hcard1 : (S.image x).card = n + 1 := by
      rw [card_image_of_injOn (fun i hi j hj h => hinj i hi j hj h)]; simp
    have hcard2 : (R.roots.toFinset).card ≤ n :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hdegR)
    have hle := card_le_card hsub; omega
  have heval : ∑ k ∈ S, (c / ∏ j ∈ S.erase k, (x j - x k)) * ∏ j ∈ S.erase k, (x j - w) = c := by
    rw [← hQ_eval, hQ_eq, Polynomial.eval_C]
  rw [prod_div_distrib, div_eq_iff (prod_ne_zero_iff.2 hw), sum_mul]
  change c = _; rw [← heval]
  refine sum_congr rfl fun k hk => ?_
  rw [(mul_prod_erase S (fun j => x j - w) hk).symm]; field_simp [hw k hk]; dsimp only [c, S]; ring

/-- Partial fraction decomposition for the depth-$0$ generating function (`main.tex:298-304`). -/
theorem finiteGenFun_d_zero_eq_rhs (N a n : ℕ) (ha : 1 ≤ a) (haN : a ≤ N)
    (c : Fin 0 → ℕ) (z : Fin 1 → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    finiteGenFun N a n c z = finiteGenFunRHS N a n c z := by
  rw [finiteGenFun_d_zero N a n ha c z hz]
  let x : ℕ → ℂ := fun j => (N * j + a : ℂ) ^ 2
  have hinj : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), x i = x j → i = j := by
    intro i _ j _ h
    have hR' : (N * i + a : ℝ) ^ 2 = (N * j + a : ℝ) ^ 2 :=
      Complex.ofReal_injective (by simpa [x] using h)
    have hlin : (N * i + a : ℝ) = (N * j + a : ℝ) := by
      nlinarith [N_mul_add_a_pos N ha i, N_mul_add_a_pos N ha j]
    exact_mod_cast (mul_left_cancel₀ (nat_pos_of_le ha haN).ne' (by linarith) : (i : ℝ) = j)
  rw [poly_partial_fraction hinj (fun j _ => sq_sub_sq_ne_zero N ha j (hz 0)), finiteGenFunRHS_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hres := congrArg (fun r : ℝ => (r : ℂ))
    (partial_fraction_residue ha haN (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  have hres_lhs :
      ((∏ j ∈ Finset.range (n + 1), x j) /
        ∏ j ∈ (Finset.range (n + 1)).erase k, (x j - x k)) =
      (((∏ j ∈ Finset.range (n + 1), (N * j + a : ℝ) ^ 2) /
        ∏ j ∈ (Finset.range (n + 1)).erase k, ((N * j + a : ℝ) ^ 2 - (N * k + a : ℝ) ^ 2) : ℝ) :
        ℂ) := by simp only [x]; push_cast; rfl
  rw [hres_lhs, hres]
  have htilde : tildeD N a c z k = (tildeDLead N a k : ℂ) *
      (2 * (-1 : ℂ) ^ k * (N * k + a : ℂ) ^ 2 / ((N * k + a : ℂ) ^ 2 - (z 0) ^ 2)) := by
    rw [tildeD_eq]
    let u : AntitoneChain 0 k := ⟨fun _ => ⟨k, Nat.lt_succ_self k⟩, fun _ _ _ => le_rfl, rfl⟩
    rw [sum_eq_single u (fun m _ hm => absurd (Subtype.ext (funext fun i => by
      fin_cases i; exact Fin.ext m.2.2)) hm) (fun h => absurd (mem_univ u) h)]
    congr 1; rw [Fin.prod_univ_one]; unfold tildeDFac
    have hsign : (-1 : ℂ) ^ (k * 3) = (-1 : ℂ) ^ k := by
      rw [mul_comm, pow_mul, show (-1 : ℂ) ^ 3 = -1 by norm_num]
    rw [prevIndex_zero, deltaIdx_d_zero]; simp only [u, wHash_neg_one, Complex.ofReal_ofNat]
    rw [hsign, show (N * k + a : ℂ) ^ (((3 : ℕ) : ℤ) - 1) = (N * k + a : ℂ) ^ 2 by norm_num]; ring
  rw [htilde]
  simp only [x, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_natCast]; ring

/-! ### Recurrence eq. (2.10) (`main.tex:320`) -/

/-- Recurrence relation eq. (2.10) (`main.tex:320`) for `finiteGenFun`. -/
theorem finiteGenFun_recurrence (N a : ℕ) (ha : 1 ≤ a) (n d : ℕ)
    (c : Fin (d + 1) → ℕ) (z : Fin (d + 2) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    finiteGenFun N a (n + 1) c z =
      ((N * (n + 1) + a : ℂ) ^ 2 / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)) *
        finiteGenFun N a n c z +
      ((N * (n + 1) + a : ℂ) ^ (2 - (c 0 : ℤ)) / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)) *
        finiteGenFun N a (n + 1) (fun i => c i.succ) (fun i => z i.succ) := by
  let c' : Fin d → ℕ := fun i => c i.succ
  let z' : Fin (d + 1) → ℂ := fun i => z i.succ
  let e := piFinSuccEquiv ℕ (d + 1)
  have hM : (1 : ℝ) ≤ (N * (n + 1) + a : ℝ) := by
    exact_mod_cast (show 1 ≤ N * (n + 1) + a by omega)
  have hMn : ((N * (n + 1) + a : ℝ) : ℂ) = (N * (n + 1) + a : ℂ) := by push_cast; rfl
  have hM0 : (N * (n + 1) + a : ℂ) ≠ 0 := by
    rw [← hMn]; exact Complex.ofReal_ne_zero.2 (by linarith)
  let g : ℕ → (Fin (d + 1) → ℕ) → ℂ := fun k b' =>
    (finiteTStarLevelN N a n (twoBlockList c (Fin.cons k b')) : ℂ) *
      ((z 0) ^ (2 * k) * ∏ i : Fin (d + 1), (z' i) ^ (2 * b' i))
  have hg : Summable (fun p : ℕ × (Fin (d + 1) → ℕ) => ‖g p.1 p.2‖) := by
    refine (e.symm.summable_iff.2 (summable_norm_finiteGenFun_term N a n ha c z hz)).congr
      fun p => ?_
    change ‖(finiteTStarLevelN N a n (twoBlockList c (Fin.cons p.1 p.2)) : ℂ) *
        ∏ i : Fin (d + 2), (z i) ^ (2 * Fin.cons p.1 p.2 i)‖ = ‖g p.1 p.2‖
    rw [Fin.prod_univ_succ]; rfl
  have hcauchy := tsum_cauchy_prod_step hM (hz 0) hg
  rw [hMn] at hcauchy
  let A : ℕ × (Fin (d + 1) → ℕ) → ℂ := fun p =>
    ∑ k ∈ Finset.range (p.1 + 1),
      ((z 0) ^ (2 * (p.1 - k)) / (N * (n + 1) + a : ℂ) ^ (2 * (p.1 - k))) * g k p.2
  let fB : ℕ → ℂ := fun b₀ =>
    (1 / (N * (n + 1) + a : ℂ) ^ (c 0)) *
      ((z 0) ^ (2 * b₀) / (N * (n + 1) + a : ℂ) ^ (2 * b₀))
  let hB : (Fin (d + 1) → ℕ) → ℂ := fun b' =>
    (finiteTStarLevelN N a (n + 1) (twoBlockList c' b') : ℂ) *
      ∏ i : Fin (d + 1), (z' i) ^ (2 * b' i)
  have hfB_norm : Summable (fun b₀ => ‖fB b₀‖) :=
    ((geom_sq_summable_norm hM (hz 0)).mul_left
      ‖1 / (N * (n + 1) + a : ℂ) ^ (c 0)‖).congr fun b₀ => by simp [fB, hMn]
  have hhB_norm : Summable (fun b' => ‖hB b'‖) :=
    summable_norm_finiteGenFun_term N a (n + 1) ha c' z' (fun i => hz i.succ)
  have hB_sum : Summable (fun p : ℕ × (Fin (d + 1) → ℕ) => fB p.1 * hB p.2) :=
    Summable.of_norm ((Summable.mul_of_nonneg hfB_norm hhB_norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm)
  have hLHS : finiteGenFun N a (n + 1) c z =
      ∑' p : ℕ × (Fin (d + 1) → ℕ), (A p + fB p.1 * hB p.2) := by
    rw [finiteGenFun_eq, ← e.symm.tsum_eq]
    refine tsum_congr fun p => ?_
    have htbl : twoBlockList c (Fin.cons p.1 p.2) =
        List.replicate p.1 2 ++ c 0 :: twoBlockList c' p.2 := rfl
    change (finiteTStarLevelN N a (n + 1) (twoBlockList c (Fin.cons p.1 p.2)) : ℂ) *
        (∏ i : Fin (d + 2), (z i) ^ (2 * Fin.cons p.1 p.2 i)) = A p + fB p.1 * hB p.2
    rw [htbl, finiteTStarLevelN_replicate_two_append_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_add, Complex.ofReal_sum, add_mul,
      Finset.sum_mul, A, fB, hB, g, z']
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkp : k ≤ p.1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hexp : 2 * p.1 = 2 * (p.1 - k) + 2 * k := by omega
      change ((1 / (N * (n + 1) + a : ℝ) ^ (2 * (p.1 - k)) *
          finiteTStarLevelN N a n (twoBlockList c (Fin.cons k p.2)) : ℝ) : ℂ) *
          ((z 0) ^ (2 * p.1) * ∏ i : Fin (d + 1), (z i.succ) ^ (2 * p.2 i)) = _
      rw [hexp, pow_add]; push_cast; ring
    · rw [pow_add]; push_cast; ring
  rw [hLHS, Summable.tsum_add hcauchy.1 hB_sum, hcauchy.2]
  have hA_val : ∑' p : ℕ × (Fin (d + 1) → ℕ), g p.1 p.2 = finiteGenFun N a n c z := by
    rw [finiteGenFun_eq, ← e.symm.tsum_eq]
    refine tsum_congr fun p => ?_
    change g p.1 p.2 = (finiteTStarLevelN N a n (twoBlockList c (Fin.cons p.1 p.2)) : ℂ) *
      ∏ i : Fin (d + 2), (z i) ^ (2 * Fin.cons p.1 p.2 i)
    rw [Fin.prod_univ_succ]; rfl
  have hB_val :
      ∑' p : ℕ × (Fin (d + 1) → ℕ), fB p.1 * hB p.2 =
        ((N * (n + 1) + a : ℂ) ^ (2 - (c 0 : ℤ)) / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)) *
          finiteGenFun N a (n + 1) c' z' := by
    rw [← tsum_mul_tsum_of_summable_norm hfB_norm hhB_norm]
    congr 1
    have htsum_fB : ∑' b₀ : ℕ, fB b₀ =
        (1 / (N * (n + 1) + a : ℂ) ^ (c 0)) *
          ((N * (n + 1) + a : ℂ) ^ 2 / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)) := by
      simp only [fB, tsum_mul_left]
      congr 1; have hg0 := (geom_sq_hasSum hM (hz 0)).tsum_eq; rwa [hMn] at hg0
    rw [htsum_fB, zpow_sub₀ hM0, zpow_two, zpow_natCast]; ring
  rw [hA_val, hB_val]

/-! ### Theorem 2.3 (`main.tex:250-262, 276-382`) -/

private theorem sum_deltaIdx {d : ℕ} (c : Fin d → ℕ) :
    ∑ i : Fin (d + 1), deltaIdx c i = 3 + 2 * ∑ j : Fin d, delta (c j) := by
  simp_rw [deltaIdx_eq]; rw [Finset.sum_add_distrib]
  have h1 : ∑ i : Fin (d + 1), delta (cExt c i.castSucc) = 1 + ∑ j : Fin d, delta (c j) := by
    rw [Fin.sum_univ_succ, Fin.castSucc_zero, cExt_zero, delta_one]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [cExt_succ_castSucc]
  have h2 : ∑ i : Fin (d + 1), delta (cExt c i.succ) = (∑ j : Fin d, delta (c j)) + 2 := by
    rw [Fin.sum_univ_castSucc, Fin.succ_last, cExt_last, delta_zero]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl, cExt_succ_castSucc]
  rw [h1, h2]; omega

private theorem finiteGenFunRHS_zero (N a : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    finiteGenFunRHS N a 0 c z = finiteGenFun N a 0 c z := by
  rw [finiteGenFun_zero N a ha c z hz, finiteGenFunRHS_eq, range_one, sum_singleton]
  have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0
  have hbeta : betaKernel N a 0 0 = (a : ℝ) / 2 := by
    rw [betaKernel_eq]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add,
      ascPochhammer_one, Polynomial.eval_X]
    field_simp [hN, ha0]
  rw [hbeta, tildeD_eq]
  let u : AntitoneChain d 0 := ⟨fun _ => 0, fun _ _ _ => le_rfl, rfl⟩
  rw [sum_eq_single u (fun k _ hk => absurd (Subtype.ext (funext fun i => Fin.eq_zero (k.1 i))) hk)
    (fun h => absurd (mem_univ u) h)]
  rw [show tildeDLead N a (u.1 (Fin.last d) : ℕ) = 1 / (a : ℝ) by simp [tildeDLead, u]]
  have hfac : ∀ i : Fin (d + 1), tildeDFac N a c z u i =
      (((a : ℂ) ^ ((deltaIdx c i : ℤ) - 3)) * ((a : ℂ) ^ 2 / ((a : ℂ) ^ 2 - (z i) ^ 2))) *
        (wHash N a (prevIndex u i) (u.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1) : ℂ) := by
    intro i; unfold tildeDFac
    simp only [u, Fin.val_zero, zero_mul, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add]
    rw [show (a : ℂ) ^ ((deltaIdx c i : ℤ) - 1) = (a : ℂ) ^ ((deltaIdx c i : ℤ) - 3) * (a : ℂ) ^ 2
      by rw [← zpow_natCast, ← zpow_add₀ haC]; congr 1; omega]
    ring
  simp_rw [hfac, Finset.prod_mul_distrib]
  have hw : ∏ i : Fin (d + 1), (wHash N a (prevIndex u i) (u.1 i : ℕ)
      (List.replicate (cExt c i.castSucc - 3) 1) : ℂ) =
      (2 : ℂ) * (a : ℂ) ^ (-(∑ j : Fin d, ((c j - 3 : ℕ) : ℤ))) := by
    rw [Fin.prod_univ_succ, prevIndex_zero, wHash_neg_one]; congr 1
    have hs : ∀ j : Fin d, (wHash N a (prevIndex u j.succ) (u.1 j.succ : ℕ)
        (List.replicate (cExt c j.succ.castSucc - 3) 1) : ℂ) =
        (a : ℂ) ^ (-((c j - 3 : ℕ) : ℤ)) := fun j => by
      rw [prevIndex_succ]
      have hp : ((u.1 j.castSucc : ℕ) : ℤ) = 0 := rfl
      rw [hp, cExt_succ_castSucc, wHash_zero_zero, List.sum_replicate, smul_eq_mul, mul_one]
      push_cast; rw [zpow_neg, zpow_natCast, one_div]
    simp_rw [hs]; rw [prod_zpow_eq_zpow_sum Finset.univ haC, Finset.sum_neg_distrib]
  rw [hw, prod_zpow_eq_zpow_sum Finset.univ haC]
  have hexp : (∑ i : Fin (d + 1), ((deltaIdx c i : ℤ) - 3)) +
      -(∑ j : Fin d, ((c j - 3 : ℕ) : ℤ)) = -((∑ j : Fin d, c j : ℕ) : ℤ) := by
    have hs1 : ∑ i : Fin (d + 1), ((deltaIdx c i : ℤ) - 3) =
        (3 + 2 * ∑ j : Fin d, (delta (c j) : ℤ)) - 3 * (d + 1 : ℤ) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := congrArg (fun m : ℕ => (m : ℤ)) (sum_deltaIdx c); push_cast at this ⊢; linarith
    have hs2 : ∑ j : Fin d, ((c j - 3 : ℕ) : ℤ) =
        (∑ j : Fin d, (c j : ℤ)) + 2 * (∑ j : Fin d, (delta (c j) : ℤ)) - 3 * (d : ℤ) := by
      have hpt : ∀ j : Fin d, ((c j - 3 : ℕ) : ℤ) = (c j : ℤ) + 2 * (delta (c j) : ℤ) - 3 := by
        intro j; have ⟨hge, hne⟩ := hc j
        by_cases h1 : c j = 1
        · simp [h1]
        · rw [delta_of_two_le (by omega)]; omega
      simp_rw [hpt]
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]
      simp [mul_comm]
    push_cast; linarith
  have hcomb : (a : ℂ) ^ (∑ i : Fin (d + 1), ((deltaIdx c i : ℤ) - 3)) *
      (a : ℂ) ^ (-(∑ j : Fin d, ((c j - 3 : ℕ) : ℤ))) = 1 / (a : ℂ) ^ (∑ j : Fin d, c j) := by
    rw [← zpow_add₀ haC, hexp, zpow_neg, zpow_natCast, one_div]
  calc
    (((a : ℝ) / 2 : ℝ) : ℂ) * (((1 / (a : ℝ) : ℝ) : ℂ) *
        ((a : ℂ) ^ (∑ i : Fin (d + 1), ((deltaIdx c i : ℤ) - 3)) *
          (∏ i : Fin (d + 1), (a : ℂ) ^ 2 / ((a : ℂ) ^ 2 - (z i) ^ 2)) *
          (2 * (a : ℂ) ^ (-(∑ j : Fin d, ((c j - 3 : ℕ) : ℤ))))))
      = (((a : ℂ) / 2) * (1 / (a : ℂ)) * 2) *
        ((a : ℂ) ^ (∑ i : Fin (d + 1), ((deltaIdx c i : ℤ) - 3)) *
          (a : ℂ) ^ (-(∑ j : Fin d, ((c j - 3 : ℕ) : ℤ)))) *
        ∏ i : Fin (d + 1), (a : ℂ) ^ 2 / ((a : ℂ) ^ 2 - (z i) ^ 2) := by push_cast; ring
    _ = (1 / (a : ℂ) ^ (∑ j : Fin d, c j)) *
        ∏ i : Fin (d + 1), (a : ℂ) ^ 2 / ((a : ℂ) ^ 2 - (z i) ^ 2) := by
      rw [hcomb]; field_simp [haC]

private theorem betaKernel_step_identity {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    {n k₀ : ℕ} (hk₀ : k₀ ≤ n) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ((N * (n + 1) + a : ℂ) ^ 2 / ((N * (n + 1) + a : ℂ) ^ 2 - z₀ ^ 2)) *
      (betaKernel N a k₀ n : ℂ) - (betaKernel N a k₀ (n + 1) : ℂ) =
    -(betaKernel N a k₀ (n + 1) : ℂ) *
      (((N * k₀ + a : ℂ) ^ 2 - z₀ ^ 2) / ((N * (n + 1) + a : ℂ) ^ 2 - z₀ ^ 2)) := by
  have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'
  have hx := two_a_div_N_pos ha haN
  have hP0 := ascPochhammer_eval_ne_zero hx (n + k₀ + 1)
  have hden := sq_sub_sq_ne_zero N ha (n + 1) hz₀; push_cast at hden
  have hratioR :
      (N * (n + 1) + a : ℝ) ^ 2 * betaKernel N a k₀ n =
        betaKernel N a k₀ (n + 1) * ((N * (n + 1) + a : ℝ) ^ 2 - (N * k₀ + a : ℝ) ^ 2) := by
    rw [betaKernel_eq, betaKernel_eq]
    have hP_a := ascPochhammer_succ_eval (n + 1) ((a : ℝ) / N)
    have hP_2a : (ascPochhammer ℝ (n + 1 + k₀ + 1)).eval ((2 * a : ℝ) / N) =
        (ascPochhammer ℝ (n + k₀ + 1)).eval ((2 * a : ℝ) / N) *
          ((2 * a : ℝ) / N + (n + k₀ + 1 : ℕ)) := by
      rw [show n + 1 + k₀ + 1 = (n + k₀ + 1) + 1 by omega]
      exact ascPochhammer_succ_eval (n + k₀ + 1) ((2 * a : ℝ) / N)
    have hfac : (n + 1 - k₀).factorial = (n + 1 - k₀) * (n - k₀).factorial := by
      rw [show n + 1 - k₀ = (n - k₀) + 1 by omega, Nat.factorial_succ]
    have hf0 : ((n - k₀).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hnk : ((n + 1 - k₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hden2 : ((2 * a : ℝ) / N + (n + k₀ + 1 : ℕ)) ≠ 0 := by positivity
    rw [hP_a, hP_2a, hfac, Nat.cast_mul]; field_simp [hN, hP0, hf0, hnk, hden2]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hratio := congrArg (fun r : ℝ => (r : ℂ)) hratioR
  push_cast at hratio; field_simp [hden]; linear_combination hratio

private theorem antitoneChain_heq {d m n : ℕ} (h : m = n)
    (a : AntitoneChain d m) (b : AntitoneChain d n)
    (hab : ∀ i, (a.1 i : ℕ) = (b.1 i : ℕ)) : HEq a b := by
  subst h; exact heq_of_eq (Subtype.ext (funext fun i => Fin.ext (hab i)))

private def antitoneChainSuccEquiv (d k₀ : ℕ) :
    AntitoneChain (d + 1) k₀ ≃ Σ k₁ : Fin (k₀ + 1), AntitoneChain d k₁.1 where
  toFun k :=
    ⟨k.1 (Fin.succ 0),
      ⟨fun i => ⟨(k.1 i.succ : ℕ),
          Nat.lt_succ_of_le (k.2.1 (Fin.succ_le_succ_iff.2 (Fin.zero_le i)))⟩,
       fun _ _ hij => k.2.1 (Fin.succ_le_succ_iff.2 hij), rfl⟩⟩
  invFun p :=
    ⟨Fin.cons ⟨k₀, Nat.lt_succ_self k₀⟩
        (fun i => ⟨(p.2.1 i : ℕ), Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ (p.2.1 i).2)
          (Nat.le_of_lt_succ p.1.2))⟩),
      ⟨fun i j hij => by
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact le_rfl
          | succ j' => exact le_trans (Nat.le_of_lt_succ (p.2.1 j').2) (Nat.le_of_lt_succ p.1.2)
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
          | succ j' => exact p.2.2.1 (Fin.succ_le_succ_iff.1 hij),
       rfl⟩⟩
  left_inv k := Subtype.ext (funext fun i => by
    cases i using Fin.cases with
    | zero => exact Fin.ext k.2.2.symm
    | succ i' => rfl)
  right_inv p := Sigma.ext (Fin.ext p.2.2.2) (antitoneChain_heq p.2.2.2 _ _ fun _ => rfl)

private theorem sum_range_sum_range_swap {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : ℕ → ℕ → α) :
    ∑ k₀ ∈ Finset.range (m + 1), ∑ k₁ ∈ Finset.range (k₀ + 1), f k₀ k₁ =
      ∑ k₁ ∈ Finset.range (m + 1), ∑ k₀ ∈ Finset.Icc k₁ m, f k₀ k₁ := by
  have h2 : Finset.range (m + 1) = Finset.Icc 0 m := by ext j; simp
  rw [h2, Finset.sum_congr rfl fun k₀ _ =>
    Finset.sum_congr (by ext j; simp : Finset.range (k₀ + 1) = Finset.Icc 0 k₀) fun _ _ => rfl]
  exact sum_Icc_sum_Icc_swap f

private theorem inner_k0_sum_c_eq_one {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    {m k₁ : ℕ} (hk₁ : k₁ ≤ m) :
    ∑ k₀ ∈ Finset.Icc k₁ m,
      ((N * k₀ + a : ℝ) /
        (((m - k₀).factorial : ℝ) * (ascPochhammer ℝ (m + k₀ + 1)).eval ((2 * a : ℝ) / N))) *
      (2 : ℝ) ^ tri k₀ k₁ =
    (N * m + a : ℝ) /
      (((m - k₁).factorial : ℝ) * (ascPochhammer ℝ (m + k₁ + 1)).eval ((2 * a : ℝ) / N)) := by
  have hN : (N : ℝ) ≠ 0 := (nat_pos_of_le ha haN).ne'
  have hsplit : Finset.Icc k₁ m = insert k₁ (Finset.Icc (k₁ + 1) m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp only [tri_self, pow_zero, mul_one]
  have hrest :
      ∑ k₀ ∈ Finset.Icc (k₁ + 1) m,
        ((N * k₀ + a : ℝ) /
          (((m - k₀).factorial : ℝ) * (ascPochhammer ℝ (m + k₀ + 1)).eval ((2 * a : ℝ) / N))) *
        (2 : ℝ) ^ tri k₀ k₁ =
      (N : ℝ) * ∑ k₀ ∈ Finset.Icc (k₁ + 1) m,
        (2 * ((k₀ : ℝ) + (a : ℝ) / N)) /
          (((m - k₀).factorial : ℝ) * (ascPochhammer ℝ (m + k₀ + 1)).eval ((2 * a : ℝ) / N)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₀ hk₀ => ?_
    have hne : (k₀ : ℤ) ≠ (k₁ : ℤ) := by have := (Finset.mem_Icc.1 hk₀).1; omega
    rw [tri_of_ne hne, pow_one]; field_simp [hN]
  rw [hrest, lemma_2_1_pos N a m k₁ ha haN hk₁]; ring

private noncomputable def tildeDTailTerm (N a : ℕ) {d : ℕ} (c : Fin (d + 1) → ℕ)
    (z : Fin (d + 2) → ℂ) (k₁ : ℕ) (k' : AntitoneChain d k₁) : ℂ :=
  (tildeDLead N a (k'.1 (Fin.last d) : ℕ) : ℂ) *
    (((-1 : ℂ) ^ (k₁ * deltaIdx c (Fin.succ 0)) *
        ((N * k₁ + a : ℂ) ^ ((deltaIdx c (Fin.succ 0) : ℤ) - 1)) /
          ((N * k₁ + a : ℂ) ^ 2 - (z (Fin.succ 0)) ^ 2)) *
      ∏ j : Fin d, tildeDFac N a (fun i => c i.succ) (fun i => z i.succ) k' j.succ)

private noncomputable def tildeDTailSum (N a : ℕ) {d : ℕ} (c : Fin (d + 1) → ℕ)
    (z : Fin (d + 2) → ℂ) (k₁ : ℕ) : ℂ :=
  ∑ k' : AntitoneChain d k₁, tildeDTailTerm N a c z k₁ k'

private theorem tildeD_succ_unpack (N a : ℕ) {d : ℕ} (c : Fin (d + 1) → ℕ)
    (z : Fin (d + 2) → ℂ) (k₀ : ℕ) :
    tildeD N a c z k₀ =
      ∑ k₁ ∈ Finset.range (k₀ + 1),
        (2 * ((-1 : ℂ) ^ (k₀ * (1 + delta (c 0))) * (N * k₀ + a : ℂ) ^ (delta (c 0)) /
          ((N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2)) *
          (wHash N a k₀ k₁ (List.replicate (c 0 - 3) 1) : ℂ)) *
        tildeDTailSum N a c z k₁ := by
  rw [tildeD_eq]; unfold tildeDTailSum
  let W : ℕ → ℂ := fun k₁ =>
    2 * ((-1 : ℂ) ^ (k₀ * (1 + delta (c 0))) * (N * k₀ + a : ℂ) ^ (delta (c 0)) /
      ((N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2)) *
      (wHash N a k₀ k₁ (List.replicate (c 0 - 3) 1) : ℂ)
  rw [Fintype.sum_equiv (antitoneChainSuccEquiv d k₀) _
    (fun p : Σ k₁ : Fin (k₀ + 1), AntitoneChain d k₁.1 =>
      W p.1.1 * tildeDTailTerm N a c z p.1.1 p.2)]
  · rw [Fintype.sum_sigma]; dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun k₁ => ∑ k' : AntitoneChain d k₁,
      W k₁ * tildeDTailTerm N a c z k₁ k')]
    exact Finset.sum_congr rfl fun k₁ _ => (Finset.mul_sum _ _ _).symm
  · intro k
    have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
    have h0_w : (wHash N a (prevIndex k 0) (k.1 0 : ℕ)
        (List.replicate (cExt c (0 : Fin (d + 2)).castSucc - 3) 1) : ℂ) = 2 := by
      rw [prevIndex_zero, wHash_neg_one]; norm_num
    have h0_d := deltaIdx_zero_of_succ c
    have h0_exp : (N * k₀ + a : ℂ) ^ ((deltaIdx c 0 : ℤ) - 1) =
        (N * k₀ + a : ℂ) ^ (delta (c 0)) := by rw [h0_d]; push_cast; simp
    have h1_prev : prevIndex k (Fin.succ 0) = (k₀ : ℤ) := by
      rw [prevIndex_succ, Fin.castSucc_zero, hk0]
    have h1_c : cExt c (Fin.succ 0 : Fin (d + 2)).castSucc = c 0 := cExt_succ_castSucc c 0
    have htail :
        ∏ j : Fin d, tildeDFac N a c z k j.succ.succ =
        ∏ j : Fin d, tildeDFac N a (fun i => c i.succ) (fun i => z i.succ)
          (antitoneChainSuccEquiv d k₀ k).2 j.succ := by
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold tildeDFac
      have hd_eq : deltaIdx c j.succ.succ = deltaIdx (fun i => c i.succ) j.succ := by
        rw [deltaIdx_succ_of_succ, deltaIdx_eq, cExt_succ_castSucc]
      have hp_eq : prevIndex k j.succ.succ =
          prevIndex (antitoneChainSuccEquiv d k₀ k).2 j.succ := by
        rw [prevIndex_succ, prevIndex_succ]; rfl
      have hc_eq : cExt c j.succ.succ.castSucc = cExt (fun i => c i.succ) j.succ.castSucc := by
        rw [cExt_succ_castSucc, cExt_succ_castSucc]
      rw [hd_eq, hp_eq, hc_eq]; rfl
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, htail]
    unfold tildeDTailTerm; dsimp only [tildeDFac]
    rw [h0_w, hk0, h0_exp, h0_d, h1_prev, h1_c]
    have hlast : Fin.last (d + 1) = (Fin.last d).succ := rfl
    dsimp only [W, tildeDLead, antitoneChainSuccEquiv, Equiv.coe_fn_mk]
    rw [hlast]; ring

private theorem tildeD_succ_reassemble {N a : ℕ} (ha : 1 ≤ a) {d : ℕ}
    (c : Fin (d + 1) → ℕ) (hc0 : 1 ≤ c 0) (z : Fin (d + 2) → ℂ) (k₁ : ℕ) :
    tildeD N a (fun i => c i.succ) (fun i => z i.succ) k₁ =
      2 * ((-1 : ℂ) ^ (k₁ * (1 - delta (c 0))) * (N * k₁ + a : ℂ) ^ (1 - delta (c 0))) *
        tildeDTailSum N a c z k₁ := by
  rw [tildeD_eq]; unfold tildeDTailSum tildeDTailTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  have hk'0 : (k'.1 0 : ℕ) = k₁ := k'.2.2
  have h0_w : (wHash N a (prevIndex k' 0) (k'.1 0 : ℕ)
      (List.replicate (cExt (fun i => c i.succ) (0 : Fin (d + 1)).castSucc - 3) 1) : ℂ) = 2 := by
    rw [prevIndex_zero, wHash_neg_one]; norm_num
  have hd_rel : deltaIdx (fun i => c i.succ) 0 = deltaIdx c (Fin.succ 0) + (1 - delta (c 0)) := by
    have h1 : deltaIdx c (Fin.succ 0) =
        delta (c 0) + delta (cExt (fun i => c i.succ) (Fin.succ 0)) := deltaIdx_succ_of_succ c 0
    have h2 : deltaIdx (fun i => c i.succ) 0 =
        1 + delta (cExt (fun i => c i.succ) (Fin.succ 0)) := by
      rw [deltaIdx_eq, Fin.castSucc_zero, cExt_zero, delta_one]
    have hle := delta_le_one_of_pos hc0; omega
  have hNka : (N * k₁ + a : ℂ) ≠ 0 := by exact_mod_cast (N_mul_add_a_pos N ha k₁).ne'
  have hsign :
      (-1 : ℂ) ^ (k₁ * deltaIdx (fun i => c i.succ) 0) =
        (-1 : ℂ) ^ (k₁ * (1 - delta (c 0))) * (-1 : ℂ) ^ (k₁ * deltaIdx c (Fin.succ 0)) := by
    rw [hd_rel, mul_add, pow_add, mul_comm]
  have hpow :
      (N * k₁ + a : ℂ) ^ ((deltaIdx (fun i => c i.succ) 0 : ℤ) - 1) =
        (N * k₁ + a : ℂ) ^ (1 - delta (c 0)) *
          (N * k₁ + a : ℂ) ^ ((deltaIdx c (Fin.succ 0) : ℤ) - 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hNka]
    congr 1; have := congrArg (fun m : ℕ => (m : ℤ)) hd_rel; push_cast at this; omega
  rw [Fin.prod_univ_succ]; dsimp only [tildeDFac]; rw [h0_w, hk'0, hsign, hpow]; ring

private theorem inner_k0_sum_eval {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N)
    {m k₁ c₀ : ℕ} (hk₁ : k₁ ≤ m) (hc0 : 1 ≤ c₀ ∧ c₀ ≠ 2) :
    ∑ k₀ ∈ Finset.Icc k₁ m,
      ((-1 : ℂ) ^ (k₀ * (1 + delta c₀)) * (N * k₀ + a : ℂ) ^ (delta c₀) /
        ((((m - k₀).factorial : ℝ) *
          (ascPochhammer ℝ (m + k₀ + 1)).eval ((2 * a : ℝ) / N) : ℝ) : ℂ) *
        (wHash N a k₀ k₁ (List.replicate (c₀ - 3) 1) : ℂ)) =
    (N * m + a : ℂ) ^ (2 - (c₀ : ℤ)) *
      ((-1 : ℂ) ^ (k₁ * (1 - delta c₀)) * (N * k₁ + a : ℂ) ^ (1 - delta c₀)) /
      ((((m - k₁).factorial : ℝ) *
        (ascPochhammer ℝ (m + k₁ + 1)).eval ((2 * a : ℝ) / N) : ℝ) : ℂ) := by
  by_cases hc1 : c₀ = 1
  · subst hc1
    simp only [delta_one, Nat.reduceAdd, Nat.reduceSub, List.replicate_zero, wHash_nil,
      Nat.cast_one, pow_one, Nat.sub_self, mul_zero, pow_zero, mul_one]
    have hR := congrArg (fun r : ℝ => (r : ℂ)) (inner_k0_sum_c_eq_one ha haN hk₁)
    push_cast at hR ⊢
    have heven : ∀ k₀ : ℕ, (-1 : ℂ) ^ (k₀ * 2) = 1 := fun k₀ => by rw [mul_comm, pow_mul]; norm_num
    simp_rw [heven, one_mul]; rw [zpow_one]; exact hR
  · have hc3 : 3 ≤ c₀ := by omega
    rw [delta_of_two_le (by omega)]
    simp only [add_zero, mul_one, pow_zero, Nat.sub_zero, pow_one]
    have hR := congrArg (fun r : ℝ => (r : ℂ)) (lemma_2_2 N a m k₁ (c₀ - 3) ha haN hk₁)
    push_cast at hR ⊢; rw [hR]
    have hexp : (c₀ - 3 : ℕ) + 1 = c₀ - 2 := by omega
    have hzpow : (N * m + a : ℂ) ^ (2 - (c₀ : ℤ)) = 1 / (N * m + a : ℂ) ^ (c₀ - 2) := by
      rw [show (2 : ℤ) - (c₀ : ℤ) = -((c₀ - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
    rw [hexp, hzpow]; ring

private theorem finiteGenFunRHS_step {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (n d : ℕ)
    (c : Fin (d + 1) → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2)
    (z : Fin (d + 2) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    ((N * (n + 1) + a : ℂ) ^ 2 / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)) *
      finiteGenFunRHS N a n c z - finiteGenFunRHS N a (n + 1) c z =
    -((N * (n + 1) + a : ℂ) ^ (2 - (c 0 : ℤ)) / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)) *
      finiteGenFunRHS N a (n + 1) (fun i => c i.succ) (fun i => z i.succ) := by
  have hden0 := sq_sub_sq_ne_zero N ha (n + 1) (hz 0); push_cast at hden0
  have hcomb :
      ((N * (n + 1) + a : ℂ) ^ 2 / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)) *
        finiteGenFunRHS N a n c z - finiteGenFunRHS N a (n + 1) c z =
      ∑ k₀ ∈ Finset.range (n + 2),
        (-(betaKernel N a k₀ (n + 1) : ℂ) *
          (((N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2) / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2))) *
          tildeD N a c z k₀ := by
    rw [finiteGenFunRHS_eq, finiteGenFunRHS_eq, sum_range_succ (n := n + 1), mul_sum,
      sum_range_succ (n := n + 1), sub_add_eq_sub_sub, ← sum_sub_distrib, sub_eq_add_neg, ← neg_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k₀ hk₀ => ?_
      rw [← mul_assoc, ← sub_mul,
        betaKernel_step_identity ha haN (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₀)) (hz 0)]
    · push_cast; rw [div_self hden0, mul_one]
  rw [hcomb]
  let C : ℂ := -(2 : ℂ) * (N : ℂ) *
    ((((ascPochhammer ℝ (n + 2)).eval ((a : ℝ) / N) : ℝ) : ℂ) ^ 2) /
    ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2)
  have hunpack : ∀ k₀ ∈ Finset.range (n + 2),
      (-(betaKernel N a k₀ (n + 1) : ℂ) *
        (((N * k₀ + a : ℂ) ^ 2 - (z 0) ^ 2) / ((N * (n + 1) + a : ℂ) ^ 2 - (z 0) ^ 2))) *
        tildeD N a c z k₀ =
      ∑ k₁ ∈ Finset.range (k₀ + 1),
        (C * ((-1 : ℂ) ^ (k₀ * (1 + delta (c 0))) * (N * k₀ + a : ℂ) ^ (delta (c 0)) /
          ((((n + 1 - k₀).factorial : ℝ) *
            (ascPochhammer ℝ (n + 1 + k₀ + 1)).eval ((2 * a : ℝ) / N) : ℝ) : ℂ) *
          (wHash N a k₀ k₁ (List.replicate (c 0 - 3) 1) : ℂ))) *
        tildeDTailSum N a c z k₁ := by
    intro k₀ _
    rw [tildeD_succ_unpack, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hdenk := sq_sub_sq_ne_zero N ha k₀ (hz 0)
    dsimp only [C]; rw [betaKernel_eq]; push_cast; field_simp [hdenk, hden0]
  rw [Finset.sum_congr rfl hunpack, sum_range_sum_range_swap (n + 1), finiteGenFunRHS_eq, mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  have hk₁n : k₁ ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₁)
  rw [← Finset.sum_mul, ← Finset.mul_sum, inner_k0_sum_eval ha haN hk₁n (hc 0),
    tildeD_succ_reassemble ha c (hc 0).1 z k₁]
  dsimp only [C]; rw [betaKernel_eq]; push_cast; ring

/-- Theorem 2.3 (`main.tex:250-262`): explicit formula for the finite
generating function $D_n(\boldsymbol{c}; \boldsymbol{z})$. -/
theorem theorem_2_3 (N a n : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    finiteGenFun N a n c z = finiteGenFunRHS N a n c z := by
  suffices h : ∀ s n d : ℕ, n + d = s →
      ∀ (c : Fin d → ℕ), (∀ i, 1 ≤ c i ∧ c i ≠ 2) →
      ∀ (z : Fin (d + 1) → ℂ), (∀ j, ‖z j‖ < 1) →
      finiteGenFun N a n c z = finiteGenFunRHS N a n c z from
    h (n + d) n d rfl c hc z hz
  intro s
  induction s with
  | zero =>
    intro n d hnd c hc z hz
    obtain rfl : n = 0 := by omega
    exact (finiteGenFunRHS_zero N a ha haN c hc z hz).symm
  | succ s ih =>
    intro n d hnd c hc z hz
    cases n with
    | zero => exact (finiteGenFunRHS_zero N a ha haN c hc z hz).symm
    | succ n =>
      cases d with
      | zero => exact finiteGenFun_d_zero_eq_rhs N a (n + 1) ha haN c z hz
      | succ d =>
        have ih1 := ih n (d + 1) (by omega) c hc z hz
        have ih2 := ih (n + 1) d (by omega) (fun i => c i.succ) (fun i => hc i.succ)
          (fun i => z i.succ) (fun i => hz i.succ)
        rw [finiteGenFun_recurrence N a ha n d c z hz, ih1, ih2]
        linear_combination finiteGenFunRHS_step ha haN n d c hc z hz

/-! ### Corollary 2.4 (`main.tex:266-274`) -/

private theorem hasSum_fin_succ_slice {k : ℕ} {C : (Fin (k + 1) → ℕ) → ℝ}
    {g : (Fin (k + 1) → ℝ) → ℝ}
    (hC : ∀ x : Fin (k + 1) → ℝ, (∀ i, 0 < x i ∧ x i < 1) →
      HasSum (fun b : Fin (k + 1) → ℕ => C b * ∏ i, (x i) ^ (2 * b i)) (g x))
    {x' : Fin k → ℝ} (hx' : ∀ i, 0 < x' i ∧ x' i < 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ m, Summable (fun b' : Fin k → ℕ =>
      C (Fin.cons m b') * ∏ i : Fin k, (x' i) ^ (2 * b' i))) ∧
    HasSum (fun m : ℕ =>
      (∑' b' : Fin k → ℕ, C (Fin.cons m b') * ∏ i : Fin k, (x' i) ^ (2 * b' i)) *
        q ^ (2 * m)) (g (Fin.cons q x')) := by
  have hqx : ∀ i : Fin (k + 1), 0 < Fin.cons (α := fun _ => ℝ) q x' i ∧
      Fin.cons (α := fun _ => ℝ) q x' i < 1 := fun i => by
    cases i using Fin.cases with
    | zero => exact ⟨hq0, hq1⟩
    | succ i' => exact hx' i'
  have hsum_rw : HasSum (fun p : ℕ × (Fin k → ℕ) =>
      (C (Fin.cons p.1 p.2) * ∏ i : Fin k, (x' i) ^ (2 * p.2 i)) * q ^ (2 * p.1))
      (g (Fin.cons q x')) := by
    refine ((piFinSuccEquiv ℕ k).symm.hasSum_iff.2 (hC (Fin.cons q x') hqx)).congr_fun fun p => ?_
    change (C (Fin.cons p.1 p.2) * ∏ i : Fin k, (x' i) ^ (2 * p.2 i)) * q ^ (2 * p.1) =
      C (Fin.cons p.1 p.2) * ∏ i : Fin (k + 1),
        Fin.cons (α := fun _ => ℝ) q x' i ^ (2 * Fin.cons p.1 p.2 i)
    rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
  have hfiber_q : ∀ m : ℕ, Summable (fun b' : Fin k → ℕ =>
      (C (Fin.cons m b') * ∏ i : Fin k, (x' i) ^ (2 * b' i)) * q ^ (2 * m)) :=
    fun m => hsum_rw.summable.comp_injective (Prod.mk_right_injective m)
  have hfiber : ∀ m : ℕ, Summable (fun b' : Fin k → ℕ =>
      C (Fin.cons m b') * ∏ i : Fin k, (x' i) ^ (2 * b' i)) := fun m => by
    have hqne : q ^ (2 * m) ≠ 0 := pow_ne_zero _ hq0.ne'
    exact ((hfiber_q m).mul_right (q ^ (2 * m))⁻¹).congr fun b' => by field_simp [hqne]
  refine ⟨hfiber, ?_⟩
  have hsig : HasSum (fun s : Σ _ : ℕ, (Fin k → ℕ) =>
      (C (Fin.cons s.1 s.2) * ∏ i : Fin k, (x' i) ^ (2 * s.2 i)) * q ^ (2 * s.1))
      (g (Fin.cons q x')) :=
    (Equiv.sigmaEquivProd ℕ (Fin k → ℕ)).hasSum_iff.2 hsum_rw
  exact (hsig.sigma (fun m => (hfiber_q m).hasSum)).congr_fun fun m => by rw [tsum_mul_right]

private theorem eq_of_hasSum_pi_pow_two_mul :
    ∀ {k : ℕ} {A B : (Fin k → ℕ) → ℝ} {g : (Fin k → ℝ) → ℝ},
      (∀ x : Fin k → ℝ, (∀ i, 0 < x i ∧ x i < 1) →
        HasSum (fun b : Fin k → ℕ => A b * ∏ i : Fin k, (x i) ^ (2 * b i)) (g x)) →
      (∀ x : Fin k → ℝ, (∀ i, 0 < x i ∧ x i < 1) →
        HasSum (fun b : Fin k → ℕ => B b * ∏ i : Fin k, (x i) ^ (2 * b i)) (g x)) →
      ∀ b : Fin k → ℕ, A b = B b
  | 0, A, B, g, hA, hB, b => by
    have h1 := (hA Fin.elim0 (fun i => i.elim0)).tsum_eq
    have h2 := (hB Fin.elim0 (fun i => i.elim0)).tsum_eq
    rw [tsum_fintype, Fintype.sum_unique, Fin.prod_univ_zero, mul_one] at h1 h2
    have hb : b = (@default (Fin 0 → ℕ) Unique.instInhabited) := Subsingleton.elim _ _
    rw [hb]; exact h1.trans h2.symm
  | k + 1, A, B, g, hA, hB, b => by
    have hslice : ∀ x' : Fin k → ℝ, (∀ i, 0 < x' i ∧ x' i < 1) →
        HasSum (fun b' : Fin k → ℕ => A (Fin.cons (b 0) b') * ∏ i : Fin k, (x' i) ^ (2 * b' i))
          (∑' b' : Fin k → ℕ, A (Fin.cons (b 0) b') * ∏ i : Fin k, (x' i) ^ (2 * b' i)) ∧
        HasSum (fun b' : Fin k → ℕ => B (Fin.cons (b 0) b') * ∏ i : Fin k, (x' i) ^ (2 * b' i))
          (∑' b' : Fin k → ℕ, A (Fin.cons (b 0) b') * ∏ i : Fin k, (x' i) ^ (2 * b' i)) := by
      intro x' hx'
      have heq_m := MultipleZeta.eq_of_hasSum_mul_pow_two_mul
        (fun hq0 hq1 => (hasSum_fin_succ_slice hA hx' hq0 hq1).2)
        (fun hq0 hq1 => (hasSum_fin_succ_slice hB hx' hq0 hq1).2) (b 0)
      have h0 : (0 : ℝ) < 1 / 2 := by norm_num
      have h1 : (1 / 2 : ℝ) < 1 := by norm_num
      have hAsum := (hasSum_fin_succ_slice hA hx' h0 h1).1 (b 0)
      have hBsum := (hasSum_fin_succ_slice hB hx' h0 h1).1 (b 0)
      exact ⟨hAsum.hasSum, heq_m.symm ▸ hBsum.hasSum⟩
    have hres := eq_of_hasSum_pi_pow_two_mul
      (A := fun b' => A (Fin.cons (b 0) b')) (B := fun b' => B (Fin.cons (b 0) b'))
      (g := fun x' => ∑' b' : Fin k → ℕ, A (Fin.cons (b 0) b') * ∏ i, (x' i) ^ (2 * b' i))
      (fun x' hx' => (hslice x' hx').1) (fun x' hx' => (hslice x' hx').2) (fun i => b i.succ)
    have hbe : Fin.cons (b 0) (fun i : Fin k => b i.succ) = b :=
      funext fun i => by cases i using Fin.cases <;> rfl
    rwa [hbe] at hres

private theorem real_geom_inv_hasSum {M : ℝ} (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun m : ℕ => x ^ (2 * m) / M ^ (2 * m + 2)) (1 / (M ^ 2 - x ^ 2)) := by
  have hM0 : M ≠ 0 := by linarith
  have hden : M ^ 2 - x ^ 2 ≠ 0 := by nlinarith
  have hr : ‖(x / M) ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hdiv : x / M < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith [div_nonneg hx0.le (show 0 ≤ M by linarith)]
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left (1 / M ^ 2)
  rw [show (1 / M ^ 2) * (1 - (x / M) ^ 2)⁻¹ = 1 / (M ^ 2 - x ^ 2) by field_simp [hM0, hden]] at hg
  refine hg.congr_fun fun m => ?_
  rw [pow_add, div_pow, div_pow, ← pow_mul, ← pow_mul]; ring

private theorem tildeDCoef_factor_hasSum {M w s x : ℝ} {δ : ℕ}
    (hM : 1 ≤ M) (hδ : δ ≤ 3) (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun m : ℕ => (s / M ^ (2 * m + 3 - δ)) * w * x ^ (2 * m))
      ((s * M ^ ((δ : ℤ) - 1) / (M ^ 2 - x ^ 2)) * w) := by
  have hM0 : M ≠ 0 := by linarith
  have hg := (real_geom_inv_hasSum hM hx0 hx1).mul_left (s * M ^ ((δ : ℤ) - 1) * w)
  rw [show s * M ^ ((δ : ℤ) - 1) * w * (1 / (M ^ 2 - x ^ 2)) =
      (s * M ^ ((δ : ℤ) - 1) / (M ^ 2 - x ^ 2)) * w by ring] at hg
  refine hg.congr_fun fun m => ?_
  have hpow : M ^ ((δ : ℤ) - 1) / M ^ (2 * m + 2) = 1 / M ^ (2 * m + 3 - δ) := by
    rw [← zpow_natCast, ← zpow_sub₀ hM0, one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega
  calc
    (s / M ^ (2 * m + 3 - δ)) * w * x ^ (2 * m)
      = s * (1 / M ^ (2 * m + 3 - δ)) * w * x ^ (2 * m) := by ring
    _ = s * (M ^ ((δ : ℤ) - 1) / M ^ (2 * m + 2)) * w * x ^ (2 * m) := by rw [← hpow]
    _ = s * M ^ ((δ : ℤ) - 1) * w * (x ^ (2 * m) / M ^ (2 * m + 2)) := by ring

private noncomputable def tildeDFacR (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (x : Fin (d + 1) → ℝ)
    {k₀ : ℕ} (k : AntitoneChain d k₀) (i : Fin (d + 1)) : ℝ :=
  ((-1 : ℝ) ^ ((k.1 i : ℕ) * deltaIdx c i) *
    ((N * (k.1 i : ℕ) + a : ℝ) ^ ((deltaIdx c i : ℤ) - 1)) /
      ((N * (k.1 i : ℕ) + a : ℝ) ^ 2 - (x i) ^ 2)) *
    wHash N a (prevIndex k i) (k.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1)

private noncomputable def tildeDCoefFacR (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (x : Fin (d + 1) → ℝ)
    {k₀ : ℕ} (k : AntitoneChain d k₀) (i : Fin (d + 1)) (m : ℕ) : ℝ :=
  ((-1 : ℝ) ^ ((k.1 i : ℕ) * deltaIdx c i) /
    ((N * (k.1 i : ℕ) + a : ℝ) ^ (2 * m + 3 - deltaIdx c i))) *
    wHash N a (prevIndex k i) (k.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1) *
    (x i) ^ (2 * m)

private theorem tildeDCoef_hasSum (N : ℕ) {a : ℕ} (ha : 1 ≤ a) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (k₀ : ℕ)
    (x : Fin (d + 1) → ℝ) (hx : ∀ i, 0 < x i ∧ x i < 1) :
    HasSum (fun b' : Fin (d + 1) → ℕ =>
      tildeDCoef N a c b' k₀ * ∏ i : Fin (d + 1), (x i) ^ (2 * b' i))
      (tildeD N a c (fun i => (x i : ℂ)) k₀).re := by
  have hre : (tildeD N a c (fun i => (x i : ℂ)) k₀).re =
      ∑ k : AntitoneChain d k₀,
        tildeDLead N a (k.1 (Fin.last d) : ℕ) * ∏ i : Fin (d + 1), tildeDFacR N a c x k i := by
    have hcast : tildeD N a c (fun i => (x i : ℂ)) k₀ =
        ((∑ k : AntitoneChain d k₀,
          tildeDLead N a (k.1 (Fin.last d) : ℕ) *
            ∏ i : Fin (d + 1), tildeDFacR N a c x k i : ℝ) : ℂ) := by
      rw [tildeD_eq]; unfold tildeDFac tildeDFacR; push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hre]
  have hterm : ∀ k : AntitoneChain d k₀,
      HasSum (fun b' : Fin (d + 1) → ℕ => ∏ i : Fin (d + 1), tildeDCoefFacR N a c x k i (b' i))
        (∏ i : Fin (d + 1), tildeDFacR N a c x k i) := fun k => by
    have hf : ∀ i : Fin (d + 1), HasSum (tildeDCoefFacR N a c x k i) (tildeDFacR N a c x k i) :=
      fun i => tildeDCoef_factor_hasSum
        (by exact_mod_cast (show 1 ≤ N * (k.1 i : ℕ) + a by omega) :
          (1 : ℝ) ≤ (N * (k.1 i : ℕ) + a : ℝ))
        (deltaIdx_le_three c (fun j => (hc j).1) i) (hx i).1 (hx i).2
    exact hasSum_pi_prod_real hf (fun i => (hf i).summable.norm)
  have hsum := hasSum_sum (s := (Finset.univ : Finset (AntitoneChain d k₀))) fun k _ =>
    (hterm k).mul_left (tildeDLead N a (k.1 (Fin.last d) : ℕ))
  refine hsum.congr_fun fun b' => ?_
  rw [tildeDCoef_eq]; unfold tildeDCoefFacR
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]

/-- Corollary 2.4 (`main.tex:266-274`): explicit coefficient
formula for ${}_n t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})$. -/
theorem corollary_2_4 (N a n : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ) :
    finiteTStarLevelN N a n (twoBlockList c b) = finiteCoefRHS N a n c b := by
  let g : (Fin (d + 1) → ℝ) → ℝ := fun x =>
    (finiteGenFun N a n c (fun i => (x i : ℂ))).re
  have hA : ∀ x : Fin (d + 1) → ℝ, (∀ i, 0 < x i ∧ x i < 1) →
      HasSum (fun b' : Fin (d + 1) → ℕ =>
        finiteTStarLevelN N a n (twoBlockList c b') * ∏ i : Fin (d + 1), (x i) ^ (2 * b' i))
        (g x) := by
    intro x hx
    have hz : ∀ j, ‖(x j : ℂ)‖ < 1 := fun j => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hx j).1.le]; exact (hx j).2
    have hre := Complex.reCLM.hasSum
      (summable_finiteGenFun_term N a n ha c (fun i => (x i : ℂ)) hz).hasSum
    refine hre.congr_fun fun b' => ?_
    simp [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  have hB : ∀ x : Fin (d + 1) → ℝ, (∀ i, 0 < x i ∧ x i < 1) →
      HasSum (fun b' : Fin (d + 1) → ℕ =>
        finiteCoefRHS N a n c b' * ∏ i : Fin (d + 1), (x i) ^ (2 * b' i)) (g x) := by
    intro x hx
    have hz : ∀ j, ‖(x j : ℂ)‖ < 1 := fun j => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hx j).1.le]; exact (hx j).2
    have hg_eq : g x = ∑ k₀ ∈ Finset.range (n + 1),
        betaKernel N a k₀ n * (tildeD N a c (fun i => (x i : ℂ)) k₀).re := by
      simp only [g, theorem_2_3 N a n ha haN c hc (fun i => (x i : ℂ)) hz, finiteGenFunRHS_eq,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hg_eq]
    have hsum := hasSum_sum (s := Finset.range (n + 1)) fun k₀ _ =>
      (tildeDCoef_hasSum N ha c hc k₀ x hx).mul_left (betaKernel N a k₀ n)
    refine hsum.congr_fun fun b' => ?_
    rw [finiteCoefRHS_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k₀ _ => by ring
  exact eq_of_hasSum_pi_pow_two_mul hA hB b

end Papers.arxiv_2305_14031
