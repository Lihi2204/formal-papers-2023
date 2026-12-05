module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinjie Gao, Haibin Kan, Yuan Li, Jiahua Xu,
   Qichun Wang, "Trace Monomial Boolean Functions with Large High-Order Nonlinearities",
   arXiv:2309.11229 (v1), https://arxiv.org/abs/2309.11229. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_11229.QuarticFifteenKernel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree Bounds and Third-Order Nonlinearity of $\mathrm{tr}_n(x^{15})$

This module formalizes the polynomial degree analysis (`Lemma \ref{number_roots}` and
`Lemma \ref{minimum_degree}`), the odd-dimension linear-kernel distribution (repaired
`Theorem \ref{dim4_odd}`), the second-derivative nonlinearity distribution (repaired
`Corollary \ref{cor_tr15}`), and the third-order nonlinearity lower bounds
(`Theorem \ref{theorem_3}`, including the asymptotic $O(2^{3n/8})$ estimates and concrete values
for $7 \le n \le 20$) for $f(x) = \mathrm{tr}_n(x^{15})$ over $\mathbb{F}_{2^n}$
(`arXiv:2309.11229v1`, Section 4 and Appendices A–B, `main.tex:402-415, 1272-1438, 1651-1761`),
proved under standard Lean axioms.

## Main results

- `redExp`, `quarticFifteenHPoly`, `quarticFifteenHPoly_eval`: explicit polynomial $h(b)$
  representing $\mathrm{tr}_n(a^{-5}(b^2 + b)^{(2^n - 2)/3 - 2})$ for odd $n \ge 6$.
- `quarticFifteenHPoly_natDegree`: `Lemma \ref{number_roots}` showing
  $\deg h = \frac{5}{3} \cdot 2^{n-1} - \frac{32}{3}$ for odd $n \ge 6$ and $a \ne 0$.
- `quarticFifteenPPoly`, `quarticFifteenHPoly_eq_X_pow_mul`,
  `card_roots_quarticFifteenHPoly_ne_zero_ne_one_le`: `Lemma \ref{minimum_degree}` factoring
  $h(b) = b^{(2^{n-4} + 1)/3} p(b)$ with $b \nmid p(b)$ and bounding the roots of $h$ in
  $\mathbb{F}_{2^n} \setminus \{0, 1\}$ by $13 \cdot 2^{n-4} - 12$.
- `finrank_linearKernelSubmodule_secondDeriv_odd`: repaired `Theorem \ref{dim4_odd}` for odd
  $n \ge 6$.
- `firstNonlinearity_secondDeriv_even`, `firstNonlinearity_secondDeriv_odd`: repaired
  `Corollary \ref{cor_tr15}`.
- `nonlinearityOrder_three_quarticFifteenFunc`,
  `nonlinearityOrder_three_quarticFifteenFunc_asymptotic_even`,
  `nonlinearityOrder_three_quarticFifteenFunc_asymptotic_odd`,
  `nonlinearityOrder_three_quarticFifteenFunc_table_odd`,
  `nonlinearityOrder_three_quarticFifteenFunc_table_even`: `Theorem \ref{theorem_3}` and Tables 4–5.

## Formalization notes

- `Theorem \ref{dim4_odd}` (`main.tex:1272-1288`) & `Corollary \ref{cor_tr15}`
  (`main.tex:1358-1386`): both omit the hypothesis $n \ge 6$ (present in `Lemma \ref{number_roots}`
  and `Theorem \ref{theorem_3}`), and for $n = 6$ the two elements $b \in \{0, 1\}$ also have
  $\dim(\mathcal{E}_{D_{ab} D_a f}) = 6$ and $\mathrm{nl}(D_{ab} D_a f) = 0$.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2309_11229

section HPolyAndDegrees

private lemma charP_two_of_alg {F : Type*} [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
private lemma two_pow_ge_of_le {k a b : ℕ} (hk : k ≤ 2 ^ a) (hab : a ≤ b) : k ≤ 2 ^ b :=
  hk.trans (Nat.pow_le_pow_right two_pos hab)
private lemma two_pow_eq_eight_mul {a : ℕ} (h : 3 ≤ a) : 2 ^ a = 8 * 2 ^ (a - 3) := by
  rw [show a = 3 + (a - 3) by omega, pow_add]; norm_num
private lemma two_pow_eq_sixteen_mul {a : ℕ} (h : 4 ≤ a) : 2 ^ a = 16 * 2 ^ (a - 4) := by
  rw [show a = 4 + (a - 4) by omega, pow_add]; norm_num

/-- Reduced exponent $\sum_{i=1}^{r-1} 2^{(n - 2i + d_i + j) \bmod n}$ of the $(d, j)$-term in
$h(b)$ (`main.tex:1335`, `1676`), using $0$-indexed $i \in \mathrm{Fin}(r - 1)$. -/
def redExp (n r : ℕ) (d : Fin (r - 1) → Fin 2) (j : Fin n) : ℕ :=
  ∑ i : Fin (r - 1), 2 ^ ((n - 2 * (i.1 + 1) + (d i).1 + j.1) % n)

lemma redExp_def (n r : ℕ) (d : Fin (r - 1) → Fin 2) (j : Fin n) :
    redExp n r d j = ∑ i : Fin (r - 1), 2 ^ ((n - 2 * (i.1 + 1) + (d i).1 + j.1) % n) := by
  rw [redExp]

@[simp]
lemma redExp_apply (n r : ℕ) (d : Fin (r - 1) → Fin 2) (j : Fin n) :
    redExp n r d j = ∑ i : Fin (r - 1), 2 ^ ((n - 2 * (i.1 + 1) + (d i).1 + j.1) % n) := by
  rw [redExp]

/-- Auxiliary polynomial $h(b)$ over $F$ (`main.tex:1335`) whose roots in $F \setminus \{0, 1\}$
are the elements $b$ where $\mathrm{tr}_n(a^{-5}(b^2 + b)^{(2^n - 2)/3 - 2}) = 0$. -/
noncomputable def quarticFifteenHPoly {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : F) :
    F[X] :=
  let n := Module.finrank (ZMod 2) F; let r := n / 2
  ∑ d : Fin (r - 1) → Fin 2, ∑ j : Fin n, monomial (redExp n r d j) ((a⁻¹ ^ 5) ^ (2 ^ j.1))

lemma quarticFifteenHPoly_def {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : F) :
    quarticFifteenHPoly a = let n := Module.finrank (ZMod 2) F; let r := n / 2
      ∑ d : Fin (r - 1) → Fin 2, ∑ j : Fin n,
        monomial (redExp n r d j) ((a⁻¹ ^ 5) ^ (2 ^ j.1)) := by rw [quarticFifteenHPoly]

@[simp]
lemma quarticFifteenHPoly_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : F) :
    quarticFifteenHPoly a = let n := Module.finrank (ZMod 2) F; let r := n / 2
      ∑ d : Fin (r - 1) → Fin 2, ∑ j : Fin n,
        monomial (redExp n r d j) ((a⁻¹ ^ 5) ^ (2 ^ j.1)) := by rw [quarticFifteenHPoly]

private lemma eval_finset_sum_poly {F : Type*} [Semiring F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) (x : F) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]
private lemma pow_sum_fin {M : Type*} [CommMonoid M] (a : M) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]
private lemma three_mul_sum_two_pow_step (a k : ℕ) :
    3 * ∑ i ∈ Finset.range k, 2 ^ (a + 2 * i) = 2 ^ (a + 2 * k) - 2 ^ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hle : 2 ^ a ≤ 2 ^ (a + 2 * k) := Nat.pow_le_pow_right two_pos (by omega)
    have hpow : 2 ^ (a + 2 * (k + 1)) = 4 * 2 ^ (a + 2 * k) := by
      rw [show a + 2 * (k + 1) = (a + 2 * k) + 2 by ring, pow_add]; ring
    omega
private lemma three_mul_sum_rev_pow (a k : ℕ) :
    3 * ∑ i : Fin k, 2 ^ (a + 2 * (k - (i.1 + 1))) = 2 ^ (a + 2 * k) - 2 ^ a := by
  have heq : ∑ i : Fin k, 2 ^ (a + 2 * (k - (i.1 + 1))) = ∑ i : Fin k, 2 ^ (a + 2 * i.1) :=
    (Fintype.sum_equiv Fin.revPerm (fun i : Fin k ↦ 2 ^ (a + 2 * i.1))
      (fun i : Fin k ↦ 2 ^ (a + 2 * (k - (i.1 + 1))))
      (fun i ↦ by have := i.2; simp [Fin.revPerm, Fin.val_rev]; omega)).symm
  rw [heq, Fin.sum_univ_eq_sum_range (f := fun m ↦ 2 ^ (a + 2 * m)),
    three_mul_sum_two_pow_step]
private lemma dvd_two_pow_sub_two_of_odd {n : ℕ} (hodd : Odd n) : 3 ∣ 2 ^ n - 2 := by
  rcases hodd with ⟨m, rfl⟩
  have hex : ∀ k : ℕ, ∃ q : ℕ, 2 ^ (2 * k + 1) = 3 * q + 2 := fun k ↦ by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨4 * q + 2, by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, hq]; ring⟩
  obtain ⟨q, hq⟩ := hex m; rw [hq, Nat.add_sub_cancel]; exact dvd_mul_right 3 q
private lemma add_pow_two_pow_charTwo {F : Type*} [CommRing F] [CharP F 2] (x y : F) (m : ℕ) :
    (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_mul, add_pow_char x y 2, ih (x ^ 2) (y ^ 2),
      ← pow_mul, ← pow_mul, ← pow_succ']
private lemma mod_eq_sub_of_ge {u n : ℕ} (hge : n ≤ u) (hlt : u < 2 * n) : u % n = u - n := by
  conv_lhs => rw [show u = (u - n) + n by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma pow_two_pow_mod_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (b : F) {u : ℕ} (hu : u < 2 * Module.finrank (ZMod 2) F) :
    b ^ (2 ^ u) = b ^ (2 ^ (u % Module.finrank (ZMod 2) F)) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hbn : b ^ (2 ^ Module.finrank (ZMod 2) F) = b := by
    rw [← BooleanFunction.card_eq_two_pow_finrank F, FiniteField.pow_card]
  by_cases hlt : u < Module.finrank (ZMod 2) F
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [mod_eq_sub_of_ge (by omega) hu]
    conv_lhs => rw [show u = (u - Module.finrank (ZMod 2) F) + Module.finrank (ZMod 2) F by omega,
      pow_add, mul_comm (2 ^ (u - Module.finrank (ZMod 2) F)) _, pow_mul, hbn]
private lemma exp_decomp_odd (r : ℕ) (hr3 : 3 ≤ r) :
    (2 ^ (2 * r + 1) - 2) / 3 - 2 = ∑ i : Fin (r - 1), 2 ^ (2 * r + 1 - 2 * (i.1 + 1)) := by
  have hlhs : 3 * ((2 ^ (2 * r + 1) - 2) / 3 - 2) = 2 ^ (2 * r + 1) - 8 := by
    rw [mul_tsub, Nat.mul_div_cancel' (dvd_two_pow_sub_two_of_odd ⟨r, rfl⟩), Nat.sub_sub]
    norm_num
  have hrhs_eq : ∑ i : Fin (r - 1), 2 ^ (2 * r + 1 - 2 * (i.1 + 1)) =
      ∑ i : Fin (r - 1), 2 ^ (3 + 2 * (r - 1 - (i.1 + 1))) :=
    Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
  have hrhs : 3 * ∑ i : Fin (r - 1), 2 ^ (2 * r + 1 - 2 * (i.1 + 1)) = 2 ^ (2 * r + 1) - 8 := by
    rw [hrhs_eq, three_mul_sum_rev_pow, show 3 + 2 * (r - 1) = 2 * r + 1 by omega,
      show 2 ^ 3 = 8 by norm_num]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (hlhs.trans hrhs.symm)
private lemma odd_finrank_decomp {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F) :
    ∃ r, Module.finrank (ZMod 2) F = 2 * r + 1 ∧ 3 ≤ r ∧ Module.finrank (ZMod 2) F / 2 = r := by
  rcases hodd with ⟨r, hr⟩; exact ⟨r, hr, by omega, by omega⟩

/-- Evaluation of `quarticFifteenHPoly a` at `b` (`main.tex:1322-1336`). -/
theorem quarticFifteenHPoly_eval {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F) (a b : F) :
    (quarticFifteenHPoly a).eval b =
      algebraMap (ZMod 2) F
        (absTrace F (a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ Module.finrank (ZMod 2) F - 2) / 3 - 2))) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  obtain ⟨r, hr, hr3, hr_div⟩ := odd_finrank_decomp hodd hn6
  have hprod : (b ^ 2 + b) ^ ((2 ^ Module.finrank (ZMod 2) F - 2) / 3 - 2) =
      ∑ d : Fin (Module.finrank (ZMod 2) F / 2 - 1) → Fin 2,
        b ^ (∑ i : Fin (Module.finrank (ZMod 2) F / 2 - 1),
          2 ^ (Module.finrank (ZMod 2) F - 2 * (i.1 + 1) + (d i).1)) := by
    generalize h_n : Module.finrank (ZMod 2) F = n at hr hr_div ⊢
    subst hr; rw [hr_div, exp_decomp_odd r hr3, pow_sum_fin]
    have hfac : ∀ i : Fin (r - 1), (b ^ 2 + b) ^ (2 ^ (2 * r + 1 - 2 * (i.1 + 1))) =
        ∑ c : Fin 2, b ^ (2 ^ (2 * r + 1 - 2 * (i.1 + 1) + c.1)) := fun i ↦ by
      rw [Fin.sum_univ_two, add_pow_two_pow_charTwo, ← pow_mul, ← pow_succ']; simp [add_comm]
    simp_rw [hfac, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun d _ ↦ (pow_sum_fin b _ _).symm
  rw [hprod, Finset.mul_sum, absTrace_sum, map_sum, quarticFifteenHPoly_apply]
  dsimp only; simp only [eval_finset_sum_poly]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [algebraMap_absTrace_eq_sum_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_monomial, mul_pow, ← pow_mul b, Finset.sum_mul, pow_sum_fin, redExp_apply, pow_sum_fin]
  congr 2; ext i
  have hlt : Module.finrank (ZMod 2) F - 2 * (i.1 + 1) + (d i).1 + j.1 <
      2 * Module.finrank (ZMod 2) F := by have := i.2; have := j.2; have := (d i).2; omega
  rw [← pow_add, pow_two_pow_mod_finrank b hlt]

private def dMax (r : ℕ) : Fin (r - 1) → Fin 2 :=
  fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
private def jMax (n : ℕ) (hn : 1 < n) : Fin n := ⟨1, hn⟩
private lemma exists_ne_of_fun_ne {α β : Type*} {f g : α → β} (h : f ≠ g) : ∃ x, f x ≠ g x := by
  by_contra hall; push Not at hall; exact h (funext hall)
private lemma redExp_dMax_jMax_split (r : ℕ) (hr3 : 3 ≤ r) :
    redExp (2 * r + 1) r (dMax r) (jMax (2 * r + 1) (by omega)) =
      2 ^ (2 * r) + ∑ k : Fin (r - 2), 2 ^ (2 * r - 2 * k.1 - 1) := by
  rw [redExp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (r - 1)))]
  have ht0 : 2 ^ ((2 * r + 1 - 2 * (0 + 1) + (dMax r ⟨0, by omega⟩).1 +
      (jMax (2 * r + 1) (by omega)).1) % (2 * r + 1)) = 2 ^ (2 * r) := by
    simp only [dMax, jMax, ↓reduceIte]
    rw [show 2 * r + 1 - 2 * (0 + 1) + 0 + 1 = 2 * r by omega, Nat.mod_eq_of_lt (by omega)]
  rw [ht0]; congr 1
  let g : Fin (r - 2) → Fin (r - 1) := fun k ↦ ⟨k.1 + 1, by have := k.2; omega⟩
  have himg : (Finset.univ : Finset (Fin (r - 1))).erase ⟨0, by omega⟩ = Finset.univ.image g := by
    ext i
    simp only [g, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    refine ⟨fun h ↦ ⟨⟨i.1 - 1, by have := i.2; omega⟩, Fin.ext (by
      have : i.1 ≠ 0 := fun h0 ↦ h (Fin.ext h0); dsimp; omega)⟩,
      fun ⟨k, hk⟩ ↦ Fin.ne_of_val_ne (by rw [← hk]; dsimp; omega)⟩
  rw [himg, Finset.sum_image (fun k₁ _ k₂ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.2; have hd1 : (dMax r (g k)).1 = 1 := by simp [dMax, g]
  rw [hd1]; dsimp only [jMax, g]
  rw [show 2 * r + 1 - 2 * (k.1 + 1 + 1) + 1 + 1 = 2 * r - 2 * k.1 - 1 by omega,
    Nat.mod_eq_of_lt (by omega)]
private lemma redExp_dMax_jMax (r : ℕ) (hr3 : 3 ≤ r) :
    3 * redExp (2 * r + 1) r (dMax r) (jMax (2 * r + 1) (by omega)) = 5 * 2 ^ (2 * r) - 32 := by
  rw [redExp_dMax_jMax_split r hr3]
  have hrev : ∑ k : Fin (r - 2), 2 ^ (2 * r - 2 * k.1 - 1) =
      ∑ k : Fin (r - 2), 2 ^ (5 + 2 * (r - 2 - (k.1 + 1))) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
  rw [hrev, mul_add, three_mul_sum_rev_pow, show 5 + 2 * (r - 2) = 2 * r + 1 by omega,
    show 2 ^ 5 = 32 by norm_num, pow_succ' _ (2 * r)]
  have h32 := two_pow_ge_of_le (by norm_num : 32 ≤ 2 ^ 5) (by omega : 5 ≤ 2 * r)
  omega
private lemma redExp_dMax_jMax_eq (r : ℕ) (hr3 : 3 ≤ r) :
    redExp (2 * r + 1) r (dMax r) (jMax (2 * r + 1) (by omega)) =
      (5 * 2 ^ (2 * r) - 32) / 3 := by have h3 := redExp_dMax_jMax r hr3; omega
private lemma exp_mod_injective (r : ℕ) (hr3 : 3 ≤ r) (d : Fin (r - 1) → Fin 2)
    (j : Fin (2 * r + 1)) :
    Function.Injective (fun i : Fin (r - 1) ↦
      (2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1) % (2 * r + 1)) := by
  have hstep : ∀ i₁ i₂ : Fin (r - 1), i₁.1 < i₂.1 →
      (2 * r + 1 - 2 * (i₁.1 + 1) + (d i₁).1 + j.1) % (2 * r + 1) ≠
        (2 * r + 1 - 2 * (i₂.1 + 1) + (d i₂).1 + j.1) % (2 * r + 1) := by
    intro i₁ i₂ hlt heq
    have := i₁.2; have := i₂.2; have := (d i₁).2; have := (d i₂).2; have := j.2
    by_cases h1 : 2 * r + 1 - 2 * (i₁.1 + 1) + (d i₁).1 + j.1 < 2 * r + 1
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · by_cases h2 : 2 * r + 1 - 2 * (i₂.1 + 1) + (d i₂).1 + j.1 < 2 * r + 1
      · rw [mod_eq_sub_of_ge (by omega) (by omega), Nat.mod_eq_of_lt h2] at heq; omega
      · rw [mod_eq_sub_of_ge (by omega) (by omega),
          mod_eq_sub_of_ge (by omega) (by omega)] at heq; omega
  intro i₁ i₂ heq
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq' | hgt
  · exact absurd heq (hstep i₁ i₂ hlt)
  · exact Fin.ext heq'
  · exact absurd heq.symm (hstep i₂ i₁ hgt)
private lemma sum_two_pow_inj_lt_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ) (B : ℕ)
    (hinj : Set.InjOn f s) (hB : ∀ i ∈ s, f i < B) : ∑ i ∈ s, 2 ^ f i ≤ 2 ^ B - 1 := by
  classical
  have hsub : s.image f ⊆ Finset.range B := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr (hB i hi)
  have hrange : ∀ k : ℕ, ∑ x ∈ Finset.range k, 2 ^ x = 2 ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']; have := Nat.one_le_two_pow (n := k); omega
  rw [← Finset.sum_image hinj, ← hrange B]; exact Finset.sum_le_sum_of_subset hsub
private lemma three_mul_redExp_le (r a : ℕ) (d : Fin (r - 1) → Fin 2) (j : Fin (2 * r + 1))
    (h : ∀ i : Fin (r - 1), (2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1) % (2 * r + 1) ≤
      a + 2 * (r - 1 - (i.1 + 1))) :
    3 * redExp (2 * r + 1) r d j ≤ 2 ^ (a + 2 * (r - 1)) - 2 ^ a := by
  have hle : redExp (2 * r + 1) r d j ≤ ∑ i : Fin (r - 1), 2 ^ (a + 2 * (r - 1 - (i.1 + 1))) := by
    rw [redExp_apply]; exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right two_pos (h i)
  have h3 := three_mul_sum_rev_pow a (r - 1); omega
private lemma exists_wrap_idx (r : ℕ) (hr3 : 3 ≤ r) (d : Fin (r - 1) → Fin 2)
    (j : Fin (2 * r + 1))
    (hu0 : 2 * r + 1 ≤ 2 * r + 1 - 2 * (0 + 1) + (d ⟨0, by omega⟩).1 + j.1)
    (hu_end : 2 * r + 1 - 2 * (r - 2 + 1) + (d ⟨r - 2, by omega⟩).1 + j.1 < 2 * r + 1) :
    ∃ (i₀ : ℕ) (hi₀ : i₀ < r - 2),
      (∀ i : Fin (r - 1), i.1 ≤ i₀ → 2 * r + 1 ≤ 2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1) ∧
      (∀ i : Fin (r - 1), i₀ < i.1 → 2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1 < 2 * r + 1) ∧
      2 * r + 1 - 2 * (i₀ + 1 + 1) + (d ⟨i₀ + 1, by omega⟩).1 + j.1 < 2 * r + 1 := by
  classical
  let S : Finset ℕ := (Finset.range (r - 1)).filter fun k ↦
    ∃ hk : k < r - 1, 2 * r + 1 ≤ 2 * r + 1 - 2 * (k + 1) + (d ⟨k, hk⟩).1 + j.1
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hu0⟩⟩⟩
  obtain ⟨i₀, hi₀_eq⟩ : ∃ x, x = S.max' hS_ne := ⟨_, rfl⟩
  have hmax_mem : S.max' hS_ne ∈ S := Finset.max'_mem S hS_ne
  rw [← hi₀_eq] at hmax_mem
  obtain ⟨_, hi₀_lt, hu_i₀⟩ := Finset.mem_filter.mp hmax_mem
  have hi₀_ne : i₀ ≠ r - 2 := fun h ↦ by
    rw [show (⟨r - 2, by omega⟩ : Fin (r - 1)) = ⟨i₀, hi₀_lt⟩ from Fin.ext h.symm] at hu_end
    omega
  have hu_i₀1 : 2 * r + 1 - 2 * (i₀ + 1 + 1) + (d ⟨i₀ + 1, by omega⟩).1 + j.1 < 2 * r + 1 := by
    by_contra hge
    have hle := Finset.le_max' S (i₀ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩)
    rw [← hi₀_eq] at hle; omega
  refine ⟨i₀, by omega, fun i hi ↦ ?_, fun i hi ↦ ?_, hu_i₀1⟩
  · rcases eq_or_lt_of_le hi with h_eq | h_lt
    · rw [show i = ⟨i₀, hi₀_lt⟩ from Fin.ext h_eq]; exact hu_i₀
    · have := i.2; have := (d i).2; have := (d ⟨i₀, hi₀_lt⟩).2; omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h_eq | h_lt
    · rw [show i = ⟨i₀ + 1, by omega⟩ from Fin.ext h_eq.symm]; exact hu_i₀1
    · have := i.2; have := (d i).2; have := (d ⟨i₀ + 1, by omega⟩).2; omega
private lemma redExp_lt_of_ne_max (r : ℕ) (hr3 : 3 ≤ r) (d : Fin (r - 1) → Fin 2)
    (j : Fin (2 * r + 1)) (hne : (d, j) ≠ (dMax r, jMax (2 * r + 1) (by omega))) :
    redExp (2 * r + 1) r d j < redExp (2 * r + 1) r (dMax r) (jMax (2 * r + 1) (by omega)) := by
  have hM := redExp_dMax_jMax r hr3
  have h2r6 := two_pow_ge_of_le (by norm_num : 64 ≤ 2 ^ 6) (by omega : 6 ≤ 2 * r)
  by_cases hj0 : j.1 = 0
  · have hmul := three_mul_redExp_le r 4 d j fun i ↦ by
      have := i.2; have := (d i).2; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show 4 + 2 * (r - 1) = (2 * r) + 2 by omega, pow_add,
      show 2 ^ 4 = 16 by norm_num] at hmul; omega
  by_cases hcase2 : j.1 = 1 ∧ (d ⟨0, by omega⟩).1 = 0
  · have hj_eq : j = jMax (2 * r + 1) (by omega) := Fin.ext hcase2.1
    obtain ⟨i₀, hi₀⟩ := exists_ne_of_fun_ne fun h ↦ hne (Prod.ext h hj_eq)
    have hi₀_ne0 : i₀.1 ≠ 0 := fun h0 ↦ hi₀ (Fin.ext (by
      rw [show i₀ = ⟨0, by omega⟩ from Fin.ext h0]; simp [dMax, hcase2.2]))
    rw [hj_eq, redExp_apply, redExp_apply]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · by_cases hi : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; simp [dMax, jMax, hcase2.2]
      · have hd_max : (dMax r i).1 = 1 := by simp [dMax, hi]
        have := i.2; have := (d i).2
        rw [Nat.mod_eq_of_lt (by dsimp [jMax]; omega),
          Nat.mod_eq_of_lt (by rw [hd_max]; dsimp [jMax]; omega)]
        exact Nat.pow_le_pow_right two_pos (by omega)
    · have hd_max : (dMax r i₀).1 = 1 := by simp [dMax, hi₀_ne0]
      have hd_i0 : (d i₀).1 = 0 := by
        have := (d i₀).2; have : (d i₀).1 ≠ 1 := fun h1 ↦ hi₀ (Fin.ext (h1.trans hd_max.symm))
        omega
      have := i₀.2
      rw [Nat.mod_eq_of_lt (by rw [hd_i0]; dsimp [jMax]; omega),
        Nat.mod_eq_of_lt (by rw [hd_max]; dsimp [jMax]; omega), hd_i0, hd_max]
      exact Nat.pow_lt_pow_right one_lt_two (by omega)
  by_cases hcase4 : 2 * r + 1 ≤ 3 + (d ⟨r - 2, by omega⟩).1 + j.1
  · have hmul := three_mul_redExp_le r 3 d j fun i ↦ by
      have := i.2; have := (d ⟨r - 2, by omega⟩).2; have := (d i).2; have := j.2
      have hge_i : 2 * r + 1 ≤ 2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1 := by
        by_cases hi_end : i.1 = r - 2
        · rw [show i = ⟨r - 2, by omega⟩ from Fin.ext hi_end]; omega
        · omega
      rw [mod_eq_sub_of_ge hge_i (by omega)]; omega
    rw [show 3 + 2 * (r - 1) = (2 * r) + 1 by omega, pow_succ' _ (2 * r)] at hmul; omega
  push Not at hcase4
  let u : Fin (r - 1) → ℕ := fun i ↦ 2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1
  let e : Fin (r - 1) → ℕ := fun i ↦ u i % (2 * r + 1)
  have hu0 : 2 * r + 1 ≤ u ⟨0, by omega⟩ := by
    have := (d ⟨0, by omega⟩).2; dsimp only [u]
    by_cases hj1 : j.1 = 1
    · have : (d ⟨0, by omega⟩).1 ≠ 0 := fun h0 ↦ hcase2 ⟨hj1, h0⟩; omega
    · omega
  obtain ⟨i₀, hi₀_lt, hleft_ge, hright_lt, hu_i₀1⟩ := exists_wrap_idx r hr3 d j hu0 (by omega)
  by_cases hsub31 : u ⟨i₀ + 1, by omega⟩ ≤ 2 * r - 1
  · have hle := sum_two_pow_inj_lt_bound Finset.univ e (2 * r)
      (fun i₁ _ i₂ _ h ↦ exp_mod_injective r hr3 d j h) fun i _ ↦ by
        have := i.2; have := (d i).2; have := j.2; dsimp only [e, u] at hsub31 ⊢
        by_cases hlt : 2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1 < 2 * r + 1
        · rw [Nat.mod_eq_of_lt hlt]
          have hgt : i₀ < i.1 := by by_contra hle; exact absurd (hleft_ge i (by omega)) (by omega)
          by_cases hi_eq : i.1 = i₀ + 1
          · have hd_eq := congrArg (fun x ↦ (d x).1) (Fin.ext hi_eq : i = ⟨i₀ + 1, by omega⟩)
            omega
          · omega
        · rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega
    dsimp only [e, u] at hle; rw [← redExp_apply] at hle; omega
  have hu_i₀1_eq : u ⟨i₀ + 1, by omega⟩ = 2 * r := by dsimp only [u] at hu_i₀1 hsub31 ⊢; omega
  by_cases hsub32 : i₀ = r - 3
  · rw [redExp_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r - 2, by omega⟩ : Fin (r - 1)))]
    have hend_val : 2 ^ ((2 * r + 1 - 2 * (r - 2 + 1) +
        (d ⟨r - 2, by omega⟩).1 + j.1) % (2 * r + 1)) = 2 ^ (2 * r) := by
      have heq_idx : (⟨r - 2, by omega⟩ : Fin (r - 1)) = ⟨i₀ + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      dsimp only [u] at hu_i₀1_eq
      rw [heq_idx, show 2 * r + 1 - 2 * (r - 2 + 1) = 2 * r + 1 - 2 * (i₀ + 1 + 1) by omega,
        hu_i₀1_eq, Nat.mod_eq_of_lt (by omega)]
    have hrest := sum_two_pow_inj_lt_bound
      ((Finset.univ : Finset (Fin (r - 1))).erase ⟨r - 2, by omega⟩) e (2 * r - 3)
      (fun i₁ _ i₂ _ h ↦ exp_mod_injective r hr3 d j h) fun i hi ↦ by
        have hne_end : i.1 ≠ r - 2 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hge := hleft_ge i (by omega)
        have := i.2; have := (d i).2; have := (d ⟨i₀ + 1, by omega⟩).2; have := j.2
        dsimp only [e, u] at hu_i₀1_eq ⊢; rw [mod_eq_sub_of_ge hge (by omega)]; omega
    have h2r_eq := two_pow_eq_eight_mul (a := 2 * r) (by omega)
    have h2r3 := two_pow_ge_of_le (by norm_num : 8 ≤ 2 ^ 3) (by omega : 3 ≤ 2 * r - 3)
    dsimp only [e, u] at hrest; rw [hend_val]; omega
  have hi₀_lt3 : i₀ < r - 3 := by omega
  let L : Finset (Fin (r - 1)) := Finset.univ.filter fun i ↦ i.1 ≤ i₀
  let R : Finset (Fin (r - 1)) := Finset.univ.filter fun i ↦ i₀ < i.1
  have hsum_split : redExp (2 * r + 1) r d j = (∑ i ∈ L, 2 ^ e i) + (∑ i ∈ R, 2 ^ e i) := by
    rw [redExp_apply, ← Finset.sum_union (Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ le_or_gt i.1 i₀, fun _ ↦ trivial⟩
  have hL_le : ∑ i ∈ L, 2 ^ e i ≤ 2 ^ (2 * i₀ + 3) - 1 :=
    sum_two_pow_inj_lt_bound L e (2 * i₀ + 3)
      (fun i₁ _ i₂ _ h ↦ exp_mod_injective r hr3 d j h) fun i hi ↦ by
        have hge := hleft_ge i (Finset.mem_filter.mp hi).2
        have := i.2; have := (d i).2; have := (d ⟨i₀ + 1, by omega⟩).2; have := j.2
        dsimp only [e, u] at hu_i₀1_eq ⊢; rw [mod_eq_sub_of_ge hge (by omega)]; omega
  have hR_le : ∑ i ∈ R, 2 ^ e i ≤
      2 ^ (2 * r) + ∑ k : Fin (r - 3 - i₀), 2 ^ (2 * r - 2 * k.1 - 1) := by
    let i₁ : Fin (r - 1) := ⟨i₀ + 1, by omega⟩
    have hi₁_mem : i₁ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₁]; omega⟩
    rw [← Finset.add_sum_erase _ _ hi₁_mem]
    have ht1 : 2 ^ e i₁ = 2 ^ (2 * r) := by
      dsimp only [e, i₁]; rw [hu_i₀1_eq, Nat.mod_eq_of_lt (by omega)]
    rw [ht1]; refine Nat.add_le_add_left ?_ _
    let g : Fin (r - 3 - i₀) → Fin (r - 1) := fun k ↦ ⟨i₀ + 2 + k.1, by have := k.2; omega⟩
    have hsub_img : R.erase i₁ ⊆ Finset.univ.image g := fun i hi ↦ by
      have hgt := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hne_i : i.1 ≠ i₀ + 1 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      exact Finset.mem_image.mpr ⟨⟨i.1 - (i₀ + 2), by have := i.2; omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp [g]; omega)⟩
    refine (Finset.sum_le_sum_of_subset hsub_img).trans ?_
    rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega))]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := k.2; have hlt_n := hright_lt (g k) (by dsimp [g]; omega)
    have := (d (g k)).2; have := (d ⟨i₀ + 1, by omega⟩).2
    dsimp only [e, u, g] at hlt_n hu_i₀1_eq ⊢
    rw [Nat.mod_eq_of_lt hlt_n]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hjoin : (∑ k : Fin (r - 3 - i₀), 2 ^ (2 * r - 2 * k.1 - 1)) + 2 ^ (2 * i₀ + 3) ≤
      ∑ k : Fin (r - 2), 2 ^ (2 * r - 2 * k.1 - 1) := by
    have hcast : (∑ k : Fin (r - 3 - i₀), 2 ^ (2 * r - 2 * k.1 - 1)) + 2 ^ (2 * i₀ + 5) =
        ∑ k : Fin ((r - 3 - i₀) + 1), 2 ^ (2 * r - 2 * k.1 - 1) := by
      rw [Fin.sum_univ_castSucc]; congr 2; dsimp; omega
    have hm_le : (r - 3 - i₀) + 1 ≤ r - 2 := by omega
    have himg : ∑ k : Fin ((r - 3 - i₀) + 1), 2 ^ (2 * r - 2 * k.1 - 1) =
        ∑ k ∈ Finset.univ.image (Fin.castLE hm_le), 2 ^ (2 * r - 2 * k.1 - 1) :=
      (Finset.sum_image (f := fun k : Fin (r - 2) ↦ 2 ^ (2 * r - 2 * k.1 - 1))
        (g := Fin.castLE hm_le)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin (r - 2) → ℕ) h))).symm
    exact ((Nat.add_le_add_left (Nat.pow_le_pow_right two_pos (by omega)) _).trans_eq
      (hcast.trans himg)).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hposL : 1 ≤ 2 ^ (2 * i₀ + 3) := Nat.one_le_two_pow
  rw [redExp_dMax_jMax_split r hr3]; omega
private lemma natDegree_sum_lt {F : Type*} [Semiring F] {ι : Type*} (s : Finset ι)
    (f : ι → F[X]) {B : ℕ} (hB : 0 < B) (h : ∀ i ∈ s, (f i).natDegree < B) :
    (∑ i ∈ s, f i).natDegree < B := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (natDegree_add_le _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
private lemma natDegree_monomial_sum_eq {F : Type*} [Semiring F] {α : Type*}
    (s : Finset α) (p₀ : α) (hp₀ : p₀ ∈ s) (deg : α → ℕ) (c : α → F)
    (hc₀ : c p₀ ≠ 0) (hpos : 0 < deg p₀) (hlt : ∀ p ∈ s, p ≠ p₀ → deg p < deg p₀) :
    (∑ p ∈ s, monomial (deg p) (c p)).natDegree = deg p₀ := by
  classical
  have hdeg₀ : (monomial (deg p₀) (c p₀)).natDegree = deg p₀ := natDegree_monomial_eq _ hc₀
  rw [← Finset.add_sum_erase _ _ hp₀, natDegree_add_eq_left_of_natDegree_lt, hdeg₀]
  rw [hdeg₀]; refine natDegree_sum_lt _ _ hpos fun p hp ↦ ?_
  exact (natDegree_monomial_le _).trans_lt
    (hlt p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
private lemma natDegree_sum_redExp_sub (r m : ℕ) (hr3 : 3 ≤ r)
    (hpos : 0 < redExp (2 * r + 1) r (dMax r) (jMax (2 * r + 1) (by omega)) - m)
    {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (∑ d : Fin (r - 1) → Fin 2, ∑ j : Fin (2 * r + 1),
      monomial (redExp (2 * r + 1) r d j - m) ((a⁻¹ ^ 5) ^ (2 ^ j.1))).natDegree =
      redExp (2 * r + 1) r (dMax r) (jMax (2 * r + 1) (by omega)) - m := by
  rw [← Fintype.sum_prod_type']
  let pMax : (Fin (r - 1) → Fin 2) × Fin (2 * r + 1) := (dMax r, jMax (2 * r + 1) (by omega))
  refine natDegree_monomial_sum_eq Finset.univ pMax (Finset.mem_univ pMax)
    (fun p ↦ redExp (2 * r + 1) r p.1 p.2 - m) (fun p ↦ (a⁻¹ ^ 5) ^ (2 ^ p.2.1))
    (pow_ne_zero _ (pow_ne_zero 5 (inv_ne_zero ha))) hpos fun p _ hp ↦ ?_
  have hlt := redExp_lt_of_ne_max r hr3 p.1 p.2 hp
  dsimp [pMax] at hpos ⊢; omega

/-- `Lemma \ref{number_roots}` (`main.tex:1339-1342`, `1651-1731`): for odd $n \ge 6$ and
$a \ne 0$, $\deg h(b) = \frac{5}{3} \cdot 2^{n-1} - \frac{32}{3}$. -/
theorem quarticFifteenHPoly_natDegree {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F)
    {a : F} (ha : a ≠ 0) :
    (quarticFifteenHPoly a).natDegree =
      (5 * 2 ^ (Module.finrank (ZMod 2) F - 1) - 32) / 3 := by
  obtain ⟨r, hr, hr3, hr_div⟩ := odd_finrank_decomp hodd hn6
  rw [quarticFifteenHPoly_apply]
  generalize h_n : Module.finrank (ZMod 2) F = n at hr hr_div ⊢
  subst hr; dsimp only; rw [hr_div]
  have hM := redExp_dMax_jMax_eq r hr3
  have h2r6 := two_pow_ge_of_le (by norm_num : 64 ≤ 2 ^ 6) (by omega : 6 ≤ 2 * r)
  rw [Nat.add_sub_cancel, ← hM]
  simpa only [Nat.sub_zero] using natDegree_sum_redExp_sub r 0 hr3 (by omega) ha

private def dMin (r : ℕ) : Fin (r - 1) → Fin 2 :=
  fun i ↦ if i.1 = r - 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
private def jMin (n : ℕ) (hn : 4 < n) : Fin n := ⟨n - 4, by omega⟩
private lemma redExp_dMin_jMin (r : ℕ) (hr3 : 3 ≤ r) :
    3 * redExp (2 * r + 1) r (dMin r) (jMin (2 * r + 1) (by omega)) = 2 ^ (2 * r - 3) + 1 := by
  have hsplit : redExp (2 * r + 1) r (dMin r) (jMin (2 * r + 1) (by omega)) =
      (∑ k : Fin (r - 2), 2 ^ (1 + 2 * (r - 2 - (k.1 + 1)))) + 1 := by
    rw [redExp_apply,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨r - 2, by omega⟩ : Fin (r - 1)))]
    have ht_end : 2 ^ ((2 * r + 1 - 2 * (r - 2 + 1) +
        (dMin r ⟨r - 2, by omega⟩).1 + (jMin (2 * r + 1) (by omega)).1) % (2 * r + 1)) = 1 := by
      simp only [dMin, jMin, ↓reduceIte]
      rw [show 2 * r + 1 - 2 * (r - 2 + 1) + 1 + (2 * r + 1 - 4) = 2 * r + 1 by omega,
        Nat.mod_self, pow_zero]
    rw [ht_end]; congr 1
    let g : Fin (r - 2) → Fin (r - 1) := fun k ↦ ⟨k.1, by have := k.2; omega⟩
    have himg : (Finset.univ : Finset (Fin (r - 1))).erase ⟨r - 2, by omega⟩ =
        Finset.univ.image g := by
      ext i
      simp only [g, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      refine ⟨fun h ↦ ⟨⟨i.1, by have := i.2; have : i.1 ≠ r - 2 := fun h0 ↦ h (Fin.ext h0); omega⟩,
        Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ Fin.ne_of_val_ne (by rw [← hk]; dsimp; have := k.2; omega)⟩
    rw [himg, Finset.sum_image (fun k₁ _ k₂ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := k.2; have hd0 : (dMin r (g k)).1 = 0 := by simp [dMin, g]; omega
    rw [hd0]; dsimp only [jMin, g]
    rw [mod_eq_sub_of_ge (by omega) (by omega)]; congr 1; omega
  rw [hsplit, mul_add, mul_one, three_mul_sum_rev_pow,
    show 1 + 2 * (r - 2) = 2 * r - 3 by omega, show 2 ^ 1 = 2 by norm_num]
  have h2r3 := two_pow_ge_of_le (by norm_num : 8 ≤ 2 ^ 3) (by omega : 3 ≤ 2 * r - 3)
  omega
private lemma redExp_dMin_jMin_eq (r : ℕ) (hr3 : 3 ≤ r) :
    redExp (2 * r + 1) r (dMin r) (jMin (2 * r + 1) (by omega)) =
      (2 ^ (2 * r - 3) + 1) / 3 := by have h3 := redExp_dMin_jMin r hr3; omega
private lemma redExp_gt_of_ne_min (r : ℕ) (hr3 : 3 ≤ r) (d : Fin (r - 1) → Fin 2)
    (j : Fin (2 * r + 1)) (hne : (d, j) ≠ (dMin r, jMin (2 * r + 1) (by omega))) :
    redExp (2 * r + 1) r (dMin r) (jMin (2 * r + 1) (by omega)) < redExp (2 * r + 1) r d j := by
  have hm := redExp_dMin_jMin r hr3
  have h2r3 := two_pow_ge_of_le (by norm_num : 8 ≤ 2 ^ 3) (by omega : 3 ≤ 2 * r - 3)
  let e : Fin (r - 1) → ℕ := fun i ↦ (2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1) % (2 * r + 1)
  let emin : Fin (r - 1) → ℕ := fun i ↦
    (2 * r + 1 - 2 * (i.1 + 1) + (dMin r i).1 + (jMin (2 * r + 1) (by omega)).1) % (2 * r + 1)
  by_cases hcase1 : 2 * r + 1 - 2 * (r - 2 + 1) + (d ⟨r - 2, by omega⟩).1 + j.1 < 2 * r + 1
  · obtain ⟨idx, hlt, hge⟩ : ∃ idx : Fin (r - 1),
        2 * r + 1 - 2 * (idx.1 + 1) + (d idx).1 + j.1 < 2 * r + 1 ∧
        2 * r - 2 ≤ 2 * r + 1 - 2 * (idx.1 + 1) + (d idx).1 + j.1 := by
      by_cases hu0 : 2 * r + 1 - 2 * (0 + 1) + (d ⟨0, by omega⟩).1 + j.1 < 2 * r + 1
      · exact ⟨⟨0, by omega⟩, hu0, by have := (d ⟨0, by omega⟩).2; dsimp only; omega⟩
      · obtain ⟨i₀, hi₀_lt, hleft_ge, _, hu_i₀1⟩ := exists_wrap_idx r hr3 d j (by omega) hcase1
        have hge_i₀ := hleft_ge ⟨i₀, by omega⟩ le_rfl; dsimp only at hge_i₀
        have := (d ⟨i₀, by omega⟩).2; have := (d ⟨i₀ + 1, by omega⟩).2
        exact ⟨⟨i₀ + 1, by omega⟩, hu_i₀1, by dsimp only; omega⟩
    have hs : 2 ^ (2 * r - 2) ≤ redExp (2 * r + 1) r d j := by
      rw [redExp_apply]
      refine (Nat.pow_le_pow_right two_pos hge).trans ?_
      have hle := Finset.single_le_sum (f := fun i : Fin (r - 1) ↦ 2 ^ e i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)
      dsimp only [e] at hle; rwa [Nat.mod_eq_of_lt hlt] at hle
    have h2r2 : 2 ^ (2 * r - 2) = 2 * 2 ^ (2 * r - 3) := by
      rw [show 2 * r - 2 = (2 * r - 3) + 1 by omega, pow_succ']
    omega
  have hge_all : ∀ i : Fin (r - 1),
      2 * r + 1 ≤ 2 * r + 1 - 2 * (i.1 + 1) + (d i).1 + j.1 := fun i ↦ by
    have := i.2; have := (d i).2; have := (d ⟨r - 2, by omega⟩).2
    by_cases hi_end : i.1 = r - 2
    · rw [show i = ⟨r - 2, by omega⟩ from Fin.ext hi_end]; omega
    · omega
  have hterm_le : ∀ i : Fin (r - 1), emin i ≤ e i := fun i ↦ by
    have hge_i := hge_all i; have := i.2; have := (d i).2
    have := (d ⟨r - 2, by omega⟩).2; have := j.2
    dsimp only [emin, e]; rw [mod_eq_sub_of_ge hge_i (by omega)]
    by_cases hi : i.1 = r - 2
    · simp only [dMin, jMin, hi, ↓reduceIte]
      rw [show 2 * r + 1 - 2 * (r - 2 + 1) + 1 + (2 * r + 1 - 4) = 2 * r + 1 by omega,
        Nat.mod_self]; exact Nat.zero_le _
    · simp only [dMin, jMin, hi, ↓reduceIte]
      rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (r - 1), emin i₀ < e i₀ := by
    by_cases hend_gt : 2 * r + 1 < 3 + (d ⟨r - 2, by omega⟩).1 + j.1
    · refine ⟨⟨r - 2, by omega⟩, ?_⟩
      dsimp only [emin, e]; simp only [dMin, jMin, ↓reduceIte]
      rw [show 2 * r + 1 - 2 * (r - 2 + 1) + 1 + (2 * r + 1 - 4) = 2 * r + 1 by omega,
        Nat.mod_self, mod_eq_sub_of_ge (hge_all ⟨r - 2, by omega⟩) (by have := j.2; omega)]; omega
    · have hend_eq : 3 + (d ⟨r - 2, by omega⟩).1 + j.1 = 2 * r + 1 := by omega
      by_cases hd_end0 : (d ⟨r - 2, by omega⟩).1 = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only [emin, e]; simp only [dMin, jMin, show (0 : ℕ) ≠ r - 2 by omega, ↓reduceIte]
        have := (d ⟨0, by omega⟩).2; have := j.2
        rw [mod_eq_sub_of_ge (by omega) (by omega),
          mod_eq_sub_of_ge (hge_all ⟨0, by omega⟩) (by omega)]; dsimp only; omega
      · have hd_end1 : (d ⟨r - 2, by omega⟩).1 = 1 := by have := (d ⟨r - 2, by omega⟩).2; omega
        have hj_eq : j = jMin (2 * r + 1) (by omega) := Fin.ext (by dsimp [jMin]; omega)
        obtain ⟨i₀, hi₀_ne⟩ := exists_ne_of_fun_ne fun h ↦ hne (Prod.ext h hj_eq)
        have hi₀_ne_end : i₀.1 ≠ r - 2 := fun h ↦ hi₀_ne (Fin.ext (by
          rw [show i₀ = ⟨r - 2, by omega⟩ from Fin.ext h]; simp [dMin, hd_end1]))
        have hdi₀_min : (dMin r i₀).1 = 0 := by simp [dMin, hi₀_ne_end]
        have hdi₀_1 : (d i₀).1 = 1 := by
          have := (d i₀).2
          have : (d i₀).1 ≠ 0 := fun h0 ↦ hi₀_ne (Fin.ext (h0.trans hdi₀_min.symm)); omega
        refine ⟨i₀, ?_⟩
        have hge_i₀ := hge_all i₀; have := i₀.2; have := j.2
        dsimp only [emin, e]; rw [hdi₀_min, hdi₀_1]; dsimp only [jMin]
        rw [mod_eq_sub_of_ge (by omega) (by omega), mod_eq_sub_of_ge (by omega) (by omega)]; omega
  rw [redExp_apply, redExp_apply]
  exact Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_right two_pos (hterm_le i))
    ⟨i₀, Finset.mem_univ i₀, Nat.pow_lt_pow_right one_lt_two hi₀⟩

/-- Quotient polynomial $p(b)$ in $h(b) = b^{(2^{n-4} + 1)/3} p(b)$ (`main.tex:1345`). -/
noncomputable def quarticFifteenPPoly {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : F) :
    F[X] :=
  let n := Module.finrank (ZMod 2) F; let r := n / 2; let m := (2 ^ (n - 4) + 1) / 3
  ∑ d : Fin (r - 1) → Fin 2, ∑ j : Fin n, monomial (redExp n r d j - m) ((a⁻¹ ^ 5) ^ (2 ^ j.1))

lemma quarticFifteenPPoly_def {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : F) :
    quarticFifteenPPoly a =
      let n := Module.finrank (ZMod 2) F; let r := n / 2; let m := (2 ^ (n - 4) + 1) / 3
      ∑ d : Fin (r - 1) → Fin 2, ∑ j : Fin n,
        monomial (redExp n r d j - m) ((a⁻¹ ^ 5) ^ (2 ^ j.1)) := by rw [quarticFifteenPPoly]

@[simp]
lemma quarticFifteenPPoly_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : F) :
    quarticFifteenPPoly a =
      let n := Module.finrank (ZMod 2) F; let r := n / 2; let m := (2 ^ (n - 4) + 1) / 3
      ∑ d : Fin (r - 1) → Fin 2, ∑ j : Fin n,
        monomial (redExp n r d j - m) ((a⁻¹ ^ 5) ^ (2 ^ j.1)) := by rw [quarticFifteenPPoly]

/-- `Lemma \ref{minimum_degree}` (factorization): $h(b) = X^{(2^{n-4} + 1)/3} p(b)$. -/
theorem quarticFifteenHPoly_eq_X_pow_mul {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F) (a : F) :
    quarticFifteenHPoly a =
      X ^ ((2 ^ (Module.finrank (ZMod 2) F - 4) + 1) / 3) * quarticFifteenPPoly a := by
  obtain ⟨r, hr, hr3, hr_div⟩ := odd_finrank_decomp hodd hn6
  rw [quarticFifteenHPoly_apply, quarticFifteenPPoly_apply]
  generalize h_n : Module.finrank (ZMod 2) F = n at hr hr_div ⊢
  subst hr; dsimp only; rw [hr_div]
  have hm_eq : (2 ^ (2 * r + 1 - 4) + 1) / 3 =
      redExp (2 * r + 1) r (dMin r) (jMin (2 * r + 1) (by omega)) :=
    (redExp_dMin_jMin_eq r hr3).symm
  have hX : (X : F[X]) ^ ((2 ^ (2 * r + 1 - 4) + 1) / 3) =
      monomial ((2 ^ (2 * r + 1 - 4) + 1) / 3) 1 := by
    ext k; simp only [coeff_X_pow, coeff_monomial, Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hX, monomial_mul_monomial, one_mul]
  refine congrArg (fun e ↦ monomial e ((a⁻¹ ^ 5) ^ (2 ^ j.1))) ?_
  by_cases hmin : (d, j) = (dMin r, jMin (2 * r + 1) (by omega))
  · rcases Prod.mk.inj hmin with ⟨rfl, rfl⟩; rw [hm_eq, Nat.sub_self, add_zero]
  · have hgt := redExp_gt_of_ne_min r hr3 d j hmin
    rw [hm_eq]; exact (Nat.add_sub_of_le (le_of_lt hgt)).symm

/-- `Lemma \ref{minimum_degree}` (indivisibility by $X$): $p(0) \ne 0$, so $X \nmid p(b)$. -/
theorem quarticFifteenPPoly_eval_zero_ne_zero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F)
    {a : F} (ha : a ≠ 0) :
    (quarticFifteenPPoly a).eval 0 ≠ 0 := by
  classical
  obtain ⟨r, hr, hr3, hr_div⟩ := odd_finrank_decomp hodd hn6
  rw [quarticFifteenPPoly_apply]
  generalize h_n : Module.finrank (ZMod 2) F = n at hr hr_div ⊢
  subst hr; dsimp only; rw [hr_div, ← Fintype.sum_prod_type']
  let pMin : (Fin (r - 1) → Fin 2) × Fin (2 * r + 1) := (dMin r, jMin (2 * r + 1) (by omega))
  have hm_eq : (2 ^ (2 * r + 1 - 4) + 1) / 3 = redExp (2 * r + 1) r pMin.1 pMin.2 :=
    (redExp_dMin_jMin_eq r hr3).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pMin), eval_add, eval_finset_sum_poly]
  have hrest : ∑ p ∈ Finset.univ.erase pMin,
      (monomial (redExp (2 * r + 1) r p.1 p.2 - (2 ^ (2 * r + 1 - 4) + 1) / 3)
        ((a⁻¹ ^ 5) ^ (2 ^ p.2.1))).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hgt := redExp_gt_of_ne_min r hr3 p.1 p.2 (Finset.mem_erase.mp hp).1
    have hsub_ne : redExp (2 * r + 1) r p.1 p.2 - (2 ^ (2 * r + 1 - 4) + 1) / 3 ≠ 0 := by
      dsimp [pMin] at hm_eq; omega
    simp only [eval_monomial, zero_pow hsub_ne, mul_zero]
  rw [hrest, add_zero, hm_eq, Nat.sub_self, eval_monomial, pow_zero, mul_one]
  exact pow_ne_zero _ (pow_ne_zero 5 (inv_ne_zero ha))

/-- Degree of the quotient polynomial $p(b)$: $\deg p = 13 \cdot 2^{n-4} - 11$. -/
theorem quarticFifteenPPoly_natDegree {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F)
    {a : F} (ha : a ≠ 0) :
    (quarticFifteenPPoly a).natDegree = 13 * 2 ^ (Module.finrank (ZMod 2) F - 4) - 11 := by
  obtain ⟨r, hr, hr3, hr_div⟩ := odd_finrank_decomp hodd hn6
  rw [quarticFifteenPPoly_apply]
  generalize h_n : Module.finrank (ZMod 2) F = n at hr hr_div ⊢
  subst hr; dsimp only; rw [hr_div]
  have hM := redExp_dMax_jMax_eq r hr3; have hm := redExp_dMin_jMin_eq r hr3
  have h2r_eq := two_pow_eq_eight_mul (a := 2 * r) (by omega)
  have h2r3 := two_pow_ge_of_le (by norm_num : 8 ≤ 2 ^ 3) (by omega : 3 ≤ 2 * r - 3)
  rw [show 2 * r + 1 - 4 = 2 * r - 3 by omega,
    natDegree_sum_redExp_sub r ((2 ^ (2 * r - 3) + 1) / 3) hr3 (by omega) ha]; omega

/-- Root bound (`main.tex:1350`): for odd $n \ge 6$ and $a \ne 0$, the number of
$b \in \mathbb{F}_{2^n} \setminus \{0, 1\}$ with $h(b) = 0$ is at most $13 \cdot 2^{n-4} - 12$. -/
theorem card_roots_quarticFifteenHPoly_ne_zero_ne_one_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    (hn6 : 6 ≤ Module.finrank (ZMod 2) F) {a : F} (ha : a ≠ 0) :
    #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ (quarticFifteenHPoly a).eval b = 0) ≤
      13 * 2 ^ (Module.finrank (ZMod 2) F - 4) - 12 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  rcases hodd with ⟨r, hr⟩
  have hfac := quarticFifteenHPoly_eq_X_pow_mul ⟨r, hr⟩ hn6 a
  have hp_eval1 : (quarticFifteenPPoly a).eval 1 = 0 := by
    have hh1 := quarticFifteenHPoly_eval ⟨r, hr⟩ hn6 a 1
    have h12 : (1 : F) ^ 2 + 1 = 0 := by rw [one_pow]; exact CharTwo.add_self_eq_zero 1
    have h2n := two_pow_ge_of_le (by norm_num : 128 ≤ 2 ^ 7)
      (by omega : 7 ≤ Module.finrank (ZMod 2) F)
    have hexp_pos : (2 ^ Module.finrank (ZMod 2) F - 2) / 3 - 2 ≠ 0 := by omega
    rw [hfac, eval_mul, eval_pow, eval_X, one_pow, one_mul] at hh1
    rw [hh1, h12, zero_pow hexp_pos, mul_zero, absTrace_zero, map_zero]
  have hp_ne : quarticFifteenPPoly a ≠ 0 := fun h0 ↦
    quarticFifteenPPoly_eval_zero_ne_zero ⟨r, hr⟩ hn6 ha (by rw [h0, eval_zero])
  let S : Finset F :=
    Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ (quarticFifteenHPoly a).eval b = 0
  change #S ≤ 13 * 2 ^ (Module.finrank (ZMod 2) F - 4) - 12
  have h1_notMem : (1 : F) ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.2.1 rfl
  have hsub : insert (1 : F) S ⊆ (quarticFifteenPPoly a).roots.toFinset := by
    intro b hb
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact hp_eval1
    · obtain ⟨_, hb0, _, hhb⟩ := Finset.mem_filter.mp hbS
      rw [hfac, eval_mul, eval_pow, eval_X, mul_eq_zero] at hhb
      exact hhb.resolve_left (pow_ne_zero _ hb0)
  have hcard_le : 1 + #S ≤ 13 * 2 ^ (Module.finrank (ZMod 2) F - 4) - 11 := by
    rw [show 1 + #S = #(insert (1 : F) S) by rw [Finset.card_insert_of_notMem h1_notMem]; omega,
      ← quarticFifteenPPoly_natDegree ⟨r, hr⟩ hn6 ha]
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (quarticFifteenPPoly a).card_roots')
  have h2n4 := two_pow_ge_of_le (by norm_num : 8 ≤ 2 ^ 3)
    (by omega : 3 ≤ Module.finrank (ZMod 2) F - 4)
  omega

end HPolyAndDegrees

section OddKernelAndCorollaries

private noncomputable abbrev dimKerQ {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (a b : F) : ℕ :=
  Module.finrank (ZMod 2)
    (linearKernelSubmodule (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b))
private noncomputable abbrev nlSecondDeriv {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a b : F) : ℕ :=
  firstNonlinearity F (deriv (a * b) (deriv a (quarticFifteenFunc F)))
private lemma sq_add_self_ne_zero {F : Type*} [Field F] [CharP F 2] {b : F}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) : b ^ 2 + b ≠ 0 := fun h ↦ by
  have hmul : b * (b + 1) = 0 := by linear_combination h
  exact hb1 (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb0))
private lemma two_pow_mem_triple_iff {k a b c : ℕ}
    (h : 2 ^ k ∈ ({2 ^ a, 2 ^ b, 2 ^ c} : Set ℕ)) : k = a ∨ k = b ∨ k = c := by
  have hinj := Nat.pow_right_injective (by decide : 1 < 2)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h
  · exact Or.inl (hinj h)
  · exact Or.inr (Or.inl (hinj h))
  · exact Or.inr (Or.inr (hinj h))
private lemma dimKer_secondDeriv_even_mem {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    dimKerQ a b ∈ ({2, 4, 6} : Set ℕ) := by
  have hmem := numRootsP_mem_range_even heven ha hb0 hb1
  rw [numRootsP_eq_two_pow_finrank ha b
    (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b)] at hmem
  rcases two_pow_mem_triple_iff (a := 2) (b := 4) (c := 6) (by simpa using hmem) with h | h | h <;>
    simp [h]
private lemma dimKer_secondDeriv_odd_mem {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    {a b : F} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    dimKerQ a b ∈ ({1, 3, 5} : Set ℕ) := by
  have hmem := numRootsP_mem_range_odd hodd ha hb0 hb1
  rw [numRootsP_eq_two_pow_finrank ha b
    (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b)] at hmem
  rcases two_pow_mem_triple_iff (a := 1) (b := 3) (c := 5) (by simpa using hmem) with h | h | h <;>
    simp [h]
private lemma card_partition_nondeg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : F → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ P b) +
      #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ ¬ P b) = Fintype.card F - 2 := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2.2 h1.2.2)]
  have hunion : (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ P b) ∪
      (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ ¬ P b) =
      Finset.univ \ ({0, 1} : Finset F) := by
    ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases hP : P b <;> simp [hP]
  rw [hunion, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_pair zero_ne_one]

/-- Repaired `Theorem \ref{dim4_odd}` (`main.tex:1272-1288`): for odd $n \ge 6$ and
$a \in \mathbb{F}_{2^n}^*$, the dimension distribution of $\mathcal{E}_{D_{ab} D_a f}$ satisfies:
- the $2$ elements $b \in \{0, 1\}$ have $\dim(\mathcal{E}_{D_{ab} D_a f}) = n$;
- at least $3 \cdot 2^{n-4} + 10$ elements $b \in \mathbb{F}_{2^n} \setminus \{0, 1\}$ have
  $\dim(\mathcal{E}_{D_{ab} D_a f}) \in \{1, 3\}$;
- at most $13 \cdot 2^{n-4} - 12$ elements $b \in \mathbb{F}_{2^n} \setminus \{0, 1\}$ have
  $\dim(\mathcal{E}_{D_{ab} D_a f}) = 5$. -/
theorem finrank_linearKernelSubmodule_secondDeriv_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    (hn6 : 6 ≤ Module.finrank (ZMod 2) F) {a : F} (ha : a ≠ 0) :
    let n := Module.finrank (ZMod 2) F
    let dimKer := fun b : F ↦ Module.finrank (ZMod 2)
      (linearKernelSubmodule (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b))
    #(Finset.univ.filter fun b : F ↦ b = 0 ∨ b = 1) = 2 ∧
      (∀ b : F, (b = 0 ∨ b = 1) → dimKer b = n) ∧
      3 * 2 ^ (n - 4) + 10 ≤
        #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ (dimKer b = 1 ∨ dimKer b = 3)) ∧
      #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ dimKer b = 5) ≤
        13 * 2 ^ (n - 4) - 12 := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  intro n dimKer
  rcases hodd with ⟨r, hr⟩
  have hr3 : 3 ≤ r := by omega
  have hcardF : Fintype.card F = 2 ^ n := BooleanFunction.card_eq_two_pow_finrank F
  have h01 : #(Finset.univ.filter fun b : F ↦ b = 0 ∨ b = 1) = 2 := by
    rw [show (Finset.univ.filter fun b : F ↦ b = 0 ∨ b = 1) = ({0, 1} : Finset F) by ext; simp,
      Finset.card_pair zero_ne_one]
  have hdim01 : ∀ b : F, (b = 0 ∨ b = 1) → dimKer b = n := fun b hb ↦ by
    let hq := isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b
    have htop : linearKernelSubmodule hq = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      rw [mem_linearKernelSubmodule_iff,
        linearKernel_secondDeriv_quarticFifteenFunc_eq_univ (Or.inr hb)]; trivial
    change Module.finrank (ZMod 2) (linearKernelSubmodule hq) = n; rw [htop, finrank_top]
  have hB_le : #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ dimKer b = 5) ≤
      13 * 2 ^ (n - 4) - 12 := by
    have hsub : (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ dimKer b = 5) ⊆
        Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ (quarticFifteenHPoly a).eval b = 0 := by
      intro b hb
      obtain ⟨_, hb0, hb1, hdim5⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1, ?_⟩
      by_contra hh_ne
      have hR4 : numRootsR a b = 4 := by
        apply le_antisymm _ (four_le_numRootsR a hb0 hb1)
        have hsubR : (Finset.univ.filter fun x : F ↦ quarticFifteenR a b x = 0) ⊆
            ({0, 1, b, b + 1} : Finset F) := by
          intro x hx
          have hRx := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra hnot; push Not at hnot
          obtain ⟨hx0, hx1, hxb, hxb1⟩ := hnot
          have hcube := (quarticFifteenR_eq_zero_iff_cube ha hb0 hb1 hx0 hx1 hxb hxb1).mp hRx
          have ht : b ^ 2 + b ≠ 0 := sq_add_self_ne_zero hb0 hb1
          have hcube_rhs : (a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ n - 2) / 3)) ^ 3 =
              (a ^ 15 * (b ^ 2 + b))⁻¹ := by
            rw [mul_pow, pow_div_three_cube_eq_inv_of_odd ⟨r, hr⟩ ht, ← pow_mul, inv_pow, mul_inv]
          have hu_eq : (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b) =
              a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ n - 2) / 3) :=
            (pow_three_bijective_of_odd_finrank ⟨r, hr⟩).1 (hcube.trans hcube_rhs.symm)
          have h2n_ge := two_pow_ge_of_le (by norm_num : 128 ≤ 2 ^ 7) (by omega : 7 ≤ n)
          have hinv : (b ^ 2 + b)⁻¹ * (b ^ 2 + b) = 1 := inv_mul_cancel₀ ht
          have hquad : ((x ^ 2 + x) * (b ^ 2 + b)⁻¹) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)⁻¹ =
              a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ n - 2) / 3 - 2) := by
            apply mul_right_cancel₀ (pow_ne_zero 2 ht)
            calc (((x ^ 2 + x) * (b ^ 2 + b)⁻¹) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b)⁻¹) *
                  (b ^ 2 + b) ^ 2
                = (x ^ 2 + x) ^ 2 * ((b ^ 2 + b)⁻¹ * (b ^ 2 + b)) ^ 2 +
                    (x ^ 2 + x) * (b ^ 2 + b) * ((b ^ 2 + b)⁻¹ * (b ^ 2 + b)) := by ring
              _ = (x ^ 2 + x) ^ 2 + (x ^ 2 + x) * (b ^ 2 + b) := by rw [hinv]; ring
              _ = a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ n - 2) / 3) := hu_eq
              _ = a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ n - 2) / 3 - 2) * (b ^ 2 + b) ^ 2 := by
                  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
          have htr0 : absTrace F (a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ n - 2) / 3 - 2)) = 0 :=
            (exists_sq_add_self_eq_iff _).mp ⟨(x ^ 2 + x) * (b ^ 2 + b)⁻¹, hquad⟩
          have hh0 : (quarticFifteenHPoly a).eval b = algebraMap (ZMod 2) F
              (absTrace F (a⁻¹ ^ 5 * (b ^ 2 + b) ^ ((2 ^ n - 2) / 3 - 2))) :=
            quarticFifteenHPoly_eval ⟨r, hr⟩ hn6 a b
          rw [htr0, map_zero] at hh0; exact hh_ne hh0
        have hcard4 : #({0, 1, b, b + 1} : Finset F) ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))))
        rw [numRootsR_def]; exact (Finset.card_le_card hsubR).trans hcard4
      have hP8 := numRootsP_le_eight_of_numRootsR_eq_four ⟨r, hr⟩ ha hb0 hb1 hR4
      rw [numRootsP_eq_two_pow_finrank ha b
        (isQuadraticFunction_secondDeriv_mul_quarticFifteenFunc a b)] at hP8
      change 2 ^ dimKer b ≤ 8 at hP8; rw [hdim5] at hP8; omega
    exact (Finset.card_le_card hsub).trans
      (card_roots_quarticFifteenHPoly_ne_zero_ne_one_le ⟨r, hr⟩ hn6 ha)
  have hpart := card_partition_nondeg (fun b : F ↦ dimKer b = 1 ∨ dimKer b = 3)
  have hcompl : (Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ ¬ (dimKer b = 1 ∨ dimKer b = 3)) =
      Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ dimKer b = 5 := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hb0, hb1, hnot⟩ ↦ ⟨hb0, hb1, ?_⟩, fun ⟨hb0, hb1, h5⟩ ↦ ⟨hb0, hb1, by omega⟩⟩
    have hm := dimKer_secondDeriv_odd_mem ⟨r, hr⟩ ha hb0 hb1
    change dimKer b ∈ ({1, 3, 5} : Set ℕ) at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; omega
  rw [hcompl, hcardF] at hpart
  have h2n := two_pow_eq_sixteen_mul (a := n) (by omega)
  have h2n4 := two_pow_ge_of_le (by norm_num : 8 ≤ 2 ^ 3) (by omega : 3 ≤ n - 4)
  exact ⟨h01, hdim01, by omega, hB_le⟩

private lemma firstNonlinearity_secondDeriv_eq {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (a b : F) :
    nlSecondDeriv a b = 2 ^ (Module.finrank (ZMod 2) F - 1) -
      2 ^ ((Module.finrank (ZMod 2) F + dimKerQ a b) / 2 - 1) :=
  firstNonlinearity_quadratic _
private lemma secondDeriv_nl_dist_of_dimKer {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (a : F) (d₁ d₂ d₃ e₁ e₂ : ℕ)
    (h01 : #(Finset.univ.filter fun b : F ↦ b = 0 ∨ b = 1) = 2)
    (hdim01 : ∀ b : F, (b = 0 ∨ b = 1) → dimKerQ a b = Module.finrank (ZMod 2) F)
    (hmem : ∀ b : F, b ≠ 0 → b ≠ 1 → dimKerQ a b ∈ ({d₁, d₂, d₃} : Set ℕ))
    (he₁_1 : (Module.finrank (ZMod 2) F + d₁) / 2 - 1 ≤ e₁)
    (he₁_2 : (Module.finrank (ZMod 2) F + d₂) / 2 - 1 ≤ e₁)
    (he₂_1 : (Module.finrank (ZMod 2) F + d₁) / 2 - 1 < e₂)
    (he₂_2 : (Module.finrank (ZMod 2) F + d₂) / 2 - 1 < e₂)
    (he₂_le : e₂ ≤ Module.finrank (ZMod 2) F - 1) :
    let n := Module.finrank (ZMod 2) F
    2 ≤ #(Finset.univ.filter fun b : F ↦ nlSecondDeriv a b = 0) ∧
      ((∀ b : F, b ≠ 0 → b ≠ 1 → (n + dimKerQ a b) / 2 - 1 < n - 1) →
        #(Finset.univ.filter fun b : F ↦ nlSecondDeriv a b = 0) = 2) ∧
      #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ (dimKerQ a b = d₁ ∨ dimKerQ a b = d₂)) ≤
        #(Finset.univ.filter fun b : F ↦
          b ≠ 0 ∧ b ≠ 1 ∧ 2 ^ (n - 1) - 2 ^ e₁ ≤ nlSecondDeriv a b) ∧
      #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ nlSecondDeriv a b ≤ 2 ^ (n - 1) - 2 ^ e₂) ≤
        #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ dimKerQ a b = d₃) := by
  intro n
  have hge2 : 2 ≤ #(Finset.univ.filter fun b : F ↦ nlSecondDeriv a b = 0) :=
    h01 ▸ Finset.card_le_card fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ b, by
      rw [firstNonlinearity_secondDeriv_eq a b, hdim01 b (Finset.mem_filter.mp hb).2,
        show (n + n) / 2 - 1 = n - 1 by omega, Nat.sub_self]⟩
  refine ⟨hge2, fun hlt ↦ le_antisymm ((Finset.card_le_card fun b hb ↦ ?_).trans h01.le) hge2,
    Finset.card_le_card fun b hb ↦ ?_, Finset.card_le_card fun b hb ↦ ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
    by_contra hnot; push Not at hnot
    have hnl0 := (Finset.mem_filter.mp hb).2
    rw [firstNonlinearity_secondDeriv_eq a b] at hnl0
    exact (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right one_lt_two (hlt b hnot.1 hnot.2))).ne' hnl0
  · obtain ⟨_, hb0, hb1, hk⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1, ?_⟩
    rw [firstNonlinearity_secondDeriv_eq a b]
    have hle : (n + dimKerQ a b) / 2 - 1 ≤ e₁ := by
      rcases hk with h | h <;> rw [h] <;> first | exact he₁_1 | exact he₁_2
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right two_pos hle) _
  · obtain ⟨_, hb0, hb1, hnl_le⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0, hb1, ?_⟩
    rw [firstNonlinearity_secondDeriv_eq a b] at hnl_le
    have h2n1 : 2 ^ e₂ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right two_pos he₂_le
    have hm := hmem b hb0 hb1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    have hlt_of : (n + dimKerQ a b) / 2 - 1 < e₂ → False := fun hlt ↦ by
      have := Nat.pow_lt_pow_right one_lt_two hlt; dsimp only [n] at hnl_le h2n1 this; omega
    rcases hm with h1 | h2 | h3
    · exact False.elim (hlt_of (by dsimp only [n]; rw [h1]; exact he₂_1))
    · exact False.elim (hlt_of (by dsimp only [n]; rw [h2]; exact he₂_2))
    · exact h3

/-- Repaired `Corollary \ref{cor_tr15}` (even $n \ge 6$): nonlinearity distribution of
$D_{ab} D_a(\mathrm{tr}_n(x^{15}))$ for $a \in \mathbb{F}_{2^n}^*$. For $n \ge 8$, the first count
is an exact equality `= 2`. -/
theorem firstNonlinearity_secondDeriv_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hn6 : 6 ≤ Module.finrank (ZMod 2) F) {a : F} (ha : a ≠ 0) :
    let n := Module.finrank (ZMod 2) F
    let nl := fun b : F ↦ firstNonlinearity F (deriv (a * b) (deriv a (quarticFifteenFunc F)))
    2 ≤ #(Finset.univ.filter fun b : F ↦ nl b = 0) ∧
      (8 ≤ n → #(Finset.univ.filter fun b : F ↦ nl b = 0) = 2) ∧
      (#(Finset.univ.filter fun b : F ↦
          b ≠ 0 ∧ b ≠ 1 ∧ 2 ^ (n - 1) - 2 ^ (n / 2 + 1) ≤ nl b) : ℝ) ≥
        ((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ ((n : ℝ) / 2 + 1) - 4) / 3 ∧
      (#(Finset.univ.filter fun b : F ↦
          b ≠ 0 ∧ b ≠ 1 ∧ nl b ≤ 2 ^ (n - 1) - 2 ^ (n / 2 + 2)) : ℝ) ≤
        ((2 : ℝ) ^ n + (2 : ℝ) ^ ((n : ℝ) / 2 + 1) - 2) / 3 := by
  intro n nl
  obtain ⟨h01, hdim01, hA_ge, hB_le⟩ := finrank_linearKernelSubmodule_secondDeriv_even heven ha
  dsimp only at hdim01 hA_ge hB_le
  rcases heven with ⟨m, hm⟩
  have hmem : ∀ b : F, b ≠ 0 → b ≠ 1 → dimKerQ a b ∈ ({2, 4, 6} : Set ℕ) :=
    fun b hb0 hb1 ↦ dimKer_secondDeriv_even_mem ⟨m, hm⟩ ha hb0 hb1
  obtain ⟨hge2, heq2_aux, hA_le, hB_le'⟩ := secondDeriv_nl_dist_of_dimKer a 2 4 6
    (n / 2 + 1) (n / 2 + 2) h01 hdim01 hmem
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hge2, fun hn8 ↦ heq2_aux fun b hb0 hb1 ↦ ?_,
    hA_ge.trans (by exact_mod_cast hA_le), (by exact_mod_cast hB_le' : (#_ : ℝ) ≤ _).trans hB_le⟩
  have hb := hmem b hb0 hb1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb; dsimp only [n] at hn8; omega

/-- Repaired `Corollary \ref{cor_tr15}` (odd $n \ge 6$): nonlinearity distribution of
$D_{ab} D_a(\mathrm{tr}_n(x^{15}))$ for $a \in \mathbb{F}_{2^n}^*$. -/
theorem firstNonlinearity_secondDeriv_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    (hn6 : 6 ≤ Module.finrank (ZMod 2) F) {a : F} (ha : a ≠ 0) :
    let n := Module.finrank (ZMod 2) F
    let nl := fun b : F ↦ firstNonlinearity F (deriv (a * b) (deriv a (quarticFifteenFunc F)))
    #(Finset.univ.filter fun b : F ↦ nl b = 0) = 2 ∧
      3 * 2 ^ (n - 4) + 10 ≤
        #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ 2 ^ (n - 1) - 2 ^ ((n + 1) / 2) ≤ nl b) ∧
      #(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ nl b ≤ 2 ^ (n - 1) - 2 ^ ((n + 3) / 2)) ≤
        13 * 2 ^ (n - 4) - 12 := by
  intro n nl
  rcases hodd with ⟨r, hr⟩
  obtain ⟨h01, hdim01, hA_ge, hB_le⟩ := finrank_linearKernelSubmodule_secondDeriv_odd ⟨r, hr⟩ hn6 ha
  dsimp only at hdim01 hA_ge hB_le
  have hmem : ∀ b : F, b ≠ 0 → b ≠ 1 → dimKerQ a b ∈ ({1, 3, 5} : Set ℕ) :=
    fun b hb0 hb1 ↦ dimKer_secondDeriv_odd_mem ⟨r, hr⟩ ha hb0 hb1
  obtain ⟨_, heq2_aux, hA_le, hB_le'⟩ := secondDeriv_nl_dist_of_dimKer a 1 3 5
    ((n + 1) / 2) ((n + 3) / 2) h01 hdim01 hmem
    (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨heq2_aux fun b hb0 hb1 ↦ ?_, hA_ge.trans hA_le, hB_le'.trans hB_le⟩
  have hb := hmem b hb0 hb1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb; omega

end OddKernelAndCorollaries

section ThirdOrderNonlinearity

private lemma nonlinearityOrder_three_of_inner_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] {R_in : ℝ}
    (hinner : ∀ a ∈ (Finset.univ : Finset F).erase 0,
      (2 : ℝ) ^ (2 * Module.finrank (ZMod 2) F) - 2 * ∑ b : F, (nlSecondDeriv a b : ℝ) ≤ R_in) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 3 (quarticFifteenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) * Real.sqrt R_in + (2 : ℝ) ^ n) := by
  have _ : CharP F 2 := charP_two_of_alg (F := F)
  intro n
  have houter : ∑ a : F, Real.sqrt ((2 : ℝ) ^ (2 * n) - 2 * ∑ b : F,
      (nonlinearityOrder F ((3 : ℤ) - 2) (deriv a (deriv b (quarticFifteenFunc F))) : ℝ)) ≤
      ((2 : ℝ) ^ n - 1) * Real.sqrt R_in + (2 : ℝ) ^ n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), add_comm]
    refine add_le_add ?_ ?_
    · have hcard_erase : (((Finset.univ : Finset F).erase 0).card : ℝ) = (2 : ℝ) ^ n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),
          BooleanFunction.card_eq_two_pow_finrank F]; simp [n]
      refine (Finset.sum_le_sum fun a ha ↦ Real.sqrt_le_sqrt ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard_erase])
      have hbij : ∑ b : F, (nonlinearityOrder F ((3 : ℤ) - 2)
            (deriv a (deriv b (quarticFifteenFunc F))) : ℝ) =
          ∑ b : F, (nlSecondDeriv a b : ℝ) := by
        rw [(Fintype.sum_equiv (Equiv.mulLeft₀ a (Finset.mem_erase.mp ha).1) _ _ fun _ ↦ rfl).symm]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [Equiv.mulLeft₀_apply, deriv_comm a (a * b)]; rfl
      rw [hbij]; exact hinner a ha
    · have h0 : ∀ b : F, nonlinearityOrder F ((3 : ℤ) - 2)
          (deriv (0 : F) (deriv b (quarticFifteenFunc F))) = 0 := fun b ↦ by
        have hd : deriv (0 : F) (deriv b (quarticFifteenFunc F)) = 0 := by
          ext x; simp only [deriv_apply, add_zero, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
        rw [hd]; apply Nat.eq_zero_of_le_zero
        simpa [hammingDist_eq_hammingWeight_add, hammingWeight_apply] using
          nonlinearityOrder_le_hammingDist (f := (0 : F → ZMod 2))
            (Submodule.zero_mem (rmCodeOver F ((3 : ℤ) - 2)))
      simp_rw [h0, Nat.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero]
      rw [show 2 * n = n + n by ring, pow_add, ← sq, Real.sqrt_sq (by positivity)]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt houter) (by norm_num)) _).trans
    (lower_nonlinearity_two_steps (F := F) (r := 3) (by decide) (quarticFifteenFunc F))
private lemma inner_sub_le_of_two_buckets {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (g : F → ℕ) (u₁ u₂ A_lb : ℝ) (hu : u₂ ≤ u₁)
    (P : F → Prop) [DecidablePred P]
    (hA_val : ∀ b : F, b ≠ 0 → b ≠ 1 → P b → u₁ ≤ (g b : ℝ))
    (hB_val : ∀ b : F, b ≠ 0 → b ≠ 1 → ¬ P b → u₂ ≤ (g b : ℝ))
    (hA_ge : A_lb ≤ (#(Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ P b) : ℝ)) :
    let n := Module.finrank (ZMod 2) F
    (2 : ℝ) ^ (2 * n) - 2 * ∑ b : F, (g b : ℝ) ≤
      (2 : ℝ) ^ (2 * n) - 2 * (((2 : ℝ) ^ n - 2) * u₂ + A_lb * (u₁ - u₂)) := by
  intro n
  set A : Finset F := Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ P b
  set B : Finset F := Finset.univ.filter fun b : F ↦ b ≠ 0 ∧ b ≠ 1 ∧ ¬ P b
  change A_lb ≤ (#A : ℝ) at hA_ge
  have hge_union : ∑ b ∈ A, (g b : ℝ) + ∑ b ∈ B, (g b : ℝ) ≤ ∑ b : F, (g b : ℝ) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2.2 h1.2.2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have hsum_b : ∀ (S : Finset F) (u : ℝ), (∀ b ∈ S, u ≤ (g b : ℝ)) →
      (#S : ℝ) * u ≤ ∑ b ∈ S, (g b : ℝ) := fun S u hS ↦ by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hS
  have hA_sum := hsum_b A u₁ fun b hb ↦
    let ⟨_, hb0, hb1, hP⟩ := Finset.mem_filter.mp hb; hA_val b hb0 hb1 hP
  have hB_sum := hsum_b B u₂ fun b hb ↦
    let ⟨_, hb0, hb1, hP⟩ := Finset.mem_filter.mp hb; hB_val b hb0 hb1 hP
  have hpart := card_partition_nondeg P
  rw [BooleanFunction.card_eq_two_pow_finrank F] at hpart; change #A + #B = 2 ^ n - 2 at hpart
  have h2n_ge2 : 2 ≤ 2 ^ n := two_pow_ge_of_le (by norm_num : 2 ≤ 2 ^ 1)
    (Module.finrank_pos (R := ZMod 2) (M := F))
  have hAB_real : (#A : ℝ) + (#B : ℝ) = (2 : ℝ) ^ n - 2 := by
    have hnat : ((#A + #B + 2 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : #A + #B + 2 = 2 ^ n)
    push_cast at hnat; linarith
  have hlin : (#A : ℝ) * u₁ + (#B : ℝ) * u₂ = ((2 : ℝ) ^ n - 2) * u₂ + (#A : ℝ) * (u₁ - u₂) := by
    linear_combination u₂ * hAB_real
  have hu' : 0 ≤ u₁ - u₂ := sub_nonneg.mpr hu; nlinarith
private lemma inner_sub_le_of_dimKer_two_buckets {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod 2) F] (a : F) (d₁ d₂ d₃ e₁ e₂ : ℕ) (A_lb : ℝ)
    (he₁ : e₁ ≤ e₂) (he₂ : e₂ ≤ Module.finrank (ZMod 2) F - 1)
    (he₁_1 : (Module.finrank (ZMod 2) F + d₁) / 2 - 1 ≤ e₁)
    (he₁_2 : (Module.finrank (ZMod 2) F + d₂) / 2 - 1 ≤ e₁)
    (he₂_3 : (Module.finrank (ZMod 2) F + d₃) / 2 - 1 = e₂)
    (hmem : ∀ b : F, b ≠ 0 → b ≠ 1 → dimKerQ a b ∈ ({d₁, d₂, d₃} : Set ℕ))
    (hA_ge : A_lb ≤ (#(Finset.univ.filter fun b : F ↦
      b ≠ 0 ∧ b ≠ 1 ∧ (dimKerQ a b = d₁ ∨ dimKerQ a b = d₂)) : ℝ)) :
    let n := Module.finrank (ZMod 2) F
    (2 : ℝ) ^ (2 * n) - 2 * ∑ b : F, (nlSecondDeriv a b : ℝ) ≤
      (2 : ℝ) ^ (2 * n) - 2 * (((2 : ℝ) ^ n - 2) * ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ e₂) +
        A_lb * (((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ e₁) - ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ e₂))) := by
  intro n
  have hnl_eq : ∀ b : F, nlSecondDeriv a b = 2 ^ (n - 1) - 2 ^ ((n + dimKerQ a b) / 2 - 1) :=
    fun b ↦ firstNonlinearity_secondDeriv_eq a b
  have h2e : (2 : ℝ) ^ e₁ ≤ (2 : ℝ) ^ e₂ := pow_le_pow_right₀ (by norm_num) he₁
  refine inner_sub_le_of_two_buckets (nlSecondDeriv a)
    ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ e₁) ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ e₂) A_lb (by linarith)
    (fun b ↦ dimKerQ a b = d₁ ∨ dimKerQ a b = d₂)
    (fun b _ _ hk ↦ by
      rw [hnl_eq b]
      have hle_e : (n + dimKerQ a b) / 2 - 1 ≤ e₁ := by
        rcases hk with h | h <;> rw [h] <;> first | exact he₁_1 | exact he₁_2
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos (hle_e.trans (he₁.trans he₂)))]; push_cast
      linarith [pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hle_e])
    (fun b hb0 hb1 hnot ↦ by
      have hm := hmem b hb0 hb1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      have hd3 : dimKerQ a b = d₃ :=
        hm.resolve_left (fun h ↦ hnot (.inl h)) |>.resolve_left (fun h ↦ hnot (.inr h))
      rw [hnl_eq b]
      have heq_e : (n + dimKerQ a b) / 2 - 1 = e₂ := by rw [hd3]; exact he₂_3
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos (heq_e ▸ he₂)), heq_e]; push_cast; rfl)
    hA_ge
private lemma two_rpow_eq_two_pow {r : ℝ} {k : ℕ} (h : r = (k : ℝ)) :
    (2 : ℝ) ^ r = (2 : ℝ) ^ k := by rw [h, Real.rpow_natCast]
private lemma two_rpow_half_nat {a k : ℕ} (h : a = 2 * k) :
    (2 : ℝ) ^ ((a : ℝ) / 2) = (2 : ℝ) ^ k := by
  have hk : (a : ℝ) = 2 * (k : ℝ) := by exact_mod_cast h
  exact two_rpow_eq_two_pow (k := k) (by linarith)
private lemma two_rpow_log_div_log {c : ℝ} (hc : 0 < c) :
    (2 : ℝ) ^ (Real.log c / Real.log 2) = c := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog2, Real.exp_log hc]
private lemma rpow_sq {b : ℝ} (hb : 0 ≤ b) (q : ℝ) : (b ^ q) ^ 2 = b ^ (2 * q) := by
  rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hb]; congr 1; push_cast; ring
private lemma two_rpow_split (x y : ℝ) : (2 : ℝ) ^ (x + y) = (2 : ℝ) ^ x * (2 : ℝ) ^ y :=
  Real.rpow_add (by norm_num) x y
private lemma mul_two_rpow_sq (c e : ℝ) :
    (c * (2 : ℝ) ^ e) ^ 2 = c ^ 2 * (2 : ℝ) ^ (2 * e) := by rw [mul_pow, rpow_sq (by norm_num)]
private lemma two_mul_rpow_prod (c₁ c₂ e₁ e₂ : ℝ) :
    2 * (c₁ * (2 : ℝ) ^ e₁) * (c₂ * (2 : ℝ) ^ e₂) = (2 * c₁ * c₂) * (2 : ℝ) ^ (e₁ + e₂) := by
  rw [two_rpow_split]; ring
private lemma two_pow_mul_two_rpow (n : ℕ) (c e : ℝ) :
    (2 : ℝ) ^ n * (c * (2 : ℝ) ^ e) = c * (2 : ℝ) ^ ((n : ℝ) + e) := by
  rw [← Real.rpow_natCast (2 : ℝ) n, two_rpow_split]; ring
private lemma rpow_le_of_pow_le {x y q : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ (q * k) ≤ y ^ k) : x ^ q ≤ y :=
  le_of_pow_le_pow_left₀ hk hy (by rwa [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hx])
private lemma le_rpow_of_le_pow {x y q : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 ≤ x)
    (h : y ^ k ≤ x ^ (q * k)) : y ≤ x ^ q :=
  le_of_pow_le_pow_left₀ hk (Real.rpow_nonneg hx q)
    (by rwa [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hx])
private lemma le_mul_rpow_neg {b c k q : ℝ} (hb : 0 < b) (h : c * b ^ q ≤ k) :
    c ≤ k * b ^ (-q) := by
  rw [Real.rpow_neg hb.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hb q)]; exact h
private lemma two_rpow_add_mul_log_div {b : ℝ} (hb : 0 < b) (x c : ℝ) :
    (2 : ℝ) ^ (x + c * (Real.log b / Real.log 2)) = b ^ c * (2 : ℝ) ^ x := by
  rw [two_rpow_split, mul_comm c, Real.rpow_mul (by norm_num), two_rpow_log_div_log hb, mul_comm]
private lemma two_pow_le_two_rpow_five_quarter (n : ℕ) :
    (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((5 : ℝ) * n / 4) :=
  (Real.rpow_natCast (2 : ℝ) n) ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
private lemma nl3_ge_of_uv_AB {m n : ℕ} {R_in u v A B E₁ E₂ : ℝ}
    (hlb : (m : ℝ) ≥ (2 : ℝ) ^ (n - 1) -
      (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) * Real.sqrt R_in + (2 : ℝ) ^ n))
    (huv : 0 ≤ u + v) (hAB : 0 ≤ A + B) (h1 : R_in ≤ (u + v) ^ 2)
    (h2 : (2 : ℝ) ^ n * (u + v) + (2 : ℝ) ^ n ≤ (A + B) ^ 2)
    (hlog : (1 / 2 : ℝ) * (A + B) = (2 : ℝ) ^ E₁ + (2 : ℝ) ^ E₂) :
    (m : ℝ) ≥ (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ E₁ - (2 : ℝ) ^ E₂ := by
  have hs1 : Real.sqrt R_in ≤ u + v := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq huv)
  have h2n_ge1 : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
  have houter : ((2 : ℝ) ^ n - 1) * Real.sqrt R_in + (2 : ℝ) ^ n ≤ (A + B) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hs1 h2n_ge1; nlinarith
  have hs2 : Real.sqrt (((2 : ℝ) ^ n - 1) * Real.sqrt R_in + (2 : ℝ) ^ n) ≤ A + B :=
    (Real.sqrt_le_sqrt houter).trans_eq (Real.sqrt_sq hAB)
  linarith

/-- `Theorem \ref{theorem_3}` (even $n \ge 6$): third-order nonlinearity lower bound for
$f(x) = \mathrm{tr}_n(x^{15})$. -/
theorem nonlinearityOrder_three_quarticFifteenFunc_even {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (heven : Even (Module.finrank (ZMod 2) F))
    (hn6 : 6 ≤ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 3 (quarticFifteenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) *
          Real.sqrt ((1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n + 4) +
            (7 / 3 : ℝ) * (2 : ℝ) ^ (n + 1) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 5)) +
          (2 : ℝ) ^ n) := by
  classical
  intro n
  rcases heven with ⟨m, hm⟩
  have hn_eq : n = m + m := hm
  have ⟨hm3, hn_div⟩ : 3 ≤ m ∧ n / 2 = m := ⟨by omega, by omega⟩
  refine nonlinearityOrder_three_of_inner_bound fun a ha ↦ ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  obtain ⟨_, _, hA_ge, _⟩ := finrank_linearKernelSubmodule_secondDeriv_even ⟨m, hm⟩ ha0
  have hbuck := inner_sub_le_of_dimKer_two_buckets a 2 4 6 (n / 2 + 1) (n / 2 + 2)
    (((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ ((n : ℝ) / 2 + 1) - 4) / 3)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun b hb0 hb1 ↦ dimKer_secondDeriv_even_mem ⟨m, hm⟩ ha0 hb0 hb1) hA_ge
  set x : ℝ := (2 : ℝ) ^ m
  have h2n : (2 : ℝ) ^ n = x ^ 2 := by rw [hn_eq, pow_add, ← sq]
  have h2n1 : (2 : ℝ) ^ (n - 1) = x ^ 2 / 2 := by
    have : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have h2_2n : (2 : ℝ) ^ (2 * n) = x ^ 4 := by rw [mul_comm 2 n, pow_mul, h2n]; ring
  have h2_m1 : (2 : ℝ) ^ (n / 2 + 1) = 2 * x := by rw [hn_div, pow_succ']
  have h2_m2 : (2 : ℝ) ^ (n / 2 + 2) = 4 * x := by
    rw [hn_div, show m + 2 = m + 1 + 1 by ring, pow_succ', pow_succ']; ring
  have hnm : (n : ℝ) = 2 * (m : ℝ) := by rw [hn_eq]; push_cast; ring
  have hr1 : (2 : ℝ) ^ ((n : ℝ) / 2 + 1) = 2 * x := by
    rw [two_rpow_eq_two_pow (k := m + 1) (by push_cast; linarith), pow_succ']
  have hr2 : (2 : ℝ) ^ ((3 : ℝ) / 2 * n + 4) = 16 * x ^ 3 := by
    rw [two_rpow_eq_two_pow (k := 3 * m + 4) (by push_cast; linarith),
      pow_add, mul_comm 3 m, pow_mul]; ring
  have hr3 : (2 : ℝ) ^ ((n : ℝ) / 2 + 5) = 32 * x := by
    rw [two_rpow_eq_two_pow (k := m + 5) (by push_cast; linarith), pow_add]; ring
  refine hbuck.trans_eq ?_
  rw [pow_succ' (2 : ℝ) n, h2_2n, h2n, h2n1, h2_m1, h2_m2, hr1, hr2, hr3]; ring

/-- `Theorem \ref{theorem_3}` (odd $n \ge 6$): third-order nonlinearity lower bound for
$f(x) = \mathrm{tr}_n(x^{15})$. -/
theorem nonlinearityOrder_three_quarticFifteenFunc_odd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hodd : Odd (Module.finrank (ZMod 2) F))
    (hn6 : 6 ≤ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 3 (quarticFifteenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) *
          Real.sqrt ((29 / 8 : ℝ) * (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 2) +
            (2 : ℝ) ^ (n + 1) - 7 * (2 : ℝ) ^ (((n + 5 : ℕ) : ℝ) / 2)) +
          (2 : ℝ) ^ n) := by
  classical
  intro n
  rcases hodd with ⟨r, hr⟩
  have hr3 : 3 ≤ r := by omega
  refine nonlinearityOrder_three_of_inner_bound fun a ha ↦ ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  obtain ⟨_, _, hA_ge, _⟩ := finrank_linearKernelSubmodule_secondDeriv_odd ⟨r, hr⟩ hn6 ha0
  have hbuck := inner_sub_le_of_dimKer_two_buckets a 1 3 5 ((n + 1) / 2) ((n + 3) / 2)
    (3 * (2 : ℝ) ^ (n - 4) + 10)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun b hb0 hb1 ↦ dimKer_secondDeriv_odd_mem ⟨r, hr⟩ ha0 hb0 hb1) (by exact_mod_cast hA_ge)
  set x : ℝ := (2 : ℝ) ^ (r - 3)
  have h2_n4 : (2 : ℝ) ^ (n - 4) = 8 * x ^ 2 := by
    rw [show n - 4 = (r - 3) * 2 + 3 by omega, pow_add, pow_mul]; ring
  have h2_n1 : (2 : ℝ) ^ (n - 1) = 64 * x ^ 2 := by
    rw [show n - 1 = (r - 3) * 2 + 6 by omega, pow_add, pow_mul]; ring
  have h2_n : (2 : ℝ) ^ n = 128 * x ^ 2 := by
    rw [show n = (r - 3) * 2 + 7 by omega, pow_add, pow_mul]; ring
  have h2_2n : (2 : ℝ) ^ (2 * n) = 16384 * x ^ 4 := by rw [mul_comm 2 n, pow_mul, h2_n]; ring
  have h2_half1 : (2 : ℝ) ^ ((n + 1) / 2) = 16 * x := by
    rw [show (n + 1) / 2 = (r - 3) + 4 by omega, pow_add]; ring
  have h2_half3 : (2 : ℝ) ^ ((n + 3) / 2) = 32 * x := by
    rw [show (n + 3) / 2 = (r - 3) + 5 by omega, pow_add]; ring
  have hrpow1 : (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 2) = 2048 * x ^ 3 := by
    rw [two_rpow_half_nat (k := 3 * (r - 3) + 11) (by omega), pow_add, mul_comm 3, pow_mul]; ring
  have hrpow2 : (2 : ℝ) ^ (((n + 5 : ℕ) : ℝ) / 2) = 64 * x := by
    rw [two_rpow_half_nat (k := (r - 3) + 6) (by omega), pow_add]; ring
  refine hbuck.trans_eq ?_
  rw [pow_succ' (2 : ℝ) n, h2_2n, h2_n, h2_n1, h2_n4, h2_half1, h2_half3, hrpow1, hrpow2]; ring

/-- Combined `Theorem \ref{theorem_3}` (`main.tex:402-415`) for $n \ge 6$. -/
theorem nonlinearityOrder_three_quarticFifteenFunc {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hn6 : 6 ≤ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (Even n →
      (nonlinearityOrder F 3 (quarticFifteenFunc F) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) *
            Real.sqrt ((1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n + 4) +
              (7 / 3 : ℝ) * (2 : ℝ) ^ (n + 1) - (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 5)) +
            (2 : ℝ) ^ n)) ∧
    (Odd n →
      (nonlinearityOrder F 3 (quarticFifteenFunc F) : ℝ) ≥
        (2 : ℝ) ^ (n - 1) -
          (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) *
            Real.sqrt ((29 / 8 : ℝ) * (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 2) +
              (2 : ℝ) ^ (n + 1) - 7 * (2 : ℝ) ^ (((n + 5 : ℕ) : ℝ) / 2)) +
            (2 : ℝ) ^ n)) :=
  ⟨fun heven ↦ nonlinearityOrder_three_quarticFifteenFunc_even heven hn6,
   fun hodd ↦ nonlinearityOrder_three_quarticFifteenFunc_odd hodd hn6⟩

/-- Asymptotic form of `Theorem \ref{theorem_3}` (`main.tex:408`) for even $n \ge 6$:
$\mathrm{nl}_3(f) \ge 2^{n-1} - 2^{\frac{7n}{8} - \frac{1}{4}\log_2 3} - 2^{\frac{3n}{8}}$. -/
theorem nonlinearityOrder_three_quarticFifteenFunc_asymptotic_even {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F]
    (heven : Even (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 3 (quarticFifteenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (2 : ℝ) ^ ((7 : ℝ) * n / 8 - (1 / 4 : ℝ) * (Real.log 3 / Real.log 2)) -
        (2 : ℝ) ^ ((3 : ℝ) * n / 8) := by
  intro n
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_le2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  set u : ℝ := (4 / Real.sqrt 3) * (2 : ℝ) ^ ((3 : ℝ) * n / 4)
  set v : ℝ := 2 * (2 : ℝ) ^ ((n : ℝ) / 4)
  set A : ℝ := 2 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ ((7 : ℝ) * n / 8)
  set B : ℝ := 2 * (2 : ℝ) ^ ((3 : ℝ) * n / 8)
  refine nl3_ge_of_uv_AB (u := u) (v := v) (A := A) (B := B)
    (nonlinearityOrder_three_quarticFifteenFunc_even heven hn6)
    (by positivity) (by positivity) ?_ ?_ ?_
  · have hu2 : u ^ 2 = (1 / 3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2 * n + 4) := by
      dsimp only [u]; rw [mul_two_rpow_sq, div_pow, Real.sq_sqrt (by norm_num),
        show 2 * ((3 : ℝ) * n / 4) = ((3 : ℝ) / 2 * n + 4) + (-4 : ℝ) by ring,
        two_rpow_split, show (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 by norm_num]; ring
    have huv : 2 * u * v = (16 / Real.sqrt 3) * (2 : ℝ) ^ n := by
      dsimp only [u, v]
      rw [two_mul_rpow_prod, show (3 : ℝ) * n / 4 + (n : ℝ) / 4 = n by ring, Real.rpow_natCast]
      simp only [div_eq_mul_inv]; ring
    have h8 : (8 : ℝ) ≤ 16 / Real.sqrt 3 := by rw [le_div_iff₀ h3_pos]; linarith
    have hcoeff : (7 / 3 : ℝ) * (2 : ℝ) ^ (n + 1) ≤ (16 / Real.sqrt 3) * (2 : ℝ) ^ n := by
      rw [pow_succ']; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    nlinarith [show (0 : ℝ) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2 + 5) by positivity, sq_nonneg v]
  · have h3_14 : ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = 1 / Real.sqrt 3 := by
      rw [rpow_sq (by norm_num), show 2 * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow, inv_eq_one_div]
    have hA2 : A ^ 2 = (2 : ℝ) ^ n * u := by
      dsimp only [A, u]; rw [mul_two_rpow_sq, mul_pow, h3_14, two_pow_mul_two_rpow,
        show 2 * ((7 : ℝ) * n / 8) = (n : ℝ) + (3 : ℝ) * n / 4 by ring]
      simp only [div_eq_mul_inv]; ring
    have h2AB : 2 * A * B = 8 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ ((5 : ℝ) * n / 4) := by
      dsimp only [A, B]; rw [two_mul_rpow_prod,
        show (7 : ℝ) * n / 8 + (3 : ℝ) * n / 8 = (5 : ℝ) * n / 4 by ring]; ring
    have h2nv : (2 : ℝ) ^ n * v = 2 * (2 : ℝ) ^ ((5 : ℝ) * n / 4) := by
      dsimp only [v]
      rw [two_pow_mul_two_rpow, show (n : ℝ) + (n : ℝ) / 4 = (5 : ℝ) * n / 4 by ring]
    have h2n_le := two_pow_le_two_rpow_five_quarter n
    have h3_14_le : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      rpow_le_of_pow_le (k := 4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    have h4_le : 4 ≤ 8 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) := le_mul_rpow_neg (by norm_num) (by linarith)
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * n / 4) by positivity, sq_nonneg B]
  · rw [sub_eq_add_neg, ← neg_mul, two_rpow_add_mul_log_div (by norm_num)]; dsimp only [A, B]; ring

/-- Asymptotic form of `Theorem \ref{theorem_3}` (`main.tex:411`) for odd $n \ge 6$:
$\mathrm{nl}_3(f) \ge 2^{n-1} -
2^{\frac{7n}{8} - \frac{13}{8} + \frac{1}{4}\log_2 29} - 2^{\frac{3n}{8}}$. -/
theorem nonlinearityOrder_three_quarticFifteenFunc_asymptotic_odd {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod 2) F]
    (hodd : Odd (Module.finrank (ZMod 2) F)) (hn6 : 6 ≤ Module.finrank (ZMod 2) F) :
    let n := Module.finrank (ZMod 2) F
    (nonlinearityOrder F 3 (quarticFifteenFunc F) : ℝ) ≥
      (2 : ℝ) ^ (n - 1) -
        (2 : ℝ) ^ ((7 : ℝ) * n / 8 - 13 / 8 + (1 / 4 : ℝ) * (Real.log 29 / Real.log 2)) -
        (2 : ℝ) ^ ((3 : ℝ) * n / 8) := by
  intro n
  have h5_le29 : 5 ≤ Real.sqrt 29 := Real.le_sqrt_of_sq_le (by norm_num)
  set u : ℝ := Real.sqrt 29 * (2 : ℝ) ^ ((3 : ℝ) * n / 4 - 5 / 4)
  set v : ℝ := (2 : ℝ) ^ ((n : ℝ) / 4)
  set A : ℝ := (29 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) * n / 8 - 5 / 8)
  set B : ℝ := 2 * (2 : ℝ) ^ ((3 : ℝ) * n / 8)
  have hv1 : v = 1 * (2 : ℝ) ^ ((n : ℝ) / 4) := (one_mul _).symm
  refine nl3_ge_of_uv_AB (u := u) (v := v) (A := A) (B := B)
    (nonlinearityOrder_three_quarticFifteenFunc_odd hodd hn6)
    (by positivity) (by positivity) ?_ ?_ ?_
  · have hu2 : u ^ 2 = (29 / 8 : ℝ) * (2 : ℝ) ^ (((3 * n + 1 : ℕ) : ℝ) / 2) := by
      dsimp only [u]; rw [mul_two_rpow_sq, Real.sq_sqrt (by norm_num),
        show 2 * ((3 : ℝ) * n / 4 - 5 / 4) = ((3 * n + 1 : ℕ) : ℝ) / 2 + (-3) by push_cast; ring,
        two_rpow_split, show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num]; ring
    have huv : 2 * u * v = 2 * Real.sqrt 29 * (2 : ℝ) ^ (-(5 / 4 : ℝ)) * (2 : ℝ) ^ n := by
      dsimp only [u]; rw [hv1, two_mul_rpow_prod,
        show (3 : ℝ) * n / 4 - 5 / 4 + (n : ℝ) / 4 = -(5 / 4 : ℝ) + (n : ℝ) by linarith,
        two_rpow_split, Real.rpow_natCast]; ring
    have h2_54 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 :=
      rpow_le_of_pow_le (k := 4) (by decide) (by norm_num) (by norm_num) (by norm_num)
    have hge2 : 2 ≤ 2 * Real.sqrt 29 * (2 : ℝ) ^ (-(5 / 4 : ℝ)) :=
      le_mul_rpow_neg (by norm_num) (by linarith)
    have hcoeff :
        (2 : ℝ) ^ (n + 1) ≤ 2 * Real.sqrt 29 * (2 : ℝ) ^ (-(5 / 4 : ℝ)) * (2 : ℝ) ^ n := by
      rw [pow_succ']; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    nlinarith [show (0 : ℝ) ≤ 7 * (2 : ℝ) ^ (((n + 5 : ℕ) : ℝ) / 2) by positivity, sq_nonneg v]
  · have h29_14 : ((29 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 29 := by
      rw [rpow_sq (by norm_num), Real.sqrt_eq_rpow]; norm_num
    have hA2 : A ^ 2 = (2 : ℝ) ^ n * u := by
      dsimp only [A, u]; rw [mul_two_rpow_sq, h29_14, two_pow_mul_two_rpow,
        show 2 * ((7 : ℝ) * n / 8 - 5 / 8) = (n : ℝ) + ((3 : ℝ) * n / 4 - 5 / 4) by ring]
    have h2AB : 2 * A * B =
        4 * (29 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(5 / 8 : ℝ)) * (2 : ℝ) ^ ((5 : ℝ) * n / 4) := by
      dsimp only [A, B]; rw [two_mul_rpow_prod,
        show (7 : ℝ) * n / 8 - 5 / 8 + (3 : ℝ) * n / 8 = -(5 / 8 : ℝ) + (5 : ℝ) * n / 4 by
          linarith, two_rpow_split]; ring
    have h2nv : (2 : ℝ) ^ n * v = (2 : ℝ) ^ ((5 : ℝ) * n / 4) := by
      rw [hv1, two_pow_mul_two_rpow, one_mul, show (n : ℝ) + (n : ℝ) / 4 = (5 : ℝ) * n / 4 by ring]
    have h2n_le := two_pow_le_two_rpow_five_quarter n
    have h2_le29 : 2 ≤ (29 : ℝ) ^ (1 / 4 : ℝ) :=
      le_rpow_of_le_pow (k := 4) (by decide) (by norm_num) (by norm_num)
    have h2_58 : (2 : ℝ) ^ (5 / 8 : ℝ) ≤ 2 :=
      rpow_le_of_pow_le (k := 8) (by decide) (by norm_num) (by norm_num) (by norm_num)
    have h2_le : 2 ≤ 4 * (29 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(5 / 8 : ℝ)) :=
      le_mul_rpow_neg (by norm_num) (by nlinarith)
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * n / 4) by positivity, sq_nonneg B]
  · rw [show (7 : ℝ) * n / 8 - 13 / 8 + (1 / 4 : ℝ) * (Real.log 29 / Real.log 2) =
        ((7 : ℝ) * n / 8 - 5 / 8 + (-1 : ℝ)) + (1 / 4 : ℝ) * (Real.log 29 / Real.log 2) by ring,
      two_rpow_add_mul_log_div (by norm_num), two_rpow_split,
      show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]; dsimp only [A, B]; ring

private lemma nat_le_of_nested_sqrt_bound {m n T : ℕ} (hT : 1 ≤ T) {R : ℝ}
    (hm : (m : ℝ) ≥ (2 : ℝ) ^ (n - 1) -
      (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ n - 1) * Real.sqrt R + (2 : ℝ) ^ n))
    (hR0 : 0 ≤ R) (hD : 0 < 2 * ((2 : ℝ) ^ (n - 1) - ((T - 1 : ℕ) : ℝ)))
    (hD2 : 0 < (2 * ((2 : ℝ) ^ (n - 1) - ((T - 1 : ℕ) : ℝ))) ^ 2 - (2 : ℝ) ^ n)
    (hsq : ((2 : ℝ) ^ n - 1) ^ 2 * R <
      ((2 * ((2 : ℝ) ^ (n - 1) - ((T - 1 : ℕ) : ℝ))) ^ 2 - (2 : ℝ) ^ n) ^ 2) : T ≤ m := by
  set D : ℝ := 2 * ((2 : ℝ) ^ (n - 1) - ((T - 1 : ℕ) : ℝ))
  have h1 : ((2 : ℝ) ^ n - 1) * Real.sqrt R < D ^ 2 - (2 : ℝ) ^ n :=
    lt_of_pow_lt_pow_left₀ 2 hD2.le (by rw [mul_pow, Real.sq_sqrt hR0]; exact hsq)
  have h2 : Real.sqrt (((2 : ℝ) ^ n - 1) * Real.sqrt R + (2 : ℝ) ^ n) < D := by
    rw [Real.sqrt_lt' hD]; linarith
  dsimp only [D] at h2
  have hnat : T - 1 < m := Nat.cast_lt.mp (by linarith : ((T - 1 : ℕ) : ℝ) < (m : ℝ))
  omega
private lemma table_odd_step {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] (m T : ℕ)
    (hk : Module.finrank (ZMod 2) F = 2 * m + 1) (hm : 3 ≤ m := by decide) (hT : 1 ≤ T := by decide)
    (hR0 : 0 ≤ (29 / 8 : ℝ) * (2 : ℝ) ^ (3 * m + 2) + (2 : ℝ) ^ (2 * m + 2) -
      7 * (2 : ℝ) ^ (m + 3) := by norm_num)
    (hD : 0 < 2 * ((2 : ℝ) ^ (2 * m) - ((T - 1 : ℕ) : ℝ)) := by norm_num)
    (hD2 : 0 < (2 * ((2 : ℝ) ^ (2 * m) - ((T - 1 : ℕ) : ℝ))) ^ 2 -
      (2 : ℝ) ^ (2 * m + 1) := by norm_num)
    (hsq : ((2 : ℝ) ^ (2 * m + 1) - 1) ^ 2 * ((29 / 8 : ℝ) * (2 : ℝ) ^ (3 * m + 2) +
        (2 : ℝ) ^ (2 * m + 2) - 7 * (2 : ℝ) ^ (m + 3)) <
      ((2 * ((2 : ℝ) ^ (2 * m) - ((T - 1 : ℕ) : ℝ))) ^ 2 - (2 : ℝ) ^ (2 * m + 1)) ^ 2 := by
      norm_num) :
    T ≤ nonlinearityOrder F 3 (quarticFifteenFunc F) := by
  have hlb := nonlinearityOrder_three_quarticFifteenFunc_odd (F := F) (hk ▸ ⟨m, rfl⟩) (by omega)
  dsimp only at hlb; rw [hk, two_rpow_half_nat (k := 3 * m + 2) (by omega),
    two_rpow_half_nat (k := m + 3) (by omega), show 2 * m + 1 - 1 = 2 * m by omega,
    show 2 * m + 1 + 1 = 2 * m + 2 by omega] at hlb
  exact nat_le_of_nested_sqrt_bound hT hlb hR0 hD hD2 hsq

/-- Concrete lower bounds in `Table \ref{table_for_odd}` (`main.tex:1413-1425`) for odd
$7 \le n \le 19$. -/
theorem nonlinearityOrder_three_quarticFifteenFunc_table_odd {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    let n := Module.finrank (ZMod 2) F
    (n = 7 → 12 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 9 → 80 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 11 → 429 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 13 → 2096 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 15 → 9660 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 17 → 42923 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 19 → 186092 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) :=
  ⟨table_odd_step 3 12, table_odd_step 4 80, table_odd_step 5 429, table_odd_step 6 2096,
   table_odd_step 7 9660, table_odd_step 8 42923, table_odd_step 9 186092⟩

private lemma table_even_step {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] (m T : ℕ)
    (hk : Module.finrank (ZMod 2) F = m + m) (hm : 3 ≤ m := by decide) (hT : 1 ≤ T := by decide)
    (hR0 : 0 ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (3 * m + 4) + (7 / 3 : ℝ) * (2 : ℝ) ^ (m + m + 1) -
      (1 / 3 : ℝ) * (2 : ℝ) ^ (m + 5) := by norm_num)
    (hD : 0 < 2 * ((2 : ℝ) ^ (m + m - 1) - ((T - 1 : ℕ) : ℝ)) := by norm_num)
    (hD2 : 0 < (2 * ((2 : ℝ) ^ (m + m - 1) - ((T - 1 : ℕ) : ℝ))) ^ 2 -
      (2 : ℝ) ^ (m + m) := by norm_num)
    (hsq : ((2 : ℝ) ^ (m + m) - 1) ^ 2 * ((1 / 3 : ℝ) * (2 : ℝ) ^ (3 * m + 4) +
        (7 / 3 : ℝ) * (2 : ℝ) ^ (m + m + 1) - (1 / 3 : ℝ) * (2 : ℝ) ^ (m + 5)) <
      ((2 * ((2 : ℝ) ^ (m + m - 1) - ((T - 1 : ℕ) : ℝ))) ^ 2 - (2 : ℝ) ^ (m + m)) ^ 2 := by
      norm_num) :
    T ≤ nonlinearityOrder F 3 (quarticFifteenFunc F) := by
  have hlb := nonlinearityOrder_three_quarticFifteenFunc_even (F := F) (hk ▸ ⟨m, rfl⟩) (by omega)
  dsimp only at hlb; rw [hk, two_rpow_eq_two_pow (k := 3 * m + 4) (by push_cast; ring),
    two_rpow_eq_two_pow (k := m + 5) (by push_cast; ring)] at hlb
  exact nat_le_of_nested_sqrt_bound hT hlb hR0 hD hD2 hsq

/-- Concrete lower bounds in `Table \ref{table_for_even}` (`main.tex:1426-1438`) for even
$8 \le n \le 20$. -/
theorem nonlinearityOrder_three_quarticFifteenFunc_table_even {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] :
    let n := Module.finrank (ZMod 2) F
    (n = 8 → 30 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 10 → 183 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 12 → 944 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 14 → 4484 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 16 → 20308 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 18 → 89180 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) ∧
    (n = 20 → 383411 ≤ nonlinearityOrder F 3 (quarticFifteenFunc F)) :=
  ⟨table_even_step 4 30, table_even_step 5 183, table_even_step 6 944, table_even_step 7 4484,
   table_even_step 8 20308, table_even_step 9 89180, table_even_step 10 383411⟩

end ThirdOrderNonlinearity

end Papers.arxiv_2309_11229
