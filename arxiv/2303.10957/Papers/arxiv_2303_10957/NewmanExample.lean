module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Salazar Celis, "Adaptive Thiele
   interpolation", arXiv:2303.10957 (v1), https://arxiv.org/abs/2303.10957v1, DOI:
   https://doi.org/10.1145/3594252.3594254. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10957.GreedyAlgorithm
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Newman Interpolation Nodes and Left-to-Right Breakdown Example

This module formalizes Section 3 (`Numerical example`) of Oliver Salazar Celis,
*Adaptive Thiele interpolation* (`arXiv:2303.10957v1`).

For any integer $n \ge 1$ and $\eta = \exp(-1/\sqrt{n}) \in (0, 1)$, the $2n + 1$ Newman
interpolation points on $[-1, 1]$ are
$$
(-1, -\eta, -\eta^2, \dots, -\eta^{n-1}, 0, \eta^{n-1}, \dots, \eta, 1)
$$
paired with function values $f(x_i) = |x_i|$. We prove:
1. the Newman nodes are strictly increasing and pairwise distinct in $[-1, 1]$;
2. for any $n \ge 1$, the first left-to-right convergent reconstructs $C_1(x) = -x$;
3. for every $n \ge 1$, left-to-right Thiele inverse differences encounter division by zero
   ($\varphi_1[x_0, x_2] = \infty$ for $n = 1$, and $\varphi_2[x_0, x_1, x_2] = \infty$ for
   $n \ge 2$ because the left-hand nodes lie on $y = -x$);
4. adaptive point ordering avoids division by zero and interpolates $|x|$ at all $2n + 1$ Newman
   nodes.

## Main declarations

* `Papers.arxiv_2303_10957.newmanEta`: the Newman scaling factor $\eta = \exp(-1/\sqrt{n})$.
* `Papers.arxiv_2303_10957.newmanNode`: the $2n + 1$ Newman interpolation nodes.
* `Papers.arxiv_2303_10957.newmanVal`: the target function values $f(x_i) = |x_i|$.
* `Papers.arxiv_2303_10957.newmanNode_strictMono`,
  `Papers.arxiv_2303_10957.newmanNode_injective`: strict monotonicity and injectivity of the
  $2n + 1$ Newman nodes for $n \ge 1$.
* `Papers.arxiv_2303_10957.newman_first_two_invDiff`,
  `Papers.arxiv_2303_10957.newman_first_convergent_eq_neg`: initial inverse differences
  $\varphi_0[x_0] = 1$, $\varphi_1[x_0, x_1] = -1$ and exact reconstruction $C_1(x) = -x$.
* `Papers.arxiv_2303_10957.newman_left_to_right_div_zero`: left-to-right division-by-zero
  breakdown of Thiele inverse differences on Newman nodes for every $n \ge 1$.
* `Papers.arxiv_2303_10957.newman_adaptive_exists`,
  `Papers.arxiv_2303_10957.newman_greedy_adaptive_exists`: existence of division-free adaptive
  and greedy adaptive permutations interpolating $|x|$ at all $2n + 1$ Newman nodes (with initial
  node $x_{\sigma(0)} = 0$).

## Source correspondence

`Thiele_Salazar.tex` (`arXiv:2303.10957v1`):
* Equation: `Papers.arxiv_2303_10957.newmanEta`,
  `Papers.arxiv_2303_10957.newmanNode`, `Papers.arxiv_2303_10957.newmanVal`.
* Section 3 left-to-right breakdown and adaptive / greedy recovery:
  `Papers.arxiv_2303_10957.newmanNode_strictMono`,
  `Papers.arxiv_2303_10957.newman_first_two_invDiff`,
  `Papers.arxiv_2303_10957.newman_first_convergent_eq_neg`,
  `Papers.arxiv_2303_10957.newman_left_to_right_div_zero`,
  `Papers.arxiv_2303_10957.newman_adaptive_exists`,
  `Papers.arxiv_2303_10957.newman_greedy_adaptive_exists`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10957

open PaperLib.NumericalAnalysis
open scoped Polynomial

/-- Newman scaling parameter $\eta = \exp(-1 / \sqrt{n})$. -/
noncomputable def newmanEta (n : ℕ) : ℝ :=
  Real.exp (-(1 / Real.sqrt n))

theorem newmanEta_def (n : ℕ) :
    newmanEta n = Real.exp (-(1 / Real.sqrt n)) := by
  simp [newmanEta]

theorem newmanEta_pos (n : ℕ) : 0 < newmanEta n := by
  rw [newmanEta_def]
  exact Real.exp_pos _

theorem newmanEta_lt_one {n : ℕ} (hn : 1 ≤ n) : newmanEta n < 1 := by
  rw [newmanEta_def, Real.exp_lt_one_iff]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  linarith [one_div_pos.mpr hsqrt]

/-- The $2n + 1$ Newman interpolation nodes in $[-1, 1]$:
$(-1, -\eta, \dots, -\eta^{n-1}, 0, \eta^{n-1}, \dots, \eta, 1)$. -/
noncomputable def newmanNode (n : ℕ) (i : Fin (2 * n + 1)) : ℝ :=
  if i.1 < n then -(newmanEta n) ^ i.1
  else if i.1 = n then 0
  else (newmanEta n) ^ (2 * n - i.1)

/-- Function values $f(x_i) = |x_i|$ at the Newman nodes. -/
noncomputable def newmanVal (n : ℕ) (i : Fin (2 * n + 1)) : ℝ :=
  |newmanNode n i|

theorem newmanNode_left {n : ℕ} {i : Fin (2 * n + 1)} (hi : i.1 < n) :
    newmanNode n i = -(newmanEta n) ^ i.1 := by
  simp [newmanNode, hi]

theorem newmanNode_zero (n : ℕ) (hn : 1 ≤ n) :
    newmanNode n (0 : Fin (2 * n + 1)) = -1 := by
  have hlt : (0 : Fin (2 * n + 1)).1 < n := by
    simp only [Fin.val_zero]
    omega
  rw [newmanNode_left hlt]
  simp

theorem newmanNode_mid (n : ℕ) :
    newmanNode n ⟨n, by omega⟩ = 0 := by
  simp [newmanNode]

theorem newmanNode_last (n : ℕ) (hn : 1 ≤ n) :
    newmanNode n ⟨2 * n, by omega⟩ = 1 := by
  have h1 : ¬ 2 * n < n := by omega
  have h2 : 2 * n ≠ n := by omega
  simp [newmanNode, h1, h2]

theorem newmanNode_right {n : ℕ} {i : Fin (2 * n + 1)} (hi : n < i.1) :
    newmanNode n i = (newmanEta n) ^ (2 * n - i.1) := by
  have h1 : ¬ i.1 < n := by omega
  have h2 : i.1 ≠ n := by omega
  simp [newmanNode, h1, h2]

/-- For every $n \ge 1$, the $2n + 1$ Newman nodes are strictly increasing on $[-1, 1]$. -/
theorem newmanNode_strictMono {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (newmanNode n) := by
  intro i j hij
  have hpos : 0 < newmanEta n := newmanEta_pos n
  have hlt1 : newmanEta n < 1 := newmanEta_lt_one hn
  by_cases hi_lt : i.1 < n
  · rw [newmanNode_left hi_lt]
    have hpow_i : 0 < (newmanEta n) ^ i.1 := pow_pos hpos _
    by_cases hj_lt : j.1 < n
    · rw [newmanNode_left hj_lt]
      exact neg_lt_neg (pow_lt_pow_right_of_lt_one₀ hpos hlt1 hij)
    · by_cases hj_eq : j.1 = n
      · have hj_fin : j = ⟨n, by omega⟩ := Fin.ext hj_eq
        rw [hj_fin, newmanNode_mid]
        linarith
      · have hj_gt : n < j.1 := by omega
        rw [newmanNode_right hj_gt]
        have hpow_j : 0 < (newmanEta n) ^ (2 * n - j.1) := pow_pos hpos _
        linarith
  · by_cases hi_eq : i.1 = n
    · have hi_fin : i = ⟨n, by omega⟩ := Fin.ext hi_eq
      have hj_gt : n < j.1 := by omega
      rw [hi_fin, newmanNode_mid, newmanNode_right hj_gt]
      exact pow_pos hpos _
    · have hi_gt : n < i.1 := by omega
      have hj_gt : n < j.1 := by omega
      rw [newmanNode_right hi_gt, newmanNode_right hj_gt]
      apply pow_lt_pow_right_of_lt_one₀ hpos hlt1
      have hj_le : j.1 ≤ 2 * n := Nat.lt_succ_iff.mp j.2
      omega

/-- For every $n \ge 1$, the $2n + 1$ Newman nodes are pairwise distinct. -/
theorem newmanNode_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (newmanNode n) :=
  (newmanNode_strictMono hn).injective

/-- Every Newman node lies in $[-1, 1]$. -/
theorem newmanNode_mem_Icc {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    newmanNode n i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmono := newmanNode_strictMono hn
  refine ⟨?_, ?_⟩
  · have h0 : (0 : Fin (2 * n + 1)) ≤ i := Fin.zero_le i
    rw [← newmanNode_zero n hn]
    exact hmono.monotone h0
  · have hlast : i ≤ ⟨2 * n, by omega⟩ := Nat.le_of_lt_succ i.2
    rw [← newmanNode_last n hn]
    exact hmono.monotone hlast

/-- For every $i \le n$, the Newman node $x_i$ satisfies $x_i \le 0$ and $|x_i| = -x_i$. -/
theorem newmanVal_eq_neg_of_le {n : ℕ} {i : Fin (2 * n + 1)} (hi : i.1 ≤ n) :
    newmanVal n i = -newmanNode n i := by
  have hnonpos : newmanNode n i ≤ 0 := by
    rcases Nat.eq_or_lt_of_le hi with heq | hlt
    · have hfin : i = ⟨n, by omega⟩ := Fin.ext heq
      rw [hfin, newmanNode_mid]
    · rw [newmanNode_left hlt]
      exact neg_nonpos.mpr (pow_nonneg (le_of_lt (newmanEta_pos n)) _)
  simp [newmanVal, abs_of_nonpos hnonpos]

open Classical in
/-- For every $n \ge 1$, the first two left-to-right Newman inverse differences are
$\varphi_0[x_0] = 1$ and $\varphi_1[x_0, x_1] = -1$. -/
theorem newman_first_two_invDiff {n : ℕ} (hn : 1 ≤ n) :
    thieleDiagInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) 0 = some 1 ∧
    thieleDiagInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) 1 = some (-1) := by
  have h0_eq : (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 := rfl
  have h0x : finExtend (newmanNode n) 0 = -1 := by
    rw [finExtend_lt _ (by omega : 0 < 2 * n + 1), h0_eq]
    exact newmanNode_zero n hn
  have h0f : finExtend (newmanVal n) 0 = 1 := by
    rw [finExtend_lt _ (by omega : 0 < 2 * n + 1)]
    simp only [newmanVal, h0_eq, newmanNode_zero n hn, abs_neg, abs_one]
  have h1x : finExtend (newmanNode n) 1 = if 1 < n then -newmanEta n else 0 := by
    rw [finExtend_lt _ (by omega : 1 < 2 * n + 1)]
    by_cases hn1 : 1 < n
    · have hlt : (⟨1, by omega⟩ : Fin (2 * n + 1)).1 < n := hn1
      simp only [hn1, ↓reduceIte]
      simpa using newmanNode_left hlt
    · have hneq1 : n = 1 := by omega
      subst hneq1
      simp only [lt_self_iff_false, ↓reduceIte]
      exact newmanNode_mid 1
  have h1f : finExtend (newmanVal n) 1 = -finExtend (newmanNode n) 1 := by
    rw [finExtend_lt _ (by omega : 1 < 2 * n + 1), finExtend_lt _ (by omega : 1 < 2 * n + 1)]
    exact newmanVal_eq_neg_of_le (by change 1 ≤ n; omega)
  have h1_ne : finExtend (newmanVal n) 1 ≠ 1 := by
    rw [h1f, h1x]
    split_ifs with hn1
    · have hlt1 := newmanEta_lt_one hn
      linarith
    · norm_num
  have hdiag0 :
      thieleDiagInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) 0 = some 1 := by
    rw [thieleDiagInvDiff_zero, h0f]
  have h0_inv :
      thieleInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) 0 0 = some 1 := by
    rw [thieleInvDiff_zero, h0f]
  have hdiag1 :
      thieleDiagInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) 1 = some (-1) := by
    rw [thieleDiagInvDiff_def,
      thieleInvDiff_succ_of_some_some _ _ 0 1 h0_inv (thieleInvDiff_zero _ _ 1)]
    classical
    simp only [h1_ne, ↓reduceIte, Option.some.injEq]
    rw [h1f, h0x]
    have hden_ne : -finExtend (newmanNode n) 1 - 1 ≠ 0 := by
      intro h0
      apply h1_ne
      rw [h1f]
      linarith
    field_simp [hden_ne]
    ring
  exact ⟨hdiag0, hdiag1⟩

/-- For every $n \ge 1$, the first left-to-right convergent on the Newman nodes has numerator
$A_1(X) = X$, denominator $B_1(X) = -1$, and evaluates to $C_1(x) = -x$. -/
theorem newman_first_convergent_eq_neg {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha0 : a 0 = 1) (ha1 : a 1 = -1) :
    thieleNumPoly (finExtend (newmanNode n)) a 1 = Polynomial.X ∧
    thieleDenPoly (finExtend (newmanNode n)) a 1 = -1 ∧
    ∀ x : ℝ, thieleConvergentEval (finExtend (newmanNode n)) a 1 x = -x := by
  have h0_eq : (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 := rfl
  have h0x : finExtend (newmanNode n) 0 = -1 := by
    rw [finExtend_lt _ (by omega : 0 < 2 * n + 1), h0_eq]
    exact newmanNode_zero n hn
  have hnum1 : thieleNumPoly (finExtend (newmanNode n)) a 1 = Polynomial.X := by
    rw [thieleNumPoly_one, ha0, ha1, h0x]
    simp only [map_one, map_neg, neg_mul, one_mul, sub_neg_eq_add]
    ring
  have hden1 : thieleDenPoly (finExtend (newmanNode n)) a 1 = -1 := by
    rw [thieleDenPoly_one, ha1, map_neg, map_one]
  refine ⟨hnum1, hden1, fun x ↦ ?_⟩
  rw [thieleConvergentEval_def, hnum1, hden1]
  simp only [Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one]
  rw [div_eq_iff (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

open Classical in
/-- **Section 3 breakdown**: For every integer $n \ge 1$, evaluating the
Thiele inverse differences on the $2n + 1$ Newman nodes in left-to-right order encounters
division by zero (`none`):
- for $n = 1$, $\varphi_1[x_0, x_2] = \infty$ because $|x_2| - |x_0| = 1 - 1 = 0$;
- for $n \ge 2$, $\varphi_2[x_0, x_1, x_2] = \infty$ because $x_0, x_1, x_2 \le 0$ lie on $y = -x$,
  giving $\varphi_1[x_0, x_2] = -1 = \varphi_1[x_0, x_1]$. -/
theorem newman_left_to_right_div_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ (i k : ℕ), i ≤ k ∧ k < 2 * n + 1 ∧
      thieleInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) i k = none := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1, 2, by omega, by omega, ?_⟩
    have h0_eq : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    have h0f : finExtend (newmanVal 1) 0 = 1 := by
      rw [finExtend_lt _ (by omega : 0 < 3)]
      simp only [newmanVal, h0_eq, newmanNode_zero 1 le_rfl, abs_neg, abs_one]
    have h2f : finExtend (newmanVal 1) 2 = 1 := by
      rw [finExtend_lt _ (by omega : 2 < 3)]
      simp only [newmanVal, newmanNode_last 1 le_rfl, abs_one]
    have h0_inv :
        thieleInvDiff (finExtend (newmanNode 1)) (finExtend (newmanVal 1)) 0 0 = some 1 := by
      rw [thieleInvDiff_zero, h0f]
    rw [thieleInvDiff_succ_of_some_some _ _ 0 2 h0_inv (thieleInvDiff_zero _ _ 2), h2f]
    classical
    simp
  · have hn2 : 2 ≤ n := by omega
    refine ⟨2, 2, le_rfl, by omega, ?_⟩
    have hdiag1 := (newman_first_two_invDiff hn).2
    rw [thieleDiagInvDiff_def] at hdiag1
    have h0_eq : (⟨0, by omega⟩ : Fin (2 * n + 1)) = 0 := rfl
    have h0x : finExtend (newmanNode n) 0 = -1 := by
      rw [finExtend_lt _ (by omega : 0 < 2 * n + 1), h0_eq]
      exact newmanNode_zero n hn
    have h0f : finExtend (newmanVal n) 0 = 1 := by
      rw [finExtend_lt _ (by omega : 0 < 2 * n + 1)]
      simp only [newmanVal, h0_eq, newmanNode_zero n hn, abs_neg, abs_one]
    have h2_le : (⟨2, by omega⟩ : Fin (2 * n + 1)).1 ≤ n := by
      change 2 ≤ n
      omega
    have h2f : finExtend (newmanVal n) 2 = -finExtend (newmanNode n) 2 := by
      rw [finExtend_lt _ (by omega : 2 < 2 * n + 1), finExtend_lt _ (by omega : 2 < 2 * n + 1)]
      exact newmanVal_eq_neg_of_le h2_le
    have h2_gt_neg1 : -1 < finExtend (newmanNode n) 2 := by
      rw [finExtend_lt _ (by omega : 2 < 2 * n + 1), ← h0x,
        finExtend_lt _ (by omega : 0 < 2 * n + 1)]
      exact newmanNode_strictMono hn
        (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin (2 * n + 1)) < ⟨2, by omega⟩)
    have h2_ne : finExtend (newmanVal n) 2 ≠ 1 := by
      linarith
    have h0_inv :
        thieleInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) 0 0 = some 1 := by
      rw [thieleInvDiff_zero, h0f]
    have hrow1_2 :
        thieleInvDiff (finExtend (newmanNode n)) (finExtend (newmanVal n)) 1 2 = some (-1) := by
      rw [thieleInvDiff_succ_of_some_some _ _ 0 2 h0_inv (thieleInvDiff_zero _ _ 2)]
      classical
      simp only [h2_ne, ↓reduceIte, Option.some.injEq]
      rw [h2f, h0x]
      have hden_ne : -finExtend (newmanNode n) 2 - 1 ≠ 0 := by
        linarith
      field_simp [hden_ne]
      ring
    rw [thieleInvDiff_succ_of_some_some _ _ 1 2 hdiag1 hrow1_2]
    classical
    simp

open Classical in
/-- For every $n \ge 1$, there exists an adaptive permutation $\sigma$ of the $2n + 1$ Newman
nodes and a step $m \le 2n$ for which all diagonal inverse differences are finite and $C_m$
interpolates $|x_k|$ at every Newman node. -/
theorem newman_adaptive_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ (σ : Equiv.Perm (Fin (2 * n + 1))) (m : ℕ) (a : ℕ → ℝ),
      m ≤ 2 * n ∧
      (∀ i ≤ m,
        thieleDiagInvDiff (finExtend (newmanNode n ∘ σ))
          (finExtend (newmanVal n ∘ σ)) i = some (a i)) ∧
      (∀ k : Fin (2 * n + 1),
        thieleResidual (finExtend (newmanNode n ∘ σ)) a m
          (newmanNode n k) (newmanVal n k) = 0) := by
  obtain ⟨σ, m, a, hm, hdiag, _, _, _, _, hres, _⟩ :=
    exists_adaptive_ordering (z := newmanNode n) (g := newmanVal n) (newmanNode_injective hn)
  exact ⟨σ, m, a, hm, hdiag, hres⟩

open Classical in
/-- For every $n \ge 1$, there exists a greedy adaptive permutation $\sigma$ of the $2n + 1$
Newman nodes (starting at the minimum-norm root node $x_{\sigma(0)} = 0$ with $|x_{\sigma(0)}| = 0$
and choosing maximal-error nodes at each step) and a step $m \le 2n$ for which all diagonal
inverse differences are finite and $C_m$ interpolates $|x_k|$ at every Newman node. -/
theorem newman_greedy_adaptive_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ (σ : Equiv.Perm (Fin (2 * n + 1))) (m : ℕ) (a : ℕ → ℝ),
      m ≤ 2 * n ∧
      newmanNode n (σ 0) = 0 ∧
      newmanVal n (σ 0) = 0 ∧
      (∀ i ≤ m,
        thieleDiagInvDiff (finExtend (newmanNode n ∘ σ))
          (finExtend (newmanVal n ∘ σ)) i = some (a i)) ∧
      (∀ k : Fin (2 * n + 1),
        thieleResidual (finExtend (newmanNode n ∘ σ)) a m
          (newmanNode n k) (newmanVal n k) = 0) := by
  obtain ⟨σ, m, a, hm, hmin, _, hdiag, _, _, _, _, hres, _⟩ :=
    exists_greedy_adaptive_ordering (z := newmanNode n) (g := newmanVal n)
      (newmanNode_injective hn)
  have hval0 : newmanVal n (σ 0) = 0 :=
    min_norm_initial_node_eq_zero_of_exists_zero hmin
      ⟨⟨n, by omega⟩, by simp [newmanVal, newmanNode_mid]⟩
  have hnode0 : newmanNode n (σ 0) = 0 := abs_eq_zero.mp hval0
  exact ⟨σ, m, a, hm, hnode0, hval0, hdiag, hres⟩

end Papers.arxiv_2303_10957
