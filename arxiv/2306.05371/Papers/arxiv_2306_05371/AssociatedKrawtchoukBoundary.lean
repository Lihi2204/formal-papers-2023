module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.AssociatedKrawtchoukGenFun
public import Papers.arxiv_2306_05371.AssociatedKrawtchoukRep

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.Analysis.Analytic.Binomial

/-!
# Boundary Continuity, Truncated `₃F₂(1)`, Taylor Generating Functions, and Benchmarks

This module formalizes under standard Lean axioms the boundary behavior of the associated
Krawtchouk polynomials $\mathscr{K}_n(x; p, N, \gamma)$ at $n = N - \gamma \in \mathbb{N}$
(continuity in $N$, sharp $(M - k)$-truncated ${}_3F_2(1)$ formula, and counterexample to
untruncated cancellation), finite Taylor partial-sum generating functions for associated and
classical Krawtchouk polynomials, and intended-domain degree-$2$ joint satisfiability benchmarks.

## Main declarations

* `Papers.«arxiv-2306.05371».continuousAt_eval_assocKrawtchoukPoly`,
  `Papers.«arxiv-2306.05371».tendsto_eval_assocKrawtchoukPoly_add_natCast`: continuity of
  $N' \mapsto \mathscr{K}_n(x; p, N', \gamma)$ and boundary limit as $N' \to \gamma + M$.
* `Papers.«arxiv-2306.05371».eval_assocKrawtchoukPoly_add_natCast_eq_sum_truncated3F2`,
  `Papers.«arxiv-2306.05371».assocKrawtchoukPoly_boundary_untruncated3F2_counterexample`: sharp
  $(M - k)$-truncated ${}_3F_2(1)$ formula at $N = \gamma + M$ and counterexample to untruncated
  cancellation.
* `Papers.«arxiv-2306.05371».sum_assocKrawtchoukPoly_eq_taylorPartialSum_terminatingAppellF1`,
  `Papers.«arxiv-2306.05371».sum_assocKrawtchoukPoly_eq_taylorPartialSum`,
  `Papers.«arxiv-2306.05371».sum_krawtchoukPoly_eq_taylorPartialSum`,
  `Papers.«arxiv-2306.05371».sum_krawtchoukCoeff_div_eq_taylorPartialSum`: finite Taylor
  partial-sum generating functions for associated and classical Krawtchouk polynomials.
* `Papers.«arxiv-2306.05371».assocMeixnerPoly_birthDeath_benchmark`,
  `Papers.«arxiv-2306.05371».assocKrawtchoukPoly_regime_one_benchmark`,
  `Papers.«arxiv-2306.05371».assocKrawtchoukPoly_regime_two_benchmark`,
  `Papers.«arxiv-2306.05371».assocKrawtchoukPoly_regime_three_benchmark`: intended-domain
  degree-$2$ joint satisfiability benchmarks.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Section 5:
* Boundary $n = N - \gamma \in \mathbb{N}$ and `\eqref{AKP_4F3_3}` (lines 580–590): continuity in
  $N$ and $(M - k)$-truncated ${}_3F_2(1)$ formula.
* `\eqref{gen_AKP_2}` and classical Krawtchouk specialization (lines 592–609, where line 602 writes
  `${}_3F_2` with parameters `1, -x` and `-N` for Gauss's `${}_2F_1` citing Koekoek–Swarttouw
  `(1.10.13)`): Taylor partial-sum generating functions.

## Formalization notes

* **Boundary formula `\eqref{AKP_4F3_3}` (lines 580–590, `arXiv:2306.05371v1`)**: At
  $n = N - \gamma = M \in \mathbb{N}$, cancelling $(k - M)_j$ against $(\gamma - N + k)_j =
  (k - M)_j$ in `\eqref{AKP_4F3_2}` is valid for $0 \le j \le M - k$, whereas both vanish for
  $j > M - k$ while $(-M - 1)_j \ne 0$ up to $j = M + 1$. At $p = 1/2$, $N = 2$, $\gamma = 1$,
  $M = 1$, and $x = 0$, $\mathscr{K}_1(0; 1/2, 2, 1) = 2$ whereas the untruncated ${}_3F_2(1)$
  formula evaluates to $1$ (`assocKrawtchoukPoly_boundary_untruncated3F2_counterexample`).
-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset Polynomial
open scoped Nat Topology

private lemma ascPochhammer_neg_natCast_ne_zero {K : Type*} [Field K] [CharZero K] {k M : ℕ}
    (hkM : k ≤ M) : (ascPochhammer K k).eval (-(M : K)) ≠ 0 := by
  rw [ascPochhammer_neg_natCast_eq hkM]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr M.factorial_ne_zero))
    (Nat.cast_ne_zero.mpr (M - k).factorial_ne_zero)

private lemma hasSum_one_sub_rpow_neg_of_abs_lt_one (b : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * r ^ n) ((1 - r) ^ (-b)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := b) hr
  rw [Real.rpow_neg (by linarith [(abs_lt.mp hr).2]), ← one_div]
  refine h.congr_fun fun n ↦ ?_
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
  rw [show (ascPochhammer ℝ n).eval b / (n ! : ℝ) = Ring.multichoose b n by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), ← hmc, mul_comm]]

private lemma ascPochhammer_add_one_div_factorial (l r : ℕ) :
    (ascPochhammer ℝ r).eval ((l : ℝ) + 1) / (r ! : ℝ) = ((r + l).choose l : ℝ) := by
  have h1 := ascPochhammer_add_eq (1 : ℝ) l r
  rw [ascPochhammer_eval_one, ascPochhammer_eval_one, add_comm (1 : ℝ)] at h1
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l r)
  rw [Nat.add_sub_cancel] at hnat
  have hch : ((r + l).choose l : ℝ) * (l ! : ℝ) * (r ! : ℝ) = ((l + r)! : ℝ) := by
    rw [Nat.add_comm l r]; exact_mod_cast hnat
  rw [div_eq_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero)]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
    (by linear_combination h1.symm.trans hch.symm)

private lemma hasSum_choose_add_mul_pow (l : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun r : ℕ ↦ ((r + l).choose l : ℝ) * z ^ r) (((1 - z) ^ (l + 1))⁻¹) := by
  have h := hasSum_one_sub_rpow_neg_of_abs_lt_one ((l : ℝ) + 1) hz
  have hpow : (1 - z) ^ (-((l : ℝ) + 1)) = ((1 - z) ^ (l + 1))⁻¹ := by
    rw [Real.rpow_neg (by linarith [(abs_lt.mp hz).2]),
      show (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [hpow] at h
  exact h.congr_fun fun r ↦ by rw [ascPochhammer_add_one_div_factorial]

private noncomputable def akpRowTerm (p N γ x : ℝ) (l n : ℕ) : ℝ :=
  if l ≤ n then
    ((ascPochhammer ℝ l).eval (-x) * (-p⁻¹) ^ l / (ascPochhammer ℝ l).eval (γ - N)) *
      ∑ m ∈ range (n - l + 1),
        ((n - m).choose l : ℝ) *
          (((ascPochhammer ℝ m).eval (1 + (l : ℝ)) * (ascPochhammer ℝ m).eval γ) /
            ((ascPochhammer ℝ m).eval (γ - N + (l : ℝ)) * (m ! : ℝ)) * ((p - 1) / p) ^ m)
  else 0

private noncomputable def akpGenCoeff (p N γ x : ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ range (n + 1), akpRowTerm p N γ x l n

private lemma tendsto_sum_nhdsGT {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[>] 0) (𝓝 (a i))) :
    Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, f i ε) (𝓝[>] 0) (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (mem_insert_self x s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-! ### 3. Boundary Continuity at `n = N - γ ∈ ℕ`, Repaired `₃F₂(1)` Formula, and Counterexample -/

section BoundaryCase

/-- Continuity of $N' \mapsto \mathscr{K}_n(x; p, N', \gamma)$ at $N_0 \in \mathbb{R}$ whenever
$p \ne 0$ and $N_0 - k - \gamma \ne 0$ for all $k < n$. -/
theorem continuousAt_eval_assocKrawtchoukPoly {p N₀ γ : ℝ} (x : ℝ) {n : ℕ} (hp : p ≠ 0)
    (hN₀ : ∀ k < n, N₀ - (k : ℝ) - γ ≠ 0) :
    ContinuousAt (fun N' : ℝ ↦ (assocKrawtchoukPoly ℝ p N' γ n).eval x) N₀ := by
  simp_rw [assocKrawtchoukPoly_def]
  induction n using Nat.twoStepInduction with
  | zero => exact continuousAt_const
  | one =>
    simp only [threeTermPoly_one, eval_mul, eval_add, eval_C, eval_X]
    exact ((continuousAt_const.add ((continuousAt_const.mul continuousAt_id).add
      continuousAt_const)).mul ((continuousAt_const.mul ((continuousAt_id.sub
        continuousAt_const).sub continuousAt_const)).inv₀
          (mul_ne_zero hp (hN₀ 0 Nat.zero_lt_one))))
  | more m ih0 ih1 =>
    simp only [threeTermPoly_add_two, eval_mul, eval_sub, eval_add, eval_C, eval_X]
    exact ((((continuousAt_const.add ((continuousAt_const.mul continuousAt_id).add
      continuousAt_const)).mul (ih1 fun k hk ↦ hN₀ k (by omega))).sub
        (continuousAt_const.mul (ih0 fun k hk ↦ hN₀ k (by omega)))).mul
      ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).sub
        continuousAt_const)).inv₀ (mul_ne_zero hp (hN₀ (m + 1) (Nat.lt_succ_self (m + 1))))))

/-- Boundary continuity of $N' \mapsto \mathscr{K}_M(x; p, N', \gamma)$ as $N' \to \gamma + M$
($M \in \mathbb{N}$, $p \ne 0$). -/
theorem tendsto_eval_assocKrawtchoukPoly_add_natCast {p γ : ℝ} (x : ℝ) (M : ℕ) (hp : p ≠ 0) :
    Tendsto (fun N' : ℝ ↦ (assocKrawtchoukPoly ℝ p N' γ M).eval x) (𝓝 (γ + (M : ℝ)))
      (𝓝 ((assocKrawtchoukPoly ℝ p (γ + (M : ℝ)) γ M).eval x)) :=
  (continuousAt_eval_assocKrawtchoukPoly x hp fun k hk ↦ by
    linarith [Nat.cast_lt (α := ℝ).mpr hk]).tendsto

/-- Sharp $(M - k)$-truncated ${}_3F_2(1)$ representation of $\mathscr{K}_M(x; p, \gamma + M,
\gamma)$ at the boundary $N = \gamma + M$ ($M \in \mathbb{N}$). -/
theorem eval_assocKrawtchoukPoly_add_natCast_eq_sum_truncated3F2 (K : Type*) [Field K] [CharZero K]
    {p γ : K} (x : K) (M : ℕ) (hp : p ≠ 0) (hγ1 : (ascPochhammer K M).eval (γ + 1) ≠ 0)
    (hx : (ascPochhammer K M).eval (γ - x) ≠ 0) :
    (assocKrawtchoukPoly K p (γ + (M : K)) γ M).eval x =
      ((ascPochhammer K M).eval (γ + 1) / (M ! : K)) *
        ∑ k ∈ range (M + 1), p⁻¹ ^ k *
          ((ascPochhammer K k).eval (γ - x) / (ascPochhammer K k).eval (γ + 1)) *
          ∑ j ∈ range (M - k + 1),
            Hypergeometric.generalizedCoeff ![γ - x + (k : K), -(M : K) - 1, γ]
              ![γ - x, γ + 1 + (k : K)] 1 j := by
  have hsubM : γ - (γ + (M : K)) = -(M : K) := by ring
  have hNM : (ascPochhammer K M).eval (γ - (γ + (M : K))) ≠ 0 :=
    hsubM ▸ ascPochhammer_neg_natCast_ne_zero le_rfl
  rw [eval_assocKrawtchoukPoly_eq_sum_terminating4F3One_tilde K x hp hNM hγ1 hx]
  congr 1; refine sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hMk_ne := ascPochhammer_neg_natCast_ne_zero (K := K) hkM
  have hγ1_k := Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkM hγ1
  rw [hsubM, show p⁻¹ ^ k *
        ((ascPochhammer K k).eval (-(M : K)) * (ascPochhammer K k).eval (γ - x)) /
        ((ascPochhammer K k).eval (γ + 1) * (ascPochhammer K k).eval (-(M : K))) =
      p⁻¹ ^ k * ((ascPochhammer K k).eval (γ - x) / (ascPochhammer K k).eval (γ + 1)) by
        field_simp [hMk_ne, hγ1_k]]
  congr 1
  rw [Hypergeometric.terminating4F3One_def, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ M - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have harg_mk : -(M : K) + (k : K) = -((M - k : ℕ) : K) := by rw [Nat.cast_sub hkM]; ring
  have hmkj_ne := ascPochhammer_neg_natCast_ne_zero (K := K) hj_le
  have hxj_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_le (m := j) (by omega) hx
  have hγ1_kj : (ascPochhammer K j).eval (γ + 1 + (k : K)) ≠ 0 :=
    right_ne_zero_of_mul (ascPochhammer_add_eq (γ + 1) k j ▸
      Hypergeometric.ascPochhammer_eval_ne_zero_of_le (m := k + j) (by omega) hγ1)
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, harg_mk]
  field_simp [hmkj_ne, hxj_ne, hγ1_kj, (Nat.cast_ne_zero.mpr j.factorial_ne_zero : (j ! : K) ≠ 0)]

/-- Counterexample showing that replacing the $(M - k)$-truncated inner sum by an untruncated
${}_3F_2(1)$ series at the boundary $n = N - \gamma = M \in \mathbb{N}$ gives a distinct value:
in the finite orthogonality regime $p = 1/2 \in (0, 1)$, $N = 2$, $\gamma = 1 \ge 0$,
$M = N - \gamma = 1$, and $x = 0$, all lower Pochhammer denominators are strictly positive,
$\mathscr{K}_1(0; 1/2, 2, 1) = 2$, and both the terminating-series and infinite-series
untruncated ${}_3F_2(1)$ expressions evaluate to $1 \ne 2$. -/
theorem assocKrawtchoukPoly_boundary_untruncated3F2_counterexample :
    0 < ((1 / 2 : ℝ) * (2 - ((1 - 1 : ℕ) : ℝ) - 1)) * (-1) * (-1) *
      ((((1 : ℕ) : ℝ) + 1) * (1 - 1 / 2)) ∧
    (∀ k j : ℕ, (ascPochhammer ℝ j).eval (1 - (0 : ℝ)) ≠ 0 ∧
      (ascPochhammer ℝ j).eval (1 + 1 + (k : ℝ)) ≠ 0) ∧
    (assocKrawtchoukPoly ℝ (1 / 2) 2 1 1).eval 0 = 2 ∧
    ((ascPochhammer ℝ 1).eval ((1 : ℝ) + 1) / (1 ! : ℝ)) *
      (∑ k ∈ range (1 + 1), (1 / 2 : ℝ)⁻¹ ^ k *
        ((ascPochhammer ℝ k).eval (1 - (0 : ℝ)) / (ascPochhammer ℝ k).eval ((1 : ℝ) + 1)) *
        Hypergeometric.terminatingGeneralized 2
          ![1 - (0 : ℝ) + (k : ℝ), 1 - (2 : ℝ) - 1, (1 : ℝ)]
          ![1 - (0 : ℝ), 1 + 1 + (k : ℝ)] 1) = 1 ∧
    ((ascPochhammer ℝ 1).eval ((1 : ℝ) + 1) / (1 ! : ℝ)) *
      (∑ k ∈ range (1 + 1), (1 / 2 : ℝ)⁻¹ ^ k *
        ((ascPochhammer ℝ k).eval (1 - (0 : ℝ)) / (ascPochhammer ℝ k).eval ((1 : ℝ) + 1)) *
        Hypergeometric.generalized
          ![1 - (0 : ℝ) + (k : ℝ), 1 - (2 : ℝ) - 1, (1 : ℝ)]
          ![1 - (0 : ℝ), 1 + 1 + (k : ℝ)] 1) = 1 := by
  have hfav := assocKrawtchouk_favardTerm_pos_of_mem_Ioo (p := 1 / 2) (N := 2) (γ := 1) (m := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have heval : (assocKrawtchoukPoly ℝ (1 / 2) 2 1 1).eval 0 = 2 := by
    have hrec := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (1 / 2 : ℝ)) (N := (2 : ℝ))
      (γ := (1 : ℝ)) 0 (n := 0) (by norm_num)
    simp only [Nat.cast_zero, sub_zero, zero_add, assocKrawtchoukPoly_zero, eval_one, ↓reduceIte,
      mul_zero] at hrec; linarith
  have hterm : ((ascPochhammer ℝ 1).eval ((1 : ℝ) + 1) / (1 ! : ℝ)) *
      (∑ k ∈ range (1 + 1), (1 / 2 : ℝ)⁻¹ ^ k *
        ((ascPochhammer ℝ k).eval (1 - (0 : ℝ)) / (ascPochhammer ℝ k).eval ((1 : ℝ) + 1)) *
        Hypergeometric.terminatingGeneralized 2
          ![1 - (0 : ℝ) + (k : ℝ), 1 - (2 : ℝ) - 1, (1 : ℝ)]
          ![1 - (0 : ℝ), 1 + 1 + (k : ℝ)] 1) = 1 := by
    simp only [Hypergeometric.terminatingGeneralized_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sum_range_succ, sum_range_zero,
      zero_add, ascPochhammer_zero, ascPochhammer_one, ascPochhammer_succ_eval, eval_one, eval_X]
    norm_num
  have hconv : ∀ k : ℕ,
      Hypergeometric.generalized ![1 - (0 : ℝ) + (k : ℝ), 1 - (2 : ℝ) - 1, (1 : ℝ)]
        ![1 - (0 : ℝ), 1 + 1 + (k : ℝ)] 1 =
      Hypergeometric.terminatingGeneralized 2
        ![1 - (0 : ℝ) + (k : ℝ), 1 - (2 : ℝ) - 1, (1 : ℝ)]
        ![1 - (0 : ℝ), 1 + 1 + (k : ℝ)] 1 := fun k ↦
    (Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := 2) (i₀ := 1)
      (by simp)).symm
  exact ⟨hfav, fun k j ↦ ⟨(ascPochhammer_pos j _ (by norm_num)).ne',
    (ascPochhammer_pos j _ (by positivity)).ne'⟩, heval, hterm, by simp_rw [hconv]; exact hterm⟩

end BoundaryCase

/-! ### 4. Finite Taylor Partial-Sum Generating Functions -/

section TaylorGeneratingFunctions

private lemma akpGenCoeff_add_natCast_eq_eval {p γ : ℝ} (x : ℝ) {M n : ℕ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hnM : n ≤ M) :
    akpGenCoeff p (γ + (M : ℝ)) γ x n =
      (assocKrawtchoukPoly ℝ p (γ + (M : ℝ)) γ n).eval x := by
  have ht2 : Tendsto (fun ε : ℝ ↦ (assocKrawtchoukPoly ℝ p (γ + (M : ℝ) + ε) γ n).eval x)
      (𝓝[>] 0) (𝓝 ((assocKrawtchoukPoly ℝ p (γ + (M : ℝ)) γ n).eval x)) := by
    have hbase : ContinuousAt (fun N' : ℝ ↦ (assocKrawtchoukPoly ℝ p N' γ n).eval x)
        (γ + (M : ℝ)) :=
      continuousAt_eval_assocKrawtchoukPoly x hp0 fun k hk ↦ by
        linarith [Nat.cast_lt (α := ℝ).mpr (lt_of_lt_of_le hk hnM)]
    have hshift : Tendsto (fun ε : ℝ ↦ γ + (M : ℝ) + ε) (𝓝[>] 0) (𝓝 (γ + (M : ℝ))) := by
      simpa [add_zero] using
        ((tendsto_const_nhds (x := γ + (M : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact hbase.tendsto.comp hshift
  have hcont_poch : ∀ r : ℕ, ∀ a : ℝ, ContinuousAt
      (fun ε : ℝ ↦ (ascPochhammer ℝ r).eval (a - ε)) 0 := fun r a ↦ by
    induction r with
    | zero => simp [continuousAt_const]
    | succ r ih =>
      simp_rw [ascPochhammer_succ_eval]
      exact ih.mul ((continuousAt_const.sub continuousAt_id).add continuousAt_const)
  have ht1 : Tendsto (fun ε : ℝ ↦ akpGenCoeff p (γ + (M : ℝ) + ε) γ x n) (𝓝[>] 0)
      (𝓝 (akpGenCoeff p (γ + (M : ℝ)) γ x n)) := by
    dsimp only [akpGenCoeff, akpRowTerm]
    refine tendsto_sum_nhdsGT _ _ _ fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    simp only [ite_eq_left hln]
    have hlM : l ≤ M := hln.trans hnM
    have hMl_ne : (ascPochhammer ℝ l).eval (-(M : ℝ) - 0) ≠ 0 := by
      rw [sub_zero]; exact ascPochhammer_neg_natCast_ne_zero hlM
    have h1 : Tendsto (fun ε : ℝ ↦ (ascPochhammer ℝ l).eval (-x) * (-p⁻¹) ^ l /
        (ascPochhammer ℝ l).eval (γ - (γ + (M : ℝ) + ε))) (𝓝[>] 0)
        (𝓝 ((ascPochhammer ℝ l).eval (-x) * (-p⁻¹) ^ l /
          (ascPochhammer ℝ l).eval (γ - (γ + (M : ℝ))))) := by
      simp_rw [show ∀ ε : ℝ, γ - (γ + (M : ℝ) + ε) = -(M : ℝ) - ε from fun _ ↦ by ring,
        show γ - (γ + (M : ℝ)) = -(M : ℝ) - 0 by ring]
      exact (continuousAt_const.div (hcont_poch l (-(M : ℝ))) hMl_ne).tendsto.mono_left
        nhdsWithin_le_nhds
    refine h1.mul (tendsto_sum_nhdsGT _ _ _ fun m hm ↦ ?_)
    have hmnl : m ≤ n - l := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hMlm_ne : (ascPochhammer ℝ m).eval (-(M : ℝ) + (l : ℝ) - 0) * (m ! : ℝ) ≠ 0 := by
      rw [sub_zero, show -(M : ℝ) + (l : ℝ) = -((M - l : ℕ) : ℝ) by rw [Nat.cast_sub hlM]; ring]
      exact mul_ne_zero (ascPochhammer_neg_natCast_ne_zero (by omega))
        (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
    simp_rw [show ∀ ε : ℝ, γ - (γ + (M : ℝ) + ε) + (l : ℝ) = (-(M : ℝ) + (l : ℝ)) - ε from
      fun _ ↦ by ring,
      show γ - (γ + (M : ℝ)) + (l : ℝ) = (-(M : ℝ) + (l : ℝ)) - 0 by ring]
    exact (continuousAt_const.mul ((continuousAt_const.div
      ((hcont_poch m (-(M : ℝ) + (l : ℝ))).mul continuousAt_const) hMlm_ne).mul
      continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  have heq_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      akpGenCoeff p (γ + (M : ℝ) + ε) γ x n =
        (assocKrawtchoukPoly ℝ p (γ + (M : ℝ) + ε) γ n).eval x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0, hε1⟩
    rw [eval_assocKrawtchoukPoly_eq_doubleSum_binomial x n hp0 hp1 fun k h0 ↦ ?_]
    · dsimp only [akpGenCoeff, akpRowTerm]
      exact sum_congr rfl fun l hl ↦ by rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hl))]
    · rcases le_or_gt k M with hle | hgt
      · have : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hle
        linarith
      · have : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
        linarith
  exact tendsto_nhds_unique (ht1.congr' heq_pos) ht2

/-- Degree-$M$ Taylor partial-sum generating function for the associated Krawtchouk polynomials
at $N = \gamma + M$ ($M \in \mathbb{N}$) expressed via `terminatingAppellF1 M`. -/
theorem sum_assocKrawtchoukPoly_eq_taylorPartialSum_terminatingAppellF1 (M : ℕ) {p γ : ℝ}
    (x t : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∑ n ∈ range (M + 1), t ^ n * (assocKrawtchoukPoly ℝ p (γ + (M : ℝ)) γ n).eval x =
      taylorPartialSum M (fun z : ℝ ↦ (1 - z)⁻¹ *
        terminatingAppellF1 M 1 γ (-x) (-(M : ℝ))
          (z * (p - 1) / p) (z / (p * (z - 1)))) t := by
  let coeffML : ℕ → ℕ → ℝ := fun m l ↦
    ((ascPochhammer ℝ (m + l)).eval 1 * (ascPochhammer ℝ m).eval γ *
        (ascPochhammer ℝ l).eval (-x)) /
      ((ascPochhammer ℝ (m + l)).eval (-(M : ℝ)) * (m ! : ℝ) * (l ! : ℝ)) *
      ((p - 1) / p) ^ m * (-p⁻¹) ^ l
  let C : ℕ → ℝ := fun n ↦
    ∑ m ∈ range (M + 1), ∑ l ∈ range (M - m + 1),
      if m + l ≤ n then coeffML m l * ((n - m).choose l : ℝ) else 0
  have hf_hasSum : ∀ z : ℝ, |z| < 1 → HasSum (fun n : ℕ ↦ C n * z ^ n)
      ((1 - z)⁻¹ * terminatingAppellF1 M 1 γ (-x) (-(M : ℝ))
        (z * (p - 1) / p) (z / (p * (z - 1)))) := by
    intro z hz
    have h1z_ne : 1 - z ≠ 0 := by linarith [(abs_lt.mp hz).2]
    have hz1_ne : z - 1 ≠ 0 := by linarith [(abs_lt.mp hz).2]
    have hterm_ml : ∀ m ∈ range (M + 1), ∀ l ∈ range (M - m + 1),
        HasSum (fun n : ℕ ↦
          (if m + l ≤ n then coeffML m l * ((n - m).choose l : ℝ) else 0) * z ^ n)
          ((1 - z)⁻¹ * appellF1Coeff 1 γ (-x) (-(M : ℝ))
            (z * (p - 1) / p) (z / (p * (z - 1))) m l) := by
      intro m _ l _
      rw [← hasSum_nat_add_iff' (m + l),
        sum_eq_zero fun n hn ↦ by simp [not_le.mpr (mem_range.mp hn)], sub_zero]
      have hbin := (hasSum_choose_add_mul_pow l hz).mul_left (coeffML m l * z ^ (m + l))
      have hrhs_ml : coeffML m l * z ^ (m + l) * ((1 - z) ^ (l + 1))⁻¹ =
          (1 - z)⁻¹ * appellF1Coeff 1 γ (-x) (-(M : ℝ))
            (z * (p - 1) / p) (z / (p * (z - 1))) m l := by
        dsimp only [coeffML]
        rw [appellF1Coeff_def, pow_succ' (1 - z) l, mul_inv, pow_add z m l,
          show (z * (p - 1) / p) ^ m = ((p - 1) / p) ^ m * z ^ m by
            rw [← mul_pow]; congr 1; ring,
          show (z / (p * (z - 1))) ^ l = (-p⁻¹) ^ l * z ^ l * ((1 - z) ^ l)⁻¹ by
            rw [← inv_pow, ← mul_pow, ← mul_pow]; congr 1
            field_simp [hp0, h1z_ne, hz1_ne]; ring]
        ring
      rw [← hrhs_ml]
      exact hbin.congr_fun fun r ↦ by
        rw [ite_eq_left (Nat.le_add_left (m + l) r), show r + (m + l) - m = r + l by omega,
          pow_add z r (m + l)]; ring
    have hsum_2 := hasSum_sum (s := range (M + 1)) fun m hm ↦
      hasSum_sum (s := range (M - m + 1)) fun l hl ↦ hterm_ml m hm l hl
    rw [terminatingAppellF1_def, mul_sum]; simp_rw [mul_sum]
    exact hsum_2.congr_fun fun n ↦ by
      dsimp only [C]; rw [sum_mul]; exact sum_congr rfl fun m _ ↦ sum_mul _ _ _
  rw [taylorPartialSum_of_hasSum_nhds_zero M zero_lt_one hf_hasSum t]
  refine sum_congr rfl fun n hn ↦ ?_
  have hnM : n ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hn)
  rw [mul_comm (t ^ n), ← akpGenCoeff_add_natCast_eq_eval x hp0 hp1 hnM]
  congr 1; dsimp only [akpGenCoeff, akpRowTerm, C, coeffML]
  let T : ℕ → ℕ → ℝ := fun m l ↦ if m + l ≤ n then
    ((ascPochhammer ℝ (m + l)).eval 1 * (ascPochhammer ℝ m).eval γ *
        (ascPochhammer ℝ l).eval (-x)) /
      ((ascPochhammer ℝ (m + l)).eval (-(M : ℝ)) * (m ! : ℝ) * (l ! : ℝ)) *
      ((p - 1) / p) ^ m * (-p⁻¹) ^ l * ((n - m).choose l : ℝ) else 0
  have hrhs_swap : (∑ m ∈ range (M + 1), ∑ l ∈ range (M - m + 1), T m l) =
      ∑ l ∈ range (n + 1), ∑ m ∈ range (n - l + 1), T m l := by
    have hnot_n : ∀ {a b : ℕ}, n < a + b → T a b = 0 := fun h ↦ by simp [T, not_le.mpr h]
    have h1 : (∑ m ∈ range (M + 1), ∑ l ∈ range (M - m + 1), T m l) =
        ∑ m ∈ range (n + 1), ∑ l ∈ range (n + 1), T m l :=
      (sum_congr rfl fun m _ ↦ sum_subset (range_mono (by omega)) fun l _ hnot ↦
        hnot_n (by rw [mem_range, not_lt] at hnot; omega)).trans
      ((sum_subset (range_mono (Nat.succ_le_succ hnM)) fun m _ hnot ↦
        sum_eq_zero fun l _ ↦ hnot_n (by rw [mem_range, not_lt] at hnot; omega)).symm.trans
        (sum_congr rfl fun m _ ↦ (sum_subset (range_mono (Nat.succ_le_succ hnM)) fun l _ hnot ↦
          hnot_n (by rw [mem_range, not_lt] at hnot; omega)).symm))
    rw [h1, sum_comm]
    exact sum_congr rfl fun l hl ↦ (sum_subset
      (range_mono (by have := mem_range.mp hl; omega : n - l + 1 ≤ n + 1)) fun m _ hnot ↦
        hnot_n (by rw [mem_range, not_lt] at hnot; omega)).symm
  change _ = ∑ m ∈ range (M + 1), ∑ l ∈ range (M - m + 1), T m l
  rw [hrhs_swap]
  refine sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [ite_eq_left hln, show γ - (γ + (M : ℝ)) = -(M : ℝ) by ring, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmnl : m ≤ n - l := Nat.lt_succ_iff.mp (mem_range.mp hm)
  dsimp only [T]; rw [ite_eq_left (by omega)]
  have hM_ml := ascPochhammer_neg_natCast_ne_zero (K := ℝ) (k := m + l) (by omega : m + l ≤ M)
  rw [ascPochhammer_add_eq_comm (-(M : ℝ)) m l] at hM_ml
  rw [ascPochhammer_add_eq_comm 1 m l, ascPochhammer_add_eq_comm (-(M : ℝ)) m l,
    ascPochhammer_eval_one]
  field_simp [left_ne_zero_of_mul hM_ml, right_ne_zero_of_mul hM_ml,
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m ! : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr l.factorial_ne_zero : (l ! : ℝ) ≠ 0)]

/-- Degree-$M$ Taylor partial-sum generating function for the associated Krawtchouk polynomials
at $N = \gamma + M$ ($M \in \mathbb{N}$) expressed via `appellF1`. -/
theorem sum_assocKrawtchoukPoly_eq_taylorPartialSum (M : ℕ) {p γ : ℝ} (x t : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∑ n ∈ range (M + 1), t ^ n * (assocKrawtchoukPoly ℝ p (γ + (M : ℝ)) γ n).eval x =
      taylorPartialSum M (fun z : ℝ ↦ (1 - z)⁻¹ *
        appellF1 1 γ (-x) (-(M : ℝ)) (z * (p - 1) / p) (z / (p * (z - 1)))) t := by
  rw [sum_assocKrawtchoukPoly_eq_taylorPartialSum_terminatingAppellF1 M x t hp0 hp1]
  exact taylorPartialSum_congr_nhds M (Eventually.of_forall fun z ↦ by
    rw [appellF1_neg_natCast_eq_terminatingAppellF1]) t

/-- Degree-$N$ Taylor partial-sum generating function for the classical Krawtchouk polynomials
$K_n(x; p, N)$ ($N \in \mathbb{N}$). -/
theorem sum_krawtchoukPoly_eq_taylorPartialSum (N : ℕ) {p : ℝ} (x t : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∑ n ∈ range (N + 1), t ^ n * (krawtchoukPoly ℝ p (N : ℝ) n).eval x =
      taylorPartialSum N (fun z : ℝ ↦ (1 - z)⁻¹ *
        ordinaryHypergeometric 1 (-x) (-(N : ℝ)) (z / (p * (z - 1)))) t := by
  simpa only [zero_add, ← krawtchoukPoly_def, appellF1_zero_beta1] using
    sum_assocKrawtchoukPoly_eq_taylorPartialSum N (p := p) (γ := 0) x t hp0 hp1

/-- Bridge connecting the discrete Krawtchouk Taylor partial-sum generating function at integer
nodes $0 \le j \le N$ directly to `Krawtchouk.coeff`. -/
theorem sum_krawtchoukCoeff_div_eq_taylorPartialSum {j N : ℕ} {p : ℝ} (t : ℝ)
    (hj : j ≤ N) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∑ n ∈ range (N + 1),
        t ^ n * (Krawtchouk.coeff (1 : ℝ) (1 - p) p n j N / ((N.choose n : ℝ) * p ^ n)) =
      taylorPartialSum N (fun z : ℝ ↦ (1 - z)⁻¹ *
        ordinaryHypergeometric 1 (-(j : ℝ)) (-(N : ℝ)) (z / (p * (z - 1)))) t := by
  rw [← sum_krawtchoukPoly_eq_taylorPartialSum N (j : ℝ) t hp0 hp1]
  refine sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have hch_ne : (N.choose n : ℝ) * p ^ n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne') (pow_ne_zero n hp0)
  rw [← mul_eval_krawtchoukPoly_eq_krawtchoukCoeff ℝ hp0 hj hnN, mul_div_cancel_left₀ _ hch_ne]

end TaylorGeneratingFunctions

/-! ### 5. Non-Degenerate Intended-Domain Joint Satisfiability & Benchmark Witnesses -/

section Benchmarks

/-- Non-degenerate joint benchmark for the associated Meixner polynomials in the linear
birth–death process regime ($\beta = 2$, $c = 1/2 \in (0, 1)$, $\gamma = 1/2$, $n = 2$, $x = 1$):
verifies global Favard positivity, exact degree $2$, explicit evaluation $\mathscr{M}_2(1; 2, 1/2,
1/2) = 25/4$, and simultaneous validity of the terminating ${}_4F_3(1)$ representation. -/
theorem assocMeixnerPoly_birthDeath_benchmark :
    SatisfiesFavardPositivity (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ) - 1)
      (fun m ↦ ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2 + 2 - 1)) ∧
    (assocMeixnerPoly ℝ 2 (1 / 2) (1 / 2) 2).natDegree = 2 ∧
    (assocMeixnerPoly ℝ 2 (1 / 2) (1 / 2) 2).eval 1 = 25 / 4 ∧
    (assocMeixnerPoly ℝ 2 (1 / 2) (1 / 2) 2).eval 1 =
      (1 / 2 : ℝ)⁻¹ ^ 2 *
        ((ascPochhammer ℝ 2).eval (1 / 2 + 1) * (ascPochhammer ℝ 2).eval (1 / 2 + 2) / (2 ! : ℝ)) *
        ∑ k ∈ range (2 + 1), (1 - (1 / 2 : ℝ)) ^ k *
          ((ascPochhammer ℝ k).eval (-(2 : ℝ)) * (ascPochhammer ℝ k).eval (1 / 2 + 2 + 1)) /
          ((ascPochhammer ℝ k).eval (1 / 2 + 1) * (ascPochhammer ℝ k).eval (1 / 2 + 2)) *
          Hypergeometric.terminating4F3One (2 - k) (1 / 2 + 2 + 1 + (k : ℝ)) (1 / 2 + 2 - 1)
            (1 / 2) (1 / 2 + 2 + 1) (1 / 2 + 2 + (k : ℝ)) (1 / 2 + 1 + (k : ℝ)) := by
  have h1 := mul_eval_assocMeixnerPoly_succ ℝ 2 (c := (1 / 2 : ℝ)) (1 / 2) 1 0 (by norm_num)
  have h2 := mul_eval_assocMeixnerPoly_succ ℝ 2 (c := (1 / 2 : ℝ)) (1 / 2) 1 1 (by norm_num)
  simp only [Nat.cast_zero, zero_add, assocMeixnerPoly_zero, eval_one, ↓reduceIte, mul_zero,
    Nat.cast_one, one_ne_zero, Nat.sub_self, show 1 + 1 = 2 from rfl] at h1 h2
  exact ⟨(satisfiesFavardPositivity_assocMeixner_iff (by norm_num)).mpr
      ⟨by norm_num, by norm_num, by norm_num⟩,
    natDegree_assocMeixnerPoly ℝ 2 (1 / 2) 2 (by norm_num) (by norm_num), by linarith,
    eval_assocMeixnerPoly_real_eq_sum_terminating4F3One (by norm_num) (by norm_num) (by norm_num)
      fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]⟩

/-- Non-degenerate joint benchmark for the negative-$p$ associated Krawtchouk regime
($p = -1 < 0$, $N = -2$, $\gamma = 1/2$, $n = 2$, $x = 1$, $t = 1/4$): verifies global Favard
positivity, exact degree $2$, explicit degree-$2$ polynomial value, and the Appell $F_1$
generating-function identity. -/
theorem assocKrawtchoukPoly_regime_one_benchmark :
    SatisfiesFavardPositivity (fun m ↦ (-1 : ℝ) * ((-2 : ℝ) - (m : ℝ) - 1 / 2)) (fun _ ↦ -1)
      (fun m ↦ ((m : ℝ) + 1 / 2) * (1 - (-1))) ∧
    (assocKrawtchoukPoly ℝ (-1) (-2) (1 / 2) 2).natDegree = 2 ∧
    (assocKrawtchoukPoly ℝ (-1) (-2) (1 / 2) 2).eval 1 = 5 / 7 ∧
    HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * (assocKrawtchoukPoly ℝ (-1) (-2) (1 / 2) n).eval 1)
      ((1 - (1 / 4 : ℝ))⁻¹ * appellF1 1 (1 / 2) (-1) (1 / 2 - (-2))
        ((1 / 4 : ℝ) * (-1 - 1) / (-1)) ((1 / 4 : ℝ) / ((-1) * (1 / 4 - 1)))) := by
  have h1 := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (-1 : ℝ)) (N := (-2 : ℝ))
    (γ := (1 / 2 : ℝ)) 1 (n := 0) (by norm_num)
  have h2 := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (-1 : ℝ)) (N := (-2 : ℝ))
    (γ := (1 / 2 : ℝ)) 1 (n := 1) (by norm_num)
  simp only [Nat.cast_zero, sub_zero, zero_add, assocKrawtchoukPoly_zero, eval_one, ↓reduceIte,
    mul_zero, Nat.cast_one, one_ne_zero, Nat.sub_self, show 1 + 1 = 2 from rfl] at h1 h2
  have hval : (assocKrawtchoukPoly ℝ (-1) (-2) (1 / 2) 2).eval 1 = 5 / 7 := by
    norm_num at h1 h2 ⊢; linarith
  have hgf := hasSum_assocKrawtchoukPoly_genFun_natCast (p := -1) (N := -2) (γ := 1 / 2)
    (t := 1 / 4) 1 (by norm_num) (by norm_num) (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [Nat.cast_one] using And.intro
    (satisfiesFavardPositivity_assocKrawtchouk_of_neg (by norm_num) (by norm_num) (by norm_num))
    (And.intro (natDegree_assocKrawtchoukPoly ℝ (by norm_num)
      fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (And.intro hval hgf))

/-- Non-degenerate joint benchmark for the finite associated Krawtchouk regime
($p = 1/2 \in (0, 1)$, $N = 5/2$, $\gamma = 1/2$, $M = N - \gamma = 2$, $n = 2$, $x = 1$,
$t = 1/3$): verifies finite-range Favard positivity up to degree $2$, exact degree $2$, explicit
value $\mathscr{K}_2(1; 1/2, 5/2, 1/2) = -11/8$, and the degree-$2$ Taylor partial-sum generating
function. -/
theorem assocKrawtchoukPoly_regime_two_benchmark :
    (∀ m ∈ ({1, 2} : Finset ℕ),
      0 < ((1 / 2 : ℝ) * (5 / 2 - ((m - 1 : ℕ) : ℝ) - 1 / 2)) * (-1) * (-1) *
        (((m : ℝ) + 1 / 2) * (1 - 1 / 2))) ∧
    (assocKrawtchoukPoly ℝ (1 / 2) (5 / 2) (1 / 2) 2).natDegree = 2 ∧
    (assocKrawtchoukPoly ℝ (1 / 2) (5 / 2) (1 / 2) 2).eval 1 = -11 / 8 ∧
    ∑ n ∈ range (2 + 1), (1 / 3 : ℝ) ^ n *
        (assocKrawtchoukPoly ℝ (1 / 2) (5 / 2) (1 / 2) n).eval 1 =
      taylorPartialSum 2 (fun z : ℝ ↦ (1 - z)⁻¹ *
        appellF1 1 (1 / 2) (-1) (-2)
          (z * (1 / 2 - 1) / (1 / 2)) (z / ((1 / 2) * (z - 1)))) (1 / 3) := by
  have hfav : ∀ m ∈ ({1, 2} : Finset ℕ),
      0 < ((1 / 2 : ℝ) * (5 / 2 - ((m - 1 : ℕ) : ℝ) - 1 / 2)) * (-1) * (-1) *
        (((m : ℝ) + 1 / 2) * (1 - 1 / 2)) := fun m hm ↦ by
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl <;>
      exact assocKrawtchouk_favardTerm_pos_of_mem_Ioo (by norm_num) (by norm_num) (by norm_num)
        (by omega) (by norm_num)
  have h1 := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (1 / 2 : ℝ)) (N := (5 / 2 : ℝ))
    (γ := (1 / 2 : ℝ)) 1 (n := 0) (by norm_num)
  have h2 := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (1 / 2 : ℝ)) (N := (5 / 2 : ℝ))
    (γ := (1 / 2 : ℝ)) 1 (n := 1) (by norm_num)
  simp only [Nat.cast_zero, sub_zero, zero_add, assocKrawtchoukPoly_zero, eval_one, ↓reduceIte,
    mul_zero, Nat.cast_one, one_ne_zero, Nat.sub_self, show 1 + 1 = 2 from rfl] at h1 h2
  have hval : (assocKrawtchoukPoly ℝ (1 / 2) (5 / 2) (1 / 2) 2).eval 1 = -11 / 8 := by
    norm_num at h1 h2 ⊢; linarith
  have htay := sum_assocKrawtchoukPoly_eq_taylorPartialSum 2 (p := 1 / 2) (γ := 1 / 2) 1 (1 / 3)
    (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) + ((2 : ℕ) : ℝ) = 5 / 2 by norm_num,
    show -((2 : ℕ) : ℝ) = (-2 : ℝ) by norm_num] at htay
  exact ⟨hfav, natDegree_assocKrawtchoukPoly ℝ (by norm_num) fun k hk ↦ by
      have : (k : ℝ) < 2 := by exact_mod_cast hk
      linarith,
    hval, htay⟩

/-- Non-degenerate joint benchmark for the $p > 1$ associated Krawtchouk regime
($p = 2 > 1$, $N = -1$, $\gamma = 1/2$, $n = 2$, $x = 1$, $t = 1/3$): verifies global Favard
positivity, exact degree $2$, explicit degree-$2$ polynomial value, and the Appell $F_1$
generating-function identity. -/
theorem assocKrawtchoukPoly_regime_three_benchmark :
    SatisfiesFavardPositivity (fun m ↦ (2 : ℝ) * ((-1 : ℝ) - (m : ℝ) - 1 / 2)) (fun _ ↦ -1)
      (fun m ↦ ((m : ℝ) + 1 / 2) * (1 - 2)) ∧
    (assocKrawtchoukPoly ℝ 2 (-1) (1 / 2) 2).natDegree = 2 ∧
    (assocKrawtchoukPoly ℝ 2 (-1) (1 / 2) 2).eval 1 = 39 / 20 ∧
    HasSum (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * (assocKrawtchoukPoly ℝ 2 (-1) (1 / 2) n).eval 1)
      ((1 - (1 / 3 : ℝ))⁻¹ * appellF1 1 (1 / 2) (-1) (1 / 2 - (-1))
        ((1 / 3 : ℝ) * (2 - 1) / 2) ((1 / 3 : ℝ) / (2 * (1 / 3 - 1)))) := by
  have h1 := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (2 : ℝ)) (N := (-1 : ℝ))
    (γ := (1 / 2 : ℝ)) 1 (n := 0) (by norm_num)
  have h2 := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (2 : ℝ)) (N := (-1 : ℝ))
    (γ := (1 / 2 : ℝ)) 1 (n := 1) (by norm_num)
  simp only [Nat.cast_zero, sub_zero, zero_add, assocKrawtchoukPoly_zero, eval_one, ↓reduceIte,
    mul_zero, Nat.cast_one, one_ne_zero, Nat.sub_self, show 1 + 1 = 2 from rfl] at h1 h2
  have hval : (assocKrawtchoukPoly ℝ 2 (-1) (1 / 2) 2).eval 1 = 39 / 20 := by
    norm_num at h1 h2 ⊢; linarith
  have hgf := hasSum_assocKrawtchoukPoly_genFun_natCast (p := 2) (N := -1) (γ := 1 / 2)
    (t := 1 / 3) 1 (by norm_num) (by norm_num) (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [Nat.cast_one] using And.intro
    (satisfiesFavardPositivity_assocKrawtchouk_of_one_lt (by norm_num) (by norm_num) (by norm_num))
    (And.intro (natDegree_assocKrawtchoukPoly ℝ (by norm_num)
      fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (And.intro hval hgf))

end Benchmarks

end Papers.arxiv_2306_05371
