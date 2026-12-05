module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Carrier, Valérian Hatey, Jean-Pierre
   Tillich, "Projective Space Stern Decoding and Application to SDitH", arXiv:2312.02607 (v1),
   https://arxiv.org/abs/2312.02607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_02607.Defs

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Gaussian Elimination, Absorbing Markov Chain, and Complexity of Projective Stern Decoding

This module formalizes Sections 5.2 and 5.3 (Theorem 5.4) of `arXiv:2312.02607v1`:

1. **Inner loop partition probability (`projInnerPartProb`, `projInnerTrials`,
   `projInnerSuccessProb`)**: hypergeometric probability `q_{\mathrm{in}}` of splitting a
   weight-`2p` restriction onto `(I_1, I_2)` and avoiding the `\ell`-coordinate window `J_\ell`,
   proved to lie in `(0, 1]` via Vandermonde's identity, together with the geometric trial bound
   `p_{\mathrm{in}} ≥ 1 - e^{-1}` at `N_{\mathrm{in}}^{\mathrm{tmp}} = 1 / q_{\mathrm{in}}`.
2. **Gaussian elimination cost (`projGaussCost`)**: exact arithmetic operation count
   `T_{\mathrm{Gauss}} = c(n - k - 1)(2k + c + 3)` for updating `c` pivot columns, proved equal to
   `2 \sum_{i = 1}^c (n - k - 1)(k + 1 + i)`.
3. **Absorbing `(t + 2)`-state Markov chain (`ChainState`, `initialChainDist`,
   `markovTransition`, `transientSubmatrix`, `fundamentalMatrix`, `expectedOuterTemp`)**: the
   Canteaut–Chabaud / BLP pivot-reuse chain on `\{\mathrm{Done}, 0, \dots, t\}`, nonnegativity and
   normalization of the initial hypergeometric distribution, and the fundamental matrix
   `F = (I_{t+1} - \Pi')^{-1}`.
4. **Expected projective solutions & complexity (`expectedProjSolutions`, `projSternComplexity`)**:
   projective solution count `N_{\mathrm{sol}} = 1 + (\binom{n}{t}(q - 1)^{t-1} - 1)/q^{n-k-1}` and
   the total projective Stern complexity `T_{\mathrm{Stern-proj}}` with exact algebraic step
   identities (`projListsCost_eq_step_sum`, `projSternComplexity_eq_step_sum`).

## Main declarations

* `Papers.«arxiv-2312.02607».projInnerPartProb`, `Papers.«arxiv-2312.02607».projInnerTrials`,
  `Papers.«arxiv-2312.02607».projInnerSuccessProb`,
  `Papers.«arxiv-2312.02607».projInnerPartProb_le_one`,
  `Papers.«arxiv-2312.02607».projInnerSuccessProb_bounds`.
* `Papers.«arxiv-2312.02607».projGaussCost`, `Papers.«arxiv-2312.02607».projGaussCost_eq_sum`.
* `Papers.«arxiv-2312.02607».ChainState`, `Papers.«arxiv-2312.02607».initialChainDist`,
  `Papers.«arxiv-2312.02607».sum_initialChainDist_eq_one`,
  `Papers.«arxiv-2312.02607».markovTransition`, `Papers.«arxiv-2312.02607».transientSubmatrix`,
  `Papers.«arxiv-2312.02607».fundamentalMatrix`, `Papers.«arxiv-2312.02607».expectedOuterTemp`.
* `Papers.«arxiv-2312.02607».expectedProjSolutions`, `Papers.«arxiv-2312.02607».projListSize1`,
  `Papers.«arxiv-2312.02607».projListSize2`, `Papers.«arxiv-2312.02607».projListsCost`,
  `Papers.«arxiv-2312.02607».projListsCost_eq_step_sum`,
  `Papers.«arxiv-2312.02607».projCollisions`, `Papers.«arxiv-2312.02607».projCheckCost`,
  `Papers.«arxiv-2312.02607».projOuterIters`, `Papers.«arxiv-2312.02607».projInnerIters`,
  `Papers.«arxiv-2312.02607».projSternComplexity`,
  `Papers.«arxiv-2312.02607».projSternComplexity_eq_step_sum`.

## Source correspondence

* `arXiv.tex` (`arXiv:2312.02607v1`):
  * Section 5.2, Eqs. (5.12)–(5.29): `projInnerPartProb`, `projInnerTrials`,
    `projInnerSuccessProb`, `projGaussCost`, `initialChainDist`, `markovTransition`,
    `transientSubmatrix`, `fundamentalMatrix`, `expectedOuterTemp`, `expectedProjSolutions`,
    `projOuterIters`, `projInnerIters`.
  * Section 5.3, Theorem 5.4, Eqs. (5.30)–(5.42): `projListSize1`, `projListSize2`,
    `projListsCost`, `projCollisions`, `projCheckCost`, `projSternComplexity`.

## Formalization notes

See `Papers/arxiv-2312.02607/README.md` (`## Formalization Notes`) regarding the index order
`F[u, v]` vs `F[v, u]` in Eq. (5.25) for the row-stochastic transition matrix `\Pi`.
-/

@[expose] public section

namespace Papers.arxiv_2312_02607

open Finset Matrix
open scoped BigOperators

/-! ### 1. Inner Loop Partition Probability (Eqs. (5.12)–(5.14)) -/

section InnerLoop

/-- Single inner-loop partition probability `q_{\mathrm{in}}` in projective Stern decoding
(Eq. (5.12)). -/
noncomputable def projInnerPartProb (n k t p l : ℕ) : ℝ :=
  ((((k + 1) / 2).choose p * (k + 1 - (k + 1) / 2).choose p *
      (n - k - 1 - l).choose (t - 2 * p) : ℕ) : ℝ) /
    (((k + 1).choose (2 * p) * (n - k - 1).choose (t - 2 * p) : ℕ) : ℝ)

/-- Definitional expansion of `projInnerPartProb`. -/
theorem projInnerPartProb_def (n k t p l : ℕ) :
    projInnerPartProb n k t p l =
      ((((k + 1) / 2).choose p * (k + 1 - (k + 1) / 2).choose p *
          (n - k - 1 - l).choose (t - 2 * p) : ℕ) : ℝ) /
        (((k + 1).choose (2 * p) * (n - k - 1).choose (t - 2 * p) : ℕ) : ℝ) :=
  rfl

/-- Number of inner-loop iterations `N_{\mathrm{in}}^{\mathrm{tmp}} = 1 / q_{\mathrm{in}}`
(Eq. (5.14)). -/
noncomputable def projInnerTrials (n k t p l : ℕ) : ℝ :=
  1 / projInnerPartProb n k t p l

/-- Definitional expansion of `projInnerTrials`. -/
theorem projInnerTrials_def (n k t p l : ℕ) :
    projInnerTrials n k t p l = 1 / projInnerPartProb n k t p l :=
  rfl

/-- Inner-loop success probability `p_{\mathrm{in}} = 1 - (1 - q_{\mathrm{in}})^{1/q_{\mathrm{in}}}`
(Eqs. (5.13)–(5.14)). -/
noncomputable def projInnerSuccessProb (n k t p l : ℕ) : ℝ :=
  1 - (1 - projInnerPartProb n k t p l) ^ projInnerTrials n k t p l

/-- Definitional expansion of `projInnerSuccessProb`. -/
theorem projInnerSuccessProb_def (n k t p l : ℕ) :
    projInnerSuccessProb n k t p l =
      1 - (1 - projInnerPartProb n k t p l) ^ projInnerTrials n k t p l :=
  rfl

/-- `projInnerPartProb` is always nonnegative. -/
theorem projInnerPartProb_nonneg (n k t p l : ℕ) : 0 ≤ projInnerPartProb n k t p l := by
  rw [projInnerPartProb_def]
  positivity

/-- Under standard parameter bounds `p ≤ (k + 1) / 2`, `p ≤ k + 1 - (k + 1) / 2`, and
`t - 2 * p ≤ n - k - 1 - l`, `projInnerPartProb` is strictly positive. -/
theorem projInnerPartProb_pos {n k t p l : ℕ}
    (hp₁ : p ≤ (k + 1) / 2) (hp₂ : p ≤ k + 1 - (k + 1) / 2)
    (hl : t - 2 * p ≤ n - k - 1 - l) :
    0 < projInnerPartProb n k t p l := by
  rw [projInnerPartProb_def]
  have h1 : 0 < ((k + 1) / 2).choose p := Nat.choose_pos hp₁
  have h2 : 0 < (k + 1 - (k + 1) / 2).choose p := Nat.choose_pos hp₂
  have h3 : 0 < (n - k - 1 - l).choose (t - 2 * p) := Nat.choose_pos hl
  have h4 : 0 < (k + 1).choose (2 * p) := Nat.choose_pos (by omega)
  have h5 : 0 < (n - k - 1).choose (t - 2 * p) := Nat.choose_pos (by omega)
  positivity

/-- `projInnerPartProb` is at most `1`, by Vandermonde's identity on `(k + 1) / 2` and
`k + 1 - (k + 1) / 2` and monotonicity of binomial coefficients in the top argument. -/
theorem projInnerPartProb_le_one (n k t p l : ℕ) : projInnerPartProb n k t p l ≤ 1 := by
  rw [projInnerPartProb_def]
  have hden_nonneg : (0 : ℝ) ≤
      (((k + 1).choose (2 * p) * (n - k - 1).choose (t - 2 * p) : ℕ) : ℝ) := by
    positivity
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    exact_mod_cast Nat.mul_le_mul
      (by
        have hvand := Nat.add_choose_eq ((k + 1) / 2) (k + 1 - (k + 1) / 2) (2 * p)
        have hsplit : (k + 1) / 2 + (k + 1 - (k + 1) / 2) = k + 1 := by omega
        rw [hsplit] at hvand
        rw [hvand]
        have hmem : (p, p) ∈ Finset.antidiagonal (2 * p) := by
          rw [Finset.mem_antidiagonal]
          omega
        exact Finset.single_le_sum
          (f := fun ij : ℕ × ℕ ↦ ((k + 1) / 2).choose ij.1 * (k + 1 - (k + 1) / 2).choose ij.2)
          (fun _ _ ↦ Nat.zero_le _) hmem)
      (Nat.choose_le_choose (t - 2 * p) (Nat.sub_le _ _))

/-- When `0 < q_{\mathrm{in}} ≤ 1`, setting `N_{\mathrm{in}}^{\mathrm{tmp}} = 1 / q_{\mathrm{in}}`
gives `1 - exp(-1) ≤ p_{\mathrm{in}} ≤ 1` (confirming lines 815–819). -/
theorem projInnerSuccessProb_bounds {n k t p l : ℕ}
    (hq_pos : 0 < projInnerPartProb n k t p l) (hq_le : projInnerPartProb n k t p l ≤ 1) :
    1 - Real.exp (-1) ≤ projInnerSuccessProb n k t p l ∧
      projInnerSuccessProb n k t p l ≤ 1 := by
  set q := projInnerPartProb n k t p l
  rw [projInnerSuccessProb_def, projInnerTrials_def]
  change 1 - Real.exp (-1) ≤ 1 - (1 - q) ^ (1 / q) ∧ 1 - (1 - q) ^ (1 / q) ≤ 1
  have hbase_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hupper : 1 - (1 - q) ^ (1 / q) ≤ 1 := by
    linarith [Real.rpow_nonneg hbase_nonneg (1 / q)]
  refine ⟨?_, hupper⟩
  rcases eq_or_lt_of_le hq_le with hq1 | hq_lt1
  · rw [hq1, sub_self, div_one, Real.zero_rpow one_ne_zero, sub_zero]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  · have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hlog : Real.log (1 - q) ≤ -q := by
      have h := Real.log_le_sub_one_of_pos h1q_pos
      linarith
    have hmul : (1 / q) * Real.log (1 - q) ≤ -1 := by
      have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / q)
      have hq_ne : q ≠ 0 := hq_pos.ne'
      calc (1 / q) * Real.log (1 - q) ≤ (1 / q) * (-q) := h
        _ = -1 := by field_simp
    have hrpow : (1 - q) ^ (1 / q) ≤ Real.exp (-1) := by
      rw [Real.rpow_def_of_pos h1q_pos, mul_comm]
      exact Real.exp_le_exp.mpr hmul
    linarith

end InnerLoop

/-! ### 2. Gaussian Elimination Cost (Eqs. (5.15)–(5.16)) -/

section GaussianCost

/-- Arithmetic operation cost `T_{\mathrm{Gauss}} = c(n - k - 1)(2k + c + 3)` for updating
`c` columns in Gaussian elimination (Eq. (5.16)). -/
def projGaussCost (n k c : ℕ) : ℕ :=
  c * (n - k - 1) * (2 * k + c + 3)

/-- Definitional expansion of `projGaussCost`. -/
theorem projGaussCost_def (n k c : ℕ) :
    projGaussCost n k c = c * (n - k - 1) * (2 * k + c + 3) :=
  rfl

/-- Exact summation identity `2 \sum_{i = 1}^c (n - k - 1)(k + 1 + i) = c(n - k - 1)(2k + c + 3)`
(Eqs. (5.15)–(5.16)). -/
theorem projGaussCost_eq_sum (n k c : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 c, (n - k - 1) * (k + 1 + i) = projGaussCost n k c := by
  rw [projGaussCost_def]
  induction c with
  | zero => simp
  | succ c ih =>
    have hsplit : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : c + 1 ∉ Finset.Icc 1 c := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, Nat.mul_add, ih]
    ring

end GaussianCost

/-! ### 3. Absorbing `(t + 2)`-State Markov Chain (Eqs. (5.17)–(5.25)) -/

section MarkovChain

/-- State space `\{\mathrm{Done}, 0, \dots, t\}` of the `(t + 2)`-state absorbing Markov chain
tracking the weight of `e_I` across outer-loop iterations (lines 848–857), where `none`
represents `\mathrm{Done}` and `some u` represents weight `u \in \{0, \dots, t\}`. -/
abbrev ChainState (t : ℕ) : Type := Option (Fin (t + 1))

/-- Initial state distribution `\mathbb{P}(X_0 = \cdot)` before the first outer-loop iteration
(Eq. (5.17)). -/
noncomputable def initialChainDist (n k t : ℕ) : ChainState t → ℝ
  | none => 0
  | some v =>
      (((k + 1).choose v.1 * (n - k - 1).choose (t - v.1) : ℕ) : ℝ) / (n.choose t : ℝ)

/-- Definitional expansion of `initialChainDist` on `none` (`\mathrm{Done}`). -/
@[simp, grind =]
theorem initialChainDist_none (n k t : ℕ) : initialChainDist n k t none = 0 :=
  rfl

/-- Definitional expansion of `initialChainDist` on `some v`. -/
@[simp, grind =]
theorem initialChainDist_some (n k t : ℕ) (v : Fin (t + 1)) :
    initialChainDist n k t (some v) =
      (((k + 1).choose v.1 * (n - k - 1).choose (t - v.1) : ℕ) : ℝ) / (n.choose t : ℝ) :=
  rfl

/-- Every entry of `initialChainDist` is nonnegative. -/
theorem initialChainDist_nonneg (n k t : ℕ) (s : ChainState t) :
    0 ≤ initialChainDist n k t s := by
  cases s with
  | none => simp
  | some v =>
    rw [initialChainDist_some]
    positivity

/-- The initial state distribution sums to `1` whenever `k + 1 ≤ n` and `t ≤ n`, by
Vandermonde's convolution identity. -/
theorem sum_initialChainDist_eq_one {n k t : ℕ} (hk : k + 1 ≤ n) (ht : t ≤ n) :
    ∑ s : ChainState t, initialChainDist n k t s = 1 := by
  rw [Fintype.sum_option, initialChainDist_none, zero_add]
  simp_rw [initialChainDist_some, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hchoose_pos : (0 : ℝ) < (n.choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos ht
  rw [div_eq_one_iff_eq hchoose_pos.ne']
  have hvand : ∑ v : Fin (t + 1), (k + 1).choose v.1 * (n - k - 1).choose (t - v.1) =
      n.choose t := by
    rw [Fin.sum_univ_eq_sum_range (fun v ↦ (k + 1).choose v * (n - k - 1).choose (t - v)) (t + 1),
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (k + 1).choose a * (n - k - 1).choose b) t,
      ← Nat.add_choose_eq (k + 1) (n - k - 1) t]
    congr 1
    omega
  exact_mod_cast hvand

/-- Unconditional hypergeometric transition probability from weight `u` to weight `v` when
exchanging `c` coordinates between `I` (size `k + 1`) and `J` (size `n - k - 1`) (Eq. (5.20)). -/
noncomputable def hypergeomStep (n k t c u v : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (c + 1),
      if u ≤ v + j ∧ v + j ≤ u + c then
        ((u.choose j * (k + 1 - u).choose (c - j) * (t - u).choose (v + j - u) *
            (n - k - 1 - t + u).choose (c + u - v - j) : ℕ) : ℝ)
      else 0) /
    (((k + 1).choose c * (n - k - 1).choose c : ℕ) : ℝ)

/-- Definitional expansion of `hypergeomStep`. -/
theorem hypergeomStep_def (n k t c u v : ℕ) :
    hypergeomStep n k t c u v =
      (∑ j ∈ Finset.range (c + 1),
          if u ≤ v + j ∧ v + j ≤ u + c then
            ((u.choose j * (k + 1 - u).choose (c - j) * (t - u).choose (v + j - u) *
                (n - k - 1 - t + u).choose (c + u - v - j) : ℕ) : ℝ)
          else 0) /
        (((k + 1).choose c * (n - k - 1).choose c : ℕ) : ℝ) :=
  rfl

/-- Every entry of `hypergeomStep` is nonnegative. -/
theorem hypergeomStep_nonneg (n k t c u v : ℕ) : 0 ≤ hypergeomStep n k t c u v := by
  rw [hypergeomStep_def]
  refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (by positivity)
  split_ifs
  · positivity
  · exact le_rfl

/-- Transition matrix `\mathbf{\Pi}` of the `(t + 2)`-state absorbing Markov chain
(Eqs. (5.18)–(5.22)): `none` (`\mathrm{Done}`) is absorbing, `some (2p)` transitions to `none`
with probability `p_{\mathrm{in}}` and otherwise follows `(1 - p_{\mathrm{in}}) \cdot`
`\mathrm{hypergeomStep}`, and all other states `some u` follow `hypergeomStep`. -/
noncomputable def markovTransition (n k t p c : ℕ) (p_in : ℝ) :
    Matrix (ChainState t) (ChainState t) ℝ
  | none, none => 1
  | none, some _ => 0
  | some u, none => if u.1 = 2 * p then p_in else 0
  | some u, some v =>
      (if u.1 = 2 * p then 1 - p_in else 1) * hypergeomStep n k t c u.1 v.1

/-- `none` (`\mathrm{Done}`) is an absorbing state of `markovTransition`. -/
@[simp, grind =]
theorem markovTransition_none_none (n k t p c : ℕ) (p_in : ℝ) :
    markovTransition n k t p c p_in none none = 1 :=
  rfl

/-- `markovTransition` never leaves `none` (`\mathrm{Done}`). -/
@[simp, grind =]
theorem markovTransition_none_some (n k t p c : ℕ) (p_in : ℝ) (v : Fin (t + 1)) :
    markovTransition n k t p c p_in none (some v) = 0 :=
  rfl

/-- Transition probability from `some u` to `none` (`\mathrm{Done}`). -/
@[simp, grind =]
theorem markovTransition_some_none (n k t p c : ℕ) (p_in : ℝ) (u : Fin (t + 1)) :
    markovTransition n k t p c p_in (some u) none = if u.1 = 2 * p then p_in else 0 :=
  rfl

/-- Transition probability between transient states `some u` and `some v`. -/
@[simp, grind =]
theorem markovTransition_some_some (n k t p c : ℕ) (p_in : ℝ) (u v : Fin (t + 1)) :
    markovTransition n k t p c p_in (some u) (some v) =
      (if u.1 = 2 * p then 1 - p_in else 1) * hypergeomStep n k t c u.1 v.1 :=
  rfl

/-- Every entry of `markovTransition` is nonnegative when `0 ≤ p_in ≤ 1`. -/
theorem markovTransition_nonneg {n k t p c : ℕ} {p_in : ℝ}
    (hp0 : 0 ≤ p_in) (hp1 : p_in ≤ 1) (s₁ s₂ : ChainState t) :
    0 ≤ markovTransition n k t p c p_in s₁ s₂ := by
  cases s₁ with
  | none =>
    cases s₂ <;> simp
  | some u =>
    cases s₂ with
    | none =>
      rw [markovTransition_some_none]
      split_ifs <;> linarith
    | some v =>
      rw [markovTransition_some_some]
      refine mul_nonneg ?_ (hypergeomStep_nonneg n k t c u.1 v.1)
      split_ifs <;> linarith

/-- Transient `(t + 1) × (t + 1)` submatrix `\mathbf{\Pi}'` restricted to `{0, ..., t}`
(Eq. (5.24)). -/
noncomputable def transientSubmatrix (n k t p c : ℕ) (p_in : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  Matrix.of fun u v ↦ markovTransition n k t p c p_in (some u) (some v)

/-- Definitional expansion of `transientSubmatrix`. -/
theorem transientSubmatrix_def (n k t p c : ℕ) (p_in : ℝ) :
    transientSubmatrix n k t p c p_in =
      Matrix.of fun u v ↦ markovTransition n k t p c p_in (some u) (some v) :=
  rfl

/-- Entry evaluation of `transientSubmatrix`. -/
@[simp, grind =]
theorem transientSubmatrix_apply (n k t p c : ℕ) (p_in : ℝ) (u v : Fin (t + 1)) :
    transientSubmatrix n k t p c p_in u v = markovTransition n k t p c p_in (some u) (some v) :=
  rfl

/-- Fundamental matrix `\mathbf{F} = (\mathbf{I}_{t+1} - \mathbf{\Pi}')^{-1}` of the absorbing
Markov chain (Eq. (5.23)). -/
noncomputable def fundamentalMatrix (n k t p c : ℕ) (p_in : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  (1 - transientSubmatrix n k t p c p_in)⁻¹

/-- Definitional expansion of `fundamentalMatrix`. -/
theorem fundamentalMatrix_def (n k t p c : ℕ) (p_in : ℝ) :
    fundamentalMatrix n k t p c p_in = (1 - transientSubmatrix n k t p c p_in)⁻¹ :=
  rfl

/-- Expected number of outer-loop iterations `N_{\mathrm{out}}^{\mathrm{tmp}}` to hit a single
target projective codeword, given by the absorption expectation `\pi_0 \mathbf{F} \mathbf{1}`
(Eq. (5.25)). -/
noncomputable def expectedOuterTemp (n k t p c : ℕ) (p_in : ℝ) : ℝ :=
  ∑ v : Fin (t + 1), ∑ u : Fin (t + 1),
    initialChainDist n k t (some v) * fundamentalMatrix n k t p c p_in v u

/-- Definitional expansion of `expectedOuterTemp`. -/
theorem expectedOuterTemp_def (n k t p c : ℕ) (p_in : ℝ) :
    expectedOuterTemp n k t p c p_in =
      ∑ v : Fin (t + 1), ∑ u : Fin (t + 1),
        initialChainDist n k t (some v) * fundamentalMatrix n k t p c p_in v u :=
  rfl

end MarkovChain

/-! ### 4. Expected Projective Solutions & Total Complexity (Eqs. (5.26)–(5.42)) -/

section ProjectiveComplexity

/-- Expected number of projective weight-`t` codewords in `\mathcal{C}'/\sim` over uniform
`\mathbf{H}' \in \mathbb{F}_q^{(n-k-1) \times n}` containing a fixed weight-`t` codeword
(Eqs. (5.26)–(5.27)): `N_{\mathrm{sol}} = 1 + (\binom{n}{t}(q - 1)^{t - 1} - 1) / q^{n - k - 1}`.
-/
noncomputable def expectedProjSolutions (q n k t : ℕ) : ℝ :=
  1 + ((((n.choose t * (q - 1) ^ (t - 1) : ℕ) : ℝ) - 1) / (q : ℝ) ^ (n - k - 1))

/-- Definitional expansion of `expectedProjSolutions`. -/
theorem expectedProjSolutions_def (q n k t : ℕ) :
    expectedProjSolutions q n k t =
      1 + ((((n.choose t * (q - 1) ^ (t - 1) : ℕ) : ℝ) - 1) / (q : ℝ) ^ (n - k - 1)) :=
  rfl

/-- Size `L_1 = \binom{\lfloor (k + 1)/2 \rfloor}{p} (q - 1)^{p - 1}` of the first projective
candidate list in Algorithm 2 (Eq. (5.31)). -/
noncomputable def projListSize1 (q k p : ℕ) : ℝ :=
  (((k + 1) / 2).choose p * (q - 1) ^ (p - 1) : ℕ)

/-- Definitional expansion of `projListSize1`. -/
theorem projListSize1_def (q k p : ℕ) :
    projListSize1 q k p = (((k + 1) / 2).choose p * (q - 1) ^ (p - 1) : ℕ) :=
  rfl

/-- Size `L_2 = \binom{k + 1 - \lfloor (k + 1)/2 \rfloor}{p} (q - 1)^{p - 1}` of the second
projective candidate list in Algorithm 2 (Eq. (5.32)). -/
noncomputable def projListSize2 (q k p : ℕ) : ℝ :=
  ((k + 1 - (k + 1) / 2).choose p * (q - 1) ^ (p - 1) : ℕ)

/-- Definitional expansion of `projListSize2`. -/
theorem projListSize2_def (q k p : ℕ) :
    projListSize2 q k p = ((k + 1 - (k + 1) / 2).choose p * (q - 1) ^ (p - 1) : ℕ) :=
  rfl

/-- Arithmetic cost `T_{\mathrm{lists}} = \ell(k + 2p - 1 + 2(L_1 + L_2))` of constructing the
projective candidate lists `\mathscr{L}'_1` and `\mathscr{L}'_2` (Eqs. (5.33) & (5.37)). -/
noncomputable def projListsCost (q k p l : ℕ) : ℝ :=
  (l : ℝ) * ((k : ℝ) + 2 * (p : ℝ) - 1 + 2 * (projListSize1 q k p + projListSize2 q k p))

/-- Definitional expansion of `projListsCost`. -/
theorem projListsCost_def (q k p l : ℕ) :
    projListsCost q k p l =
      (l : ℝ) * ((k : ℝ) + 2 * (p : ℝ) - 1 + 2 * (projListSize1 q k p + projListSize2 q k p)) :=
  rfl

/-- Step-by-step derivation of `projListsCost` from precomputing consecutive column sums
(`\ell(k + 1)`), initializing the first representative (`\ell(2p - 2)`), and enumerating both
projective lists (`2\ell(L_1 + L_2)`) (Eqs. (5.36)–(5.37)). -/
theorem projListsCost_eq_step_sum (q k p l : ℕ) :
    (l : ℝ) * ((k : ℝ) + 1) + (l : ℝ) * (2 * (p : ℝ) - 2) +
      2 * (l : ℝ) * (projListSize1 q k p + projListSize2 q k p) =
      projListsCost q k p l := by
  rw [projListsCost_def]
  ring

/-- Expected number of collisions `N_{\mathrm{collision}} = (q - 1) L_1 L_2 / q^\ell` in one
inner-loop iteration of projective Stern decoding (Eqs. (5.34) & (5.38)–(5.41)). -/
noncomputable def projCollisions (q k p l : ℕ) : ℝ :=
  (((q - 1 : ℕ) : ℝ) * projListSize1 q k p * projListSize2 q k p) / (q : ℝ) ^ l

/-- Definitional expansion of `projCollisions`. -/
theorem projCollisions_def (q k p l : ℕ) :
    projCollisions q k p l =
      (((q - 1 : ℕ) : ℝ) * projListSize1 q k p * projListSize2 q k p) / (q : ℝ) ^ l :=
  rfl

/-- Arithmetic cost `T_{\mathrm{check}}` of rescaling and weight-checking all collisions in one
inner-loop iteration (Eqs. (5.35) & (5.42)). -/
noncomputable def projCheckCost (q t p : ℕ) (nColl : ℝ) : ℝ :=
  (2 * (p : ℝ) + ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (((t - 2 * p + 1 : ℕ) : ℝ)) * (2 * (p : ℝ)) *
      (1 + ((q - 2 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))) * nColl

/-- Definitional expansion of `projCheckCost`. -/
theorem projCheckCost_def (q t p : ℕ) (nColl : ℝ) :
    projCheckCost q t p nColl =
      (2 * (p : ℝ) + ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * (((t - 2 * p + 1 : ℕ) : ℝ)) * (2 * (p : ℝ)) *
          (1 + ((q - 2 : ℕ) : ℝ) / ((q - 1 : ℕ) : ℝ))) * nColl :=
  rfl

/-- Expected number of outer-loop iterations
`N_{\mathrm{out}} = \max(1, N_{\mathrm{out}}^{\mathrm{tmp}} / N_{\mathrm{sol}})` (Eq. (5.28)). -/
noncomputable def projOuterIters (nOutTmp nSol : ℝ) : ℝ :=
  max 1 (nOutTmp / nSol)

/-- Definitional expansion of `projOuterIters`. -/
theorem projOuterIters_def (nOutTmp nSol : ℝ) :
    projOuterIters nOutTmp nSol = max 1 (nOutTmp / nSol) :=
  rfl

/-- Expected number of inner-loop iterations per outer iteration
`N_{\mathrm{in}} = \max(1, N_{\mathrm{in}}^{\mathrm{tmp}} \cdot`
`\min(1, N_{\mathrm{out}}^{\mathrm{tmp}} / N_{\mathrm{sol}}))` (Eq. (5.29)). -/
noncomputable def projInnerIters (nInTmp nOutTmp nSol : ℝ) : ℝ :=
  max 1 (nInTmp * min 1 (nOutTmp / nSol))

/-- Definitional expansion of `projInnerIters`. -/
theorem projInnerIters_def (nInTmp nOutTmp nSol : ℝ) :
    projInnerIters nInTmp nOutTmp nSol = max 1 (nInTmp * min 1 (nOutTmp / nSol)) :=
  rfl

/-- Total expected arithmetic complexity `T_{\mathrm{Stern-proj}}` of projective Stern decoding
with Gaussian elimination reuse parameter `c` (Theorem 5.4, Eq. (5.30)). -/
noncomputable def projSternComplexity (q n k t p l c : ℕ) (nOutTmp : ℝ) : ℝ :=
  let nSol := expectedProjSolutions q n k t
  let nInTmp := projInnerTrials n k t p l
  let nOut := projOuterIters nOutTmp nSol
  let nIn := projInnerIters nInTmp nOutTmp nSol
  let tGauss := (projGaussCost n k c : ℝ)
  let tLists := projListsCost q k p l
  let tCheck := projCheckCost q t p (projCollisions q k p l)
  nOut * (tGauss + nIn * (tLists + tCheck))

/-- Definitional expansion of `projSternComplexity`. -/
theorem projSternComplexity_def (q n k t p l c : ℕ) (nOutTmp : ℝ) :
    projSternComplexity q n k t p l c nOutTmp =
      projOuterIters nOutTmp (expectedProjSolutions q n k t) *
        ((projGaussCost n k c : ℝ) +
          projInnerIters (projInnerTrials n k t p l) nOutTmp (expectedProjSolutions q n k t) *
            (projListsCost q k p l + projCheckCost q t p (projCollisions q k p l))) :=
  rfl

/-- Expanded form of `projSternComplexity` expressing `T_{\mathrm{Stern-proj}}` in terms of the
step-by-step list-building sum and collision check cost (Theorem 5.4). -/
theorem projSternComplexity_eq_step_sum (q n k t p l c : ℕ) (nOutTmp : ℝ) :
    projSternComplexity q n k t p l c nOutTmp =
      projOuterIters nOutTmp (expectedProjSolutions q n k t) *
        ((projGaussCost n k c : ℝ) +
          projInnerIters (projInnerTrials n k t p l) nOutTmp (expectedProjSolutions q n k t) *
            (((l : ℝ) * ((k : ℝ) + 1) + (l : ℝ) * (2 * (p : ℝ) - 2) +
                2 * (l : ℝ) * (projListSize1 q k p + projListSize2 q k p)) +
              projCheckCost q t p (projCollisions q k p l))) := by
  rw [projSternComplexity_def, projListsCost_eq_step_sum]

end ProjectiveComplexity

end Papers.arxiv_2312_02607
