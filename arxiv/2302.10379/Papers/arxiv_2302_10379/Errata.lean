module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Junjie Shi, "An
   exponentially shrinking problem", arXiv:2302.10379, https://arxiv.org/abs/2302.10379v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10379.MultiplicativeShrinking

import Papers.arxiv_2302_10379.AdditiveShrinking

/-!
# Formalization Notes Counterexamples for the Exponentially Shrinking Problem

This module provides self-contained formal counterexamples disproving the three unamended claims in
*An exponentially shrinking problem* by Mumtaz Hussain and Junjie Shi (`arXiv:2302.10379v2`), with
each counterexample satisfying every remaining hypothesis of the corresponding source statement:

1. **Erratum A — Lower vs. upper cumulative logarithmic limit (`\liminf` vs. `\limsup`)**:
   the alternating doubly-exponential sequence `Papers.arxiv_2302_10379.altTowerSeq` defined by
   $q_j = 16^{e_j}$ with $e_{2m+1} = 18^m$ and $e_{2m+2} = 3 \cdot 18^m$ satisfies $q_j \ge 1$,
   rapid step growth $4 q_j^2 \le q_{j+1}$ at $\tau = 1$, and
   $h = \mathrm{logGrowthLiminf}(q) = 3 > 2$, while its cumulative logarithmic ratio oscillates
   between $\mathrm{cumLogRatioLiminf}(q) = 4 / 17$ and $\mathrm{cumLogRatioLimsup}(q) = 7 / 17$.
   Even in the one-dimensional homogeneous case $\boldsymbol{\theta} = \mathbf{0}$,
   $\dim_H(\Lambda_1^{\mathbf{0}}(1)) = 5 / 17 \ne 13 / 34$, refuting both the literal
   `cumLogRatioLiminf` equality in  and the literal `cumLogRatioLiminf` lower bound
   in  (repaired in `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero`,
   `Papers.arxiv_2302_10379.dimH_expShrinkingSet_of_growth`,
   `Papers.arxiv_2302_10379.dimH_multShrinkingSet_zero_bounds`, and
   `Papers.arxiv_2302_10379.dimH_multShrinkingSet_bounds_of_growth`).
2. **Erratum B — Inhomogeneous early-stage emptiness without initial/step separation**:
   the sequence `Papers.arxiv_2302_10379.earlyCollisionSeq` ($q_1 = 100$, $q_2 = 200$,
   $q_3 = 400$, and $q_j = 16^{3^{j-1}}$ for $j \ge 4$) satisfies $q_j \ge 1$, $h = 3 > 2$, and has
   **convergent** cumulative logarithmic ratio $\lim_{j \to \infty} \mathrm{cumLogRatio}(q, j) =
   1 / 2$ (completely isolating Erratum B from Erratum A). Yet for $\tau = 1$ and half-integer
   shifts $\theta_i = 1 / 2$, pigeonhole and parity force
   $\mathcal{M}_2^{(1/2, 1/2)}(1) = \Lambda_2^{(1/2, 1/2)}(1) = \emptyset$ and
   $\Lambda_1^{1/2}(1) = \emptyset$, refuting both  and  without rapid
   initial/step growth (repaired in `Papers.arxiv_2302_10379.dimH_expShrinkingSet_of_growth` and
   `Papers.arxiv_2302_10379.dimH_multShrinkingSet_bounds_of_growth`).
3. **Erratum C — Omitted sharp $8 < q_1^\tau$ threshold in the critical-regime finiteness claim**:
   the constant sequence `Papers.arxiv_2302_10379.constEightSeq` ($q_j = 8$) at $\tau = 1$ sits
   on the exact boundary $q_1^\tau = 8$ and satisfies
   $\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for every $j \ge 1$, yet
   $\mathrm{logGrowthLiminf}(q) = 1 \ne 1 + \tau$ and $\Lambda_1^{\mathbf{0}}(1)$ contains a
   nonempty open interval around $(0, 1 / 64)$, giving $\dim_H(\Lambda_1^{\mathbf{0}}(1)) = 1$ and
   infinitely many points (repaired under $8 < q_1^\tau$ in `CriticalThreshold`).

## Main declarations

- `Papers.arxiv_2302_10379.altTowerExp`, `Papers.arxiv_2302_10379.altTowerSeq`,
  `Papers.arxiv_2302_10379.one_le_altTowerSeq`,
  `Papers.arxiv_2302_10379.step_growth_altTowerSeq`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_altTowerSeq`,
  `Papers.arxiv_2302_10379.two_lt_logGrowthLiminf_altTowerSeq`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf_altTowerSeq`,
  `Papers.arxiv_2302_10379.cumLogRatioLimsup_altTowerSeq`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_one_altTowerSeq_zero`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_one_altTowerSeq_ne_liminf_formula`,
  `Papers.arxiv_2302_10379.not_liminf_formula_le_dimH_multShrinkingSet_one_altTowerSeq`:
  Erratum A counterexample and disproofs.
- `Papers.arxiv_2302_10379.earlyCollisionSeq`, `Papers.arxiv_2302_10379.halfShiftSingle`,
  `Papers.arxiv_2302_10379.halfShiftPair`,
  `Papers.arxiv_2302_10379.one_le_earlyCollisionSeq`,
  `Papers.arxiv_2302_10379.halfShiftSingle_mem_Ico`,
  `Papers.arxiv_2302_10379.halfShiftPair_mem_Ico`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_earlyCollisionSeq`,
  `Papers.arxiv_2302_10379.tendsto_cumLogRatio_earlyCollisionSeq`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf_earlyCollisionSeq`,
  `Papers.arxiv_2302_10379.cumLogRatioLimsup_earlyCollisionSeq`,
  `Papers.arxiv_2302_10379.multShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty`,
  `Papers.arxiv_2302_10379.expShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty`,
  `Papers.arxiv_2302_10379.expShrinkingSet_one_earlyCollisionSeq_halfShiftSingle_eq_empty`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_two_earlyCollisionSeq_ne_formula`,
  `Papers.arxiv_2302_10379.not_lower_bound_le_dimH_multShrinkingSet_two_earlyCollisionSeq`:
  Erratum B counterexample, emptiness theorems, and disproofs.
- `Papers.arxiv_2302_10379.constEightSeq`,
  `Papers.arxiv_2302_10379.critical_step_bounds_constEightSeq`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_constEightSeq`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_constEightSeq_ne`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_one_constEightSeq_zero`,
  `Papers.arxiv_2302_10379.infinite_expShrinkingSet_one_constEightSeq_zero`: Erratum C boundary
  counterexample and disproofs.

## Source correspondence

- `main.tex` (, , lines 514--519;
  , lines 785--800):
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_one_altTowerSeq_ne_liminf_formula`,
  `Papers.arxiv_2302_10379.not_liminf_formula_le_dimH_multShrinkingSet_one_altTowerSeq`,
  `Papers.arxiv_2302_10379.multShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty`,
  `Papers.arxiv_2302_10379.expShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty`,
  `Papers.arxiv_2302_10379.expShrinkingSet_one_earlyCollisionSeq_halfShiftSingle_eq_empty`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_two_earlyCollisionSeq_ne_formula`,
  `Papers.arxiv_2302_10379.not_lower_bound_le_dimH_multShrinkingSet_two_earlyCollisionSeq`.
- `main.tex` (, Part (1), lines 554--565):
  `Papers.arxiv_2302_10379.critical_step_bounds_constEightSeq`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_constEightSeq`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_constEightSeq_ne`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_one_constEightSeq_zero`,
  `Papers.arxiv_2302_10379.infinite_expShrinkingSet_one_constEightSeq_zero`.

## Formalization Notes

Formalizes the counterexamples for all three mathematical errata in `arXiv:2302.10379v2`:
(A) `cumLogRatioLimsup` vs. `cumLogRatioLiminf` in  for  and
; (B) inhomogeneous early-stage emptiness in  and
without initial/step separation; and (C) the omitted strict initial threshold $8 < q_1^\tau$ in
 Part (1).
-/

@[expose] public section

namespace Papers.arxiv_2302_10379

/-! ### Erratum A: Oscillating cumulative logarithmic ratios (`\liminf` vs. `\limsup`) -/

/-- Alternating exponent tower $e_0 = 1$, $e_{2m+1} = 18^m$, and $e_{2m+2} = 3 \cdot 18^m$ whose
consecutive ratios alternate between $3$ and $6$. -/
def altTowerExp (j : ℕ) : ℕ :=
  if j = 0 then 1 else if j % 2 = 1 then 18 ^ ((j - 1) / 2) else 3 * 18 ^ ((j - 2) / 2)

/-- Definitional equality for `Papers.arxiv_2302_10379.altTowerExp`. -/
theorem altTowerExp_def :
    altTowerExp = fun j : ℕ ↦
      if j = 0 then 1
      else if j % 2 = 1 then 18 ^ ((j - 1) / 2)
      else 3 * 18 ^ ((j - 2) / 2) := rfl

/-- Evaluation formula for `Papers.arxiv_2302_10379.altTowerExp`. -/
@[simp, grind =]
theorem altTowerExp_apply (j : ℕ) :
    altTowerExp j =
      if j = 0 then 1
      else if j % 2 = 1 then 18 ^ ((j - 1) / 2)
      else 3 * 18 ^ ((j - 2) / 2) := rfl

/-- Alternating doubly-exponential denominator sequence $q_j = 16^{e_j}$ with
$e_j = \mathrm{altTowerExp}(j)$, separating `Papers.arxiv_2302_10379.cumLogRatioLiminf`
($4 / 17$) from `Papers.arxiv_2302_10379.cumLogRatioLimsup` ($7 / 17$). -/
def altTowerSeq (j : ℕ) : ℕ :=
  16 ^ altTowerExp j

/-- Definitional equality for `Papers.arxiv_2302_10379.altTowerSeq`. -/
theorem altTowerSeq_def :
    altTowerSeq = fun j : ℕ ↦ 16 ^ altTowerExp j := rfl

/-- Evaluation formula for `Papers.arxiv_2302_10379.altTowerSeq`. -/
@[simp, grind =]
theorem altTowerSeq_apply (j : ℕ) :
    altTowerSeq j = 16 ^ altTowerExp j := rfl

section ErratumAHelpers

private lemma altTowerExp_odd (m : ℕ) :
    altTowerExp (2 * m + 1) = 18 ^ m := by
  rw [altTowerExp_apply]
  have h0 : 2 * m + 1 ≠ 0 := by omega
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  simp only [h0, ↓reduceIte, hmod, hdiv]

private lemma altTowerExp_even (m : ℕ) :
    altTowerExp (2 * m + 2) = 3 * 18 ^ m := by
  rw [altTowerExp_apply]
  have h0 : 2 * m + 2 ≠ 0 := by omega
  have hmod : (2 * m + 2) % 2 ≠ 1 := by omega
  have hdiv : (2 * m + 2 - 2) / 2 = m := by omega
  simp only [h0, ↓reduceIte, hmod, hdiv]

private lemma odd_or_even_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    j = 2 * ((j - 1) / 2) + 1 ∨ j = 2 * ((j - 1) / 2) + 2 := by
  omega

private lemma one_le_altTowerExp (j : ℕ) : 1 ≤ altTowerExp j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [altTowerExp_apply]
  · rcases odd_or_even_of_one_le (Nat.one_le_iff_ne_zero.mpr hj0) with hj_odd | hj_even
    · rw [hj_odd, altTowerExp_odd]
      exact Nat.one_le_pow _ 18 (by omega)
    · rw [hj_even, altTowerExp_even]
      exact le_trans (by omega : 1 ≤ 3)
        (Nat.le_mul_of_pos_right 3 (Nat.pos_of_ne_zero (by positivity)))

private lemma three_mul_altTowerExp_le {j : ℕ} (hj : 1 ≤ j) :
    3 * altTowerExp j ≤ altTowerExp (j + 1) := by
  have hpar := odd_or_even_of_one_le hj
  set m : ℕ := (j - 1) / 2
  rcases hpar with hj_odd | hj_even
  · have hj1 : j + 1 = 2 * m + 2 := by omega
    rw [hj1, hj_odd, altTowerExp_odd, altTowerExp_even]
  · have hj1 : j + 1 = 2 * (m + 1) + 1 := by omega
    rw [hj1, hj_even, altTowerExp_even, altTowerExp_odd, pow_succ']
    omega

private lemma log_altTowerSeq (j : ℕ) :
    Real.log (altTowerSeq j) = (altTowerExp j : ℝ) * Real.log 16 := by
  rw [altTowerSeq_apply, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma log_ratio_altTowerSeq_odd (m : ℕ) :
    Real.log (altTowerSeq (2 * m + 1 + 1)) / Real.log (altTowerSeq (2 * m + 1)) = 3 := by
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hpow : (0 : ℝ) < (18 : ℝ) ^ m := by positivity
  have hsucc : 2 * m + 1 + 1 = 2 * m + 2 := by ring
  rw [hsucc, log_altTowerSeq, log_altTowerSeq, altTowerExp_even, altTowerExp_odd]
  push_cast
  field_simp [hlog16.ne', hpow.ne']

private lemma log_ratio_altTowerSeq_ge_three {j : ℕ} (hj : 1 ≤ j) :
    3 ≤ Real.log (altTowerSeq (j + 1)) / Real.log (altTowerSeq j) := by
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hexp_pos : (0 : ℝ) < (altTowerExp j : ℝ) :=
    Nat.cast_pos.mpr (one_le_altTowerExp j)
  have hden_pos : 0 < (altTowerExp j : ℝ) * Real.log 16 := mul_pos hexp_pos hlog16
  rw [log_altTowerSeq, log_altTowerSeq, le_div_iff₀ hden_pos]
  have hleR : (3 : ℝ) * (altTowerExp j : ℝ) ≤ (altTowerExp (j + 1) : ℝ) := by
    exact_mod_cast three_mul_altTowerExp_le hj
  calc (3 : ℝ) * ((altTowerExp j : ℝ) * Real.log 16)
      = ((3 : ℝ) * (altTowerExp j : ℝ)) * Real.log 16 := by ring
    _ ≤ (altTowerExp (j + 1) : ℝ) * Real.log 16 :=
        mul_le_mul_of_nonneg_right hleR hlog16.le

private lemma sum_Ico_altTowerExp_odd (m : ℕ) :
    (∑ i ∈ Finset.Ico 1 (2 * m + 1), (altTowerExp i : ℝ)) =
      4 * ((18 : ℝ) ^ m - 1) / 17 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htop1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
    have htop2 : 2 * m + 2 = (2 * m + 1) + 1 := by ring
    rw [htop1, Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 2),
      htop2, Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1),
      ← htop2, ih, altTowerExp_odd, altTowerExp_even]
    push_cast
    rw [pow_succ']
    ring

private lemma cumLogRatio_altTowerSeq_odd (m : ℕ) :
    cumLogRatio altTowerSeq (2 * m + 1) = 4 / 17 - (4 / 17) / (18 : ℝ) ^ m := by
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hpow : (0 : ℝ) < (18 : ℝ) ^ m := by positivity
  rw [cumLogRatio_def, log_altTowerSeq, altTowerExp_odd]
  have hsum :
      (∑ i ∈ Finset.Ico 1 (2 * m + 1), Real.log (altTowerSeq i)) =
        (4 * ((18 : ℝ) ^ m - 1) / 17) * Real.log 16 := by
    have hcongr :
        (∑ i ∈ Finset.Ico 1 (2 * m + 1), Real.log (altTowerSeq i)) =
          ∑ i ∈ Finset.Ico 1 (2 * m + 1), (altTowerExp i : ℝ) * Real.log 16 :=
      Finset.sum_congr rfl fun i _ ↦ log_altTowerSeq i
    rw [hcongr, ← Finset.sum_mul, sum_Ico_altTowerExp_odd]
  rw [hsum]
  push_cast
  field_simp [hlog16.ne', hpow.ne']

private lemma cumLogRatio_altTowerSeq_even (m : ℕ) :
    cumLogRatio altTowerSeq (2 * m + 2) = 7 / 17 - (4 / 51) / (18 : ℝ) ^ m := by
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hpow : (0 : ℝ) < (18 : ℝ) ^ m := by positivity
  rw [cumLogRatio_def, log_altTowerSeq, altTowerExp_even]
  have hsum :
      (∑ i ∈ Finset.Ico 1 (2 * m + 2), Real.log (altTowerSeq i)) =
        ((4 * ((18 : ℝ) ^ m - 1) / 17) + (18 : ℝ) ^ m) * Real.log 16 := by
    have hcongr :
        (∑ i ∈ Finset.Ico 1 (2 * m + 2), Real.log (altTowerSeq i)) =
          ∑ i ∈ Finset.Ico 1 (2 * m + 2), (altTowerExp i : ℝ) * Real.log 16 :=
      Finset.sum_congr rfl fun i _ ↦ log_altTowerSeq i
    have htop : 2 * m + 2 = (2 * m + 1) + 1 := by ring
    rw [hcongr, ← Finset.sum_mul, htop,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * m + 1),
      sum_Ico_altTowerExp_odd, altTowerExp_odd]
    push_cast
    rfl
  rw [hsum]
  push_cast
  field_simp [hlog16.ne', hpow.ne']
  ring

private lemma tendsto_cumLogRatio_altTowerSeq_odd :
    Filter.Tendsto (fun m : ℕ ↦ cumLogRatio altTowerSeq (2 * m + 1))
      Filter.atTop (nhds (4 / 17)) := by
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ (4 / 17 : ℝ) / (18 : ℝ) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  rw [funext cumLogRatio_altTowerSeq_odd]
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiv

private lemma tendsto_cumLogRatio_altTowerSeq_even :
    Filter.Tendsto (fun m : ℕ ↦ cumLogRatio altTowerSeq (2 * m + 2))
      Filter.atTop (nhds (7 / 17)) := by
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ (4 / 51 : ℝ) / (18 : ℝ) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  rw [funext cumLogRatio_altTowerSeq_even]
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiv

end ErratumAHelpers

/-- Every term of `Papers.arxiv_2302_10379.altTowerSeq` with index $j \ge 1$ is a positive
integer. -/
theorem one_le_altTowerSeq : ∀ j : ℕ, 1 ≤ j → 1 ≤ altTowerSeq j := by
  intro j _
  rw [altTowerSeq_apply]
  exact Nat.one_le_pow _ 16 (by omega)

/-- Rapid denominator growth for `Papers.arxiv_2302_10379.altTowerSeq` at $\tau = 1$: $q_1 \ge 4$,
$q_1^1 > 2$, and $4 q_j^{1 + 1} \le q_{j+1}$ for all $j \ge 1$. -/
theorem step_growth_altTowerSeq :
    4 ≤ altTowerSeq 1 ∧
      2 < (altTowerSeq 1 : ℝ) ^ (1 : ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → 4 * (altTowerSeq j : ℝ) ^ ((1 : ℝ) + 1) ≤ (altTowerSeq (j + 1) : ℝ) := by
  refine ⟨by decide, by norm_num [altTowerSeq_apply, altTowerExp_apply], fun j hj ↦ ?_⟩
  have h16_ge : 4 ≤ 16 ^ altTowerExp j :=
    le_trans (by decide : 4 ≤ 16 ^ 1) (Nat.pow_le_pow_right (by omega) (one_le_altTowerExp j))
  have hnat : 4 * (16 ^ altTowerExp j) ^ 2 ≤ 16 ^ altTowerExp (j + 1) := by
    calc 4 * (16 ^ altTowerExp j) ^ 2
        ≤ 16 ^ altTowerExp j * (16 ^ altTowerExp j) ^ 2 := Nat.mul_le_mul_right _ h16_ge
      _ = (16 ^ altTowerExp j) ^ 3 := by ring
      _ = 16 ^ (altTowerExp j * 3) := (Nat.pow_mul 16 (altTowerExp j) 3).symm
      _ = 16 ^ (3 * altTowerExp j) := by rw [mul_comm]
      _ ≤ 16 ^ altTowerExp (j + 1) :=
          Nat.pow_le_pow_right (by omega) (three_mul_altTowerExp_le hj)
  rw [altTowerSeq_apply, altTowerSeq_apply,
    show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast hnat

/-- The consecutive logarithmic growth lower limit of `Papers.arxiv_2302_10379.altTowerSeq`
equals $3$. -/
theorem logGrowthLiminf_altTowerSeq :
    logGrowthLiminf altTowerSeq = 3 := by
  rw [logGrowthLiminf_def]
  refine le_antisymm ?_ ?_
  · refine Filter.liminf_le_of_frequently_le' ?_
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    rw [log_ratio_altTowerSeq_odd]
    exact le_rfl
  · refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    exact EReal.coe_le_coe_iff.mpr (log_ratio_altTowerSeq_ge_three hj)

/-- At $\tau = 1$, `Papers.arxiv_2302_10379.altTowerSeq` satisfies the strict super-exponential
threshold $\tau + 1 < \mathrm{logGrowthLiminf}(q)$. -/
theorem two_lt_logGrowthLiminf_altTowerSeq :
    (((1 : ℝ) + 1 : ℝ) : EReal) < logGrowthLiminf altTowerSeq := by
  rw [logGrowthLiminf_altTowerSeq]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- The lower cumulative logarithmic ratio `Papers.arxiv_2302_10379.cumLogRatioLiminf` of
`Papers.arxiv_2302_10379.altTowerSeq` equals $4 / 17$, attained along odd indices
$j = 2m + 1$. -/
theorem cumLogRatioLiminf_altTowerSeq :
    cumLogRatioLiminf altTowerSeq = 4 / 17 := by
  rw [cumLogRatioLiminf_def]
  refine le_antisymm ?_ ?_
  · refine Filter.liminf_le_of_le (isBoundedUnder_ge_cumLogRatio one_le_altTowerSeq) fun b hb ↦ ?_
    have hv : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun N ↦
        Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by omega⟩
    exact ge_of_tendsto tendsto_cumLogRatio_altTowerSeq_odd (hv.eventually hb)
  · have hlow_tend : Filter.Tendsto
        (fun j : ℕ ↦ (4 / 17 : ℝ) - (4 / 17) / (18 : ℝ) ^ ((j - 1) / 2))
        Filter.atTop (nhds (4 / 17)) := by
      have hdiv_idx : Filter.Tendsto (fun j : ℕ ↦ (j - 1) / 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun N ↦
          Filter.eventually_atTop.mpr ⟨2 * N + 1, fun j hj ↦ by omega⟩
      have hdiv : Filter.Tendsto
          (fun j : ℕ ↦ (4 / 17 : ℝ) / (18 : ℝ) ^ ((j - 1) / 2)) Filter.atTop (nhds 0) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).comp hdiv_idx
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    have hev_le : ∀ᶠ j : ℕ in Filter.atTop,
        (4 / 17 : ℝ) - (4 / 17) / (18 : ℝ) ^ ((j - 1) / 2) ≤ cumLogRatio altTowerSeq j := by
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      have hpar := odd_or_even_of_one_le hj
      set m : ℕ := (j - 1) / 2
      have hpow_ge : (1 : ℝ) ≤ (18 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hpow_pos : (0 : ℝ) < (18 : ℝ) ^ m := by positivity
      rcases hpar with hj_odd | hj_even
      · conv_rhs => rw [hj_odd, cumLogRatio_altTowerSeq_odd]
      · conv_rhs => rw [hj_even, cumLogRatio_altTowerSeq_even]
        have h1 : (4 / 51 : ℝ) / (18 : ℝ) ^ m ≤ 4 / 51 :=
          div_le_self (by norm_num) hpow_ge
        have h2 : 0 ≤ (4 / 17 : ℝ) / (18 : ℝ) ^ m := by positivity
        linarith
    have hh1 : (1 : EReal) < logGrowthLiminf altTowerSeq := by
      rw [logGrowthLiminf_altTowerSeq]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    rw [← hlow_tend.liminf_eq]
    exact Filter.liminf_le_liminf hev_le hlow_tend.isBoundedUnder_ge
      (isCoboundedUnder_ge_cumLogRatio one_le_altTowerSeq hh1)

/-- The upper cumulative logarithmic ratio `Papers.arxiv_2302_10379.cumLogRatioLimsup` of
`Papers.arxiv_2302_10379.altTowerSeq` equals $7 / 17$, attained along even indices
$j = 2m + 2$. -/
theorem cumLogRatioLimsup_altTowerSeq :
    cumLogRatioLimsup altTowerSeq = 7 / 17 := by
  rw [cumLogRatioLimsup_def]
  have hh1 : (1 : EReal) < logGrowthLiminf altTowerSeq := by
    rw [logGrowthLiminf_altTowerSeq]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  refine le_antisymm ?_ ?_
  · refine Filter.limsup_le_of_le (isCoboundedUnder_le_cumLogRatio one_le_altTowerSeq) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    let m : ℕ := (j - 1) / 2
    rcases odd_or_even_of_one_le hj with hj_odd | hj_even
    · rw [hj_odd, cumLogRatio_altTowerSeq_odd]
      have hnonneg : 0 ≤ (4 / 17 : ℝ) / (18 : ℝ) ^ m := by positivity
      linarith
    · rw [hj_even, cumLogRatio_altTowerSeq_even]
      have hnonneg : 0 ≤ (4 / 51 : ℝ) / (18 : ℝ) ^ m := by positivity
      linarith
  · refine Filter.le_limsup_of_le
      (isBoundedUnder_le_cumLogRatio one_le_altTowerSeq hh1) fun b hb ↦ ?_
    have hw : Filter.Tendsto (fun m : ℕ ↦ 2 * m + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop.mpr fun N ↦
        Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by omega⟩
    exact le_of_tendsto tendsto_cumLogRatio_altTowerSeq_even (hw.eventually hb)

/-- Exact Hausdorff dimension $\dim_H(\Lambda_1^{\mathbf{0}}(1)) = 5 / 17$ for
`Papers.arxiv_2302_10379.altTowerSeq`. -/
theorem dimH_expShrinkingSet_one_altTowerSeq_zero :
    dimH (expShrinkingSet 1 altTowerSeq 0 1) = ENNReal.ofReal (5 / 17) := by
  rw [dimH_expShrinkingSet_zero 1 one_pos one_le_altTowerSeq two_lt_logGrowthLiminf_altTowerSeq,
    cumLogRatioLimsup_altTowerSeq]
  norm_num

/-- Counterexample disproving the literal `cumLogRatioLiminf` dimension formula for the
simultaneous exponentially shrinking set: at $d = 1$, $\boldsymbol{\theta} = \mathbf{0}$,
$\tau = 1$, and $q = \mathrm{altTowerSeq}$, the actual Hausdorff dimension $5 / 17$ differs from
the `cumLogRatioLiminf` prediction $13 / 34$. -/
theorem dimH_expShrinkingSet_one_altTowerSeq_ne_liminf_formula :
    dimH (expShrinkingSet 1 altTowerSeq 0 1) ≠
      ENNReal.ofReal
        (((1 : ℕ) : ℝ) * (1 - (1 : ℝ) * cumLogRatioLiminf altTowerSeq) / ((1 : ℝ) + 1)) := by
  rw [dimH_expShrinkingSet_one_altTowerSeq_zero, cumLogRatioLiminf_altTowerSeq]
  intro heq
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp heq
  norm_num at hreal

/-- Counterexample disproving the literal `cumLogRatioLiminf` Hausdorff dimension lower bound for
the multiplicative shrinking set: at $d = 1$, $\boldsymbol{\theta} = \mathbf{0}$, $\tau = 1$, and
$q = \mathrm{altTowerSeq}$, $\dim_H(\mathcal{M}_1^{\mathbf{0}}(1)) = 5 / 17 < 13 / 34$. -/
theorem not_liminf_formula_le_dimH_multShrinkingSet_one_altTowerSeq :
    ¬ (ENNReal.ofReal
          (((1 : ℕ) : ℝ) - 1 +
            (1 - (1 : ℝ) * cumLogRatioLiminf altTowerSeq) / ((1 : ℝ) + 1)) ≤
        dimH (multShrinkingSet 1 altTowerSeq 0 1)) := by
  rw [multShrinkingSet_one_eq_expShrinkingSet, dimH_expShrinkingSet_one_altTowerSeq_zero,
    cumLogRatioLiminf_altTowerSeq]
  refine not_le_of_gt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-! ### Erratum B: Inhomogeneous early-stage emptiness with convergent cumulative ratios -/

/-- Denominator sequence $q_1 = 100$, $q_2 = 200$, $q_3 = 400$, and
$q_j = \mathrm{cubicTowerSeq}(j) = 16^{3^{j-1}}$ for $j \ge 4$, sharing all asymptotic growth
exponents of `Papers.arxiv_2302_10379.cubicTowerSeq` while creating early-stage parity collisions
at shift $1 / 2$. -/
def earlyCollisionSeq (j : ℕ) : ℕ :=
  if j = 1 then 100 else if j = 2 then 200 else if j = 3 then 400 else cubicTowerSeq j

/-- Definitional equality for `Papers.arxiv_2302_10379.earlyCollisionSeq`. -/
theorem earlyCollisionSeq_def :
    earlyCollisionSeq = fun j : ℕ ↦
      if j = 1 then 100 else if j = 2 then 200 else if j = 3 then 400 else cubicTowerSeq j := rfl

/-- Evaluation formula for `Papers.arxiv_2302_10379.earlyCollisionSeq`. -/
@[simp, grind =]
theorem earlyCollisionSeq_apply (j : ℕ) :
    earlyCollisionSeq j =
      if j = 1 then 100 else if j = 2 then 200 else if j = 3 then 400 else cubicTowerSeq j := rfl

/-- One-dimensional inhomogeneous half-integer shift $\theta = 1 / 2 \in [0, 1)$. -/
noncomputable def halfShiftSingle : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- Definitional equality for `Papers.arxiv_2302_10379.halfShiftSingle`. -/
theorem halfShiftSingle_def :
    halfShiftSingle = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := rfl

/-- Coordinate evaluation formula for `Papers.arxiv_2302_10379.halfShiftSingle`. -/
@[simp, grind =]
theorem halfShiftSingle_apply (i : Fin 1) :
    halfShiftSingle i = 1 / 2 := rfl

/-- Two-dimensional inhomogeneous half-integer shift pair
$\boldsymbol{\theta} = (1 / 2, 1 / 2) \in [0, 1)^2$. -/
noncomputable def halfShiftPair : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- Definitional equality for `Papers.arxiv_2302_10379.halfShiftPair`. -/
theorem halfShiftPair_def :
    halfShiftPair = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := rfl

/-- Coordinate evaluation formula for `Papers.arxiv_2302_10379.halfShiftPair`. -/
@[simp, grind =]
theorem halfShiftPair_apply (i : Fin 2) :
    halfShiftPair i = 1 / 2 := rfl

/-- Every term of `Papers.arxiv_2302_10379.earlyCollisionSeq` with index $j \ge 1$ is
positive. -/
theorem one_le_earlyCollisionSeq : ∀ j : ℕ, 1 ≤ j → 1 ≤ earlyCollisionSeq j := by
  intro j _
  rw [earlyCollisionSeq_apply]
  split_ifs
  · omega
  · omega
  · omega
  · rw [cubicTowerSeq_apply]
    exact Nat.one_le_pow _ 16 (by omega)

/-- The shift coordinate of `Papers.arxiv_2302_10379.halfShiftSingle` lies in $[0, 1)$. -/
theorem halfShiftSingle_mem_Ico (i : Fin 1) :
    halfShiftSingle i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [halfShiftSingle_apply]
  norm_num

/-- Both shift coordinates of `Papers.arxiv_2302_10379.halfShiftPair` lie in $[0, 1)$. -/
theorem halfShiftPair_mem_Ico (i : Fin 2) :
    halfShiftPair i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [halfShiftPair_apply]
  norm_num

/-- Modifying the first three denominators preserves $\mathrm{logGrowthLiminf} = 3$. -/
theorem logGrowthLiminf_earlyCollisionSeq :
    logGrowthLiminf earlyCollisionSeq = 3 := by
  rw [logGrowthLiminf_def, ← logGrowthLiminf_cubicTowerSeq, logGrowthLiminf_def]
  refine Filter.liminf_congr ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with j hj
  have hj1 : earlyCollisionSeq j = cubicTowerSeq j := by
    rw [earlyCollisionSeq_apply]
    split_ifs <;> omega
  have hj2 : earlyCollisionSeq (j + 1) = cubicTowerSeq (j + 1) := by
    rw [earlyCollisionSeq_apply]
    split_ifs <;> omega
  rw [hj1, hj2]

/-- The cumulative logarithmic denominator ratios of `Papers.arxiv_2302_10379.earlyCollisionSeq`
converge to $1 / 2$, so `cumLogRatioLiminf` and `cumLogRatioLimsup` coincide on this
counterexample. -/
theorem tendsto_cumLogRatio_earlyCollisionSeq :
    Filter.Tendsto (cumLogRatio earlyCollisionSeq) Filter.atTop (nhds (1 / 2)) := by
  let C : ℝ :=
    (∑ i ∈ Finset.Ico 1 4, Real.log (earlyCollisionSeq i)) -
      ∑ i ∈ Finset.Ico 1 4, Real.log (cubicTowerSeq i)
  have hq_cube : ∀ j : ℕ, 1 ≤ j → 1 ≤ cubicTowerSeq j := fun j _ ↦ by
    rw [cubicTowerSeq_apply]
    exact Nat.one_le_pow _ 16 (by omega)
  have hh_cube : (1 : EReal) < logGrowthLiminf cubicTowerSeq := by
    rw [logGrowthLiminf_cubicTowerSeq]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hlog_tend := tendsto_log_atTop_of_one_lt_logGrowthLiminf hq_cube hh_cube
  have hsum_tend : Filter.Tendsto
      (fun j : ℕ ↦ cumLogRatio cubicTowerSeq j + C / Real.log (cubicTowerSeq j))
      Filter.atTop (nhds (1 / 2)) := by
    simpa only [add_zero] using
      tendsto_cumLogRatio_cubicTowerSeq.add (tendsto_const_nhds.div_atTop hlog_tend)
  refine hsum_tend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with j hj
  have hj_eq : earlyCollisionSeq j = cubicTowerSeq j := by
    rw [earlyCollisionSeq_apply]
    split_ifs <;> omega
  have htail_eq :
      (∑ i ∈ Finset.Ico 4 j, Real.log (earlyCollisionSeq i)) =
        ∑ i ∈ Finset.Ico 4 j, Real.log (cubicTowerSeq i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi4 : 4 ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_eq : earlyCollisionSeq i = cubicTowerSeq i := by
      rw [earlyCollisionSeq_apply]
      split_ifs <;> omega
    rw [hi_eq]
  rw [cumLogRatio_def, cumLogRatio_def, hj_eq,
    ← Finset.sum_Ico_consecutive (fun i ↦ Real.log (earlyCollisionSeq i)) (by omega : 1 ≤ 4) hj,
    ← Finset.sum_Ico_consecutive (fun i ↦ Real.log (cubicTowerSeq i)) (by omega : 1 ≤ 4) hj,
    htail_eq]
  dsimp [C]
  ring

/-- Lower cumulative logarithmic ratio $\mathrm{cumLogRatioLiminf} = 1 / 2$ for
`Papers.arxiv_2302_10379.earlyCollisionSeq`. -/
theorem cumLogRatioLiminf_earlyCollisionSeq :
    cumLogRatioLiminf earlyCollisionSeq = 1 / 2 :=
  (cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto tendsto_cumLogRatio_earlyCollisionSeq).1

/-- Upper cumulative logarithmic ratio $\mathrm{cumLogRatioLimsup} = 1 / 2$ for
`Papers.arxiv_2302_10379.earlyCollisionSeq`. -/
theorem cumLogRatioLimsup_earlyCollisionSeq :
    cumLogRatioLimsup earlyCollisionSeq = 1 / 2 :=
  (cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto tendsto_cumLogRatio_earlyCollisionSeq).2

section ErratumBHelpers

private lemma not_distInt_lt_tenth_of_even_mul {q k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {y : ℝ}
    (h1 : Real.distInt ((q : ℝ) * y - 1 / 2) < 1 / 10)
    (h2 : Real.distInt (((2 * k * q : ℕ) : ℝ) * y - 1 / 2) < 1 / 10) : False := by
  obtain ⟨p₁, hp₁⟩ := distInt_lt_iff.mp h1
  obtain ⟨p₂, hp₂⟩ := distInt_lt_iff.mp h2
  let m : ℤ := p₂ - 2 * (k : ℤ) * p₁ - (k : ℤ)
  have hk_nonneg : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  have hk_le : 2 * (k : ℝ) ≤ 4 := by
    have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    linarith
  have hid :
      (m : ℝ) + 1 / 2 =
        2 * (k : ℝ) * ((q : ℝ) * y - 1 / 2 - (p₁ : ℝ)) -
          (((2 * k * q : ℕ) : ℝ) * y - 1 / 2 - (p₂ : ℝ)) := by
    dsimp [m]
    push_cast
    ring
  have habs : |(m : ℝ) + 1 / 2| < 1 / 2 := by
    rw [hid]
    calc |2 * (k : ℝ) * ((q : ℝ) * y - 1 / 2 - (p₁ : ℝ)) -
            (((2 * k * q : ℕ) : ℝ) * y - 1 / 2 - (p₂ : ℝ))|
        ≤ |2 * (k : ℝ) * ((q : ℝ) * y - 1 / 2 - (p₁ : ℝ))| +
            |((2 * k * q : ℕ) : ℝ) * y - 1 / 2 - (p₂ : ℝ)| := abs_sub _ _
      _ = 2 * (k : ℝ) * |(q : ℝ) * y - 1 / 2 - (p₁ : ℝ)| +
            |((2 * k * q : ℕ) : ℝ) * y - 1 / 2 - (p₂ : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hk_nonneg]
      _ < 4 * (1 / 10) + 1 / 10 := by nlinarith [abs_nonneg ((q : ℝ) * y - 1 / 2 - (p₁ : ℝ))]
      _ = 1 / 2 := by norm_num
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith)
  have hm_lt : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
  omega

private lemma lt_tenth_or_lt_tenth_of_mul_lt {a b : ℝ}
    (hab : a * b < 1 / 100) : a < 1 / 10 ∨ b < 1 / 10 := by
  by_contra h
  push Not at h
  nlinarith

private lemma stage_coord_lt_tenth_of_mem_multShrinkingSet
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ multShrinkingSet 2 earlyCollisionSeq halfShiftPair 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hq100 : 100 ≤ earlyCollisionSeq j) :
    Real.distInt ((earlyCollisionSeq j : ℝ) * x 0 - 1 / 2) < 1 / 10 ∨
      Real.distInt ((earlyCollisionSeq j : ℝ) * x 1 - 1 / 2) < 1 / 10 := by
  have hprod := (mem_multShrinkingSet.mp hx).2 j hj1
  rw [Fin.prod_univ_two, halfShiftPair_apply, halfShiftPair_apply] at hprod
  have hrpow_le : (earlyCollisionSeq j : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 100 := by
    have hle : (earlyCollisionSeq j : ℝ) ^ (-(1 : ℝ)) ≤ (100 : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hq100) (by norm_num)
    exact hle.trans_eq (by norm_num)
  exact lt_tenth_or_lt_tenth_of_mul_lt (hprod.trans_le hrpow_le)

end ErratumBHelpers

/-- In dimension $d = 2$ with $\tau = 1$, $\boldsymbol{\theta} = (1 / 2, 1 / 2)$, and
$q = \mathrm{earlyCollisionSeq}$, the multiplicative shrinking set
$\mathcal{M}_2^{(1/2, 1/2)}(1)$ is empty by three-stage pigeonhole and parity collision. -/
theorem multShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty :
    multShrinkingSet 2 earlyCollisionSeq halfShiftPair 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have h1 := stage_coord_lt_tenth_of_mem_multShrinkingSet hx (j := 1) le_rfl (by decide)
  have h2 := stage_coord_lt_tenth_of_mem_multShrinkingSet hx (j := 2) (by omega) (by decide)
  have h3 := stage_coord_lt_tenth_of_mem_multShrinkingSet hx (j := 3) (by omega) (by decide)
  have hq1 : earlyCollisionSeq 1 = 100 := by decide
  have hq2 : earlyCollisionSeq 2 = 200 := by decide
  have hq3 : earlyCollisionSeq 3 = 400 := by decide
  rw [hq1] at h1
  rw [hq2] at h2
  rw [hq3] at h3
  rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
  · exact not_distInt_lt_tenth_of_even_mul (q := 100) (k := 1) le_rfl (by omega) h10 h20
  · rcases h3 with h30 | h31
    · exact not_distInt_lt_tenth_of_even_mul (q := 100) (k := 2) (by omega) le_rfl h10 h30
    · exact not_distInt_lt_tenth_of_even_mul (q := 200) (k := 1) le_rfl (by omega) h21 h31
  · rcases h3 with h30 | h31
    · exact not_distInt_lt_tenth_of_even_mul (q := 200) (k := 1) le_rfl (by omega) h20 h30
    · exact not_distInt_lt_tenth_of_even_mul (q := 100) (k := 2) (by omega) le_rfl h11 h31
  · exact not_distInt_lt_tenth_of_even_mul (q := 100) (k := 1) le_rfl (by omega) h11 h21

/-- In dimension $d = 2$ with $\tau = 1$, $\boldsymbol{\theta} = (1 / 2, 1 / 2)$, and
$q = \mathrm{earlyCollisionSeq}$, the simultaneous inhomogeneous shrinking set
$\Lambda_2^{(1/2, 1/2)}(1)$ is empty. -/
theorem expShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty :
    expShrinkingSet 2 earlyCollisionSeq halfShiftPair 1 = ∅ :=
  Set.eq_empty_of_subset (expShrinkingSet_subset_multShrinkingSet (by omega : 1 ≤ 2))
    multShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty

/-- In dimension $d = 1$ with $\tau = 1$, $\theta = 1 / 2$, and
$q = \mathrm{earlyCollisionSeq}$, the inhomogeneous shrinking set $\Lambda_1^{1/2}(1)$ is empty. -/
theorem expShrinkingSet_one_earlyCollisionSeq_halfShiftSingle_eq_empty :
    expShrinkingSet 1 earlyCollisionSeq halfShiftSingle 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have h1 := (mem_expShrinkingSet.mp hx).2 1 le_rfl 0
  have h2 := (mem_expShrinkingSet.mp hx).2 2 (by omega) 0
  have hq1 : earlyCollisionSeq 1 = 100 := by decide
  have hq2 : earlyCollisionSeq 2 = 200 := by decide
  rw [hq1, halfShiftSingle_apply] at h1
  rw [hq2, halfShiftSingle_apply] at h2
  have h1' : Real.distInt ((100 : ℝ) * x 0 - 1 / 2) < 1 / 10 :=
    h1.trans_le (by norm_num)
  have h2' : Real.distInt (((2 * 1 * 100 : ℕ) : ℝ) * x 0 - 1 / 2) < 1 / 10 := by
    simpa only [Nat.reduceMul] using h2.trans_le (by norm_num)
  exact not_distInt_lt_tenth_of_even_mul (q := 100) (k := 1) le_rfl (by omega) h1' h2'

/-- Disproof of the unseparated inhomogeneous Hausdorff dimension formula for
$\Lambda_2^{(1/2, 1/2)}(1)$ under both `cumLogRatioLiminf` and `cumLogRatioLimsup`:
$\dim_H(\Lambda_2^{(1/2, 1/2)}(1)) = 0 \ne 1 / 2$. -/
theorem dimH_expShrinkingSet_two_earlyCollisionSeq_ne_formula :
    dimH (expShrinkingSet 2 earlyCollisionSeq halfShiftPair 1) ≠
        ENNReal.ofReal
          (((2 : ℕ) : ℝ) * (1 - (1 : ℝ) * cumLogRatioLiminf earlyCollisionSeq) /
            ((1 : ℝ) + 1)) ∧
      dimH (expShrinkingSet 2 earlyCollisionSeq halfShiftPair 1) ≠
        ENNReal.ofReal
          (((2 : ℕ) : ℝ) * (1 - (1 : ℝ) * cumLogRatioLimsup earlyCollisionSeq) /
            ((1 : ℝ) + 1)) := by
  rw [expShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty, dimH_empty,
    cumLogRatioLiminf_earlyCollisionSeq, cumLogRatioLimsup_earlyCollisionSeq]
  have hne : (0 : ENNReal) ≠
      ENNReal.ofReal (((2 : ℕ) : ℝ) * (1 - (1 : ℝ) * (1 / 2)) / ((1 : ℝ) + 1)) :=
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne
  exact ⟨hne, hne⟩

/-- Disproof of the unseparated inhomogeneous Hausdorff dimension lower bound for
$\mathcal{M}_2^{(1/2, 1/2)}(1)$ under both `cumLogRatioLiminf` and `cumLogRatioLimsup`:
$\dim_H(\mathcal{M}_2^{(1/2, 1/2)}(1)) = 0 < 5 / 4$. -/
theorem not_lower_bound_le_dimH_multShrinkingSet_two_earlyCollisionSeq :
    ¬ (ENNReal.ofReal
          (((2 : ℕ) : ℝ) - 1 +
            (1 - (1 : ℝ) * cumLogRatioLiminf earlyCollisionSeq) / ((1 : ℝ) + 1)) ≤
        dimH (multShrinkingSet 2 earlyCollisionSeq halfShiftPair 1)) ∧
      ¬ (ENNReal.ofReal
          (((2 : ℕ) : ℝ) - 1 +
            (1 - (1 : ℝ) * cumLogRatioLimsup earlyCollisionSeq) / ((1 : ℝ) + 1)) ≤
        dimH (multShrinkingSet 2 earlyCollisionSeq halfShiftPair 1)) := by
  rw [multShrinkingSet_two_earlyCollisionSeq_halfShiftPair_eq_empty, dimH_empty,
    cumLogRatioLiminf_earlyCollisionSeq, cumLogRatioLimsup_earlyCollisionSeq]
  have hnot : ¬ (ENNReal.ofReal
      (((2 : ℕ) : ℝ) - 1 + (1 - (1 : ℝ) * (1 / 2)) / ((1 : ℝ) + 1)) ≤ 0) :=
    not_le_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  exact ⟨hnot, hnot⟩

/-! ### Erratum C: Sharpness of the omitted $8 < q_1^\tau$ threshold in the critical regime -/

/-- Constant denominator sequence $q_j = 8$, sitting at the exact boundary $q_1^\tau = 8$ for
$\tau = 1$ of the critical-regime condition $8 < q_1^\tau$. -/
def constEightSeq : ℕ → ℕ :=
  fun _ ↦ 8

/-- Definitional equality for `Papers.arxiv_2302_10379.constEightSeq`. -/
theorem constEightSeq_def :
    constEightSeq = fun _ ↦ 8 := rfl

/-- Evaluation formula for `Papers.arxiv_2302_10379.constEightSeq`. -/
@[simp, grind =]
theorem constEightSeq_apply (j : ℕ) :
    constEightSeq j = 8 := rfl

/-- At $\tau = 1$, `Papers.arxiv_2302_10379.constEightSeq` satisfies the two-sided critical step
recurrence $\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for every
$j \ge 1$. -/
theorem critical_step_bounds_constEightSeq :
    ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (constEightSeq j : ℝ) ^ ((1 : ℝ) + 1) ≤ (constEightSeq (j + 1) : ℝ) ∧
        (constEightSeq (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (constEightSeq j : ℝ) ^ ((1 : ℝ) + 1) := by
  intro j _
  rw [constEightSeq_apply, constEightSeq_apply]
  norm_num

/-- Because $q_j = 8$ is constant, its consecutive logarithmic growth exponent equals $1$. -/
theorem logGrowthLiminf_constEightSeq :
    logGrowthLiminf constEightSeq = 1 := by
  rw [logGrowthLiminf_def]
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have heq :
      (fun j : ℕ ↦ ((Real.log (constEightSeq (j + 1)) / Real.log (constEightSeq j) : ℝ) : EReal)) =
        fun _ : ℕ ↦ (1 : EReal) := by
    ext j
    rw [constEightSeq_apply, constEightSeq_apply, Nat.cast_ofNat, div_self hlog8.ne', EReal.coe_one]
  rw [heq, Filter.liminf_const]

/-- Without the initial threshold $8 < q_1^\tau$, the critical step bounds fail to force
$\mathrm{logGrowthLiminf}(q) = 1 + \tau$ at $\tau = 1$. -/
theorem logGrowthLiminf_constEightSeq_ne :
    logGrowthLiminf constEightSeq ≠ (((1 : ℝ) + 1 : ℝ) : EReal) := by
  rw [logGrowthLiminf_constEightSeq]
  intro heq
  have hreal : (1 : ℝ) = (1 : ℝ) + 1 := EReal.coe_eq_coe_iff.mp heq
  norm_num at hreal

/-- At the boundary $q_1^\tau = 8$ ($q_j = 8$, $\tau = 1$, $\boldsymbol{\theta} = \mathbf{0}$,
$d = 1$), the set $\Lambda_1^{\mathbf{0}}(1)$ contains an open ball around $1 / 128$ and therefore
has full Hausdorff dimension $1$. -/
theorem dimH_expShrinkingSet_one_constEightSeq_zero :
    dimH (expShrinkingSet 1 constEightSeq 0 1) = 1 := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 128 : ℝ)
  have hball : Metric.ball c (1 / 128) ⊆ expShrinkingSet 1 constEightSeq 0 1 := by
    intro x hx
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg,
      Real.dist_eq] at hx
    have hc0 : c 0 = 1 / 128 := rfl
    rw [hc0] at hx
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
    have hx_pos : 0 < x 0 := by linarith
    have hx_lt : x 0 < 1 / 64 := by linarith
    refine mem_expShrinkingSet.mpr ⟨mem_unitHalfOpenCube.mpr fun i ↦ ?_, fun j _ i ↦ ?_⟩
    · rw [Subsingleton.elim i 0]
      exact ⟨hx_pos.le, by linarith⟩
    · rw [Subsingleton.elim i 0, constEightSeq_apply]
      have hzero : (8 : ℝ) * x 0 - (0 : EuclideanSpace ℝ (Fin 1)) 0 = (8 : ℝ) * x 0 := by simp
      have hrpow : (8 : ℝ) ^ (-(1 : ℝ)) = 1 / 8 := by norm_num
      rw [Nat.cast_ofNat, hzero, hrpow]
      calc Real.distInt ((8 : ℝ) * x 0)
          ≤ |(8 : ℝ) * x 0 - (0 : ℤ)| := Real.distInt_le_abs_sub_int _ 0
        _ = (8 : ℝ) * x 0 := by
            rw [Int.cast_zero, sub_zero, abs_of_pos (by linarith)]
        _ < 1 / 8 := by linarith
  have hnhds : expShrinkingSet 1 constEightSeq 0 1 ∈ nhds c :=
    Metric.mem_nhds_iff.mpr ⟨1 / 128, by norm_num, hball⟩
  rw [Real.dimH_of_mem_nhds hnhds, finrank_euclideanSpace_fin, Nat.cast_one]

/-- At the boundary $q_1^\tau = 8$ ($q_j = 8$, $\tau = 1$), the homogeneous set
$\Lambda_1^{\mathbf{0}}(1)$ is infinite, refuting finiteness without $8 < q_1^\tau$. -/
theorem infinite_expShrinkingSet_one_constEightSeq_zero :
    (expShrinkingSet 1 constEightSeq 0 1).Infinite := by
  intro hfin
  have hzero : dimH (expShrinkingSet 1 constEightSeq 0 1) = 0 := hfin.dimH_zero
  rw [dimH_expShrinkingSet_one_constEightSeq_zero] at hzero
  exact one_ne_zero hzero

end Papers.arxiv_2302_10379
