/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazio Pinti, Assad A. Oberai, "A few-shot
   graph Laplacian-based approach for improving the accuracy of low-fidelity data",
   arXiv:2304.04862 (v1), https://arxiv.org/abs/2304.04862. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04862.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical M-Cluster Problem and Regularization Limit

Formalization of Property 3 and Appendix C (`appx_canonical`) of Pinti and Oberai
(`arXiv:2304.04862v1`): consistency on $M$ clusters with rigid translations
$\bm{\delta}^{1}, \dots, \bm{\delta}^{M}$ and one high-fidelity anchor per cluster.

## Main declarations

- Ansatz: `clusterEigenfun`, `diagonalAlpha`, `gamma`, `clusterBias`, `canonicalResidualSumSq`,
  `canonicalObj`, `alphaChoice` (in `Papers.arxiv_2304_04862`).
- Closed forms & losses: `auxFunction_clusterEigenfun_diagonalAlpha`,
  `influenceFunction_clusterEigenfun_diagonalAlpha`, `biFidelityPoint_sub_high_cluster`,
  `dataMisfitLoss_cluster`, `spectralRegLoss_diagonalAlpha_zero`,
  `regLoss_clusterEigenfun_zero`, `totalObjective_spectral_cluster`,
  `dataMisfitLoss_add_spectralRegLoss_cluster`.
- Derivatives & limits (standard Lean axioms): `hasDerivAt_gamma`, `hasDerivAt_canonicalObj`,
  `deriv_canonicalObj_eq_zero_iff`, `gamma_alphaChoice`, `dataMisfitLoss_alphaChoice_isBigO`,
  `tendsto_dataMisfitLoss_alphaChoice`, `tendsto_spectralRegLoss_alphaChoice_atTop`,
  `tendsto_omega_mul_spectralRegLoss_alphaChoice`,
  `norm_biFidelityPoint_sub_alphaChoice_sub_isBigO`, `gamma_alphaChoice_div_sqrt_sub_one_isBigO`,
  `tendsto_biFidelityPoint_cluster_alphaChoice`, `exists_isMinOn_canonicalObj`,
  `tendsto_canonicalObj_min_zero`, `tendsto_biFidelityPoint_cluster_min`,
  `tendsto_biFidelityPoint_cluster_totalObjective_min`.

## Source correspondence

Compiled `templateArxiv.tex` (`arXiv:2304.04862v1`): Property 3
(Section 4, line 226) and Appendix C (`appx_canonical`, lines 616--710, `fig:canonical_problem`).

## Formalization notes

1. Eq. (37), lines 685--687 drops $\gamma$: differentiating $\gamma^2$ gives
   $2\gamma^2((M-1)\gamma-1)\sum_i \frac{\|\bm{b}^i\|^2}{M} + \omega\frac{\alpha}{M} = 0$
   (`deriv_canonicalObj_eq_zero_iff`).
2. Line 693 claims $\mathsf{J}_{\mathrm{reg}}(\alpha) = O(\omega^2\ln^2\omega) \to 0$, whereas
   $\mathsf{J}_{\mathrm{reg}}(\alpha) = \frac{(\ln\omega)^2}{16M} \to +\infty$
   (`tendsto_spectralRegLoss_alphaChoice_atTop`); $\omega\mathsf{J}_{\mathrm{reg}}(\alpha) =
   O(\omega\ln^2\omega) \to 0$.
3. Eq. (39), lines 706--708 writes
   $\|\bm{w}^i - \bm{u}^i\| = \|\bm{b}^{C(i)}\|\omega^{1/2}(1 + O(\omega))$, whereas
   $\gamma_M(\alpha(\omega))/\omega^{1/2} - 1 = O(\omega^{1/2})$ for $M \ge 2$
   (`gamma_alphaChoice_div_sqrt_sub_one_isBigO`), while the additive error is $O(\omega)$
   (`norm_biFidelityPoint_sub_alphaChoice_sub_isBigO`).
-/

public section
namespace Papers.arxiv_2304_04862

open Filter
open scoped Topology

/-! ### 1. Cluster Ansatz Definitions and Basic Properties of `gamma` -/

/-- Cluster indicator eigenfunction taking value $1$ on cluster $j$ and $-1$ elsewhere. -/
def clusterEigenfun {NBar M : ℕ} (C : Fin NBar → Fin M) (j : Fin M) (i : Fin NBar) : ℝ :=
  if C i = j then 1 else -1

/-- Definitional expansion of `clusterEigenfun`. -/
lemma clusterEigenfun_def {NBar M : ℕ} (C : Fin NBar → Fin M) :
    clusterEigenfun C = fun j i ↦ if C i = j then 1 else -1 := by ext j i; rw [clusterEigenfun]

/-- Pointwise evaluation of `clusterEigenfun`. -/
@[simp, grind =]
lemma clusterEigenfun_apply {NBar M : ℕ} (C : Fin NBar → Fin M) (j : Fin M) (i : Fin NBar) :
    clusterEigenfun C j i = if C i = j then 1 else -1 := by rw [clusterEigenfun]

/-- Diagonal coefficient matrix $\alpha_{jm} = \alpha \delta_{jm}$. -/
def diagonalAlpha {M : ℕ} (α : ℝ) (j m : Fin M) : ℝ := if j = m then α else 0

/-- Definitional expansion of `diagonalAlpha`. -/
lemma diagonalAlpha_def {M : ℕ} (α : ℝ) :
    diagonalAlpha (M := M) α = fun j m ↦ if j = m then α else 0 := by ext j m; rw [diagonalAlpha]

/-- Pointwise evaluation of `diagonalAlpha`. -/
@[simp, grind =]
lemma diagonalAlpha_apply {M : ℕ} (α : ℝ) (j m : Fin M) :
    diagonalAlpha α j m = if j = m then α else 0 := by rw [diagonalAlpha]

/-- Softmax leakage factor $\gamma_M(\alpha) = \frac{\exp(-2\alpha)}{1 + (M-1)\exp(-2\alpha)}$. -/
noncomputable def gamma (M : ℕ) (α : ℝ) : ℝ :=
  Real.exp (-2 * α) / (1 + ((M : ℝ) - 1) * Real.exp (-2 * α))

/-- Definitional expansion of `gamma`. -/
lemma gamma_def (M : ℕ) : gamma M = fun α ↦ Real.exp (-2 * α) /
    (1 + ((M : ℝ) - 1) * Real.exp (-2 * α)) := by ext α; rw [gamma]

/-- Pointwise evaluation of `gamma`. -/
@[simp, grind =]
lemma gamma_apply (M : ℕ) (α : ℝ) : gamma M α = Real.exp (-2 * α) /
    (1 + ((M : ℝ) - 1) * Real.exp (-2 * α)) := by rw [gamma]

/-- Cluster bias vector $\bm{b}^k = -(M - 1)\bm{\delta}^k + \sum_{j \ne k} \bm{\delta}^j$. -/
noncomputable def clusterBias {M D : ℕ} (δ : Fin M → EuclideanSpace ℝ (Fin D)) (k : Fin M) :
    EuclideanSpace ℝ (Fin D) := -(((M : ℝ) - 1) • δ k) + ∑ j ∈ Finset.univ.erase k, δ j

/-- Definitional expansion of `clusterBias`. -/
lemma clusterBias_def {M D : ℕ} (δ : Fin M → EuclideanSpace ℝ (Fin D)) : clusterBias δ =
    fun k ↦ -(((M : ℝ) - 1) • δ k) + ∑ j ∈ Finset.univ.erase k, δ j := by ext k; rw [clusterBias]

/-- Pointwise evaluation of `clusterBias`. -/
@[simp, grind =]
lemma clusterBias_apply {M D : ℕ} (δ : Fin M → EuclideanSpace ℝ (Fin D)) (k : Fin M) :
    clusterBias δ k = -(((M : ℝ) - 1) • δ k) + ∑ j ∈ Finset.univ.erase k, δ j := by
  rw [clusterBias]

/-- Normalized average squared norm $\frac{1}{M} \sum_{i=1}^{M} \|\bm{b}^i\|_2^2$. -/
noncomputable def canonicalResidualSumSq {M D : ℕ} (δ : Fin M → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (∑ i : Fin M, ‖clusterBias δ i‖ ^ 2) / (M : ℝ)

/-- Definitional expansion of `canonicalResidualSumSq`. -/
lemma canonicalResidualSumSq_def {M D : ℕ} (δ : Fin M → EuclideanSpace ℝ (Fin D)) :
    canonicalResidualSumSq δ = (∑ i : Fin M, ‖clusterBias δ i‖ ^ 2) / (M : ℝ) := by
  rw [canonicalResidualSumSq]

/-- Reduced scalar objective $\mathsf{J}(\alpha) = \gamma_M(\alpha)^2 C_{\mathrm{sum}} +
\omega \frac{\alpha^2}{M}$. -/
noncomputable def canonicalObj (M : ℕ) (Csum ω α : ℝ) : ℝ :=
  (gamma M α) ^ 2 * Csum + ω * (α ^ 2 / (M : ℝ))

/-- Definitional expansion of `canonicalObj`. -/
lemma canonicalObj_def (M : ℕ) (Csum ω : ℝ) : canonicalObj M Csum ω =
    fun α ↦ (gamma M α) ^ 2 * Csum + ω * (α ^ 2 / (M : ℝ)) := by ext α; rw [canonicalObj]

/-- Pointwise evaluation of `canonicalObj`. -/
@[simp, grind =]
lemma canonicalObj_apply (M : ℕ) (Csum ω α : ℝ) : canonicalObj M Csum ω α =
    (gamma M α) ^ 2 * Csum + ω * (α ^ 2 / (M : ℝ)) := by rw [canonicalObj]

/-- Asymptotic diagonal parameter choice $\alpha(\omega) = -\frac{1}{4}\ln \omega$. -/
noncomputable def alphaChoice (ω : ℝ) : ℝ := -Real.log ω / 4

/-- Definitional expansion of `alphaChoice`. -/
lemma alphaChoice_def : alphaChoice = fun ω ↦ -Real.log ω / 4 := by ext ω; rw [alphaChoice]

/-- Pointwise evaluation of `alphaChoice`. -/
@[simp, grind =]
lemma alphaChoice_apply (ω : ℝ) : alphaChoice ω = -Real.log ω / 4 := by rw [alphaChoice]

private lemma pred_nonneg {M : ℕ} (hM : 1 ≤ M) : (0 : ℝ) ≤ (M : ℝ) - 1 :=
  sub_nonneg.mpr (by exact_mod_cast hM)

private lemma one_le_gamma_denom {M : ℕ} (hM : 1 ≤ M) (α : ℝ) :
    1 ≤ 1 + ((M : ℝ) - 1) * Real.exp (-2 * α) :=
  le_add_of_nonneg_right (mul_nonneg (pred_nonneg hM) (Real.exp_nonneg _))

private lemma gamma_denom_pos {M : ℕ} (hM : 1 ≤ M) (α : ℝ) :
    0 < 1 + ((M : ℝ) - 1) * Real.exp (-2 * α) :=
  lt_of_lt_of_le zero_lt_one (one_le_gamma_denom hM α)

private lemma one_sub_pred_mul_div_eq (M e : ℝ) (hd : 1 + (M - 1) * e ≠ 0) :
    1 - (M - 1) * (e / (1 + (M - 1) * e)) = 1 / (1 + (M - 1) * e) := by field_simp [hd]; ring

private lemma inv_denom_sub_one_alg (M e : ℝ) (hd : 1 + (M - 1) * e ≠ 0) :
    1 / (1 + (M - 1) * e) - 1 = -((M - 1) * (e / (1 + (M - 1) * e))) := by field_simp [hd]; ring

private lemma gamma_deriv_alg (M e : ℝ) (hd : 1 + (M - 1) * e ≠ 0) :
    2 * (e / (1 + (M - 1) * e)) * ((M - 1) * (e / (1 + (M - 1) * e)) - 1) =
      (e * -2 * (1 + (M - 1) * e) - e * ((M - 1) * (e * -2))) / (1 + (M - 1) * e) ^ 2 := by
  rw [show (M - 1) * (e / (1 + (M - 1) * e)) - 1 = -(1 / (1 + (M - 1) * e)) by
    rw [← one_sub_pred_mul_div_eq M e hd]; ring, mul_neg, mul_div_assoc' 2, div_mul_div_comm,
    ← sq, ← neg_div]; congr 1; ring

private lemma gamma_inv_alg (M e : ℝ) (hd : 1 + (M - 1) * e ≠ 0) :
    (e / (1 + (M - 1) * e)) / (1 - (M - 1) * (e / (1 + (M - 1) * e))) = e := by
  rw [one_sub_pred_mul_div_eq M e hd, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hd]

/-- For $M \ge 1$, the leakage factor $\gamma_M(\alpha)$ is strictly positive. -/
theorem gamma_pos {M : ℕ} (hM : 1 ≤ M) (α : ℝ) : 0 < gamma M α :=
  by rw [gamma_apply]; exact div_pos (Real.exp_pos _) (gamma_denom_pos hM α)

/-- For $M \ge 1$, $1 - (M - 1)\gamma_M(\alpha) > 0$. -/
theorem one_sub_pred_mul_gamma_pos {M : ℕ} (hM : 1 ≤ M) (α : ℝ) :
    0 < 1 - ((M : ℝ) - 1) * gamma M α := by
  have hd := gamma_denom_pos hM α
  rw [gamma_apply, one_sub_pred_mul_div_eq (M : ℝ) (Real.exp (-2 * α)) hd.ne']
  exact div_pos one_pos hd

/-- For $M \ge 2$, $\gamma_M(\alpha) < (M - 1)^{-1}$ for all $\alpha \in \mathbb{R}$. -/
theorem gamma_lt_inv_pred {M : ℕ} (hM : 2 ≤ M) (α : ℝ) : gamma M α < 1 / ((M : ℝ) - 1) := by
  rw [lt_div_iff₀ (sub_pos.mpr (by exact_mod_cast (by omega : 1 < M)))]
  linarith [one_sub_pred_mul_gamma_pos (by omega : 1 ≤ M) α]

/-- For $M \ge 1$ and $\alpha \ge 0$, $\gamma_M(\alpha) \le 1$. -/
theorem gamma_le_one {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hα : 0 ≤ α) : gamma M α ≤ 1 := by
  rw [gamma_apply]; exact (div_le_one (gamma_denom_pos hM α)).mpr
    ((Real.exp_le_one_iff.mpr (by linarith)).trans (one_le_gamma_denom hM α))

/-- For $M \ge 2$, $\gamma_M(\alpha) < 1$ for every $\alpha \in \mathbb{R}$. -/
theorem gamma_lt_one {M : ℕ} (hM : 2 ≤ M) (α : ℝ) : gamma M α < 1 := by
  rw [gamma_apply, div_lt_one (gamma_denom_pos (by omega) α)]
  linarith [le_mul_of_one_le_left (Real.exp_nonneg (-2 * α))
    (le_sub_iff_add_le.mpr (by exact_mod_cast hM) : (1 : ℝ) ≤ (M : ℝ) - 1)]

/-- As $\alpha \to +\infty$, $\gamma_M(\alpha) \to 0$ whenever $M \ge 1$. -/
theorem tendsto_gamma_atTop {M : ℕ} (hM : 1 ≤ M) : Tendsto (gamma M) atTop (𝓝 0) := by
  have hexp : Tendsto (fun α : ℝ ↦ Real.exp (-2 * α)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun α ↦ (gamma_pos hM α).le) fun α ↦ ?_
  rw [gamma_apply]; exact div_le_self (Real.exp_nonneg _) (one_le_gamma_denom hM α)

/-! ### 2. Closed-Form Cluster Formulas and Bi-Fidelity Residual -/

private lemma ite_eq_zero_of_ne {α : Type*} {p : Prop} [Decidable p] {a : α} [Zero α] (h : ¬p) :
    (if p then a else 0) = 0 := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Closed-form auxiliary functions $v_i^{(j)}(\alpha \bm{I}) = \pm \alpha$. -/
theorem auxFunction_clusterEigenfun_diagonalAlpha {NBar M : ℕ} (C : Fin NBar → Fin M)
    (α : ℝ) (j : Fin M) (i : Fin NBar) :
    auxFunction (clusterEigenfun C) (diagonalAlpha α) j i = if C i = j then α else -α := by
  rw [auxFunction_def]; simp only [diagonalAlpha_apply, clusterEigenfun_apply]
  rw [show (∑ m : Fin M, (if j = m then α else 0) * (if C i = m then (1 : ℝ) else -1)) =
      ∑ m : Fin M, if m = j then (if C i = j then α else -α) else 0 from
    Finset.sum_congr rfl fun m _ ↦ if hm : m = j then by subst hm; simp else by
      rw [ite_eq_zero_of_ne (Ne.symm hm), ite_eq_zero_of_ne hm, zero_mul],
    Finset.sum_ite_eq']; simp

/-- Closed-form softmax influence functions $\psi_i^{(j)}$ on $M$ clusters. -/
theorem influenceFunction_clusterEigenfun_diagonalAlpha {NBar M : ℕ} [NeZero M]
    (C : Fin NBar → Fin M) (α : ℝ) (j : Fin M) (i : Fin NBar) :
    influenceFunction (clusterEigenfun C) (diagonalAlpha α) j i =
      if C i = j then 1 / (1 + ((M : ℝ) - 1) * Real.exp (-2 * α)) else gamma M α := by
  rw [influenceFunction_eq_exp_div]; simp_rw [auxFunction_clusterEigenfun_diagonalAlpha]
  have hsum : (∑ k : Fin M, Real.exp (if C i = k then α else -α)) =
      Real.exp α + ((M : ℝ) - 1) * Real.exp (-α) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (C i)), Finset.sum_congr rfl
      fun k hk ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hk)]]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub NeZero.one_le]
    norm_num
  have hden : (Real.exp α + ((M : ℝ) - 1) * Real.exp (-α)) * Real.exp (-α) =
      1 + ((M : ℝ) - 1) * Real.exp (-2 * α) := by
    rw [add_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      show -α + -α = -2 * α by ring]
  rw [hsum]
  by_cases hCij : C i = j
  · simp only [hCij, ↓reduceIte]
    rw [← mul_div_mul_right (Real.exp α) _ (Real.exp_ne_zero _), hden, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero]
  · simp only [hCij, ↓reduceIte, gamma_apply]
    rw [← mul_div_mul_right (Real.exp (-α)) _ (Real.exp_ne_zero _), hden, ← Real.exp_add,
      show -α + -α = -2 * α by ring]

/-- Exact bi-fidelity residual $\bm{w}^i(\alpha) - \bm{u}^i = \gamma_M(\alpha)\bm{b}^{C(i)}$ for
every data point $i$ under rigid cluster translations. -/
theorem biFidelityPoint_sub_high_cluster {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i)))
    (α : ℝ) (i : Fin NBar) :
    biFidelityPoint uBar uHigh hM (clusterEigenfun C) (diagonalAlpha α) i - (uBar i + δ (C i)) =
      gamma M α • clusterBias δ (C i) := by
  rw [biFidelityPoint_def]
  simp_rw [fun j : Fin M ↦
    show uHigh j - uBar (Fin.castLE hM j) = δ j by rw [hHigh j, hC j]; abel]
  have hother : (∑ j ∈ Finset.univ.erase (C i),
        influenceFunction (clusterEigenfun C) (diagonalAlpha α) j i • δ j) =
      gamma M α • ∑ j ∈ Finset.univ.erase (C i), δ j := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [influenceFunction_clusterEigenfun_diagonalAlpha]; simp [(Finset.ne_of_mem_erase hj).symm]
  have hinv : 1 / (1 + ((M : ℝ) - 1) * Real.exp (-2 * α)) - 1 =
      -(((M : ℝ) - 1) * gamma M α) := by
    rw [gamma_apply]
    exact inv_denom_sub_one_alg (M : ℝ) (Real.exp (-2 * α)) (gamma_denom_pos NeZero.one_le α).ne'
  rw [add_sub_add_left_eq_sub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (C i)),
    influenceFunction_clusterEigenfun_diagonalAlpha]
  simp only [↓reduceIte, hother]
  rw [show (1 / (1 + ((M : ℝ) - 1) * Real.exp (-2 * α))) • δ (C i) +
      gamma M α • ∑ j ∈ Finset.univ.erase (C i), δ j - δ (C i) =
      (1 / (1 + ((M : ℝ) - 1) * Real.exp (-2 * α)) - 1) • δ (C i) +
      gamma M α • ∑ j ∈ Finset.univ.erase (C i), δ j by rw [sub_smul, one_smul]; abel,
    hinv, clusterBias_apply, smul_add, smul_neg, smul_smul, mul_comm (gamma M α), neg_smul]

/-! ### 3. Loss Reductions on the Canonical Cluster Problem -/

/-- Exact data misfit loss on the canonical $M$-cluster problem. -/
theorem dataMisfitLoss_cluster {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i))) (α : ℝ) :
    dataMisfitLoss uBar uHigh hM (clusterEigenfun C) (diagonalAlpha α) =
      (gamma M α) ^ 2 * canonicalResidualSumSq δ := by
  rw [dataMisfitLoss_def, canonicalResidualSumSq_def]
  have hterm : ∀ i : Fin M,
      ‖biFidelityPoint uBar uHigh hM (clusterEigenfun C) (diagonalAlpha α) (Fin.castLE hM i) -
          uHigh i‖ ^ 2 = (gamma M α) ^ 2 * ‖clusterBias δ i‖ ^ 2 := fun i ↦ by
    have hi := biFidelityPoint_sub_high_cluster hM uBar uHigh C δ hC hHigh α (Fin.castLE hM i)
    rw [← hHigh i, hC i] at hi
    rw [hi, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Spectral regularization loss under zero eigenvalues and the diagonal ansatz. -/
theorem spectralRegLoss_diagonalAlpha_zero {M : ℕ} [NeZero M] (τ α : ℝ) :
    spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) α) = α ^ 2 / (M : ℝ) := by
  rw [spectralRegLoss_def]
  have hinner : ∀ j : Fin M,
      (∑ m : Fin M, (diagonalAlpha α j m) ^ 2 * (1 + (0 : ℝ) / τ) ^ 2) = α ^ 2 := fun j ↦ by
    simp only [diagonalAlpha_apply, zero_div, add_zero, one_pow, mul_one]
    rw [show (∑ m : Fin M, (if j = m then α else 0) ^ 2) =
        ∑ m : Fin M, if m = j then α ^ 2 else 0 from
      Finset.sum_congr rfl fun m _ ↦ if hm : m = j then by subst hm; simp else by
        rw [ite_eq_zero_of_ne (Ne.symm hm), ite_eq_zero_of_ne hm, sq, mul_zero],
      Finset.sum_ite_eq']; simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M)]

/-- Exact finite-sample regularization loss when the $\pm 1$ cluster indicators lie in
$\ker \bm{L}$: $\mathsf{J}_{\mathrm{reg}}(\alpha) = \bar{N}\frac{\alpha^2}{M}$, reflecting
unnormalized $\ell_2$ inner products $\|\bm{\phi}^{(j)}\|_2^2 = \bar{N}$ vs. $L^2$-normalized
inner products. -/
theorem regLoss_clusterEigenfun_zero {NBar M : ℕ} [NeZero M]
    {L : Matrix (Fin NBar) (Fin NBar) ℝ} {τ : ℝ} (hτ : τ ≠ 0)
    {C : Fin NBar → Fin M} (hker : ∀ j : Fin M, L.mulVec (clusterEigenfun C j) = 0) (α : ℝ) :
    regLoss L τ (clusterEigenfun C) (diagonalAlpha α) = (NBar : ℝ) * (α ^ 2 / (M : ℝ)) := by
  rw [regLoss_def]
  have haux : ∀ j : Fin M,
      auxFunction (clusterEigenfun C) (diagonalAlpha α) j = α • clusterEigenfun C j := fun j ↦ by
    ext i; rw [auxFunction_clusterEigenfun_diagonalAlpha, Pi.smul_apply, smul_eq_mul,
      clusterEigenfun_apply]; split_ifs <;> ring
  have hquad : ∀ j : Fin M, (auxFunction (clusterEigenfun C) (diagonalAlpha α) j) ⬝ᵥ
      (((L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)) ^ 2).mulVec
        (auxFunction (clusterEigenfun C) (diagonalAlpha α) j)) = τ ^ 2 * α ^ 2 * (NBar : ℝ) := by
    intro j; rw [haux j]
    have hmul : (L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)).mulVec (α • clusterEigenfun C j) =
        τ • (α • clusterEigenfun C j) := by
      rw [Matrix.add_mulVec, Matrix.mulVec_smul, hker j, smul_zero, zero_add,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have hnorm : clusterEigenfun C j ⬝ᵥ clusterEigenfun C j = (NBar : ℝ) := by
      simp only [dotProduct, clusterEigenfun_apply]
      simp_rw [show ∀ i : Fin NBar,
          (if C i = j then (1 : ℝ) else -1) * (if C i = j then 1 else -1) = 1 from
        fun i ↦ by split_ifs <;> norm_num, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [sq, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, hmul, smul_smul, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hnorm]; ring
  simp_rw [hquad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hτ, Nat.cast_ne_zero.mpr (NeZero.ne M)]

/-- Reduction of `totalObjective` on the canonical $M$-cluster problem with zero-mode cluster
eigenfunctions. -/
theorem totalObjective_spectral_cluster {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (L : Matrix (Fin NBar) (Fin NBar) ℝ) {τ : ℝ} (hτ : τ ≠ 0) (ω : ℝ)
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i)))
    (hker : ∀ j : Fin M, L.mulVec (clusterEigenfun C j) = 0) (α : ℝ) :
    totalObjective uBar uHigh hM L τ ω (clusterEigenfun C) (diagonalAlpha α) =
      canonicalObj M (canonicalResidualSumSq δ) ((NBar : ℝ) * ω) α := by
  rw [totalObjective_def, dataMisfitLoss_cluster hM uBar uHigh C δ hC hHigh α,
    regLoss_clusterEigenfun_zero hτ hker α, canonicalObj_apply]; ring

/-- Reduction of the $L^2$-normalized spectral objective on the canonical $M$-cluster problem. -/
theorem dataMisfitLoss_add_spectralRegLoss_cluster {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (τ ω : ℝ) (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i))) (α : ℝ) :
    dataMisfitLoss uBar uHigh hM (clusterEigenfun C) (diagonalAlpha α) +
        ω * spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) α) =
      canonicalObj M (canonicalResidualSumSq δ) ω α := by
  rw [dataMisfitLoss_cluster hM uBar uHigh C δ hC hHigh α,
    spectralRegLoss_diagonalAlpha_zero τ α, canonicalObj_apply]

/-! ### 4. Derivatives of `gamma` and the Canonical Objective -/

/-- Exact derivative $\gamma_M'(\alpha) = 2\gamma_M(\alpha)((M-1)\gamma_M(\alpha) - 1)$. -/
theorem hasDerivAt_gamma {M : ℕ} (hM : 1 ≤ M) (α : ℝ) :
    HasDerivAt (gamma M) (2 * gamma M α * (((M : ℝ) - 1) * gamma M α - 1)) α := by
  have hexp := (by simpa using (hasDerivAt_id α).const_mul (-2 : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) α).exp
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + ((M : ℝ) - 1) * Real.exp (-2 * x))
      (((M : ℝ) - 1) * (Real.exp (-2 * α) * (-2))) α := by
    simpa using (hexp.const_mul ((M : ℝ) - 1)).const_add (1 : ℝ)
  have hdne : 1 + ((M : ℝ) - 1) * Real.exp (-2 * α) ≠ 0 := (gamma_denom_pos hM α).ne'
  rw [gamma_def]; convert hexp.div hden hdne using 1
  exact gamma_deriv_alg (M : ℝ) (Real.exp (-2 * α)) hdne

/-- Exact derivative of the reduced canonical objective `canonicalObj`. -/
theorem hasDerivAt_canonicalObj {M : ℕ} (hM : 1 ≤ M) (Csum ω α : ℝ) :
    HasDerivAt (canonicalObj M Csum ω)
      (4 * (gamma M α) ^ 2 * (((M : ℝ) - 1) * gamma M α - 1) * Csum + 2 * ω * (α / (M : ℝ)))
      α := by
  rw [canonicalObj_def]
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * α) α := by
    convert hasDerivAt_pow 2 α using 1; norm_num
  convert (((hasDerivAt_gamma hM α).pow 2).mul_const Csum).add
    ((hsq.div_const (M : ℝ)).const_mul ω) using 1; ring

/-- Repaired stationary condition for `canonicalObj`. -/
theorem deriv_canonicalObj_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) (Csum ω α : ℝ) :
    deriv (canonicalObj M Csum ω) α = 0 ↔
      2 * (gamma M α) ^ 2 * (((M : ℝ) - 1) * gamma M α - 1) * Csum + ω * (α / (M : ℝ)) = 0 := by
  rw [(hasDerivAt_canonicalObj hM Csum ω α).deriv, show
    4 * (gamma M α) ^ 2 * (((M : ℝ) - 1) * gamma M α - 1) * Csum + 2 * ω * (α / (M : ℝ)) =
      2 * (2 * (gamma M α) ^ 2 * (((M : ℝ) - 1) * gamma M α - 1) * Csum + ω * (α / (M : ℝ)))
    by ring, mul_eq_zero]; simp

/-! ### 5. Explicit Choice `alphaChoice ω = -Real.log ω / 4` and Asymptotic Rates -/

/-- Closed form of $\gamma_M(\alpha(\omega))$ for $\omega > 0$. -/
theorem gamma_alphaChoice (M : ℕ) {ω : ℝ} (hω : 0 < ω) :
    gamma M (alphaChoice ω) = ω ^ (1 / 2 : ℝ) / (1 + ((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ)) := by
  rw [gamma_apply, alphaChoice_apply, show Real.exp (-2 * (-Real.log ω / 4)) = ω ^ (1 / 2 : ℝ) by
    rw [Real.rpow_def_of_pos hω]; congr 1; ring]

private lemma rpow_half_sq {ω : ℝ} (hω : 0 ≤ ω) : (ω ^ (1 / 2 : ℝ)) ^ 2 = ω := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hω]; norm_num

private lemma one_le_denom_sqrt {M : ℕ} (hM : 1 ≤ M) {ω : ℝ} (hω : 0 ≤ ω) :
    1 ≤ 1 + ((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ) :=
  le_add_of_nonneg_right (mul_nonneg (pred_nonneg hM) (Real.rpow_nonneg hω (1 / 2 : ℝ)))

private lemma gamma_alphaChoice_le_sqrt {M : ℕ} (hM : 1 ≤ M) {ω : ℝ} (hω : 0 < ω) :
    gamma M (alphaChoice ω) ≤ ω ^ (1 / 2 : ℝ) := by
  rw [gamma_alphaChoice M hω]
  exact div_le_self (Real.rpow_nonneg hω.le _) (one_le_denom_sqrt hM hω.le)

private lemma sqrt_gamma_sub_sqrt (M r : ℝ) (hd : 1 + (M - 1) * r ≠ 0) :
    r / (1 + (M - 1) * r) - r = -((M - 1) * r ^ 2) / (1 + (M - 1) * r) :=
  (eq_div_iff hd).mpr (by rw [sub_mul, div_mul_cancel₀ _ hd]; ring)

private lemma sqrt_gamma_div_sub_one (M r : ℝ) (hr : r ≠ 0) (hd : 1 + (M - 1) * r ≠ 0) :
    (r / (1 + (M - 1) * r)) / r - 1 = -((M - 1) * r) / (1 + (M - 1) * r) := by
  rw [div_div, mul_comm, ← div_div, div_self hr]
  exact (eq_div_iff hd).mpr (by rw [sub_mul, one_div_mul_cancel hd]; ring)

private lemma tendsto_gamma_alphaChoice {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun ω ↦ gamma M (alphaChoice ω)) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun ω : ℝ ↦ ω ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [← Real.sqrt_sq (Real.rpow_nonneg hω.le (1 / 2 : ℝ)), rpow_half_sq hω.le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun ω ↦ (gamma_pos hM _).le) ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  exact gamma_alphaChoice_le_sqrt hM hω

private lemma tendsto_omega_mul_log_sq_nhdsGT_zero :
    Tendsto (fun ω : ℝ ↦ ω * (Real.log ω) ^ 2) (𝓝[>] 0) (𝓝 0) :=
  (by simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)).pow 2 :
    Tendsto (fun ω : ℝ ↦ (Real.log ω * ω ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0)).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [mul_pow, rpow_half_sq hω.le]; ring)

private lemma canonicalResidualSumSq_nonneg {M D : ℕ} (δ : Fin M → EuclideanSpace ℝ (Fin D)) :
    0 ≤ canonicalResidualSumSq δ := by
  rw [canonicalResidualSumSq_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- With $\alpha(\omega) = -\frac{1}{4}\ln \omega$, $\mathsf{J}_{\mathrm{data}}(\alpha(\omega))
= O(\omega)$ as $\omega \to 0^+$. -/
theorem dataMisfitLoss_alphaChoice_isBigO {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i))) :
    (fun ω ↦ dataMisfitLoss uBar uHigh hM (clusterEigenfun C) (diagonalAlpha (alphaChoice ω)))
      =O[𝓝[>] 0] id := by
  refine Asymptotics.IsBigO.of_bound (canonicalResidualSumSq δ) ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [dataMisfitLoss_cluster hM uBar uHigh C δ hC hHigh (alphaChoice ω)]
  have hsq := (pow_le_pow_left₀ (gamma_pos (NeZero.one_le : 1 ≤ M) _).le
    (gamma_alphaChoice_le_sqrt NeZero.one_le hω) 2).trans_eq (rpow_half_sq hω.le)
  have h0 := mul_nonneg (sq_nonneg (gamma M (alphaChoice ω))) (canonicalResidualSumSq_nonneg δ)
  rw [Real.norm_of_nonneg h0, id_eq, Real.norm_of_nonneg hω.le]
  exact (mul_le_mul_of_nonneg_right hsq (canonicalResidualSumSq_nonneg δ)).trans_eq (mul_comm _ _)

/-- With $\alpha(\omega) = -\frac{1}{4}\ln \omega$, $\mathsf{J}_{\mathrm{data}}(\alpha(\omega))
\to 0$ as $\omega \to 0^+$. -/
theorem tendsto_dataMisfitLoss_alphaChoice {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i))) :
    Tendsto
      (fun ω ↦ dataMisfitLoss uBar uHigh hM (clusterEigenfun C) (diagonalAlpha (alphaChoice ω)))
      (𝓝[>] 0) (𝓝 0) :=
  (dataMisfitLoss_alphaChoice_isBigO hM uBar uHigh C δ hC hHigh).trans_tendsto
    ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)

/-- Exact formula $\mathsf{J}_{\mathrm{reg}}^{\mathrm{spec}}(\alpha(\omega)) =
\frac{(\ln \omega)^2}{16M}$. -/
theorem spectralRegLoss_alphaChoice_eq {M : ℕ} [NeZero M] (τ ω : ℝ) :
    spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) (alphaChoice ω)) =
      (Real.log ω) ^ 2 / (16 * (M : ℝ)) := by
  rw [spectralRegLoss_diagonalAlpha_zero τ (alphaChoice ω), alphaChoice_apply]; ring

/-- With $\alpha(\omega) = -\frac{1}{4}\ln \omega$, the unweighted regularization loss
$\mathsf{J}_{\mathrm{reg}}^{\mathrm{spec}}(\alpha(\omega))$ diverges to $+\infty$. -/
theorem tendsto_spectralRegLoss_alphaChoice_atTop {M : ℕ} [NeZero M] (τ : ℝ) :
    Tendsto
      (fun ω ↦ spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) (alphaChoice ω)))
      (𝓝[>] 0) atTop := by
  simp_rw [spectralRegLoss_alphaChoice_eq]
  have hneg : Tendsto (fun ω : ℝ ↦ -Real.log ω) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact ((hneg.atTop_mul_atTop₀ hneg).congr fun ω ↦ by ring).atTop_div_const
    (by have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M); linarith)

/-- The weighted penalty satisfies
$\omega \mathsf{J}_{\mathrm{reg}}^{\mathrm{spec}}(\alpha(\omega)) = O(\omega (\ln \omega)^2)$ as
$\omega \to 0^+$. -/
theorem omega_mul_spectralRegLoss_alphaChoice_isBigO {M : ℕ} [NeZero M] (τ : ℝ) :
    (fun ω ↦ ω * spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) (alphaChoice ω)))
      =O[𝓝[>] 0] (fun ω ↦ ω * (Real.log ω) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / (16 * (M : ℝ))) ?_
  filter_upwards with ω
  rw [spectralRegLoss_alphaChoice_eq, show ω * ((Real.log ω) ^ 2 / (16 * (M : ℝ))) =
    (1 / (16 * (M : ℝ))) * (ω * (Real.log ω) ^ 2) by ring, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity), Real.norm_eq_abs]

/-- With $\alpha(\omega) = -\frac{1}{4}\ln \omega$,
$\omega \mathsf{J}_{\mathrm{reg}}^{\mathrm{spec}}(\alpha(\omega)) \to 0$ as $\omega \to 0^+$. -/
theorem tendsto_omega_mul_spectralRegLoss_alphaChoice {M : ℕ} [NeZero M] (τ : ℝ) :
    Tendsto
      (fun ω ↦ ω * spectralRegLoss τ (fun _ : Fin M ↦ 0) (diagonalAlpha (M := M) (alphaChoice ω)))
      (𝓝[>] 0) (𝓝 0) :=
  (by simpa only [mul_zero] using
      tendsto_omega_mul_log_sq_nhdsGT_zero.const_mul (1 / (16 * (M : ℝ))) :
    Tendsto (fun ω : ℝ ↦ (1 / (16 * (M : ℝ))) * (ω * (Real.log ω) ^ 2))
      (𝓝[>] 0) (𝓝 0)).congr fun ω ↦ by rw [spectralRegLoss_alphaChoice_eq]; ring

/-- Additive remainder bound:
$\|\bm{w}^i(\alpha(\omega)) - \bm{u}^i\| - \|\bm{b}^{C(i)}\| \omega^{1/2} = O(\omega)$ as
$\omega \to 0^+$. -/
theorem norm_biFidelityPoint_sub_alphaChoice_sub_isBigO {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i)))
    (i : Fin NBar) :
    (fun ω ↦
        ‖biFidelityPoint uBar uHigh hM (clusterEigenfun C) (diagonalAlpha (alphaChoice ω)) i -
            (uBar i + δ (C i))‖ - ‖clusterBias δ (C i)‖ * ω ^ (1 / 2 : ℝ))
      =O[𝓝[>] 0] id := by
  refine Asymptotics.IsBigO.of_bound (((M : ℝ) - 1) * ‖clusterBias δ (C i)‖) ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [biFidelityPoint_sub_high_cluster hM uBar uHigh C δ hC hHigh (alphaChoice ω) i, norm_smul]
  simp only [Real.norm_eq_abs]
  have hden := one_le_denom_sqrt (NeZero.one_le : 1 ≤ M) hω.le
  have hM1 := pred_nonneg (NeZero.one_le : 1 ≤ M)
  rw [abs_of_nonneg (gamma_pos NeZero.one_le _).le, gamma_alphaChoice M hω,
    mul_comm ‖clusterBias δ (C i)‖, ← sub_mul,
    sqrt_gamma_sub_sqrt (M : ℝ) (ω ^ (1 / 2 : ℝ)) (by linarith), rpow_half_sq hω.le,
    abs_mul, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hM1 hω.le),
    abs_of_nonneg (by linarith : 0 ≤ 1 + ((M : ℝ) - 1) * ω ^ (1 / 2 : ℝ)),
    abs_of_nonneg (norm_nonneg _), id_eq, abs_of_nonneg hω.le]
  exact (mul_le_mul_of_nonneg_right
    (div_le_self (mul_nonneg hM1 hω.le) hden) (norm_nonneg _)).trans_eq (by ring)

/-- Factored relative remainder bound:
$\gamma_M(\alpha(\omega)) / \omega^{1/2} - 1 = O(\omega^{1/2})$ as $\omega \to 0^+$. -/
theorem gamma_alphaChoice_div_sqrt_sub_one_isBigO (M : ℕ) [NeZero M] :
    (fun ω : ℝ ↦ gamma M (alphaChoice ω) / ω ^ (1 / 2 : ℝ) - 1) =O[𝓝[>] 0]
      (fun ω : ℝ ↦ ω ^ (1 / 2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((M : ℝ) - 1) ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [gamma_alphaChoice M hω]
  have hrpos : 0 < ω ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hω _
  have hM1 := pred_nonneg (NeZero.one_le : 1 ≤ M)
  have hden := one_le_denom_sqrt (NeZero.one_le : 1 ≤ M) hω.le
  rw [sqrt_gamma_div_sub_one (M : ℝ) (ω ^ (1 / 2 : ℝ)) hrpos.ne' (by linarith),
    Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hM1 hrpos.le),
    abs_of_nonneg (by linarith), Real.norm_of_nonneg hrpos.le]
  exact div_le_self (mul_nonneg hM1 hrpos.le) hden

private lemma tendsto_biFidelityPoint_of_tendsto_gamma {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i)))
    {αFn : ℝ → ℝ} (i : Fin NBar)
    (hres : Tendsto (fun ω ↦ gamma M (αFn ω) • clusterBias δ (C i)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun ω ↦ biFidelityPoint uBar uHigh hM (clusterEigenfun C) (diagonalAlpha (αFn ω)) i)
      (𝓝[>] 0) (𝓝 (uBar i + δ (C i))) :=
  (by simpa only [add_zero] using tendsto_const_nhds.add hres :
    Tendsto (fun ω ↦ (uBar i + δ (C i)) + gamma M (αFn ω) • clusterBias δ (C i))
      (𝓝[>] 0) (𝓝 (uBar i + δ (C i)))).congr fun ω ↦ by
    rw [← biFidelityPoint_sub_high_cluster hM uBar uHigh C δ hC hHigh (αFn ω) i]; abel

/-- Convergence of the bi-fidelity transformation under
$\alpha(\omega) = -\frac{1}{4}\ln \omega$. -/
theorem tendsto_biFidelityPoint_cluster_alphaChoice {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i)))
    (i : Fin NBar) :
    Tendsto (fun ω ↦
        biFidelityPoint uBar uHigh hM (clusterEigenfun C) (diagonalAlpha (alphaChoice ω)) i)
      (𝓝[>] 0) (𝓝 (uBar i + δ (C i))) :=
  tendsto_biFidelityPoint_of_tendsto_gamma hM uBar uHigh C δ hC hHigh i
    (by simpa only [zero_smul] using
      (tendsto_gamma_alphaChoice NeZero.one_le).smul_const (clusterBias δ (C i)))

/-! ### 6. Existence and Convergence of Exact Minimizers (Property 3) -/

/-- For $M \ge 1$, $C_{\mathrm{sum}} \ge 0$, and $\omega > 0$, `canonicalObj` attains a global
minimum on $\mathbb{R}$. -/
theorem exists_isMinOn_canonicalObj {M : ℕ} (hM : 1 ≤ M) {Csum ω : ℝ} (hC : 0 ≤ Csum)
    (hω : 0 < ω) : ∃ α₀ : ℝ, IsMinOn (canonicalObj M Csum ω) Set.univ α₀ := by
  have hcont : Continuous (canonicalObj M Csum ω) := by
    rw [canonicalObj_def, gamma_def]
    have hexp : Continuous fun α : ℝ ↦ Real.exp (-2 * α) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((hexp.div (continuous_const.add (continuous_const.mul hexp))
      fun α ↦ (gamma_denom_pos hM α).ne').pow 2 |>.mul continuous_const).add
      (continuous_const.mul ((continuous_pow 2).div_const _))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  let B : ℝ := canonicalObj M Csum ω 0
  let R : ℝ := Real.sqrt ((M : ℝ) * (B + 1) / ω)
  have hB0 : 0 ≤ B := by simp only [B, canonicalObj_apply]; positivity
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨α₀, _, hα₀min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by linarith, by linarith⟩ : (Set.Icc (-R) R).Nonempty) hcont.continuousOn
  refine ⟨α₀, isMinOn_univ_iff.mpr fun α ↦ ?_⟩
  by_cases hmem : α ∈ Set.Icc (-R) R
  · exact hα₀min hmem
  · have hα₀leB : canonicalObj M Csum ω α₀ ≤ B := hα₀min ⟨by linarith, by linarith⟩
    have hRsq : R ^ 2 = (M : ℝ) * (B + 1) / ω := Real.sq_sqrt (by positivity)
    have hgt : R < |α| := lt_abs.mpr (by
      by_contra! h; exact hmem ⟨by linarith [h.2], by linarith [h.1]⟩)
    have hRlt : R ^ 2 < α ^ 2 := by simpa only [sq_abs] using sq_lt_sq' (by linarith) hgt
    have : ω * (R ^ 2 / (M : ℝ)) = B + 1 := by rw [hRsq]; field_simp [hω.ne', hMpos.ne']
    have hα : B + 1 < canonicalObj M Csum ω α := by
      rw [canonicalObj_apply]
      linarith [mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hRlt hMpos) hω,
        mul_nonneg (sq_nonneg (gamma M α)) hC]
    linarith

private lemma tendsto_canonicalObj_alphaChoice {M : ℕ} (hM : 1 ≤ M) (Csum : ℝ) :
    Tendsto (fun ω ↦ canonicalObj M Csum ω (alphaChoice ω)) (𝓝[>] 0) (𝓝 0) := by
  have hgam : Tendsto (fun ω ↦ (gamma M (alphaChoice ω)) ^ 2 * Csum) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] using
      ((tendsto_gamma_alphaChoice hM).pow 2).mul_const Csum
  have hreg : Tendsto (fun ω ↦ ω * ((alphaChoice ω) ^ 2 / (M : ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (by simpa only [mul_zero] using
        tendsto_omega_mul_log_sq_nhdsGT_zero.const_mul (1 / (16 * (M : ℝ))) :
      Tendsto (fun ω : ℝ ↦ (1 / (16 * (M : ℝ))) * (ω * (Real.log ω) ^ 2))
        (𝓝[>] 0) (𝓝 0)).congr fun ω ↦ by rw [alphaChoice_apply]; ring
  simpa only [canonicalObj_apply, add_zero] using hgam.add hreg

/-- Convergence of any family $\alpha^*(\omega)$ performing at least as well as
$\alpha(\omega) = -\frac{1}{4}\ln \omega$. -/
theorem tendsto_canonicalObj_min_zero {M : ℕ} (hM : 1 ≤ M) {Csum : ℝ} (hC : 0 ≤ Csum)
    {αStar : ℝ → ℝ}
    (hmin : ∀ ω > 0, canonicalObj M Csum ω (αStar ω) ≤ canonicalObj M Csum ω (alphaChoice ω)) :
    Tendsto (fun ω ↦ (gamma M (αStar ω)) ^ 2 * Csum) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ω ↦ ω * ((αStar ω) ^ 2 / (M : ℝ))) (𝓝[>] 0) (𝓝 0) ∧
      (0 < Csum → Tendsto (fun ω ↦ gamma M (αStar ω)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto αStar (𝓝[>] 0) atTop ∧
        Tendsto (fun ω ↦ (αStar ω) ^ 2 / (M : ℝ)) (𝓝[>] 0) atTop) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hobj := tendsto_canonicalObj_alphaChoice hM Csum
  have hdata : Tendsto (fun ω ↦ (gamma M (αStar ω)) ^ 2 * Csum) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hobj
      (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) hC) ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    have hm := hmin ω hω; rw [canonicalObj_apply] at hm
    linarith [show 0 ≤ ω * ((αStar ω) ^ 2 / (M : ℝ)) by positivity]
  have hreg : Tendsto (fun ω ↦ ω * ((αStar ω) ^ 2 / (M : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hobj ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω); positivity
    · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
      have hm := hmin ω hω; rw [canonicalObj_apply] at hm
      linarith [mul_nonneg (sq_nonneg (gamma M (αStar ω))) hC]
  refine ⟨hdata, hreg, fun hCpos ↦ ?_⟩
  have hgam_sq : Tendsto (fun ω ↦ (gamma M (αStar ω)) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (by simpa only [zero_div] using hdata.div_const Csum :
      Tendsto (fun ω ↦ ((gamma M (αStar ω)) ^ 2 * Csum) / Csum) (𝓝[>] 0) (𝓝 0)).congr
      fun ω ↦ by field_simp [hCpos.ne']
  have hgam : Tendsto (fun ω ↦ gamma M (αStar ω)) (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto (Real.sqrt ∘ fun ω ↦ (gamma M (αStar ω)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hgam_sq
    exact hsqrt.congr fun ω ↦ by
      rw [Function.comp_apply, Real.sqrt_sq (gamma_pos hM (αStar ω)).le]
  have hexp : Tendsto (fun ω ↦ Real.exp (-2 * αStar ω)) (𝓝[>] 0) (𝓝 0) := by
    have hden : Tendsto (fun ω ↦ 1 - ((M : ℝ) - 1) * gamma M (αStar ω)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hgam.const_mul ((M : ℝ) - 1))
    have hq : Tendsto
        ((fun ω ↦ gamma M (αStar ω)) / fun ω ↦ 1 - ((M : ℝ) - 1) * gamma M (αStar ω))
        (𝓝[>] 0) (𝓝 0) := by simpa only [zero_div] using hgam.div hden one_ne_zero
    exact hq.congr fun ω ↦ by
      rw [Pi.div_apply, gamma_apply]
      exact gamma_inv_alg (M : ℝ) (Real.exp (-2 * αStar ω)) (gamma_denom_pos hM (αStar ω)).ne'
  have hexp_gt : Tendsto (fun ω ↦ Real.exp (-2 * αStar ω)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hexp
      (Eventually.of_forall fun ω ↦ Real.exp_pos _)
  have halpha : Tendsto αStar (𝓝[>] 0) atTop :=
    ((Real.tendsto_log_nhdsGT_zero.comp hexp_gt).const_mul_atBot_of_neg
      (r := -(1 / 2 : ℝ)) (by norm_num)).congr fun ω ↦ by
        simp only [Function.comp_apply, Real.log_exp]; ring
  exact ⟨hgam, halpha, ((halpha.atTop_mul_atTop₀ halpha).congr fun ω ↦
    (sq (αStar ω)).symm).atTop_div_const hMpos⟩

/-- Property 3 for minimizer families of `canonicalObj`. -/
theorem tendsto_biFidelityPoint_cluster_min {NBar M D : ℕ} [NeZero M] (hM : M ≤ NBar)
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin M → EuclideanSpace ℝ (Fin D))
    (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i)))
    {αStar : ℝ → ℝ} (hmin : ∀ ω > 0, canonicalObj M (canonicalResidualSumSq δ) ω (αStar ω) ≤
      canonicalObj M (canonicalResidualSumSq δ) ω (alphaChoice ω)) (i : Fin NBar) :
    Tendsto
      (fun ω ↦ biFidelityPoint uBar uHigh hM (clusterEigenfun C) (diagonalAlpha (αStar ω)) i)
      (𝓝[>] 0) (𝓝 (uBar i + δ (C i))) := by
  refine tendsto_biFidelityPoint_of_tendsto_gamma hM uBar uHigh C δ hC hHigh i ?_
  rcases eq_or_lt_of_le (canonicalResidualSumSq_nonneg δ) with hzero | hpos
  · rw [canonicalResidualSumSq_def] at hzero
    have hsum_zero : ∑ k : Fin M, ‖clusterBias δ k‖ ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero.symm).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne M))
    have hbi_zero : clusterBias δ (C i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum_zero (C i)
        (Finset.mem_univ _)))
    simp only [hbi_zero, smul_zero, tendsto_const_nhds]
  · simpa only [zero_smul] using ((tendsto_canonicalObj_min_zero NeZero.one_le
      (canonicalResidualSumSq_nonneg δ) hmin).2.2 hpos).1.smul_const (clusterBias δ (C i))

/-- Property 3 directly for minimizer families of `totalObjective` restricted to the diagonal
cluster ansatz. -/
theorem tendsto_biFidelityPoint_cluster_totalObjective_min {NBar M D : ℕ} [NeZero M]
    (hM : M ≤ NBar) (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin M → EuclideanSpace ℝ (Fin D)) (L : Matrix (Fin NBar) (Fin NBar) ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (C : Fin NBar → Fin M) (δ : Fin M → EuclideanSpace ℝ (Fin D))
    (hC : ∀ i : Fin M, C (Fin.castLE hM i) = i)
    (hHigh : ∀ i : Fin M, uHigh i = uBar (Fin.castLE hM i) + δ (C (Fin.castLE hM i)))
    (hker : ∀ j : Fin M, L.mulVec (clusterEigenfun C j) = 0) {αStar : ℝ → ℝ}
    (hmin : ∀ ω > 0, ∀ α : ℝ,
      totalObjective uBar uHigh hM L τ ω (clusterEigenfun C) (diagonalAlpha (αStar ω)) ≤
        totalObjective uBar uHigh hM L τ ω (clusterEigenfun C) (diagonalAlpha α))
    (i : Fin NBar) :
    Tendsto
      (fun ω ↦ biFidelityPoint uBar uHigh hM (clusterEigenfun C) (diagonalAlpha (αStar ω)) i)
      (𝓝[>] 0) (𝓝 (uBar i + δ (C i))) := by
  have hNpos : (0 : ℝ) < (NBar : ℝ) := Nat.cast_pos.mpr (le_trans (NeZero.one_le : 1 ≤ M) hM)
  let αRescaled : ℝ → ℝ := fun ω' ↦ αStar (ω' / (NBar : ℝ))
  have hrescaled : ∀ ω' > 0, canonicalObj M (canonicalResidualSumSq δ) ω' (αRescaled ω') ≤
      canonicalObj M (canonicalResidualSumSq δ) ω' (alphaChoice ω') := fun ω' hω' ↦ by
    have h1 := hmin (ω' / (NBar : ℝ)) (div_pos hω' hNpos) (alphaChoice ω')
    rwa [totalObjective_spectral_cluster hM uBar uHigh L hτ _ C δ hC hHigh hker,
      totalObjective_spectral_cluster hM uBar uHigh L hτ _ C δ hC hHigh hker,
      mul_div_cancel₀ ω' hNpos.ne'] at h1
  have hscale : Tendsto (fun ω : ℝ ↦ (NBar : ℝ) * ω) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
        convert Tendsto.const_mul (NBar : ℝ) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
          using 1
        · rfl
        · exact congrArg 𝓝 (mul_zero (NBar : ℝ)).symm)
      (by filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω); exact mul_pos hNpos hω)
  refine ((tendsto_biFidelityPoint_cluster_min hM uBar uHigh C δ hC hHigh hrescaled i).comp
    hscale).congr fun ω ↦ ?_
  simp only [Function.comp_apply, αRescaled, mul_div_cancel_left₀ _ hNpos.ne']
end Papers.arxiv_2304_04862
