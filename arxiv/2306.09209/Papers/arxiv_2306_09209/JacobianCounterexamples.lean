module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basharat Rashid, Majed Haddad, Shahid
   Mehraj Shah, "Bayesian Game Formulation of Power Allocation in Multiple Access Wiretap
   Channel with Incomplete CSI", arXiv:2306.09209 (v1), https://arxiv.org/abs/2306.09209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09209.ProductChannel
public import Papers.arxiv_2306_09209.PseudogradientJacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrized Jacobian Indefiniteness and Diagonal Strict Concavity Counterexamples

This module formalizes the mixed-sign quadratic-form analysis and concrete counterexamples showing
that entrywise negativity of the pseudogradient Jacobian $J(\mathbf{P})$ does not imply negative
definiteness of $J(\mathbf{P}) + J(\mathbf{P})^T$ or Rosen's diagonal strict concavity under any
positive uniform weight vector $\boldsymbol{\lambda} = c^+ \mathbf{1}$ ($c^+ > 0$) in Rashid,
Haddad, and Shah (`arXiv:2306.09209v1`), under standard Lean axioms.

## Main declarations

- Mixed-sign indefiniteness: `twoUserSecrecyJacMatrix_quadForm_antiDiag_zero`,
  `twoUserSecrecyJacMatrix_quadForm_antiDiag_pos`, `not_negDef_twoUserSecrecyJacMatrix`.
- Box and 3-state simplex counterexamples ($\forall c > 0$): `boxExample_strictDegraded`,
  `boxExample_jacQuadForm_zero`, `not_isDiagonallyStrictlyConcaveOn_box_degraded`,
  `not_isDiagonallyStrictlyConcaveOn_box_avg`, `avgPowerExample_strictDegraded`,
  `avgPowerExample_standing_hypotheses`, `not_isDiagonallyStrictlyConcaveOn_avgPower_degraded`,
  `not_isDiagonallyStrictlyConcaveOn_avgPower_avg`,
  `not_isDiagonallyStrictlyConcaveOn_budgetSimplex_degraded`,
  `not_isDiagonallyStrictlyConcaveOn_budgetSimplex_avg`.
- Section V ($L = 2$, $\overline{P} = 1/10$) full-simplex refutations ($\forall c > 0$):
  `not_isDiagonallyStrictlyConcaveOn_secV_avgPower_degraded`,
  `not_isDiagonallyStrictlyConcaveOn_secV_avgPower_product`,
  `not_isDiagonallyStrictlyConcaveOn_secV_avgPower`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v1`):
- Lemma 1 (lines 141–150) and `\label{eq:20}`–line 235: `not_negDef_twoUserSecrecyJacMatrix`,
  `not_isDiagonallyStrictlyConcaveOn_box_degraded`, `not_isDiagonallyStrictlyConcaveOn_box_avg`,
  `avgPowerExample_standing_hypotheses`,
  `not_isDiagonallyStrictlyConcaveOn_avgPower_degraded`,
  `not_isDiagonallyStrictlyConcaveOn_avgPower_avg`,
  `not_isDiagonallyStrictlyConcaveOn_budgetSimplex_degraded`,
  `not_isDiagonallyStrictlyConcaveOn_budgetSimplex_avg`.
- Section V (lines 374–401): `not_isDiagonallyStrictlyConcaveOn_secV_avgPower`.

## Formalization notes

Lemma 1 (lines 141–150, 224–235) concludes from entrywise negativity of $J(\mathbf{P})$ that
$J(\mathbf{P}) + J(\mathbf{P})^T$ is negative definite and that the game is diagonally strictly
concave for $\boldsymbol{\lambda} = c^+ \mathbf{1}$ ($c^+ > 0$). Along mixed-sign Bob-null vectors,
`not_negDef_twoUserSecrecyJacMatrix` shows $v^T (J + J^T) v \ge 0$ at every nonnegative profile,
and diagonal strict concavity fails in general on box, inequality-constrained average-power, and
even tight budget-simplex strategy sets (see `Papers.arxiv_2306_09209.SimplexUniqueness` for
parameter regimes, including Section V at $\overline{P} = 1/10$, where tight-simplex diagonal
strict concavity does hold).
-/

public section

namespace Papers.arxiv_2306_09209

open GameTheory Matrix Set

private lemma fin2_cases (m : Fin 2) : m = 0 ∨ m = 1 := by fin_cases m <;> simp
private lemma fin3_cases (m : Fin 3) : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp

/-! ### 1. Universal failure of $J + J^T$ negative definiteness on mixed-sign vectors -/

section MixedSignIndefiniteness

/-- Along the mixed-sign direction $v(0, i) = (h_{0, i})^{-1}$, $v(1, j) = -(h_{1, j})^{-1}$, all
legitimate-receiver squares in `twoUserSecrecyJacMatrix_quadForm` vanish identically, reducing
$v \cdot (J v)$ to a weighted sum of eavesdropper squares. -/
theorem twoUserSecrecyJacMatrix_quadForm_antiDiag_zero {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} (c : ℝ) {P : Fin 2 → M → ℝ}
    (hH : ∀ k i, 0 < hGain k i)
    (hH_ne : ∀ k i, sigmaSq + hGain k i * P k i ≠ 0)
    (hG_ne : ∀ k i, sigmaSq + gGain k i * P k i ≠ 0) :
    let v : Fin 2 × M → ℝ := fun p ↦ if p.1 = 0 then (hGain 0 p.2)⁻¹ else -(hGain 1 p.2)⁻¹
    v ⬝ᵥ (twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ c) P *ᵥ v) =
      c * ∑ i : M, ∑ j : M, gamma i * gamma j *
        ((gGain 0 i * (hGain 0 i)⁻¹ - gGain 1 j * (hGain 1 j)⁻¹) /
          (sigmaSq + gGain 0 i * P 0 i + gGain 1 j * P 1 j)) ^ 2 := by
  intro v
  rw [twoUserSecrecyJacMatrix_quadForm c hH_ne hG_ne v]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : v (0, i) = (hGain 0 i)⁻¹ := by simp [v]
  have h1 : v (1, j) = -(hGain 1 j)⁻¹ := by simp [v]
  have hnull : hGain 0 i * v (0, i) + hGain 1 j * v (1, j) = 0 := by
    rw [h0, h1, mul_neg, mul_inv_cancel₀ (hH 0 i).ne', mul_inv_cancel₀ (hH 1 j).ne',
      add_neg_cancel]
  rw [hnull, zero_div, zero_pow two_ne_zero, sub_zero, h0, h1, mul_neg, sub_eq_add_neg]

/-- Whenever `0 < sigmaSq`, `0 < c`, `0 ≤ gamma`, `0 < hGain`, `0 ≤ gGain`, `0 ≤ P`, and two
positive-probability states `i₀, j₀` satisfy $g_{0, i_0} / h_{0, i_0} \ne g_{1, j_0} / h_{1, j_0}$,
the mixed-sign direction $v(0, i) = h_{0, i}^{-1}$, $v(1, j) = -h_{1, j}^{-1}$ achieves strictly
positive quadratic form $0 < v \cdot (J v)$. -/
theorem twoUserSecrecyJacMatrix_quadForm_antiDiag_pos {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {c : ℝ} {P : Fin 2 → M → ℝ}
    (hsigma : 0 < sigmaSq) (hc : 0 < c) (hgamma : ∀ i, 0 ≤ gamma i)
    (hH : ∀ k i, 0 < hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) (hP : ∀ k i, 0 ≤ P k i)
    {i₀ j₀ : M} (hgi₀ : 0 < gamma i₀) (hgj₀ : 0 < gamma j₀)
    (hmis : gGain 0 i₀ * (hGain 0 i₀)⁻¹ ≠ gGain 1 j₀ * (hGain 1 j₀)⁻¹) :
    let v : Fin 2 × M → ℝ := fun p ↦ if p.1 = 0 then (hGain 0 p.2)⁻¹ else -(hGain 1 p.2)⁻¹
    0 < v ⬝ᵥ (twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ c) P *ᵥ v) := by
  intro v
  have hH_ne : ∀ k i, sigmaSq + hGain k i * P k i ≠ 0 :=
    fun k i ↦ (twoUserInterference_pos hsigma (hH k i).le (hP k i)).ne'
  have hG_ne : ∀ k i, sigmaSq + gGain k i * P k i ≠ 0 :=
    fun k i ↦ (twoUserInterference_pos hsigma (hG k i) (hP k i)).ne'
  rw [twoUserSecrecyJacMatrix_quadForm_antiDiag_zero c hH hH_ne hG_ne]
  refine mul_pos hc (Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hgamma i) (hgamma j)) (sq_nonneg _)) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg (hgamma i₀) (hgamma j)) (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos hgi₀ hgj₀) (sq_pos_of_ne_zero ?_)⟩
  have hden_pos : 0 < sigmaSq + gGain 0 i₀ * P 0 i₀ + gGain 1 j₀ * P 1 j₀ :=
    add_pos_of_pos_of_nonneg (twoUserInterference_pos hsigma (hG 0 i₀) (hP 0 i₀))
      (mul_nonneg (hG 1 j₀) (hP 1 j₀))
  exact div_ne_zero (sub_ne_zero.mpr hmis) hden_pos.ne'

/-- Whenever `M` is nonempty, `0 < sigmaSq`, `0 < c`, `0 ≤ gamma`, `0 < hGain`, and `0 ≤ gGain`,
the symmetrized Jacobian `J(P) + J(P)ᵀ` fails negative definiteness at every nonnegative profile
`P ≥ 0`, via the nonzero mixed-sign direction `v (0, i) = (hGain 0 i)⁻¹`,
`v (1, j) = -(hGain 1 j)⁻¹`. -/
theorem not_negDef_twoUserSecrecyJacMatrix {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {c : ℝ} {P : Fin 2 → M → ℝ}
    (hsigma : 0 < sigmaSq) (hc : 0 < c) (hgamma : ∀ i, 0 ≤ gamma i)
    (hH : ∀ k i, 0 < hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) (hP : ∀ k i, 0 ≤ P k i) :
    let J := twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ c) P
    let v : Fin 2 × M → ℝ := fun p ↦ if p.1 = 0 then (hGain 0 p.2)⁻¹ else -(hGain 1 p.2)⁻¹
    v ≠ 0 ∧ 0 ≤ v ⬝ᵥ ((J + Jᵀ) *ᵥ v) := by
  intro J v
  have hne : v ≠ 0 := by
    let i₀ : M := Classical.arbitrary M
    intro hv0
    have h0 : v (0, i₀) = 0 := congrFun hv0 (0, i₀)
    simp only [v, ↓reduceIte, inv_eq_zero] at h0
    exact (hH 0 i₀).ne' h0
  refine ⟨hne, ?_⟩
  have hH_ne : ∀ k i, sigmaSq + hGain k i * P k i ≠ 0 :=
    fun k i ↦ (twoUserInterference_pos hsigma (hH k i).le (hP k i)).ne'
  have hG_ne : ∀ k i, sigmaSq + gGain k i * P k i ≠ 0 :=
    fun k i ↦ (twoUserInterference_pos hsigma (hG k i) (hP k i)).ne'
  dsimp only [J]
  rw [twoUserSecrecyJacMatrix_transpose c hH_ne hG_ne, add_mulVec, dotProduct_add,
    twoUserSecrecyJacMatrix_quadForm_antiDiag_zero c hH hH_ne hG_ne]
  have hquad_nonneg : 0 ≤ c * ∑ i : M, ∑ j : M, gamma i * gamma j *
      ((gGain 0 i * (hGain 0 i)⁻¹ - gGain 1 j * (hGain 1 j)⁻¹) /
        (sigmaSq + gGain 0 i * P 0 i + gGain 1 j * P 1 j)) ^ 2 :=
    mul_nonneg hc.le (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hgamma i) (hgamma j)) (sq_nonneg _))
  linarith

end MixedSignIndefiniteness

/-! ### 2. Universal $c > 0$ diagonal strict concavity counterexamples on box and simplex sets -/

section BoxAndSimplexCounterexamples

private lemma twoUserPosWeightedPseudogradient_eq_degraded_of_nonneg {M : Type*} [Fintype M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {r : Fin 2 → ℝ}
    {P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)}
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hP : ∀ k i, 0 ≤ P k i) :
    twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r P =
      posWeightedPseudogradient r
        (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
          (fun j ↦ WithLp.ofLp (Q j))) P :=
  twoUserPosWeightedPseudogradient_eq_posWeightedPseudogradient
    (fun k i j ↦ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg
      (effectiveGain_nonneg (hH k i) hsigma (hH (oppPlayer k) j) (hP (oppPlayer k) j))
      (hP k i))).ne')
    (fun k i j ↦ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg
      (effectiveGain_nonneg (hG k i) hsigma (hG (oppPlayer k) j) (hP (oppPlayer k) j))
      (hP k i))).ne')

private lemma gradient_twoUserAvgUtility_of_pos {M : Type*} [Fintype M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {P : Fin 2 → EuclideanSpace ℝ M} {k : Fin 2}
    (hsigma : 0 < sigmaSq) (hH : ∀ m i, 0 ≤ hGain m i) (hG : ∀ m i, 0 ≤ gGain m i)
    (hPopp : ∀ j, 0 ≤ P (oppPlayer k) j) (hPk : ∀ i, 0 < P k i)
    (hE : ∀ i j, 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j)
      (P (oppPlayer k) j))
    (hdeg : ∀ i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    gradient (fun y : EuclideanSpace ℝ M ↦
        twoUserAvgUtility sigmaSq gamma hGain gGain k
          (fun j ↦ WithLp.ofLp (Function.update P k y j))) (P k) =
      WithLp.toLp 2 (fun i ↦
        avgUtilityPartialDeriv sigmaSq gamma hGain gGain (fun j ↦ WithLp.ofLp (P j)) k i) := by
  have hev : (fun y : EuclideanSpace ℝ M ↦ twoUserAvgUtility sigmaSq gamma hGain gGain k
      (fun j ↦ WithLp.ofLp (Function.update P k y j))) =ᶠ[nhds (P k)]
      fun y : EuclideanSpace ℝ M ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
        (fun j ↦ WithLp.ofLp (Function.update P k y j)) := by
    have hpos_ev : ∀ᶠ y : EuclideanSpace ℝ M in nhds (P k), ∀ i : M, 0 < y i :=
      Filter.eventually_all.mpr fun i ↦
        continuousAt_const.eventually_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
          (hPk i)
    filter_upwards [hpos_ev] with y hy
    refine twoUserAvgUtility_eq_twoUserDegradedAvgUtility (fun i j ↦ ?_) (fun i j ↦ ?_)
      (fun i ↦ ?_)
    · simpa [Function.update_of_ne (oppPlayer_ne_self k)] using hE i j
    · simpa [Function.update_of_ne (oppPlayer_ne_self k)] using (hdeg i j).le
    · simpa [Function.update_self] using (hy i).le
  have hB : ∀ i j : M, 1 + effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j)
      (P (oppPlayer k) j) * P k i ≠ 0 := fun i j ↦
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (effectiveGain_nonneg (hH k i) hsigma
      (hH (oppPlayer k) j) (hPopp j)) (hPk i).le)).ne'
  have hE_ne : ∀ i j : M, 1 + effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j)
      (P (oppPlayer k) j) * P k i ≠ 0 := fun i j ↦
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (effectiveGain_nonneg (hG k i) hsigma
      (hG (oppPlayer k) j) (hPopp j)) (hPk i).le)).ne'
  exact ((hasGradientAt_twoUserDegradedAvgUtility_lp
    (gamma := gamma) hB hE_ne).congr_of_eventuallyEq hev).gradient

private lemma posWeightedPseudogradient_twoUserAvg_eq_of_pos {M : Type*} [Fintype M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)}
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hQpos : ∀ k i, 0 < Q k i)
    (hdeg : ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (Q (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (Q (oppPlayer k) j)) :
    posWeightedPseudogradient (fun _ ↦ 1)
      (fun k P ↦ twoUserAvgUtility sigmaSq gamma hGain gGain k (fun j ↦ WithLp.ofLp (P j))) Q =
      twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain (fun _ ↦ 1) Q := by
  ext k i
  rw [posWeightedPseudogradient_apply, twoUserPosWeightedPseudogradient_apply,
    gradient_twoUserAvgUtility_of_pos hsigma hH hG (fun j ↦ (hQpos (oppPlayer k) j).le) (hQpos k)
      (fun a b ↦ effectiveGain_nonneg (hG k a) hsigma (hG (oppPlayer k) b)
        (hQpos (oppPlayer k) b).le) (hdeg k)]
  simp

/-- Concrete two-state game parameters verify global strict degradedness everywhere on
`boxStrategySet 1` (`2 / 5 > 1 / 5`). -/
theorem boxExample_strictDegraded {P : Fin 2 → Fin 2 → ℝ}
    (hP : ∀ k, P k ∈ boxStrategySet (1 : ℝ)) (k i j : Fin 2) :
    0 ≤ effectiveGain ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 5, 1 / 5]) k i) 1
        ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 5, 1 / 5]) (oppPlayer k) j) (P (oppPlayer k) j) ∧
      effectiveGain ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 5, 1 / 5]) k i) 1
          ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 5, 1 / 5]) (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain ((fun _ : Fin 2 ↦ ![(2 : ℝ), 4]) k i) 1
          ((fun _ : Fin 2 ↦ ![(2 : ℝ), 4]) (oppPlayer k) j) (P (oppPlayer k) j) := by
  have hlo := (hP (oppPlayer k) j).1; have hhi := (hP (oppPlayer k) j).2
  have hg_nn : ∀ m : Fin 2, (0 : ℝ) ≤ ![(1 : ℝ) / 5, 1 / 5] m := fun m ↦ by
    rcases fin2_cases m with rfl | rfl <;> norm_num
  have hh_nn : ∀ m : Fin 2, (0 : ℝ) ≤ ![(2 : ℝ), 4] m := fun m ↦ by
    rcases fin2_cases m with rfl | rfl <;> norm_num
  have hE_le : effectiveGain ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 5, 1 / 5]) k i) 1
      ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 5, 1 / 5]) (oppPlayer k) j) (P (oppPlayer k) j) ≤ 1 / 5 := by
    rw [effectiveGain_def]
    refine div_le_of_le_mul₀ (by linarith [mul_nonneg (hg_nn j) hlo]) (by norm_num) ?_
    rcases fin2_cases i with rfl | rfl <;> norm_num <;> linarith [mul_nonneg (hg_nn j) hlo]
  have hB_ge : (2 : ℝ) / 5 ≤ effectiveGain ((fun _ : Fin 2 ↦ ![(2 : ℝ), 4]) k i) 1
      ((fun _ : Fin 2 ↦ ![(2 : ℝ), 4]) (oppPlayer k) j) (P (oppPlayer k) j) := by
    rw [effectiveGain_def, le_div_iff₀ (by linarith [mul_nonneg (hh_nn j) hlo])]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      norm_num <;> linarith
  exact ⟨effectiveGain_nonneg (hg_nn i) one_pos (hg_nn j) hlo, hE_le.trans_lt (by linarith)⟩

/-- On the two-state `boxStrategySet 1` example at `P = 0`, `v = (![2, 1], ![-2, -1])` achieves
`v ⬝ᵥ ((J(0) + J(0)ᵀ) *ᵥ v) = 1 / 25 > 0`. -/
theorem boxExample_jacQuadForm_zero :
    let J := twoUserSecrecyJacMatrix 1 ![(1 : ℝ) / 2, 1 / 2] (fun _ ↦ ![(2 : ℝ), 4])
      (fun _ ↦ ![(1 : ℝ) / 5, 1 / 5]) (fun _ ↦ 1) 0
    let v : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then ![2, 1] p.2 else ![-2, -1] p.2
    v ⬝ᵥ ((J + Jᵀ) *ᵥ v) = 1 / 25 := by
  intro J v; dsimp only [J]
  rw [twoUserSecrecyJacMatrix_transpose 1 (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num),
    add_mulVec, dotProduct_add,
    twoUserSecrecyJacMatrix_quadForm 1 (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) v]
  simp only [v, Fin.sum_univ_two, Pi.zero_apply, mul_zero, add_zero, ↓reduceIte,
    Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma not_dsc_of_pos_witness {M : Type*} [Fintype M] {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {S : Set (M → ℝ)} {c : ℝ} (hc : 0 < c) (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    {x y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)}
    (hxS : ∀ k, WithLp.ofLp (x k) ∈ S) (hyS : ∀ k, WithLp.ofLp (y k) ∈ S)
    (hx_pos : ∀ k i, 0 < x k i) (hy_pos : ∀ k i, 0 < y k i) (hxy : x ≠ y)
    (hdeg : ∀ P_opp ∈ S, ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P_opp j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P_opp j))
    (hgt : 0 < inner ℝ (twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain (fun _ ↦ 1) x -
        twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain (fun _ ↦ 1) y) (x - y)) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn (fun _ : Fin 2 ↦ lpStrategySet S) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
          (fun j ↦ WithLp.ofLp (P j))) ∧
      ¬ GameTheory.IsDiagonallyStrictlyConcaveOn (fun _ : Fin 2 ↦ lpStrategySet S) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility sigmaSq gamma hGain gGain k (fun j ↦ WithLp.ofLp (P j))) := by
  have hxM : x ∈ GameTheory.piLpStrategySet (fun _ : Fin 2 ↦ lpStrategySet S) :=
    GameTheory.mem_piLpStrategySet_iff.mpr fun k ↦ mem_lpStrategySet_iff.mpr (hxS k)
  have hyM : y ∈ GameTheory.piLpStrategySet (fun _ : Fin 2 ↦ lpStrategySet S) :=
    GameTheory.mem_piLpStrategySet_iff.mpr fun k ↦ mem_lpStrategySet_iff.mpr (hyS k)
  refine ⟨fun hdsc ↦ ?_, fun hdsc ↦ ?_⟩ <;>
    rw [isDiagonallyStrictlyConcaveOn_const_iff hc,
      isDiagonallyStrictlyConcaveOn_iff_inner_posWeightedPseudogradient_neg] at hdsc <;>
    have hneg := hdsc x hxM y hyM hxy
  · rw [← twoUserPosWeightedPseudogradient_eq_degraded_of_nonneg hsigma hH hG
        (fun k i ↦ (hx_pos k i).le),
      ← twoUserPosWeightedPseudogradient_eq_degraded_of_nonneg hsigma hH hG
        (fun k i ↦ (hy_pos k i).le)] at hneg
    exact not_lt_of_gt hgt hneg
  · rw [posWeightedPseudogradient_twoUserAvg_eq_of_pos hsigma hH hG hx_pos
        (fun k i j ↦ hdeg _ (hxS (oppPlayer k)) k i j),
      posWeightedPseudogradient_twoUserAvg_eq_of_pos hsigma hH hG hy_pos
        (fun k i j ↦ hdeg _ (hyS (oppPlayer k)) k i j)] at hneg
    exact not_lt_of_gt hgt hneg

private noncomputable def boxPt (k₀ : Fin 2) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 (if k = k₀ then ![3 / 10, 1 / 5] else ![1 / 10, 1 / 10]))

private lemma boxPt_box (k₀ k : Fin 2) : WithLp.ofLp (boxPt k₀ k) ∈ boxStrategySet (1 : ℝ) :=
  fun i ↦ by
    dsimp only [boxPt]; rcases fin2_cases k₀ with rfl | rfl <;>
      rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;> norm_num

private lemma boxPt_pos (k₀ k i : Fin 2) : 0 < boxPt k₀ k i := by
  dsimp only [boxPt]; rcases fin2_cases k₀ with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;> norm_num

private lemma boxPt_ne : boxPt 0 ≠ boxPt 1 := fun h ↦ by
  have := congrArg (fun Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦ Q 0 0) h
  norm_num [boxPt] at this

private lemma boxExample_not_dsc {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (boxStrategySet (1 : ℝ))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 ![(1 : ℝ) / 2, 1 / 2]
          (fun _ ↦ ![(2 : ℝ), 4]) (fun _ ↦ ![(1 : ℝ) / 5, 1 / 5])
          k (fun j ↦ WithLp.ofLp (P j))) ∧
      ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (boxStrategySet (1 : ℝ))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 ![(1 : ℝ) / 2, 1 / 2]
          (fun _ ↦ ![(2 : ℝ), 4]) (fun _ ↦ ![(1 : ℝ) / 5, 1 / 5])
          k (fun j ↦ WithLp.ofLp (P j))) := by
  refine not_dsc_of_pos_witness hc one_pos
    (fun _ i ↦ by rcases fin2_cases i with rfl | rfl <;> norm_num)
    (fun _ i ↦ by rcases fin2_cases i with rfl | rfl <;> norm_num)
    (boxPt_box 0) (boxPt_box 1) (boxPt_pos 0) (boxPt_pos 1) boxPt_ne
    (fun P_opp hPopp k i j ↦ (boxExample_strictDegraded (fun _ ↦ hPopp) k i j).2) ?_
  simp only [PiLp.inner_apply, PiLp.sub_apply, twoUserPosWeightedPseudogradient_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, avgUtilityPartialDeriv_def,
    degradedStateSecrecyDeriv_def, effectiveGain_def, boxPt, oppPlayer_zero, oppPlayer_one]
  norm_num

/-- Concrete two-state counterexample disproving `IsDiagonallyStrictlyConcaveOn` on
`boxStrategySet 1` for `twoUserDegradedAvgUtility` under every positive uniform weight `c > 0`. -/
theorem not_isDiagonallyStrictlyConcaveOn_box_degraded {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (boxStrategySet (1 : ℝ))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 ![(1 : ℝ) / 2, 1 / 2]
          (fun _ ↦ ![(2 : ℝ), 4]) (fun _ ↦ ![(1 : ℝ) / 5, 1 / 5])
          k (fun j ↦ WithLp.ofLp (P j))) :=
  (boxExample_not_dsc hc).1

/-- Concrete two-state counterexample disproving `IsDiagonallyStrictlyConcaveOn` on
`boxStrategySet 1` for `twoUserAvgUtility` (with positive-part truncation) under every positive
uniform weight `c > 0`. -/
theorem not_isDiagonallyStrictlyConcaveOn_box_avg {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (boxStrategySet (1 : ℝ))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 ![(1 : ℝ) / 2, 1 / 2]
          (fun _ ↦ ![(2 : ℝ), 4]) (fun _ ↦ ![(1 : ℝ) / 5, 1 / 5])
          k (fun j ↦ WithLp.ofLp (P j))) :=
  (boxExample_not_dsc hc).2

/-- Concrete three-state game parameters verify global strict degradedness everywhere on
`avgPowerStrategySet gamma (1 / 10000)`. -/
theorem avgPowerExample_strictDegraded {P : Fin 2 → Fin 3 → ℝ}
    (hP : ∀ k, P k ∈ avgPowerStrategySet ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500] (1 / 10000))
    (k : Fin 2) (i j : Fin 3) :
    0 ≤ effectiveGain ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 10, 9, 1 / 100]) k i) 1
        ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 10, 9, 1 / 100]) (oppPlayer k) j) (P (oppPlayer k) j) ∧
      effectiveGain ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 10, 9, 1 / 100]) k i) 1
          ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 10, 9, 1 / 100]) (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain ((fun _ : Fin 2 ↦ ![(100 : ℝ), 10, 1 / 10]) k i) 1
          ((fun _ : Fin 2 ↦ ![(100 : ℝ), 10, 1 / 10]) (oppPlayer k) j) (P (oppPlayer k) j) := by
  let gam : Fin 3 → ℝ := ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500]
  have hgam_pos : ∀ m : Fin 3, 0 < gam m := fun m ↦ by
    rcases fin3_cases m with rfl | rfl | rfl <;> norm_num [gam]
  have hg_nn : ∀ m : Fin 3, (0 : ℝ) ≤ ![(1 : ℝ) / 10, 9, 1 / 100] m := fun m ↦ by
    rcases fin3_cases m with rfl | rfl | rfl <;> norm_num
  have hh_nn : ∀ m : Fin 3, (0 : ℝ) ≤ ![(100 : ℝ), 10, 1 / 10] m := fun m ↦ by
    rcases fin3_cases m with rfl | rfl | rfl <;> norm_num
  have hlo := (hP (oppPlayer k)).1 j
  have hbound : ∀ m : Fin 3, gam m * P (oppPlayer k) m ≤ 1 / 10000 := fun m ↦
    (Finset.single_le_sum (fun n _ ↦ mul_nonneg (hgam_pos n).le ((hP (oppPlayer k)).1 n))
      (Finset.mem_univ m)).trans (hP (oppPlayer k)).2
  have hhj_le : (fun _ : Fin 2 ↦ ![(100 : ℝ), 10, 1 / 10]) (oppPlayer k) j *
      P (oppPlayer k) j ≤ 1 / 20 := by
    have hb := hbound j; rcases fin3_cases j with rfl | rfl | rfl <;> norm_num [gam] at hb ⊢ <;>
      linarith
  have hE_le : effectiveGain ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 10, 9, 1 / 100]) k i) 1
      ((fun _ : Fin 2 ↦ ![(1 : ℝ) / 10, 9, 1 / 100]) (oppPlayer k) j) (P (oppPlayer k) j) ≤
      (fun _ : Fin 2 ↦ ![(1 : ℝ) / 10, 9, 1 / 100]) k i := by
    rw [effectiveGain_def]; exact div_le_self (hg_nn i) (by linarith [mul_nonneg (hg_nn j) hlo])
  have hB_ge : (20 : ℝ) / 21 * (fun _ : Fin 2 ↦ ![(100 : ℝ), 10, 1 / 10]) k i ≤
      effectiveGain ((fun _ : Fin 2 ↦ ![(100 : ℝ), 10, 1 / 10]) k i) 1
        ((fun _ : Fin 2 ↦ ![(100 : ℝ), 10, 1 / 10]) (oppPlayer k) j) (P (oppPlayer k) j) := by
    rw [effectiveGain_def, le_div_iff₀ (by linarith [mul_nonneg (hh_nn j) hlo])]
    nlinarith [hh_nn i]
  refine ⟨effectiveGain_nonneg (hg_nn i) one_pos (hg_nn j) hlo,
    hE_le.trans_lt (lt_of_lt_of_le (by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num)
      hB_ge)⟩

private noncomputable def apH : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![(100 : ℝ), 10, 1 / 10]
private noncomputable def apG : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![(1 : ℝ) / 10, 9, 1 / 100]
private noncomputable def apGam : Fin 3 → ℝ := ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500]
private noncomputable def apX : Fin 3 → ℝ := ![1, 10, -(5489 : ℝ) / 2]
private noncomputable def apEta : ℝ := 1 / 10 ^ 8
private noncomputable def apPt (sgn : ℝ) : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun i ↦
    if k = 0 then 1 / 10000 + sgn * apEta * apX i else 1 / 10000 - sgn * apEta * apX i

private lemma avgPowerExample_not_dsc {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (avgPowerStrategySet apGam (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 apGam apH apG k (fun j ↦ WithLp.ofLp (P j))) ∧
      ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (avgPowerStrategySet apGam (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 apGam apH apG k (fun j ↦ WithLp.ofLp (P j))) := by
  have hpos : ∀ sgn ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ k i, 0 < apPt sgn k i := fun sgn hs k i ↦ by
    dsimp only [apPt]; rcases hs with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
      rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [apX, apEta]
  refine not_dsc_of_pos_witness hc one_pos
    (fun _ n ↦ by rcases fin3_cases n with rfl | rfl | rfl <;> norm_num [apH])
    (fun _ n ↦ by rcases fin3_cases n with rfl | rfl | rfl <;> norm_num [apG])
    (fun k ↦ ⟨fun i ↦ (hpos 1 (by simp) k i).le, ?_⟩)
    (fun k ↦ ⟨fun i ↦ (hpos (-1) (by simp) k i).le, ?_⟩)
    (hpos 1 (by simp)) (hpos (-1) (by simp)) (fun heq ↦ ?_)
    (fun P_opp hPopp k i j ↦
      (avgPowerExample_strictDegraded (P := fun _ ↦ P_opp) (fun _ ↦ hPopp) k i j).2) ?_
  · rcases fin2_cases k with rfl | rfl <;>
      simp only [Fin.sum_univ_three, apPt, apGam, apX, apEta] <;> norm_num
  · rcases fin2_cases k with rfl | rfl <;>
      simp only [Fin.sum_univ_three, apPt, apGam, apX, apEta] <;> norm_num
  · have := congrArg (fun Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) ↦ Q 0 0) heq
    norm_num [apPt, apX, apEta] at this
  · simp only [PiLp.inner_apply, PiLp.sub_apply, twoUserPosWeightedPseudogradient_apply, one_mul,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.sum_univ_three,
      avgUtilityPartialDeriv_def, degradedStateSecrecyDeriv_def, effectiveGain_def,
      apPt, apGam, apH, apG, apX, apEta, oppPlayer_zero, oppPlayer_one]
    norm_num

/-- Concrete three-state counterexample disproving `IsDiagonallyStrictlyConcaveOn` on
`avgPowerStrategySet gamma (1 / 10000)` for `twoUserDegradedAvgUtility` (`∀ c > 0`). -/
theorem not_isDiagonallyStrictlyConcaveOn_avgPower_degraded {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet
          (avgPowerStrategySet ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500] (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500]
          (fun _ ↦ ![(100 : ℝ), 10, 1 / 10]) (fun _ ↦ ![(1 : ℝ) / 10, 9, 1 / 100])
          k (fun j ↦ WithLp.ofLp (P j))) := (avgPowerExample_not_dsc hc).1

/-- Concrete three-state counterexample disproving `IsDiagonallyStrictlyConcaveOn` on
`avgPowerStrategySet gamma (1 / 10000)` for `twoUserAvgUtility` (`∀ c > 0`). -/
theorem not_isDiagonallyStrictlyConcaveOn_avgPower_avg {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet
          (avgPowerStrategySet ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500] (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500]
          (fun _ ↦ ![(100 : ℝ), 10, 1 / 10]) (fun _ ↦ ![(1 : ℝ) / 10, 9, 1 / 100])
          k (fun j ↦ WithLp.ofLp (P j))) := (avgPowerExample_not_dsc hc).2

/-- Standing-hypothesis non-vacuity witness for the three-state Lemma 1 refutation: the noise
variance $\sigma^2 = 1 > 0$, budget $\overline{P} = 1/10000 > 0$, state probabilities
$\gamma = [499/1000, 499/1000, 1/500]$ are strictly positive and sum to $1$, all Bob and Eve gains
are strictly positive, the channel is globally strictly degraded everywhere on
`avgPowerStrategySet` (and hence on `budgetSimplexSet`), and the tight budget simplex is nonempty.
-/
theorem avgPowerExample_standing_hypotheses :
    let gam : Fin 3 → ℝ := ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500]
    let hG : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![(100 : ℝ), 10, 1 / 10]
    let gG : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![(1 : ℝ) / 10, 9, 1 / 100]
    (0 < (1 : ℝ)) ∧ (0 < (1 : ℝ) / 10000) ∧ (∀ i, 0 < gam i) ∧ (∑ i, gam i = 1) ∧
      (∀ k i, 0 < hG k i) ∧ (∀ k i, 0 < gG k i) ∧
      (budgetSimplexSet gam (1 / 10000)).Nonempty ∧
      (∀ P : Fin 2 → Fin 3 → ℝ, (∀ k, P k ∈ avgPowerStrategySet gam (1 / 10000)) →
        ∀ k i j, 0 ≤ effectiveGain (gG k i) 1 (gG (oppPlayer k) j) (P (oppPlayer k) j) ∧
          effectiveGain (gG k i) 1 (gG (oppPlayer k) j) (P (oppPlayer k) j) <
            effectiveGain (hG k i) 1 (hG (oppPlayer k) j) (P (oppPlayer k) j)) := by
  refine ⟨one_pos, by norm_num,
    fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num,
    by simp only [Fin.sum_univ_three]; norm_num,
    fun _ i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num,
    fun _ i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num,
    ⟨fun _ ↦ 1 / 10000, mem_budgetSimplexSet_iff.mpr
      ⟨fun _ ↦ by norm_num, by simp only [Fin.sum_univ_three]; norm_num⟩⟩,
    fun P hP k i j ↦ avgPowerExample_strictDegraded hP k i j⟩

private lemma budgetSimplexExample_not_dsc {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (budgetSimplexSet apGam (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 apGam apH apG k (fun j ↦ WithLp.ofLp (P j))) ∧
      ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (budgetSimplexSet apGam (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 apGam apH apG k (fun j ↦ WithLp.ofLp (P j))) := by
  have hpos : ∀ sgn ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ k i, 0 < apPt sgn k i := fun sgn hs k i ↦ by
    dsimp only [apPt]; rcases hs with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
      rcases fin3_cases i with rfl | rfl | rfl <;> norm_num [apX, apEta]
  refine not_dsc_of_pos_witness hc one_pos
    (fun _ n ↦ by rcases fin3_cases n with rfl | rfl | rfl <;> norm_num [apH])
    (fun _ n ↦ by rcases fin3_cases n with rfl | rfl | rfl <;> norm_num [apG])
    (fun k ↦ mem_budgetSimplexSet_iff.mpr ⟨fun i ↦ (hpos 1 (by simp) k i).le, ?_⟩)
    (fun k ↦ mem_budgetSimplexSet_iff.mpr ⟨fun i ↦ (hpos (-1) (by simp) k i).le, ?_⟩)
    (hpos 1 (by simp)) (hpos (-1) (by simp)) (fun heq ↦ ?_)
    (fun P_opp hPopp k i j ↦
      (avgPowerExample_strictDegraded (P := fun _ ↦ P_opp)
        (fun _ ↦ ⟨(mem_budgetSimplexSet_iff.mp hPopp).1,
          (mem_budgetSimplexSet_iff.mp hPopp).2.le⟩) k i j).2) ?_
  · rcases fin2_cases k with rfl | rfl <;>
      simp only [Fin.sum_univ_three, apPt, apGam, apX, apEta] <;> norm_num
  · rcases fin2_cases k with rfl | rfl <;>
      simp only [Fin.sum_univ_three, apPt, apGam, apX, apEta] <;> norm_num
  · have := congrArg (fun Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) ↦ Q 0 0) heq
    norm_num [apPt, apX, apEta] at this
  · simp only [PiLp.inner_apply, PiLp.sub_apply, twoUserPosWeightedPseudogradient_apply, one_mul,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.sum_univ_three,
      avgUtilityPartialDeriv_def, degradedStateSecrecyDeriv_def, effectiveGain_def,
      apPt, apGam, apH, apG, apX, apEta, oppPlayer_zero, oppPlayer_one]
    norm_num

/-- Concrete three-state counterexample disproving `IsDiagonallyStrictlyConcaveOn` even on the
**tight** budget simplex `budgetSimplexSet gamma (1 / 10000)` for `twoUserDegradedAvgUtility`
(`∀ c > 0`). -/
theorem not_isDiagonallyStrictlyConcaveOn_budgetSimplex_degraded {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet
          (budgetSimplexSet ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500] (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500]
          (fun _ ↦ ![(100 : ℝ), 10, 1 / 10]) (fun _ ↦ ![(1 : ℝ) / 10, 9, 1 / 100])
          k (fun j ↦ WithLp.ofLp (P j))) := (budgetSimplexExample_not_dsc hc).1

/-- Concrete three-state counterexample disproving `IsDiagonallyStrictlyConcaveOn` even on the
**tight** budget simplex `budgetSimplexSet gamma (1 / 10000)` for `twoUserAvgUtility` (`∀ c > 0`).
-/
theorem not_isDiagonallyStrictlyConcaveOn_budgetSimplex_avg {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet
          (budgetSimplexSet ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500] (1 / 10000))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 ![(499 : ℝ) / 1000, 499 / 1000, 1 / 500]
          (fun _ ↦ ![(100 : ℝ), 10, 1 / 10]) (fun _ ↦ ![(1 : ℝ) / 10, 9, 1 / 100])
          k (fun j ↦ WithLp.ofLp (P j))) := (budgetSimplexExample_not_dsc hc).2

end BoxAndSimplexCounterexamples

/-! ### 3. Product-channel ($L = 2$) full-simplex diagonal strict concavity refutation -/

section ProductChannelSimplexCounterexample

private noncomputable def secVAntiDir (q : Fin 2 × (Fin 2 × Fin 2)) : ℝ :=
  if q.1 = 0 then (productBobGain secVH 0 q.2)⁻¹ else -(productBobGain secVH 1 q.2)⁻¹

private noncomputable def secVPt (s : ℝ) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
  WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun p ↦ 1 / 20 + s * (1 / 40) * secVAntiDir (k, p)

private lemma secVPt_pos_and_mem {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    (∀ k p, 0 < secVPt s k p) ∧ ∀ k, WithLp.ofLp (secVPt s k) ∈
      avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 10) := by
  have hb : ∀ q : Fin 2 × (Fin 2 × Fin 2), -(1 / 2 : ℝ) ≤ secVAntiDir q ∧ secVAntiDir q ≤ 1 / 2 :=
    fun ⟨k, i, _⟩ ↦ by
      rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;>
        simp [secVAntiDir] <;> norm_num
  have hbounds : ∀ k : Fin 2, ∀ p : Fin 2 × Fin 2, 3 / 80 ≤ secVPt s k p ∧ secVPt s k p ≤ 1 / 16 :=
    fun k p ↦ by dsimp only [secVPt]; constructor <;> nlinarith [hb (k, p)]
  refine ⟨fun k p ↦ lt_of_lt_of_le (by norm_num) (hbounds k p).1,
    fun k ↦ ⟨fun p ↦ (lt_of_lt_of_le (by norm_num) (hbounds k p).1).le, ?_⟩⟩
  refine (Finset.sum_le_sum fun (p : Fin 2 × Fin 2) _ ↦ ?_).trans
    (by norm_num : ∑ _ : Fin 2 × Fin 2, (1 / 4 : ℝ) * (1 / 16) ≤ 1 / 10)
  have hprob : productJointProb secVAlpha secVBeta p = 1 / 4 := by
    rcases p with ⟨i, j⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp <;> norm_num
  rw [hprob]; exact mul_le_mul_of_nonneg_left (hbounds k p).2 (by norm_num)

private lemma secV_not_dsc {c : ℝ} (hc : 0 < c) :
    let gam := productJointProb secVAlpha secVBeta
    let hG := productBobGain secVH; let gG := productEveGain secVG
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (avgPowerStrategySet gam (1 / 10))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 gam hG gG k (fun j ↦ WithLp.ofLp (P j))) ∧
      ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet (avgPowerStrategySet gam (1 / 10))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 gam hG gG k (fun j ↦ WithLp.ofLp (P j))) := by
  intro gam hG gG
  have hm := secVPt_pos_and_mem (s := -1) le_rfl (by norm_num)
  have hp := secVPt_pos_and_mem (s := 1) (by norm_num) le_rfl
  have hH_pos : ∀ k p, 0 < hG k p := fun _ p ↦ by simp [hG, secVH_pos p.1]
  have hG_nn : ∀ k p, 0 ≤ gG k p := fun _ p ↦ by simp [gG, (secVG_pos p.2).le]
  have hne : secVPt (-1) ≠ secVPt 1 := fun h ↦ by
    have h0 := congrArg
      (fun Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2 × Fin 2)) ↦ Q 0 (0, 0)) h
    simp only [secVPt, secVAntiDir, ↓reduceIte, productBobGain_apply, secVH_zero] at h0
    norm_num at h0
  refine not_dsc_of_pos_witness hc one_pos (fun k p ↦ (hH_pos k p).le) hG_nn hm.2 hp.2 hm.1 hp.1
    hne (fun P_opp hPopp k a b ↦ by
      simpa only [gG, hG, productEveGain_apply, productBobGain_apply] using
        secV_strictDegraded_of_pBar_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4) hPopp a.1 a.2 b.1 b.2)
    ?_
  let G := posWeightedPseudogradient (E := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2 × Fin 2))
    (fun _ : Fin 2 ↦ (1 : ℝ))
    (fun k Q ↦ twoUserDegradedAvgUtility 1 gam hG gG k (fun j ↦ WithLp.ofLp (Q j)))
  rw [twoUserPosWeightedPseudogradient_eq_degraded_of_nonneg one_pos (fun k p ↦ (hH_pos k p).le)
      hG_nn (fun k p ↦ (hm.1 k p).le),
    twoUserPosWeightedPseudogradient_eq_degraded_of_nonneg one_pos (fun k p ↦ (hH_pos k p).le)
      hG_nn (fun k p ↦ (hp.1 k p).le)]
  let z : ℝ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
    fun t ↦ secVPt (-1) + t • (secVPt 1 - secVPt (-1))
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (G (z t)) (secVPt 1 - secVPt (-1))
  have hz_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k p, 0 ≤ z t k p := fun t ht k p ↦ by
    have hcomb : z t k p = (1 - t) * secVPt (-1) k p + t * secVPt 1 k p := by simp [z]; ring
    rw [hcomb]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hm.1 k p).le)
      (mul_nonneg ht.1 (hp.1 k p).le)
  have hgam_pos : ∀ p, 0 < gam p := productJointProb_pos secVAlpha_pos secVBeta_pos
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (inner ℝ (twoUserMatrixCLM (twoUserSecrecyJacMatrix 1 gam hG gG (fun _ ↦ 1)
        (fun j ↦ WithLp.ofLp (z t j))) (secVPt 1 - secVPt (-1))) (secVPt 1 - secVPt (-1))) t :=
    fun t ht ↦ by
      have hz_d : HasDerivAt z (secVPt 1 - secVPt (-1)) t := by
        simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const (secVPt 1 - secVPt (-1))).const_add (secVPt (-1))
      have hG_d : HasDerivAt (fun s ↦ G (z s))
          (twoUserMatrixCLM (twoUserSecrecyJacMatrix 1 gam hG gG (fun _ ↦ 1)
            (fun j ↦ WithLp.ofLp (z t j))) (secVPt 1 - secVPt (-1))) t :=
        (hasFDerivAt_posWeightedPseudogradient_twoUserDegraded (gamma := gam) (r := fun _ ↦ 1)
          one_pos (fun k p ↦ (hH_pos k p).le) hG_nn (hz_nn t ht)).comp_hasDerivAt t hz_d
      simpa only [φ, inner_zero_right, zero_add] using
        HasDerivAt.inner (𝕜 := ℝ) (E := PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2 × Fin 2)))
          hG_d (hasDerivAt_const t (secVPt 1 - secVPt (-1)))
  have hφ_mono : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [(hφ_deriv t ht').deriv, inner_twoUserMatrixCLM_left]
    have hdiff : (fun q : Fin 2 × (Fin 2 × Fin 2) ↦ (secVPt 1 - secVPt (-1)) q.1 q.2) =
        (1 / 20 : ℝ) • secVAntiDir := by
      ext ⟨k, p⟩; simp only [PiLp.sub_apply, Pi.smul_apply, smul_eq_mul, secVPt]; ring
    rw [hdiff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hmis : gG 0 (0, 0) * (hG 0 (0, 0))⁻¹ ≠ gG 1 (0, 1) * (hG 1 (0, 1))⁻¹ := by
      simp only [gG, hG, productEveGain_apply, productBobGain_apply, secVG_zero, secVG_one,
        secVH_zero]; norm_num
    exact mul_pos (by norm_num) (twoUserSecrecyJacMatrix_quadForm_antiDiag_pos one_pos one_pos
      (fun p ↦ (hgam_pos p).le) hH_pos hG_nn (hz_nn t ht') (hgam_pos (0, 0)) (hgam_pos (0, 1)) hmis)
  have hlt := hφ_mono (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) zero_lt_one
  have hsub : φ 1 - φ 0 =
      inner ℝ (G (secVPt (-1)) - G (secVPt 1)) (secVPt (-1) - secVPt 1) := by
    dsimp only [φ, z]; simp only [zero_smul, add_zero, one_smul, add_sub_cancel, ← inner_sub_left]
    have h1 : G (secVPt 1) - G (secVPt (-1)) = -(G (secVPt (-1)) - G (secVPt 1)) := by abel
    have h2 : secVPt 1 - secVPt (-1) = -(secVPt (-1) - secVPt 1) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  linarith

/-- On the $L = 2$ product channel ($\sigma^2 = 1$, `secVAlpha`, `secVBeta`, `secVH`, `secVG`)
with budget $\overline{P} = 1 / 10$, `IsDiagonallyStrictlyConcaveOn` fails on the full
inequality-constrained `avgPowerStrategySet` for `twoUserDegradedAvgUtility` ($c > 0$). -/
theorem not_isDiagonallyStrictlyConcaveOn_secV_avgPower_degraded {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet
          (avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 10))) (fun _ ↦ c)
        (fun k P ↦ twoUserDegradedAvgUtility 1 (productJointProb secVAlpha secVBeta)
          (productBobGain secVH) (productEveGain secVG) k (fun j ↦ WithLp.ofLp (P j))) :=
  (secV_not_dsc hc).1

/-- On the $L = 2$ product channel ($\sigma^2 = 1$, `secVAlpha`, `secVBeta`, `secVH`, `secVG`)
with budget $\overline{P} = 1 / 10$, `IsDiagonallyStrictlyConcaveOn` fails on the full
inequality-constrained `avgPowerStrategySet` for `productTwoUserAvgUtility` ($c > 0$). -/
theorem not_isDiagonallyStrictlyConcaveOn_secV_avgPower_product {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet
          (avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 10))) (fun _ ↦ c)
        (fun k P ↦ productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG k
          (fun j ↦ WithLp.ofLp (P j))) := by
  have heq : (fun k (P : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2)) ↦
      productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG k (fun j ↦ WithLp.ofLp (P j))) =
      fun k P ↦ twoUserDegradedAvgUtility 1 (productJointProb secVAlpha secVBeta)
        (productBobGain secVH) (productEveGain secVG) k (fun j ↦ WithLp.ofLp (P j)) :=
    funext fun _ ↦ funext fun _ ↦ productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility ..
  rw [heq]; exact (secV_not_dsc hc).1

/-- On the $L = 2$ product channel ($\sigma^2 = 1$, `secVAlpha`, `secVBeta`, `secVH`, `secVG`)
with budget $\overline{P} = 1 / 10$, `IsDiagonallyStrictlyConcaveOn` fails on the full
inequality-constrained `avgPowerStrategySet` for `twoUserAvgUtility` ($c > 0$). -/
theorem not_isDiagonallyStrictlyConcaveOn_secV_avgPower {c : ℝ} (hc : 0 < c) :
    ¬ GameTheory.IsDiagonallyStrictlyConcaveOn
        (fun _ : Fin 2 ↦ lpStrategySet
          (avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 10))) (fun _ ↦ c)
        (fun k P ↦ twoUserAvgUtility 1 (productJointProb secVAlpha secVBeta)
          (productBobGain secVH) (productEveGain secVG) k (fun j ↦ WithLp.ofLp (P j))) :=
  (secV_not_dsc hc).2

end ProductChannelSimplexCounterexample

end Papers.arxiv_2306_09209

end
