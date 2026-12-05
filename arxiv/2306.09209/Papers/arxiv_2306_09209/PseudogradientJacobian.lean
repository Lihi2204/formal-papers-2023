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

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2306_09209.PseudogradientDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Partial Derivatives and Pseudogradient Jacobian Calculus

This module formalizes the two-user second-order partial derivatives and pseudogradient Jacobian
calculus (`\label{eq:18}`–`\label{eq:20}` and lines 214–233) from Section III-A of Rashid, Haddad,
and Shah (`arXiv:2306.09209v1`):

1. **Second-order partial derivatives and Jacobian matrix (`\label{eq:18}`–`\label{eq:20}`)**:
   `twoUserSecrecyJacDiag` (`\label{eq:18}`), `twoUserSecrecyJacCross` (`\label{eq:19}`),
   `twoUserSecrecyJacMatrix`, coordinatewise second derivatives
   `hasDerivAt_avgUtilityPartialDeriv_*`, continuous linear map lift `twoUserMatrixCLM`, and exact
   Fréchet derivative `hasFDerivAt_twoUserPosWeightedPseudogradient` /
   `hasFDerivAt_posWeightedPseudogradient_twoUserDegraded`.
2. **Symmetry, entrywise negativity, and rank-difference quadratic form (lines 224–233)**:
   symmetry `twoUserSecrecyJacMatrix_transpose`, entrywise negativity `twoUserSecrecyJacDiag_neg`
   and `twoUserSecrecyJacCross_neg`, nonnegative-orthant quadratic form negativity
   `twoUserSecrecyJacMatrix_quadForm_neg_of_nonneg`, and the exact rank-difference quadratic form
   `twoUserSecrecyJacMatrix_quadForm`.

## Main declarations

- `twoUserSecrecyJacDiag`, `twoUserSecrecyJacCross`, `twoUserSecrecyJacMatrix`, `twoUserMatrixCLM`.
- `hasFDerivAt_twoUserPosWeightedPseudogradient`,
  `hasFDerivAt_posWeightedPseudogradient_twoUserDegraded`, `twoUserSecrecyJacMatrix_transpose`.
- `twoUserSecrecyJacDiag_neg`, `twoUserSecrecyJacCross_neg`,
  `twoUserSecrecyJacMatrix_quadForm_neg_of_nonneg`, `twoUserSecrecyJacMatrix_quadForm`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v1`, Section III-A):
- `\label{eq:18}`–`\label{eq:20}` (lines 198–233): `twoUserSecrecyJacDiag`,
  `twoUserSecrecyJacCross`, `twoUserSecrecyJacMatrix`, `hasDerivAt_avgUtilityPartialDeriv_*`,
  `hasFDerivAt_twoUserPosWeightedPseudogradient`, `twoUserSecrecyJacMatrix_transpose`,
  `twoUserSecrecyJacDiag_neg`, `twoUserSecrecyJacCross_neg`,
  `twoUserSecrecyJacMatrix_quadForm_neg_of_nonneg`, `twoUserSecrecyJacMatrix_quadForm`.

## Formalization notes

See `Papers.arxiv_2306_09209.JacobianCounterexamples` for the refutation of Lemma 1's claim that
entrywise negativity of $J$ implies negative definiteness of $J + J^T$ on mixed-sign vectors.
-/

public section

namespace Papers.arxiv_2306_09209

open GameTheory Matrix Set

private lemma fin2_cases (m : Fin 2) : m = 0 ∨ m = 1 := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr rfl

section TwoUserJacobianCalculus

/-- Diagonal second-order partial derivative
$\frac{\partial^2 \overline{U}_k(\mathbf{P})}{\partial P_{ki}^2}$ (`\label{eq:18}`). -/
noncomputable def twoUserSecrecyJacDiag {M : Type*} [Fintype M] (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) (k : Fin 2) (i : M) : ℝ :=
  ∑ j : M, gamma j * gamma i * degradedStateSecrecySecondDeriv
    (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j)) (P k i)

/-- Definitional equality for `twoUserSecrecyJacDiag`. -/
theorem twoUserSecrecyJacDiag_def {M : Type*} [Fintype M] (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) (k : Fin 2) (i : M) :
    twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P k i =
      ∑ j : M, gamma j * gamma i * degradedStateSecrecySecondDeriv
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (P k i) := by rfl

/-- Cross-player second-order partial derivative
$\frac{\partial^2 \overline{U}_k(\mathbf{P})}{\partial P_{lj} \partial P_{ki}}$ (`\label{eq:19}`).
-/
noncomputable def twoUserSecrecyJacCross {M : Type*} (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) (k : Fin 2) (i j : M) : ℝ :=
  let l := oppPlayer k
  let zBlj := effectiveGain (hGain k i) sigmaSq (hGain l j) (P l j)
  let zBki := effectiveGain (hGain l j) sigmaSq (hGain k i) (P k i)
  let zElj := effectiveGain (gGain k i) sigmaSq (gGain l j) (P l j)
  let zEki := effectiveGain (gGain l j) sigmaSq (gGain k i) (P k i)
  gamma j * gamma i *
    ((zElj * zEki) / ((1 + zElj * P k i) * (1 + zEki * P l j)) -
      (zBlj * zBki) / ((1 + zBlj * P k i) * (1 + zBki * P l j)))

/-- Definitional equality for `twoUserSecrecyJacCross`. -/
theorem twoUserSecrecyJacCross_def {M : Type*} (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) (k : Fin 2) (i j : M) :
    twoUserSecrecyJacCross sigmaSq gamma hGain gGain P k i j =
      gamma j * gamma i *
        ((effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) *
            effectiveGain (gGain (oppPlayer k) j) sigmaSq (gGain k i) (P k i)) /
          ((1 + effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) *
              P k i) *
            (1 + effectiveGain (gGain (oppPlayer k) j) sigmaSq (gGain k i) (P k i) *
              P (oppPlayer k) j)) -
         (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j) *
            effectiveGain (hGain (oppPlayer k) j) sigmaSq (hGain k i) (P k i)) /
          ((1 + effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j) *
              P k i) *
            (1 + effectiveGain (hGain (oppPlayer k) j) sigmaSq (hGain k i) (P k i) *
              P (oppPlayer k) j))) := by rfl

/-- Jacobian matrix $J(\mathbf{P}, r)$ of `twoUserPosWeightedPseudogradient`
(`\label{eq:18}`–`\label{eq:20}`). -/
noncomputable def twoUserSecrecyJacMatrix {M : Type*} [Fintype M] [DecidableEq M]
    (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : Fin 2 → M → ℝ) : Matrix (Fin 2 × M) (Fin 2 × M) ℝ :=
  fun p q ↦ if q.1 = p.1 then
    if q.2 = p.2 then r p.1 * twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P p.1 p.2 else 0
  else r p.1 * twoUserSecrecyJacCross sigmaSq gamma hGain gGain P p.1 p.2 q.2

/-- Definitional equality for `twoUserSecrecyJacMatrix`. -/
theorem twoUserSecrecyJacMatrix_def {M : Type*} [Fintype M] [DecidableEq M]
    (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : Fin 2 → M → ℝ) (p q : Fin 2 × M) :
    twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r P p q =
      if q.1 = p.1 then
        if q.2 = p.2 then r p.1 * twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P p.1 p.2 else 0
      else r p.1 * twoUserSecrecyJacCross sigmaSq gamma hGain gGain P p.1 p.2 q.2 := by rfl

/-- Diagonal entry of `twoUserSecrecyJacMatrix`. -/
@[simp, grind =]
theorem twoUserSecrecyJacMatrix_diag {M : Type*} [Fintype M] [DecidableEq M]
    (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : Fin 2 → M → ℝ) (k : Fin 2) (i : M) :
    twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r P (k, i) (k, i) =
      r k * twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P k i := by
  simp [twoUserSecrecyJacMatrix_def]

/-- Off-diagonal same-player entry (`i' ≠ i`) of `twoUserSecrecyJacMatrix` vanishes
(`\label{eq:20}`). -/
@[simp, grind =]
theorem twoUserSecrecyJacMatrix_samePlayer_ne {M : Type*} [Fintype M] [DecidableEq M]
    (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : Fin 2 → M → ℝ) (k : Fin 2) {i i' : M} (hne : i' ≠ i) :
    twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r P (k, i) (k, i') = 0 := by
  simp [twoUserSecrecyJacMatrix_def, hne]

/-- Cross-player entry (`k' ≠ k`) of `twoUserSecrecyJacMatrix` (`\label{eq:19}`). -/
@[simp, grind =]
theorem twoUserSecrecyJacMatrix_oppPlayer {M : Type*} [Fintype M] [DecidableEq M]
    (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ) (r : Fin 2 → ℝ)
    (P : Fin 2 → M → ℝ) {k k' : Fin 2} (hne : k' ≠ k) (i j : M) :
    twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r P (k, i) (k', j) =
      r k * twoUserSecrecyJacCross sigmaSq gamma hGain gGain P k i j := by
  simp [twoUserSecrecyJacMatrix_def, hne]

/-- Second-order partial derivative of `avgUtilityPartialDeriv` w.r.t. own power $P_{ki}$
(`\label{eq:18}`). -/
theorem hasDerivAt_avgUtilityPartialDeriv_self {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {P : Fin 2 → M → ℝ} {k : Fin 2} {i : M}
    (hB : ∀ j, 1 + effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j)
      (P (oppPlayer k) j) * P k i ≠ 0)
    (hE : ∀ j, 1 + effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j)
      (P (oppPlayer k) j) * P k i ≠ 0) :
    HasDerivAt (fun p ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain
        (Function.update P k (Function.update (P k) i p)) k i)
      (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P k i) (P k i) := by
  have hfun : (fun p ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain
      (Function.update P k (Function.update (P k) i p)) k i) = fun p ↦ ∑ j : M,
        gamma j * gamma i * degradedStateSecrecyDeriv
          (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
          (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j)) p := by
    ext p; simp only [avgUtilityPartialDeriv_def, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k)]
  rw [hfun, twoUserSecrecyJacDiag_def]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_degradedStateSecrecyDeriv (hB j) (hE j)).const_mul (gamma j * gamma i)

/-- Second-order partial derivative of `avgUtilityPartialDeriv` w.r.t. $P_{ki'}$ ($i' \neq i$)
vanishes identically (`\label{eq:20}`). -/
theorem hasDerivAt_avgUtilityPartialDeriv_samePlayer_ne {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {P : Fin 2 → M → ℝ} {k : Fin 2} {i i' : M} (hne : i' ≠ i) :
    HasDerivAt (fun p ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain
        (Function.update P k (Function.update (P k) i' p)) k i) 0 (P k i') := by
  have hfun : (fun p ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain
      (Function.update P k (Function.update (P k) i' p)) k i) =
      fun _ ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain P k i := by
    ext p; simp only [avgUtilityPartialDeriv_def, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k), Function.update_of_ne hne.symm]
  rw [hfun]; exact hasDerivAt_const (P k i') _

/-- Cross-player second-order partial derivative of `avgUtilityPartialDeriv` w.r.t. $P_{lj}$
(`\label{eq:19}`). -/
theorem hasDerivAt_avgUtilityPartialDeriv_oppPlayer {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {P : Fin 2 → M → ℝ} {k : Fin 2} {i j₀ : M}
    (hH_opp : sigmaSq + hGain (oppPlayer k) j₀ * P (oppPlayer k) j₀ ≠ 0)
    (hG_opp : sigmaSq + gGain (oppPlayer k) j₀ * P (oppPlayer k) j₀ ≠ 0)
    (hH_own : sigmaSq + hGain k i * P k i ≠ 0)
    (hG_own : sigmaSq + gGain k i * P k i ≠ 0)
    (hH_tot : sigmaSq + hGain (oppPlayer k) j₀ * P (oppPlayer k) j₀ + hGain k i * P k i ≠ 0)
    (hG_tot : sigmaSq + gGain (oppPlayer k) j₀ * P (oppPlayer k) j₀ + gGain k i * P k i ≠ 0) :
    HasDerivAt (fun p ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain
        (Function.update P (oppPlayer k) (Function.update (P (oppPlayer k)) j₀ p)) k i)
      (twoUserSecrecyJacCross sigmaSq gamma hGain gGain P k i j₀) (P (oppPlayer k) j₀) := by
  let p₀ := P (oppPlayer k) j₀
  let f0 : ℝ → ℝ := fun p ↦ gamma j₀ * gamma i *
    (hGain k i / (sigmaSq + hGain (oppPlayer k) j₀ * p + hGain k i * P k i) -
      gGain k i / (sigmaSq + gGain (oppPlayer k) j₀ * p + gGain k i * P k i))
  have hev : (fun p ↦ avgUtilityPartialDeriv sigmaSq gamma hGain gGain
      (Function.update P (oppPlayer k) (Function.update (P (oppPlayer k)) j₀ p)) k i) =ᶠ[nhds p₀]
      fun p ↦ f0 p + ∑ j ∈ Finset.univ.erase j₀, gamma j * gamma i * degradedStateSecrecyDeriv
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (P k i) := by
    have hH_ev := ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      (x := p₀)).eventually_ne hH_opp
    have hG_ev := ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      (x := p₀)).eventually_ne hG_opp
    filter_upwards [hH_ev, hG_ev] with p hpH hpG
    dsimp only [Pi.add_apply, Pi.mul_apply, id_eq] at hpH hpG
    rw [avgUtilityPartialDeriv_def]
    simp only [Function.update_of_ne (oppPlayer_ne_self k).symm, Function.update_self]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    · simp only [f0, Function.update_self, degradedStateSecrecyDeriv_def]
      rw [effectiveGain_div_one_add hpH, effectiveGain_div_one_add hpG]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hd := (((hasDerivAt_effectiveGain_div_one_add_oppPower hH_opp hH_own hH_tot).sub
    (hasDerivAt_effectiveGain_div_one_add_oppPower hG_opp hG_own hG_tot)).const_mul
    (gamma j₀ * gamma i)).add_const (∑ j ∈ Finset.univ.erase j₀, gamma j * gamma i *
      degradedStateSecrecyDeriv
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j)) (P k i))
  exact (hd.congr_deriv (by rw [twoUserSecrecyJacCross_def]; ring)).congr_of_eventuallyEq hev

/-- Continuous linear operator on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)` induced by a
matrix `A : Matrix (Fin 2 × M) (Fin 2 × M) ℝ`. -/
noncomputable def twoUserMatrixCLM {M : Type*} [Fintype M]
    (A : Matrix (Fin 2 × M) (Fin 2 × M) ℝ) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun i ↦
        ∑ q : Fin 2 × M, A (k, i) q * v q.1 q.2
      map_add' := fun u v ↦ by ext k i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext k i; simp [Finset.mul_sum, mul_left_comm] }

/-- Coordinatewise evaluation of `twoUserMatrixCLM`. -/
@[simp, grind =]
theorem twoUserMatrixCLM_apply {M : Type*} [Fintype M]
    (A : Matrix (Fin 2 × M) (Fin 2 × M) ℝ)
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)) (k : Fin 2) (i : M) :
    twoUserMatrixCLM A v k i = ∑ q : Fin 2 × M, A (k, i) q * v q.1 q.2 := by rfl

/-- Inner product identity for `twoUserMatrixCLM` via `Matrix.dotProduct` and `Matrix.mulVec`. -/
theorem inner_twoUserMatrixCLM_left {M : Type*} [Fintype M]
    (A : Matrix (Fin 2 × M) (Fin 2 × M) ℝ)
    (v w : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)) :
    inner ℝ (twoUserMatrixCLM A v) w =
      (fun p : Fin 2 × M ↦ w p.1 p.2) ⬝ᵥ (A *ᵥ fun p : Fin 2 × M ↦ v p.1 p.2) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, twoUserMatrixCLM_apply,
    dotProduct, mulVec, Fintype.sum_prod_type]

/-- The Hilbert-space adjoint of `twoUserMatrixCLM A` equals `twoUserMatrixCLM Aᵀ`. -/
theorem adjoint_twoUserMatrixCLM {M : Type*} [Fintype M]
    (A : Matrix (Fin 2 × M) (Fin 2 × M) ℝ) :
    ContinuousLinearMap.adjoint (twoUserMatrixCLM A) = twoUserMatrixCLM Aᵀ := by
  have hinner : ∀ v w : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M),
      inner ℝ (ContinuousLinearMap.adjoint (twoUserMatrixCLM A) v) w =
        inner ℝ (twoUserMatrixCLM Aᵀ v) w := fun v w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
      inner_twoUserMatrixCLM_left, inner_twoUserMatrixCLM_left]
    simp only [dotProduct, mulVec, Finset.mul_sum, transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  ext1 v
  have h0 : inner ℝ (ContinuousLinearMap.adjoint (twoUserMatrixCLM A) v - twoUserMatrixCLM Aᵀ v)
      (ContinuousLinearMap.adjoint (twoUserMatrixCLM A) v - twoUserMatrixCLM Aᵀ v) = 0 := by
    rw [inner_sub_left, hinner, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Quadratic form identity for `twoUserMatrixCLM A + (twoUserMatrixCLM A).adjoint`. -/
theorem inner_twoUserMatrixCLM_add_adjoint {M : Type*} [Fintype M]
    (A : Matrix (Fin 2 × M) (Fin 2 × M) ℝ)
    (v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)) :
    inner ℝ ((twoUserMatrixCLM A + ContinuousLinearMap.adjoint (twoUserMatrixCLM A)) v) v =
      (fun p : Fin 2 × M ↦ v p.1 p.2) ⬝ᵥ ((A + Aᵀ) *ᵥ fun p : Fin 2 × M ↦ v p.1 p.2) := by
  rw [add_apply, adjoint_twoUserMatrixCLM, inner_add_left,
    inner_twoUserMatrixCLM_left, inner_twoUserMatrixCLM_left, add_mulVec, dotProduct_add]

theorem eventually_nonneg_denoms {M : Type*} [Finite M]
    {sigmaSq : ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)}
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hP : ∀ k i, 0 ≤ P k i) :
    ∀ᶠ Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) in nhds P,
      (∀ k i, sigmaSq + hGain k i * Q k i ≠ 0) ∧
      (∀ k i, sigmaSq + gGain k i * Q k i ≠ 0) ∧
      (∀ k i j, 1 + effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j)
        (Q (oppPlayer k) j) * Q k i ≠ 0) ∧
      (∀ k i j, 1 + effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j)
        (Q (oppPlayer k) j) * Q k i ≠ 0) := by
  let _ : Fintype M := Fintype.ofFinite M
  have hcoord : ∀ k : Fin 2, ∀ i : M, Continuous
      (fun Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) ↦ Q k i) := fun k i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (PiLp.proj 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) k)).continuous
  have hden : ∀ (gain : Fin 2 → M → ℝ), (∀ k i, 0 ≤ gain k i) →
      ∀ k i, ∀ᶠ Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) in nhds P,
        sigmaSq + gain k i * Q k i ≠ 0 := fun gain hgn k i ↦
    (continuous_const.add (continuous_const.mul (hcoord k i))).continuousAt.eventually_ne
      (twoUserInterference_pos hsigma (hgn k i) (hP k i)).ne'
  have h1eff : ∀ (gain : Fin 2 → M → ℝ), (∀ k i, 0 ≤ gain k i) →
      ∀ k i j, ∀ᶠ Q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) in nhds P,
        1 + effectiveGain (gain k i) sigmaSq (gain (oppPlayer k) j)
          (Q (oppPlayer k) j) * Q k i ≠ 0 := fun gain hgn k i j ↦
    (continuousAt_const.add ((continuousAt_const.div (continuousAt_const.add
      (continuousAt_const.mul (hcoord (oppPlayer k) j).continuousAt))
      (twoUserInterference_pos hsigma (hgn (oppPlayer k) j) (hP (oppPlayer k) j)).ne').mul
      (hcoord k i).continuousAt)).eventually_ne
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (effectiveGain_nonneg (hgn k i) hsigma
        (hgn (oppPlayer k) j) (hP (oppPlayer k) j)) (hP k i))).ne'
  exact (Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr (hden hGain hH k)).and
    ((Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr (hden gGain hG k)).and
      ((Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun i ↦
        Filter.eventually_all.mpr (h1eff hGain hH k i)).and
        (Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun i ↦
          Filter.eventually_all.mpr (h1eff gGain hG k i))))

/-- Fréchet derivative of `twoUserPosWeightedPseudogradient` at any nonnegative strategy profile
`P` equals `twoUserMatrixCLM (twoUserSecrecyJacMatrix ...)`. -/
theorem hasFDerivAt_twoUserPosWeightedPseudogradient {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {r : Fin 2 → ℝ}
    {P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)}
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hP : ∀ k i, 0 ≤ P k i) :
    HasFDerivAt (twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r)
      (twoUserMatrixCLM (twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r
        (fun j ↦ WithLp.ofLp (P j)))) P := by
  let J := twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r (fun j ↦ WithLp.ofLp (P j))
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro k
  rw [hasFDerivWithinAt_univ, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro i
  rw [hasFDerivWithinAt_univ]
  let coord : Fin 2 → M → (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) →L[ℝ] ℝ) := fun m n ↦
    (EuclideanSpace.proj n).comp (PiLp.proj 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M) m)
  have hH_opp : ∀ j : M, 0 < sigmaSq + hGain (oppPlayer k) j * P (oppPlayer k) j :=
    fun j ↦ twoUserInterference_pos hsigma (hH (oppPlayer k) j) (hP (oppPlayer k) j)
  have hG_opp : ∀ j : M, 0 < sigmaSq + gGain (oppPlayer k) j * P (oppPlayer k) j :=
    fun j ↦ twoUserInterference_pos hsigma (hG (oppPlayer k) j) (hP (oppPlayer k) j)
  have hH_tot : ∀ j : M,
      sigmaSq + hGain (oppPlayer k) j * P (oppPlayer k) j + hGain k i * P k i ≠ 0 :=
    fun j ↦ (add_pos_of_pos_of_nonneg (hH_opp j) (mul_nonneg (hH k i) (hP k i))).ne'
  have hG_tot : ∀ j : M,
      sigmaSq + gGain (oppPlayer k) j * P (oppPlayer k) j + gGain k i * P k i ≠ 0 :=
    fun j ↦ (add_pos_of_pos_of_nonneg (hG_opp j) (mul_nonneg (hG k i) (hP k i))).ne'
  have hev : (fun Q ↦ twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r Q k i)
      =ᶠ[nhds P] fun Q ↦ r k * ∑ j : M, gamma j * gamma i *
        (hGain k i * (sigmaSq + hGain (oppPlayer k) j * coord (oppPlayer k) j Q +
            hGain k i * coord k i Q)⁻¹ -
          gGain k i * (sigmaSq + gGain (oppPlayer k) j * coord (oppPlayer k) j Q +
            gGain k i * coord k i Q)⁻¹) := by
    filter_upwards [eventually_nonneg_denoms hsigma hH hG hP] with Q ⟨hHQ, hGQ, _⟩
    simp only [twoUserPosWeightedPseudogradient_apply, avgUtilityPartialDeriv_def,
      degradedStateSecrecyDeriv_def, coord, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, EuclideanSpace.proj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change r k * (gamma j * gamma i * _) = r k * (gamma j * gamma i * _)
    rw [effectiveGain_div_one_add (hHQ (oppPlayer k) j),
      effectiveGain_div_one_add (hGQ (oppPlayer k) j), div_eq_mul_inv, div_eq_mul_inv]
  have hterm : ∀ j : M, HasFDerivAt
      (fun Q ↦ gamma j * gamma i *
        (hGain k i * (sigmaSq + hGain (oppPlayer k) j * coord (oppPlayer k) j Q +
            hGain k i * coord k i Q)⁻¹ -
          gGain k i * (sigmaSq + gGain (oppPlayer k) j * coord (oppPlayer k) j Q +
            gGain k i * coord k i Q)⁻¹))
      ((gamma j * gamma i) •
        (((-(hGain k i) / (sigmaSq + hGain (oppPlayer k) j * P (oppPlayer k) j +
            hGain k i * P k i) ^ 2) •
            (hGain (oppPlayer k) j • coord (oppPlayer k) j + hGain k i • coord k i)) -
          ((-(gGain k i) / (sigmaSq + gGain (oppPlayer k) j * P (oppPlayer k) j +
            gGain k i * P k i) ^ 2) •
            (gGain (oppPlayer k) j • coord (oppPlayer k) j + gGain k i • coord k i))))
      P := fun j ↦ by
    have hdH : HasFDerivAt (fun Q ↦ sigmaSq + hGain (oppPlayer k) j * coord (oppPlayer k) j Q +
          hGain k i * coord k i Q)
        (hGain (oppPlayer k) j • coord (oppPlayer k) j + hGain k i • coord k i) P :=
      (((hasFDerivAt_const sigmaSq P).add ((coord (oppPlayer k) j).hasFDerivAt.const_mul
        (hGain (oppPlayer k) j))).add ((coord k i).hasFDerivAt.const_mul
        (hGain k i))).congr_fderiv (by ext v; simp)
    have hdG : HasFDerivAt (fun Q ↦ sigmaSq + gGain (oppPlayer k) j * coord (oppPlayer k) j Q +
          gGain k i * coord k i Q)
        (gGain (oppPlayer k) j • coord (oppPlayer k) j + gGain k i • coord k i) P :=
      (((hasFDerivAt_const sigmaSq P).add ((coord (oppPlayer k) j).hasFDerivAt.const_mul
        (gGain (oppPlayer k) j))).add ((coord k i).hasFDerivAt.const_mul
        (gGain k i))).congr_fderiv (by ext v; simp)
    have hqH : HasFDerivAt (fun Q ↦ hGain k i * (sigmaSq + hGain (oppPlayer k) j *
          coord (oppPlayer k) j Q + hGain k i * coord k i Q)⁻¹)
        ((-(hGain k i) / (sigmaSq + hGain (oppPlayer k) j * P (oppPlayer k) j +
            hGain k i * P k i) ^ 2) •
          (hGain (oppPlayer k) j • coord (oppPlayer k) j + hGain k i • coord k i)) P :=
      (((hasDerivAt_inv (hH_tot j)).comp_hasFDerivAt P hdH).const_mul (hGain k i)).congr_fderiv
        (by ext v; simp only [smul_apply, smul_eq_mul]; rw [div_eq_mul_inv]; ring)
    have hqG : HasFDerivAt (fun Q ↦ gGain k i * (sigmaSq + gGain (oppPlayer k) j *
          coord (oppPlayer k) j Q + gGain k i * coord k i Q)⁻¹)
        ((-(gGain k i) / (sigmaSq + gGain (oppPlayer k) j * P (oppPlayer k) j +
            gGain k i * P k i) ^ 2) •
          (gGain (oppPlayer k) j • coord (oppPlayer k) j + gGain k i • coord k i)) P :=
      (((hasDerivAt_inv (hG_tot j)).comp_hasFDerivAt P hdG).const_mul (gGain k i)).congr_fderiv
        (by ext v; simp only [smul_apply, smul_eq_mul]; rw [div_eq_mul_inv]; ring)
    exact (hqH.sub hqG).const_mul (gamma j * gamma i)
  have hfull := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_mul (r k)
  refine (hfull.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, EuclideanSpace.proj,
    twoUserMatrixCLM_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply, add_apply,
    smul_eq_mul, coord, Fintype.sum_prod_type]
  have hk_sum : ∑ k' : Fin 2, ∑ i' : M, J (k, i) (k', i') * v k' i' =
      r k * twoUserSecrecyJacDiag sigmaSq gamma hGain gGain (fun j ↦ WithLp.ofLp (P j)) k i *
        v k i +
      ∑ j : M, r k *
        twoUserSecrecyJacCross sigmaSq gamma hGain gGain (fun j ↦ WithLp.ofLp (P j)) k i j *
        v (oppPlayer k) j := by
    have hfin2 : (∑ k' : Fin 2, ∑ i' : M, J (k, i) (k', i') * v k' i') =
        (∑ i' : M, J (k, i) (k, i') * v k i') +
          (∑ j : M, J (k, i) (oppPlayer k, j) * v (oppPlayer k) j) := by
      rcases fin2_cases k with rfl | rfl
      · simp [Fin.sum_univ_two]
      · simp [Fin.sum_univ_two, add_comm]
    rw [hfin2]; congr 1
    · rw [Finset.sum_eq_single i]
      · simp [J]
      · intro i' _ hi'; simp [J, hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [J]
        rw [twoUserSecrecyJacMatrix_oppPlayer _ _ _ _ _ _ (oppPlayer_ne_self k) i j, mul_assoc]
  rw [hk_sum, twoUserSecrecyJacDiag_def]
  have hcross_eq : ∀ j : M,
      twoUserSecrecyJacCross sigmaSq gamma hGain gGain (fun m ↦ WithLp.ofLp (P m)) k i j =
        gamma j * gamma i *
          ((gGain k i * gGain (oppPlayer k) j) /
            (sigmaSq + gGain (oppPlayer k) j * WithLp.ofLp (P (oppPlayer k)) j +
              gGain k i * WithLp.ofLp (P k) i) ^ 2 -
           (hGain k i * hGain (oppPlayer k) j) /
            (sigmaSq + hGain (oppPlayer k) j * WithLp.ofLp (P (oppPlayer k)) j +
              hGain k i * WithLp.ofLp (P k) i) ^ 2) := fun j ↦ by
    rw [twoUserSecrecyJacCross_def,
      effectiveGain_cross_mul_eq (hG_opp j).ne'
        (twoUserInterference_pos hsigma (hG k i) (hP k i)).ne',
      effectiveGain_cross_mul_eq (hH_opp j).ne'
        (twoUserInterference_pos hsigma (hH k i) (hP k i)).ne']
  have hdiag_eq : ∀ j : M,
      degradedStateSecrecySecondDeriv
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (P k i) =
      (gGain k i / (sigmaSq + gGain (oppPlayer k) j * WithLp.ofLp (P (oppPlayer k)) j +
          gGain k i * WithLp.ofLp (P k) i)) ^ 2 -
        (hGain k i / (sigmaSq + hGain (oppPlayer k) j * WithLp.ofLp (P (oppPlayer k)) j +
          hGain k i * WithLp.ofLp (P k) i)) ^ 2 := fun j ↦ by
    rw [degradedStateSecrecySecondDeriv_def, effectiveGain_div_one_add (hG_opp j).ne',
      effectiveGain_div_one_add (hH_opp j).ne']
  simp_rw [hcross_eq, hdiag_eq]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [div_eq_mul_inv, mul_pow, inv_pow]; ring

/-- Fréchet derivative of `posWeightedPseudogradient r (twoUserDegradedAvgUtility ...)` at any
nonnegative strategy profile `P`. -/
theorem hasFDerivAt_posWeightedPseudogradient_twoUserDegraded
    {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {r : Fin 2 → ℝ}
    {P : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ M)}
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hP : ∀ k i, 0 ≤ P k i) :
    HasFDerivAt
      (posWeightedPseudogradient r (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain
        gGain k (fun j ↦ WithLp.ofLp (Q j))))
      (twoUserMatrixCLM (twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r
        (fun j ↦ WithLp.ofLp (P j)))) P := by
  have hev : (posWeightedPseudogradient r (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq gamma
      hGain gGain k (fun j ↦ WithLp.ofLp (Q j)))) =ᶠ[nhds P]
      twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r := by
    filter_upwards [eventually_nonneg_denoms hsigma hH hG hP] with Q ⟨_, _, hBQ, hEQ⟩
    exact (twoUserPosWeightedPseudogradient_eq_posWeightedPseudogradient hBQ hEQ).symm
  exact (hasFDerivAt_twoUserPosWeightedPseudogradient hsigma hH hG hP).congr_of_eventuallyEq hev

/-- Symmetry `Jᵀ = J` of `twoUserSecrecyJacMatrix` under uniform weights `r = fun _ ↦ c`. -/
theorem twoUserSecrecyJacMatrix_transpose {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} (c : ℝ) {P : Fin 2 → M → ℝ}
    (hH : ∀ k i, sigmaSq + hGain k i * P k i ≠ 0)
    (hG : ∀ k i, sigmaSq + gGain k i * P k i ≠ 0) :
    (twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ c) P)ᵀ =
      twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ c) P := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [transpose_apply]
  rcases eq_or_ne k' k with rfl | hne
  · rcases eq_or_ne j i with rfl | hij
    · rfl
    · simp [hij, hij.symm]
  · have hopp_k : oppPlayer k = k' := by
      rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases k' with rfl | rfl <;>
        simp_all
    have hopp_k' : oppPlayer k' = k := by
      rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases k' with rfl | rfl <;>
        simp_all
    rw [twoUserSecrecyJacMatrix_oppPlayer _ _ _ _ _ _ hne.symm j i,
      twoUserSecrecyJacMatrix_oppPlayer _ _ _ _ _ _ hne i j]
    congr 1
    rw [twoUserSecrecyJacCross_def, twoUserSecrecyJacCross_def, hopp_k, hopp_k',
      effectiveGain_cross_mul_eq (hG k i) (hG k' j),
      effectiveGain_cross_mul_eq (hH k i) (hH k' j),
      effectiveGain_cross_mul_eq (hG k' j) (hG k i),
      effectiveGain_cross_mul_eq (hH k' j) (hH k i)]; ring

/-- Strict negativity of `twoUserSecrecyJacDiag` under strict degradedness (lines 225–232). -/
theorem twoUserSecrecyJacDiag_neg {M : Type*} [Fintype M] [Nonempty M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {P : Fin 2 → M → ℝ}
    {k : Fin 2} {i : M} (hgamma : ∀ j, 0 < gamma j) (hPi : 0 ≤ P k i)
    (hE : ∀ j, 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P k i < 0 := by
  rw [twoUserSecrecyJacDiag_def, ← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  nlinarith [degradedStateSecrecySecondDeriv_neg (hE j) (hdeg j) hPi,
    mul_pos (hgamma j) (hgamma i)]

private lemma div_one_add_mul_lt_of_lt {a b p : ℝ} (ha : 0 ≤ a) (hab : a < b) (hp : 0 ≤ p) :
    a / (1 + a * p) < b / (1 + b * p) := by
  have hb : 0 ≤ b := ha.trans hab.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Strict negativity of `twoUserSecrecyJacCross` under strict degradedness (line 233). -/
theorem twoUserSecrecyJacCross_neg {M : Type*} {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {P : Fin 2 → M → ℝ} {k : Fin 2} {i j : M}
    (hgi : 0 < gamma i) (hgj : 0 < gamma j) (hPk : 0 ≤ P k i) (hPl : 0 ≤ P (oppPlayer k) j)
    (hE_lj : 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hE_ki : 0 ≤ effectiveGain (gGain (oppPlayer k) j) sigmaSq (gGain k i) (P k i))
    (hdeg_lj :
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg_ki :
      effectiveGain (gGain (oppPlayer k) j) sigmaSq (gGain k i) (P k i) <
        effectiveGain (hGain (oppPlayer k) j) sigmaSq (hGain k i) (P k i)) :
    twoUserSecrecyJacCross sigmaSq gamma hGain gGain P k i j < 0 := by
  rw [twoUserSecrecyJacCross_def]
  refine mul_neg_of_pos_of_neg (mul_pos hgj hgi) (sub_neg.mpr ?_)
  rw [← div_mul_div_comm, ← div_mul_div_comm]
  exact mul_lt_mul'' (div_one_add_mul_lt_of_lt hE_lj hdeg_lj hPk)
    (div_one_add_mul_lt_of_lt hE_ki hdeg_ki hPl)
    (div_nonneg hE_lj (by positivity)) (div_nonneg hE_ki (by positivity))

/-- Literal line-233 quadratic inequality for **nonnegative** nonzero vectors: under strict
degradedness, positive weights `r k > 0`, and positive state probabilities `gamma i > 0`,
`v ⬝ᵥ ((J + Jᵀ) *ᵥ v) < 0` holds whenever `v ≥ 0` and `v ≠ 0`. -/
theorem twoUserSecrecyJacMatrix_quadForm_neg_of_nonneg
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {r : Fin 2 → ℝ}
    {P : Fin 2 → M → ℝ}
    (hgamma : ∀ i, 0 < gamma i) (hr : ∀ k, 0 < r k) (hP : ∀ k i, 0 ≤ P k i)
    (hE : ∀ k i j, 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j)
      (P (oppPlayer k) j))
    (hdeg : ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    {v : Fin 2 × M → ℝ} (hv_nonneg : ∀ p, 0 ≤ v p) (hv_ne : v ≠ 0) :
    let J := twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain r P
    v ⬝ᵥ ((J + Jᵀ) *ᵥ v) < 0 := by
  intro J
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hv_ne
  have hv₀ : 0 < v p₀ := lt_of_le_of_ne (hv_nonneg p₀) hp₀.symm
  have hdiag : ∀ p : Fin 2 × M, J p p < 0 := fun ⟨k, i⟩ ↦ by
    dsimp only [J]; rw [twoUserSecrecyJacMatrix_diag]
    exact mul_neg_of_pos_of_neg (hr k)
      (twoUserSecrecyJacDiag_neg hgamma (hP k i) (fun j ↦ hE k i j) (fun j ↦ hdeg k i j))
  have hle0 : ∀ p q : Fin 2 × M, J p q ≤ 0 := fun ⟨k, i⟩ ⟨k', j⟩ ↦ by
    rcases eq_or_ne k' k with rfl | hne
    · rcases eq_or_ne j i with rfl | hij
      · exact (hdiag (k', j)).le
      · dsimp only [J]; rw [twoUserSecrecyJacMatrix_samePlayer_ne _ _ _ _ _ _ _ hij]
    · dsimp only [J]; rw [twoUserSecrecyJacMatrix_oppPlayer _ _ _ _ _ _ hne i j]
      have hopp : oppPlayer k = k' := by
        rcases fin2_cases k with rfl | rfl <;> rcases fin2_cases k' with rfl | rfl <;>
          simp_all
      subst hopp
      have hE' := hE (oppPlayer k) j i
      have hdeg' := hdeg (oppPlayer k) j i
      rw [oppPlayer_oppPlayer] at hE' hdeg'
      exact mul_nonpos_of_nonneg_of_nonpos (hr k).le (twoUserSecrecyJacCross_neg (hgamma i)
        (hgamma j) (hP k i) (hP (oppPlayer k) j) (hE k i j) hE' (hdeg k i j) hdeg').le
  simp only [dotProduct, mulVec]
  have hq0 : (∑ q, (J + Jᵀ) p₀ q * v q) < ∑ _ : Fin 2 × M, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
    · simp only [Matrix.add_apply, transpose_apply]; nlinarith [hle0 p₀ q, hle0 q p₀, hv_nonneg q]
    · simp only [Matrix.add_apply, transpose_apply]; nlinarith [hdiag p₀, hv₀]
  simp only [Finset.sum_const_zero] at hq0
  have hsum : (∑ p, v p * ∑ q, (J + Jᵀ) p q * v q) < ∑ _ : Fin 2 × M, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun p _ ↦ mul_nonpos_of_nonneg_of_nonpos (hv_nonneg p)
      (Finset.sum_nonpos fun q _ ↦ ?_)) ⟨p₀, Finset.mem_univ p₀, mul_neg_of_pos_of_neg hv₀ hq0⟩
    simp only [Matrix.add_apply, transpose_apply]; nlinarith [hle0 p q, hle0 q p, hv_nonneg q]
  simpa only [Finset.sum_const_zero] using hsum

/-- Exact rank-difference quadratic form identity for `twoUserSecrecyJacMatrix` under uniform
weights `r = fun _ ↦ c`. -/
theorem twoUserSecrecyJacMatrix_quadForm {M : Type*} [Fintype M] [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} (c : ℝ) {P : Fin 2 → M → ℝ}
    (hH : ∀ k i, sigmaSq + hGain k i * P k i ≠ 0)
    (hG : ∀ k i, sigmaSq + gGain k i * P k i ≠ 0)
    (v : Fin 2 × M → ℝ) :
    v ⬝ᵥ (twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ c) P *ᵥ v) =
      c * ∑ i : M, ∑ j : M, gamma i * gamma j *
        (((gGain 0 i * v (0, i) + gGain 1 j * v (1, j)) /
            (sigmaSq + gGain 0 i * P 0 i + gGain 1 j * P 1 j)) ^ 2 -
         ((hGain 0 i * v (0, i) + hGain 1 j * v (1, j)) /
            (sigmaSq + hGain 0 i * P 0 i + hGain 1 j * P 1 j)) ^ 2) := by
  let J := twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ c) P
  let Dg : M → M → ℝ := fun i j ↦ sigmaSq + gGain 0 i * P 0 i + gGain 1 j * P 1 j
  let Dh : M → M → ℝ := fun i j ↦ sigmaSq + hGain 0 i * P 0 i + hGain 1 j * P 1 j
  have hdiag0 : ∀ i : M, twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 0 i =
      ∑ j : M, gamma i * gamma j * ((gGain 0 i / Dg i j) ^ 2 - (hGain 0 i / Dh i j) ^ 2) :=
    fun i ↦ by
      rw [twoUserSecrecyJacDiag_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [oppPlayer_zero, degradedStateSecrecySecondDeriv_def,
        effectiveGain_div_one_add (hG 1 j), effectiveGain_div_one_add (hH 1 j)]
      have h1 : sigmaSq + gGain 1 j * P 1 j + gGain 0 i * P 0 i = Dg i j := by dsimp [Dg]; ring
      have h2 : sigmaSq + hGain 1 j * P 1 j + hGain 0 i * P 0 i = Dh i j := by dsimp [Dh]; ring
      rw [h1, h2, mul_comm (gamma j) (gamma i)]
  have hdiag1 : ∀ j : M, twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 1 j =
      ∑ i : M, gamma i * gamma j * ((gGain 1 j / Dg i j) ^ 2 - (hGain 1 j / Dh i j) ^ 2) :=
    fun j ↦ by
      rw [twoUserSecrecyJacDiag_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [oppPlayer_one, degradedStateSecrecySecondDeriv_def,
          effectiveGain_div_one_add (hG 0 i), effectiveGain_div_one_add (hH 0 i), Dg, Dh]
  have hcross01 : ∀ i j : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 0 i j =
      gamma i * gamma j * (gGain 0 i * gGain 1 j / Dg i j ^ 2 -
        hGain 0 i * hGain 1 j / Dh i j ^ 2) := fun i j ↦ by
    rw [twoUserSecrecyJacCross_def]; simp only [oppPlayer_zero]
    rw [effectiveGain_cross_mul_eq (hG 1 j) (hG 0 i),
      effectiveGain_cross_mul_eq (hH 1 j) (hH 0 i)]
    have h1 : sigmaSq + gGain 1 j * P 1 j + gGain 0 i * P 0 i = Dg i j := by dsimp [Dg]; ring
    have h2 : sigmaSq + hGain 1 j * P 1 j + hGain 0 i * P 0 i = Dh i j := by dsimp [Dh]; ring
    rw [h1, h2, mul_comm (gamma j) (gamma i)]
  have hcross10 : ∀ j i : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 1 j i =
      gamma i * gamma j * (gGain 0 i * gGain 1 j / Dg i j ^ 2 -
        hGain 0 i * hGain 1 j / Dh i j ^ 2) := fun j i ↦ by
    rw [twoUserSecrecyJacCross_def]; simp only [oppPlayer_one]
    rw [effectiveGain_cross_mul_eq (hG 0 i) (hG 1 j),
      effectiveGain_cross_mul_eq (hH 0 i) (hH 1 j)]; dsimp [Dg, Dh]; ring
  have hrow0 : ∀ i : M, v (0, i) * ((∑ x : M, J (0, i) (0, x) * v (0, x)) +
      ∑ x : M, J (0, i) (1, x) * v (1, x)) = c * (v (0, i) *
      (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 0 i * v (0, i) +
        ∑ j : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 0 i j * v (1, j))) := fun i ↦ by
    rw [Finset.sum_eq_single i
      (fun x _ hx ↦ by
        dsimp only [J]; rw [twoUserSecrecyJacMatrix_samePlayer_ne _ _ _ _ _ _ _ hx, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    have h01 : ∑ x : M, J (0, i) (1, x) * v (1, x) =
        c * ∑ j : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 0 i j * v (1, j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [J]
        rw [twoUserSecrecyJacMatrix_oppPlayer _ _ _ _ _ _ (by decide : (1 : Fin 2) ≠ 0) i j,
          mul_assoc]
    dsimp only [J]; rw [twoUserSecrecyJacMatrix_diag, h01]; ring
  have hrow1 : ∀ j : M, v (1, j) * ((∑ x : M, J (1, j) (0, x) * v (0, x)) +
      ∑ x : M, J (1, j) (1, x) * v (1, x)) = c * (v (1, j) *
      (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 1 j * v (1, j) +
        ∑ i : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 1 j i * v (0, i))) := fun j ↦ by
    have h10 : ∑ x : M, J (1, j) (0, x) * v (0, x) =
        c * ∑ i : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 1 j i * v (0, i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [J]
        rw [twoUserSecrecyJacMatrix_oppPlayer _ _ _ _ _ _ (by decide : (0 : Fin 2) ≠ 1) j i,
          mul_assoc]
    have h11 : ∑ x : M, J (1, j) (1, x) * v (1, x) =
        c * twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 1 j * v (1, j) := by
      rw [Finset.sum_eq_single j
        (fun x _ hx ↦ by
          dsimp only [J]; rw [twoUserSecrecyJacMatrix_samePlayer_ne _ _ _ _ _ _ _ hx, zero_mul])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      dsimp only [J]; rw [twoUserSecrecyJacMatrix_diag]
    rw [h10, h11]; ring
  have hlhs : v ⬝ᵥ (J *ᵥ v) =
      c * ((∑ i : M, v (0, i) * (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 0 i * v (0, i) +
          ∑ j : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 0 i j * v (1, j))) +
        (∑ j : M, v (1, j) * (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 1 j * v (1, j) +
          ∑ i : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 1 j i * v (0, i)))) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ i : M, v (0, i) * ((∑ x : M, J (0, i) (0, x) * v (0, x)) +
        ∑ x : M, J (0, i) (1, x) * v (1, x)) = c * ∑ i : M, v (0, i) *
        (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 0 i * v (0, i) +
          ∑ j : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 0 i j * v (1, j)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hrow0 i
    have h1 : ∑ j : M, v (1, j) * ((∑ x : M, J (1, j) (0, x) * v (0, x)) +
        ∑ x : M, J (1, j) (1, x) * v (1, x)) = c * ∑ j : M, v (1, j) *
        (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 1 j * v (1, j) +
          ∑ i : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 1 j i * v (0, i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hrow1 j
    rw [h0, h1, ← mul_add]
  rw [hlhs]; congr 1
  have hs0 : (∑ i : M, v (0, i) *
      (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 0 i * v (0, i) +
        ∑ j : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 0 i j * v (1, j))) =
      ∑ i : M, ∑ j : M, v (0, i) * (gamma i * gamma j *
        (((gGain 0 i / Dg i j) ^ 2 - (hGain 0 i / Dh i j) ^ 2) * v (0, i) +
          (gGain 0 i * gGain 1 j / Dg i j ^ 2 - hGain 0 i * hGain 1 j / Dh i j ^ 2) *
            v (1, j))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hdiag0, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hcross01]; ring
  have hs1 : (∑ j : M, v (1, j) *
      (twoUserSecrecyJacDiag sigmaSq gamma hGain gGain P 1 j * v (1, j) +
        ∑ i : M, twoUserSecrecyJacCross sigmaSq gamma hGain gGain P 1 j i * v (0, i))) =
      ∑ i : M, ∑ j : M, v (1, j) * (gamma i * gamma j *
        (((gGain 1 j / Dg i j) ^ 2 - (hGain 1 j / Dh i j) ^ 2) * v (1, j) +
          (gGain 0 i * gGain 1 j / Dg i j ^ 2 - hGain 0 i * hGain 1 j / Dh i j ^ 2) *
            v (0, i))) := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiag1, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcross10]; ring
  rw [hs0, hs1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Dg, Dh, div_eq_mul_inv, mul_pow, inv_pow]; ring

end TwoUserJacobianCalculus

end Papers.arxiv_2306_09209

end
