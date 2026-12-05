/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05448.BasicDynamics
public import Papers.arxiv_2305_05448.Invariants

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dynamic Trajectory Reduction and Specific Bregman Divergence

This module formalizes the trajectory reduction and specific Bregman potential/divergence calculus
in Section 3.4 of *Robust Implicit Regularization via Weight Normalization*
(`arXiv:2305.05448v4`, `main.tex:882-937`):

- General trajectory reduction for weight-normalized gradient flow (`\ref{lemma:dynamic_reduction}`)
  and its specialization to $(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$
  (`\ref{lemma:dynamic_reduction_dynamic_rate}`).
- Specific polynomial/logarithmic Bregman potential $F$ (`\eqref{eq:Bregman_divergence_poly}`),
  its gradient $\nabla F$, Bregman divergence $D_F(\mathbf{z}, \mathbf{q})$, non-negativity,
  identity of indiscernibles, coordinate upper bounds, inner-product conservation in
  $\ker(\mathbf{A})$, and exact time-derivative identity
  (`\ref{lemma:Bregman_divergence_non_increasing}`).

## Main declarations

- `Papers.arxiv_2305_05448.dynamic_reduction`
- `Papers.arxiv_2305_05448.dynamic_reduction_dynamic_rate`
- `Papers.arxiv_2305_05448.corollary_dynamic_reduction_dynamic_rate`
- `Papers.arxiv_2305_05448.specificBregmanPotential`
- `Papers.arxiv_2305_05448.gradSpecificBregmanPotential`
- `Papers.arxiv_2305_05448.specificBregmanDiv`, `specificBregmanDiv_nonneg`,
  `specificBregmanDiv_eq_zero_iff`
- `Papers.arxiv_2305_05448.bregman_divergence_non_increasing`

## Source correspondence

- `\label{lemma:dynamic_reduction}` (`main.tex:882-888`): `dynamic_reduction`.
- `\label{lemma:dynamic_reduction_dynamic_rate}` (`main.tex:895-901`):
  `dynamic_reduction_dynamic_rate`, `corollary_dynamic_reduction_dynamic_rate`.
- `\label{eq:Bregman_divergence_poly}`, `\label{lemma:Bregman_divergence_non_increasing}`
  (`main.tex:922-934`): `specificBregmanPotential`, `gradSpecificBregmanPotential`,
  `specificBregmanDiv`, `bregman_divergence_non_increasing`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Shared Calculus and Exponential-Degree Helpers -/

section Helpers

private lemma hasDerivAt_euclidean_apply {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

private lemma antitoneOn_of_hasDerivAt_nonpos_Ici {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t) (hf' : ∀ t ≥ (0 : ℝ), f' t ≤ 0) :
    AntitoneOn f (Ici (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; exact (hf t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hf t (le_of_lt ht)).deriv]; exact hf' t (le_of_lt ht))

private lemma const_of_hasDerivAt_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hanti := antitoneOn_of_hasDerivAt_nonpos_Ici hf (fun _ _ ↦ le_rfl)
  have hneg : ∀ s ≥ (0 : ℝ), HasDerivAt (fun u ↦ -f u) 0 s := fun s hs ↦ by
    simpa [Pi.neg_def] using (hf s hs).neg
  have hmono := antitoneOn_of_hasDerivAt_nonpos_Ici hneg (fun _ _ ↦ le_rfl)
  linarith [hanti (le_rfl : (0 : ℝ) ≤ 0) ht ht, hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht]

private lemma cast_sub_two_pos_and_alpha_bounds {L : ℕ} (hL : 3 ≤ L) :
    (0 : ℝ) < (L : ℝ) ∧ (0 : ℝ) < (L : ℝ) - 2 ∧
      (0 : ℝ) < (2 : ℝ) / (L : ℝ) ∧ (2 : ℝ) / (L : ℝ) < 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  exact ⟨hL_pos, by linarith, div_pos two_pos hL_pos, by rw [div_lt_one hL_pos]; linarith⟩

end Helpers

/-! ### Dynamic Trajectory Reduction (`\ref{lemma:dynamic_reduction}`) -/

section DynamicReduction

private lemma hasDerivAt_polarParam_of_isWnGradientFlow {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) {ηr ηu : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) (hu0 : ‖u 0‖ = 1)
    {t : ℝ} (ht : t ≥ (0 : ℝ)) :
    HasDerivAt (fun s ↦ polarParam (r s) (u s))
      ((-ηr t * gradWnLossR A b L (r t) (u t)) • u t +
        (r t / ‖u t‖) • (-ηu t • gradWnLossU A b L (r t) (u t))) t := by
  have hunorm : ‖u t‖ = 1 := (constant_norm hflow ht).trans hu0
  have hut : u t ≠ 0 := by intro h0; simp [h0] at hunorm
  rw [isWnGradientFlow_def] at hflow
  have hnorm_sq_deriv : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) 0 t := by
    have hu' := (hflow t ht).2
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, u s i ^ 2)
        (∑ i : Fin N, 2 * u t i ^ (2 - 1) * (-ηu t • gradWnLossU A b L (r t) (u t)) i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_euclidean_apply hu' i).fun_pow 2
    have hfun : (fun s ↦ ‖u s‖ ^ 2) = (fun s ↦ ∑ i : Fin N, u s i ^ 2) := by
      ext s; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    rw [hfun]; convert hsum using 1
    have horth : ⟪u t, -ηu t • gradWnLossU A b L (r t) (u t)⟫_ℝ = 0 := by
      simp only [gradWnLossU_def, inner_smul_right]
      rw [inner_self_sub_projU hut, mul_zero, mul_zero]
    rw [PiLp.inner_apply] at horth; simp only [RCLike.inner_apply, conj_trivial] at horth
    have hsum_eq : ∑ x : Fin N, 2 * u t x ^ (2 - 1) * (-ηu t • gradWnLossU A b L (r t) (u t)) x =
        2 * ∑ x : Fin N, (-ηu t • gradWnLossU A b L (r t) (u t)) x * u t x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by norm_num; ring
    linarith
  have hnorm_deriv : HasDerivAt (fun s ↦ ‖u s‖) 0 t := by
    have hsqrt := hnorm_sq_deriv.sqrt (by norm_num [hunorm])
    have hfun : (fun s ↦ Real.sqrt (‖u s‖ ^ 2)) = (fun s ↦ ‖u s‖) := by
      ext s; exact Real.sqrt_sq (norm_nonneg (u s))
    rw [hfun, Real.sqrt_sq (norm_nonneg (u t))] at hsqrt; simpa using hsqrt
  have hdiv : HasDerivAt (fun s ↦ r s / ‖u s‖) (-ηr t * gradWnLossR A b L (r t) (u t)) t := by
    simpa [hunorm] using (hflow t ht).1.fun_div hnorm_deriv (by norm_num [hunorm])
  have hfun : (fun s ↦ polarParam (r s) (u s)) = (fun s ↦ (r s / ‖u s‖) • u s) :=
    funext fun s ↦ polarParam_def (r s) (u s)
  rw [hfun]; simpa [add_comm] using hdiv.fun_smul (hflow t ht).2

/-- General trajectory reduction for weight-normalized gradient flow
(`\ref{lemma:dynamic_reduction}`, `\eqref{eq:dynamic_reduction}`). -/
theorem dynamic_reduction {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) {ηr ηu : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L ηr ηu r u) (hu0 : ‖u 0‖ = 1)
    {t : ℝ} (ht : t ≥ (0 : ℝ)) (hrt : r t ≠ 0) :
    let x := fun s ↦ polarParam (r s) (u s)
    HasDerivAt x
      (-(ηr t • projU (x t) (gradFactorizedLoss A b L (x t)) +
        ηu t • (‖x t‖ ^ 2 • gradFactorizedLoss A b L (x t) -
          ⟪x t, gradFactorizedLoss A b L (x t)⟫_ℝ • x t))) t := by
  dsimp only
  convert hasDerivAt_polarParam_of_isWnGradientFlow A b L hflow hu0 ht using 1
  have hunorm : ‖u t‖ = 1 := (constant_norm hflow ht).trans hu0
  have hut : u t ≠ 0 := by intro h0; simp [h0] at hunorm
  have hx_eq : polarParam (r t) (u t) = r t • u t := by simp [polarParam_def, hunorm]
  have hx_norm_sq : ‖polarParam (r t) (u t)‖ ^ 2 = r t ^ 2 := by
    rw [norm_polarParam_of_ne_zero (r t) hut, sq_abs]
  ext i
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    gradWnLossR_def, gradWnLossU_def, projU_apply, hunorm, one_mul, div_one, hx_eq,
    inner_smul_left, RCLike.conj_to_real]
  rw [← hx_eq, hx_norm_sq]; field_simp [hrt]; ring

/-- Specialization of `dynamic_reduction` to the time-dependent learning rate
$(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$
(`\ref{lemma:dynamic_reduction_dynamic_rate}`,
`\eqref{eq:dynamic_reduction_dynamic_rate}`). -/
theorem corollary_dynamic_reduction_dynamic_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) {t : ℝ} (ht : t ≥ (0 : ℝ)) :
    HasDerivAt (fun s ↦ polarParam (r s) (u s))
      (-(‖polarParam (r t) (u t)‖ ^ 2 • gradFactorizedLoss A b L (polarParam (r t) (u t)))) t := by
  convert hasDerivAt_polarParam_of_isWnGradientFlow A b L hflow hu0 ht using 1
  have hunorm : ‖u t‖ = 1 := (constant_norm hflow ht).trans hu0
  have hx_eq : polarParam (r t) (u t) = r t • u t := by simp [polarParam_def, hunorm]
  have hx_norm_sq : ‖polarParam (r t) (u t)‖ ^ 2 = r t ^ 2 := by
    rw [hx_eq, norm_smul, Real.norm_eq_abs, hunorm, mul_one, sq_abs]
  rw [hx_norm_sq]
  ext i
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    gradWnLossR_def, gradWnLossU_def, projU_apply, hunorm, div_one, one_pow, hx_eq]
  ring

/-- Specialization of `dynamic_reduction` to the time-dependent learning rate
$(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$
(`\ref{lemma:dynamic_reduction_dynamic_rate}`,
`\eqref{eq:dynamic_reduction_dynamic_rate}`). -/
theorem dynamic_reduction_dynamic_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) {t : ℝ} (ht : t ≥ (0 : ℝ)) :
    HasDerivAt (fun s ↦ polarParam (r s) (u s))
      (-(‖polarParam (r t) (u t)‖ ^ 2 • gradFactorizedLoss A b L (polarParam (r t) (u t)))) t :=
  corollary_dynamic_reduction_dynamic_rate A b L hflow hu0 ht

end DynamicReduction

/-! ### Specific Bregman Potential and Divergence
(`\ref{lemma:Bregman_divergence_non_increasing}`) -/

section SpecificBregman

/-- Specific polynomial/logarithmic Bregman potential $F$ (`\eqref{eq:Bregman_divergence_poly}`). -/
def specificBregmanPotential {N : ℕ} (L : ℕ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if L = 2 then (1 / 2 : ℝ) * ∑ i : Fin N, (z i * Real.log (z i) - z i)
  else ((L : ℝ) / (2 * (2 - (L : ℝ)))) * ∑ i : Fin N, z i ^ ((2 : ℝ) / (L : ℝ))

theorem specificBregmanPotential_def {N : ℕ} (L : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    specificBregmanPotential L z =
      if L = 2 then (1 / 2 : ℝ) * ∑ i : Fin N, (z i * Real.log (z i) - z i)
      else ((L : ℝ) / (2 * (2 - (L : ℝ)))) * ∑ i : Fin N, z i ^ ((2 : ℝ) / (L : ℝ)) := by
  unfold specificBregmanPotential; rfl

/-- Gradient $\nabla F$ of the specific Bregman potential (`\eqref{eq:Bregman_divergence_poly}`). -/
def gradSpecificBregmanPotential {N : ℕ} (L : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  if L = 2 then (1 / 2 : ℝ) • vecLog z
  else ((1 : ℝ) / (2 - (L : ℝ))) • hadamardPowReal z ((2 : ℝ) / (L : ℝ) - 1)

theorem gradSpecificBregmanPotential_def {N : ℕ} (L : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    gradSpecificBregmanPotential L z =
      if L = 2 then (1 / 2 : ℝ) • vecLog z
      else ((1 : ℝ) / (2 - (L : ℝ))) • hadamardPowReal z ((2 : ℝ) / (L : ℝ) - 1) := by
  unfold gradSpecificBregmanPotential; rfl

@[simp]
theorem gradSpecificBregmanPotential_apply {N : ℕ} (L : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    gradSpecificBregmanPotential L z i =
      if L = 2 then (1 / 2 : ℝ) * Real.log (z i)
      else ((1 : ℝ) / (2 - (L : ℝ))) * z i ^ ((2 : ℝ) / (L : ℝ) - 1) := by
  unfold gradSpecificBregmanPotential
  split_ifs <;> simp

/-- Specific Bregman divergence $D_F(\mathbf{z}, \mathbf{q})$ associated with
`specificBregmanPotential L`. -/
def specificBregmanDiv {N : ℕ} (L : ℕ) (z q : EuclideanSpace ℝ (Fin N)) : ℝ :=
  bregmanDiv (specificBregmanPotential L) (gradSpecificBregmanPotential L) z q

theorem specificBregmanDiv_def {N : ℕ} (L : ℕ) (z q : EuclideanSpace ℝ (Fin N)) :
    specificBregmanDiv L z q =
      bregmanDiv (specificBregmanPotential L) (gradSpecificBregmanPotential L) z q := by
  unfold specificBregmanDiv; rfl

/-- Coordinatewise summand of `specificBregmanDiv L z q`. -/
def bregmanTerm (L : ℕ) (a b : ℝ) : ℝ :=
  if L = 2 then (1 / 2 : ℝ) * (a * Real.log a - a * Real.log b - a + b)
  else
    let α : ℝ := (2 : ℝ) / (L : ℝ)
    ((L : ℝ) / (2 * (2 - (L : ℝ)))) * (a ^ α - b ^ α) -
      ((1 : ℝ) / (2 - (L : ℝ))) * b ^ (α - 1) * (a - b)

theorem bregmanTerm_def (L : ℕ) (a b : ℝ) :
    bregmanTerm L a b =
      if L = 2 then (1 / 2 : ℝ) * (a * Real.log a - a * Real.log b - a + b)
      else
        let α : ℝ := (2 : ℝ) / (L : ℝ)
        ((L : ℝ) / (2 * (2 - (L : ℝ)))) * (a ^ α - b ^ α) -
          ((1 : ℝ) / (2 - (L : ℝ))) * b ^ (α - 1) * (a - b) := by
  unfold bregmanTerm; rfl

theorem specificBregmanDiv_eq_sum {N : ℕ} (L : ℕ) (z q : EuclideanSpace ℝ (Fin N)) :
    specificBregmanDiv L z q = ∑ i : Fin N, bregmanTerm L (z i) (q i) := by
  rw [specificBregmanDiv_def, bregmanDiv_def, PiLp.inner_apply]
  by_cases hL : L = 2 <;>
  · simp only [specificBregmanPotential_def, hL, ↓reduceIte, gradSpecificBregmanPotential_apply,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial, bregmanTerm_def, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem bregmanTerm_gt_two_eq {L : ℕ} (hL : 3 ≤ L) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    bregmanTerm L a b =
      (1 / (2 * ((L : ℝ) - 2))) *
        (((L : ℝ) - 2) * b ^ ((2 : ℝ) / (L : ℝ)) +
          2 * b ^ ((2 : ℝ) / (L : ℝ) - 1) * a - (L : ℝ) * a ^ ((2 : ℝ) / (L : ℝ))) := by
  have hL_ne2 : L ≠ 2 := by omega
  obtain ⟨hL_pos, hLsub2_pos, _, _⟩ := cast_sub_two_pos_and_alpha_bounds hL
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
  have h2subL : (2 : ℝ) - (L : ℝ) ≠ 0 := by linarith
  have hLsub2 : (L : ℝ) - 2 ≠ 0 := ne_of_gt hLsub2_pos
  have hb_split : b ^ ((2 : ℝ) / (L : ℝ) - 1) * b = b ^ ((2 : ℝ) / (L : ℝ)) := by
    conv_rhs => rw [show (2 : ℝ) / (L : ℝ) = ((2 : ℝ) / (L : ℝ) - 1) + 1 by ring]
    rw [Real.rpow_add hb, Real.rpow_one]
  simp only [bregmanTerm_def, hL_ne2, ↓reduceIte]
  rw [show (2 : ℝ) / (L : ℝ) - 1 = (2 - (L : ℝ)) / (L : ℝ) by field_simp [hL_ne]]
  field_simp [h2subL, hLsub2]
  rw [show (2 - (L : ℝ)) / (L : ℝ) = (2 : ℝ) / (L : ℝ) - 1 by field_simp [hL_ne]]
  calc ((L : ℝ) * (a ^ ((2 : ℝ) / (L : ℝ)) - b ^ ((2 : ℝ) / (L : ℝ))) -
        2 * b ^ ((2 : ℝ) / (L : ℝ) - 1) * (a - b)) * ((L : ℝ) - 2)
      = ((L : ℝ) * a ^ ((2 : ℝ) / (L : ℝ)) - (L : ℝ) * b ^ ((2 : ℝ) / (L : ℝ)) -
          2 * b ^ ((2 : ℝ) / (L : ℝ) - 1) * a + 2 * (b ^ ((2 : ℝ) / (L : ℝ) - 1) * b)) *
          ((L : ℝ) - 2) := by ring
    _ = (2 - (L : ℝ)) * (b ^ ((2 : ℝ) / (L : ℝ)) * ((L : ℝ) - 2) +
          2 * b ^ ((2 : ℝ) / (L : ℝ) - 1) * a - (L : ℝ) * a ^ ((2 : ℝ) / (L : ℝ))) := by
        rw [hb_split]; ring

theorem bregmanTerm_nonneg {L : ℕ} (hL : 2 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ bregmanTerm L a b := by
  by_cases hL2 : L = 2
  · simp only [bregmanTerm_def, hL2, ↓reduceIte]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [le_of_lt hb]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
      rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ha_pos)
      have hdiv_cancel : a * (b / a) = b := mul_div_cancel₀ b (ne_of_gt ha_pos)
      nlinarith
  · have hL3 : 3 ≤ L := by omega
    rw [bregmanTerm_gt_two_eq hL3 a hb]
    obtain ⟨hL_pos, hLsub2_pos, hα_pos, hα_lt_one⟩ := cast_sub_two_pos_and_alpha_bounds hL3
    set α : ℝ := (2 : ℝ) / (L : ℝ)
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow (ne_of_gt hα_pos)]
      have h1 : 0 ≤ ((L : ℝ) - 2) * b ^ α :=
        mul_nonneg (le_of_lt hLsub2_pos) (Real.rpow_nonneg (le_of_lt hb) _)
      have h2 : 0 ≤ (1 / (2 * ((L : ℝ) - 2))) := by positivity
      nlinarith
    · have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - α) (w₂ := α)
        (p₁ := b ^ α) (p₂ := b ^ (α - 1) * a)
        (sub_nonneg.mpr (le_of_lt hα_lt_one)) (le_of_lt hα_pos)
        (Real.rpow_nonneg (le_of_lt hb) α)
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hb) (α - 1)) (le_of_lt ha_pos))
        (sub_add_cancel 1 α)
      have hgm_eq : (b ^ α) ^ (1 - α) * (b ^ (α - 1) * a) ^ α = a ^ α := by
        rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hb) _) (le_of_lt ha_pos),
          ← Real.rpow_mul (le_of_lt hb), ← Real.rpow_mul (le_of_lt hb), ← mul_assoc,
          ← Real.rpow_add hb, show α * (1 - α) + (α - 1) * α = 0 by ring,
          Real.rpow_zero, one_mul]
      rw [hgm_eq] at hgm
      have hscale := mul_le_mul_of_nonneg_left hgm (le_of_lt hL_pos)
      have hL_alpha : (L : ℝ) * α = 2 := by simp [α, mul_div_cancel₀ _ (ne_of_gt hL_pos)]
      have hL_one_sub_alpha : (L : ℝ) * (1 - α) = (L : ℝ) - 2 := by rw [mul_sub, mul_one, hL_alpha]
      rw [mul_add, ← mul_assoc, hL_one_sub_alpha, ← mul_assoc, hL_alpha] at hscale
      have hcoef : 0 ≤ (1 / (2 * ((L : ℝ) - 2))) := by positivity
      nlinarith

theorem bregmanTerm_eq_zero_iff {L : ℕ} (hL : 2 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    bregmanTerm L a b = 0 ↔ a = b := by
  constructor
  · intro hzero
    by_cases hL2 : L = 2
    · simp only [bregmanTerm_def, hL2, ↓reduceIte, mul_eq_zero, one_div, inv_eq_zero,
        OfNat.ofNat_ne_zero, false_or] at hzero
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp at hzero; linarith
      · by_contra hne
        have hx_ne : b / a - 1 ≠ 0 := fun h1 ↦
          hne ((div_eq_one_iff_eq (ne_of_gt ha_pos)).mp (sub_eq_zero.mp h1)).symm
        have hexp_lt := Real.add_one_lt_exp hx_ne
        rw [sub_add_cancel] at hexp_lt
        have hlog_eq : Real.log (b / a) = b / a - 1 := by
          rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha_pos)]
          apply mul_left_cancel₀ (ne_of_gt ha_pos)
          rw [mul_sub, mul_sub, mul_div_cancel₀ b (ne_of_gt ha_pos), mul_one]
          linarith
        have hself : b / a < b / a := by
          calc b / a < Real.exp (b / a - 1) := hexp_lt
            _ = Real.exp (Real.log (b / a)) := by rw [hlog_eq]
            _ = b / a := Real.exp_log (div_pos hb ha_pos)
        exact lt_irrefl _ hself
    · have hL3 : 3 ≤ L := by omega
      rw [bregmanTerm_gt_two_eq hL3 a hb] at hzero
      obtain ⟨hL_pos, hLsub2_pos, hα_pos, hα_lt_one⟩ := cast_sub_two_pos_and_alpha_bounds hL3
      set α : ℝ := (2 : ℝ) / (L : ℝ)
      have hnum : ((L : ℝ) - 2) * b ^ α + 2 * b ^ (α - 1) * a - (L : ℝ) * a ^ α = 0 := by
        rcases mul_eq_zero.mp hzero with h1 | h2
        · exact absurd h1 (ne_of_gt (by positivity))
        · exact h2
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [Real.zero_rpow (ne_of_gt hα_pos)] at hnum
        have hpos : 0 < ((L : ℝ) - 2) * b ^ α := mul_pos hLsub2_pos (Real.rpow_pos_of_pos hb _)
        linarith
      · by_contra hne
        set p₁ : ℝ := b ^ α
        set p₂ : ℝ := b ^ (α - 1) * a
        have hp₁_pos : 0 < p₁ := Real.rpow_pos_of_pos hb _
        have hp₂_pos : 0 < p₂ := mul_pos (Real.rpow_pos_of_pos hb _) ha_pos
        have hp_ne : p₁ ≠ p₂ := by
          intro heq
          have hb_split : b ^ (α - 1) * b = p₁ := by
            simp only [p₁]
            conv_rhs => rw [show α = (α - 1) + 1 by ring]
            rw [Real.rpow_add hb, Real.rpow_one]
          rw [← hb_split] at heq
          exact hne (mul_left_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hb _)) heq).symm
        set M : ℝ := (1 - α) * p₁ + α * p₂
        have hM_pos : 0 < M := by have : 0 < 1 - α := sub_pos.mpr hα_lt_one; positivity
        have hL_alpha : (L : ℝ) * α = 2 := by simp [α, mul_div_cancel₀ _ (ne_of_gt hL_pos)]
        have hL_one_sub_alpha : (L : ℝ) * (1 - α) = (L : ℝ) - 2 := by
          rw [mul_sub, mul_one, hL_alpha]
        have hgm_eq : p₁ ^ (1 - α) * p₂ ^ α = a ^ α := by
          simp only [p₁, p₂]
          rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hb) _) (le_of_lt ha_pos),
            ← Real.rpow_mul (le_of_lt hb), ← Real.rpow_mul (le_of_lt hb), ← mul_assoc,
            ← Real.rpow_add hb, show α * (1 - α) + (α - 1) * α = 0 by ring,
            Real.rpow_zero, one_mul]
        have hM_eq : M = a ^ α := by
          rw [← hgm_eq]
          apply mul_left_cancel₀ (ne_of_gt hL_pos)
          simp only [M, p₁, p₂] at *
          rw [mul_add, ← mul_assoc, hL_one_sub_alpha, ← mul_assoc, hL_alpha, hgm_eq]
          linarith
        have h1_ne : p₁ / M - 1 ≠ 0 := by
          intro h1
          have hp₁_M : p₁ = M := (div_eq_one_iff_eq (ne_of_gt hM_pos)).mp (sub_eq_zero.mp h1)
          have : α * (p₁ - p₂) = 0 := by simp only [M] at hp₁_M; linarith
          rcases mul_eq_zero.mp this with hα0 | hp0
          · linarith
          · exact hp_ne (sub_eq_zero.mp hp0)
        have hlt1 : (p₁ / M) ^ (1 - α) < Real.exp ((1 - α) * (p₁ / M - 1)) := by
          have h := Real.rpow_lt_rpow (div_nonneg (le_of_lt hp₁_pos) (le_of_lt hM_pos))
            (by simpa using Real.add_one_lt_exp h1_ne) (sub_pos.mpr hα_lt_one)
          rwa [← Real.exp_mul, mul_comm] at h
        have hle2 : (p₂ / M) ^ α ≤ Real.exp (α * (p₂ / M - 1)) := by
          have h := Real.rpow_le_rpow (div_nonneg (le_of_lt hp₂_pos) (le_of_lt hM_pos))
            (by simpa using Real.add_one_le_exp (p₂ / M - 1)) (le_of_lt hα_pos)
          rwa [← Real.exp_mul, mul_comm] at h
        have hprod_lt : (p₁ / M) ^ (1 - α) * (p₂ / M) ^ α < 1 := by
          calc (p₁ / M) ^ (1 - α) * (p₂ / M) ^ α
              < Real.exp ((1 - α) * (p₁ / M - 1)) * Real.exp (α * (p₂ / M - 1)) :=
                mul_lt_mul_of_nonneg_of_pos hlt1 hle2
                  (Real.rpow_nonneg (div_nonneg (le_of_lt hp₁_pos) (le_of_lt hM_pos)) (1 - α))
                  (Real.exp_pos _)
            _ = Real.exp ((1 - α) * (p₁ / M - 1) + α * (p₂ / M - 1)) := (Real.exp_add _ _).symm
            _ = 1 := by
                have hexp : (1 - α) * (p₁ / M - 1) + α * (p₂ / M - 1) = 0 := by
                  have hdiv_sum : (1 - α) * (p₁ / M) + α * (p₂ / M) = 1 := by
                    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_self (ne_of_gt hM_pos)]
                  linarith
                rw [hexp, Real.exp_zero]
        have hdiv_eq1 : (p₁ / M) ^ (1 - α) * (p₂ / M) ^ α = 1 := by
          rw [Real.div_rpow (le_of_lt hp₁_pos) (le_of_lt hM_pos),
            Real.div_rpow (le_of_lt hp₂_pos) (le_of_lt hM_pos), div_mul_div_comm,
            ← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one, hgm_eq, hM_eq,
            div_self (ne_of_gt (Real.rpow_pos_of_pos ha_pos _))]
        linarith
  · rintro rfl
    by_cases hL2 : L = 2 <;> simp [bregmanTerm_def, hL2]

theorem bregmanTerm_upper_bound {L : ℕ} (hL : 2 ≤ L) {a C : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, ∀ y : ℝ, 0 < y → bregmanTerm L a y ≤ C → y ≤ B := by
  by_cases hL2 : L = 2
  · refine ⟨2 * (2 * max C 0 + a * Real.log (2 * a + 1) - a * Real.log a + a), fun y hy hle ↦ ?_⟩
    simp only [bregmanTerm_def, hL2, ↓reduceIte] at hle
    have hk_pos : 0 < 2 * a + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hk_pos)
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hk_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha
    have hdiv_cancel : a * (y / (2 * a + 1)) ≤ (1 / 2 : ℝ) * y := by
      rw [← mul_div_assoc, div_le_iff₀ hk_pos]
      nlinarith [sq_nonneg a, mul_nonneg ha (le_of_lt hy)]
    linarith [le_max_left C 0]
  · have hL3 : 3 ≤ L := by omega
    obtain ⟨hL_pos, hLsub2_pos, hα_pos, _⟩ := cast_sub_two_pos_and_alpha_bounds hL3
    set α : ℝ := (2 : ℝ) / (L : ℝ)
    set M : ℝ := max (2 * C + ((L : ℝ) / ((L : ℝ) - 2)) * a ^ α) 0
    refine ⟨M ^ (1 / α), fun y hy hle ↦ ?_⟩
    rw [bregmanTerm_gt_two_eq hL3 a hy] at hle
    have h1 : ((L : ℝ) - 2) * y ^ α + 2 * y ^ (α - 1) * a - (L : ℝ) * a ^ α ≤
        2 * ((L : ℝ) - 2) * C := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at hle; linarith
    have h2 : 0 ≤ 2 * y ^ (α - 1) * a := by
      have : 0 ≤ y ^ (α - 1) := Real.rpow_nonneg (le_of_lt hy) _; positivity
    have h3 : y ^ α ≤ M := by
      have h4 : y ^ α ≤ 2 * C + ((L : ℝ) / ((L : ℝ) - 2)) * a ^ α := by
        rw [div_mul_eq_mul_div, add_div' _ _ _ (ne_of_gt hLsub2_pos), le_div_iff₀ hLsub2_pos]
        linarith
      exact h4.trans (le_max_left _ _)
    calc y = (y ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul (le_of_lt hy), mul_one_div_cancel (ne_of_gt hα_pos), Real.rpow_one]
      _ ≤ M ^ (1 / α) := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hy) _) h3 (by positivity)

/-- Non-negativity of the specific Bregman divergence $D_F(\mathbf{z}, \mathbf{q}) \ge 0$ for
$\mathbf{z} \ge 0$ and $\mathbf{q} > 0$. -/
theorem specificBregmanDiv_nonneg {N : ℕ} {L : ℕ} (hL : 2 ≤ L)
    {z q : EuclideanSpace ℝ (Fin N)} (hz : isNonnegVec z) (hq : isPosVec q) :
    0 ≤ specificBregmanDiv L z q := by
  rw [specificBregmanDiv_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦
    bregmanTerm_nonneg hL (isNonnegVec_iff.mp hz i) (isPosVec_iff.mp hq i)

/-- Identity of indiscernibles for the specific Bregman divergence:
$D_F(\mathbf{z}, \mathbf{q}) = 0 \iff \mathbf{z} = \mathbf{q}$ for $\mathbf{z} \ge 0$ and
$\mathbf{q} > 0$. -/
theorem specificBregmanDiv_eq_zero_iff {N : ℕ} {L : ℕ} (hL : 2 ≤ L)
    {z q : EuclideanSpace ℝ (Fin N)} (hz : isNonnegVec z) (hq : isPosVec q) :
    specificBregmanDiv L z q = 0 ↔ z = q := by
  rw [specificBregmanDiv_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      bregmanTerm_nonneg hL (isNonnegVec_iff.mp hz i) (isPosVec_iff.mp hq i)]
  simp only [Finset.mem_univ, forall_true_left,
    bregmanTerm_eq_zero_iff hL (isNonnegVec_iff.mp hz _) (isPosVec_iff.mp hq _)]
  exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ by rw [h]⟩

/-- Derivative of $D_F(\mathbf{z}, \mathbf{x}(t)^{\odot L})$ along any curve solving
$\mathbf{x}'(t) = -c \nabla \mathcal{L}(\mathbf{x}(t))$. -/
theorem hasDerivAt_specificBregmanDiv_of_hasDerivAt_grad {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {c t : ℝ}
    (hx : HasDerivAt x (-(c • gradFactorizedLoss A b L (x t))) t)
    (hxt_pos : isPosVec (x t)) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ nonnegSolSet A b) :
    HasDerivAt (fun s ↦ specificBregmanDiv L z (hadamardPowNat (x s) L))
      (-2 * (L : ℝ) * c * factorizedLoss A b L (x t)) t := by
  have hfun : (fun s ↦ specificBregmanDiv L z (hadamardPowNat (x s) L)) =
      (fun s ↦ ∑ i : Fin N, bregmanTerm L (z i) (x s i ^ L)) := by
    ext s; rw [specificBregmanDiv_eq_sum]; simp
  rw [hfun]
  have hAz : A.toEuclideanLin z = b := (mem_nonnegSolSet_iff.mp hz).2
  have h_inner_eq :
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b),
        hadamardPowNat (x t) L - z⟫_ℝ =
      ‖A.toEuclideanLin (hadamardPowNat (x t) L) - b‖ ^ 2 := by
    rw [inner_transpose_mulVec_eq, map_sub, hAz, real_inner_self_eq_norm_sq]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hL2 : L = 2
  · subst hL2
    have hterm_deriv : ∀ i : Fin N,
        HasDerivAt (fun s ↦ bregmanTerm 2 (z i) (x s i ^ 2))
          (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) 2) - b)) i *
            (x t i ^ 2 - z i))) t := by
      intro i
      have hxti : 0 < x t i := isPosVec_iff.mp hxt_pos i
      have hxi : HasDerivAt (fun s ↦ x s i)
          (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) 2) - b)) i *
            x t i)) t := by
        convert hasDerivAt_euclidean_apply hx i using 1
        simp [gradFactorizedLoss_apply, mul_assoc]
      have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < x s i :=
        continuousAt_const.eventually_lt hxi.continuousAt hxti
      have hlog_eq : (fun s ↦ Real.log (x s i ^ 2)) =ᶠ[𝓝 t] (fun s ↦ 2 * Real.log (x s i)) := by
        filter_upwards [hpos_ev] with s hs
        rw [Real.log_pow]; norm_num
      have hlog : HasDerivAt (fun s ↦ Real.log (x s i ^ 2))
          (2 * ((-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) 2) - b)) i *
            x t i)) / x t i)) t :=
        ((hxi.log (ne_of_gt hxti)).const_mul 2).congr_of_eventuallyEq hlog_eq
      have hsq : HasDerivAt (fun s ↦ x s i ^ 2)
          (2 * x t i ^ 1 *
            (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) 2) - b)) i *
              x t i))) t := by simpa using hxi.fun_pow 2
      have hcomb :=
        ((hlog.const_mul (z i)).const_sub (z i * Real.log (z i)) |>.sub_const (z i)).add hsq
      simp only [bregmanTerm_def, ↓reduceIte]
      convert hcomb.const_mul (1 / 2 : ℝ) using 1
      field_simp [ne_of_gt hxti]; ring
    convert HasDerivAt.fun_sum fun i _ ↦ hterm_deriv i using 1
    rw [factorizedLoss_def, ← h_inner_eq, PiLp.inner_apply]
    simp only [hadamardPowNat_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    norm_num; ring
  · have hL3 : 3 ≤ L := by omega
    obtain ⟨_, hLsub2_pos, _, _⟩ := cast_sub_two_pos_and_alpha_bounds hL3
    have h2subL_ne : (2 : ℝ) - (L : ℝ) ≠ 0 := by linarith
    have hterm_deriv : ∀ i : Fin N,
        HasDerivAt (fun s ↦ bregmanTerm L (z i) (x s i ^ L))
          (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
            (x t i ^ L - z i))) t := by
      intro i
      have hxti : 0 < x t i := isPosVec_iff.mp hxt_pos i
      have hxi : HasDerivAt (fun s ↦ x s i)
          (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
            x t i ^ (L - 1))) t := by
        convert hasDerivAt_euclidean_apply hx i using 1
        simp [gradFactorizedLoss_apply, mul_assoc]
      have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < x s i :=
        continuousAt_const.eventually_lt hxi.continuousAt hxti
      have hrpow1_eq : (fun s ↦ (x s i ^ L) ^ ((2 : ℝ) / (L : ℝ))) =ᶠ[𝓝 t]
          (fun s ↦ x s i ^ 2) := by
        filter_upwards [hpos_ev] with s hs
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs),
          mul_div_cancel₀ _ hL_ne, Real.rpow_two]
      have hrpow2_eq :
          (fun s ↦ (x s i ^ L) ^ ((2 : ℝ) / (L : ℝ) - 1) * (z i - x s i ^ L)) =ᶠ[𝓝 t]
          (fun s ↦ x s i ^ ((2 : ℝ) - (L : ℝ)) * z i - x s i ^ 2) := by
        filter_upwards [hpos_ev] with s hs
        rw [← Real.rpow_natCast (x s i) L, ← Real.rpow_mul (le_of_lt hs),
          show (L : ℝ) * ((2 : ℝ) / (L : ℝ) - 1) = (2 : ℝ) - (L : ℝ) by field_simp [hL_ne],
          mul_sub, ← Real.rpow_add hs, sub_add_cancel, Real.rpow_two]
      have hsq : HasDerivAt (fun s ↦ x s i ^ 2)
          (2 * x t i ^ 1 *
            (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              x t i ^ (L - 1)))) t := by simpa using hxi.fun_pow 2
      have hd1 : HasDerivAt (fun s ↦ (x s i ^ L) ^ ((2 : ℝ) / (L : ℝ)))
          (2 * x t i ^ 1 *
            (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              x t i ^ (L - 1)))) t := hsq.congr_of_eventuallyEq hrpow1_eq
      have hd2_a : HasDerivAt (fun s ↦ x s i ^ ((2 : ℝ) - (L : ℝ)) * z i)
          (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              x t i ^ (L - 1)) * ((2 : ℝ) - (L : ℝ)) *
            x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * z i) t :=
        (HasDerivAt.rpow_const (p := (2 : ℝ) - (L : ℝ)) hxi (Or.inl (ne_of_gt hxti))).mul_const
          (z i)
      have hd2 : HasDerivAt (fun s ↦ (x s i ^ L) ^ ((2 : ℝ) / (L : ℝ) - 1) * (z i - x s i ^ L))
          (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              x t i ^ (L - 1)) * ((2 : ℝ) - (L : ℝ)) * x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * z i -
            2 * x t i ^ 1 *
              (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
                x t i ^ (L - 1)))) t :=
        (hd2_a.sub hsq).congr_of_eventuallyEq hrpow2_eq
      have hterm_eq : (fun s ↦ bregmanTerm L (z i) (x s i ^ L)) =
          (fun s ↦ ((L : ℝ) / (2 * (2 - (L : ℝ)))) * (z i ^ ((2 : ℝ) / (L : ℝ)) -
              (x s i ^ L) ^ ((2 : ℝ) / (L : ℝ))) -
            ((1 : ℝ) / (2 - (L : ℝ))) *
              ((x s i ^ L) ^ ((2 : ℝ) / (L : ℝ) - 1) * (z i - x s i ^ L))) := by
        ext s; simp [bregmanTerm_def, hL2, mul_assoc]
      rw [hterm_eq]
      convert ((hd1.const_sub (z i ^ ((2 : ℝ) / (L : ℝ)))).const_mul
        ((L : ℝ) / (2 * (2 - (L : ℝ))))).sub (hd2.const_mul ((1 : ℝ) / (2 - (L : ℝ)))) using 1
      have hcancel_pow : x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * x t i ^ (L - 1) = 1 := by
        rw [← Real.rpow_natCast (x t i) (L - 1), ← Real.rpow_add hxti,
          Nat.cast_sub (by omega), Nat.cast_one,
          show (2 : ℝ) - (L : ℝ) - 1 + ((L : ℝ) - 1) = 0 by ring, Real.rpow_zero]
      have hcombine_pow : x t i ^ 1 * x t i ^ (L - 1) = x t i ^ L := by
        rw [← pow_add, show 1 + (L - 1) = L by omega]
      field_simp [h2subL_ne]
      calc -(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              (x t i ^ L - z i) * (2 - (L : ℝ)))
          = -(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              (x t i ^ 1 * x t i ^ (L - 1) -
                z i * (x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * x t i ^ (L - 1))) *
              (2 - (L : ℝ))) := by
              rw [hcancel_pow, hcombine_pow, mul_one]
        _ = _ := by ring
    convert HasDerivAt.fun_sum fun i _ ↦ hterm_deriv i using 1
    rw [factorizedLoss_def, ← h_inner_eq, PiLp.inner_apply]
    simp only [hadamardPowNat_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hL_ne]

/-- Time derivative of $D_F(\mathbf{z}, \tilde{\mathbf{x}}(t))$ along weight-normalized gradient
flow with $(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$
(`\ref{lemma:Bregman_divergence_non_increasing}`,
`\eqref{eq:Bregman_divergence_non_increasing}`). -/
theorem bregman_divergence_non_increasing {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ nonnegSolSet A b)
    {t : ℝ} (ht : t ≥ (0 : ℝ)) (hrt : 0 < r t) (hut : isPosVec (u t)) :
    HasDerivAt (fun s ↦ specificBregmanDiv L z (hadamardPowNat (polarParam (r s) (u s)) L))
      (-2 * (L : ℝ) * ‖polarParam (r t) (u t)‖ ^ 2 *
        factorizedLoss A b L (polarParam (r t) (u t))) t := by
  have hx_deriv := corollary_dynamic_reduction_dynamic_rate A b L hflow hu0 ht
  have hunorm : ‖u t‖ = 1 := (constant_norm hflow ht).trans hu0
  have hxt_pos : isPosVec (polarParam (r t) (u t)) := isPosVec_iff.mpr fun i ↦ by
    simp only [polarParam_apply, hunorm, div_one]
    exact mul_pos hrt (isPosVec_iff.mp hut i)
  exact hasDerivAt_specificBregmanDiv_of_hasDerivAt_grad A b hL hx_deriv hxt_pos hz

private lemma hasDerivAt_gradSpecificBregmanPotential_apply {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {c t : ℝ}
    (hx : HasDerivAt x (-(c • gradFactorizedLoss A b L (x t))) t)
    (hxt_pos : isPosVec (x t)) (i : Fin N) :
    HasDerivAt (fun s ↦ gradSpecificBregmanPotential L (hadamardPowNat (x s) L) i)
      (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i)) t := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxti : 0 < x t i := isPosVec_iff.mp hxt_pos i
  by_cases hL2 : L = 2
  · subst hL2
    have hxi : HasDerivAt (fun s ↦ x s i)
        (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) 2) - b)) i *
          x t i)) t := by
      convert hasDerivAt_euclidean_apply hx i using 1
      simp [gradFactorizedLoss_apply, mul_assoc]
    have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < x s i :=
      continuousAt_const.eventually_lt hxi.continuousAt hxti
    have heq : (fun s ↦ gradSpecificBregmanPotential 2 (hadamardPowNat (x s) 2) i) =ᶠ[𝓝 t]
        (fun s ↦ Real.log (x s i)) := by
      filter_upwards [hpos_ev] with s hs
      simp only [gradSpecificBregmanPotential_apply, ↓reduceIte, hadamardPowNat_apply]
      rw [Real.log_pow]; norm_num; ring
    refine ((hxi.log (ne_of_gt hxti)).congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp [ne_of_gt hxti]
  · have hL3 : 3 ≤ L := by omega
    obtain ⟨_, hLsub2_pos, _, _⟩ := cast_sub_two_pos_and_alpha_bounds hL3
    have h2subL_ne : (2 : ℝ) - (L : ℝ) ≠ 0 := by linarith
    have hxi : HasDerivAt (fun s ↦ x s i)
        (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
          x t i ^ (L - 1))) t := by
      convert hasDerivAt_euclidean_apply hx i using 1
      simp [gradFactorizedLoss_apply, mul_assoc]
    have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < x s i :=
      continuousAt_const.eventually_lt hxi.continuousAt hxti
    have heq : (fun s ↦ gradSpecificBregmanPotential L (hadamardPowNat (x s) L) i) =ᶠ[𝓝 t]
        (fun s ↦ ((1 : ℝ) / (2 - (L : ℝ))) * x s i ^ ((2 : ℝ) - (L : ℝ))) := by
      filter_upwards [hpos_ev] with s hs
      simp only [gradSpecificBregmanPotential_apply, hL2, ↓reduceIte, hadamardPowNat_apply]
      rw [← Real.rpow_natCast (x s i) L, ← Real.rpow_mul (le_of_lt hs),
        show (L : ℝ) * ((2 : ℝ) / (L : ℝ) - 1) = (2 : ℝ) - (L : ℝ) by field_simp [hL_ne]]
    have hd := ((HasDerivAt.rpow_const (p := (2 : ℝ) - (L : ℝ)) hxi
      (Or.inl (ne_of_gt hxti))).const_mul ((1 : ℝ) / (2 - (L : ℝ)))).congr_of_eventuallyEq heq
    refine hd.congr_deriv ?_
    have hcancel_pow : x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * x t i ^ (L - 1) = 1 := by
      rw [← Real.rpow_natCast (x t i) (L - 1), ← Real.rpow_add hxti,
        Nat.cast_sub (by omega), Nat.cast_one,
        show (2 : ℝ) - (L : ℝ) - 1 + ((L : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    have h1 : ((1 : ℝ) / (2 - (L : ℝ))) *
          (-(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              x t i ^ (L - 1)) * ((2 : ℝ) - (L : ℝ)) *
            x t i ^ ((2 : ℝ) - (L : ℝ) - 1)) =
        -(c * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
            (x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * x t i ^ (L - 1))) := by
      field_simp [h2subL_ne]
    rw [h1, hcancel_pow, mul_one]

/-- Conservation of $\langle \nabla F(\mathbf{x}(t)^{\odot L}), \mathbf{v} \rangle$ for
$\mathbf{v} \in \ker(\mathbf{A})$ along $\mathbf{x}'(t) = -c(t) \nabla \mathcal{L}(\mathbf{x}(t))$.
-/
theorem inner_gradSpecificBregmanPotential_const {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {c : ℝ → ℝ}
    (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (-(c t • gradFactorizedLoss A b L (x t))) t)
    (hx_pos : ∀ t ≥ (0 : ℝ), isPosVec (x t))
    {v : EuclideanSpace ℝ (Fin N)} (hv : A.toEuclideanLin v = 0) {t : ℝ} (ht : 0 ≤ t) :
    ⟪gradSpecificBregmanPotential L (hadamardPowNat (x t) L), v⟫_ℝ =
      ⟪gradSpecificBregmanPotential L (hadamardPowNat (x 0) L), v⟫_ℝ := by
  refine const_of_hasDerivAt_zero_Ici
    (f := fun τ ↦ ⟪gradSpecificBregmanPotential L (hadamardPowNat (x τ) L), v⟫_ℝ)
    (fun s hs ↦ ?_) ht
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N,
      gradSpecificBregmanPotential L (hadamardPowNat (x τ) L) i * v i)
      (∑ i : Fin N,
        (-(c s * (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x s) L) - b)) i)) *
          v i) s :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_gradSpecificBregmanPotential_apply A b hL
        (hx s hs) (hx_pos s hs) i).mul_const (v i)
  have hfun : (fun τ ↦ ⟪gradSpecificBregmanPotential L (hadamardPowNat (x τ) L), v⟫_ℝ) =
      (fun τ ↦ ∑ i : Fin N, gradSpecificBregmanPotential L (hadamardPowNat (x τ) L) i * v i) := by
    ext τ; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hfun]; convert hsum using 1
  have horth :
      ⟪-(c s • Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x s) L) - b)), v⟫_ℝ = 0 := by
    rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_transpose_mulVec_eq, hv,
      inner_zero_right, mul_zero, neg_zero]
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth.symm

end SpecificBregman

end Papers.arxiv_2305_05448
