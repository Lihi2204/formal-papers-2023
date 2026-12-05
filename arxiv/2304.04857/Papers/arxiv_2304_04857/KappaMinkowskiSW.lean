module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.KappaMinkowski
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seiberg-Witten Equivalence of $\kappa$-Minkowski Realizations (Appendix E)

This module formalizes Appendix E of V. G. Kupriyanov, M. A. Kurkov, and
P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».kappaAuxG` and `Papers.«arxiv-2304.04857».kappaAuxGDeriv`:
  The auxiliary functions $g(z) = \sqrt{z^2 + 1} + z$ and
  $g'(z) = \frac{\sqrt{z^2 + 1} + z}{\sqrt{z^2 + 1}}$ (Eq. (E.1)).
* `Papers.«arxiv-2304.04857».kappaOldGamma` and `Papers.«arxiv-2304.04857».kappaOldRho`:
  The previously known $\kappa$-Minkowski matrices $\tilde{\gamma}(A)$ and $\tilde{\rho}(A)$ from
  [Kupriyanov:2020axe, Kupriyanov:2021aet] (Eqs. (E.2)–(E.3), with uniform denominator $2$ across
  spatial entries $b \in \{1, 2, 3\}$).
* `Papers.«arxiv-2304.04857».kappaOldGamma_zero`,
  `Papers.«arxiv-2304.04857».kappaOldRho_zero`,
  `Papers.«arxiv-2304.04857».kappaOldGamma_commutativeMatrixLimit`, and
  `Papers.«arxiv-2304.04857».kappaOldRho_commutativeMatrixLimit`:
  Zero-parameter reductions $\tilde{\gamma}(0, A) = \tilde{\rho}(0, A) = \mathbb{1}$ and
  classical/commutative limits $\lim_{\lambda \to 0} \tilde{\gamma}_\lambda(A) = \mathbb{1}$ and
  $\lim_{\lambda \to 0} \tilde{\rho}_\lambda(A) = \mathbb{1}$ (Eq. (1.13)).
* `Papers.«arxiv-2304.04857».kappaOldGammaPrinted`,
  `Papers.«arxiv-2304.04857».kappaOldRhoPrinted`,
  `Papers.«arxiv-2304.04857».not_firstMasterEquation_kappaOldGammaPrinted`,
  `Papers.«arxiv-2304.04857».kappaSW_gamma_printed_ne`, and
  `Papers.«arxiv-2304.04857».kappaSW_rho_printed_ne`:
  Literal printed variants of Eqs. (E.2)–(E.3) carrying denominator $3$ in entry $(0,2)$ and
  formal counterexamples showing that denominator $3$ violates both the first master equation and
  the Seiberg-Witten transformation under Eq. (E.4).
* `Papers.«arxiv-2304.04857».kappaSWForward`, `Papers.«arxiv-2304.04857».kappaSWInverse`,
  `Papers.«arxiv-2304.04857».kappaSWInverse_kappaSWForward`,
  `Papers.«arxiv-2304.04857».kappaSWForward_kappaSWInverse`,
  `Papers.«arxiv-2304.04857».kappaSW_transforms_gamma`,
  `Papers.«arxiv-2304.04857».kappaSW_transforms_rho`, and
  `Papers.«arxiv-2304.04857».kappaOld_bianchiTensorB_eq_structureConstants`:
  The mutually inverse Seiberg-Witten field redefinitions $\tilde{A}(A)$ and $A(\tilde{A})$
  (Eq. (E.4)), proof that they transform the novel realization $(\gamma, \rho)$ of
  Eq. (3.2) into the previously known realization $(\tilde{\gamma}, \tilde{\rho})$ of
  Eqs. (E.2)–(E.3), and invariance of Proposition 2.1 ($\mathcal{B}_c{}^{ab} = f^{ab}_c$).

## Source correspondence

* Section 1, Eq. (1.13) (line 214) for `kappaOldGamma` and `kappaOldRho`:
  `kappaOldGamma_zero`, `kappaOldRho_zero`, `kappaOldGamma_commutativeMatrixLimit`,
  `kappaOldRho_commutativeMatrixLimit`
* Appendix E, Eq. (E.1) (line 1048):
  `kappaAuxG`, `kappaAuxGDeriv`, `kappaAuxG_mul_conj`, `kappaAuxG_sinh`, `kappaAuxGDeriv_sinh`
* Appendix E, Eq. (E.2) (lines 1052–1059) and Eq. (E.3) (lines 1064–1071):
  `kappaOldGamma`, `kappaOldRho`, `kappaOldGammaPrinted`, `kappaOldRhoPrinted`,
  `not_firstMasterEquation_kappaOldGammaPrinted`
* Appendix E, Eq. (E.4) (lines 1078–1091) and Prop. 2.1(ii) (line 1092):
  `kappaSWForward`, `kappaSWInverse`, `kappaSWInverse_kappaSWForward`,
  `kappaSWForward_kappaSWInverse`, `kappaSW_transforms_gamma`, `kappaSW_transforms_rho`,
  `kappaSW_gamma_printed_ne`, `kappaSW_rho_printed_ne`,
  `kappaOld_bianchiTensorB_eq_structureConstants`

## Formalization notes

In Appendix E, Eqs. (E.2) and (E.3) (`main.tex` lines 1054 and 1066,
`arXiv:2304.04857v2`), the $(0,2)$ entry of $\tilde{\gamma}(A)$ and $\tilde{\rho}(A)$ is printed
with denominator $3$: $-\frac{\lambda A_2}{3}$ and
$-g'\left(\frac{\lambda A_0}{2}\right)\frac{\lambda A_2}{3}$, whereas the $(0,1)$ and $(0,3)$
entries have denominator $2$ and the Seiberg-Witten map in Eq. (E.4) (inverse system lines
1080–1081, forward system lines 1087–1088) treats all spatial indices $b = 1, 2, 3$ uniformly. With
the printed denominator $3$, $\tilde{\gamma}$ does not satisfy the first master equation at
$(b,d,c) = (0,2,2)$ for $\lambda \neq 0$ (`not_firstMasterEquation_kappaOldGammaPrinted`) and does
not match the Seiberg-Witten transform of $\gamma$ or $\rho$ under Eq. (E.4)
(`kappaSW_gamma_printed_ne`, `kappaSW_rho_printed_ne`). Replacing the denominator $3$ by $2$
(`kappaOldGamma` and `kappaOldRho`, matching `[Kupriyanov:2020axe, Kupriyanov:2021aet]`) restores
both the master equations and the Seiberg-Witten equivalence (`kappaSW_transforms_gamma`,
`kappaSW_transforms_rho`). See Papers/arxiv-2304.04857/README.md (## Formalization Notes).
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section AppendixESeibergWittenEquivalence

/-- The auxiliary function $g(z) := \sqrt{z^2 + 1} + z$ in Appendix E, Eq. (E.1) (line 1048). -/
noncomputable def kappaAuxG (z : ℝ) : ℝ :=
  Real.sqrt (z ^ 2 + 1) + z

lemma kappaAuxG_def (z : ℝ) :
    kappaAuxG z = Real.sqrt (z ^ 2 + 1) + z := by
  rw [kappaAuxG]

/-- The derivative $g'(z) = \frac{\sqrt{z^2 + 1} + z}{\sqrt{z^2 + 1}}$ in Appendix E, Eq. (E.1)
(line 1048). -/
noncomputable def kappaAuxGDeriv (z : ℝ) : ℝ :=
  (Real.sqrt (z ^ 2 + 1) + z) / Real.sqrt (z ^ 2 + 1)

lemma kappaAuxGDeriv_def (z : ℝ) :
    kappaAuxGDeriv z = (Real.sqrt (z ^ 2 + 1) + z) / Real.sqrt (z ^ 2 + 1) := by
  rw [kappaAuxGDeriv]

theorem kappaAuxG_mul_conj (z : ℝ) :
    kappaAuxG z * (Real.sqrt (z ^ 2 + 1) - z) = 1 := by
  rw [kappaAuxG_def]
  have hnonneg : 0 ≤ z ^ 2 + 1 := by positivity
  calc
    (Real.sqrt (z ^ 2 + 1) + z) * (Real.sqrt (z ^ 2 + 1) - z) =
        Real.sqrt (z ^ 2 + 1) ^ 2 - z ^ 2 := by ring
    _ = (z ^ 2 + 1) - z ^ 2 := by rw [Real.sq_sqrt hnonneg]
    _ = 1 := by ring

theorem kappaAuxG_pos (z : ℝ) : 0 < kappaAuxG z := by
  rw [kappaAuxG_def]
  have h1 : |z| < Real.sqrt (z ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg z) ?_
    linarith
  linarith [neg_le_abs z]

theorem kappaAuxG_ne_zero (z : ℝ) : kappaAuxG z ≠ 0 :=
  ne_of_gt (kappaAuxG_pos z)

theorem inv_kappaAuxG (z : ℝ) :
    (kappaAuxG z)⁻¹ = Real.sqrt (z ^ 2 + 1) - z :=
  (eq_inv_of_mul_eq_one_right (kappaAuxG_mul_conj z)).symm

theorem sqrt_sinh_sq_add_one (u : ℝ) :
    Real.sqrt (Real.sinh u ^ 2 + 1) = Real.cosh u := by
  have h : Real.sinh u ^ 2 + 1 = Real.cosh u ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  rw [h, Real.sqrt_sq (le_of_lt (Real.cosh_pos u))]

theorem kappaAuxG_sinh (u : ℝ) :
    kappaAuxG (Real.sinh u) = Real.exp u := by
  rw [kappaAuxG_def, sqrt_sinh_sq_add_one, Real.cosh_add_sinh]

theorem kappaAuxG_sub_self_sinh (u : ℝ) :
    kappaAuxG (Real.sinh u) - Real.sinh u = Real.cosh u := by
  rw [kappaAuxG_def, sqrt_sinh_sq_add_one]
  ring

theorem kappaAuxGDeriv_sinh (u : ℝ) :
    kappaAuxGDeriv (Real.sinh u) = Real.exp u / Real.cosh u := by
  rw [kappaAuxGDeriv_def, sqrt_sinh_sq_add_one, Real.cosh_add_sinh]

private lemma hasDerivAt_sqrt_sq_add_one (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.sqrt (w ^ 2 + 1)) (z / Real.sqrt (z ^ 2 + 1)) z := by
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2 + 1) (2 * z) z := by
    refine ((hasDerivAt_pow 2 z).add_const (1 : ℝ)).congr_deriv ?_
    simp
  have hpos : z ^ 2 + 1 ≠ 0 := by positivity
  refine (hsq.sqrt hpos).congr_deriv ?_
  ring

private lemma hasDerivAt_kappaAuxG (z : ℝ) :
    HasDerivAt kappaAuxG (kappaAuxGDeriv z) z := by
  have hfn : kappaAuxG = fun w : ℝ ↦ Real.sqrt (w ^ 2 + 1) + w := by
    ext w; exact kappaAuxG_def w
  rw [hfn, kappaAuxGDeriv_def]
  have hsqrt : Real.sqrt (z ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  refine ((hasDerivAt_sqrt_sq_add_one z).add (hasDerivAt_id z)).congr_deriv ?_
  field_simp [hsqrt]
  ring

private lemma partialDeriv_kappaAuxG_coord0 (lam : ℝ) (A : Fin 4 → ℝ) (i : Fin 4) :
    partialDeriv i (fun A' : Fin 4 → ℝ ↦ kappaAuxG (lam * A' 0 / 2)) A =
      if i = 0 then kappaAuxGDeriv (lam * A 0 / 2) * (lam / 2) else 0 := by
  have hlin_eq : (fun A' : Fin 4 → ℝ ↦ lam * A' 0 / 2) = fun A' ↦ (lam / 2) * A' 0 := by
    ext A'; ring
  have hlin_diff : DifferentiableAt ℝ (fun A' : Fin 4 → ℝ ↦ lam * A' 0 / 2) A := by
    rw [hlin_eq]
    exact (differentiableAt_const (lam / 2)).fun_mul (differentiableAt_coord 0 A)
  have hcomp :=
    Dynamics.partialDeriv_comp_real i
      (hasDerivAt_kappaAuxG (lam * A 0 / 2)).differentiableAt hlin_diff
  change partialDeriv i (fun A' : Fin 4 → ℝ ↦ kappaAuxG (lam * A' 0 / 2)) A = _ at hcomp
  have hd : deriv kappaAuxG (lam * A 0 / 2) = kappaAuxGDeriv (lam * A 0 / 2) :=
    (hasDerivAt_kappaAuxG (lam * A 0 / 2)).deriv
  rw [hcomp, hd, hlin_eq, partialDeriv_linear_coord 0 (lam / 2) A i]
  split_ifs <;> ring

/-- The previously known $\kappa$-Minkowski matrix $\tilde{\gamma}(A)$ from [Kupriyanov:2020axe]
(Appendix E, Eq. (E.2), lines 1052–1059, with uniform denominator $2$ across spatial entries
$b \in \{1, 2, 3\}$). -/
noncomputable def kappaOldGamma (lam : ℝ) (A : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let z := lam * A 0 / 2
  Matrix.of ![![kappaAuxG z - z, -lam * A 1 / 2, -lam * A 2 / 2, -lam * A 3 / 2],
    ![0, kappaAuxG z, 0, 0],
    ![0, 0, kappaAuxG z, 0],
    ![0, 0, 0, kappaAuxG z]]

lemma kappaOldGamma_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaOldGamma lam A =
      let z := lam * A 0 / 2
      Matrix.of ![![kappaAuxG z - z, -lam * A 1 / 2, -lam * A 2 / 2, -lam * A 3 / 2],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] := by
  rw [kappaOldGamma]

@[simp]
lemma kappaOldGamma_apply (lam : ℝ) (A : Fin 4 → ℝ) (i j : Fin 4) :
    kappaOldGamma lam A i j =
      let z := lam * A 0 / 2
      ![![kappaAuxG z - z, -lam * A 1 / 2, -lam * A 2 / 2, -lam * A 3 / 2],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] i j := by
  rw [kappaOldGamma_def, Matrix.of_apply]

/-- The previously known $\kappa$-Minkowski matrix $\tilde{\rho}(A)$ from [Kupriyanov:2021aet]
(Appendix E, Eq. (E.3), lines 1064–1071, with uniform denominator $2$ across spatial entries
$b \in \{1, 2, 3\}$). -/
noncomputable def kappaOldRho (lam : ℝ) (A : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let z := lam * A 0 / 2
  Matrix.of ![![1 / Real.sqrt (z ^ 2 + 1), -kappaAuxGDeriv z * (lam * A 1 / 2),
      -kappaAuxGDeriv z * (lam * A 2 / 2), -kappaAuxGDeriv z * (lam * A 3 / 2)],
    ![0, kappaAuxG z, 0, 0],
    ![0, 0, kappaAuxG z, 0],
    ![0, 0, 0, kappaAuxG z]]

lemma kappaOldRho_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaOldRho lam A =
      let z := lam * A 0 / 2
      Matrix.of ![![1 / Real.sqrt (z ^ 2 + 1), -kappaAuxGDeriv z * (lam * A 1 / 2),
          -kappaAuxGDeriv z * (lam * A 2 / 2), -kappaAuxGDeriv z * (lam * A 3 / 2)],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] := by
  rw [kappaOldRho]

@[simp]
lemma kappaOldRho_apply (lam : ℝ) (A : Fin 4 → ℝ) (i j : Fin 4) :
    kappaOldRho lam A i j =
      let z := lam * A 0 / 2
      ![![1 / Real.sqrt (z ^ 2 + 1), -kappaAuxGDeriv z * (lam * A 1 / 2),
          -kappaAuxGDeriv z * (lam * A 2 / 2), -kappaAuxGDeriv z * (lam * A 3 / 2)],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] i j := by
  rw [kappaOldRho_def, Matrix.of_apply]

/-- At $\lambda = 0$, the previously known $\kappa$-Minkowski matrix $\tilde{\gamma}(A)$
(Eq. (E.2), lines 1052–1059) reduces to the identity matrix $\mathbb{1}$
(cf. Eq. (1.13), line 214). -/
@[simp]
theorem kappaOldGamma_zero (A : Fin 4 → ℝ) :
    kappaOldGamma 0 A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaAuxG_def]

/-- At $\lambda = 0$, the previously known $\kappa$-Minkowski matrix $\tilde{\rho}(A)$
(Eq. (E.3), lines 1064–1071) reduces to the identity matrix $\mathbb{1}$
(cf. Eq. (1.13), line 214). -/
@[simp]
theorem kappaOldRho_zero (A : Fin 4 → ℝ) :
    kappaOldRho 0 A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaAuxG_def]

private lemma continuous_kappaAuxG : Continuous kappaAuxG := by
  have hfn : kappaAuxG = fun z : ℝ ↦ Real.sqrt (z ^ 2 + 1) + z := by
    ext z
    exact kappaAuxG_def z
  rw [hfn]
  have hid : Continuous (fun z : ℝ ↦ z) := continuous_id'
  have hsqrt : Continuous (fun z : ℝ ↦ Real.sqrt (z ^ 2 + 1)) :=
    ((hid.pow 2).add (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))).sqrt
  exact hsqrt.add hid

private lemma continuous_kappaAuxGDeriv : Continuous kappaAuxGDeriv := by
  have hfn :
      kappaAuxGDeriv = fun z : ℝ ↦ (Real.sqrt (z ^ 2 + 1) + z) / Real.sqrt (z ^ 2 + 1) := by
    ext z
    exact kappaAuxGDeriv_def z
  rw [hfn]
  have hid : Continuous (fun z : ℝ ↦ z) := continuous_id'
  have hsqrt : Continuous (fun z : ℝ ↦ Real.sqrt (z ^ 2 + 1)) :=
    ((hid.pow 2).add (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))).sqrt
  exact (hsqrt.add hid).div₀ hsqrt fun z ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity))

private lemma continuous_kappaOldGamma_entry (A : Fin 4 → ℝ) (i j : Fin 4) :
    Continuous (fun lam : ℝ ↦ kappaOldGamma lam A i j) := by
  have hz : Continuous (fun lam : ℝ ↦ lam * A 0 / 2) :=
    ((continuous_id' : Continuous (fun lam : ℝ ↦ lam)).mul_const (A 0)).div_const 2
  have hG : Continuous (fun lam : ℝ ↦ kappaAuxG (lam * A 0 / 2)) :=
    continuous_kappaAuxG.comp' hz
  have hfun :
      (fun lam : ℝ ↦ kappaOldGamma lam A i j) =
        if i = 0 then
          if j = 0 then fun lam ↦ kappaAuxG (lam * A 0 / 2) - lam * A 0 / 2
          else fun lam ↦ -lam * A j / 2
        else if i = j then fun lam ↦ kappaAuxG (lam * A 0 / 2)
        else fun _ ↦ 0 := by
    ext lam
    fin_cases i <;> fin_cases j <;> simp
  rw [hfun]
  split_ifs
  · exact hG.sub hz
  · exact ((continuous_id' : Continuous (fun lam : ℝ ↦ lam)).neg.mul_const (A j)).div_const 2
  · exact hG
  · exact continuous_const

private lemma continuous_kappaOldRho_entry (A : Fin 4 → ℝ) (i j : Fin 4) :
    Continuous (fun lam : ℝ ↦ kappaOldRho lam A i j) := by
  have hz : Continuous (fun lam : ℝ ↦ lam * A 0 / 2) :=
    ((continuous_id' : Continuous (fun lam : ℝ ↦ lam)).mul_const (A 0)).div_const 2
  have hG : Continuous (fun lam : ℝ ↦ kappaAuxG (lam * A 0 / 2)) :=
    continuous_kappaAuxG.comp' hz
  have hG' : Continuous (fun lam : ℝ ↦ kappaAuxGDeriv (lam * A 0 / 2)) :=
    continuous_kappaAuxGDeriv.comp' hz
  have hsqrt : Continuous (fun lam : ℝ ↦ Real.sqrt ((lam * A 0 / 2) ^ 2 + 1)) :=
    ((hz.pow 2).add (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))).sqrt
  have hfun :
      (fun lam : ℝ ↦ kappaOldRho lam A i j) =
        if i = 0 then
          if j = 0 then fun lam ↦ 1 / Real.sqrt ((lam * A 0 / 2) ^ 2 + 1)
          else fun lam ↦ -kappaAuxGDeriv (lam * A 0 / 2) * (lam * A j / 2)
        else if i = j then fun lam ↦ kappaAuxG (lam * A 0 / 2)
        else fun _ ↦ 0 := by
    ext lam
    fin_cases i <;> fin_cases j <;> simp
  rw [hfun]
  split_ifs
  · exact (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).div₀ hsqrt
      fun lam ↦ ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  · exact hG'.neg.mul
      (((continuous_id' : Continuous (fun lam : ℝ ↦ lam)).mul_const (A j)).div_const 2)
  · exact hG
  · exact continuous_const

/-- Classical/commutative limit of the previously known $\kappa$-Minkowski matrix
$\tilde{\gamma}(A)$ in Eq. (E.2) (lines 1052–1059):
$\lim_{\lambda \to 0} \tilde{\gamma}_\lambda(A) = \mathbb{1}$ (Eq. (1.13), line 214). -/
theorem kappaOldGamma_commutativeMatrixLimit :
    CommutativeMatrixLimit kappaOldGamma := by
  rw [commutativeMatrixLimit_iff]
  intro A i j
  have h0 : (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = kappaOldGamma 0 A i j := by
    rw [kappaOldGamma_zero]
  rw [h0]
  exact (continuous_kappaOldGamma_entry A i j).tendsto 0

/-- Classical/commutative limit of the previously known $\kappa$-Minkowski matrix
$\tilde{\rho}(A)$ in Eq. (E.3) (lines 1064–1071):
$\lim_{\lambda \to 0} \tilde{\rho}_\lambda(A) = \mathbb{1}$ (Eq. (1.13), line 214). -/
theorem kappaOldRho_commutativeMatrixLimit :
    CommutativeMatrixLimit kappaOldRho := by
  rw [commutativeMatrixLimit_iff]
  intro A i j
  have h0 : (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = kappaOldRho 0 A i j := by
    rw [kappaOldRho_zero]
  rw [h0]
  exact (continuous_kappaOldRho_entry A i j).tendsto 0

/-- The literal printed matrix $\tilde{\gamma}(A)$ in Appendix E, Eq. (E.2) (`main.tex` lines
1052–1059, entry $(0,2)$ at line 1054), containing $-\frac{\lambda A_2}{3}$. -/
noncomputable def kappaOldGammaPrinted (lam : ℝ) (A : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let z := lam * A 0 / 2
  Matrix.of ![![kappaAuxG z - z, -lam * A 1 / 2, -lam * A 2 / 3, -lam * A 3 / 2],
    ![0, kappaAuxG z, 0, 0],
    ![0, 0, kappaAuxG z, 0],
    ![0, 0, 0, kappaAuxG z]]

lemma kappaOldGammaPrinted_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaOldGammaPrinted lam A =
      let z := lam * A 0 / 2
      Matrix.of ![![kappaAuxG z - z, -lam * A 1 / 2, -lam * A 2 / 3, -lam * A 3 / 2],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] := by
  rw [kappaOldGammaPrinted]

@[simp]
lemma kappaOldGammaPrinted_apply (lam : ℝ) (A : Fin 4 → ℝ) (i j : Fin 4) :
    kappaOldGammaPrinted lam A i j =
      let z := lam * A 0 / 2
      ![![kappaAuxG z - z, -lam * A 1 / 2, -lam * A 2 / 3, -lam * A 3 / 2],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] i j := by
  rw [kappaOldGammaPrinted_def, Matrix.of_apply]

/-- The literal printed matrix $\tilde{\rho}(A)$ in Appendix E, Eq. (E.3) (`main.tex` lines
1064–1071, entry $(0,2)$ at line 1066), containing
$-g'\left(\frac{\lambda A_0}{2}\right)\frac{\lambda A_2}{3}$. -/
noncomputable def kappaOldRhoPrinted (lam : ℝ) (A : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let z := lam * A 0 / 2
  Matrix.of ![![1 / Real.sqrt (z ^ 2 + 1), -kappaAuxGDeriv z * (lam * A 1 / 2),
      -kappaAuxGDeriv z * (lam * A 2 / 3), -kappaAuxGDeriv z * (lam * A 3 / 2)],
    ![0, kappaAuxG z, 0, 0],
    ![0, 0, kappaAuxG z, 0],
    ![0, 0, 0, kappaAuxG z]]

lemma kappaOldRhoPrinted_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaOldRhoPrinted lam A =
      let z := lam * A 0 / 2
      Matrix.of ![![1 / Real.sqrt (z ^ 2 + 1), -kappaAuxGDeriv z * (lam * A 1 / 2),
          -kappaAuxGDeriv z * (lam * A 2 / 3), -kappaAuxGDeriv z * (lam * A 3 / 2)],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] := by
  rw [kappaOldRhoPrinted]

@[simp]
lemma kappaOldRhoPrinted_apply (lam : ℝ) (A : Fin 4 → ℝ) (i j : Fin 4) :
    kappaOldRhoPrinted lam A i j =
      let z := lam * A 0 / 2
      ![![1 / Real.sqrt (z ^ 2 + 1), -kappaAuxGDeriv z * (lam * A 1 / 2),
          -kappaAuxGDeriv z * (lam * A 2 / 3), -kappaAuxGDeriv z * (lam * A 3 / 2)],
        ![0, kappaAuxG z, 0, 0],
        ![0, 0, kappaAuxG z, 0],
        ![0, 0, 0, kappaAuxG z]] i j := by
  rw [kappaOldRhoPrinted_def, Matrix.of_apply]

/-- Counterexample for the printed denominator $3$ in Eq. (E.2) (`main.tex` line 1054): for any
$\lambda \neq 0$, `kappaOldGammaPrinted lam` violates the first master equation at
$A = 0, b = 0, d = 2, c = 2$ (yielding $-\frac{5}{6}\lambda$ on the left-hand side vs $-\lambda$ on
the right-hand side). -/
theorem not_firstMasterEquation_kappaOldGammaPrinted {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ FirstMasterEquation (kappaStructureConstants lam) (kappaOldGammaPrinted lam) := by
  intro hfirst
  rw [firstMasterEquation_iff] at hfirst
  have h := hfirst (0 : Fin 4 → ℝ) 0 2 2
  have h20 :
      partialDeriv 2 (fun A' : Fin 4 → ℝ ↦ kappaOldGammaPrinted lam A' 0 2) 0 = -lam / 3 := by
    have hfun :
        (fun A' : Fin 4 → ℝ ↦ kappaOldGammaPrinted lam A' 0 2) =
        fun A' : Fin 4 → ℝ ↦ (-lam / 3) * A' 2 := by
      ext A'
      simp only [kappaOldGammaPrinted_apply]
      change -lam * A' 2 / 3 = -lam / 3 * A' 2
      ring
    rw [hfun, partialDeriv_linear_coord 2 (-lam / 3) 0 2]
    simp
  have h_diag :
      ∀ i : Fin 4,
        partialDeriv i (fun A' : Fin 4 → ℝ ↦ kappaOldGammaPrinted lam A' 2 2) 0 =
          if i = 0 then lam / 2 else 0 := by
    intro i
    have hfun :
        (fun A' : Fin 4 → ℝ ↦ kappaOldGammaPrinted lam A' 2 2) =
        fun A' : Fin 4 → ℝ ↦ kappaAuxG (lam * A' 0 / 2) := by
      ext A'
      simp only [kappaOldGammaPrinted_apply]
      rfl
    rw [hfun, partialDeriv_kappaAuxG_coord0]
    have hg0 : kappaAuxGDeriv (lam * (0 : Fin 4 → ℝ) 0 / 2) = 1 := by
      rw [kappaAuxGDeriv_def]
      simp
    rw [hg0, one_mul]
  have h0 : ∀ i j : Fin 4, kappaOldGammaPrinted lam 0 i j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [kappaOldGammaPrinted_apply, kappaAuxG_def]
  simp_rw [h0, h_diag] at h
  rw [Fin.sum_univ_four] at h
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, sub_zero,
    add_zero, zero_sub] at h
  have h2 : partialDeriv 2 (fun A' ↦ kappaOldGammaPrinted lam A' 0 2) 0 = -lam / 3 := h20
  rw [Fin.sum_univ_four] at h
  rw [h2] at h
  simp [kappaStructureConstants_f] at h
  exact hlam (by linarith)

/-- The forward Seiberg-Witten field redefinition $A \mapsto \tilde{A}(A)$ in Appendix E,
Eq. (E.4) forward system (lines 1087–1088):
$\tilde{A}_0 = \frac{2}{\lambda}\sinh\left(\frac{\lambda A_0}{2}\right)$ and
$\tilde{A}_b = e^{\frac{\lambda A_0}{2}} A_b$ for $b = 1, 2, 3$. -/
noncomputable def kappaSWForward (lam : ℝ) (A : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(2 / lam) * Real.sinh (lam * A 0 / 2),
    Real.exp (lam * A 0 / 2) * A 1,
    Real.exp (lam * A 0 / 2) * A 2,
    Real.exp (lam * A 0 / 2) * A 3]

lemma kappaSWForward_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaSWForward lam A =
      ![(2 / lam) * Real.sinh (lam * A 0 / 2),
        Real.exp (lam * A 0 / 2) * A 1,
        Real.exp (lam * A 0 / 2) * A 2,
        Real.exp (lam * A 0 / 2) * A 3] := by
  rw [kappaSWForward]

@[simp]
lemma kappaSWForward_apply (lam : ℝ) (A : Fin 4 → ℝ) (a : Fin 4) :
    kappaSWForward lam A a =
      ![(2 / lam) * Real.sinh (lam * A 0 / 2),
        Real.exp (lam * A 0 / 2) * A 1,
        Real.exp (lam * A 0 / 2) * A 2,
        Real.exp (lam * A 0 / 2) * A 3] a := by
  rw [kappaSWForward_def]

/-- Real inverse hyperbolic sine $\mathrm{arcsinh}(z) = \ln(\sqrt{z^2 + 1} + z) = \ln(g(z))$. -/
noncomputable def realArcsinh (z : ℝ) : ℝ :=
  Real.log (kappaAuxG z)

lemma realArcsinh_def (z : ℝ) :
    realArcsinh z = Real.log (kappaAuxG z) := by
  rw [realArcsinh]

@[simp]
theorem realArcsinh_sinh (u : ℝ) :
    realArcsinh (Real.sinh u) = u := by
  rw [realArcsinh_def, kappaAuxG_sinh, Real.log_exp]

@[simp]
theorem sinh_realArcsinh (z : ℝ) :
    Real.sinh (realArcsinh z) = z := by
  rw [realArcsinh_def, Real.sinh_eq, Real.exp_log (kappaAuxG_pos z), Real.exp_neg,
    Real.exp_log (kappaAuxG_pos z), inv_kappaAuxG, kappaAuxG_def]
  ring

/-- The inverse Seiberg-Witten field redefinition $\tilde{A} \mapsto A(\tilde{A})$ in Appendix E,
Eq. (E.4) inverse system (lines 1080–1081):
$A_0 = \frac{2}{\lambda}\mathrm{arcsinh}\left(\frac{\lambda \tilde{A}_0}{2}\right)$ and
$A_b = g\left(\frac{\lambda \tilde{A}_0}{2}\right)^{-1} \tilde{A}_b$ for $b = 1, 2, 3$. -/
noncomputable def kappaSWInverse (lam : ℝ) (Atilde : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let z := lam * Atilde 0 / 2
  ![(2 / lam) * realArcsinh z,
    (kappaAuxG z)⁻¹ * Atilde 1,
    (kappaAuxG z)⁻¹ * Atilde 2,
    (kappaAuxG z)⁻¹ * Atilde 3]

lemma kappaSWInverse_def (lam : ℝ) (Atilde : Fin 4 → ℝ) :
    kappaSWInverse lam Atilde =
      let z := lam * Atilde 0 / 2
      ![(2 / lam) * realArcsinh z,
        (kappaAuxG z)⁻¹ * Atilde 1,
        (kappaAuxG z)⁻¹ * Atilde 2,
        (kappaAuxG z)⁻¹ * Atilde 3] := by
  rw [kappaSWInverse]

@[simp]
lemma kappaSWInverse_apply (lam : ℝ) (Atilde : Fin 4 → ℝ) (c : Fin 4) :
    kappaSWInverse lam Atilde c =
      let z := lam * Atilde 0 / 2
      ![(2 / lam) * realArcsinh z,
        (kappaAuxG z)⁻¹ * Atilde 1,
        (kappaAuxG z)⁻¹ * Atilde 2,
        (kappaAuxG z)⁻¹ * Atilde 3] c := by
  rw [kappaSWInverse_def]

/-- For $\lambda \neq 0$, `kappaSWInverse lam` is a left inverse of `kappaSWForward lam`
(Eq. (E.4), lines 1078–1091). -/
theorem kappaSWInverse_kappaSWForward {lam : ℝ} (hlam : lam ≠ 0) (A : Fin 4 → ℝ) :
    kappaSWInverse lam (kappaSWForward lam A) = A := by
  have h0 : lam * ((2 / lam) * Real.sinh (lam * A 0 / 2)) / 2 = Real.sinh (lam * A 0 / 2) := by
    field_simp [hlam]
  ext i
  (fin_cases i <;>
    simp [kappaSWInverse_apply, kappaSWForward_apply, h0, kappaAuxG_sinh])
  field_simp [hlam]

/-- For $\lambda \neq 0$, `kappaSWForward lam` is a right inverse of `kappaSWInverse lam`
(Eq. (E.4), lines 1078–1091). -/
theorem kappaSWForward_kappaSWInverse {lam : ℝ} (hlam : lam ≠ 0) (Atilde : Fin 4 → ℝ) :
    kappaSWForward lam (kappaSWInverse lam Atilde) = Atilde := by
  let z := lam * Atilde 0 / 2
  have h0 : lam * ((2 / lam) * realArcsinh z) / 2 = realArcsinh z := by
    field_simp [hlam]
  have hexp : Real.exp (realArcsinh z) = kappaAuxG z := by
    rw [realArcsinh_def]
    exact Real.exp_log (kappaAuxG_pos z)
  ext i
  fin_cases i <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    simp only [kappaSWForward_apply, kappaSWInverse_apply]
  · change (2 / lam) * Real.sinh (lam * ((2 / lam) * realArcsinh z) / 2) = Atilde 0
    rw [h0, sinh_realArcsinh]
    dsimp only [z]
    field_simp [hlam]
  · change Real.exp (lam * ((2 / lam) * realArcsinh z) / 2) * ((kappaAuxG z)⁻¹ * Atilde 1) =
      Atilde 1
    rw [h0, hexp, mul_inv_cancel_left₀ (kappaAuxG_ne_zero z)]
  · change Real.exp (lam * ((2 / lam) * realArcsinh z) / 2) * ((kappaAuxG z)⁻¹ * Atilde 2) =
      Atilde 2
    rw [h0, hexp, mul_inv_cancel_left₀ (kappaAuxG_ne_zero z)]
  · change Real.exp (lam * ((2 / lam) * realArcsinh z) / 2) * ((kappaAuxG z)⁻¹ * Atilde 3) =
      Atilde 3
    rw [h0, hexp, mul_inv_cancel_left₀ (kappaAuxG_ne_zero z)]

private lemma partialDeriv_kappaSWForward {lam : ℝ} (hlam : lam ≠ 0)
    (A : Fin 4 → ℝ) (c a : Fin 4) :
    partialDeriv c (fun A' ↦ kappaSWForward lam A' a) A =
      if a = 0 then
        (if c = 0 then Real.cosh (lam * A 0 / 2) else 0)
      else
        (if c = 0 then (lam / 2) * Real.exp (lam * A 0 / 2) * A a
         else if c = a then Real.exp (lam * A 0 / 2)
         else 0) := by
  have hlin_eq : (fun A' : Fin 4 → ℝ ↦ lam * A' 0 / 2) = fun A' ↦ (lam / 2) * A' 0 := by
    ext A'; ring
  have hlin0 : DifferentiableAt ℝ (fun A' : Fin 4 → ℝ ↦ lam * A' 0 / 2) A := by
    rw [hlin_eq]
    exact (differentiableAt_const (lam / 2)).fun_mul (differentiableAt_coord 0 A)
  have hderiv_lin0 :
      partialDeriv c (fun A' : Fin 4 → ℝ ↦ lam * A' 0 / 2) A =
        if c = 0 then lam / 2 else 0 := by
    rw [hlin_eq, partialDeriv_linear_coord 0 (lam / 2) A c]
  have hderiv_sinh :
      partialDeriv c (fun A' : Fin 4 → ℝ ↦ Real.sinh (lam * A' 0 / 2)) A =
        if c = 0 then Real.cosh (lam * A 0 / 2) * (lam / 2) else 0 := by
    have hcomp :=
      Dynamics.partialDeriv_comp_real c
        (Real.hasDerivAt_sinh (lam * A 0 / 2)).differentiableAt hlin0
    change partialDeriv c (fun A' : Fin 4 → ℝ ↦ Real.sinh (lam * A' 0 / 2)) A = _ at hcomp
    rw [hcomp, Real.deriv_sinh, hderiv_lin0]
    split_ifs <;> ring
  have hderiv_exp :
      partialDeriv c (fun A' : Fin 4 → ℝ ↦ Real.exp (lam * A' 0 / 2)) A =
        if c = 0 then Real.exp (lam * A 0 / 2) * (lam / 2) else 0 := by
    have hcomp :=
      Dynamics.partialDeriv_comp_real c
        (Real.hasDerivAt_exp (lam * A 0 / 2)).differentiableAt hlin0
    change partialDeriv c (fun A' : Fin 4 → ℝ ↦ Real.exp (lam * A' 0 / 2)) A = _ at hcomp
    rw [hcomp, Real.deriv_exp, hderiv_lin0]
    split_ifs <;> ring
  have hexp_diff : DifferentiableAt ℝ (fun A' : Fin 4 → ℝ ↦ Real.exp (lam * A' 0 / 2)) A :=
    Real.differentiable_exp.differentiableAt.comp A hlin0
  by_cases ha : a = 0
  · subst ha
    have hfun :
        (fun A' : Fin 4 → ℝ ↦ kappaSWForward lam A' 0) =
        fun A' ↦ (2 / lam) * Real.sinh (lam * A' 0 / 2) := by
      ext A'; simp [kappaSWForward_apply]
    rw [hfun, Dynamics.partialDeriv_const_mul, hderiv_sinh]
    simp only [↓reduceIte]
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]; field_simp [hlam]
    · simp only [hc, ↓reduceIte, mul_zero]
  · have hfun :
        (fun A' : Fin 4 → ℝ ↦ kappaSWForward lam A' a) =
        fun A' ↦ Real.exp (lam * A' 0 / 2) * A' a := by
      ext A'
      fin_cases a
      · exact absurd rfl ha
      · simp [kappaSWForward_apply]
      · simp [kappaSWForward_apply]
      · simp [kappaSWForward_apply]
    rw [hfun, Dynamics.partialDeriv_mul c hexp_diff (differentiableAt_coord a A),
      hderiv_exp, partialDeriv_coord]
    simp only [ha, ↓reduceIte]
    by_cases hc0 : c = 0
    · subst hc0
      have ha0 : a ≠ 0 := ha
      simp only [↓reduceIte, ha0, mul_zero, add_zero]
      ring
    · by_cases hca : c = a
      · subst hca
        simp only [hc0, ↓reduceIte, zero_mul, zero_add, mul_one]
      · have hac : a ≠ c := Ne.symm hca
        simp only [hc0, hca, hac, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma kappaSW_gamma_aux (lam g a : ℝ) (hg : g ≠ 0) :
    lam / 2 * g * (g⁻¹ * a) + -(lam * (g⁻¹ * a) * g) = -(lam * a) / 2 := by
  field_simp [hg]
  ring

/-- Appendix E (Eqs. (E.2) & (E.4), lines 1052–1059, 1078–1091): under the
Seiberg-Witten field redefinition $A \leftrightarrow \tilde{A}$ (`kappaSWForward lam`,
`kappaSWInverse lam`), the new $\kappa$-Minkowski matrix $\gamma(A)$ in Eq. (3.2)
transforms into the previously known matrix $\tilde{\gamma}(\tilde{A})$ in Eq. (E.2):
$\left(\gamma^l_k(A)\frac{\partial \tilde{A}_a(A)}{\partial A_k}\right)\big|_{A = A(\tilde{A})} =
\tilde{\gamma}^l_a(\tilde{A})$. -/
theorem kappaSW_transforms_gamma {lam : ℝ} (hlam : lam ≠ 0) (Atilde : Fin 4 → ℝ) :
    swTransformedGamma (kappaGamma lam) (kappaSWForward lam) (kappaSWInverse lam) Atilde =
      kappaOldGamma lam Atilde := by
  have h0 :
      lam * ((2 / lam) * realArcsinh (lam * Atilde 0 / 2)) / 2 =
        realArcsinh (lam * Atilde 0 / 2) := by
    field_simp [hlam]
  have hexp :
      Real.exp (realArcsinh (lam * Atilde 0 / 2)) = kappaAuxG (lam * Atilde 0 / 2) := by
    rw [realArcsinh_def]
    exact Real.exp_log (kappaAuxG_pos _)
  have hcosh :
      Real.cosh (realArcsinh (lam * Atilde 0 / 2)) =
        kappaAuxG (lam * Atilde 0 / 2) - lam * Atilde 0 / 2 := by
    rw [← sqrt_sinh_sq_add_one (realArcsinh (lam * Atilde 0 / 2)), sinh_realArcsinh,
      kappaAuxG_def]
    ring
  have hG_ne : kappaAuxG (lam * Atilde 0 / 2) ≠ 0 := kappaAuxG_ne_zero _
  ext l a
  rw [swTransformedGamma_apply]
  simp_rw [partialDeriv_kappaSWForward hlam (kappaSWInverse lam Atilde)]
  have harg : lam * kappaSWInverse lam Atilde 0 / 2 = realArcsinh (lam * Atilde 0 / 2) := by
    simp only [kappaSWInverse_apply, Matrix.cons_val_zero]
    exact h0
  rw [harg, hexp, hcosh]
  fin_cases l <;> fin_cases a <;>
    simp [kappaGamma_apply, kappaOldGamma_apply, Fin.sum_univ_four,
      kappaSW_gamma_aux lam _ _ hG_ne]

/-- With the literal printed denominator $3$ in entry $(0,2)$ of Eq. (E.2), the Seiberg-Witten
transform of `kappaGamma lam` under Eq. (E.4) does not equal `kappaOldGammaPrinted lam` whenever
$\lambda \neq 0$ and $\tilde{A}_2 \neq 0$. -/
theorem kappaSW_gamma_printed_ne {lam : ℝ} (hlam : lam ≠ 0) {Atilde : Fin 4 → ℝ}
    (hAtilde2 : Atilde 2 ≠ 0) :
    swTransformedGamma (kappaGamma lam) (kappaSWForward lam) (kappaSWInverse lam) Atilde ≠
      kappaOldGammaPrinted lam Atilde := by
  intro heq
  have h02 := congr_fun (congr_fun (heq.symm.trans (kappaSW_transforms_gamma hlam Atilde)) 0) 2
  simp only [kappaOldGammaPrinted_apply, kappaOldGamma_apply] at h02
  change -lam * Atilde 2 / 3 = -lam * Atilde 2 / 2 at h02
  have hprod : lam * Atilde 2 ≠ 0 := mul_ne_zero hlam hAtilde2
  have hzero : lam * Atilde 2 = 0 := by linarith
  exact hprod hzero

private lemma hasDerivAt_inv_kappaAuxG (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (kappaAuxG w)⁻¹)
      (-(kappaAuxGDeriv z * (kappaAuxG z)⁻¹ ^ 2)) z := by
  have hrew : (fun w : ℝ ↦ (kappaAuxG w)⁻¹) = fun w : ℝ ↦ Real.sqrt (w ^ 2 + 1) - w := by
    ext w; exact inv_kappaAuxG w
  rw [hrew, inv_kappaAuxG z, kappaAuxGDeriv_def]
  have hsqrt : Real.sqrt (z ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hconj := kappaAuxG_mul_conj z
  rw [kappaAuxG_def] at hconj
  refine ((hasDerivAt_sqrt_sq_add_one z).sub (hasDerivAt_id z)).congr_deriv ?_
  calc
    z / Real.sqrt (z ^ 2 + 1) - 1 =
        -((Real.sqrt (z ^ 2 + 1) - z) * 1) / Real.sqrt (z ^ 2 + 1) := by
      field_simp [hsqrt]
      ring
    _ = -((Real.sqrt (z ^ 2 + 1) - z) *
          ((Real.sqrt (z ^ 2 + 1) + z) * (Real.sqrt (z ^ 2 + 1) - z))) /
        Real.sqrt (z ^ 2 + 1) := by
      rw [hconj]
    _ = -((Real.sqrt (z ^ 2 + 1) + z) / Real.sqrt (z ^ 2 + 1) *
          (Real.sqrt (z ^ 2 + 1) - z) ^ 2) := by
      ring

private lemma hasDerivAt_realArcsinh (z : ℝ) :
    HasDerivAt realArcsinh (1 / Real.sqrt (z ^ 2 + 1)) z := by
  have hfn : realArcsinh = fun w : ℝ ↦ Real.log (kappaAuxG w) := by
    ext w; exact realArcsinh_def w
  rw [hfn]
  have hG : kappaAuxG z ≠ 0 := kappaAuxG_ne_zero z
  have hsqrt : Real.sqrt (z ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  refine ((hasDerivAt_kappaAuxG z).log hG).congr_deriv ?_
  rw [kappaAuxGDeriv_def, kappaAuxG_def]
  rw [kappaAuxG_def] at hG
  field_simp [hG, hsqrt]

private lemma partialDeriv_kappaSWInverse {lam : ℝ} (hlam : lam ≠ 0)
    (Atilde : Fin 4 → ℝ) (a c : Fin 4) :
    partialDeriv a (fun Atilde' ↦ kappaSWInverse lam Atilde' c) Atilde =
      let z := lam * Atilde 0 / 2
      if c = 0 then
        (if a = 0 then 1 / Real.sqrt (z ^ 2 + 1) else 0)
      else
        (if a = 0 then
          -(kappaAuxGDeriv z * (kappaAuxG z)⁻¹ ^ 2) * (lam * Atilde c / 2)
         else if a = c then
          (kappaAuxG z)⁻¹
         else 0) := by
  let z := lam * Atilde 0 / 2
  have hlin_eq :
      (fun Atilde' : Fin 4 → ℝ ↦ lam * Atilde' 0 / 2) = fun Atilde' ↦ (lam / 2) * Atilde' 0 := by
    ext Atilde'; ring
  have hlin0 : DifferentiableAt ℝ (fun Atilde' : Fin 4 → ℝ ↦ lam * Atilde' 0 / 2) Atilde := by
    rw [hlin_eq]
    exact (differentiableAt_const (lam / 2)).fun_mul (differentiableAt_coord 0 Atilde)
  have hderiv_lin0 :
      partialDeriv a (fun Atilde' : Fin 4 → ℝ ↦ lam * Atilde' 0 / 2) Atilde =
        if a = 0 then lam / 2 else 0 := by
    rw [hlin_eq, partialDeriv_linear_coord 0 (lam / 2) Atilde a]
  have hderiv_arcsinh :
      partialDeriv a (fun Atilde' : Fin 4 → ℝ ↦ realArcsinh (lam * Atilde' 0 / 2)) Atilde =
        if a = 0 then (1 / Real.sqrt (z ^ 2 + 1)) * (lam / 2) else 0 := by
    have hcomp :=
      Dynamics.partialDeriv_comp_real a (hasDerivAt_realArcsinh z).differentiableAt hlin0
    change partialDeriv a (fun Atilde' : Fin 4 → ℝ ↦ realArcsinh (lam * Atilde' 0 / 2)) Atilde =
      _ at hcomp
    have hd : deriv realArcsinh z = 1 / Real.sqrt (z ^ 2 + 1) := (hasDerivAt_realArcsinh z).deriv
    rw [hcomp, hd, hderiv_lin0]
    split_ifs <;> ring
  have hderiv_invG :
      partialDeriv a (fun Atilde' : Fin 4 → ℝ ↦ (kappaAuxG (lam * Atilde' 0 / 2))⁻¹) Atilde =
        if a = 0 then -(kappaAuxGDeriv z * (kappaAuxG z)⁻¹ ^ 2) * (lam / 2) else 0 := by
    have hcomp :=
      Dynamics.partialDeriv_comp_real a (hasDerivAt_inv_kappaAuxG z).differentiableAt hlin0
    change
      partialDeriv a (fun Atilde' : Fin 4 → ℝ ↦ (kappaAuxG (lam * Atilde' 0 / 2))⁻¹) Atilde = _
      at hcomp
    have hd : deriv (fun w : ℝ ↦ (kappaAuxG w)⁻¹) z =
        -(kappaAuxGDeriv z * (kappaAuxG z)⁻¹ ^ 2) :=
      (hasDerivAt_inv_kappaAuxG z).deriv
    rw [hcomp, hd, hderiv_lin0]
    split_ifs <;> ring
  have hG_diff :
      DifferentiableAt ℝ
        (fun Atilde' : Fin 4 → ℝ ↦ kappaAuxG (lam * Atilde' 0 / 2)) Atilde := by
    have hfn :
        (fun Atilde' : Fin 4 → ℝ ↦ kappaAuxG (lam * Atilde' 0 / 2)) =
        kappaAuxG ∘ fun Atilde' ↦ lam * Atilde' 0 / 2 := rfl
    rw [hfn]
    exact (hasDerivAt_kappaAuxG z).differentiableAt.comp Atilde hlin0
  have hinvG_diff :
      DifferentiableAt ℝ
        (fun Atilde' : Fin 4 → ℝ ↦ (kappaAuxG (lam * Atilde' 0 / 2))⁻¹) Atilde :=
    hG_diff.inv (kappaAuxG_ne_zero z)
  dsimp only
  by_cases hc : c = 0
  · subst hc
    have hfun :
        (fun Atilde' : Fin 4 → ℝ ↦ kappaSWInverse lam Atilde' 0) =
        fun Atilde' ↦ (2 / lam) * realArcsinh (lam * Atilde' 0 / 2) := by
      ext Atilde'; simp [kappaSWInverse_apply]
    rw [hfun, Dynamics.partialDeriv_const_mul, hderiv_arcsinh]
    simp only [↓reduceIte]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]
      have hlam_cancel : (2 / lam) * (lam / 2) = 1 := by field_simp [hlam]
      calc
        2 / lam * (1 / Real.sqrt (z ^ 2 + 1) * (lam / 2)) =
          (2 / lam * (lam / 2)) * (1 / Real.sqrt (z ^ 2 + 1)) := by ring
        _ = 1 / Real.sqrt (z ^ 2 + 1) := by rw [hlam_cancel, one_mul]
    · simp only [ha, ↓reduceIte, mul_zero]
  · have hfun :
        (fun Atilde' : Fin 4 → ℝ ↦ kappaSWInverse lam Atilde' c) =
        fun Atilde' ↦ (kappaAuxG (lam * Atilde' 0 / 2))⁻¹ * Atilde' c := by
      ext Atilde'
      fin_cases c
      · exact absurd rfl hc
      · simp [kappaSWInverse_apply]
      · simp [kappaSWInverse_apply]
      · simp [kappaSWInverse_apply]
    rw [hfun, Dynamics.partialDeriv_mul a hinvG_diff (differentiableAt_coord c Atilde),
      hderiv_invG, partialDeriv_coord]
    simp only [hc, ↓reduceIte]
    by_cases ha0 : a = 0
    · subst ha0
      have hc0 : c ≠ 0 := hc
      simp only [↓reduceIte, hc0, mul_zero, add_zero]
      ring
    · by_cases hac : a = c
      · subst hac
        simp only [ha0, ↓reduceIte, zero_mul, zero_add, mul_one]
      · have hca : c ≠ a := Ne.symm hac
        simp only [ha0, hac, hca, ↓reduceIte, zero_mul, mul_zero, add_zero]

/-- Appendix E (Eqs. (E.3) & (E.4), lines 1064–1071, 1078–1091): under the
inverse Seiberg-Witten field redefinition $A(\tilde{A})$ (`kappaSWInverse lam`), the new
$\kappa$-Minkowski matrix $\rho(A)$ in Eq. (3.2) transforms into the previously known
matrix $\tilde{\rho}(\tilde{A})$ in Eq. (E.3):
$\frac{\partial A_s(\tilde{A})}{\partial \tilde{A}_a}\rho^s_b(A(\tilde{A})) =
\tilde{\rho}^a_b(\tilde{A})$. -/
theorem kappaSW_transforms_rho {lam : ℝ} (hlam : lam ≠ 0) (Atilde : Fin 4 → ℝ) :
    swTransformedRho (kappaRho lam) (kappaSWInverse lam) Atilde =
      kappaOldRho lam Atilde := by
  have hexp :
      Real.exp (lam * ((2 / lam) * realArcsinh (lam * Atilde 0 / 2))) =
        (kappaAuxG (lam * Atilde 0 / 2)) ^ 2 := by
    have h0 :
        lam * ((2 / lam) * realArcsinh (lam * Atilde 0 / 2)) =
          2 * realArcsinh (lam * Atilde 0 / 2) := by
      field_simp [hlam]
    rw [h0, realArcsinh_def, two_mul, Real.exp_add, Real.exp_log (kappaAuxG_pos _), sq]
  have hG_ne : kappaAuxG (lam * Atilde 0 / 2) ≠ 0 := kappaAuxG_ne_zero _
  have hcancel1 :
      (kappaAuxG (lam * Atilde 0 / 2))⁻¹ * (kappaAuxG (lam * Atilde 0 / 2)) ^ 2 =
        kappaAuxG (lam * Atilde 0 / 2) := by
    field_simp [hG_ne]
  have hcancel2 :
      ∀ c : ℝ,
        kappaAuxGDeriv (lam * Atilde 0 / 2) * (kappaAuxG (lam * Atilde 0 / 2) ^ 2)⁻¹ * c *
            (kappaAuxG (lam * Atilde 0 / 2)) ^ 2 =
          kappaAuxGDeriv (lam * Atilde 0 / 2) * c := by
    intro c
    field_simp [hG_ne]
  ext a b
  rw [swTransformedRho_apply]
  simp_rw [partialDeriv_kappaSWInverse hlam Atilde]
  fin_cases a <;> fin_cases b <;>
    simp [kappaRho_apply, kappaOldRho_apply, Fin.sum_univ_four, hexp, hcancel1, hcancel2]

/-- With the literal printed denominator $3$ in entry $(0,2)$ of Eq. (E.3), the Seiberg-Witten
transform of `kappaRho lam` under Eq. (E.4) does not equal `kappaOldRhoPrinted lam` whenever
$\lambda \neq 0$ and $\tilde{A}_2 \neq 0$. -/
theorem kappaSW_rho_printed_ne {lam : ℝ} (hlam : lam ≠ 0) {Atilde : Fin 4 → ℝ}
    (hAtilde2 : Atilde 2 ≠ 0) :
    swTransformedRho (kappaRho lam) (kappaSWInverse lam) Atilde ≠
      kappaOldRhoPrinted lam Atilde := by
  intro heq
  have h02 := congr_fun (congr_fun (heq.symm.trans (kappaSW_transforms_rho hlam Atilde)) 0) 2
  simp only [kappaOldRhoPrinted_apply, kappaOldRho_apply] at h02
  let z := lam * Atilde 0 / 2
  have hg' : kappaAuxGDeriv z ≠ 0 := by
    rw [kappaAuxGDeriv_def]
    have hsqrt : Real.sqrt (z ^ 2 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hg : Real.sqrt (z ^ 2 + 1) + z ≠ 0 := by
      rw [← kappaAuxG_def]
      exact kappaAuxG_ne_zero z
    exact div_ne_zero hg hsqrt
  have hprod : kappaAuxGDeriv z * lam * Atilde 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hg' hlam) hAtilde2
  have hzero : kappaAuxGDeriv z * lam * Atilde 2 = 0 := by
    change -kappaAuxGDeriv z * (lam * Atilde 2 / 3) =
      -kappaAuxGDeriv z * (lam * Atilde 2 / 2) at h02
    linarith
  exact hprod hzero

private lemma contDiffAt_kappaSWInverse (lam : ℝ) (Atilde : Fin 4 → ℝ) (n : WithTop ℕ∞)
    (s : Fin 4) :
    ContDiffAt ℝ n (fun A' ↦ kappaSWInverse lam A' s) Atilde := by
  have hz : ContDiffAt ℝ n (fun A' : Fin 4 → ℝ ↦ lam * A' 0 / 2) Atilde :=
    (contDiffAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contDiffAt.of_le
        le_top)).div_const 2
  have hsq : ContDiffAt ℝ n (fun A' : Fin 4 → ℝ ↦ (lam * A' 0 / 2) ^ 2 + 1) Atilde :=
    (hz.pow 2).add contDiffAt_const
  have hsqrt :
      ContDiffAt ℝ n (fun A' : Fin 4 → ℝ ↦ Real.sqrt ((lam * A' 0 / 2) ^ 2 + 1)) Atilde :=
    (Real.contDiffAt_sqrt (by positivity)).comp Atilde hsq
  have hG : ContDiffAt ℝ n (fun A' : Fin 4 → ℝ ↦ kappaAuxG (lam * A' 0 / 2)) Atilde := by
    have hfn :
        (fun A' : Fin 4 → ℝ ↦ kappaAuxG (lam * A' 0 / 2)) =
        fun A' ↦ Real.sqrt ((lam * A' 0 / 2) ^ 2 + 1) + lam * A' 0 / 2 := by
      ext A'; exact kappaAuxG_def _
    rw [hfn]
    exact hsqrt.add hz
  by_cases hs : s = 0
  · subst hs
    have hfn :
        (fun A' ↦ kappaSWInverse lam A' 0) =
        fun A' ↦ (2 / lam) * Real.log (kappaAuxG (lam * A' 0 / 2)) := by
      ext A'; simp [kappaSWInverse_apply, realArcsinh_def]
    have hlog :
        ContDiffAt ℝ n
          (Real.log ∘ fun A' : Fin 4 → ℝ ↦ kappaAuxG (lam * A' 0 / 2)) Atilde :=
      (Real.contDiffAt_log.mpr (kappaAuxG_ne_zero _)).comp Atilde hG
    rw [hfn]
    exact contDiffAt_const.mul hlog
  · have hfn :
        (fun A' ↦ kappaSWInverse lam A' s) =
        fun A' ↦ (kappaAuxG (lam * A' 0 / 2))⁻¹ * A' s := by
      ext A'
      fin_cases s
      · exact absurd rfl hs
      · simp [kappaSWInverse_apply]
      · simp [kappaSWInverse_apply]
      · simp [kappaSWInverse_apply]
    rw [hfn]
    exact (hG.inv (kappaAuxG_ne_zero _)).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) s).contDiff.contDiffAt.of_le
        le_top)

/-- Proposition 2.1(ii) for the previously known $\kappa$-Minkowski realization `kappaOldRho`
(Appendix E, line 1092): via the Seiberg-Witten map Eq. (E.4), the tensor
$\mathcal{B}_c{}^{ab}$ of `kappaOldRho` equals the $\kappa$-Minkowski structure constants
$f^{ab}_c$. -/
theorem kappaOld_bianchiTensorB_eq_structureConstants {lam : ℝ} (hlam : lam ≠ 0)
    (Atilde : Fin 4 → ℝ) (b d' e : Fin 4) :
    bianchiTensorB (kappaOldRho lam)
        (swTransformedRhoInv (kappaRhoInv lam) (kappaSWForward lam) (kappaSWInverse lam))
        Atilde b d' e =
      (kappaStructureConstants lam).f d' e b := by
  have hrho_eq : swTransformedRho (kappaRho lam) (kappaSWInverse lam) = kappaOldRho lam := by
    ext Atilde' i j
    rw [kappaSW_transforms_rho hlam Atilde']
  rw [← hrho_eq]
  have hto_diff :
      ∀ m : Fin 4,
        DifferentiableAt ℝ (fun A ↦ kappaSWForward lam A m) (kappaSWInverse lam Atilde) := by
    intro m
    have hlin_eq : (fun A : Fin 4 → ℝ ↦ lam * A 0 / 2) = fun A ↦ (lam / 2) * A 0 := by
      ext A; ring
    have hlin0 :
        DifferentiableAt ℝ (fun A : Fin 4 → ℝ ↦ lam * A 0 / 2) (kappaSWInverse lam Atilde) := by
      rw [hlin_eq]
      exact (differentiableAt_const (lam / 2)).fun_mul
        (differentiableAt_coord 0 (kappaSWInverse lam Atilde))
    by_cases hm : m = 0
    · subst hm
      have hfn :
          (fun A ↦ kappaSWForward lam A 0) =
          fun A ↦ (2 / lam) * Real.sinh (lam * A 0 / 2) := by
        ext A; simp [kappaSWForward_apply]
      rw [hfn]
      exact (differentiableAt_const (2 / lam)).fun_mul
        (Real.differentiable_sinh.differentiableAt.comp _ hlin0)
    · have hfn :
          (fun A ↦ kappaSWForward lam A m) = fun A ↦ Real.exp (lam * A 0 / 2) * A m := by
        ext A
        fin_cases m
        · exact absurd rfl hm
        · simp [kappaSWForward_apply]
        · simp [kappaSWForward_apply]
        · simp [kappaSWForward_apply]
      rw [hfn]
      exact (Real.differentiable_exp.differentiableAt.comp _ hlin0).fun_mul
        (differentiableAt_coord m _)
  exact bianchiTensorB_eq_structureConstants_of_seibergWitten (kappaStructureConstants lam)
    (kappaRho lam) (kappaRhoInv lam) (kappaSWForward lam) (kappaSWInverse lam) Atilde
    (kappa_bianchiTensorB_eq_structureConstants lam (kappaSWInverse lam Atilde))
    (fun s b' ↦ (contDiffAt_kappaRho lam (kappaSWInverse lam Atilde) 1 s b').differentiableAt
      (by simp))
    (fun s ↦ contDiffAt_kappaSWInverse lam Atilde 2 s)
    hto_diff
    (kappaSWForward_kappaSWInverse hlam Atilde)
    (Filter.Eventually.of_forall (kappaSWInverse_kappaSWForward hlam))
    b d' e

end AppendixESeibergWittenEquivalence

end Papers.arxiv_2304_04857
