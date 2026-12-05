module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu,
   "Galerkin-Koornwinder approximations of delay differential equations for physicists",
   arXiv:2304.02228, https://arxiv.org/abs/2304.02228. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun and Honghu Liu,
"Galerkin-Koornwinder approximations of delay differential equations for physicists",
arXiv:2304.02228, https://arxiv.org/abs/2304.02228.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2304_02228/README.md.
-/

public import Papers.arxiv_2304_02228.GalerkinApproximation
public import Papers.arxiv_2304_02228.SpaceTime

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Suarez–Schopf ENSO Delay Differential Equation and 6-D GK Benchmark

This module formalizes Subsection I.D and the matrix construction in Appendix A of Mickaël D.
Chekroun and Honghu Liu, *Galerkin-Koornwinder approximations of delay differential equations for
physicists* (`arXiv:2304.02228`):

1. **Suarez–Schopf DDE and fixed points**: the delayed El Niño–Southern Oscillation (ENSO) model
   $\frac{\mathrm{d}T}{\mathrm{d}t} = T(t) - \alpha T(t - \tau) - T^3(t)$
   (`Papers.arxiv_2304_02228.IsSuarezSchopfSolution`,
   `Papers.arxiv_2304_02228.isSuarezSchopfSolution_iff_isScalarDdeSolution`) and its
   three distinct equilibria $0$, $T_+ = \sqrt{1 - \alpha}$, and $T_- = -\sqrt{1 - \alpha}$
   (`Papers.arxiv_2304_02228.isSuarezSchopfSolution_const_iff`,
   `Papers.arxiv_2304_02228.suarezSchopf_fixedPoints_nodup`).
2. **Perturbed DDE around $T_+$**: exact equivalence between solutions $T$ of the Suarez–Schopf
   equation and perturbations $x = T - T_+$ satisfying
   $\frac{\mathrm{d}x}{\mathrm{d}t} = (1 - 3T_+^2)x(t) - \alpha x(t-\tau) - 3T_+ x^2(t) - x^3(t)$,
   together with its specialization of the general scalar DDE Eq. (I.1)
   (`Papers.arxiv_2304_02228.IsSuarezSchopfPerturbedSolution`,
   `Papers.arxiv_2304_02228.isSuarezSchopfSolution_iff_perturbed`,
   `Papers.arxiv_2304_02228.isSuarezSchopfPerturbedSolution_iff_isScalarDdeSolution`).
3. **$N$-D Galerkin–Koornwinder approximation and matrix entry verification**: the linear matrix
   `Papers.arxiv_2304_02228.suarezSchopfMatrix`, inverse-norm-squared vector
   `Papers.arxiv_2304_02228.gkInvNormSqVec`, quadratic and cubic
   nonlinear mappings `Papers.arxiv_2304_02228.suarezSchopfG2`,
   `Papers.arxiv_2304_02228.suarezSchopfG3`, `Papers.arxiv_2304_02228.suarezSchopfG`
   (independent
   of $\tau$), and non-vacuous counterexamples
   (`Papers.arxiv_2304_02228.suarezSchopfMatrix_ne_literal_outer_sum`,
   `Papers.arxiv_2304_02228.suarezSchopfParam_ne_literal_outer_sum`) refuting the extraneous outer
   summation over $n$
   printed in the entrywise matrix display.
4. **6-D benchmark at $\alpha = 3/4$, $T_+ = 1/2$, $N = 6$**: decomposition
   $A(\tau) = M_1 + \frac{1}{\tau} M_2$, the 6-D vector field identity, exact rational values for
   all 36 entries of $M_1$ and $M_2$ (matching the published numerical matrices identically on rows
   $0, 1, 2$ and within $5 \times 10^{-5}$ four-decimal rounding across all 36 entries), and
   non-stationary local ODE solution existence with Hilbert-space Galerkin orthogonality.

## Main declarations

- Suarez–Schopf DDE and fixed points: `Papers.arxiv_2304_02228.IsSuarezSchopfSolution`,
  `Papers.arxiv_2304_02228.isSuarezSchopfSolution_def`,
  `Papers.arxiv_2304_02228.isSuarezSchopfSolution_iff`,
  `Papers.arxiv_2304_02228.isSuarezSchopfSolution_iff_isScalarDdeSolution`,
  `Papers.arxiv_2304_02228.suarezSchopfPos`,
  `Papers.arxiv_2304_02228.suarezSchopfPos_def`, `Papers.arxiv_2304_02228.suarezSchopfPos_pos`,
  `Papers.arxiv_2304_02228.suarezSchopfPos_sq`,
  `Papers.arxiv_2304_02228.suarezSchopfNeg`, `Papers.arxiv_2304_02228.suarezSchopfNeg_def`,
  `Papers.arxiv_2304_02228.isSuarezSchopfSolution_const_iff`,
  `Papers.arxiv_2304_02228.suarezSchopf_fixedPoints_nodup`.
- Perturbed DDE: `Papers.arxiv_2304_02228.suarezSchopfNonlinearity`,
  `Papers.arxiv_2304_02228.suarezSchopfNonlinearity_def`,
  `Papers.arxiv_2304_02228.IsSuarezSchopfPerturbedSolution`,
  `Papers.arxiv_2304_02228.isSuarezSchopfPerturbedSolution_def`,
  `Papers.arxiv_2304_02228.isSuarezSchopfPerturbedSolution_iff`,
  `Papers.arxiv_2304_02228.isSuarezSchopfSolution_iff_perturbed`,
  `Papers.arxiv_2304_02228.isSuarezSchopfPerturbedSolution_iff_isScalarDdeSolution`.
- $N$-D GK approximation and statement-discrepancy checks:
  `Papers.arxiv_2304_02228.suarezSchopfMatrix`,
  `Papers.arxiv_2304_02228.suarezSchopfMatrix_def`,
  `Papers.arxiv_2304_02228.suarezSchopfMatrix_apply`,
  `Papers.arxiv_2304_02228.suarezSchopfMatrix_ne_literal_outer_sum`,
  `Papers.arxiv_2304_02228.suarezSchopfParam_ne_literal_outer_sum`,
  `Papers.arxiv_2304_02228.gkInvNormSqVec`, `Papers.arxiv_2304_02228.gkInvNormSqVec_def`,
  `Papers.arxiv_2304_02228.gkInvNormSqVec_apply`,
  `Papers.arxiv_2304_02228.suarezSchopfG2`, `Papers.arxiv_2304_02228.suarezSchopfG2_def`,
  `Papers.arxiv_2304_02228.suarezSchopfG3`, `Papers.arxiv_2304_02228.suarezSchopfG3_def`,
  `Papers.arxiv_2304_02228.suarezSchopfG`, `Papers.arxiv_2304_02228.suarezSchopfG_def`,
  `Papers.arxiv_2304_02228.gkNonlinearMap_suarezSchopf_eq`.
- 6-D benchmark at $\alpha = 3/4$: `Papers.arxiv_2304_02228.suarezSchopfPos_three_quarters`,
  `Papers.arxiv_2304_02228.suarezSchopfM1`,
  `Papers.arxiv_2304_02228.suarezSchopfM1_def`, `Papers.arxiv_2304_02228.suarezSchopfM2`,
  `Papers.arxiv_2304_02228.suarezSchopfM2_def`,
  `Papers.arxiv_2304_02228.suarezSchopfMatrix_six_eq`,
  `Papers.arxiv_2304_02228.suarezSchopf_six_vectorField_eq`,
  `Papers.arxiv_2304_02228.suarezSchopfM1_eq`, `Papers.arxiv_2304_02228.suarezSchopfM2_eq`,
  `Papers.arxiv_2304_02228.suarezSchopfM1_rows_012_eq`,
  `Papers.arxiv_2304_02228.suarezSchopfM2_rows_012_eq`,
  `Papers.arxiv_2304_02228.suarezSchopfM1_abs_sub_printed_lt`,
  `Papers.arxiv_2304_02228.suarezSchopfM2_abs_sub_printed_lt`,
  `Papers.arxiv_2304_02228.exists_suarezSchopf_six_solution`.

## Source correspondence

- `GK_Tutorial_v2.tex` (`arXiv:2304.02228`):
  - Section I.D (`\label{eq:SS}`, lines 401–410):
    `Papers.arxiv_2304_02228.IsSuarezSchopfSolution`,
    `Papers.arxiv_2304_02228.isSuarezSchopfSolution_iff_isScalarDdeSolution`,
    `Papers.arxiv_2304_02228.isSuarezSchopfSolution_const_iff`,
    `Papers.arxiv_2304_02228.suarezSchopf_fixedPoints_nodup`.
  - Section I.D (`\label{Eq_SS_perturb}`, lines 412–425):
    `Papers.arxiv_2304_02228.suarezSchopfNonlinearity`,
    `Papers.arxiv_2304_02228.IsSuarezSchopfPerturbedSolution`,
    `Papers.arxiv_2304_02228.isSuarezSchopfSolution_iff_perturbed`,
    `Papers.arxiv_2304_02228.isSuarezSchopfPerturbedSolution_iff_isScalarDdeSolution`.
  - Section I.D (`\label{Eq_Galerkin_SS}`, lines 426–453):
    `Papers.arxiv_2304_02228.suarezSchopfMatrix`,
    `Papers.arxiv_2304_02228.suarezSchopfMatrix_apply`,
    `Papers.arxiv_2304_02228.gkInvNormSqVec`,
    `Papers.arxiv_2304_02228.suarezSchopfG2`, `Papers.arxiv_2304_02228.suarezSchopfG3`,
    `Papers.arxiv_2304_02228.suarezSchopfG`,
    `Papers.arxiv_2304_02228.gkNonlinearMap_suarezSchopf_eq`.
  - Section I.D (`\label{Eq_Galerkin_SS_6D}`, lines 456–487)
    and Appendix A (`\label{sect:coef_matrix_proof}`, lines 495–508):
    `Papers.arxiv_2304_02228.suarezSchopfPos_three_quarters`,
    `Papers.arxiv_2304_02228.suarezSchopfM1`, `Papers.arxiv_2304_02228.suarezSchopfM2`,
    `Papers.arxiv_2304_02228.suarezSchopfMatrix_six_eq`,
    `Papers.arxiv_2304_02228.suarezSchopf_six_vectorField_eq`,
    `Papers.arxiv_2304_02228.suarezSchopfM1_eq`, `Papers.arxiv_2304_02228.suarezSchopfM2_eq`,
    `Papers.arxiv_2304_02228.suarezSchopfM1_rows_012_eq`,
    `Papers.arxiv_2304_02228.suarezSchopfM2_rows_012_eq`,
    `Papers.arxiv_2304_02228.suarezSchopfM1_abs_sub_printed_lt`,
    `Papers.arxiv_2304_02228.suarezSchopfM2_abs_sub_printed_lt`,
    `Papers.arxiv_2304_02228.exists_suarezSchopf_six_solution`.

## Formalization Notes

- Extraneous outer summation over $n$ in `\label{eq:A_SS}` (line 434) and in the opening display on
  line 497 of `GK_Tutorial_v2.tex`: the matrix entries
  $(A(\tau))_{j,n}$ and $(M_1)_{j,n}$ are single-term formulas indexed by $(j, n)$ rather than sums
  over $n \in \{0, \dots, N-1\}$. Formalized in the repaired entrywise identity
  `Papers.arxiv_2304_02228.suarezSchopfMatrix_apply` and verified against the literal outer-sum
  expressions at
  $\alpha = 3/4$, $\tau = 1$, $N = 6$, $(j, n) = (0, 0)$ in
  `Papers.arxiv_2304_02228.suarezSchopfMatrix_ne_literal_outer_sum` and
  `Papers.arxiv_2304_02228.suarezSchopfParam_ne_literal_outer_sum`.
-/

public section

namespace Papers.arxiv_2304_02228

open Matrix
open scoped InnerProductSpace

/-! ### 1. Suarez–Schopf Delay Differential Equation and Fixed Points -/

section FixedPoints

/-- Solution predicate for the scalar Suarez–Schopf ENSO delay differential equation
$\frac{\mathrm{d}T}{\mathrm{d}t} = T(t) - \alpha T(t - \tau) - T^3(t)$ for $t \ge 0$ with
continuous history on $[-\tau, \infty)$. -/
def IsSuarezSchopfSolution (α τ : ℝ) (T : ℝ → ℝ) : Prop :=
  ContinuousOn T (Set.Ici (-τ)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt T (T t - α * T (t - τ) - (T t) ^ 3) (Set.Ici (0 : ℝ)) t

/-- Definitional equation for `Papers.arxiv_2304_02228.IsSuarezSchopfSolution`. -/
theorem isSuarezSchopfSolution_def (α τ : ℝ) (T : ℝ → ℝ) :
    IsSuarezSchopfSolution α τ T =
      (ContinuousOn T (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt T (T t - α * T (t - τ) - (T t) ^ 3) (Set.Ici (0 : ℝ)) t) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2304_02228.IsSuarezSchopfSolution`. -/
@[simp, grind =]
theorem isSuarezSchopfSolution_iff (α τ : ℝ) (T : ℝ → ℝ) :
    IsSuarezSchopfSolution α τ T ↔
      ContinuousOn T (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt T (T t - α * T (t - τ) - (T t) ^ 3) (Set.Ici (0 : ℝ)) t :=
  Iff.rfl

/-- Identification of the Suarez–Schopf DDE as an instance of
`Papers.arxiv_2304_02228.IsScalarDdeSolution` with
$a = 1$, $b = -\alpha$, $c = 0$, and $F(u_1, u_2, u_3) = -u_1^3$. -/
theorem isSuarezSchopfSolution_iff_isScalarDdeSolution (α τ : ℝ) (T : ℝ → ℝ) :
    IsSuarezSchopfSolution α τ T ↔
      IsScalarDdeSolution 1 (-α) 0 τ (fun u₁ _ _ ↦ -u₁ ^ 3) T := by
  rw [isSuarezSchopfSolution_iff, isScalarDdeSolution_iff]
  refine and_congr_right' (forall₂_congr fun t _ ↦ ?_)
  have hrhs : T t - α * T (t - τ) - (T t) ^ 3 =
      ddeRhs 1 (-α) 0 (fun u₁ _ _ ↦ -u₁ ^ 3) (T t) (T (t - τ)) (∫ s in (t - τ)..t, T s) := by
    rw [ddeRhs_def]; ring
  rw [hrhs]

/-- Positive nontrivial equilibrium $T_+ = \sqrt{1 - \alpha}$ of the Suarez–Schopf model. -/
noncomputable def suarezSchopfPos (α : ℝ) : ℝ :=
  Real.sqrt (1 - α)

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfPos`. -/
theorem suarezSchopfPos_def (α : ℝ) : suarezSchopfPos α = Real.sqrt (1 - α) := by
  rfl

/-- Positivity of $T_+ = \sqrt{1 - \alpha}$ when $\alpha < 1$. -/
theorem suarezSchopfPos_pos {α : ℝ} (hα : α < 1) : 0 < suarezSchopfPos α :=
  Real.sqrt_pos.mpr (sub_pos.mpr hα)

/-- Defining square identity $T_+^2 = 1 - \alpha$ when $\alpha \le 1$. -/
theorem suarezSchopfPos_sq {α : ℝ} (hα : α ≤ 1) : (suarezSchopfPos α) ^ 2 = 1 - α :=
  Real.sq_sqrt (sub_nonneg.mpr hα)

/-- Negative nontrivial equilibrium $T_- = -\sqrt{1 - \alpha}$ of the Suarez–Schopf model. -/
noncomputable def suarezSchopfNeg (α : ℝ) : ℝ :=
  -Real.sqrt (1 - α)

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfNeg`. -/
theorem suarezSchopfNeg_def (α : ℝ) : suarezSchopfNeg α = -Real.sqrt (1 - α) := by
  rfl

/-- Characterization of constant equilibria of the Suarez–Schopf DDE for $\alpha \le 1$ (including
all $\alpha \in (0, 1)$): the constant function $t \mapsto c$ solves the DDE if and only if
$c \in \{0, T_+, T_-\}$. -/
theorem isSuarezSchopfSolution_const_iff {α : ℝ} (hα : α ≤ 1) (τ c : ℝ) :
    IsSuarezSchopfSolution α τ (fun _ ↦ c) ↔
      c = 0 ∨ c = suarezSchopfPos α ∨ c = suarezSchopfNeg α := by
  have hsq : (suarezSchopfPos α) ^ 2 = 1 - α := suarezSchopfPos_sq hα
  rw [isSuarezSchopfSolution_iff]
  constructor
  · rintro ⟨_, hderiv⟩
    have h0 := hderiv 0 (Set.mem_Ici.mpr le_rfl)
    have hc : HasDerivWithinAt (fun _ : ℝ ↦ c) 0 (Set.Ici (0 : ℝ)) 0 :=
      hasDerivWithinAt_const 0 (Set.Ici (0 : ℝ)) c
    have heq : c - α * c - c ^ 3 = 0 := by
      rw [← h0.derivWithin (uniqueDiffWithinAt_Ici 0),
        hc.derivWithin (uniqueDiffWithinAt_Ici 0)]
    have hfac : c * (c ^ 2 - (suarezSchopfPos α) ^ 2) = 0 := by
      rw [hsq]
      linarith [heq]
    rcases mul_eq_zero.mp hfac with rfl | hquad
    · exact Or.inl rfl
    · right
      have hsq_eq : c ^ 2 = (suarezSchopfPos α) ^ 2 := sub_eq_zero.mp hquad
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact Or.inl hpos
      · exact Or.inr (by rw [suarezSchopfNeg_def, ← suarezSchopfPos_def]; exact hneg)
  · intro hc
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hrhs : c - α * c - c ^ 3 = 0 := by
      rcases hc with rfl | hc | hc
      · ring
      · rw [hc, show suarezSchopfPos α - α * suarezSchopfPos α - (suarezSchopfPos α) ^ 3 =
            suarezSchopfPos α * ((1 - α) - (suarezSchopfPos α) ^ 2) by ring,
          hsq, sub_self, mul_zero]
      · rw [hc, suarezSchopfNeg_def, ← suarezSchopfPos_def]
        calc
          -suarezSchopfPos α - α * (-suarezSchopfPos α) - (-suarezSchopfPos α) ^ 3
            = -(suarezSchopfPos α * ((1 - α) - (suarezSchopfPos α) ^ 2)) := by ring
          _ = 0 := by rw [hsq, sub_self, mul_zero, neg_zero]
    rw [hrhs]
    exact hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) c

/-- For $\alpha < 1$ (including all $\alpha \in (0, 1)$), the three Suarez–Schopf fixed points $0$,
$T_+$, and $T_-$ are pairwise distinct. -/
theorem suarezSchopf_fixedPoints_nodup {α : ℝ} (hα : α < 1) :
    ([0, suarezSchopfPos α, suarezSchopfNeg α] : List ℝ).Nodup := by
  have hpos : 0 < suarezSchopfPos α := suarezSchopfPos_pos hα
  have hneg_lt : suarezSchopfNeg α < 0 := by
    rw [suarezSchopfNeg_def, ← suarezSchopfPos_def]
    linarith
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true]
  exact ⟨⟨hpos.ne'.symm, hneg_lt.ne'⟩, ⟨ne_of_gt (lt_trans hneg_lt hpos), not_false⟩⟩

end FixedPoints

/-! ### 2. Perturbed DDE around $T_+$ -/

section PerturbedDDE

/-- Nonlinearity $F(x) = -3 T_+ x^2 - x^3$ of the Suarez–Schopf DDE shifted to the nontrivial
positive steady state $T_+$. -/
noncomputable def suarezSchopfNonlinearity (α : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun u₁ _ _ ↦ -3 * suarezSchopfPos α * u₁ ^ 2 - u₁ ^ 3

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfNonlinearity`. -/
theorem suarezSchopfNonlinearity_def (α u₁ u₂ u₃ : ℝ) :
    suarezSchopfNonlinearity α u₁ u₂ u₃ = -3 * suarezSchopfPos α * u₁ ^ 2 - u₁ ^ 3 := by
  rfl

/-- Solution predicate for the perturbed Suarez–Schopf DDE in $x = T - T_+$:
$\frac{\mathrm{d}x}{\mathrm{d}t} = (1 - 3 T_+^2) x(t) - \alpha x(t - \tau) - 3 T_+ x^2(t) -
x^3(t)$. -/
def IsSuarezSchopfPerturbedSolution (α τ : ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (-τ)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x
        ((1 - 3 * (suarezSchopfPos α) ^ 2) * x t - α * x (t - τ) -
          3 * suarezSchopfPos α * (x t) ^ 2 - (x t) ^ 3)
        (Set.Ici (0 : ℝ)) t

/-- Definitional equation for `Papers.arxiv_2304_02228.IsSuarezSchopfPerturbedSolution`. -/
theorem isSuarezSchopfPerturbedSolution_def (α τ : ℝ) (x : ℝ → ℝ) :
    IsSuarezSchopfPerturbedSolution α τ x =
      (ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            ((1 - 3 * (suarezSchopfPos α) ^ 2) * x t - α * x (t - τ) -
              3 * suarezSchopfPos α * (x t) ^ 2 - (x t) ^ 3)
            (Set.Ici (0 : ℝ)) t) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2304_02228.IsSuarezSchopfPerturbedSolution`. -/
@[simp, grind =]
theorem isSuarezSchopfPerturbedSolution_iff (α τ : ℝ) (x : ℝ → ℝ) :
    IsSuarezSchopfPerturbedSolution α τ x ↔
      ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            ((1 - 3 * (suarezSchopfPos α) ^ 2) * x t - α * x (t - τ) -
              3 * suarezSchopfPos α * (x t) ^ 2 - (x t) ^ 3)
            (Set.Ici (0 : ℝ)) t :=
  Iff.rfl

/-- Identification of the perturbed Suarez–Schopf equation with the general scalar DDE
`Papers.arxiv_2304_02228.IsScalarDdeSolution` under the parameters
$a = 1 - 3 T_+^2$, $b = -\alpha$, $c = 0$, and $F(u_1, u_2, u_3) = -3 T_+ u_1^2 - u_1^3$. -/
theorem isSuarezSchopfPerturbedSolution_iff_isScalarDdeSolution (α τ : ℝ) (x : ℝ → ℝ) :
    IsSuarezSchopfPerturbedSolution α τ x ↔
      IsScalarDdeSolution (1 - 3 * (suarezSchopfPos α) ^ 2) (-α) 0 τ
        (suarezSchopfNonlinearity α) x := by
  rw [isSuarezSchopfPerturbedSolution_iff, isScalarDdeSolution_iff]
  refine and_congr_right' (forall₂_congr fun t _ ↦ ?_)
  have hrhs :
      (1 - 3 * (suarezSchopfPos α) ^ 2) * x t - α * x (t - τ) -
          3 * suarezSchopfPos α * (x t) ^ 2 - (x t) ^ 3 =
        ddeRhs (1 - 3 * (suarezSchopfPos α) ^ 2) (-α) 0 (suarezSchopfNonlinearity α)
          (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s) := by
    rw [ddeRhs_def, suarezSchopfNonlinearity_def]; ring
  rw [hrhs]

/-- Exact equivalence between solutions $T$ of the Suarez–Schopf DDE and perturbations
$x = T - T_+$ solving the shifted DDE around $T_+$ (for $\alpha \le 1$). -/
theorem isSuarezSchopfSolution_iff_perturbed {α τ : ℝ} (hα : α ≤ 1) (T : ℝ → ℝ) :
    IsSuarezSchopfSolution α τ T ↔
      IsSuarezSchopfPerturbedSolution α τ (fun t ↦ T t - suarezSchopfPos α) := by
  have hsq : (suarezSchopfPos α) ^ 2 = 1 - α := suarezSchopfPos_sq hα
  have hrhs (t : ℝ) :
      T t - α * T (t - τ) - (T t) ^ 3 =
        (1 - 3 * (suarezSchopfPos α) ^ 2) * (T t - suarezSchopfPos α) -
          α * (T (t - τ) - suarezSchopfPos α) -
          3 * suarezSchopfPos α * (T t - suarezSchopfPos α) ^ 2 -
          (T t - suarezSchopfPos α) ^ 3 := by
    linear_combination -suarezSchopfPos α * hsq
  rw [isSuarezSchopfSolution_iff, isSuarezSchopfPerturbedSolution_iff]
  constructor
  · rintro ⟨hcont, hderiv⟩
    refine ⟨hcont.sub continuousOn_const, fun t ht ↦ ?_⟩
    rw [← hrhs t]
    exact (hderiv t ht).sub_const (suarezSchopfPos α)
  · rintro ⟨hcont, hderiv⟩
    have hadd : T = fun t ↦ (T t - suarezSchopfPos α) + suarezSchopfPos α := by
      ext t; ring
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [hadd]
      exact hcont.add continuousOn_const
    · rw [hrhs t]
      have h1 := (hderiv t ht).add_const (suarezSchopfPos α)
      have hfn : (fun t ↦ T t - suarezSchopfPos α + suarezSchopfPos α) = T := by ext t; ring
      rwa [hfn] at h1

end PerturbedDDE

/-! ### 3. $N$-D GK Approximation of Suarez–Schopf and Statement-Discrepancy Checks -/

section GeneralSuarezSchopfGK

/-- $N \times N$ Galerkin–Koornwinder linear matrix $A(\tau)$ for the perturbed Suarez–Schopf
model (`a = 1 - 3 T_+^2`, `b = -α`, `c = 0`). -/
noncomputable def suarezSchopfMatrix (α τ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  gkLinearMatrix (1 - 3 * (suarezSchopfPos α) ^ 2) (-α) 0 τ N

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfMatrix`. -/
theorem suarezSchopfMatrix_def (α τ : ℝ) (N : ℕ) :
    suarezSchopfMatrix α τ N = gkLinearMatrix (1 - 3 * (suarezSchopfPos α) ^ 2) (-α) 0 τ N := by
  rfl

/-- Repaired entrywise formula for `suarezSchopfMatrix α τ N j n`, derived from `gkLinearMatrix`
with `a = 1 - 3 T_+^2`, `b = -α`, `c = 0`. -/
theorem suarezSchopfMatrix_apply (α τ : ℝ) {N : ℕ} (j n : Fin N) :
    suarezSchopfMatrix α τ N j n =
      (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
        (1 - 3 * (suarezSchopfPos α) ^ 2 - α * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
          (2 / τ) *
            ∑ k : Fin (n : ℕ),
              Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                ((if (j : ℕ) = (k : ℕ) then Polynomial.koornwinderNormSq (j : ℕ) else 0) - 1)) := by
  rw [suarezSchopfMatrix_def, gkLinearMatrix_apply]
  ring_nf

private theorem suarezSchopfPos_three_quarters_aux : suarezSchopfPos (3 / 4 : ℝ) = 1 / 2 := by
  rw [suarezSchopfPos_def, show (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Explicit disproof of the extraneous outer $\sum_{n=0}^{N-1}$ printed in the entrywise display
of $A(\tau)_{j,n}$ at $\alpha = 3/4 \in (0, 1)$, $\tau = 1 > 0$, $N = 6$, $(j, n) = (0, 0)$:
the true entry is $-1/4$, whereas the outer-summed expression evaluates to $39/2$. -/
theorem suarezSchopfMatrix_ne_literal_outer_sum :
    (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < 1 ∧
      suarezSchopfMatrix (3 / 4) 1 6 0 0 = -1 / 4 ∧
      (1 / Polynomial.koornwinderNormSq 0) *
          (∑ n : Fin 6,
            (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
              (3 / 4 : ℝ) * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
              (2 / (1 : ℝ)) *
                ∑ k : Fin (n : ℕ),
                  Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                    ((if 0 = (k : ℕ) then Polynomial.koornwinderNormSq 0 else 0) - 1))) =
        39 / 2 ∧
      suarezSchopfMatrix (3 / 4) 1 6 0 0 ≠
        (1 / Polynomial.koornwinderNormSq 0) *
          (∑ n : Fin 6,
            (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
              (3 / 4 : ℝ) * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
              (2 / (1 : ℝ)) *
                ∑ k : Fin (n : ℕ),
                  Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                    ((if 0 = (k : ℕ) then Polynomial.koornwinderNormSq 0 else 0) - 1))) := by
  have h00 : suarezSchopfMatrix (3 / 4) 1 6 0 0 = -1 / 4 := by
    rw [suarezSchopfMatrix_apply, suarezSchopfPos_three_quarters_aux]
    simp [Polynomial.koornwinderNormSq_zero]
    norm_num
  have hsum :
      (1 / Polynomial.koornwinderNormSq 0) *
          (∑ n : Fin 6,
            (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
              (3 / 4 : ℝ) * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
              (2 / (1 : ℝ)) *
                ∑ k : Fin (n : ℕ),
                  Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                    ((if 0 = (k : ℕ) then Polynomial.koornwinderNormSq 0 else 0) - 1))) =
        39 / 2 := by
    rw [suarezSchopfPos_three_quarters_aux, Polynomial.koornwinderNormSq_zero]
    simp [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five,
      Polynomial.koornwinderDerivCoeff_one, Polynomial.koornwinderDerivCoeff_two,
      Polynomial.koornwinderDerivCoeff_three, Polynomial.koornwinderDerivCoeff_four,
      Polynomial.koornwinderDerivCoeff_five]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, h00, hsum, ?_⟩
  rw [h00, hsum]
  norm_num

/-- Explicit disproof of the extraneous outer $\sum_{n=0}^{N-1}$ in the $M_1$-term formula in
Appendix A at $\alpha = 3/4 \in (0, 1)$, $N = 6$, $(j, n) = (0, 0)$: the single $(0, 0)$ parameter
entry is $-1/4$, whereas the outer-summed expression evaluates to $15/2$. -/
theorem suarezSchopfParam_ne_literal_outer_sum :
    (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 / Polynomial.koornwinderNormSq 0) *
          (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
            (3 / 4 : ℝ) * (Polynomial.koornwinderReal 0).eval (-1)) = -1 / 4 ∧
      (1 / Polynomial.koornwinderNormSq 0) *
          ∑ n : Fin 6,
            (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
              (3 / 4 : ℝ) * (Polynomial.koornwinderReal (n : ℕ)).eval (-1)) = 15 / 2 ∧
      (1 / Polynomial.koornwinderNormSq 0) *
          (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
            (3 / 4 : ℝ) * (Polynomial.koornwinderReal 0).eval (-1)) ≠
        (1 / Polynomial.koornwinderNormSq 0) *
          ∑ n : Fin 6,
            (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
              (3 / 4 : ℝ) * (Polynomial.koornwinderReal (n : ℕ)).eval (-1)) := by
  have hsingle :
      (1 / Polynomial.koornwinderNormSq 0) *
          (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
            (3 / 4 : ℝ) * (Polynomial.koornwinderReal 0).eval (-1)) = -1 / 4 := by
    rw [suarezSchopfPos_three_quarters_aux, Polynomial.koornwinderNormSq_zero,
      Polynomial.koornwinderReal_zero, Polynomial.eval_one]
    norm_num
  have hsum :
      (1 / Polynomial.koornwinderNormSq 0) *
          ∑ n : Fin 6,
            (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2 -
              (3 / 4 : ℝ) * (Polynomial.koornwinderReal (n : ℕ)).eval (-1)) = 15 / 2 := by
    rw [suarezSchopfPos_three_quarters_aux, Polynomial.koornwinderNormSq_zero]
    simp [Fin.sum_univ_six]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, hsingle, hsum, ?_⟩
  rw [hsingle, hsum]
  norm_num

/-- Column vector $\boldsymbol{\nu}_N = \bigl(\|\mathcal{K}_0\|_{\mathcal{E}}^{-2}, \dots,
\|\mathcal{K}_{N-1}\|_{\mathcal{E}}^{-2}\bigr)^T$ of inverse squared Koornwinder norms. -/
noncomputable def gkInvNormSqVec (N : ℕ) (j : Fin N) : ℝ :=
  1 / Polynomial.koornwinderNormSq (j : ℕ)

/-- Definitional equation for `Papers.arxiv_2304_02228.gkInvNormSqVec`. -/
theorem gkInvNormSqVec_def (N : ℕ) :
    gkInvNormSqVec N = fun j : Fin N ↦ 1 / Polynomial.koornwinderNormSq (j : ℕ) := by
  rfl

/-- Componentwise evaluation of `Papers.arxiv_2304_02228.gkInvNormSqVec`. -/
@[simp, grind =]
theorem gkInvNormSqVec_apply (N : ℕ) (j : Fin N) :
    gkInvNormSqVec N j = 1 / Polynomial.koornwinderNormSq (j : ℕ) := by
  rfl

/-- Quadratic part $G_2(\boldsymbol{y}) = -3 T_+ \bigl(\sum_{n=0}^{N-1} y_n\bigr)^2
\boldsymbol{\nu}_N$ of the Suarez–Schopf GK nonlinearity. -/
noncomputable def suarezSchopfG2 (α : ℝ) {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ :=
  (-3 * suarezSchopfPos α * (∑ n : Fin N, y n) ^ 2) • gkInvNormSqVec N

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfG2`. -/
theorem suarezSchopfG2_def (α : ℝ) {N : ℕ} (y : Fin N → ℝ) :
    suarezSchopfG2 α y = (-3 * suarezSchopfPos α * (∑ n : Fin N, y n) ^ 2) • gkInvNormSqVec N := by
  rfl

/-- Cubic part $G_3(\boldsymbol{y}) = -\bigl(\sum_{n=0}^{N-1} y_n\bigr)^3 \boldsymbol{\nu}_N$
of the Suarez–Schopf GK nonlinearity. -/
noncomputable def suarezSchopfG3 {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ :=
  (-(∑ n : Fin N, y n) ^ 3) • gkInvNormSqVec N

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfG3`. -/
theorem suarezSchopfG3_def {N : ℕ} (y : Fin N → ℝ) :
    suarezSchopfG3 y = (-(∑ n : Fin N, y n) ^ 3) • gkInvNormSqVec N := by
  rfl

/-- Total $N$-D Suarez–Schopf GK nonlinearity $G(\boldsymbol{y}) = G_2(\boldsymbol{y}) +
G_3(\boldsymbol{y})$. -/
noncomputable def suarezSchopfG (α : ℝ) {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ :=
  suarezSchopfG2 α y + suarezSchopfG3 y

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfG`. -/
theorem suarezSchopfG_def (α : ℝ) {N : ℕ} (y : Fin N → ℝ) :
    suarezSchopfG α y = suarezSchopfG2 α y + suarezSchopfG3 y := by
  rfl

/-- Exact identification of the general GK nonlinear map `gkNonlinearMap` specialized to
`suarezSchopfNonlinearity α` with `suarezSchopfG α y` (independent of the delay $\tau$). -/
theorem gkNonlinearMap_suarezSchopf_eq (α τ : ℝ) {N : ℕ} (y : Fin N → ℝ) :
    gkNonlinearMap (suarezSchopfNonlinearity α) τ y = suarezSchopfG α y := by
  ext j
  simp only [gkNonlinearMap_apply, suarezSchopfNonlinearity_def, suarezSchopfG_def,
    suarezSchopfG2_def, suarezSchopfG3_def, Pi.add_apply, Pi.smul_apply, gkInvNormSqVec_apply,
    smul_eq_mul]
  ring

end GeneralSuarezSchopfGK

/-! ### 4. 6-D Benchmark at $\alpha = 3 / 4$, $T_+ = 1 / 2$, $N = 6$ -/

section SixDimBenchmark

/-- At $\alpha = 3 / 4$, the positive Suarez–Schopf steady state equals $T_+ = 1 / 2$. -/
theorem suarezSchopfPos_three_quarters : suarezSchopfPos (3 / 4) = 1 / 2 :=
  suarezSchopfPos_three_quarters_aux

/-- $6 \times 6$ model-parameter matrix $M_1$ for the Suarez–Schopf benchmark at $\alpha = 3 / 4$,
$T_+ = 1 / 2$. -/
noncomputable def suarezSchopfM1 : Matrix (Fin 6) (Fin 6) ℝ :=
  gkParamMatrix (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2) (-(3 / 4)) 0 0 6

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfM1`. -/
theorem suarezSchopfM1_def :
    suarezSchopfM1 = gkParamMatrix (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2) (-(3 / 4)) 0 0 6 := by
  rfl

/-- $6 \times 6$ transport matrix $M_2 = 2 P_6$ for the 6-D GK approximation. -/
noncomputable def suarezSchopfM2 : Matrix (Fin 6) (Fin 6) ℝ :=
  (2 : ℝ) • gkTransportMatrix 6

/-- Definitional equation for `Papers.arxiv_2304_02228.suarezSchopfM2`. -/
theorem suarezSchopfM2_def : suarezSchopfM2 = (2 : ℝ) • gkTransportMatrix 6 := by
  rfl

/-- Splitting of the 6-D Suarez–Schopf GK linear matrix at $\alpha = 3/4$:
$A(\tau) = M_1 + \frac{1}{\tau} M_2$. -/
theorem suarezSchopfMatrix_six_eq (τ : ℝ) :
    suarezSchopfMatrix (3 / 4) τ 6 = suarezSchopfM1 + (1 / τ) • suarezSchopfM2 := by
  rw [suarezSchopfMatrix_def, gkLinearMatrix_eq_smul_add, suarezSchopfM1_def, suarezSchopfM2_def,
    gkParamMatrix_zero_c _ _ τ 0 6, smul_smul,
    show (1 / τ) * (2 : ℝ) = 2 / τ by ring, add_comm]

/-- Full 6-D Suarez–Schopf GK vector field at $\alpha = 3/4$:
$(M_1 + \frac{1}{\tau} M_2)\boldsymbol{y}
- \bigl(\sum_{n=0}^5 y_n\bigr)^2 \bigl(3 T_+ + \sum_{n=0}^5 y_n\bigr)\boldsymbol{\nu}_6$. -/
theorem suarezSchopf_six_vectorField_eq (τ : ℝ) (y : Fin 6 → ℝ) :
    gkVectorField (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2) (-(3 / 4)) 0 τ
        (suarezSchopfNonlinearity (3 / 4)) y =
      (suarezSchopfM1 + (1 / τ) • suarezSchopfM2) *ᵥ y -
        ((∑ n : Fin 6, y n) ^ 2 * (3 * suarezSchopfPos (3 / 4) + ∑ n : Fin 6, y n)) •
          gkInvNormSqVec 6 := by
  rw [gkVectorField_def, ← suarezSchopfMatrix_def, suarezSchopfMatrix_six_eq,
    gkNonlinearMap_suarezSchopf_eq]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, suarezSchopfG_def, suarezSchopfG2_def, suarezSchopfG3_def,
    Pi.add_apply, gkInvNormSqVec_apply, smul_eq_mul]
  ring

/-- Exact rational formula for all 36 entries of `suarezSchopfM1`. -/
theorem suarezSchopfM1_eq :
    suarezSchopfM1 =
      Matrix.of
        ![![-1 / 4, 5 / 4, -5 / 2, 5, -31 / 4, 47 / 4],
          ![-3 / 20, 3 / 4, -3 / 2, 3, -93 / 20, 141 / 20],
          ![-1 / 20, 1 / 4, -1 / 2, 1, -31 / 20, 47 / 20],
          ![-7 / 340, 7 / 68, -7 / 34, 7 / 17, -217 / 340, 329 / 340],
          ![-9 / 884, 45 / 884, -45 / 442, 45 / 221, -279 / 884, 423 / 884],
          ![-11 / 1924, 55 / 1924, -55 / 962, 55 / 481, -341 / 1924, 517 / 1924]] := by
  ext i j
  rw [suarezSchopfM1_def, gkParamMatrix_apply, suarezSchopfPos_three_quarters]
  fin_cases i <;> fin_cases j <;>
    simp [Polynomial.koornwinderNormSq_zero, Polynomial.koornwinderNormSq_one,
      Polynomial.koornwinderNormSq_two, Polynomial.koornwinderNormSq_three,
      Polynomial.koornwinderNormSq_four, Polynomial.koornwinderNormSq_five,
      Polynomial.eval_neg_one_koornwinderReal] <;>
    norm_num

/-- Exact rational formula for all 36 entries of `suarezSchopfM2`. -/
theorem suarezSchopfM2_eq :
    suarezSchopfM2 =
      Matrix.of
        ![![0, 2, -3, 7, -10, 16],
          ![0, -6 / 5, 39 / 5, -51 / 5, 102 / 5, -132 / 5],
          ![0, -2 / 5, -12 / 5, 58 / 5, -61 / 5, 121 / 5],
          ![0, -14 / 85, -84 / 85, -294 / 85, 1253 / 85, -1113 / 85],
          ![0, -18 / 221, -108 / 221, -378 / 221, -990 / 221, 3924 / 221],
          ![0, -22 / 481, -132 / 481, -462 / 481, -1210 / 481, -2640 / 481]] := by
  ext i j
  rw [suarezSchopfM2_def, Matrix.smul_apply, gkTransportMatrix_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Polynomial.koornwinderNormSq_zero, Polynomial.koornwinderNormSq_one,
      Polynomial.koornwinderNormSq_two, Polynomial.koornwinderNormSq_three,
      Polynomial.koornwinderNormSq_four, Polynomial.koornwinderNormSq_five,
      Polynomial.koornwinderDerivCoeff_one, Polynomial.koornwinderDerivCoeff_two,
      Polynomial.koornwinderDerivCoeff_three, Polynomial.koornwinderDerivCoeff_four,
      Polynomial.koornwinderDerivCoeff_five, Fin.sum_univ_two,
      Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_five] <;>
    norm_num

/-- Exact agreement of rows `0, 1, 2` of `suarezSchopfM1` with the decimal entries in Eq. (M₁):
row 0 `(-0.25, 1.25, -2.5, 5, -7.75, 11.75)`, row 1 `(-0.15, 0.75, -1.5, 3, -4.65, 7.05)`,
row 2 `(-0.05, 0.25, -0.5, 1, -1.55, 2.35)`. -/
theorem suarezSchopfM1_rows_012_eq :
    (∀ j : Fin 6, suarezSchopfM1 0 j = ![-0.25, 1.25, -2.5, 5, -7.75, 11.75] j) ∧
    (∀ j : Fin 6, suarezSchopfM1 1 j = ![-0.15, 0.75, -1.5, 3, -4.65, 7.05] j) ∧
    (∀ j : Fin 6, suarezSchopfM1 2 j = ![-0.05, 0.25, -0.5, 1, -1.55, 2.35] j) := by
  rw [suarezSchopfM1_eq]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp <;> norm_num

/-- Exact agreement of rows `0, 1, 2` of `suarezSchopfM2` with the decimal entries in Eq. (M₂):
row 0 `(0, 2, -3, 7, -10, 16)`, row 1 `(0, -1.2, 7.8, -10.2, 20.4, -26.4)`,
row 2 `(0, -0.4, -2.4, 11.6, -12.2, 24.2)`. -/
theorem suarezSchopfM2_rows_012_eq :
    (∀ j : Fin 6, suarezSchopfM2 0 j = ![0, 2, -3, 7, -10, 16] j) ∧
    (∀ j : Fin 6, suarezSchopfM2 1 j = ![0, -1.2, 7.8, -10.2, 20.4, -26.4] j) ∧
    (∀ j : Fin 6, suarezSchopfM2 2 j = ![0, -0.4, -2.4, 11.6, -12.2, 24.2] j) := by
  rw [suarezSchopfM2_eq]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp <;> norm_num

/-- All 36 entries of `suarezSchopfM1` match the 4-decimal printed matrix in `GK_Tutorial_v2.tex`
within strict half-ULP rounding error `5 / 100000`. -/
theorem suarezSchopfM1_abs_sub_printed_lt (i j : Fin 6) :
    |suarezSchopfM1 i j -
        (Matrix.of
          ![![-0.25, 1.25, -2.5, 5, -7.75, 11.75],
            ![-0.15, 0.75, -1.5, 3, -4.65, 7.05],
            ![-0.05, 0.25, -0.5, 1, -1.55, 2.35],
            ![-0.0206, 0.1029, -0.2059, 0.4118, -0.6382, 0.9676],
            ![-0.0102, 0.0509, -0.1018, 0.2036, -0.3156, 0.4785],
            ![-0.0057, 0.0286, -0.0572, 0.1143, -0.1772, 0.2687]] :
          Matrix (Fin 6) (Fin 6) ℝ) i j| < (5 : ℝ) / 100000 := by
  rw [suarezSchopfM1_eq]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- All 36 entries of `suarezSchopfM2` match the 4-decimal printed matrix in `GK_Tutorial_v2.tex`
within strict half-ULP rounding error `5 / 100000`. -/
theorem suarezSchopfM2_abs_sub_printed_lt (i j : Fin 6) :
    |suarezSchopfM2 i j -
        (Matrix.of
          ![![0, 2, -3, 7, -10, 16],
            ![0, -1.2, 7.8, -10.2, 20.4, -26.4],
            ![0, -0.4, -2.4, 11.6, -12.2, 24.2],
            ![0, -0.1647, -0.9882, -3.4588, 14.7412, -13.0941],
            ![0, -0.0814, -0.4887, -1.7104, -4.4796, 17.7557],
            ![0, -0.0457, -0.2744, -0.9605, -2.5156, -5.4886]] :
          Matrix (Fin 6) (Fin 6) ℝ) i j| < (5 : ℝ) / 100000 := by
  rw [suarezSchopfM2_eq]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Non-vacuous local existence of a non-stationary 6-D Suarez–Schopf GK trajectory at
$\alpha = 3/4$, $\tau > 0$, starting at $y(0) = e_0 = (1, 0, 0, 0, 0, 0)^T$ with
$\frac{\mathrm{d}y}{\mathrm{d}t}(0) \neq 0$ and satisfying the $\mathcal{H}_\tau$-variational
Galerkin orthogonality against every rescaled Koornwinder mode $\mathcal{K}_j^\tau$. -/
theorem exists_suarezSchopf_six_solution {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε > 0, ∃ y : ℝ → Fin 6 → ℝ,
      y 0 = Pi.single 0 (1 : ℝ) ∧
        IsGkCompactSolution (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2) (-(3 / 4)) 0 τ
          (suarezSchopfNonlinearity (3 / 4)) (Set.Ioo (-ε) ε) y ∧
        (∀ t ∈ Set.Ioo (-ε) ε, ∀ j : Fin 6,
          ⟪∑ n : Fin 6,
              deriv (fun r ↦ y r n) t • Polynomial.rescaledKoornwinderAugmented hτ (n : ℕ) -
            (∑ n : Fin 6,
                y t n • ddeBasisLinearAction (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2)
                  (-(3 / 4)) 0 hτ (n : ℕ) +
              ddeNonlinearAction (suarezSchopfNonlinearity (3 / 4)) hτ (y t)),
            Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ = 0) ∧
        deriv y 0 ≠ 0 := by
  have hcont : ContDiff ℝ 1
      (fun p : ℝ × ℝ × ℝ ↦ suarezSchopfNonlinearity (3 / 4) p.1 p.2.1 p.2.2) := by
    simp only [suarezSchopfNonlinearity_def]
    exact (contDiff_const.mul (contDiff_fst.pow 2)).sub (contDiff_fst.pow 3)
  obtain ⟨ε, hε, y, hy0, hcomp, _⟩ :=
    exists_isGkAnalyticSolution_Ioo (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2) (-(3 / 4)) 0 τ
      hcont 0 (Pi.single (0 : Fin 6) (1 : ℝ))
  have hcomp' : IsGkCompactSolution (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2) (-(3 / 4)) 0 τ
      (suarezSchopfNonlinearity (3 / 4)) (Set.Ioo (-ε) ε) y := by
    simpa only [zero_sub, zero_add] using hcomp
  have hder : ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt y
        (gkVectorField (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2) (-(3 / 4)) 0 τ
          (suarezSchopfNonlinearity (3 / 4)) (y t)) t :=
    (isGkCompactSolution_iff_hasDerivAt_of_isOpen _ _ _ _ _ isOpen_Ioo y).mp hcomp'
  have hgal : ∀ t ∈ Set.Ioo (-ε) ε, ∀ j : Fin 6,
      ⟪∑ n : Fin 6,
          deriv (fun r ↦ y r n) t • Polynomial.rescaledKoornwinderAugmented hτ (n : ℕ) -
        (∑ n : Fin 6,
            y t n • ddeBasisLinearAction (1 - 3 * (suarezSchopfPos (3 / 4)) ^ 2)
              (-(3 / 4)) 0 hτ (n : ℕ) +
          ddeNonlinearAction (suarezSchopfNonlinearity (3 / 4)) hτ (y t)),
        Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ = 0 := fun t ht ↦
    ((hasDerivAt_gkVectorField_iff_galerkin_orthogonality hτ _ _ _ _ y t).mp (hder t ht)).2
  have hder0 := hder 0 ⟨neg_lt_zero.mpr hε, hε⟩
  rw [hy0] at hder0
  have hne : deriv y 0 ≠ 0 := by
    rw [hder0.deriv, suarezSchopf_six_vectorField_eq]
    intro h0
    have hcomp0 := congrArg (fun v : Fin 6 → ℝ ↦ v 0) h0
    have hM1 : suarezSchopfM1 0 0 = -1 / 4 := by
      rw [suarezSchopfM1_eq]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
    have hM2 : suarezSchopfM2 0 0 = 0 := by
      rw [suarezSchopfM2_eq]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
    have hsum : ∑ n : Fin 6, (Pi.single (0 : Fin 6) (1 : ℝ)) n = 1 := by simp
    have hcomp1 : (-1 / 4 : ℝ) + (1 / τ) * 0 - 1 ^ 2 * (3 * (1 / 2) + 1) * (1 / 2) = 0 := by
      simpa [hsum, suarezSchopfPos_three_quarters, hM1, hM2,
        Polynomial.koornwinderNormSq_zero] using hcomp0
    norm_num at hcomp1
  exact ⟨ε, hε, y, hy0, hcomp', hgal, hne⟩

end SixDimBenchmark

end Papers.arxiv_2304_02228
