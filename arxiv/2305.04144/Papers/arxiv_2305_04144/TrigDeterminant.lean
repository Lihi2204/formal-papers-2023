module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.Commutators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Papers.arxiv_2305_04144.GeneralCriteria
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 4, Example 1 (Case 2 and Case 2A Determinant): Equal-Frequency System and Matrix $V$

This module formalizes the Case 2 equal-frequency parameter system and the Case 2A linear system
matrix $V$, determinant formulas, repaired 9-branch singularity characterization, and
$L^2(\mathbb{R})$ counterexamples from Section 4, Example 1
(`main.tex`, lines 1466–1655) of Djinja, Silvestrov, and
Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».case2System`, `Papers.«arxiv-2305.04144».case2System_def`,
  `Papers.«arxiv-2305.04144».case2System_imp_comp_eq`,
  `Papers.«arxiv-2305.04144».case2System_imp_aeval_eq`,
  `Papers.«arxiv-2305.04144».trigFourOp_comp_eq_iff_case2System`,
  `Papers.«arxiv-2305.04144».trigFourOp_comp_eq_iff_omega_zero`: equal-frequency 4-equation
  system and operator equivalences for $AB = \delta BA^2$.
* `Papers.«arxiv-2305.04144».case2Matrix`, `Papers.«arxiv-2305.04144».case2Matrix_det_eq`,
  `Papers.«arxiv-2305.04144».case2Matrix_det_theta4_zero`,
  `Papers.«arxiv-2305.04144».case2Matrix_det_theta4_zero_iff_repaired`: matrix $V$, exact
  determinants, and repaired 9-branch singularity criterion.
* `Papers.«arxiv-2305.04144».case2PrintedDet`,
  `Papers.«arxiv-2305.04144».case2Matrix_det_erratum1_lp`,
  `Papers.«arxiv-2305.04144».case2PrintedDetTheta4Zero`,
  `Papers.«arxiv-2305.04144».case2_erratum2_counterexample_A_lp`,
  `Papers.«arxiv-2305.04144».case2_erratum2_counterexample_B_lp`: formal $L^2(\mathbb{R})$
  counterexamples to the printed determinants and 8-item list.

## Source correspondence

* Section 4, Example 1, Case 2 (`\eqref{SystEquationSolvingCase2FourierSeqExample}`):
  `case2System`, `case2System_imp_comp_eq`, `trigFourOp_comp_eq_iff_case2System`,
  `trigFourOp_comp_eq_iff_omega_zero`.
* Section 4, Example 1, Case 2A (`V`, `\det(V)`, 8-item list): `case2Matrix`,
  `case2Matrix_det_eq`, `case2Matrix_det_theta4_zero`,
  `case2Matrix_det_theta4_zero_iff_repaired`.

## Formalization notes

* Printed general $\det(V)$ (lines 1533–1626) omits $\theta_{A,4}$-free $\delta^0$ terms and gives
  $0$ at $\delta = 0, \theta_{A,4} = 0$ where
  $\det(V) = (\theta_{A,2}\theta_{A,3}\sigma_1\sigma_2)^2$.
* Printed $\theta_{A,4} = 0$ determinant (line 1631) misses the factor
  $(\theta_{A,2}\sigma_2 - \delta\theta_{A,3}^2\sigma_1^2)$, carries a spurious factor
  $\delta\theta_{A,3}^2$, and omits the 9th branch
  $\theta_{A,2}\sigma_2 = \delta\theta_{A,3}^2\sigma_1^2$ while stating Item 3 without
  $\theta_{A,2} = 0 \lor \theta_{A,3} = 0$.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

/-! ### Section 1: Case 2 Equal-Frequency System and Operator Equivalence -/

section Case2System

/-- The 4-equation equal-frequency parameter system for `AB = δ BA^2` on four-term trigonometric
separable integral operators (0-based `Fin 4`: `0, 1, 2, 3` correspond to indices `1, 2, 3, 4`). -/
def case2System (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) : Prop :=
  (θA 2 * θB 0 * σ₁ + θA 0 * θB 1 * σ₂ =
    δ * θA 2 * θA 0 * θB 2 * σ₁ ^ 2 + δ * θA 3 * θA 0 * θB 0 * σ₁ * σ₂ +
      δ * θA 0 * θA 1 * θB 2 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2) ∧
  (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ =
    δ * θA 2 * θA 0 * θB 3 * σ₁ ^ 2 + δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ +
      δ * θA 0 * θA 1 * θB 3 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2) ∧
  (θA 2 * θB 2 * σ₁ + θA 0 * θB 3 * σ₂ =
    δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2 + δ * θA 3 * θA 2 * θB 0 * σ₁ * σ₂ +
      δ * θA 3 * θA 0 * θB 2 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 0 * σ₂ ^ 2) ∧
  (θA 3 * θB 2 * σ₁ + θA 1 * θB 3 * σ₂ =
    δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 + δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ +
      δ * θA 3 * θA 0 * θB 3 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2)

/-- Definitional unfolding lemma for `case2System`. -/
theorem case2System_def (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) :
    case2System δ σ₁ σ₂ θA θB ↔
      (θA 2 * θB 0 * σ₁ + θA 0 * θB 1 * σ₂ =
        δ * θA 2 * θA 0 * θB 2 * σ₁ ^ 2 + δ * θA 3 * θA 0 * θB 0 * σ₁ * σ₂ +
          δ * θA 0 * θA 1 * θB 2 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 0 * σ₂ ^ 2) ∧
      (θA 3 * θB 0 * σ₁ + θA 1 * θB 1 * σ₂ =
        δ * θA 2 * θA 0 * θB 3 * σ₁ ^ 2 + δ * θA 3 * θA 0 * θB 1 * σ₁ * σ₂ +
          δ * θA 0 * θA 1 * θB 3 * σ₁ * σ₂ + δ * θA 1 ^ 2 * θB 1 * σ₂ ^ 2) ∧
      (θA 2 * θB 2 * σ₁ + θA 0 * θB 3 * σ₂ =
        δ * θA 2 ^ 2 * θB 2 * σ₁ ^ 2 + δ * θA 3 * θA 2 * θB 0 * σ₁ * σ₂ +
          δ * θA 3 * θA 0 * θB 2 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 0 * σ₂ ^ 2) ∧
      (θA 3 * θB 2 * σ₁ + θA 1 * θB 3 * σ₂ =
        δ * θA 2 ^ 2 * θB 3 * σ₁ ^ 2 + δ * θA 3 * θA 2 * θB 1 * σ₁ * σ₂ +
          δ * θA 3 * θA 0 * θB 3 * σ₁ * σ₂ + δ * θA 1 * θA 3 * θB 1 * σ₂ ^ 2) := by
  rfl

private def fin2Equiv (ι : Type*) : (ι × ι) ≃ (Fin 2 → ι) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl

private theorem trigFourOp_comp_eq_kernel_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ↔
      ∀ᵐ pt : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Icc α₁ β₁))),
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) pt.1 *
          ((θA 2 * θB 0 * trigSigma1 α₁ β₁ ω + θA 0 * θB 1 * trigSigma2 α₁ β₁ ω) *
              Real.sin (ω * pt.1) * Real.cos (ω * pt.2) +
            (θA 3 * θB 0 * trigSigma1 α₁ β₁ ω + θA 1 * θB 1 * trigSigma2 α₁ β₁ ω) *
              Real.cos (ω * pt.1) * Real.cos (ω * pt.2) +
            (θA 2 * θB 2 * trigSigma1 α₁ β₁ ω + θA 0 * θB 3 * trigSigma2 α₁ β₁ ω) *
              Real.sin (ω * pt.1) * Real.sin (ω * pt.2) +
            (θA 3 * θB 2 * trigSigma1 α₁ β₁ ω + θA 1 * θB 3 * trigSigma2 α₁ β₁ ω) *
              Real.cos (ω * pt.1) * Real.sin (ω * pt.2)) =
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) pt.1 *
          ((δ * θA 2 * θA 0 * θB 2 * trigSigma1 α₁ β₁ ω ^ 2 +
              δ * θA 3 * θA 0 * θB 0 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 0 * θA 1 * θB 2 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 1 ^ 2 * θB 0 * trigSigma2 α₁ β₁ ω ^ 2) *
              Real.sin (ω * pt.1) * Real.cos (ω * pt.2) +
            (δ * θA 2 * θA 0 * θB 3 * trigSigma1 α₁ β₁ ω ^ 2 +
              δ * θA 3 * θA 0 * θB 1 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 0 * θA 1 * θB 3 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 1 ^ 2 * θB 1 * trigSigma2 α₁ β₁ ω ^ 2) *
              Real.cos (ω * pt.1) * Real.cos (ω * pt.2) +
            (δ * θA 2 ^ 2 * θB 2 * trigSigma1 α₁ β₁ ω ^ 2 +
              δ * θA 3 * θA 2 * θB 0 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 3 * θA 0 * θB 2 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 1 * θA 3 * θB 0 * trigSigma2 α₁ β₁ ω ^ 2) *
              Real.sin (ω * pt.1) * Real.sin (ω * pt.2) +
            (δ * θA 2 ^ 2 * θB 3 * trigSigma1 α₁ β₁ ω ^ 2 +
              δ * θA 3 * θA 2 * θB 1 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 3 * θA 0 * θB 3 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
              δ * θA 1 * θA 3 * θB 1 * trigSigma2 α₁ β₁ ω ^ 2) *
              Real.cos (ω * pt.1) * Real.sin (ω * pt.2)) := by
  rw [trigFourOp_def p q α β α₁ β₁ ω θA, trigFourOp_def p q α β α₁ β₁ ω θB]
  have hsq : sepIntOp (Set.Icc α₁ β₁) (trigLeftFun_memLp p α β ω θA)
        (trigRightFun_memLp q α₁ β₁ ω) ∘L
      sepIntOp (Set.Icc α₁ β₁) (trigLeftFun_memLp p α β ω θA)
        (trigRightFun_memLp q α₁ β₁ ω) =
      sepIntOp (Set.Icc α₁ β₁) (trigLeftFun_memLp p α β ω θA)
        (trigRightFun_memLp q α₁ β₁ ω) ^ (1 + 1) := by
    rw [pow_two]; rfl
  rw [hsq, corDiedroRelBothIntOPGenSeptedKernels_sameDomain (q := q) measurableSet_Icc
    (trigLeftFun_memLp p α β ω θA) (trigRightFun_memLp q α₁ β₁ ω)
    (trigLeftFun_memLp p α β ω θB) (trigRightFun_memLp q α₁ β₁ ω) δ 1]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun pt ↦ ?_)
  have h1 : ∀ (x : Fin 4 → ℝ) (i j : Fin 4),
      pairingQ volume (Set.Icc α₁ β₁) (trigLeftFun α β ω x i) (trigRightFun ω j) =
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω j) (trigLeftFun α β ω x i) :=
    fun x i j ↦ pairingQ_comm _ _ _ _
  have hrhs_re :
      (∑ k : Fin 4, ∑ idx : Fin 2 → Fin 4,
        δ * trigLeftFun α β ω θB k pt.1 *
          pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω k) (trigLeftFun α β ω θA (idx 0)) *
          iterGamma volume (Set.Icc α₁ β₁) (trigLeftFun α β ω θA) (trigRightFun ω) 1 idx *
          trigRightFun ω (idx (Fin.last 1)) pt.2) =
      ∑ k : Fin 4, ∑ i₀ : Fin 4, ∑ i₁ : Fin 4,
        δ * trigLeftFun α β ω θB k pt.1 *
          pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω k) (trigLeftFun α β ω θA i₀) *
          pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i₀) (trigLeftFun α β ω θA i₁) *
          trigRightFun ω i₁ pt.2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (fin2Equiv (Fin 4)) _ _ fun ⟨i₀, i₁⟩ ↦ ?_).symm
    change δ * trigLeftFun α β ω θB k pt.1 *
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω k) (trigLeftFun α β ω θA i₀) *
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω i₀) (trigLeftFun α β ω θA i₁) *
        trigRightFun ω i₁ pt.2 =
      δ * trigLeftFun α β ω θB k pt.1 *
        pairingQ volume (Set.Icc α₁ β₁) (trigRightFun ω k) (trigLeftFun α β ω θA i₀) *
        (1 * pairingQ volume (Set.Icc α₁ β₁) (trigLeftFun α β ω θA i₁) (trigRightFun ω i₀)) *
        trigRightFun ω i₁ pt.2
    rw [one_mul, h1 θA i₁ i₀]
  rw [hrhs_re]
  simp only [h1 θB, pairingQ_trigRight_trigLeft hα₁β₁ hα hβ ω hω, Fin.sum_univ_four,
    trigLeftFun_def, trigRightFun_def, show (0 : Fin 4).1 = 0 from rfl,
    show (1 : Fin 4).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl,
    show (3 : Fin 4).1 = 3 from rfl]
  norm_num only [↓reduceIte]
  constructor <;> intro h <;> linear_combination h

/-- Sufficiency of `case2System` for `A ∘L B = δ • (B ∘L (A ∘L A))` for all frequencies `ω : ℝ`. -/
theorem case2System_imp_comp_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} {θA θB : Fin 4 → ℝ}
    (hsyst : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA)) := by
  rw [trigFourOp_comp_eq_kernel_iff hα₁β₁ hα hβ ω hω]
  obtain ⟨h1, h2, h3, h4⟩ := hsyst
  exact Filter.Eventually.of_forall fun pt ↦ by rw [h1, h2, h3, h4]

/-- Sufficiency of `case2System` in `Polynomial.aeval` form for `F(z) = δ z^2`. -/
theorem case2System_imp_aeval_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ ≤ β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (ω : ℝ)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    {δ : ℝ} {θA θB : Fin 4 → ℝ}
    (hsyst : case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB) :
    trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      trigFourOp p q α β α₁ β₁ ω θB ∘L
        Polynomial.aeval (trigFourOp p q α β α₁ β₁ ω θA) (Polynomial.monomial 2 δ) := by
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ContinuousLinearMap.comp_smul, sq]
  exact case2System_imp_comp_eq hα₁β₁ hα hβ ω hω hsyst

/-- Exact equivalence `A ∘L B = δ • (B ∘L (A ∘L A)) ↔ case2System δ σ₁ σ₂ θA θB` when `ω ≠ 0`. -/
theorem trigFourOp_comp_eq_iff_case2System {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) {ω : ℝ} (hω0 : ω ≠ 0)
    (hω : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k))
    (δ : ℝ) (θA θB : Fin 4 → ℝ) :
    (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θB =
      δ • (trigFourOp p q α β α₁ β₁ ω θB ∘L
        (trigFourOp p q α β α₁ β₁ ω θA ∘L trigFourOp p q α β α₁ β₁ ω θA))) ↔
      case2System δ (trigSigma1 α₁ β₁ ω) (trigSigma2 α₁ β₁ ω) θA θB := by
  refine ⟨fun hcomp ↦ ?_, case2System_imp_comp_eq hα₁β₁.le hα hβ ω hω⟩
  rw [trigFourOp_comp_eq_kernel_iff hα₁β₁.le hα hβ ω hω] at hcomp
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      ∀ᵐ s ∂volume.restrict (Set.Icc α₁ β₁),
        ((θA 2 * θB 0 * trigSigma1 α₁ β₁ ω + θA 0 * θB 1 * trigSigma2 α₁ β₁ ω) -
          (δ * θA 2 * θA 0 * θB 2 * trigSigma1 α₁ β₁ ω ^ 2 +
            δ * θA 3 * θA 0 * θB 0 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 0 * θA 1 * θB 2 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 1 ^ 2 * θB 0 * trigSigma2 α₁ β₁ ω ^ 2)) *
          Real.sin (ω * t) * Real.cos (ω * s) +
        ((θA 3 * θB 0 * trigSigma1 α₁ β₁ ω + θA 1 * θB 1 * trigSigma2 α₁ β₁ ω) -
          (δ * θA 2 * θA 0 * θB 3 * trigSigma1 α₁ β₁ ω ^ 2 +
            δ * θA 3 * θA 0 * θB 1 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 0 * θA 1 * θB 3 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 1 ^ 2 * θB 1 * trigSigma2 α₁ β₁ ω ^ 2)) *
          Real.cos (ω * t) * Real.cos (ω * s) +
        ((θA 2 * θB 2 * trigSigma1 α₁ β₁ ω + θA 0 * θB 3 * trigSigma2 α₁ β₁ ω) -
          (δ * θA 2 ^ 2 * θB 2 * trigSigma1 α₁ β₁ ω ^ 2 +
            δ * θA 3 * θA 2 * θB 0 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 3 * θA 0 * θB 2 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 1 * θA 3 * θB 0 * trigSigma2 α₁ β₁ ω ^ 2)) *
          Real.sin (ω * t) * Real.sin (ω * s) +
        ((θA 3 * θB 2 * trigSigma1 α₁ β₁ ω + θA 1 * θB 3 * trigSigma2 α₁ β₁ ω) -
          (δ * θA 2 ^ 2 * θB 3 * trigSigma1 α₁ β₁ ω ^ 2 +
            δ * θA 3 * θA 2 * θB 1 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 3 * θA 0 * θB 3 * trigSigma1 α₁ β₁ ω * trigSigma2 α₁ β₁ ω +
            δ * θA 1 * θA 3 * θB 1 * trigSigma2 α₁ β₁ ω ^ 2)) *
          Real.cos (ω * t) * Real.sin (ω * s) = 0 := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hcomp),
      ae_restrict_mem measurableSet_Icc] with t ht htIcc
    have hind : (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
      Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ htIcc) _
    filter_upwards [ht] with s hs
    simp only [hind, one_mul] at hs; linear_combination hs
  obtain ⟨c1, c2, c3, c4⟩ := eq_zero_of_ae_prod_sin_cos_eq_zero_on_Icc hα₁β₁ hα₁β₁ hω0 hω0 hae
  exact ⟨sub_eq_zero.mp c1, sub_eq_zero.mp c2, sub_eq_zero.mp c3, sub_eq_zero.mp c4⟩

/-- Exact equivalence for `ω = 0`: `trigSigma1 = 0`, `trigSigma2 = β₁ - α₁`, and
`A ∘L B = δ • (B ∘L (A ∘L A)) ↔ θB 1 = 0 ∨ θA 1 = 0 ∨ δ * θA 1 * (β₁ - α₁) = 1`. -/
theorem trigFourOp_comp_eq_iff_omega_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ : ℝ} (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁)
    (hβ : β₁ ≤ β) (δ : ℝ) (θA θB : Fin 4 → ℝ) :
    trigSigma1 α₁ β₁ 0 = 0 ∧ trigSigma2 α₁ β₁ 0 = β₁ - α₁ ∧
      ((trigFourOp p q α β α₁ β₁ 0 θA ∘L trigFourOp p q α β α₁ β₁ 0 θB =
        δ • (trigFourOp p q α β α₁ β₁ 0 θB ∘L
          (trigFourOp p q α β α₁ β₁ 0 θA ∘L trigFourOp p q α β α₁ β₁ 0 θA))) ↔
        θB 1 = 0 ∨ θA 1 = 0 ∨ δ * θA 1 * (β₁ - α₁) = 1) := by
  have hσ₁ : trigSigma1 α₁ β₁ 0 = 0 := by simp [trigSigma1_def]
  have hσ₂ : trigSigma2 α₁ β₁ 0 = β₁ - α₁ := by simp [trigSigma2_def]
  have hω : (∃ k : ℤ, (0 : ℝ) / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, (0 : ℝ) / Real.pi * (β₁ + α₁) = k) := Or.inl ⟨0, by simp⟩
  refine ⟨hσ₁, hσ₂, ?_⟩
  rw [trigFourOp_comp_eq_kernel_iff hα₁β₁.le hα hβ 0 hω, hσ₁, hσ₂]
  simp only [zero_mul, mul_zero, zero_pow two_ne_zero, add_zero, zero_add, Real.sin_zero,
    Real.cos_zero, mul_one]
  constructor
  · intro hcomp
    have : NeZero ((volume : Measure ℝ).restrict (Set.Icc α₁ β₁)) :=
      ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
          exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα₁β₁)).ne'⟩
    obtain ⟨t, ht, htIcc⟩ := ((ae_restrict_of_ae (s := Set.Icc α₁ β₁)
      (Measure.ae_ae_of_ae_prod hcomp)).and
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc)).exists
    obtain ⟨s, hs⟩ := ht.exists
    rw [Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ htIcc), one_mul, one_mul] at hs
    have hfac : θB 1 * θA 1 * (β₁ - α₁) * (1 - δ * θA 1 * (β₁ - α₁)) = 0 := by
      linear_combination hs
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact False.elim ((sub_pos.mpr hα₁β₁).ne' h3)
    · exact Or.inr (Or.inr (by linarith))
  · intro hdisj
    refine Filter.Eventually.of_forall fun pt ↦ ?_
    rcases hdisj with hB1 | hA1 | hδ
    · simp [hB1]
    · simp [hA1]
    · have h1 : θA 1 * θB 1 * (β₁ - α₁) = δ * θA 1 ^ 2 * θB 1 * (β₁ - α₁) ^ 2 := by
        calc θA 1 * θB 1 * (β₁ - α₁)
            = (δ * θA 1 * (β₁ - α₁)) * (θA 1 * θB 1 * (β₁ - α₁)) := by rw [hδ, one_mul]
          _ = δ * θA 1 ^ 2 * θB 1 * (β₁ - α₁) ^ 2 := by ring
      rw [h1]

end Case2System

/-! ### Section 2: Case 2A Matrix `V`, `det(V)` Formula, and Errata Counterexamples -/

section Case2MatrixAndErrata

/-- The $4 \times 4$ linear system matrix `V` in `(θB 0, θB 1, θB 2, θB 3)` for fixed `θA` in
the equal-frequency system `case2System`, with 0-based `Fin 4` indexing. -/
def case2Matrix (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![θA 2 * σ₁ - δ * θA 3 * θA 0 * σ₁ * σ₂ - δ * θA 1 ^ 2 * σ₂ ^ 2,
      θA 0 * σ₂,
      -(δ * θA 2 * θA 0 * σ₁ ^ 2 + δ * θA 0 * θA 1 * σ₁ * σ₂),
      0],
    ![θA 3 * σ₁,
      θA 1 * σ₂ - δ * θA 3 * θA 0 * σ₁ * σ₂ - δ * θA 1 ^ 2 * σ₂ ^ 2,
      0,
      -(δ * θA 2 * θA 0 * σ₁ ^ 2 + δ * θA 0 * θA 1 * σ₁ * σ₂)],
    ![-δ * θA 1 * θA 3 * σ₂ ^ 2 - δ * θA 3 * θA 2 * σ₁ * σ₂,
      0,
      θA 2 * σ₁ - δ * θA 2 ^ 2 * σ₁ ^ 2 - δ * θA 3 * θA 0 * σ₁ * σ₂,
      θA 0 * σ₂],
    ![0,
      -δ * θA 3 * θA 2 * σ₁ * σ₂ - δ * θA 1 * θA 3 * σ₂ ^ 2,
      θA 3 * σ₁,
      θA 1 * σ₂ - δ * θA 2 ^ 2 * σ₁ ^ 2 - δ * θA 3 * θA 0 * σ₁ * σ₂]]

/-- Definitional unfolding lemma for `case2Matrix`. -/
theorem case2Matrix_def (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) :
    case2Matrix δ σ₁ σ₂ θA =
      ![![θA 2 * σ₁ - δ * θA 3 * θA 0 * σ₁ * σ₂ - δ * θA 1 ^ 2 * σ₂ ^ 2,
          θA 0 * σ₂,
          -(δ * θA 2 * θA 0 * σ₁ ^ 2 + δ * θA 0 * θA 1 * σ₁ * σ₂),
          0],
        ![θA 3 * σ₁,
          θA 1 * σ₂ - δ * θA 3 * θA 0 * σ₁ * σ₂ - δ * θA 1 ^ 2 * σ₂ ^ 2,
          0,
          -(δ * θA 2 * θA 0 * σ₁ ^ 2 + δ * θA 0 * θA 1 * σ₁ * σ₂)],
        ![-δ * θA 1 * θA 3 * σ₂ ^ 2 - δ * θA 3 * θA 2 * σ₁ * σ₂,
          0,
          θA 2 * σ₁ - δ * θA 2 ^ 2 * σ₁ ^ 2 - δ * θA 3 * θA 0 * σ₁ * σ₂,
          θA 0 * σ₂],
        ![0,
          -δ * θA 3 * θA 2 * σ₁ * σ₂ - δ * θA 1 * θA 3 * σ₂ ^ 2,
          θA 3 * σ₁,
          θA 1 * σ₂ - δ * θA 2 ^ 2 * σ₁ ^ 2 - δ * θA 3 * θA 0 * σ₁ * σ₂]] := by
  rfl

private theorem vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private theorem vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private theorem vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private theorem vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- Equivalence `case2System δ σ₁ σ₂ θA θB ↔ (case2Matrix δ σ₁ σ₂ θA).mulVec θB = 0`. -/
theorem case2System_iff_mulVec_eq_zero (δ σ₁ σ₂ : ℝ) (θA θB : Fin 4 → ℝ) :
    case2System δ σ₁ σ₂ θA θB ↔ (case2Matrix δ σ₁ σ₂ θA).mulVec θB = 0 := by
  rw [case2System_def, case2Matrix_def, funext_iff]
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hfin4]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4⟩

/-- Existence of a nonzero solution `θB` to `case2System` is equivalent to `det(V) = 0`. -/
theorem exists_nonzero_case2System_iff_det_eq_zero (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) :
    (∃ θB : Fin 4 → ℝ, θB ≠ 0 ∧ case2System δ σ₁ σ₂ θA θB) ↔
      (case2Matrix δ σ₁ σ₂ θA).det = 0 := by
  simp_rw [case2System_iff_mulVec_eq_zero]
  exact Matrix.exists_mulVec_eq_zero_iff (M := case2Matrix δ σ₁ σ₂ θA)

private theorem det_fin4_expand (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  simp only [hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  norm_num
  ring

/-- Exact general determinant formula for `case2Matrix δ σ₁ σ₂ θA` as the Sylvester resultant
`(Δ * (1 - δ * T + δ^2 * Δ)) * (Δ - δ * T * (T^2 - 3 * Δ) + δ^2 * Δ^2)` where
`T = θA 2 * σ₁ + θA 1 * σ₂` and `Δ = (θA 2 * θA 1 - θA 0 * θA 3) * σ₁ * σ₂`. -/
theorem case2Matrix_det_eq (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) :
    (case2Matrix δ σ₁ σ₂ θA).det =
      let T := θA 2 * σ₁ + θA 1 * σ₂
      let Δ := (θA 2 * θA 1 - θA 0 * θA 3) * σ₁ * σ₂
      (Δ * (1 - δ * T + δ ^ 2 * Δ)) * (Δ - δ * T * (T ^ 2 - 3 * Δ) + δ ^ 2 * Δ ^ 2) := by
  rw [det_fin4_expand, case2Matrix_def]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
  ring

/-- Exact factorization of `(case2Matrix δ σ₁ σ₂ θA).det` when `θA 3 = 0` (`θ_{A,4} = 0`). -/
theorem case2Matrix_det_theta4_zero (δ σ₁ σ₂ : ℝ) {θA : Fin 4 → ℝ} (h4 : θA 3 = 0) :
    (case2Matrix δ σ₁ σ₂ θA).det =
      (θA 2 * σ₁ - δ * θA 1 ^ 2 * σ₂ ^ 2) *
      (θA 1 * σ₂ - δ * θA 1 ^ 2 * σ₂ ^ 2) *
      (θA 2 * σ₁ - δ * θA 2 ^ 2 * σ₁ ^ 2) *
      (θA 1 * σ₂ - δ * θA 2 ^ 2 * σ₁ ^ 2) := by
  rw [case2Matrix_det_eq]; dsimp only; rw [h4]; ring

private def case2PrintedDetDeg4 (σ₁ σ₂ a1 a2 a3 a4 : ℝ) : ℝ :=
  a1^4 * a4^4 * σ₁^3 * σ₂^3 + a1^3 * a2^2 * a4^3 * σ₁^2 * σ₂^4 -
  2 * a1^3 * a2 * a3 * a4^3 * σ₁^3 * σ₂^3 - a1^3 * a2 * a4^4 * σ₁^2 * σ₂^4 +
  a1^3 * a2^2 * a4^3 * σ₁^4 * σ₂^2 + a1^3 * a3 * a4^4 * σ₁^3 * σ₂^3 -
  2 * a1^2 * a2^3 * a3 * a4^2 * σ₁^2 * σ₂^4 + 2 * a1^2 * a2^2 * a3^2 * a4^2 * σ₁^3 * σ₂^3 +
  2 * a1^2 * a2^2 * a3 * a4^3 * σ₁^2 * σ₂^4 - 2 * a1^2 * a2 * a3^3 * a4^2 * σ₁^4 * σ₂^2 +
  a1^2 * a2 * a3^2 * a4^3 * σ₁^3 * σ₂^3 - a1^2 * a3^3 * a4^3 * σ₁^4 * σ₂^2 +
  a1^2 * a2^4 * a3^2 * a4 * σ₁^2 * σ₂^4 - 2 * a1 * a2^3 * a3^3 * a4 * σ₁^3 * σ₂^3 -
  a1 * a2^3 * a3^2 * a4^2 * σ₁^3 * σ₂^3 + a1 * a2^2 * a3^4 * a4 * σ₁^4 * σ₂^2 +
  a1 * a2^2 * a3^3 * a4^2 * σ₁^3 * σ₂^3 + 2 * a1 * a2 * a3^4 * a4^2 * σ₁^4 * σ₂^2 +
  a2^4 * a3^4 * σ₁^3 * σ₂^3 - a2^3 * a3^4 * a4 * σ₁^3 * σ₂^3 -
  a2^2 * a3^5 * a4 * σ₁^4 * σ₂^2

private def case2PrintedDetDeg3 (σ₁ σ₂ a1 a2 a3 a4 : ℝ) : ℝ :=
  -a1^3 * a2 * a4^3 * σ₁^2 * σ₂^3 - 2 * a1^3 * a3 * a4^3 * σ₁^3 * σ₂^2 -
  a1^3 * a4^4 * σ₁^2 * σ₂^3 - a1^2 * a2^2 * a3 * a4^2 * σ₁^2 * σ₂^3 -
  a1^2 * a2^2 * a4^3 * σ₁ * σ₂^4 - a1^2 * a2 * a3^2 * a4^2 * σ₁^3 * σ₂^2 +
  4 * a1^2 * a2 * a3 * a4^3 * σ₁^2 * σ₂^3 - 3 * a1^2 * a3^3 * a4^2 * σ₁^4 * σ₂ +
  2 * a1^2 * a3^2 * a4^3 * σ₁^3 * σ₂^2 - a1 * a2^4 * a3 * a4^2 * σ₁ * σ₂^4 -
  a1 * a2^3 * a3^2 * a4 * σ₁^2 * σ₂^3 + 3 * a1 * a2^3 * a3 * a4^2 * σ₁ * σ₂^4 -
  2 * a1 * a2 * a3^3 * a4 * σ₁^3 * σ₂^2 + 3 * a1 * a2 * a3^3 * a4^2 * σ₁^3 * σ₂^2 -
  a1 * a3^5 * a4 * σ₁^5 + 3 * a1 * a3^4 * a4^2 * σ₁^4 * σ₂ -
  a2^4 * a3^3 * σ₁^2 * σ₂^3 - a1^4 * a3^2 * a4 * σ₁ * σ₂^4 -
  a2^3 * a3^4 * σ₁^3 * σ₂^2 + a2^3 * a3^3 * a4 * σ₁^2 * σ₂^3 -
  a2^2 * a3^5 * σ₁^4 * σ₂ + a2^2 * a3^4 * a4 * σ₁^3 * σ₂^2 +
  a2 * a3^5 * a4 * σ₁^4 * σ₂ + a3^6 * a4 * σ₁^5

private def case2PrintedDetDeg2 (σ₁ σ₂ a1 a2 a3 a4 : ℝ) : ℝ :=
  -2 * a1^3 * a4^3 * σ₁^2 * σ₂^2 - 3 * a1^2 * a2^2 * a4^2 * σ₁ * σ₂^3 -
  2 * a1^2 * a3^2 * a4^2 * σ₁^3 * σ₂ + a1^2 * a3 * a4^3 * σ₁^2 * σ₂^2 -
  a1 * a2^4 * a4 * σ₂^4 + a1 * a2^3 * a3 * a4 * σ₁ * σ₂^3 +
  a1 * a2^2 * a3^2 * a4 * σ₁^2 * σ₂^2 + a1 * a2^2 * a3 * a4^2 * σ₁ * σ₂^3 +
  3 * a1 * a2 * a3^3 * a4 * σ₁^3 * σ₂ - 2 * a1 * a2 * a3^3 * a4 * σ₁^3 * σ₂ -
  a1 * a3^3 * a4^2 * σ₁^3 * σ₂ + a2^4 * a3 * a4 * σ₂^4 +
  a2^3 * a3^3 * σ₁^2 * σ₂^2 + a2^3 * a3^2 * a4 * σ₁ * σ₂^3 +
  a2^2 * a3^4 * σ₁^3 * σ₂ + a2^2 * a3^3 * a4 * σ₁^2 * σ₂^2 +
  a2 * a3^5 * σ₁^4 - a2 * a3^4 * a4 * σ₁^3 * σ₂ - a3^5 * a4 * σ₁^4

private def case2PrintedDetDeg1 (σ₁ σ₂ a1 a2 a3 a4 : ℝ) : ℝ :=
  a1^2 * a2 * a4^2 * σ₁ * σ₂^2 + 2 * a1^2 * a3 * a4^2 * σ₁^2 * σ₂ +
  a1^2 * a4^3 * σ₁ * σ₂^2 + a1 * a2^3 * a4 * σ₂^3 +
  a1 * a2^2 * a3 * a4 * σ₁ * σ₂^2 - a1 * a2 * a3^2 * a4 * σ₁^2 * σ₂ -
  2 * a1 * a2 * a3 * a4^2 * σ₁ * σ₂^2 + a1 * a3^3 * a4 * σ₂^3 -
  a2^3 * a3 * a4 * σ₂^3 - a2^2 * a3^2 * a4 * σ₁ * σ₂^2 -
  a2 * a3^4 * σ₁^3 - a2 * a3^3 * a4 * σ₁^2 * σ₂

private def case2PrintedDetDeg0 (σ₁ σ₂ a1 a2 a3 a4 : ℝ) : ℝ :=
  a1^2 * a4^2 * σ₁ * σ₂ - a1 * a2 * a3 * a4 * σ₁ * σ₂ -
  a1 * a3 * a4^2 * σ₁ * σ₂ + a2 * a3^2 * a4 * σ₁ * σ₂

/-- The general polynomial determinant expression printed in the source for `case2Matrix`,
grouped by powers of `δ`. -/
def case2PrintedDet (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) : ℝ :=
  let a1 := θA 0; let a2 := θA 1; let a3 := θA 2; let a4 := θA 3
  σ₁ * σ₂ * (
    δ^4 * case2PrintedDetDeg4 σ₁ σ₂ a1 a2 a3 a4 +
    δ^3 * case2PrintedDetDeg3 σ₁ σ₂ a1 a2 a3 a4 +
    δ^2 * case2PrintedDetDeg2 σ₁ σ₂ a1 a2 a3 a4 +
    δ * case2PrintedDetDeg1 σ₁ σ₂ a1 a2 a3 a4 +
    case2PrintedDetDeg0 σ₁ σ₂ a1 a2 a3 a4)

/-- Definitional evaluation of `case2PrintedDet` at `δ = 0`. -/
theorem case2PrintedDet_zero (σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) :
    case2PrintedDet 0 σ₁ σ₂ θA =
      σ₁ * σ₂ * (θA 0 ^ 2 * θA 3 ^ 2 * σ₁ * σ₂ -
        θA 0 * θA 1 * θA 2 * θA 3 * σ₁ * σ₂ -
        θA 0 * θA 2 * θA 3 ^ 2 * σ₁ * σ₂ +
        θA 1 * θA 2 ^ 2 * θA 3 * σ₁ * σ₂) := by
  dsimp only [case2PrintedDet, case2PrintedDetDeg0]
  ring

/-- Printed `case2PrintedDet` vanishes whenever `δ = 0` and `θA 3 = 0`. -/
theorem case2PrintedDet_eq_zero_of_delta_zero_theta4_zero (σ₁ σ₂ : ℝ) {θA : Fin 4 → ℝ}
    (h4 : θA 3 = 0) :
    case2PrintedDet 0 σ₁ σ₂ θA = 0 := by
  rw [case2PrintedDet_zero, h4]; ring

/-- Algebraic counterexample refuting the printed `det(V)` formula at `δ = 0` and
`θA = ![1, 1, 1, 0]`. -/
theorem case2Matrix_det_erratum1_algebraic :
    let θA : Fin 4 → ℝ := ![1, 1, 1, 0]
    case2PrintedDet 0 1 1 θA = 0 ∧ (case2Matrix 0 1 1 θA).det = 1 ∧
      (case2Matrix 0 1 1 θA).det ≠ case2PrintedDet 0 1 1 θA := by
  have h4 : (![1, 1, 1, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  have hdet : (case2Matrix 0 1 1 ![1, 1, 1, 0]).det = 1 := by
    rw [case2Matrix_det_theta4_zero 0 1 1 h4]
    have h1 : (![1, 1, 1, 0] : Fin 4 → ℝ) 1 = 1 := rfl
    have h2 : (![1, 1, 1, 0] : Fin 4 → ℝ) 2 = 1 := rfl
    rw [h1, h2]; norm_num
  have hp := case2PrintedDet_eq_zero_of_delta_zero_theta4_zero 1 1 h4
  exact ⟨hp, hdet, by rw [hp, hdet]; norm_num⟩

/-- The determinant formula printed in the source for the special case `θA 3 = 0`. -/
def case2PrintedDetTheta4Zero (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) : ℝ :=
  δ * θA 2 ^ 3 * θA 1 * σ₁ ^ 3 * σ₂ *
    (θA 1 ^ 2 * δ * σ₂ ^ 2 - θA 2 * σ₁) * (δ * θA 1 * σ₂ - 1) * (δ * θA 2 * σ₁ - 1)

/-- Definitional unfolding lemma for `case2PrintedDetTheta4Zero`. -/
theorem case2PrintedDetTheta4Zero_def (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) :
    case2PrintedDetTheta4Zero δ σ₁ σ₂ θA =
      δ * θA 2 ^ 3 * θA 1 * σ₁ ^ 3 * σ₂ *
        (θA 1 ^ 2 * δ * σ₂ ^ 2 - θA 2 * σ₁) * (δ * θA 1 * σ₂ - 1) * (δ * θA 2 * σ₁ - 1) := by
  rfl

/-- Setting `θA 3 = 0` in `case2PrintedDet` reproduces `case2PrintedDetTheta4Zero`. -/
theorem case2PrintedDet_theta4_zero_eq (δ σ₁ σ₂ : ℝ) {θA : Fin 4 → ℝ} (h4 : θA 3 = 0) :
    case2PrintedDet δ σ₁ σ₂ θA = case2PrintedDetTheta4Zero δ σ₁ σ₂ θA := by
  dsimp only [case2PrintedDet, case2PrintedDetDeg4, case2PrintedDetDeg3, case2PrintedDetDeg2,
    case2PrintedDetDeg1, case2PrintedDetDeg0, case2PrintedDetTheta4Zero]
  rw [h4]; ring

/-- The 8-branch disjunction printed in the source for `det(V) = 0` when `θA 3 = 0`. -/
def case2PrintedEightConditions (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) : Prop :=
  (σ₂ ≠ 0 ∧ σ₁ = 0) ∨ (σ₂ = 0) ∨ (σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ = 0) ∨
  (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ ≠ 0 ∧ θA 1 = 0) ∨
  (θA 1 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 0) ∨
  (δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 1 / (δ * σ₁)) ∨
  (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 1 = 1 / (δ * σ₂)) ∨
  (θA 1 ≠ 0 ∧ θA 1 ^ 2 ≠ 1 / (δ ^ 2 * σ₂ ^ 2) ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧
    θA 2 = δ * θA 1 ^ 2 * σ₂ ^ 2 / σ₁)

/-- Definitional unfolding lemma for `case2PrintedEightConditions`. -/
theorem case2PrintedEightConditions_def (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) :
    case2PrintedEightConditions δ σ₁ σ₂ θA ↔
      (σ₂ ≠ 0 ∧ σ₁ = 0) ∨ (σ₂ = 0) ∨ (σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ = 0) ∨
      (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ ≠ 0 ∧ θA 1 = 0) ∨
      (θA 1 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 0) ∨
      (δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 1 / (δ * σ₁)) ∨
      (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 1 = 1 / (δ * σ₂)) ∨
      (θA 1 ≠ 0 ∧ θA 1 ^ 2 ≠ 1 / (δ ^ 2 * σ₂ ^ 2) ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧
        θA 2 = δ * θA 1 ^ 2 * σ₂ ^ 2 / σ₁) := by
  rfl

/-- The repaired 9-branch characterization of `det(V) = 0` when `θA 3 = 0`: the `δ = 0` branch
requires `θA 1 = 0 ∨ θA 2 = 0` and the 9th branch `θA 1 * σ₂ = δ * θA 2 ^ 2 * σ₁ ^ 2` is added. -/
def case2RepairedNineConditions (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) : Prop :=
  (σ₂ ≠ 0 ∧ σ₁ = 0) ∨ (σ₂ = 0) ∨
  (σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ = 0 ∧ (θA 1 = 0 ∨ θA 2 = 0)) ∨
  (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ ≠ 0 ∧ θA 1 = 0) ∨
  (θA 1 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 0) ∨
  (δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 1 / (δ * σ₁)) ∨
  (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 1 = 1 / (δ * σ₂)) ∨
  (θA 1 ≠ 0 ∧ θA 1 ^ 2 ≠ 1 / (δ ^ 2 * σ₂ ^ 2) ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧
    θA 2 = δ * θA 1 ^ 2 * σ₂ ^ 2 / σ₁) ∨
  (σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ ≠ 0 ∧ θA 1 * σ₂ = δ * θA 2 ^ 2 * σ₁ ^ 2)

/-- Definitional unfolding lemma for `case2RepairedNineConditions`. -/
theorem case2RepairedNineConditions_def (δ σ₁ σ₂ : ℝ) (θA : Fin 4 → ℝ) :
    case2RepairedNineConditions δ σ₁ σ₂ θA ↔
      (σ₂ ≠ 0 ∧ σ₁ = 0) ∨ (σ₂ = 0) ∨
      (σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ = 0 ∧ (θA 1 = 0 ∨ θA 2 = 0)) ∨
      (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ ≠ 0 ∧ θA 1 = 0) ∨
      (θA 1 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 0) ∨
      (δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 2 = 1 / (δ * σ₁)) ∨
      (θA 2 ≠ 1 / (δ * σ₁) ∧ θA 2 ≠ 0 ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ θA 1 = 1 / (δ * σ₂)) ∨
      (θA 1 ≠ 0 ∧ θA 1 ^ 2 ≠ 1 / (δ ^ 2 * σ₂ ^ 2) ∧ δ ≠ 0 ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧
        θA 2 = δ * θA 1 ^ 2 * σ₂ ^ 2 / σ₁) ∨
      (σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ δ ≠ 0 ∧ θA 1 * σ₂ = δ * θA 2 ^ 2 * σ₁ ^ 2) := by
  rfl

/-- Repaired characterization of `det(V) = 0` when `θA 3 = 0`. -/
theorem case2Matrix_det_theta4_zero_iff_repaired (δ σ₁ σ₂ : ℝ) {θA : Fin 4 → ℝ}
    (h4 : θA 3 = 0) :
    (case2Matrix δ σ₁ σ₂ θA).det = 0 ↔ case2RepairedNineConditions δ σ₁ σ₂ θA := by
  rw [case2Matrix_det_theta4_zero δ σ₁ σ₂ h4, case2RepairedNineConditions_def]
  simp only [mul_eq_zero]
  constructor
  · intro hdet
    by_cases hσ₂ : σ₂ = 0; · exact Or.inr (Or.inl hσ₂)
    by_cases hσ₁ : σ₁ = 0; · exact Or.inl ⟨hσ₂, hσ₁⟩
    by_cases hδ : δ = 0
    · rcases hdet with ((h1 | h2) | h3) | h4
      · exact Or.inr (Or.inr (Or.inl ⟨hσ₁, hσ₂, hδ, Or.inr
          ((mul_eq_zero.mp (by rw [hδ] at h1; linarith : θA 2 * σ₁ = 0)).resolve_right hσ₁)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hσ₁, hσ₂, hδ, Or.inl
          ((mul_eq_zero.mp (by rw [hδ] at h2; linarith : θA 1 * σ₂ = 0)).resolve_right hσ₂)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hσ₁, hσ₂, hδ, Or.inr
          ((mul_eq_zero.mp (by rw [hδ] at h3; linarith : θA 2 * σ₁ = 0)).resolve_right hσ₁)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hσ₁, hσ₂, hδ, Or.inl
          ((mul_eq_zero.mp (by rw [hδ] at h4; linarith : θA 1 * σ₂ = 0)).resolve_right hσ₂)⟩))
    · rcases hdet with ((h1 | h2) | h3) | h4
      · by_cases ha1 : θA 1 = 0
        · have ha2 : θA 2 = 0 := by
            rw [ha1] at h1
            exact (mul_eq_zero.mp (by linear_combination h1 : θA 2 * σ₁ = 0)).resolve_right hσ₁
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hσ₁, hσ₂, hδ, by simp [ha1, ha2]⟩)))))))
        · by_cases ha1sq : θA 1 ^ 2 = 1 / (δ ^ 2 * σ₂ ^ 2)
          · have ha2 : θA 2 = 1 / (δ * σ₁) := by
              have hsq : (δ * θA 1 * σ₂) ^ 2 = 1 := by
                calc (δ * θA 1 * σ₂) ^ 2 = δ ^ 2 * σ₂ ^ 2 * θA 1 ^ 2 := by ring
                  _ = δ ^ 2 * σ₂ ^ 2 * (1 / (δ ^ 2 * σ₂ ^ 2)) := by rw [ha1sq]
                  _ = 1 := mul_one_div_cancel (by positivity)
              have h2s : θA 2 * σ₁ = 1 / δ := by
                have : δ * θA 1 ^ 2 * σ₂ ^ 2 = (δ * θA 1 * σ₂) ^ 2 / δ := by field_simp
                rw [this, hsq] at h1; linarith
              refine eq_div_of_mul_eq (mul_ne_zero hδ hσ₁) ?_
              calc θA 2 * (δ * σ₁) = (θA 2 * σ₁) * δ := by ring
                _ = 1 / δ * δ := by rw [h2s]
                _ = 1 := one_div_mul_cancel hδ
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hδ, hσ₁, hσ₂, ha2⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨ha1, ha1sq, hδ, hσ₁, hσ₂, eq_div_of_mul_eq hσ₁ (by linarith)⟩)))))))
      · by_cases ha1 : θA 1 = 0
        · by_cases ha2 : θA 2 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hσ₁, hσ₂, hδ, by simp [ha1, ha2]⟩)))))))
          · by_cases ha2' : θA 2 = 1 / (δ * σ₁)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hδ, hσ₁, hσ₂, ha2'⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2', ha2, hσ₁, hσ₂, hδ, ha1⟩)))
        · have ha1_val : θA 1 = 1 / (δ * σ₂) := by
            have hf : θA 1 * σ₂ * (1 - δ * θA 1 * σ₂) = 0 := by linear_combination h2
            rcases mul_eq_zero.mp hf with h0 | h1
            · exact False.elim (ha1 ((mul_eq_zero.mp h0).resolve_right hσ₂))
            · exact eq_div_of_mul_eq (mul_ne_zero hδ hσ₂) (by linarith)
          by_cases ha2 : θA 2 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, hδ, hσ₁, hσ₂, ha2⟩))))
          · by_cases ha2' : θA 2 = 1 / (δ * σ₁)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hδ, hσ₁, hσ₂, ha2'⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ha2', ha2, hδ, hσ₁, hσ₂, ha1_val⟩))))))
      · by_cases ha2 : θA 2 = 0
        · by_cases ha1 : θA 1 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hσ₁, hσ₂, hδ, by simp [ha1, ha2]⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, hδ, hσ₁, hσ₂, ha2⟩))))
        · have ha2_val : θA 2 = 1 / (δ * σ₁) := by
            have hf : θA 2 * σ₁ * (1 - δ * θA 2 * σ₁) = 0 := by linear_combination h3
            rcases mul_eq_zero.mp hf with h0 | h1
            · exact False.elim (ha2 ((mul_eq_zero.mp h0).resolve_right hσ₁))
            · exact eq_div_of_mul_eq (mul_ne_zero hδ hσ₁) (by linarith)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hδ, hσ₁, hσ₂, ha2_val⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hσ₁, hσ₂, hδ, sub_eq_zero.mp h4⟩)))))))
  · rintro (⟨_, hσ₁⟩ | hσ₂ | ⟨_, _, hδ, ha1 | ha2⟩ |
      ⟨_, _, _, _, _, ha1⟩ | ⟨_, _, _, _, ha2⟩ | ⟨hδ, hσ₁, _, ha2⟩ |
      ⟨_, _, hδ, _, hσ₂, ha1⟩ | ⟨_, _, _, hσ₁, _, ha2⟩ | ⟨_, _, _, h9⟩)
    · left; right; simp [hσ₁]
    · left; left; right; simp [hσ₂]
    · left; left; right; simp [hδ, ha1]
    · left; left; left; simp [hδ, ha2]
    · left; left; right; simp [ha1]
    · left; right; simp [ha2]
    · left; right; rw [ha2]; field_simp [hδ, hσ₁]; ring
    · left; left; right; rw [ha1]; field_simp [hδ, hσ₂]; ring
    · left; left; left; rw [ha2]; field_simp [hσ₁]; ring
    · right; linarith

private theorem sigma_pi_quarter_values :
    let α₁ := (-1 : ℝ); let β₁ := (1 : ℝ); let ω := Real.pi / 4
    trigSigma1 α₁ β₁ ω = 1 - 2 / Real.pi ∧
    trigSigma2 α₁ β₁ ω = 1 + 2 / Real.pi ∧
    ((∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k)) ∧
    0 < trigSigma1 α₁ β₁ ω ∧ 0 < trigSigma2 α₁ β₁ ω ∧ trigSigma1 α₁ β₁ ω < 1 := by
  have hω : Real.pi / 4 ≠ 0 := by positivity
  have h1 : trigSigma1 (-1) 1 (Real.pi / 4) = 1 - 2 / Real.pi := by
    rw [trigSigma1_def]
    simp only [hω, ↓reduceIte]
    rw [show (Real.pi / 4) * (-1 + 1) = 0 by ring,
      show (Real.pi / 4) * (1 - -1) = Real.pi / 2 by ring, Real.cos_zero, Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]; ring
  have h2 : trigSigma2 (-1) 1 (Real.pi / 4) = 1 + 2 / Real.pi := by
    rw [trigSigma2_def]
    simp only [hω, ↓reduceIte]
    rw [show (Real.pi / 4) * (-1 + 1) = 0 by ring,
      show (Real.pi / 4) * (1 - -1) = Real.pi / 2 by ring, Real.cos_zero, Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨h1, h2, Or.inr ⟨0, by simp⟩, trigSigma1_pos (by norm_num) hω,
    trigSigma2_pos (by norm_num) _, by rw [h1]; linarith [show 0 < 2 / Real.pi by positivity]⟩

private theorem trigFourOp_ne_zero_of_theta_ne_zero {α β α₁ β₁ ω : ℝ}
    (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hω0 : ω ≠ 0)
    {θ : Fin 4 → ℝ} (hθ : θ ≠ 0) :
    trigFourOp 2 2 α β α₁ β₁ ω θ ≠ 0 := by
  intro hzero
  have hcos_c : Continuous (fun s : ℝ ↦ Real.cos (ω * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin_c : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcos : MemLp (fun s ↦ Real.cos (ω * s)) 2 (volume.restrict (Set.Icc α₁ β₁)) :=
    memLp_of_continuousOn_Icc hcos_c.continuousOn 2
  have hsin : MemLp (fun s ↦ Real.sin (ω * s)) 2 (volume.restrict (Set.Icc α₁ β₁)) :=
    memLp_of_continuousOn_Icc hsin_c.continuousOn 2
  let Φ : Lp ℝ 2 volume → Fin 2 → ℝ := fun x m ↦
    if m = 0 then pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.cos (ω * s)) x
    else pairingQ volume (Set.Icc α₁ β₁) (fun s ↦ Real.sin (ω * s)) x
  let F₁ : ℝ → (Fin 2 → ℝ) → ℝ := fun t v ↦
    (trigLeftFun α β ω θ 0 t + trigLeftFun α β ω θ 1 t) * v 0 +
    (trigLeftFun α β ω θ 2 t + trigLeftFun α β ω θ 3 t) * v 1
  have hF₁_eq : ∀ (t : ℝ) (x : Lp ℝ 2 volume), pairingQ volume (Set.Icc α₁ β₁)
      (fun s ↦ ∑ i : Fin 4, trigLeftFun α β ω θ i t * trigRightFun ω i s) x = F₁ t (Φ x) := by
    intro t x
    have hfn : (fun s ↦ (∑ i : Fin 4, trigLeftFun α β ω θ i t * trigRightFun ω i s) * x s) =
        fun s ↦ (trigLeftFun α β ω θ 0 t + trigLeftFun α β ω θ 1 t) * (Real.cos (ω * s) * x s) +
          (trigLeftFun α β ω θ 2 t + trigLeftFun α β ω θ 3 t) * (Real.sin (ω * s) * x s) := by
      ext s
      simp only [Fin.sum_univ_four, trigRightFun_def, show (0 : Fin 4).1 = 0 from rfl,
        show (1 : Fin 4).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl,
        show (3 : Fin 4).1 = 3 from rfl]
      norm_num only [↓reduceIte]; ring
    rw [pairingQ_def, hfn, integral_add
      ((pairingQ_integrableOn_lp volume (Set.Icc α₁ β₁) hcos x).const_mul _)
      ((pairingQ_integrableOn_lp volume (Set.Icc α₁ β₁) hsin x).const_mul _),
      integral_const_mul, integral_const_mul, ← pairingQ_def, ← pairingQ_def]
    simp [F₁, Φ]
  have hae_F : ∀ᵐ t ∂(volume : Measure ℝ), ∀ x : Lp ℝ 2 volume, F₁ t (Φ x) = 0 :=
    ae_forall_of_forall_ae_of_fin_coords
      (fun t ↦ by dsimp only [F₁]; fun_prop)
      (fun _ ↦ continuous_const) fun x ↦ by
        have hx0 : ((trigFourOp 2 2 α β α₁ β₁ ω θ x : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] 0 := by
          rw [hzero, zero_apply]; exact Lp.coeFn_zero ℝ 2 volume
        rw [trigFourOp_def] at hx0
        filter_upwards [coeFn_sepIntOp (Set.Icc α₁ β₁)
          (trigLeftFun_memLp 2 α β ω θ) (trigRightFun_memLp 2 α₁ β₁ ω) x, hx0] with t h1 h2
        rw [← hF₁_eq t x, pairingQ_def, ← h1, h2, Pi.zero_apply]
  have hae_prod : ∀ᵐ t ∂volume.restrict (Set.Icc α₁ β₁),
      ∀ᵐ s ∂volume.restrict (Set.Icc α₁ β₁),
        θ 0 * Real.sin (ω * t) * Real.cos (ω * s) + θ 1 * Real.cos (ω * t) * Real.cos (ω * s) +
        θ 2 * Real.sin (ω * t) * Real.sin (ω * s) + θ 3 * Real.cos (ω * t) * Real.sin (ω * s) =
          0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_F] with t htIcc ht
    have hker : (fun s ↦ ∑ i : Fin 4, trigLeftFun α β ω θ i t * trigRightFun ω i s)
        =ᵐ[volume.restrict (Set.Icc α₁ β₁)] 0 := by
      have hcont : Continuous (fun s ↦ ∑ i : Fin 4, trigLeftFun α β ω θ i t *
          trigRightFun ω i s) := by
        simp only [Fin.sum_univ_four, trigRightFun_def, show (0 : Fin 4).1 = 0 from rfl,
          show (1 : Fin 4).1 = 1 from rfl, show (2 : Fin 4).1 = 2 from rfl,
          show (3 : Fin 4).1 = 3 from rfl]
        norm_num only [↓reduceIte]
        fun_prop
      have hmem : MemLp (fun s ↦ ∑ i : Fin 4, trigLeftFun α β ω θ i t * trigRightFun ω i s) 2
          (volume.restrict (Set.Icc α₁ β₁)) :=
        memLp_of_continuousOn_Icc hcont.continuousOn 2
      exact (lemma_allowInfSetsEqLp_zero (p := 2) (q := 2) measurableSet_Icc hmem).mp
        fun x ↦ by rw [hF₁_eq t x, ht x]
    have hind : (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
      Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ htIcc) _
    filter_upwards [hker] with s hs
    simp only [Fin.sum_univ_four, trigLeftFun_def, trigRightFun_def, hind, one_mul, Pi.zero_apply,
      show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl] at hs
    norm_num only [↓reduceIte] at hs; linear_combination hs
  obtain ⟨c0, c1, c2, c3⟩ := eq_zero_of_ae_prod_sin_cos_eq_zero_on_Icc hα₁β₁ hα₁β₁ hω0 hω0 hae_prod
  exact hθ (funext fun i ↦ by fin_cases i <;> simp [c0, c1, c2, c3])

/-- Counterexample on `Lp ℝ 2 volume` (`[-1, 1], ω = π / 4`) refuting the printed general
determinant `case2PrintedDet`. -/
theorem case2Matrix_det_erratum1_lp :
    let α : ℝ := -1; let β : ℝ := 1; let ω : ℝ := Real.pi / 4
    let σ₁ := trigSigma1 α β ω; let σ₂ := trigSigma2 α β ω
    let θA : Fin 4 → ℝ := ![0, 1, 1, 0]
    ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
    0 < σ₁ ∧ 0 < σ₂ ∧
    case2PrintedDet 0 σ₁ σ₂ θA = 0 ∧
    (case2Matrix 0 σ₁ σ₂ θA).det = (σ₁ * σ₂) ^ 2 ∧
    (case2Matrix 0 σ₁ σ₂ θA).det ≠ 0 ∧
    ∀ θB : Fin 4 → ℝ,
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB = 0 →
      θB = 0 ∧ trigFourOp 2 2 α β α β ω θB = 0 := by
  obtain ⟨_, _, hω, hσ₁_pos, hσ₂_pos, _⟩ := sigma_pi_quarter_values
  have hA1 : (![0, 1, 1, 0] : Fin 4 → ℝ) 1 = 1 := rfl
  have hA2 : (![0, 1, 1, 0] : Fin 4 → ℝ) 2 = 1 := rfl
  have hA3 : (![0, 1, 1, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  have hdet_eq : (case2Matrix 0 (trigSigma1 (-1) 1 (Real.pi / 4))
      (trigSigma2 (-1) 1 (Real.pi / 4)) ![0, 1, 1, 0]).det =
      (trigSigma1 (-1) 1 (Real.pi / 4) * trigSigma2 (-1) 1 (Real.pi / 4)) ^ 2 := by
    rw [case2Matrix_det_theta4_zero 0 _ _ hA3, hA1, hA2]; ring
  have hdet_ne : (case2Matrix 0 (trigSigma1 (-1) 1 (Real.pi / 4))
      (trigSigma2 (-1) 1 (Real.pi / 4)) ![0, 1, 1, 0]).det ≠ 0 := by
    rw [hdet_eq]; exact pow_ne_zero 2 (mul_ne_zero hσ₁_pos.ne' hσ₂_pos.ne')
  refine ⟨hω, hσ₁_pos, hσ₂_pos,
    case2PrintedDet_eq_zero_of_delta_zero_theta4_zero _ _ hA3, hdet_eq, hdet_ne, ?_⟩
  intro θB hAB0
  have hcomp : trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) ![0, 1, 1, 0] ∘L
      trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θB =
      (0 : ℝ) • (trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) θB ∘L
        (trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) ![0, 1, 1, 0] ∘L
          trigFourOp 2 2 (-1) 1 (-1) 1 (Real.pi / 4) ![0, 1, 1, 0])) := by
    simpa only [zero_smul] using hAB0
  rw [trigFourOp_comp_eq_iff_case2System (by norm_num) le_rfl le_rfl
    (by positivity : Real.pi / 4 ≠ 0) hω] at hcomp
  have hθB0 : θB = 0 := by
    by_contra hne
    exact hdet_ne ((exists_nonzero_case2System_iff_det_eq_zero 0 _ _ ![0, 1, 1, 0]).mp
      ⟨θB, hne, hcomp⟩)
  refine ⟨hθB0, ?_⟩
  subst hθB0; rw [trigFourOp_def]
  exact sepIntOp_eq_zero_of_ae_kernel_eq_zero _ _ (Filter.Eventually.of_forall fun t ↦
    Filter.Eventually.of_forall fun s ↦ by simp [trigLeftFun_def])

/-- Counterexample A on `Lp ℝ 2 volume` (`[-1, 1], ω = π / 4`) refuting the printed `θA 3 = 0`
determinant `case2PrintedDetTheta4Zero` and unguarded `δ = 0` branch. -/
theorem case2_erratum2_counterexample_A_lp :
    let α : ℝ := -1; let β : ℝ := 1; let ω : ℝ := Real.pi / 4
    let σ₁ := trigSigma1 α β ω; let σ₂ := trigSigma2 α β ω
    let θA : Fin 4 → ℝ := ![0, 1, 1, 0]
    case2PrintedEightConditions 0 σ₁ σ₂ θA ∧
    case2PrintedDetTheta4Zero 0 σ₁ σ₂ θA = 0 ∧
    (case2Matrix 0 σ₁ σ₂ θA).det ≠ 0 ∧
    ¬ case2RepairedNineConditions 0 σ₁ σ₂ θA ∧
    ∀ θB : Fin 4 → ℝ,
      trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB = 0 →
      θB = 0 ∧ trigFourOp 2 2 α β α β ω θB = 0 := by
  obtain ⟨_, _, _, hσ₁_pos, hσ₂_pos, _⟩ := sigma_pi_quarter_values
  obtain ⟨_, _, _, _, _, hdet_ne, hB0⟩ := case2Matrix_det_erratum1_lp
  refine ⟨Or.inr (Or.inr (Or.inl ⟨hσ₁_pos.ne', hσ₂_pos.ne', rfl⟩)),
    by simp [case2PrintedDetTheta4Zero_def], hdet_ne, ?_, hB0⟩
  rw [← case2Matrix_det_theta4_zero_iff_repaired 0 _ _ rfl]; exact hdet_ne

/-- Counterexample B on `Lp ℝ 2 volume` (`[-1, 1], ω = π / 4`) showing the 9th branch
`θA 1 * σ₂ = δ * θA 2 ^ 2 * σ₁ ^ 2` gives a nonzero operator `B` with `AB = δ BA^2` while
`case2PrintedEightConditions` fails and `case2PrintedDetTheta4Zero ≠ 0`. -/
theorem case2_erratum2_counterexample_B_lp :
    let α : ℝ := -1; let β : ℝ := 1; let ω : ℝ := Real.pi / 4
    let σ₁ := trigSigma1 α β ω; let σ₂ := trigSigma2 α β ω
    let θA : Fin 4 → ℝ := ![0, σ₁ ^ 2 / σ₂, 1, 0]
    let θB : Fin 4 → ℝ := ![0, 0, 0, 1]
    ((∃ k : ℤ, ω / Real.pi * (β - α) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β + α) = k)) ∧
    case2PrintedDetTheta4Zero 1 σ₁ σ₂ θA ≠ 0 ∧
    ¬ case2PrintedEightConditions 1 σ₁ σ₂ θA ∧
    case2RepairedNineConditions 1 σ₁ σ₂ θA ∧
    (case2Matrix 1 σ₁ σ₂ θA).det = 0 ∧
    trigFourOp 2 2 α β α β ω θB ≠ 0 ∧
    trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θB =
      (1 : ℝ) • (trigFourOp 2 2 α β α β ω θB ∘L
        (trigFourOp 2 2 α β α β ω θA ∘L trigFourOp 2 2 α β α β ω θA)) := by
  dsimp only
  obtain ⟨_, _, hω, hσ₁_pos, hσ₂_pos, hσ₁_lt1⟩ := sigma_pi_quarter_values
  set σ₁ := trigSigma1 (-1) 1 (Real.pi / 4)
  set σ₂ := trigSigma2 (-1) 1 (Real.pi / 4)
  set θA : Fin 4 → ℝ := ![0, σ₁ ^ 2 / σ₂, 1, 0]
  set θB : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hA0 : θA 0 = 0 := rfl; have hA1 : θA 1 = σ₁ ^ 2 / σ₂ := rfl
  have hA2 : θA 2 = 1 := rfl; have hA3 : θA 3 = 0 := rfl
  have hB0 : θB 0 = 0 := rfl; have hB1 : θB 1 = 0 := rfl
  have hB2 : θB 2 = 0 := rfl; have hB3 : θB 3 = 1 := rfl
  have hσ₁_ne : σ₁ ≠ 0 := hσ₁_pos.ne'; have hσ₂_ne : σ₂ ≠ 0 := hσ₂_pos.ne'
  have hσ₁_ne1 : σ₁ ≠ 1 := hσ₁_lt1.ne
  have hσ₁sq_ne1 : σ₁ ^ 2 ≠ 1 := fun hsq ↦
    hσ₁_ne1 ((sq_eq_one_iff.mp hsq).resolve_right (by linarith))
  have hσ₁3_ne : σ₁ ^ 3 ≠ 1 := fun h3 ↦ by
    rcases mul_eq_zero.mp (by linear_combination h3 : (σ₁ - 1) * (σ₁ ^ 2 + σ₁ + 1) = 0) with h | h
    · exact hσ₁_ne1 (sub_eq_zero.mp h)
    · nlinarith
  have hrep : case2RepairedNineConditions 1 σ₁ σ₂ θA :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hσ₁_ne, hσ₂_ne, one_ne_zero, by rw [hA1, hA2]; field_simp [hσ₂_ne]⟩)))))))
  have hdet0 := (case2Matrix_det_theta4_zero_iff_repaired 1 σ₁ σ₂ hA3).mpr hrep
  have hsyst : case2System 1 σ₁ σ₂ θA θB := by
    rw [case2System_def, hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
    exact ⟨by ring, by ring, by ring, by field_simp [hσ₂_ne]; ring⟩
  have hB_ne : θB ≠ 0 := fun h ↦ by have := congrFun h 3; rw [hB3] at this; norm_num at this
  refine ⟨hω, ?_, ?_, hrep, hdet0,
    trigFourOp_ne_zero_of_theta_ne_zero (by norm_num) le_rfl le_rfl (by positivity) hB_ne,
    case2System_imp_comp_eq (by norm_num) le_rfl le_rfl _ hω hsyst⟩
  · rw [case2PrintedDetTheta4Zero_def, hA1, hA2,
      show (σ₁ ^ 2 / σ₂) ^ 2 * 1 * σ₂ ^ 2 - 1 * σ₁ = σ₁ * (σ₁ ^ 3 - 1) by field_simp [hσ₂_ne],
      show 1 * (σ₁ ^ 2 / σ₂) * σ₂ - 1 = σ₁ ^ 2 - 1 by field_simp [hσ₂_ne],
      show (1 : ℝ) * 1 * σ₁ - 1 = σ₁ - 1 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero one_ne_zero (by norm_num)) (div_ne_zero (pow_ne_zero 2 hσ₁_ne) hσ₂_ne))
      (pow_ne_zero 3 hσ₁_ne)) hσ₂_ne) (mul_ne_zero hσ₁_ne (sub_ne_zero.mpr hσ₁3_ne)))
      (sub_ne_zero.mpr hσ₁sq_ne1)) (sub_ne_zero.mpr hσ₁_ne1)
  · rw [case2PrintedEightConditions_def, hA1, hA2]
    rintro (⟨_, h⟩ | h | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩)
    · exact hσ₁_ne h
    · exact hσ₂_ne h
    · exact one_ne_zero h
    · exact div_ne_zero (pow_ne_zero 2 hσ₁_ne) hσ₂_ne h
    · exact one_ne_zero h
    · exact hσ₁_ne1 (by field_simp [hσ₁_ne] at h; linarith)
    · exact hσ₁sq_ne1 (by field_simp [hσ₂_ne] at h; linarith)
    · field_simp [hσ₁_ne, hσ₂_ne] at h
      exact hσ₁3_ne h.symm

end Case2MatrixAndErrata

end Papers.arxiv_2305_04144
