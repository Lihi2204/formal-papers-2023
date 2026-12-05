module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Dienstbier, F. Liers, J. Rolfes, "A
   Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints
   Determined by Simple Functions", arXiv:2310.05612, https://arxiv.org/abs/2310.05612. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_05612.ProblemSetting

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Primal–Dual Moment Operators and Strong Conic Duality

This module formalizes the continuous primal moment program, the primal and adjoint moment
operators on signed Radon measures and continuous functions, Riesz adjoint uniqueness, the
semi-infinite semidefinite dual program, weak duality, the Gaussian compact-support discrepancy,
and zero-gap strong conic duality with primal attainment under standard Lean axioms for
Dienstbier, Liers, and Rolfes, *A Positive Semidefinite Safe Approximation of Multivariate
Distributionally Robust Constraints Determined by Simple Functions* (`arXiv:2310.05612`).

## Main declarations

- `Papers.arxiv_2310_05612.IsPrimalMomentFeasible`,
  `Papers.arxiv_2310_05612.primalMomentAmbiguitySet`, `Papers.arxiv_2310_05612.primalMomentObj`
- `Papers.arxiv_2310_05612.IsTrueMomentFeasible`,
  `Papers.arxiv_2310_05612.trueMomentAmbiguitySet`,
  `Papers.arxiv_2310_05612.isSimpleDROFeasible_of_primalMoment_lowerBound`,
  `Papers.arxiv_2310_05612.trueSimpleDRO_of_pointwise_dual_ineq`
- `Papers.arxiv_2310_05612.MomentDualSpace`, `Papers.arxiv_2310_05612.radonIntegralSymm`,
  `Papers.arxiv_2310_05612.primalMomentOp`, `Papers.arxiv_2310_05612.adjointMomentOp`,
  `Papers.arxiv_2310_05612.radonPairing_adjointMomentOp_eq_inner`,
  `Papers.arxiv_2310_05612.eq_adjointMomentOp_of_forall_radonPairing`,
  `Papers.arxiv_2310_05612.momentCone`,
  `Papers.arxiv_2310_05612.isPrimalMomentFeasible_iff_mem_momentCone`
- `Papers.arxiv_2310_05612.dualMomentObj`, `Papers.arxiv_2310_05612.dualMomentSlack`,
  `Papers.arxiv_2310_05612.IsDualMomentFeasible`,
  `Papers.arxiv_2310_05612.dualMomentObj_le_primalMomentObj`
- `Papers.arxiv_2310_05612.erratum_gaussian_not_supported_on_compact`,
  `Papers.arxiv_2310_05612.strong_duality_primal_dual_moment`,
  `Papers.arxiv_2310_05612.strong_duality_of_unit_confidence`,
  `Papers.arxiv_2310_05612.exists_joint_strong_duality_witness`

## Source correspondence

- `dist-rob-indicator-functions.tex`, `\eqref{Prob: Primal_Purity_Constraint_indicator}`,
  `\eqref{Constr: First_Moment_indicator}`–`\eqref{Constr: Primal_indicator_confidence_set}`:
  `IsPrimalMomentFeasible`, `primalMomentAmbiguitySet`, `primalObjContinuous`, `primalMomentObj`,
  `IsTrueMomentFeasible`, `trueMomentAmbiguitySet`,
  `IsPrimalMomentFeasible.to_isTrueMomentFeasible`,
  `isSimpleDROFeasible_of_primalMoment_lowerBound`.
- `dist-rob-indicator-functions.tex`, `\label{Rem: existence_adjoint_operator}` (lines 45–65):
  `MomentDualSpace`, `momentTriple`, `radonIntegralSymm`,
  `inner_radonIntegralSymm_eq_radonPairing`, `primalMomentOp`, `adjointMomentOp`,
  `radonPairing_adjointMomentOp_eq_inner`, `eq_adjointMomentOp_of_forall_radonPairing`.
- `dist-rob-indicator-functions.tex`, `\eqref{Prob: Dual_Purity_Constraint_indicator}`
  (lines 69–82): `dualMomentObj`, `dualMomentSlack`, `IsDualMomentFeasible`,
  `dualMomentFeasibleSet`, `dualMomentObj_le_primalMomentObj`,
  `trueSimpleDRO_of_pointwise_dual_ineq`.
- `dist-rob-indicator-functions.tex`, `\label{Thm: strong_duality}` (lines 92–99): `momentCone`,
  `isPrimalMomentFeasible_iff_mem_momentCone`, `erratum_gaussian_not_supported_on_compact`,
  `exists_strict_dualMomentFeasible`, `strong_duality_primal_dual_moment`,
  `strong_duality_of_unit_confidence`, `exists_joint_strong_duality_witness`.

## Formalization Notes

- In `dist-rob-indicator-functions.tex` (lines 92–94), `\label{Thm: strong_duality}` hypothesizes
  that $\mathbb{P} \sim \mathcal{N}(\mu, \Sigma)$ is a strictly positive Radon measure feasible for
  `\eqref{Prob: Primal_Purity_Constraint_indicator}` on compact $T \subseteq \mathbb{R}^m$. Every
  non-degenerate Gaussian measure on $\mathbb{R}^m$ assigns positive mass to $T^\complement$
  (`gaussianReal_compl_pos_of_isCompact`), so its restriction to compact $T$ has total mass `< 1`
  and violates $T_2 = T, \varepsilon_2 = 1$ (`erratum_gaussian_not_supported_on_compact`). As the
  proof (lines 96–99) only uses primal consistency, `strong_duality_primal_dual_moment` and
  `strong_duality_of_unit_confidence` prove zero duality gap and primal attainment under primal
  consistency and upper mass bounding on $T$.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2310_05612

/-! ### 1. Primal Continuous Moment Program and Safe-Approximation Bridges -/

section PrimalMomentProgram

/-- Primal feasibility of `P : Measure T` on `T ⊆ EuclideanSpace ℝ (Fin m)` for the continuous
moment-and-confidence program. -/
def IsPrimalMomentFeasible {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) (P : Measure T) : Prop :=
  IsFiniteMeasure P ∧
    (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P) ∈
      ProperCone.psdCone (Fin m ⊕ Unit) ∧
    (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P) + epsSigma • S ∈
      ProperCone.psdCone (Fin m) ∧ ∀ i : I, ε i ≤ ∫ t : T, signReal (ε i) * Tc i t ∂P

lemma isPrimalMomentFeasible_def {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) (P : Measure T) :
    IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P = (IsFiniteMeasure P ∧
      (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P) ∈
        ProperCone.psdCone (Fin m ⊕ Unit) ∧
      (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P) + epsSigma • S ∈
        ProperCone.psdCone (Fin m) ∧ ∀ i : I, ε i ≤ ∫ t : T, signReal (ε i) * Tc i t ∂P) := rfl

@[simp, grind =] lemma isPrimalMomentFeasible_iff {m : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ} {Tc : I → C(T, ℝ)}
    {P : Measure T} : IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P ↔ IsFiniteMeasure P ∧
    (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P) ∈
      ProperCone.psdCone (Fin m ⊕ Unit) ∧
    (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P) + epsSigma • S ∈
      ProperCone.psdCone (Fin m) ∧ ∀ i : I, ε i ≤ ∫ t : T, signReal (ε i) * Tc i t ∂P := .rfl

/-- Primal moment-and-confidence ambiguity set `{P : Measure T | IsPrimalMomentFeasible ... P}`. -/
def primalMomentAmbiguitySet {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) : Set (Measure T) :=
  {P | IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P}

lemma primalMomentAmbiguitySet_def {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) : primalMomentAmbiguitySet T S μ epsMu epsSigma ε Tc =
    {P | IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P} := rfl

@[simp, grind =] lemma mem_primalMomentAmbiguitySet_iff {m : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ} {Tc : I → C(T, ℝ)}
    {P : Measure T} : P ∈ primalMomentAmbiguitySet T S μ epsMu epsSigma ε Tc ↔
    IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P := .rfl

/-- When `(Tc, ε)` includes `(Tc i₁ = 1, ε i₁ = -1)` and `(Tc i₂ = 1, ε i₂ = 1)`, every
primal-feasible measure `P` is a probability measure on `T`. -/
theorem IsPrimalMomentFeasible.isProbabilityMeasure {m : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ} {Tc : I → C(T, ℝ)}
    {P : Measure T} (hP : IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P)
    {i₁ i₂ : I} (hT₁ : Tc i₁ = 1) (hε₁ : ε i₁ = -1) (hT₂ : Tc i₂ = 1) (hε₂ : ε i₂ = 1) :
    IsProbabilityMeasure P := by
  refine (isProbabilityMeasure_iff_integral_one_bounds P).mp ⟨?_, ?_⟩
  · have h2 := hP.2.2.2 i₂; rw [hT₂, hε₂, signReal_of_pos zero_lt_one] at h2
    simpa only [ContinuousMap.one_apply, mul_one] using h2
  · have h1 := hP.2.2.2 i₁; rw [hT₁, hε₁, signReal_of_neg (by norm_num : (-1 : ℝ) < 0)] at h1
    simpa only [ContinuousMap.one_apply, mul_one] using h1

/-- Continuous objective integrand `∑ i : Fin k, x i • Xc i : C(Ω, ℝ)` of the primal program. -/
def primalObjContinuous {Ω : Type*} [TopologicalSpace Ω] {k : ℕ}
    (x : Fin k → ℝ) (Xc : Fin k → C(Ω, ℝ)) : C(Ω, ℝ) := ∑ i : Fin k, x i • Xc i

lemma primalObjContinuous_def {Ω : Type*} [TopologicalSpace Ω] {k : ℕ}
    (x : Fin k → ℝ) (Xc : Fin k → C(Ω, ℝ)) :
    primalObjContinuous x Xc = ∑ i : Fin k, x i • Xc i := rfl

@[simp, grind =] lemma primalObjContinuous_apply {Ω : Type*} [TopologicalSpace Ω] {k : ℕ}
    (x : Fin k → ℝ) (Xc : Fin k → C(Ω, ℝ)) (t : Ω) :
    primalObjContinuous x Xc t = ∑ i : Fin k, x i * Xc i t := by simp [primalObjContinuous_def]

/-- Continuous primal moment objective `∫ t : T, (∑ i : Fin k, x i * Xc i t) ∂P`. -/
def primalMomentObj {m k : ℕ} {T : Set (EuclideanSpace ℝ (Fin m))}
    (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (P : Measure T) : ℝ :=
  ∫ t : T, (∑ i : Fin k, x i * Xc i t) ∂P

lemma primalMomentObj_def {m k : ℕ} {T : Set (EuclideanSpace ℝ (Fin m))}
    (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (P : Measure T) :
    primalMomentObj x Xc P = ∫ t : T, (∑ i : Fin k, x i * Xc i t) ∂P := rfl

@[simp, grind =] lemma primalMomentObj_apply {m k : ℕ} {T : Set (EuclideanSpace ℝ (Fin m))}
    (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (P : Measure T) :
    primalMomentObj x Xc P = ∫ t : T, primalObjContinuous x Xc t ∂P := by
  simp only [primalMomentObj_def, primalObjContinuous_apply]

/-- On compact `T`, `radonPairing (primalObjContinuous x Xc) (.ofMeasure P)` equals
`primalMomentObj x Xc P` for every finite measure `P : Measure T`. -/
theorem radonPairing_primalObjContinuous_eq {m k : ℕ} {T : Set (EuclideanSpace ℝ (Fin m))}
    [CompactSpace T] (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (P : Measure T) [IsFiniteMeasure P] :
    radonPairing (primalObjContinuous x Xc) (RadonSignedMeasure.ofMeasure P) =
      primalMomentObj x Xc P := by rw [radonPairing_ofMeasure, primalMomentObj_apply]

/-- Unapproximated indicator-based moment-and-confidence feasibility on `T`. -/
def IsTrueMomentFeasible {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (TSet : I → Set T) (P : Measure T) : Prop :=
  IsFiniteMeasure P ∧
    (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P) ∈
      ProperCone.psdCone (Fin m ⊕ Unit) ∧
    (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P) + epsSigma • S ∈
      ProperCone.psdCone (Fin m) ∧ ∀ i : I, ε i ≤ signReal (ε i) * P.real (TSet i)

lemma isTrueMomentFeasible_def {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (TSet : I → Set T) (P : Measure T) :
    IsTrueMomentFeasible T S μ epsMu epsSigma ε TSet P = (IsFiniteMeasure P ∧
      (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P) ∈
        ProperCone.psdCone (Fin m ⊕ Unit) ∧
      (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P) + epsSigma • S ∈
        ProperCone.psdCone (Fin m) ∧ ∀ i : I, ε i ≤ signReal (ε i) * P.real (TSet i)) := rfl

@[simp, grind =] lemma isTrueMomentFeasible_iff {m : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ} {TSet : I → Set T}
    {P : Measure T} : IsTrueMomentFeasible T S μ epsMu epsSigma ε TSet P ↔ IsFiniteMeasure P ∧
    (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P) ∈
      ProperCone.psdCone (Fin m ⊕ Unit) ∧
    (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P) + epsSigma • S ∈
      ProperCone.psdCone (Fin m) ∧ ∀ i : I, ε i ≤ signReal (ε i) * P.real (TSet i) := .rfl

/-- Unapproximated indicator-based moment-and-confidence ambiguity set on `T`. -/
def trueMomentAmbiguitySet {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (TSet : I → Set T) : Set (Measure T) :=
  {P | IsTrueMomentFeasible T S μ epsMu epsSigma ε TSet P}

lemma trueMomentAmbiguitySet_def {m : ℕ} {I : Type*} (T : Set (EuclideanSpace ℝ (Fin m)))
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu epsSigma : ℝ)
    (ε : I → ℝ) (TSet : I → Set T) : trueMomentAmbiguitySet T S μ epsMu epsSigma ε TSet =
    {P | IsTrueMomentFeasible T S μ epsMu epsSigma ε TSet P} := rfl

@[simp, grind =] lemma mem_trueMomentAmbiguitySet_iff {m : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ} {TSet : I → Set T}
    {P : Measure T} : P ∈ trueMomentAmbiguitySet T S μ epsMu epsSigma ε TSet ↔
    IsTrueMomentFeasible T S μ epsMu epsSigma ε TSet P := .rfl

/-- Under `(TSet i₁ = Set.univ, ε i₁ = -1)` and `(TSet i₂ = Set.univ, ε i₂ = 1)`, every measure in
`trueMomentAmbiguitySet` is a probability measure on `T`. -/
theorem IsTrueMomentFeasible.isProbabilityMeasure {m : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ} {TSet : I → Set T}
    {P : Measure T} (hP : IsTrueMomentFeasible T S μ epsMu epsSigma ε TSet P)
    {i₁ i₂ : I} (hT₁ : TSet i₁ = Set.univ) (hε₁ : ε i₁ = -1)
    (hT₂ : TSet i₂ = Set.univ) (hε₂ : ε i₂ = 1) : IsProbabilityMeasure P :=
  isProbabilityMeasure_of_confidence_univ P hP.2.2.2 hT₁ hε₁ hT₂ hε₂

/-- Under `SatisfiesUrysohnApprox x X Xc ε TSet Tc` on compact `T`, every primal-feasible `P`
belongs to `trueMomentAmbiguitySet` with `∑ i, x i * P.real (X i) ≤ primalMomentObj x Xc P`. -/
theorem IsPrimalMomentFeasible.to_isTrueMomentFeasible {m k : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {x : Fin k → ℝ} {X : Fin k → Set T}
    {Xc : Fin k → C(T, ℝ)} {ε : I → ℝ} {TSet : I → Set T} {Tc : I → C(T, ℝ)} {P : Measure T}
    (hUry : SatisfiesUrysohnApprox x X Xc ε TSet Tc) (hX : ∀ i, MeasurableSet (X i))
    (hTSet : ∀ i, MeasurableSet (TSet i))
    (hP : IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P) :
    IsTrueMomentFeasible T S μ epsMu epsSigma ε TSet P ∧
      ∑ i : Fin k, x i * P.real (X i) ≤ primalMomentObj x Xc P := by
  let _ : IsFiniteMeasure P := hP.1
  refine ⟨⟨hP.1, hP.2.1, hP.2.2.1, fun i ↦ (hP.2.2.2 i).trans
    (hUry.integral_confidence_le P i (hTSet i))⟩, ?_⟩
  rw [← integral_simpleFunc_eq_sum P x X hX, primalMomentObj_def]
  exact hUry.integral_simpleFunc_le P hX

/-- **Lower-approximator safe-approximation bridge**: when continuous approximators `(Xc, Tc)`
satisfy `SatisfiesUrysohnApprox (-x) X Xc (-ε) TSet Tc` on compact `T`, any uniform lower bound
`b ≤ primalMomentObj x Xc P` across `IsPrimalMomentFeasible` implies
`IsSimpleDROFeasible b (trueMomentAmbiguitySet T S μ epsMu epsSigma ε TSet) X x`. -/
theorem isSimpleDROFeasible_of_primalMoment_lowerBound {m k : ℕ} {I : Type*}
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma b : ℝ} {x : Fin k → ℝ} {X : Fin k → Set T}
    {Xc : Fin k → C(T, ℝ)} {ε : I → ℝ} {TSet : I → Set T} {Tc : I → C(T, ℝ)}
    (hUry : SatisfiesUrysohnApprox (-x) X Xc (-ε) TSet Tc)
    (hX : ∀ i, MeasurableSet (X i)) (hTSet : ∀ i, MeasurableSet (TSet i))
    (hBound : ∀ P : Measure T, IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P →
      b ≤ primalMomentObj x Xc P) :
    IsSimpleDROFeasible b (trueMomentAmbiguitySet T S μ epsMu epsSigma ε TSet) X x := by
  rw [isSimpleDROFeasible_iff]; intro P hP; let _ : IsFiniteMeasure P := hP.1
  have hP_approx : IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P := by
    refine ⟨hP.1, hP.2.1, hP.2.2.1, fun i ↦ ?_⟩
    have hc := hUry.integral_confidence_le P i (hTSet i)
    simp only [Pi.neg_apply, signReal_neg, neg_mul, integral_neg] at hc; linarith [hP.2.2.2 i]
  have hobj := hUry.integral_simpleFunc_le P hX
  rw [integral_simpleFunc_eq_sum P (-x) X hX] at hobj
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, integral_neg,
    ← primalMomentObj_def] at hobj
  linarith [hBound P hP_approx]

end PrimalMomentProgram

/-! ### 2. Primal Moment Operator, Adjoint Operator, and Riesz Uniqueness -/

section MomentOperators

/-- Finite-dimensional real Hilbert space `𝕊^{m+1} ×₂ (𝕊^m ×₂ ℝ^I)`. -/
abbrev MomentDualSpace (m : ℕ) (I : Type*) : Type _ :=
  WithLp 2 (Matrix.SymmFrobenius (Fin m ⊕ Unit) ×
    WithLp 2 (Matrix.SymmFrobenius (Fin m) × EuclideanSpace ℝ I))

/-- Construct an element `(Y₁, Y₂, y)` of `MomentDualSpace m I`. -/
def momentTriple {m : ℕ} {I : Type*} (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
    (Y₂ : Matrix.SymmFrobenius (Fin m)) (y : EuclideanSpace ℝ I) : MomentDualSpace m I :=
  WithLp.toLp 2 (Y₁, WithLp.toLp 2 (Y₂, y))

lemma momentTriple_def {m : ℕ} {I : Type*} (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
    (Y₂ : Matrix.SymmFrobenius (Fin m)) (y : EuclideanSpace ℝ I) :
    momentTriple Y₁ Y₂ y = WithLp.toLp 2 (Y₁, WithLp.toLp 2 (Y₂, y)) := rfl

/-- First-moment `𝕊^{m+1}` component of `Y : MomentDualSpace m I`. -/
def momentFst {m : ℕ} {I : Type*} (Y : MomentDualSpace m I) :
    Matrix.SymmFrobenius (Fin m ⊕ Unit) := (WithLp.ofLp Y).1
/-- Second-moment `𝕊^m` component of `Y : MomentDualSpace m I`. -/
def momentSnd {m : ℕ} {I : Type*} (Y : MomentDualSpace m I) :
    Matrix.SymmFrobenius (Fin m) := (WithLp.ofLp (WithLp.ofLp Y).2).1
/-- Confidence-set `ℝ^I` component of `Y : MomentDualSpace m I`. -/
def momentConf {m : ℕ} {I : Type*} (Y : MomentDualSpace m I) :
    EuclideanSpace ℝ I := (WithLp.ofLp (WithLp.ofLp Y).2).2

@[simp, grind =] lemma momentFst_momentTriple {m : ℕ} {I : Type*}
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (y : EuclideanSpace ℝ I) : momentFst (momentTriple Y₁ Y₂ y) = Y₁ := rfl
@[simp, grind =] lemma momentSnd_momentTriple {m : ℕ} {I : Type*}
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (y : EuclideanSpace ℝ I) : momentSnd (momentTriple Y₁ Y₂ y) = Y₂ := rfl
@[simp, grind =] lemma momentConf_momentTriple {m : ℕ} {I : Type*}
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (y : EuclideanSpace ℝ I) : momentConf (momentTriple Y₁ Y₂ y) = y := rfl
@[simp] lemma momentFst_sub {m : ℕ} {I : Type*} (X Y : MomentDualSpace m I) :
    momentFst (X - Y) = momentFst X - momentFst Y := rfl
@[simp] lemma momentSnd_sub {m : ℕ} {I : Type*} (X Y : MomentDualSpace m I) :
    momentSnd (X - Y) = momentSnd X - momentSnd Y := rfl
@[simp] lemma momentConf_sub {m : ℕ} {I : Type*} (X Y : MomentDualSpace m I) :
    momentConf (X - Y) = momentConf X - momentConf Y := rfl

/-- Inner product decomposition on `MomentDualSpace m I`. -/
theorem inner_momentDualSpace {m : ℕ} {I : Type*} [Fintype I] (X Y : MomentDualSpace m I) :
    inner ℝ X Y = inner ℝ (momentFst X) (momentFst Y) +
      inner ℝ (momentSnd X) (momentSnd Y) + inner ℝ (momentConf X) (momentConf Y) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, add_assoc]; rfl
/-- Inner product of two `momentTriple` elements in `MomentDualSpace m I`. -/
theorem inner_momentTriple {m : ℕ} {I : Type*} [Fintype I]
    (A₁ Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (A₂ Y₂ : Matrix.SymmFrobenius (Fin m))
    (a y : EuclideanSpace ℝ I) : inner ℝ (momentTriple A₁ A₂ a) (momentTriple Y₁ Y₂ y) =
    inner ℝ A₁ Y₁ + inner ℝ A₂ Y₂ + inner ℝ a y := inner_momentDualSpace _ _

/-- Continuous entry `(i, j)` map `t ↦ (F t).toMatrix i j`. -/
def symmEntryContinuousMap {K n : Type*} [TopologicalSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) (i j : n) : C(K, ℝ) :=
  ⟨fun t ↦ (F t).toMatrix i j, (Matrix.SymmFrobenius.continuous_toMatrix_apply i j).comp hF⟩

@[simp, grind =] lemma symmEntryContinuousMap_apply {K n : Type*} [TopologicalSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) (i j : n) (t : K) :
    symmEntryContinuousMap F hF i j t = (F t).toMatrix i j := rfl

private lemma symmEntryContinuousMap_comm {K n : Type*} [TopologicalSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) (i j : n) :
    symmEntryContinuousMap F hF i j = symmEntryContinuousMap F hF j i := by
  ext t; exact (F t).toMatrix_apply_comm i j

/-- Continuous linear integration operator sending `ν : RadonSignedMeasure K` on a compact metric
Borel space `K` to the symmetric matrix with `(i, j)` entry `radonPairing (t ↦ F t i j) ν`. -/
def radonIntegralSymm {K n : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) :
    RadonSignedMeasure K →L[ℝ] Matrix.SymmFrobenius n :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦ Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j ↦ radonPairing (symmEntryContinuousMap F hF i j) ν)
        (by ext i j; simp [Matrix.transpose_apply, symmEntryContinuousMap_comm F hF j i])
      map_add' := fun ν₁ ν₂ ↦ by
        ext i j; simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, map_add,
          Matrix.add_apply, radonPairing_def, add_apply]
      map_smul' := fun c ν ↦ by
        ext i j; simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
          RingHom.id_apply, map_smul, Matrix.smul_apply, radonPairing_def, smul_apply,
          smul_eq_mul] }
    (√(∑ i : n, ∑ j : n, ‖symmEntryContinuousMap F hF i j‖ ^ 2))
    (by
      intro ν
      have hsq : ‖Matrix.SymmFrobenius.ofIsSymm
          (Matrix.of fun i j ↦ radonPairing (symmEntryContinuousMap F hF i j) ν)
          (by ext i j; simp [Matrix.transpose_apply,
            symmEntryContinuousMap_comm F hF j i])‖ ^ 2 ≤
          (√(∑ i : n, ∑ j : n, ‖symmEntryContinuousMap F hF i j‖ ^ 2) * ‖ν‖) ^ 2 := by
        rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, radonPairing_def]
        have hle : |ν.toContinuousMapDual (symmEntryContinuousMap F hF i j)| ≤
            ‖ν‖ * ‖symmEntryContinuousMap F hF i j‖ := by
          rw [← Real.norm_eq_abs, ← RadonSignedMeasure.toContinuousMapDual.norm_map ν]
          exact ν.toContinuousMapDual.le_opNorm _
        have hmul := pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [sq_abs] at hmul; nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

lemma radonIntegralSymm_def {K n : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) (ν : RadonSignedMeasure K) :
    (radonIntegralSymm F hF ν).toMatrix =
      Matrix.of fun i j ↦ radonPairing (symmEntryContinuousMap F hF i j) ν := rfl

@[simp, grind =] lemma toMatrix_radonIntegralSymm_apply {K n : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) (ν : RadonSignedMeasure K) (i j : n) :
    (radonIntegralSymm F hF ν).toMatrix i j =
      radonPairing (symmEntryContinuousMap F hF i j) ν := rfl

/-- On any finite positive measure `P : Measure K`, `radonIntegralSymm F hF (.ofMeasure P)` equals
the Bochner integral `∫ t : K, F t ∂P`. -/
@[simp] theorem radonIntegralSymm_ofMeasure {K n : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) (P : Measure K) [IsFiniteMeasure P] :
    radonIntegralSymm F hF (RadonSignedMeasure.ofMeasure P) = ∫ t : K, F t ∂P := by
  have hint : Integrable F P :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  ext i j
  let projIJ : Matrix.SymmFrobenius n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.toMatrix i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomm : (∫ t : K, F t ∂P).toMatrix i j = ∫ t : K, (F t).toMatrix i j ∂P :=
    (projIJ.integral_comp_comm hint).symm
  rw [toMatrix_radonIntegralSymm_apply, radonPairing_ofMeasure, hcomm]; rfl

/-- Evaluating `radonIntegralSymm F hF` at `RadonSignedMeasure.dirac t` recovers `F t`. -/
@[simp] theorem radonIntegralSymm_dirac {K n : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype n]
    (F : K → Matrix.SymmFrobenius n) (hF : Continuous F) (t : K) :
    radonIntegralSymm F hF (RadonSignedMeasure.dirac t) = F t := by
  ext i j; rw [toMatrix_radonIntegralSymm_apply, radonPairing_def,
    RadonSignedMeasure.toContinuousMapDual_dirac, symmEntryContinuousMap_apply]

/-- **Matrix–Radon pairing exchange**: for every continuous symmetric-matrix map `F`, signed Radon
measure `ν`, and matrix `Y`, `inner ℝ (radonIntegralSymm F hF ν) Y = radonPairing (t ↦ ⟪F t, Y⟫) ν`.
-/
theorem inner_radonIntegralSymm_eq_radonPairing {K n : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype n] (F : K → Matrix.SymmFrobenius n)
    (hF : Continuous F) (ν : RadonSignedMeasure K) (Y : Matrix.SymmFrobenius n) :
    inner ℝ (radonIntegralSymm F hF ν) Y =
      radonPairing ⟨fun t ↦ inner ℝ (F t) Y, hF.inner continuous_const⟩ ν := by
  have hfun : (⟨fun t ↦ inner ℝ (F t) Y, hF.inner continuous_const⟩ : C(K, ℝ)) =
      ∑ i : n, ∑ j : n, Y.toMatrix i j • symmEntryContinuousMap F hF i j := by
    ext t; simp only [ContinuousMap.coe_mk, Matrix.SymmFrobenius.inner_eq_sum,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, symmEntryContinuousMap_apply, smul_eq_mul,
      mul_comm]
  rw [Matrix.SymmFrobenius.inner_eq_sum, hfun, radonPairing_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toMatrix_radonIntegralSymm_apply, radonPairing_def, map_smul, smul_eq_mul, mul_comm]

/-- Continuous linear confidence-vector operator sending `ν : RadonSignedMeasure K` to the
`EuclideanSpace ℝ I` vector `i ↦ radonPairing (signReal (ε i) • Tc i) ν`. -/
def radonConfidenceOp {K I : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype I] (ε : I → ℝ) (Tc : I → C(K, ℝ)) :
    RadonSignedMeasure K →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦ WithLp.toLp 2 fun i : I ↦ radonPairing (signReal (ε i) • Tc i) ν
      map_add' := fun ν₁ ν₂ ↦ by ext i; simp [radonPairing_def, map_add]; ring
      map_smul' := fun c ν ↦ by ext i; simp [radonPairing_def, map_smul]; ring }
    (√(∑ i : I, ‖signReal (ε i) • Tc i‖ ^ 2))
    (by
      intro ν
      have hsq : ‖(WithLp.toLp 2 fun i : I ↦
          radonPairing (signReal (ε i) • Tc i) ν : EuclideanSpace ℝ I)‖ ^ 2 ≤
          (√(∑ i : I, ‖signReal (ε i) • Tc i‖ ^ 2) * ‖ν‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs, radonPairing_def]
        have hle : |ν.toContinuousMapDual (signReal (ε i) • Tc i)| ≤
            ‖ν‖ * ‖signReal (ε i) • Tc i‖ := by
          rw [← Real.norm_eq_abs, ← RadonSignedMeasure.toContinuousMapDual.norm_map ν]
          exact ν.toContinuousMapDual.le_opNorm _
        have hmul := pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [sq_abs] at hmul; nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

@[simp, grind =] lemma radonConfidenceOp_apply {K I : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Fintype I]
    (ε : I → ℝ) (Tc : I → C(K, ℝ)) (ν : RadonSignedMeasure K) (i : I) :
    (radonConfidenceOp ε Tc ν).ofLp i = radonPairing (signReal (ε i) • Tc i) ν := rfl

/-- Primal moment operator `𝒜 : RadonSignedMeasure T →L[ℝ] MomentDualSpace m I` sending a signed
Radon measure `ν` on compact `T` to its integrated first-moment block matrix, integrated negated
second-moment matrix, and signed confidence pairings. -/
def primalMomentOp {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T]
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ)) :
    RadonSignedMeasure T →L[ℝ] MomentDualSpace m I :=
  let A₁ := radonIntegralSymm
    (fun t : T ↦ firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)))
    ((continuous_firstMomentSymm S μ epsMu).comp continuous_subtype_val)
  let A₂ := radonIntegralSymm
    (fun t : T ↦ secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)))
    ((continuous_secondMomentSymm μ).comp continuous_subtype_val)
  let A₃ := radonConfidenceOp ε Tc
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Matrix.SymmFrobenius (Fin m ⊕ Unit))
      (WithLp 2 (Matrix.SymmFrobenius (Fin m) × EuclideanSpace ℝ I))).symm.toContinuousLinearMap ∘L
    (A₁.prod ((WithLp.prodContinuousLinearEquiv 2 ℝ (Matrix.SymmFrobenius (Fin m))
      (EuclideanSpace ℝ I)).symm.toContinuousLinearMap ∘L (A₂.prod A₃)))

lemma primalMomentOp_def {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (ν : RadonSignedMeasure T) :
    primalMomentOp S μ epsMu ε Tc ν = momentTriple
      (radonIntegralSymm (fun t : T ↦ firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)))
        ((continuous_firstMomentSymm S μ epsMu).comp continuous_subtype_val) ν)
      (radonIntegralSymm (fun t : T ↦ secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)))
        ((continuous_secondMomentSymm μ).comp continuous_subtype_val) ν)
      (radonConfidenceOp ε Tc ν) := rfl

@[simp] lemma momentFst_primalMomentOp {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (ν : RadonSignedMeasure T) :
    momentFst (primalMomentOp S μ epsMu ε Tc ν) = radonIntegralSymm
      (fun t : T ↦ firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)))
      ((continuous_firstMomentSymm S μ epsMu).comp continuous_subtype_val) ν := rfl

@[simp] lemma momentSnd_primalMomentOp {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (ν : RadonSignedMeasure T) :
    momentSnd (primalMomentOp S μ epsMu ε Tc ν) = radonIntegralSymm
      (fun t : T ↦ secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)))
      ((continuous_secondMomentSymm μ).comp continuous_subtype_val) ν := rfl

@[simp] lemma momentConf_primalMomentOp_apply {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (ν : RadonSignedMeasure T) (i : I) :
    (momentConf (primalMomentOp S μ epsMu ε Tc ν)).ofLp i =
      radonPairing (signReal (ε i) • Tc i) ν := rfl

/-- On any finite measure `P : Measure T`, `primalMomentOp` evaluates to the Bochner integrals of
`firstMomentSymm`, `secondMomentSymm`, and `signReal (ε i) * Tc i`. -/
@[simp] theorem primalMomentOp_ofMeasure {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (P : Measure T) [IsFiniteMeasure P] :
    primalMomentOp S μ epsMu ε Tc (RadonSignedMeasure.ofMeasure P) = momentTriple
      (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P)
      (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P)
      (WithLp.toLp 2 fun i : I ↦ ∫ t : T, signReal (ε i) * Tc i t ∂P) := by
  rw [primalMomentOp_def, radonIntegralSymm_ofMeasure, radonIntegralSymm_ofMeasure]
  congr 1; ext i; rw [radonConfidenceOp_apply, radonPairing_ofMeasure]; rfl

/-- Adjoint moment operator `ℬ : MomentDualSpace m I →L[ℝ] C(T, ℝ)`. -/
def adjointMomentOp {m : ℕ} {I : Type*} [Fintype I] {T : Set (EuclideanSpace ℝ (Fin m))}
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ)) : MomentDualSpace m I →L[ℝ] C(T, ℝ) :=
  let toC (Y : MomentDualSpace m I) : C(T, ℝ) :=
    { toFun := fun t : T ↦
        inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) (momentFst Y) +
          inner ℝ (secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) (momentSnd Y) +
          ∑ i : I, signReal (ε i) * Tc i t * (momentConf Y).ofLp i
      continuous_toFun := by
        exact Continuous.add
          (Continuous.add
            (((continuous_firstMomentSymm S μ epsMu).comp continuous_subtype_val).inner
              continuous_const)
            (((continuous_secondMomentSymm μ).comp continuous_subtype_val).inner continuous_const))
          (continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_const.mul (Tc i).continuous).mul continuous_const) }
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun X Y ↦ by
        ext t; simp only [toC, ContinuousMap.coe_mk, ContinuousMap.add_apply, momentFst, momentSnd,
          momentConf, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right,
          mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c Y ↦ by
        ext t; simp only [toC, RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          momentFst, momentSnd, momentConf, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, smul_eq_mul, inner_smul_right]
        have hsum : (∑ i : I, signReal (ε i) * Tc i t * (c * ((Y.ofLp.2).ofLp.2).ofLp i)) =
            c * ∑ i : I, signReal (ε i) * Tc i t * ((Y.ofLp.2).ofLp.2).ofLp i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]; ring }

lemma adjointMomentOp_def {m : ℕ} {I : Type*} [Fintype I] {T : Set (EuclideanSpace ℝ (Fin m))}
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ)) (Y : MomentDualSpace m I) (t : T) :
    adjointMomentOp S μ epsMu ε Tc Y t =
      inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) (momentFst Y) +
        inner ℝ (secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) (momentSnd Y) +
        ∑ i : I, signReal (ε i) * Tc i t * (momentConf Y).ofLp i := rfl

@[simp, grind =] lemma adjointMomentOp_apply {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (Y : MomentDualSpace m I) (t : T) :
    adjointMomentOp S μ epsMu ε Tc Y t =
      inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) (momentFst Y) +
        inner ℝ (secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) (momentSnd Y) +
        ∑ i : I, signReal (ε i) * Tc i t * (momentConf Y).ofLp i := rfl

@[simp] lemma adjointMomentOp_momentTriple_apply {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m))
    (y : EuclideanSpace ℝ I) (t : T) :
    adjointMomentOp S μ epsMu ε Tc (momentTriple Y₁ Y₂ y) t =
      inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) Y₁ +
        inner ℝ (secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) Y₂ +
        ∑ i : I, signReal (ε i) * Tc i t * y.ofLp i := rfl

/-- **Exact adjointness of `primalMomentOp` and `adjointMomentOp`**. -/
theorem radonPairing_adjointMomentOp_eq_inner {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (ν : RadonSignedMeasure T) (Y : MomentDualSpace m I) :
    radonPairing (adjointMomentOp S μ epsMu ε Tc Y) ν =
      inner ℝ (primalMomentOp S μ epsMu ε Tc ν) Y := by
  let g₁ : C(T, ℝ) :=
    ⟨fun t : T ↦ inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) (momentFst Y),
      ((continuous_firstMomentSymm S μ epsMu).comp continuous_subtype_val).inner continuous_const⟩
  let g₂ : C(T, ℝ) :=
    ⟨fun t : T ↦ inner ℝ (secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) (momentSnd Y),
      ((continuous_secondMomentSymm μ).comp continuous_subtype_val).inner continuous_const⟩
  let g₃ : C(T, ℝ) := ∑ i : I, (momentConf Y).ofLp i • (signReal (ε i) • Tc i)
  have hadj : adjointMomentOp S μ epsMu ε Tc Y = g₁ + g₂ + g₃ := by
    ext t; simp only [adjointMomentOp_apply, ContinuousMap.add_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, g₁, g₂, g₃]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : radonPairing g₁ ν =
      inner ℝ (momentFst (primalMomentOp S μ epsMu ε Tc ν)) (momentFst Y) :=
    (inner_radonIntegralSymm_eq_radonPairing _ _ ν (momentFst Y)).symm
  have h2 : radonPairing g₂ ν =
      inner ℝ (momentSnd (primalMomentOp S μ epsMu ε Tc ν)) (momentSnd Y) :=
    (inner_radonIntegralSymm_eq_radonPairing _ _ ν (momentSnd Y)).symm
  have h3 : radonPairing g₃ ν =
      inner ℝ (momentConf (primalMomentOp S μ epsMu ε Tc ν)) (momentConf Y) := by
    rw [PiLp.inner_apply, radonPairing_def, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      momentConf_primalMomentOp_apply, radonPairing_def]
  rw [inner_momentDualSpace, hadj, radonPairing_def, map_add, map_add, ← radonPairing_def,
    ← radonPairing_def, ← radonPairing_def, h1, h2, h3]

/-- Signed Radon measures separate continuous functions on any compact metric Borel space `K`. -/
theorem eq_of_forall_radonPairing_eq {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {f g : C(K, ℝ)}
    (h : ∀ ν : RadonSignedMeasure K, radonPairing f ν = radonPairing g ν) : f = g := by
  ext t; simpa [radonPairing_def] using h (RadonSignedMeasure.dirac t)

/-- **Uniqueness of the adjoint moment operator** against signed Radon measures on compact `T`. -/
theorem eq_adjointMomentOp_of_forall_radonPairing {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T]
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu : ℝ) (ε : I → ℝ) (Tc : I → C(T, ℝ)) (B' : MomentDualSpace m I →ₗ[ℝ] C(T, ℝ))
    (hAdj : ∀ (ν : RadonSignedMeasure T) (Y : MomentDualSpace m I),
      radonPairing (B' Y) ν = inner ℝ (primalMomentOp S μ epsMu ε Tc ν) Y) :
    B' = (adjointMomentOp S μ epsMu ε Tc).toLinearMap := by
  ext Y t
  have hY : B' Y = adjointMomentOp S μ epsMu ε Tc Y := eq_of_forall_radonPairing_eq fun ν ↦ by
    rw [hAdj ν Y, radonPairing_adjointMomentOp_eq_inner S μ epsMu ε Tc ν Y]
  exact congrArg (fun f : C(T, ℝ) ↦ f t) hY

/-- Product proper cone `𝕊^{m+1}_+ × 𝕊^m_+ × ℝ^I_+` inside `MomentDualSpace m I`. -/
def momentCone (m : ℕ) (I : Type*) [Fintype I] : ProperCone ℝ (MomentDualSpace m I) where
  carrier := {Y | momentFst Y ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
    momentSnd Y ∈ ProperCone.psdCone (Fin m) ∧ ∀ i : I, 0 ≤ (momentConf Y).ofLp i}
  add_mem' {X Y} hX hY := ⟨(ProperCone.psdCone (Fin m ⊕ Unit)).add_mem hX.1 hY.1,
    (ProperCone.psdCone (Fin m)).add_mem hX.2.1 hY.2.1, fun i ↦ add_nonneg (hX.2.2 i) (hY.2.2 i)⟩
  zero_mem' := ⟨(ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem,
    (ProperCone.psdCone (Fin m)).zero_mem, fun _ ↦ le_rfl⟩
  smul_mem' c {X} hX := ⟨(ProperCone.psdCone (Fin m ⊕ Unit)).smul_mem hX.1 c.2,
    (ProperCone.psdCone (Fin m)).smul_mem hX.2.1 c.2, fun i ↦ mul_nonneg c.2 (hX.2.2 i)⟩
  isClosed' := by
    let p₁ : MomentDualSpace m I →ₗ[ℝ] Matrix.SymmFrobenius (Fin m ⊕ Unit) :=
      { toFun := momentFst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let p₂ : MomentDualSpace m I →ₗ[ℝ] Matrix.SymmFrobenius (Fin m) :=
      { toFun := momentSnd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let p₃ (i : I) : MomentDualSpace m I →ₗ[ℝ] ℝ :=
      { toFun := fun Y ↦ (momentConf Y).ofLp i, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have heq : {Y : MomentDualSpace m I |
        momentFst Y ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
          momentSnd Y ∈ ProperCone.psdCone (Fin m) ∧ ∀ i : I, 0 ≤ (momentConf Y).ofLp i} =
      (p₁ ⁻¹' (ProperCone.psdCone (Fin m ⊕ Unit) : Set _)) ∩
        ((p₂ ⁻¹' (ProperCone.psdCone (Fin m) : Set _)) ∩ ⋂ i : I, p₃ i ⁻¹' Set.Ici 0) := by
      ext Y; exact ⟨fun h ↦ ⟨h.1, h.2.1, Set.mem_iInter.mpr h.2.2⟩,
        fun h ↦ ⟨h.1, h.2.1, fun i ↦ Set.mem_iInter.mp h.2.2 i⟩⟩
    rw [heq]
    exact ((ProperCone.psdCone (Fin m ⊕ Unit)).isClosed.preimage
      p₁.continuous_of_finiteDimensional).inter
      (((ProperCone.psdCone (Fin m)).isClosed.preimage p₂.continuous_of_finiteDimensional).inter
        (isClosed_iInter fun i ↦ isClosed_Ici.preimage (p₃ i).continuous_of_finiteDimensional))

@[simp, grind =] lemma mem_momentCone_iff {m : ℕ} {I : Type*} [Fintype I]
    {Y : MomentDualSpace m I} : Y ∈ momentCone m I ↔
    momentFst Y ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
      momentSnd Y ∈ ProperCone.psdCone (Fin m) ∧ ∀ i : I, 0 ≤ (momentConf Y).ofLp i := .rfl

/-- **Self-duality of `momentCone`**: `ProperCone.innerDual (momentCone m I) = momentCone m I`. -/
@[simp] theorem innerDual_momentCone (m : ℕ) (I : Type*) [Fintype I] :
    ProperCone.innerDual (momentCone m I : Set (MomentDualSpace m I)) = momentCone m I := by
  classical
  ext Y; rw [ProperCone.mem_innerDual, mem_momentCone_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, fun i ↦ ?_⟩, fun ⟨h1, h2, h3⟩ X ⟨hx1, hx2, hx3⟩ ↦ ?_⟩
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]; intro B hB
    have hB' := @h (momentTriple B 0 0) ⟨hB, (ProperCone.psdCone (Fin m)).zero_mem, fun _ ↦ le_rfl⟩
    rw [inner_momentDualSpace] at hB'; simpa [real_inner_comm] using hB'
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]; intro B hB
    have hB' := @h (momentTriple 0 B 0)
      ⟨(ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem, hB, fun _ ↦ le_rfl⟩
    rw [inner_momentDualSpace] at hB'; simpa [real_inner_comm] using hB'
  · let ei : EuclideanSpace ℝ I := WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i 1)
    have hei : ∀ j : I, 0 ≤ ei.ofLp j := fun j ↦ by
      change 0 ≤ Pi.single (M := fun _ ↦ ℝ) i 1 j
      simp only [Pi.single_apply]; split_ifs <;> norm_num
    have hi := @h (momentTriple 0 0 ei)
      ⟨(ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem, (ProperCone.psdCone (Fin m)).zero_mem, hei⟩
    rw [inner_momentDualSpace, momentFst_momentTriple, momentSnd_momentTriple,
      momentConf_momentTriple, inner_zero_left, inner_zero_left, zero_add, zero_add,
      PiLp.inner_apply] at hi
    simpa [ei, Pi.single_apply] using hi
  · rw [inner_momentDualSpace]
    have h_conf : 0 ≤ inner ℝ (momentConf X) (momentConf Y) := by
      rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (h3 i) (hx3 i)
    linarith [ProperCone.inner_nonneg_of_mem_psdCone hx1 h1,
      ProperCone.inner_nonneg_of_mem_psdCone hx2 h2]

/-- Conic right-hand side tuple `(0, -epsSigma • S, ε)` in `MomentDualSpace m I`. -/
def momentRhs {m : ℕ} {I : Type*} (S : Matrix.SymmFrobenius (Fin m))
    (epsSigma : ℝ) (ε : I → ℝ) : MomentDualSpace m I :=
  momentTriple 0 (-(epsSigma • S)) (WithLp.toLp 2 ε)

/-- Conic operator characterization of `IsPrimalMomentFeasible` on compact `T`. -/
theorem isPrimalMomentFeasible_iff_mem_momentCone {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {ε : I → ℝ} {Tc : I → C(T, ℝ)}
    (P : Measure T) [hFin : IsFiniteMeasure P] :
    IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P ↔
      primalMomentOp S μ epsMu ε Tc (RadonSignedMeasure.ofMeasure P) -
        momentRhs S epsSigma ε ∈ momentCone m I := by
  rw [isPrimalMomentFeasible_iff, mem_momentCone_iff, primalMomentOp_ofMeasure, momentRhs]
  simp only [momentFst_sub, momentSnd_sub, momentConf_sub, momentFst_momentTriple,
    momentSnd_momentTriple, momentConf_momentTriple, sub_zero, sub_neg_eq_add]
  exact ⟨fun ⟨_, hf, hs, hc⟩ ↦ ⟨hf, hs, fun i ↦ sub_nonneg.mpr (hc i)⟩,
    fun ⟨hf, hs, hc⟩ ↦ ⟨hFin, hf, hs, fun i ↦ sub_nonneg.mp (hc i)⟩⟩

end MomentOperators

/-! ### 3. Dual Semi-Infinite Semidefinite Program and Weak Duality -/

section DualProgramAndWeakDuality

/-- Dual objective value `(∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂` of the semi-infinite
semidefinite dual program. -/
def dualMomentObj {m : ℕ} {I : Type*} [Fintype I] (ε : I → ℝ) (epsSigma : ℝ)
    (S : Matrix.SymmFrobenius (Fin m)) (y : I → ℝ) (Y₂ : Matrix.SymmFrobenius (Fin m)) : ℝ :=
  (∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂

lemma dualMomentObj_def {m : ℕ} {I : Type*} [Fintype I] (ε : I → ℝ) (epsSigma : ℝ)
    (S : Matrix.SymmFrobenius (Fin m)) (y : I → ℝ) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    dualMomentObj ε epsSigma S y Y₂ = (∑ i : I, ε i * y i) - epsSigma * inner ℝ S Y₂ := rfl

/-- Dual objective expressed as the `MomentDualSpace` inner product against `momentRhs`. -/
theorem dualMomentObj_eq_inner_momentRhs {m : ℕ} {I : Type*} [Fintype I]
    (ε : I → ℝ) (epsSigma : ℝ) (S : Matrix.SymmFrobenius (Fin m))
    (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    dualMomentObj ε epsSigma S y Y₂ =
      inner ℝ (momentRhs S epsSigma ε) (momentTriple Y₁ Y₂ (WithLp.toLp 2 y)) := by
  rw [momentRhs, inner_momentTriple, inner_zero_left, zero_add, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply, dualMomentObj_def]
  have hsum : (∑ i : I, inner ℝ (ε i) (y i)) = ∑ i : I, ε i * y i :=
    Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hsum]; ring

/-- Continuous dual slack function `primalObjContinuous x Xc - adjointMomentOp S μ epsMu ε Tc Y`
in `C(T, ℝ)` associated to dual variables `(y, Y₁, Y₂)`. -/
def dualMomentSlack {m k : ℕ} {I : Type*} [Fintype I] {T : Set (EuclideanSpace ℝ (Fin m))}
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (ε : I → ℝ) (Tc : I → C(T, ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) : C(T, ℝ) :=
  primalObjContinuous x Xc - adjointMomentOp S μ epsMu ε Tc (momentTriple Y₁ Y₂ (WithLp.toLp 2 y))

lemma dualMomentSlack_def {m k : ℕ} {I : Type*} [Fintype I] {T : Set (EuclideanSpace ℝ (Fin m))}
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (ε : I → ℝ) (Tc : I → C(T, ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) :
    dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂ = primalObjContinuous x Xc -
      adjointMomentOp S μ epsMu ε Tc (momentTriple Y₁ Y₂ (WithLp.toLp 2 y)) := rfl

@[simp, grind =] lemma dualMomentSlack_apply {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ))
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) (t : T) :
    dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂ t = (∑ i : Fin k, x i * Xc i t) -
      inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) Y₁ -
      inner ℝ (secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) Y₂ -
      ∑ i : I, signReal (ε i) * Tc i t * y i := by
  rw [dualMomentSlack_def, ContinuousMap.sub_apply, primalObjContinuous_apply,
    adjointMomentOp_momentTriple_apply]; ring

/-- Pointwise formula for `dualMomentSlack` in terms of `posSecondMomentSymm μ t`. -/
theorem dualMomentSlack_apply_posSecondMoment {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ))
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) (y : I → ℝ)
    (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)) (Y₂ : Matrix.SymmFrobenius (Fin m)) (t : T) :
    dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂ t = (∑ i : Fin k, x i * Xc i t) -
      inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) Y₁ +
      inner ℝ (posSecondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) Y₂ -
      ∑ i : I, signReal (ε i) * Tc i t * y i := by
  rw [dualMomentSlack_apply, secondMomentSymm_eq_neg_posSecondMomentSymm, inner_neg_left,
    sub_neg_eq_add]

/-- Dual feasibility predicate for `(y, Y₁, Y₂)`: `Y₁ ∈ psdCone (Fin m ⊕ Unit)`,
`Y₂ ∈ psdCone (Fin m)`, `∀ i, 0 ≤ y i`, and `0 ≤ dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂`. -/
def IsDualMomentFeasible {m k : ℕ} {I : Type*} [Fintype I]
    (T : Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ))
    (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (d : (I → ℝ) × Matrix.SymmFrobenius (Fin m ⊕ Unit) × Matrix.SymmFrobenius (Fin m)) : Prop :=
  d.2.1 ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ d.2.2 ∈ ProperCone.psdCone (Fin m) ∧
    (∀ i : I, 0 ≤ d.1 i) ∧ 0 ≤ dualMomentSlack S μ epsMu x Xc ε Tc d.1 d.2.1 d.2.2

lemma isDualMomentFeasible_def {m k : ℕ} {I : Type*} [Fintype I]
    (T : Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ))
    (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (d : (I → ℝ) × Matrix.SymmFrobenius (Fin m ⊕ Unit) × Matrix.SymmFrobenius (Fin m)) :
    IsDualMomentFeasible T S μ epsMu x Xc ε Tc d = (d.2.1 ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
      d.2.2 ∈ ProperCone.psdCone (Fin m) ∧ (∀ i : I, 0 ≤ d.1 i) ∧
      0 ≤ dualMomentSlack S μ epsMu x Xc ε Tc d.1 d.2.1 d.2.2) := rfl

@[simp, grind =] lemma isDualMomentFeasible_iff {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu : ℝ} {x : Fin k → ℝ} {Xc : Fin k → C(T, ℝ)}
    {ε : I → ℝ} {Tc : I → C(T, ℝ)}
    {d : (I → ℝ) × Matrix.SymmFrobenius (Fin m ⊕ Unit) × Matrix.SymmFrobenius (Fin m)} :
    IsDualMomentFeasible T S μ epsMu x Xc ε Tc d ↔ d.2.1 ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧
      d.2.2 ∈ ProperCone.psdCone (Fin m) ∧ (∀ i : I, 0 ≤ d.1 i) ∧
      0 ≤ dualMomentSlack S μ epsMu x Xc ε Tc d.1 d.2.1 d.2.2 := .rfl

/-- Dual feasible set `{d | IsDualMomentFeasible T S μ epsMu x Xc ε Tc d}`. -/
def dualMomentFeasibleSet {m k : ℕ} {I : Type*} [Fintype I]
    (T : Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ))
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) :
    Set ((I → ℝ) × Matrix.SymmFrobenius (Fin m ⊕ Unit) × Matrix.SymmFrobenius (Fin m)) :=
  {d | IsDualMomentFeasible T S μ epsMu x Xc ε Tc d}

lemma dualMomentFeasibleSet_def {m k : ℕ} {I : Type*} [Fintype I]
    (T : Set (EuclideanSpace ℝ (Fin m))) (S : Matrix.SymmFrobenius (Fin m))
    (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ))
    (ε : I → ℝ) (Tc : I → C(T, ℝ)) : dualMomentFeasibleSet T S μ epsMu x Xc ε Tc =
    {d | IsDualMomentFeasible T S μ epsMu x Xc ε Tc d} := rfl

@[simp, grind =] lemma mem_dualMomentFeasibleSet_iff {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu : ℝ} {x : Fin k → ℝ} {Xc : Fin k → C(T, ℝ)}
    {ε : I → ℝ} {Tc : I → C(T, ℝ)}
    {d : (I → ℝ) × Matrix.SymmFrobenius (Fin m ⊕ Unit) × Matrix.SymmFrobenius (Fin m)} :
    d ∈ dualMomentFeasibleSet T S μ epsMu x Xc ε Tc ↔
      IsDualMomentFeasible T S μ epsMu x Xc ε Tc d := .rfl

/-- **Continuous primal–dual weak duality**: on compact `T`, every primal-feasible measure `P` and
every dual-feasible tuple `(y, Y₁, Y₂)` satisfy
`dualMomentObj ε epsSigma S y Y₂ ≤ primalMomentObj x Xc P`. -/
theorem dualMomentObj_le_primalMomentObj {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma : ℝ} {x : Fin k → ℝ} {Xc : Fin k → C(T, ℝ)}
    {ε : I → ℝ} {Tc : I → C(T, ℝ)} {P : Measure T}
    (hP : IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P)
    {y : I → ℝ} {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hD : IsDualMomentFeasible T S μ epsMu x Xc ε Tc (y, Y₁, Y₂)) :
    dualMomentObj ε epsSigma S y Y₂ ≤ primalMomentObj x Xc P := by
  let _ : IsFiniteMeasure P := hP.1
  let Y : MomentDualSpace m I := momentTriple Y₁ Y₂ (WithLp.toLp 2 y)
  have hY_dual : Y ∈ ProperCone.innerDual (momentCone m I : Set (MomentDualSpace m I)) := by
    rw [innerDual_momentCone]; exact ⟨hD.1, hD.2.1, hD.2.2.1⟩
  have hinner_nonneg := ProperCone.mem_innerDual.mp hY_dual
    ((isPrimalMomentFeasible_iff_mem_momentCone P).mp hP)
  rw [inner_sub_left, ← dualMomentObj_eq_inner_momentRhs,
    ← radonPairing_adjointMomentOp_eq_inner] at hinner_nonneg
  have hslack_nonneg : 0 ≤ radonPairing (dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂)
      (RadonSignedMeasure.ofMeasure P) := by
    rw [radonPairing_ofMeasure]; exact integral_nonneg fun t ↦ hD.2.2.2 t
  rw [dualMomentSlack_def, radonPairing_def, map_sub, ← radonPairing_def, ← radonPairing_def,
    radonPairing_primalObjContinuous_eq] at hslack_nonneg
  linarith

/-- **Direct unapproximated indicator weak duality**: on compact `T`, if `(y, Y₁, Y₂)` belongs to
the dual cones with `b ≤ dualMomentObj ε epsSigma S y Y₂` and satisfies the pointwise
unapproximated indicator inequality on `T`, then `b ≤ ∑ i, x i * P.real (X i)` holds for every
measure `P` in `trueMomentAmbiguitySet T S μ epsMu epsSigma ε TSet`. -/
theorem trueSimpleDRO_of_pointwise_dual_ineq {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] {S : Matrix.SymmFrobenius (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {epsMu epsSigma b : ℝ} {x : Fin k → ℝ} {X : Fin k → Set T}
    {ε : I → ℝ} {TSet : I → Set T} (hX : ∀ i, MeasurableSet (X i))
    (hTSet : ∀ i, MeasurableSet (TSet i)) {y : I → ℝ}
    {Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit)} {Y₂ : Matrix.SymmFrobenius (Fin m)}
    (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit)) (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m))
    (hy : ∀ i : I, 0 ≤ y i) (hObj : b ≤ dualMomentObj ε epsSigma S y Y₂)
    (hPt : ∀ t : T, 0 ≤ simpleFunc x X t -
      inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) Y₁ +
      inner ℝ (posSecondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) Y₂ -
      ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t * y i) :
    IsSimpleDROFeasible b (trueMomentAmbiguitySet T S μ epsMu epsSigma ε TSet) X x := by
  rw [isSimpleDROFeasible_iff]; intro P hP; let _ : IsFiniteMeasure P := hP.1
  let m₁ : T → ℝ := fun t ↦ inner ℝ (firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m))) Y₁
  let m₂ : T → ℝ := fun t ↦ inner ℝ (secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) Y₂
  let cSum : T → ℝ := fun t ↦ ∑ i : I, signReal (ε i) * (TSet i).indicator 1 t * y i
  have hm₁_int : Integrable m₁ P :=
    (((continuous_firstMomentSymm S μ epsMu).comp continuous_subtype_val).inner
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace m₁)
  have hm₂_int : Integrable m₂ P :=
    (((continuous_secondMomentSymm μ).comp continuous_subtype_val).inner
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace m₂)
  have hc_int_i (i : I) :
      Integrable (fun t : T ↦ signReal (ε i) * (TSet i).indicator (1 : T → ℝ) t * y i) P :=
    (((integrable_const (1 : ℝ)).indicator (hTSet i)).const_mul (signReal (ε i))).mul_const (y i)
  have hc_int : Integrable cSum P := integrable_finsetSum Finset.univ fun i _ ↦ hc_int_i i
  have hle_pt : ∀ t : T, (m₁ + m₂) t + cSum t ≤ simpleFunc x X t := fun t ↦ by
    change m₁ t + m₂ t + cSum t ≤ simpleFunc x X t
    have hm₂_eq : m₂ t = -inner ℝ (posSecondMomentSymm μ (t : EuclideanSpace ℝ (Fin m))) Y₂ := by
      dsimp [m₂]; rw [secondMomentSymm_eq_neg_posSecondMomentSymm, inner_neg_left]
    linarith [hPt t]
  have hint_le : ∫ t : T, (m₁ + m₂) t + cSum t ∂P ≤ ∫ t : T, simpleFunc x X t ∂P :=
    integral_mono ((hm₁_int.add hm₂_int).add hc_int) (integrable_simpleFunc P x X hX) hle_pt
  have h12 : ∫ t : T, (m₁ + m₂) t ∂P = ∫ t : T, m₁ t ∂P + ∫ t : T, m₂ t ∂P :=
    integral_add hm₁_int hm₂_int
  rw [integral_add (hm₁_int.add hm₂_int) hc_int, h12,
    integral_simpleFunc_eq_sum P x X hX] at hint_le
  have hm₁_val : ∫ t : T, m₁ t ∂P =
      inner ℝ (∫ t : T, firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)) ∂P) Y₁ := by
    simpa [radonPairing_ofMeasure, m₁] using (inner_radonIntegralSymm_eq_radonPairing
      (fun t : T ↦ firstMomentSymm S μ epsMu (t : EuclideanSpace ℝ (Fin m)))
      ((continuous_firstMomentSymm S μ epsMu).comp continuous_subtype_val)
      (RadonSignedMeasure.ofMeasure P) Y₁).symm
  have hm₂_val : ∫ t : T, m₂ t ∂P =
      inner ℝ (∫ t : T, secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)) ∂P) Y₂ := by
    simpa [radonPairing_ofMeasure, m₂] using (inner_radonIntegralSymm_eq_radonPairing
      (fun t : T ↦ secondMomentSymm μ (t : EuclideanSpace ℝ (Fin m)))
      ((continuous_secondMomentSymm μ).comp continuous_subtype_val)
      (RadonSignedMeasure.ofMeasure P) Y₂).symm
  have hc_val : ∫ t : T, cSum t ∂P = ∑ i : I, signReal (ε i) * P.real (TSet i) * y i := by
    dsimp [cSum]; rw [integral_finsetSum Finset.univ fun i _ ↦ hc_int_i i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, integral_indicator_one (hTSet i)]
  rw [hm₁_val, hm₂_val, hc_val] at hint_le
  have h1_nn := ProperCone.inner_nonneg_of_mem_psdCone hP.2.1 hY₁
  have h2_nn := ProperCone.inner_nonneg_of_mem_psdCone hP.2.2.1 hY₂
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h2_nn
  have h3_le : ∑ i : I, ε i * y i ≤ ∑ i : I, signReal (ε i) * P.real (TSet i) * y i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hP.2.2.2 i) (hy i)
  rw [dualMomentObj_def] at hObj; linarith

end DualProgramAndWeakDuality

/-! ### 4. Gaussian Compact-Support Discrepancy Witness -/

section GaussianErratum

/-- Every non-degenerate real Gaussian probability measure `gaussianReal μ v` (`v ≠ 0`) assigns
strictly positive measure to the complement of any compact subset `K ⊆ ℝ` and strictly less than
unit real mass to `K`. -/
theorem gaussianReal_compl_pos_of_isCompact {K : Set ℝ} (hK : IsCompact K)
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < gaussianReal μ v Kᶜ ∧ (gaussianReal μ v).real K < 1 := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0; let M : ℝ := max R 0
  have hsub : Set.Ioo (M + 1) (M + 2) ⊆ Kᶜ := fun z hz hzK ↦ by
    have hzB := hKR hzK; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hzB
    linarith [le_max_left R 0, le_max_right R 0, hz.1, le_abs_self z]
  have hne0 : gaussianReal μ v Kᶜ ≠ 0 := fun h0 ↦ by
    have hvol0 : volume Kᶜ = 0 := gaussianReal_absolutelyContinuous' μ hv h0
    have hIoo0 : volume (Set.Ioo (M + 1) (M + 2)) = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq hvol0) zero_le
    rw [Real.volume_Ioo] at hIoo0
    exact (ENNReal.ofReal_pos.mpr (by linarith : (0 : ℝ) < (M + 2) - (M + 1))).ne' hIoo0
  have hpos : 0 < gaussianReal μ v Kᶜ := pos_iff_ne_zero.mpr hne0
  have hreal_compl_pos : 0 < (gaussianReal μ v).real Kᶜ :=
    ENNReal.toReal_pos_iff.mpr ⟨hpos, measure_lt_top _ _⟩
  have hsum : (gaussianReal μ v).real K + (gaussianReal μ v).real Kᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hK.isClosed.measurableSet.compl,
      Set.union_compl_self, probReal_univ]
  exact ⟨hpos, by linarith⟩

/-- Canonical one-dimensional linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
def realToEuclideanFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 fun _ ↦ r
  invFun x := x.ofLp 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' r := by
    change ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1))‖ = ‖r‖
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- **Counterexample to non-degenerate Gaussian feasibility on compact `T`**: for any compact set
`T : Set (EuclideanSpace ℝ (Fin 1))`, nominal mean `μ : EuclideanSpace ℝ (Fin 1)`, and nonzero
variance `v : ℝ≥0` (`v ≠ 0`), pushing `gaussianReal (μ.ofLp 0) v` forward along
`realToEuclideanFinOne` yields a strictly positive probability measure `P` (`∀ U, IsOpen U →
U.Nonempty → 0 < P U`), yet `0 < P Tᶜ` and its subtype restriction `Measure.comap Subtype.val P`
on `T` violates `IsPrimalMomentFeasible` whenever `(Tc i₂ = 1, ε i₂ = 1)` is present. -/
theorem erratum_gaussian_not_supported_on_compact
    (T : Set (EuclideanSpace ℝ (Fin 1))) (hT : IsCompact T)
    (S : Matrix.SymmFrobenius (Fin 1)) (μ : EuclideanSpace ℝ (Fin 1))
    (epsMu epsSigma : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {I : Type*} (ε : I → ℝ) (Tc : I → C(T, ℝ)) {i₂ : I} (hT₂ : Tc i₂ = 1) (hε₂ : ε i₂ = 1) :
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      Measure.map realToEuclideanFinOne (gaussianReal (μ.ofLp 0) v)
    IsProbabilityMeasure P ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → U.Nonempty → 0 < P U) ∧ 0 < P Tᶜ ∧
      ¬ IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc (Measure.comap Subtype.val P) := by
  let e := realToEuclideanFinOne
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.map e (gaussianReal (μ.ofLp 0) v)
  have he_meas : MeasurableEmbedding e := e.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hP_prob : IsProbabilityMeasure P := ⟨by rw [he_meas.map_apply, Set.preimage_univ,
    measure_univ]⟩
  have hP_open : ∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → U.Nonempty → 0 < P U := by
    intro U hU ⟨x₀, hx₀⟩; rw [he_meas.map_apply]
    have hU' : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
    have hne' : (e ⁻¹' U).Nonempty := ⟨e.symm x₀, by simp [hx₀]⟩
    by_contra hle; push Not at hle
    have h0 : gaussianReal (μ.ofLp 0) v (e ⁻¹' U) = 0 := le_antisymm hle zero_le
    exact hU'.measure_ne_zero volume hne' (gaussianReal_absolutelyContinuous' (μ.ofLp 0) hv h0)
  have hK : IsCompact (e ⁻¹' T) := e.toHomeomorph.isCompact_preimage.mpr hT
  obtain ⟨hpos_compl, hlt_one⟩ := gaussianReal_compl_pos_of_isCompact hK (μ.ofLp 0) hv
  have hPTc : 0 < P Tᶜ := by rw [he_meas.map_apply]; exact hpos_compl
  have hnot_feas :
      ¬ IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc (Measure.comap Subtype.val P) := by
    intro hfeas; have hc₂ := hfeas.2.2.2 i₂
    rw [hT₂, hε₂, signReal_of_pos zero_lt_one] at hc₂
    simp only [ContinuousMap.one_apply, mul_one, integral_const, smul_eq_mul] at hc₂
    have hcomap_univ :
        (Measure.comap (Subtype.val : T → EuclideanSpace ℝ (Fin 1)) P).real (Set.univ : Set T) =
          (gaussianReal (μ.ofLp 0) v).real (e ⁻¹' T) := by
      rw [measureReal_def, Measure.comap_apply (Subtype.val : T → EuclideanSpace ℝ (Fin 1))
        Subtype.val_injective (fun _ hs ↦ hT.isClosed.measurableSet.subtype_image hs) P
        MeasurableSet.univ, Subtype.coe_image_univ, he_meas.map_apply, ← measureReal_def]
    linarith
  exact ⟨hP_prob, hP_open, hPTc, hnot_feas⟩

end GaussianErratum

/-! ### 5. Dual Slater Strict Feasibility, Strong Conic Duality, and Primal Attainment -/

section StrongDuality

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

private lemma nonneg_slope_of_forall_pos {c b : ℝ}
    (h : ∀ s : ℝ, 0 < s → 0 ≤ c + s * b) : 0 ≤ b := by
  by_contra hb; push Not at hb
  have hnb : 0 < -b := neg_pos.mpr hb
  let s : ℝ := (|c| + 1) / (-b)
  have hs : 0 < s := div_pos (by positivity) hnb
  have hmul : s * (-b) = |c| + 1 := div_mul_cancel₀ (|c| + 1) hnb.ne'
  rw [mul_neg] at hmul
  linarith [h s hs, le_abs_self c]

private lemma isOpen_strictPosContinuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    IsOpen {g : C(K, ℝ) | ∀ t : K, 0 < g t} := by
  rw [Metric.isOpen_iff]; intro g hg
  by_cases hne : Nonempty K
  · obtain ⟨t₀, _, ht₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
    have hm₀ : 0 < g t₀ := hg t₀
    refine ⟨g t₀ / 2, half_pos hm₀, fun h hh t ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hh
    have hdiff : |h t - g t| ≤ ‖h - g‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (h - g) t
    have hmin : g t₀ ≤ g t := ht₀ (Set.mem_univ t)
    linarith [(abs_le.mp hdiff).1]
  · exact ⟨1, zero_lt_one, fun _ _ t ↦ False.elim (hne ⟨t⟩)⟩

/-- **Dual Slater strict feasibility**: on compact nonempty `T`, whenever there exists `y₀ ≥ 0`
making `t ↦ ∑ i, -(signReal (ε i) * Tc i t) * y₀ i` strictly positive on `T`, there exists `y ≥ 0`
with `1 ≤ dualMomentSlack S μ epsMu x Xc ε Tc y 0 0` (so `(y, 0, 0)` is strictly dual feasible). -/
theorem exists_strict_dualMomentFeasible {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] [Nonempty T]
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m)) (epsMu : ℝ)
    (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (hSlater : ∃ y₀ : I → ℝ, (∀ i, 0 ≤ y₀ i) ∧
      ∀ t : T, 0 < ∑ i : I, -(signReal (ε i) * Tc i t) * y₀ i) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (1 : C(T, ℝ)) ≤ dualMomentSlack S μ epsMu x Xc ε Tc y 0 0 ∧
      IsDualMomentFeasible T S μ epsMu x Xc ε Tc (y, 0, 0) := by
  obtain ⟨y₀, hy₀_nn, hy₀_pos⟩ := hSlater
  let q : C(T, ℝ) := ∑ i : I, (-signReal (ε i) * y₀ i) • Tc i
  have hq_apply (t : T) : q t = ∑ i : I, -(signReal (ε i) * Tc i t) * y₀ i := by
    simp only [q, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty q.continuous.continuousOn
  have hqt₀_pos : 0 < q t₀ := by rw [hq_apply]; exact hy₀_pos t₀
  let objC : C(T, ℝ) := primalObjContinuous x Xc
  let M : ℝ := (‖objC‖ + 1) / q t₀
  have hM_pos : 0 < M := div_pos (by positivity) hqt₀_pos
  let y : I → ℝ := M • y₀
  have hy_nn : ∀ i : I, 0 ≤ y i := fun i ↦ mul_nonneg hM_pos.le (hy₀_nn i)
  have hslack_ge_one : (1 : C(T, ℝ)) ≤ dualMomentSlack S μ epsMu x Xc ε Tc y 0 0 := by
    intro t; change (1 : C(T, ℝ)) t ≤ dualMomentSlack S μ epsMu x Xc ε Tc y 0 0 t
    rw [ContinuousMap.one_apply, dualMomentSlack_apply, inner_zero_right, inner_zero_right,
      sub_zero, sub_zero]
    have hsum_eq : -(∑ i : I, signReal (ε i) * Tc i t * y i) = M * q t := by
      rw [hq_apply, Finset.mul_sum]
      simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hq_ge : q t₀ ≤ q t := ht₀ (Set.mem_univ t)
    have hMq_ge : ‖objC‖ + 1 ≤ M * q t :=
      (div_mul_cancel₀ (‖objC‖ + 1) hqt₀_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hq_ge hM_pos.le)
    have habs : |objC t| ≤ ‖objC‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm objC t
    have hobj_ge : -‖objC‖ ≤ ∑ i : Fin k, x i * Xc i t := by
      rw [← primalObjContinuous_apply]; linarith [(abs_le.mp habs).1]
    linarith
  exact ⟨y, hy_nn, hslack_ge_one, (ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem,
    (ProperCone.psdCone (Fin m)).zero_mem, hy_nn, fun t ↦ zero_le_one.trans (hslack_ge_one t)⟩

/-- Whenever `(Tc, ε)` contains an index `i₁ : I` with `Tc i₁ = 1` and `ε i₁ < 0` (such as
`Tc i₁ = 1`, `ε i₁ = -1`), the strict Dual Slater direction condition holds automatically. -/
theorem hasDualSlaterDir_of_neg_unit_confidence {m : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} {ε : I → ℝ} {Tc : I → C(T, ℝ)}
    {i₁ : I} (hT₁ : Tc i₁ = 1) (hε₁ : ε i₁ < 0) :
    ∃ y₀ : I → ℝ, (∀ i, 0 ≤ y₀ i) ∧ ∀ t : T, 0 < ∑ i : I, -(signReal (ε i) * Tc i t) * y₀ i := by
  classical
  refine ⟨Pi.single i₁ 1, fun i ↦ ?_, fun t ↦ ?_⟩
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · rw [Finset.sum_eq_single i₁]
    · rw [Pi.single_eq_same, hT₁, signReal_of_neg hε₁, ContinuousMap.one_apply]; norm_num
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, mul_zero]
    · exact fun hi₁ ↦ False.elim (hi₁ (Finset.mem_univ i₁))

/-- Core Hahn–Banach and compact Riesz–Markov–Kakutani separation lemma: if no strictly feasible
dual tuple `(y, Y₁, Y₂)` achieves `r < dualMomentObj ε epsSigma S y Y₂`, then there exists a
primal-feasible measure `P : Measure T` achieving `primalMomentObj x Xc P ≤ r`. -/
private theorem exists_primalFeasible_obj_le_of_forall_strict_dual {m k : ℕ} {I : Type*}
    [Fintype I] {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] [Nonempty T]
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu epsSigma : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (hSlater : ∃ y₀ : I → ℝ, (∀ i, 0 ≤ y₀ i) ∧
      ∀ t : T, 0 < ∑ i : I, -(signReal (ε i) * Tc i t) * y₀ i) (r : ℝ)
    (hNoStrictDual : ∀ (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
        (Y₂ : Matrix.SymmFrobenius (Fin m)),
      Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) → Y₂ ∈ ProperCone.psdCone (Fin m) →
      (∀ i, 0 ≤ y i) → (∀ t : T, 0 < dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂ t) →
      dualMomentObj ε epsSigma S y Y₂ ≤ r) :
    ∃ P : Measure T, IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P ∧
      primalMomentObj x Xc P ≤ r := by
  classical
  let U : Set (C(T, ℝ) × ℝ) := {g : C(T, ℝ) | ∀ t : T, 0 < g t} ×ˢ Set.Ioi r
  let W : Set (C(T, ℝ) × ℝ) :=
    {w | ∃ (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
        (Y₂ : Matrix.SymmFrobenius (Fin m)),
      Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit) ∧ Y₂ ∈ ProperCone.psdCone (Fin m) ∧
      (∀ i : I, 0 ≤ y i) ∧
      w = (dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂, dualMomentObj ε epsSigma S y Y₂)}
  have hU_open : IsOpen U := isOpen_strictPosContinuousMap.prod isOpen_Ioi
  have hU_conv : Convex ℝ U := by
    refine Convex.prod ?_ (convex_Ioi r)
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab t
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [hg₂ t]
    · linarith [mul_pos ha' (hg₁ t), mul_nonneg hb (hg₂ t).le]
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨y₁, A₁, B₁, hA₁, hB₁, hy₁, rfl⟩ _ ⟨y₂, A₂, B₂, hA₂, hB₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, a • A₁ + b • A₂, a • B₁ + b • B₂,
      (ProperCone.psdCone (Fin m ⊕ Unit)).convex hA₁ hA₂ ha hb hab,
      (ProperCone.psdCone (Fin m)).convex hB₁ hB₂ ha hb hab,
      fun i ↦ add_nonneg (mul_nonneg ha (hy₁ i)) (mul_nonneg hb (hy₂ i)), ?_⟩
    ext t
    · simp only [Prod.fst_add, Prod.smul_fst, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, dualMomentSlack_apply, Pi.add_apply, Pi.smul_apply, inner_add_right,
        inner_smul_right]
      have hobj : ∑ i : Fin k, x i * Xc i t = (a + b) * ∑ i : Fin k, x i * Xc i t := by
        rw [hab, one_mul]
      have hconf : (∑ i : I, signReal (ε i) * Tc i t * (a * y₁ i + b * y₂ i)) =
          a * (∑ i : I, signReal (ε i) * Tc i t * y₁ i) +
            b * (∑ i : I, signReal (ε i) * Tc i t * y₂ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hconf]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, dualMomentObj_def, Pi.add_apply,
        Pi.smul_apply, inner_add_right, inner_smul_right]
      have hsum : (∑ i : I, ε i * (a * y₁ i + b * y₂ i)) =
          a * (∑ i : I, ε i * y₁ i) + b * (∑ i : I, ε i * y₂ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; ring
  have hDisj : Disjoint U W := by
    rw [Set.disjoint_left]; rintro w ⟨hg, hα⟩ ⟨y, Y₁, Y₂, hY₁, hY₂, hy, rfl⟩
    exact not_lt_of_ge (hNoStrictDual y Y₁ Y₂ hY₁ hY₂ hy hg) hα
  obtain ⟨f, u, hfU, hfW⟩ := geometric_hahn_banach_open hU_conv hU_open hW_conv hDisj
  let L : C(T, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ -f (g, 0)
      map_add' := fun g₁ g₂ ↦ by
        have hp : (g₁ + g₂, (0 : ℝ)) = (g₁, 0) + (g₂, 0) := by ext <;> simp
        rw [hp, map_add]; ring
      map_smul' := fun c g ↦ by
        have hp : (c • g, (0 : ℝ)) = c • (g, (0 : ℝ)) := by ext <;> simp
        simp only [hp, map_smul, RingHom.id_apply, smul_eq_mul]; ring }
  let γ : ℝ := -f (0, 1); let v : ℝ := -u
  have hf_decomp (g : C(T, ℝ)) (α : ℝ) : -f (g, α) = L g + γ * α := by
    have hpair : (g, α) = (g, (0 : ℝ)) + α • ((0 : C(T, ℝ)), (1 : ℝ)) := by ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul]; dsimp [L, γ]; ring
  have hU_sep (g : C(T, ℝ)) (α : ℝ) (hg : ∀ t : T, 0 < g t) (hα : r < α) : v < L g + γ * α := by
    have hneg : v < -f (g, α) := neg_lt_neg (hfU (g, α) ⟨hg, hα⟩); rwa [hf_decomp] at hneg
  have hW_sep (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
      (Y₂ : Matrix.SymmFrobenius (Fin m)) (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit))
      (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m)) (hy : ∀ i : I, 0 ≤ y i) :
      L (dualMomentSlack S μ epsMu x Xc ε Tc y Y₁ Y₂) +
        γ * dualMomentObj ε epsSigma S y Y₂ ≤ v := by
    have hneg := neg_le_neg (hfW _ ⟨y, Y₁, Y₂, hY₁, hY₂, hy, rfl⟩); rwa [hf_decomp] at hneg
  let objC : C(T, ℝ) := primalObjContinuous x Xc
  have hslack_zero : dualMomentSlack S μ epsMu x Xc ε Tc 0 0 0 = objC := by
    ext t; simp [dualMomentSlack_apply, objC]
  have hobj_zero : dualMomentObj ε epsSigma S 0 0 = 0 := by simp [dualMomentObj_def]
  have hW_zero : L objC ≤ v := by
    have h0 := hW_sep 0 0 0 (ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem
      (ProperCone.psdCone (Fin m)).zero_mem (fun _ ↦ le_rfl)
    rwa [hslack_zero, hobj_zero, mul_zero, add_zero] at h0
  have hL_nonneg : ∀ h : C(T, ℝ), 0 ≤ h → 0 ≤ L h := fun h hh ↦
    nonneg_slope_of_forall_pos (c := L 1 + γ * (r + 1) - v) fun s hs ↦ by
      have hpos : ∀ t : T, 0 < ((1 : C(T, ℝ)) + s • h) t := fun t ↦ by
        simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
          smul_eq_mul]
        have hht : 0 ≤ h t := hh t; linarith [mul_nonneg hs.le hht]
      have hlt := hU_sep (1 + s • h) (r + 1) hpos (by linarith)
      rw [map_add, map_smul, smul_eq_mul] at hlt; linarith
  have hγ_nonneg : 0 ≤ γ := nonneg_slope_of_forall_pos (c := L 1 + γ * (r + 1) - v) fun s hs ↦ by
    linarith [hU_sep 1 (r + 1 + s) (fun _ ↦ zero_lt_one) (by linarith)]
  have hv_le : v ≤ γ * r := by
    have hdiff : 0 ≤ γ * r - v := nonneg_of_forall_pos_add_mul_nonneg (b := L 1 + γ) fun δ hδ ↦ by
      have hlt := hU_sep (δ • 1) (r + δ) (fun _ ↦ by simp [hδ]) (by linarith)
      rw [map_smul, smul_eq_mul] at hlt; linarith
    linarith
  have hcone_ineq (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
      (Y₂ : Matrix.SymmFrobenius (Fin m)) (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit))
      (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m)) (hy : ∀ i : I, 0 ≤ y i) :
      γ * dualMomentObj ε epsSigma S y Y₂ ≤
        L (adjointMomentOp S μ epsMu ε Tc (momentTriple Y₁ Y₂ (WithLp.toLp 2 y))) := by
    have hnn : 0 ≤ L (adjointMomentOp S μ epsMu ε Tc (momentTriple Y₁ Y₂ (WithLp.toLp 2 y))) -
        γ * dualMomentObj ε epsSigma S y Y₂ :=
      nonneg_slope_of_forall_pos (c := γ * r - L objC) fun s hs ↦ by
        have hs_w := hW_sep (s • y) (s • Y₁) (s • Y₂)
          ((ProperCone.psdCone (Fin m ⊕ Unit)).smul_mem hY₁ hs.le)
          ((ProperCone.psdCone (Fin m)).smul_mem hY₂ hs.le) (fun i ↦ mul_nonneg hs.le (hy i))
        have hslack_s : dualMomentSlack S μ epsMu x Xc ε Tc (s • y) (s • Y₁) (s • Y₂) =
            objC - s • adjointMomentOp S μ epsMu ε Tc (momentTriple Y₁ Y₂ (WithLp.toLp 2 y)) := by
          ext t; simp only [dualMomentSlack_apply, ContinuousMap.sub_apply,
            ContinuousMap.smul_apply, adjointMomentOp_momentTriple_apply, Pi.smul_apply,
            smul_eq_mul, inner_smul_right, objC, primalObjContinuous_apply]
          have hsum : (∑ i : I, signReal (ε i) * Tc i t * (s * y i)) =
              s * ∑ i : I, signReal (ε i) * Tc i t * y i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum]; ring
        have hobj_s : dualMomentObj ε epsSigma S (s • y) (s • Y₂) =
            s * dualMomentObj ε epsSigma S y Y₂ := by
          simp only [dualMomentObj_def, Pi.smul_apply, smul_eq_mul, inner_smul_right]
          have hsum : (∑ i : I, ε i * (s * y i)) = s * ∑ i : I, ε i * y i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum]; ring
        rw [hslack_s, hobj_s, map_sub, map_smul, smul_eq_mul] at hs_w; linarith [hv_le]
    linarith
  have hγ_pos : 0 < γ := by
    rcases hγ_nonneg.eq_or_lt with hγ0 | hγ_pos
    · exfalso
      obtain ⟨y_sl, hy_sl, hslack_sl, _⟩ :=
        exists_strict_dualMomentFeasible S μ epsMu x Xc ε Tc hSlater
      have h1_le_sl : L 1 ≤ L (dualMomentSlack S μ epsMu x Xc ε Tc y_sl 0 0) := by
        have hdiff_nn : 0 ≤ dualMomentSlack S μ epsMu x Xc ε Tc y_sl 0 0 - 1 :=
          fun t ↦ sub_nonneg.mpr (hslack_sl t)
        linarith [hL_nonneg _ hdiff_nn, map_sub L (dualMomentSlack S μ epsMu x Xc ε Tc y_sl 0 0) 1]
      have hsl_le_v := hW_sep y_sl 0 0 (ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem
        (ProperCone.psdCone (Fin m)).zero_mem hy_sl
      rw [← hγ0, zero_mul, add_zero] at hsl_le_v
      have hv_nonpos : v ≤ 0 := by rw [← hγ0, zero_mul] at hv_le; exact hv_le
      have hL1_zero : L 1 = 0 := le_antisymm (by linarith) (hL_nonneg 1 fun _ ↦ zero_le_one)
      have hL_zero (g : C(T, ℝ)) : L g = 0 := by
        have habs (t : T) : |g t| ≤ ‖g‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm g t
        have hg_upper : 0 ≤ ‖g‖ • (1 : C(T, ℝ)) - g := fun t ↦ by
          change 0 ≤ ‖g‖ * 1 - g t; linarith [(abs_le.mp (habs t)).2]
        have hg_lower : 0 ≤ ‖g‖ • (1 : C(T, ℝ)) + g := fun t ↦ by
          change 0 ≤ ‖g‖ * 1 + g t; linarith [(abs_le.mp (habs t)).1]
        have hu1 := hL_nonneg _ hg_upper; have hl1 := hL_nonneg _ hg_lower
        rw [map_sub, map_smul, smul_eq_mul, hL1_zero, mul_zero, zero_sub] at hu1
        rw [map_add, map_smul, smul_eq_mul, hL1_zero, mul_zero, zero_add] at hl1; linarith
      have hlt_zero := hU_sep 1 (r + 1) (fun _ ↦ zero_lt_one) (by linarith)
      rw [hL1_zero, ← hγ0, zero_mul, add_zero] at hlt_zero
      rw [hL_zero objC] at hW_zero; linarith
    · exact hγ_pos
  obtain ⟨P, _, hP_int⟩ := LinearMap.exists_regular_integral_eq (γ⁻¹ • L)
    (fun h hh ↦ mul_nonneg (inv_nonneg.mpr hγ_pos.le) (hL_nonneg h hh))
  have hP_fin : IsFiniteMeasure P := ⟨isCompact_univ.measure_lt_top⟩
  have hpair_eq (h : C(T, ℝ)) : radonPairing h (RadonSignedMeasure.ofMeasure P) = γ⁻¹ * L h := by
    rw [radonPairing_ofMeasure, hP_int h]; rfl
  have hdual_le_inner (y : I → ℝ) (Y₁ : Matrix.SymmFrobenius (Fin m ⊕ Unit))
      (Y₂ : Matrix.SymmFrobenius (Fin m)) (hY₁ : Y₁ ∈ ProperCone.psdCone (Fin m ⊕ Unit))
      (hY₂ : Y₂ ∈ ProperCone.psdCone (Fin m)) (hy : ∀ i : I, 0 ≤ y i) :
      dualMomentObj ε epsSigma S y Y₂ ≤
        inner ℝ (primalMomentOp S μ epsMu ε Tc (RadonSignedMeasure.ofMeasure P))
          (momentTriple Y₁ Y₂ (WithLp.toLp 2 y)) := by
    rw [← radonPairing_adjointMomentOp_eq_inner, hpair_eq]
    calc dualMomentObj ε epsSigma S y Y₂
      _ = γ⁻¹ * (γ * dualMomentObj ε epsSigma S y Y₂) := (inv_mul_cancel_left₀ hγ_pos.ne' _).symm
      _ ≤ γ⁻¹ * L (adjointMomentOp S μ epsMu ε Tc (momentTriple Y₁ Y₂ (WithLp.toLp 2 y))) :=
          mul_le_mul_of_nonneg_left (hcone_ineq y Y₁ Y₂ hY₁ hY₂ hy) (inv_nonneg.mpr hγ_pos.le)
  have hP_feas : IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P := by
    rw [isPrimalMomentFeasible_iff_mem_momentCone P, mem_momentCone_iff]
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]; intro Y₁ hY₁
      have h := hdual_le_inner 0 Y₁ 0 hY₁ (ProperCone.psdCone (Fin m)).zero_mem (fun _ ↦ le_rfl)
      rw [hobj_zero, inner_momentDualSpace] at h; simpa [momentRhs] using h
    · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]; intro Y₂ hY₂
      have h := hdual_le_inner 0 0 Y₂ (ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem hY₂
        (fun _ ↦ le_rfl)
      rw [dualMomentObj_eq_inner_momentRhs ε epsSigma S 0 0 Y₂] at h
      have hsub : 0 ≤ inner ℝ
          (primalMomentOp S μ epsMu ε Tc (RadonSignedMeasure.ofMeasure P) -
            momentRhs S epsSigma ε) (momentTriple 0 Y₂ (WithLp.toLp 2 0)) := by
        rw [inner_sub_left]; linarith
      rw [inner_momentDualSpace] at hsub; simpa using hsub
    · let yi : I → ℝ := Pi.single i 1
      have hyi : ∀ j : I, 0 ≤ yi j := fun j ↦ by
        simp only [yi, Pi.single_apply]; split_ifs <;> norm_num
      have h := hdual_le_inner yi 0 0 (ProperCone.psdCone (Fin m ⊕ Unit)).zero_mem
        (ProperCone.psdCone (Fin m)).zero_mem hyi
      rw [dualMomentObj_eq_inner_momentRhs ε epsSigma S yi 0 0] at h
      have hsub : 0 ≤ inner ℝ
          (primalMomentOp S μ epsMu ε Tc (RadonSignedMeasure.ofMeasure P) -
            momentRhs S epsSigma ε) (momentTriple 0 0 (WithLp.toLp 2 yi)) := by
        rw [inner_sub_left]; linarith
      rw [inner_momentDualSpace, momentFst_momentTriple, momentSnd_momentTriple,
        momentConf_momentTriple, inner_zero_right, inner_zero_right, zero_add, zero_add,
        PiLp.inner_apply] at hsub
      simpa [yi, Pi.single_apply] using hsub
  have hP_obj : primalMomentObj x Xc P ≤ r := by
    rw [← radonPairing_primalObjContinuous_eq, hpair_eq]
    calc γ⁻¹ * L objC ≤ γ⁻¹ * (γ * r) :=
          mul_le_mul_of_nonneg_left (hW_zero.trans hv_le) (inv_nonneg.mpr hγ_pos.le)
      _ = r := inv_mul_cancel_left₀ hγ_pos.ne' r
  exact ⟨P, hP_feas, hP_obj⟩

/-- **Strong conic duality and primal attainment for the moment-and-confidence program**: on a
compact nonempty domain `T ⊆ EuclideanSpace ℝ (Fin m)` with finite confidence index type `I`, if
the primal program is consistent (`∃ P₀, IsPrimalMomentFeasible ... P₀`) and admits a nonnegative
confidence combination strictly bounding total mass on `T`, then both primal and dual programs are
feasible with bounded objective sets, the conic duality gap is zero, and the primal infimum is
attained by an optimal finite Borel measure `P_star : Measure T`. -/
theorem strong_duality_primal_dual_moment {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace T] [Nonempty T]
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu epsSigma : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (hConsist : ∃ P₀ : Measure T, IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P₀)
    (hSlater : ∃ y₀ : I → ℝ, (∀ i, 0 ≤ y₀ i) ∧
      ∀ t : T, 0 < ∑ i : I, -(signReal (ε i) * Tc i t) * y₀ i) :
    (primalMomentAmbiguitySet T S μ epsMu epsSigma ε Tc).Nonempty ∧
      (dualMomentFeasibleSet T S μ epsMu x Xc ε Tc).Nonempty ∧
      BddBelow (primalMomentObj x Xc '' primalMomentAmbiguitySet T S μ epsMu epsSigma ε Tc) ∧
      BddAbove ((fun d ↦ dualMomentObj ε epsSigma S d.1 d.2.2) ''
        dualMomentFeasibleSet T S μ epsMu x Xc ε Tc) ∧
      sInf (primalMomentObj x Xc '' {P | IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P}) =
        sSup ((fun d ↦ dualMomentObj ε epsSigma S d.1 d.2.2) ''
          {d | IsDualMomentFeasible T S μ epsMu x Xc ε Tc d}) ∧
      ∃ P_star : Measure T, IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P_star ∧
        primalMomentObj x Xc P_star = sInf (primalMomentObj x Xc ''
          {P | IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P}) := by
  obtain ⟨P₀, hP₀⟩ := hConsist
  obtain ⟨y_sl, _, _, hD_sl⟩ := exists_strict_dualMomentFeasible S μ epsMu x Xc ε Tc hSlater
  have hP_ne : (primalMomentAmbiguitySet T S μ epsMu epsSigma ε Tc).Nonempty := ⟨P₀, hP₀⟩
  have hD_ne : (dualMomentFeasibleSet T S μ epsMu x Xc ε Tc).Nonempty := ⟨(y_sl, 0, 0), hD_sl⟩
  have hP_bdd :
      BddBelow (primalMomentObj x Xc '' primalMomentAmbiguitySet T S μ epsMu epsSigma ε Tc) :=
    ⟨dualMomentObj ε epsSigma S y_sl 0,
      by rintro _ ⟨P, hP, rfl⟩; exact dualMomentObj_le_primalMomentObj hP hD_sl⟩
  have hD_bdd : BddAbove ((fun d ↦ dualMomentObj ε epsSigma S d.1 d.2.2) ''
      dualMomentFeasibleSet T S μ epsMu x Xc ε Tc) :=
    ⟨primalMomentObj x Xc P₀,
      by rintro _ ⟨d, hd, rfl⟩; exact dualMomentObj_le_primalMomentObj hP₀ hd⟩
  let pStar : ℝ :=
    sInf (primalMomentObj x Xc '' {P | IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P})
  let dStar : ℝ := sSup ((fun d ↦ dualMomentObj ε epsSigma S d.1 d.2.2) ''
    {d | IsDualMomentFeasible T S μ epsMu x Xc ε Tc d})
  have hd_le_p : dStar ≤ pStar := by
    refine csSup_le (hD_ne.image _) ?_; rintro _ ⟨d, hd, rfl⟩
    refine le_csInf (hP_ne.image _) ?_; rintro _ ⟨P, hP, rfl⟩
    exact dualMomentObj_le_primalMomentObj hP hd
  have hp_le_d : pStar ≤ dStar := by
    by_contra hlt; push Not at hlt
    let r : ℝ := (dStar + pStar) / 2
    have hrd : dStar < r := by dsimp [r]; linarith
    obtain ⟨P, hP, hP_le⟩ :=
      exists_primalFeasible_obj_le_of_forall_strict_dual S μ epsMu epsSigma x Xc ε Tc hSlater r
        (fun y Y₁ Y₂ hY₁ hY₂ hy hpos ↦
          (le_csSup hD_bdd ⟨(y, Y₁, Y₂), ⟨hY₁, hY₂, hy, fun t ↦ (hpos t).le⟩, rfl⟩).trans hrd.le)
    have hp_le_P : pStar ≤ primalMomentObj x Xc P := csInf_le hP_bdd ⟨P, hP, rfl⟩
    have hrp : r < pStar := by dsimp [r]; linarith
    linarith
  obtain ⟨P_star, hP_star, hP_star_le⟩ :=
    exists_primalFeasible_obj_le_of_forall_strict_dual S μ epsMu epsSigma x Xc ε Tc hSlater pStar
      (fun y Y₁ Y₂ hY₁ hY₂ hy hpos ↦
        (le_csSup hD_bdd ⟨(y, Y₁, Y₂), ⟨hY₁, hY₂, hy, fun t ↦ (hpos t).le⟩, rfl⟩).trans hd_le_p)
  have hP_star_eq : primalMomentObj x Xc P_star = pStar :=
    le_antisymm hP_star_le (csInf_le hP_bdd ⟨P_star, hP_star, rfl⟩)
  exact ⟨hP_ne, hD_ne, hP_bdd, hD_bdd, le_antisymm hp_le_d hd_le_p, P_star, hP_star, hP_star_eq⟩

/-- **Strong conic duality under unit upper-mass normalization**: on any compact nonempty subset
`T : Set (EuclideanSpace ℝ (Fin m))`, if the primal moment program is consistent and includes an
upper-mass confidence constraint `(Tc i₁ = 1, ε i₁ < 0)` (in particular `ε i₁ = -1`), then the
duality gap is zero and the primal minimum is attained. -/
theorem strong_duality_of_unit_confidence {m k : ℕ} {I : Type*} [Fintype I]
    {T : Set (EuclideanSpace ℝ (Fin m))} (hT : IsCompact T) (hNe : T.Nonempty)
    (S : Matrix.SymmFrobenius (Fin m)) (μ : EuclideanSpace ℝ (Fin m))
    (epsMu epsSigma : ℝ) (x : Fin k → ℝ) (Xc : Fin k → C(T, ℝ)) (ε : I → ℝ) (Tc : I → C(T, ℝ))
    (hConsist : ∃ P₀ : Measure T, IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P₀)
    {i₁ : I} (hT₁ : Tc i₁ = 1) (hε₁ : ε i₁ < 0) :
    sInf (primalMomentObj x Xc '' {P | IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P}) =
      sSup ((fun d ↦ dualMomentObj ε epsSigma S d.1 d.2.2) ''
        {d | IsDualMomentFeasible T S μ epsMu x Xc ε Tc d}) ∧
      ∃ P_star : Measure T, IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P_star ∧
        primalMomentObj x Xc P_star = sInf (primalMomentObj x Xc ''
          {P | IsPrimalMomentFeasible T S μ epsMu epsSigma ε Tc P}) := by
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let _ : Nonempty T := hNe.to_subtype
  obtain ⟨_, _, _, _, hgap, hP_star⟩ :=
    strong_duality_primal_dual_moment S μ epsMu epsSigma x Xc ε Tc hConsist
      (hasDualSlaterDir_of_neg_unit_confidence hT₁ hε₁)
  exact ⟨hgap, hP_star⟩

/-- **Joint intended-domain non-vacuity witness**: on `T = hypercube 0 1 ⊆ EuclideanSpace ℝ (Fin 1)`
with positive-definite `S = E₀₀`, `μ = 0`, `epsMu = 1`, `epsSigma = 1`, and probability
normalization `I = Fin 2` (`ε = ![-1, 1]`, `Tc = fun _ ↦ 1`), all hypotheses of
`strong_duality_of_unit_confidence` hold simultaneously and zero duality gap holds. -/
theorem exists_joint_strong_duality_witness :
    let t₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let T : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 0 t₁
    let S : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle (0 : Fin 1) 0
    let μ : EuclideanSpace ℝ (Fin 1) := 0
    let ε : Fin 2 → ℝ := ![-1, 1]; let Tc : Fin 2 → C(T, ℝ) := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let Xc : Fin 1 → C(T, ℝ) := fun _ ↦ ⟨fun t ↦ (t : EuclideanSpace ℝ (Fin 1)).ofLp 0,
      (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val⟩
    IsCompact T ∧ T.Nonempty ∧ S.toMatrix.PosDef ∧
      (∃ P₀ : Measure T, IsPrimalMomentFeasible T S μ 1 1 ε Tc P₀ ∧ IsProbabilityMeasure P₀) ∧
      sInf (primalMomentObj x Xc '' {P | IsPrimalMomentFeasible T S μ 1 1 ε Tc P}) =
        sSup ((fun d ↦ dualMomentObj ε 1 S d.1 d.2.2) ''
          {d | IsDualMomentFeasible T S μ 1 x Xc ε Tc d}) := by
  intro t₁ T S μ ε Tc x Xc
  have hT_comp : IsCompact T := isCompact_hypercube 0 t₁
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ T := by rw [mem_hypercube_iff]; intro j; simp [t₁]
  have hT_ne : T.Nonempty := ⟨0, h0_mem⟩
  have hSeq : S.toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [S]
  have hSpd : S.toMatrix.PosDef := hSeq ▸ Matrix.PosDef.one
  let z₀ : T := ⟨0, h0_mem⟩; let P₀ : Measure T := Measure.dirac z₀
  have hP₀_feas : IsPrimalMomentFeasible T S μ 1 1 ε Tc P₀ := by
    refine ⟨inferInstance, ?_, ?_, fun i ↦ ?_⟩
    · rw [ProperCone.mem_psdCone_iff, integral_dirac]
      have hfm : (firstMomentSymm S μ 1 (z₀ : EuclideanSpace ℝ (Fin 1))).toMatrix =
          (1 : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ) := by
        ext (i | ⟨⟩) (j | ⟨⟩)
        · fin_cases i; fin_cases j; simp [S]
        · simp [z₀, μ]
        · simp [z₀, μ]
        · simp
      rw [hfm]; exact Matrix.PosSemidef.one
    · rw [ProperCone.mem_psdCone_iff, integral_dirac]
      have hsm : secondMomentSymm μ (z₀ : EuclideanSpace ℝ (Fin 1)) = 0 := by
        ext i j; simp [z₀, μ]
      rw [hsm, zero_add, one_smul]; exact hSpd.posSemidef
    · fin_cases i <;> simp [ε, Tc, P₀]
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    hP₀_feas.isProbabilityMeasure (i₁ := 0) (i₂ := 1) rfl rfl rfl rfl
  obtain ⟨hgap, _⟩ := strong_duality_of_unit_confidence hT_comp hT_ne S μ 1 1 x Xc ε Tc
    ⟨P₀, hP₀_feas⟩ (i₁ := 0) rfl (by simp [ε])
  exact ⟨hT_comp, hT_ne, hSpd, ⟨P₀, hP₀_feas, hP₀_prob⟩, hgap⟩

end StrongDuality

end Papers.arxiv_2310_05612

end
