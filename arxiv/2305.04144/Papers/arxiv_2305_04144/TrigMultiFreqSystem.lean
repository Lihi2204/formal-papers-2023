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

public import Papers.arxiv_2305_04144.ThreeIndexCriteria
public import Papers.arxiv_2305_04144.Commutators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Frequency Trigonometric Separable Operators and the Case 1 Scalar System

This module formalizes the general four-term multi-frequency trigonometric separable integral
operators of Example 1 (`\label{ExampleRepintopgensepkernelfouriersequence}`) and the Case 1
16-equation scalar system from Section 4 (`\label{SecRepreBothLIExample}`) of Djinja, Silvestrov,
and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms, together with unconditional
sufficiency, the repaired frequency-non-collision equivalence, and an explicit $L^2(\mathbb{R})$
counterexample showing that distinctness of the 16 ordered pairs $(m_i/\lambda_t, k_j/\lambda_s)$
alone is insufficient.

## Main declarations

* `Papers.«arxiv-2305.04144».ex1TrigBaseLeft`, `Papers.«arxiv-2305.04144».ex1TrigLeft`,
  `Papers.«arxiv-2305.04144».ex1TrigRight`, `Papers.«arxiv-2305.04144».ex1TrigOp`,
  `Papers.«arxiv-2305.04144».coeFn_ex1TrigOp`,
  `Papers.«arxiv-2305.04144».comp_aeval_monomial_two_eq`,
  `Papers.«arxiv-2305.04144».ex1TrigOp_comp_eq_smul_comp_sq_iff`: four-term multi-frequency
  trigonometric separable integral operators on `Lp ℝ p volume` and their $A B = \delta B A^2$
  kernel criterion (`\eqref{CondCRWaveletExample4TermsFourierSerie}`).
* `Papers.«arxiv-2305.04144».ex1Case1System`,
  `Papers.«arxiv-2305.04144».ex1Case1System_def`,
  `Papers.«arxiv-2305.04144».ex1TrigOp_comp_eq_of_case1System`,
  `Papers.«arxiv-2305.04144».ex1TrigOp_comp_eq_iff_case1System`,
  `Papers.«arxiv-2305.04144».ex1Case1System_counterexample_distinct_pairs`: Case 1 16-equation
  scalar system, unconditional sufficiency, equivalence under non-colliding basis frequencies, and
  counterexample under distinct ordered pairs $(m_i/\lambda_t, k_j/\lambda_s)$ alone.

## Source correspondence

* Section 4, Example 1 (`main.tex` lines 1076–1152): `ex1TrigBaseLeft`, `ex1TrigLeft`,
  `ex1TrigRight`, `ex1TrigOp`, `coeFn_ex1TrigOp`, `comp_aeval_monomial_two_eq`,
  `ex1TrigOp_comp_eq_smul_comp_sq_iff`.
* Section 4, Example 1, Case 1 (`main.tex` lines 1154–1225): `ex1Case1System`,
  `ex1Case1System_def`, `ex1TrigOp_comp_eq_of_case1System`, `ex1TrigOp_comp_eq_iff_case1System`,
  `ex1Case1System_counterexample_distinct_pairs`.

## Formalization notes

* Case 1 scalar extraction (`main.tex` lines 1156–1162): distinctness of the 16 ordered pairs
  $(m_i/\lambda_t, k_j/\lambda_s)$ is insufficient to deduce `ex1Case1System` from
  $A B = \delta B A^2$ because $\cos(-x) = \cos x$, $\sin(-x) = -\sin x$, and $\sin 0 = 0$ create
  linear dependencies (`ex1Case1System_counterexample_distinct_pairs`). Repaired in
  `ex1TrigOp_comp_eq_iff_case1System`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

/-! ### Section 1: Example 1 multi-frequency trigonometric operators -/

section ExampleOneOperators

private def finTwoArrowEquiv (ι : Type*) : (Fin 2 → ι) ≃ ι × ι where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Unscaled left trigonometric basis factors $\tilde{a}_i(t) = \tilde{b}_i(t)$ in Example 1
(0-indexed `Fin 4` for 1-based $i = 1, 2, 3, 4$): `I_{[α, β]}(t) * sin(2π m_i t / lamT)` for
`i ∈ {0, 2}` and `I_{[α, β]}(t) * cos(2π m_i t / lamT)` for `i ∈ {1, 3}`. -/
def ex1TrigBaseLeft (α β lamT : ℝ) (m : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  (Set.Icc α β).indicator (fun _ ↦ 1) t *
    if i.1 % 2 = 0 then Real.sin (2 * Real.pi * m i * t / lamT)
    else Real.cos (2 * Real.pi * m i * t / lamT)

/-- Unapplied definitional equality for `ex1TrigBaseLeft`. -/
theorem ex1TrigBaseLeft_def (α β lamT : ℝ) (m : Fin 4 → ℝ) (i : Fin 4) :
    ex1TrigBaseLeft α β lamT m i = fun t ↦
      (Set.Icc α β).indicator (fun _ ↦ 1) t *
        if i.1 % 2 = 0 then Real.sin (2 * Real.pi * m i * t / lamT)
        else Real.cos (2 * Real.pi * m i * t / lamT) := by rfl

/-- Pointwise evaluation formula for `ex1TrigBaseLeft`. -/
theorem ex1TrigBaseLeft_apply (α β lamT : ℝ) (m : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    ex1TrigBaseLeft α β lamT m i t =
      (Set.Icc α β).indicator (fun _ ↦ 1) t *
        if i.1 % 2 = 0 then Real.sin (2 * Real.pi * m i * t / lamT)
        else Real.cos (2 * Real.pi * m i * t / lamT) := by rfl

/-- Scaled left trigonometric kernel factors $a_i(t) = \theta_i \tilde{a}_i(t)$ in Example 1. -/
def ex1TrigLeft (α β lamT : ℝ) (m θ : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : ℝ :=
  θ i * ex1TrigBaseLeft α β lamT m i t

/-- Unapplied scalar-multiple identity for `ex1TrigLeft`. -/
theorem ex1TrigLeft_def (α β lamT : ℝ) (m θ : Fin 4 → ℝ) (i : Fin 4) :
    ex1TrigLeft α β lamT m θ i = fun t ↦ θ i * ex1TrigBaseLeft α β lamT m i t := by rfl

/-- Pointwise evaluation formula for `ex1TrigLeft`. -/
@[simp]
theorem ex1TrigLeft_apply (α β lamT : ℝ) (m θ : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    ex1TrigLeft α β lamT m θ i t = θ i * ex1TrigBaseLeft α β lamT m i t := by rfl

/-- Function-level scalar multiplication representation of `ex1TrigLeft`. -/
theorem ex1TrigLeft_eq_smul (α β lamT : ℝ) (m θ : Fin 4 → ℝ) (i : Fin 4) :
    ex1TrigLeft α β lamT m θ i = θ i • ex1TrigBaseLeft α β lamT m i := by rfl

/-- Right trigonometric kernel factors $c_j(s) = e_j(s)$ in Example 1 (0-indexed `Fin 4` for
1-based $j = 1, 2, 3, 4$): `cos(2π k_j s / lamS)` for `j ∈ {0, 1}` and `sin(2π k_j s / lamS)` for
`j ∈ {2, 3}`. -/
def ex1TrigRight (lamS : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) (s : ℝ) : ℝ :=
  if j.1 < 2 then Real.cos (2 * Real.pi * k j * s / lamS)
  else Real.sin (2 * Real.pi * k j * s / lamS)

/-- Unapplied definitional equality for `ex1TrigRight`. -/
theorem ex1TrigRight_def (lamS : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) :
    ex1TrigRight lamS k j = fun s ↦
      if j.1 < 2 then Real.cos (2 * Real.pi * k j * s / lamS)
      else Real.sin (2 * Real.pi * k j * s / lamS) := by rfl

/-- Pointwise evaluation formula for `ex1TrigRight`. -/
@[simp]
theorem ex1TrigRight_apply (lamS : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) (s : ℝ) :
    ex1TrigRight lamS k j s =
      if j.1 < 2 then Real.cos (2 * Real.pi * k j * s / lamS)
      else Real.sin (2 * Real.pi * k j * s / lamS) := by rfl

/-- `ex1TrigBaseLeft α β lamT m i` belongs to `L^p(ℝ, volume)` for every `p : ℝ≥0∞`. -/
theorem ex1TrigBaseLeft_memLp (p : ℝ≥0∞) (α β lamT : ℝ) (m : Fin 4 → ℝ) (i : Fin 4) :
    MemLp (ex1TrigBaseLeft α β lamT m i) p volume := by
  rw [ex1TrigBaseLeft_def]
  refine memLp_indicator_mul_of_continuousOn_Icc (Continuous.continuousOn ?_) p
  by_cases h : i.1 % 2 = 0 <;> simp only [h, ↓reduceIte]
  · exact Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const lamT)
  · exact Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const lamT)

/-- `ex1TrigLeft α β lamT m θ i` belongs to `L^p(ℝ, volume)` for every `p : ℝ≥0∞`. -/
theorem ex1TrigLeft_memLp (p : ℝ≥0∞) (α β lamT : ℝ) (m θ : Fin 4 → ℝ) (i : Fin 4) :
    MemLp (ex1TrigLeft α β lamT m θ i) p volume :=
  (ex1TrigBaseLeft_memLp p α β lamT m i).const_smul (θ i)

/-- `ex1TrigRight lamS k j` belongs to `L^q(volume.restrict [α₁, β₁])` for every `q : ℝ≥0∞`. -/
theorem ex1TrigRight_memLp (q : ℝ≥0∞) (α₁ β₁ lamS : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) :
    MemLp (ex1TrigRight lamS k j) q (volume.restrict (Set.Icc α₁ β₁)) := by
  rw [ex1TrigRight_def]
  refine memLp_of_continuousOn_Icc (Continuous.continuousOn ?_) q
  by_cases h : j.1 < 2 <;> simp only [h, ↓reduceIte]
  · exact Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const lamS)
  · exact Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const lamS)

/-- Four-term multi-frequency trigonometric separable integral operator on `Lp ℝ p volume`,
integrating over `G = Set.Icc α₁ β₁`. -/
def ex1TrigOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m k θ : Fin 4 → ℝ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  sepIntOp (Set.Icc α₁ β₁) (ex1TrigLeft_memLp p α β lamT m θ) (ex1TrigRight_memLp q α₁ β₁ lamS k)

/-- Definitional equality expressing `ex1TrigOp` via `sepIntOp`. -/
theorem ex1TrigOp_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m k θ : Fin 4 → ℝ) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θ =
      sepIntOp (Set.Icc α₁ β₁)
        (ex1TrigLeft_memLp p α β lamT m θ) (ex1TrigRight_memLp q α₁ β₁ lamS k) := by rfl

/-- Evaluation of `ex1TrigOp` on an element `x : Lp ℝ p volume`. -/
@[simp]
theorem ex1TrigOp_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m k θ : Fin 4 → ℝ) (x : Lp ℝ p volume) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θ x =
      sepIntOp (Set.Icc α₁ β₁)
        (ex1TrigLeft_memLp p α β lamT m θ) (ex1TrigRight_memLp q α₁ β₁ lamS k) x := by rfl

/-- Almost-everywhere integral action of `ex1TrigOp` on `Lp ℝ p volume`. -/
theorem coeFn_ex1TrigOp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (α β α₁ β₁ lamT lamS : ℝ) (m k θ : Fin 4 → ℝ) (x : Lp ℝ p volume) :
    ((ex1TrigOp p q α β α₁ β₁ lamT lamS m k θ x : Lp ℝ p volume) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∫ s in Set.Icc α₁ β₁,
        (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
          (θ 0 * Real.sin (2 * Real.pi * m 0 * t / lamT) *
              Real.cos (2 * Real.pi * k 0 * s / lamS) +
           θ 1 * Real.cos (2 * Real.pi * m 1 * t / lamT) *
              Real.cos (2 * Real.pi * k 1 * s / lamS) +
           θ 2 * Real.sin (2 * Real.pi * m 2 * t / lamT) *
              Real.sin (2 * Real.pi * k 2 * s / lamS) +
           θ 3 * Real.cos (2 * Real.pi * m 3 * t / lamT) *
              Real.sin (2 * Real.pi * k 3 * s / lamS)) * x s ∂volume := by
  rw [ex1TrigOp_apply]
  filter_upwards [coeFn_sepIntOp (Set.Icc α₁ β₁)
    (ex1TrigLeft_memLp p α β lamT m θ) (ex1TrigRight_memLp q α₁ β₁ lamS k) x] with t ht
  rw [ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Fin.sum_univ_four, ex1TrigLeft_apply, ex1TrigBaseLeft_apply, ex1TrigRight_apply,
    show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
    show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
  norm_num only [↓reduceIte]; ring

/-- Polynomial evaluation identity connecting `Polynomial.monomial 2 δ` and `δ • (B ∘L (A ∘L A))`.
-/
theorem comp_aeval_monomial_two_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (δ : ℝ) :
    B ∘L Polynomial.aeval A (Polynomial.monomial 2 δ) = δ • (B ∘L (A ∘L A)) := by
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    pow_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul]

/-- Same-domain $A B = \delta B A^2$ kernel criterion for `ex1TrigOp` on `Set.Icc α₁ β₁`. -/
theorem ex1TrigOp_comp_eq_smul_comp_sq_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] (α β α₁ β₁ lamT lamS : ℝ) (m k : Fin 4 → ℝ)
    (δ : ℝ) (θA θB : Fin 4 → ℝ) :
    (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA))) ↔
      ∀ᵐ r : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Icc α₁ β₁))),
        (∑ j : Fin 4, ∑ i : Fin 4,
          ex1TrigLeft α β lamT m θA i r.1 *
            pairingQ volume (Set.Icc α₁ β₁)
              (ex1TrigLeft α β lamT m θB j) (ex1TrigRight lamS k i) *
            ex1TrigRight lamS k j r.2) =
        (∑ i : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4,
          δ * ex1TrigLeft α β lamT m θB i r.1 *
            pairingQ volume (Set.Icc α₁ β₁)
              (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA i₁) *
            pairingQ volume (Set.Icc α₁ β₁)
              (ex1TrigLeft α β lamT m θA i₂) (ex1TrigRight lamS k i₁) *
            ex1TrigRight lamS k i₂ r.2) := by
  rw [ex1TrigOp_def, ex1TrigOp_def]
  set A := sepIntOp (Set.Icc α₁ β₁)
    (ex1TrigLeft_memLp p α β lamT m θA) (ex1TrigRight_memLp q α₁ β₁ lamS k)
  set B := sepIntOp (Set.Icc α₁ β₁)
    (ex1TrigLeft_memLp p α β lamT m θB) (ex1TrigRight_memLp q α₁ β₁ lamS k)
  have hpow2 : A ∘L A = A ^ (1 + 1) := by rw [pow_two, ContinuousLinearMap.mul_def]
  rw [hpow2, corDiedroRelBothIntOPGenSeptedKernels_sameDomain measurableSet_Icc _ _ _ _ δ 1]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun r ↦ ?_)
  have hrhs :
      (∑ i : Fin 4, ∑ idx : Fin 2 → Fin 4,
        δ * ex1TrigLeft α β lamT m θB i r.1 *
          pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA (idx 0)) *
          iterGamma volume (Set.Icc α₁ β₁)
            (ex1TrigLeft α β lamT m θA) (ex1TrigRight lamS k) 1 idx *
          ex1TrigRight lamS k (idx (Fin.last 1)) r.2) =
      (∑ i : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4,
        δ * ex1TrigLeft α β lamT m θB i r.1 *
          pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA i₁) *
          pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigLeft α β lamT m θA i₂) (ex1TrigRight lamS k i₁) *
          ex1TrigRight lamS k i₂ r.2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ fun idx ↦ ?_
    simp only [finTwoArrowEquiv, Equiv.coe_fn_mk, iterGamma_succ, iterGamma_zero, one_mul]
    rfl
  rw [hrhs]

end ExampleOneOperators

/-! ### Section 2: Case 1 16-equation scalar system and distinct-pair counterexample -/

section ExampleOneCaseOneSystem

/-- The 16-equation scalar system for $A B = \delta B A^2$ in Example 1, Case 1 (0-indexed `Fin 4`
for 1-based $i, j = 1, 2, 3, 4$). -/
def ex1Case1System (α β α₁ β₁ lamT lamS : ℝ) (m k : Fin 4 → ℝ) (δ : ℝ)
    (θA θB : Fin 4 → ℝ) : Prop :=
  ∀ i j : Fin 4,
    pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k i) *
        θA i * θB j =
      δ * θB i * θA j *
        ∑ r : Fin 4,
          pairingQ volume (Set.Icc α₁ β₁)
              (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA r) *
            pairingQ volume (Set.Icc α₁ β₁)
              (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k r)

/-- Definitional equivalence for `ex1Case1System`. -/
theorem ex1Case1System_def (α β α₁ β₁ lamT lamS : ℝ) (m k : Fin 4 → ℝ) (δ : ℝ)
    (θA θB : Fin 4 → ℝ) :
    ex1Case1System α β α₁ β₁ lamT lamS m k δ θA θB ↔
      ∀ i j : Fin 4,
        pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k i) *
            θA i * θB j =
          δ * θB i * θA j *
            ∑ r : Fin 4,
              pairingQ volume (Set.Icc α₁ β₁)
                  (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA r) *
                pairingQ volume (Set.Icc α₁ β₁)
                  (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k r) := by rfl

private def ex1Case1CoeffDiff (α β α₁ β₁ lamT lamS : ℝ) (m k : Fin 4 → ℝ) (δ : ℝ)
    (θA θB : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k i) *
      θA i * θB j -
    δ * θB i * θA j *
      ∑ r : Fin 4,
        pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA r) *
          pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k r)

private theorem ex1KernelDiff_eq (α β α₁ β₁ lamT lamS : ℝ) (m k : Fin 4 → ℝ) (δ : ℝ)
    (θA θB : Fin 4 → ℝ) (t s : ℝ) :
    (∑ j : Fin 4, ∑ i : Fin 4,
        ex1TrigLeft α β lamT m θA i t *
          pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigLeft α β lamT m θB j) (ex1TrigRight lamS k i) *
          ex1TrigRight lamS k j s) -
      (∑ i : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4,
        δ * ex1TrigLeft α β lamT m θB i t *
          pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA i₁) *
          pairingQ volume (Set.Icc α₁ β₁)
            (ex1TrigLeft α β lamT m θA i₂) (ex1TrigRight lamS k i₁) *
          ex1TrigRight lamS k i₂ s) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ex1Case1CoeffDiff α β α₁ β₁ lamT lamS m k δ θA θB i j *
          ex1TrigBaseLeft α β lamT m i t * ex1TrigRight lamS k j s := by
  have hlhs : (∑ j : Fin 4, ∑ i : Fin 4,
      ex1TrigLeft α β lamT m θA i t *
        pairingQ volume (Set.Icc α₁ β₁)
          (ex1TrigLeft α β lamT m θB j) (ex1TrigRight lamS k i) *
        ex1TrigRight lamS k j s) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (pairingQ volume (Set.Icc α₁ β₁) (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k i) *
          θA i * θB j) * ex1TrigBaseLeft α β lamT m i t * ex1TrigRight lamS k j s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ex1TrigLeft_eq_smul α β lamT m θB j, pairingQ_smul_left, ex1TrigLeft_apply]; ring
  have hrhs : (∑ i : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4,
      δ * ex1TrigLeft α β lamT m θB i t *
        pairingQ volume (Set.Icc α₁ β₁)
          (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA i₁) *
        pairingQ volume (Set.Icc α₁ β₁)
          (ex1TrigLeft α β lamT m θA i₂) (ex1TrigRight lamS k i₁) *
        ex1TrigRight lamS k i₂ s) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (δ * θB i * θA j * ∑ r : Fin 4,
          pairingQ volume (Set.Icc α₁ β₁)
              (ex1TrigRight lamS k i) (ex1TrigLeft α β lamT m θA r) *
            pairingQ volume (Set.Icc α₁ β₁)
              (ex1TrigBaseLeft α β lamT m j) (ex1TrigRight lamS k r)) *
          ex1TrigBaseLeft α β lamT m i t * ex1TrigRight lamS k j s := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ex1TrigLeft_eq_smul α β lamT m θA j, pairingQ_smul_left, ex1TrigLeft_apply]; ring
  rw [hlhs, hrhs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [ex1Case1CoeffDiff]; ring

/-- Unconditional sufficiency: if `ex1Case1System` holds, then
`A ∘L B = δ • (B ∘L (A ∘L A))` on `Lp ℝ p volume`. -/
theorem ex1TrigOp_comp_eq_of_case1System {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ lamT lamS : ℝ} {m k : Fin 4 → ℝ}
    {δ : ℝ} {θA θB : Fin 4 → ℝ}
    (hsys : ex1Case1System α β α₁ β₁ lamT lamS m k δ θA θB) :
    ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA)) := by
  rw [ex1TrigOp_comp_eq_smul_comp_sq_iff]
  refine Filter.Eventually.of_forall fun r ↦ sub_eq_zero.mp ?_
  rw [ex1KernelDiff_eq]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : ex1Case1CoeffDiff α β α₁ β₁ lamT lamS m k δ θA θB i j = 0 :=
    sub_eq_zero.mpr (hsys i j)
  rw [h0, zero_mul, zero_mul]

private theorem injective_abs_fin2 {a b c : ℝ} (hc : c ≠ 0) (hab : |a| ≠ |b|) :
    Function.Injective (fun i : Fin 2 ↦ |![c * a, c * b] i|) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (hab (mul_left_cancel₀ (abs_ne_zero.mpr hc) (by simpa [abs_mul] using hij)))
  · exact False.elim (hab (mul_left_cancel₀ (abs_ne_zero.mpr hc)
      (by simpa [abs_mul] using hij.symm)))
  · rfl

/-- Repaired Case 1 equivalence: under `α₁ < β₁`, `α ≤ α₁`, `β₁ ≤ β`, `lamT ≠ 0`, `lamS ≠ 0`, and
non-colliding left/right trigonometric basis frequencies (`m 0 ≠ 0`, `m 2 ≠ 0`, `|m 0| ≠ |m 2|`,
`|m 1| ≠ |m 3|`, `k 2 ≠ 0`, `k 3 ≠ 0`, `|k 0| ≠ |k 1|`, `|k 2| ≠ |k 3|`), the operator relation
`A ∘L B = δ • (B ∘L (A ∘L A))` is equivalent to the 16-equation scalar system `ex1Case1System`. -/
theorem ex1TrigOp_comp_eq_iff_case1System {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] {α β α₁ β₁ lamT lamS : ℝ}
    (hα₁β₁ : α₁ < β₁) (hα : α ≤ α₁) (hβ : β₁ ≤ β) (hlamT : lamT ≠ 0) (hlamS : lamS ≠ 0)
    {m k : Fin 4 → ℝ}
    (hm0 : m 0 ≠ 0) (hm2 : m 2 ≠ 0) (hm02 : |m 0| ≠ |m 2|) (hm13 : |m 1| ≠ |m 3|)
    (hk2 : k 2 ≠ 0) (hk3 : k 3 ≠ 0) (hk01 : |k 0| ≠ |k 1|) (hk23 : |k 2| ≠ |k 3|)
    (δ : ℝ) (θA θB : Fin 4 → ℝ) :
    (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB =
      δ • (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θB ∘L
        (ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA ∘L
          ex1TrigOp p q α β α₁ β₁ lamT lamS m k θA))) ↔
      ex1Case1System α β α₁ β₁ lamT lamS m k δ θA θB := by
  refine ⟨fun hop ↦ ?_, ex1TrigOp_comp_eq_of_case1System⟩
  have hprod_ae := (ex1TrigOp_comp_eq_smul_comp_sq_iff α β α₁ β₁ lamT lamS m k δ θA θB).mp hop
  set C := ex1Case1CoeffDiff α β α₁ β₁ lamT lamS m k δ θA θB
  let K : ℝ → ℝ → ℝ := fun t s ↦
    ∑ i : Fin 4, ∑ j : Fin 4, C i j * ex1TrigBaseLeft α β lamT m i t * ex1TrigRight lamS k j s
  let μprod : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict (Set.Icc α₁ β₁))
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) μprod := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have h1 : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ C i j * ex1TrigBaseLeft α β lamT m i r.1)
        μprod :=
      ((ex1TrigBaseLeft_memLp 1 α β lamT m i).aestronglyMeasurable.const_mul (C i j))
        |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ ex1TrigRight lamS k j r.2) μprod :=
      (ex1TrigRight_memLp 1 α₁ β₁ lamS k j).aestronglyMeasurable
        |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1.mul h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hK_prod : Function.uncurry K =ᵐ[μprod] 0 :=
    hprod_ae.mono fun r hr ↦ by
      simp only [Function.uncurry, K, Pi.zero_apply]
      rw [← ex1KernelDiff_eq, sub_eq_zero.mpr hr]
  have hK_ae : ∀ᵐ t ∂(volume : Measure ℝ), K t =ᵐ[volume.restrict (Set.Icc α₁ β₁)] 0 :=
    (ae_eq_prod_iff_ae_ae hK_meas aestronglyMeasurable_const).mp hK_prod
  have hct : 2 * Real.pi / lamT ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlamT
  have hcs : 2 * Real.pi / lamS ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlamS
  let ct := 2 * Real.pi / lamT; let cs := 2 * Real.pi / lamS
  let iSin : Fin 2 → Fin 4 := ![0, 2]; let iCos : Fin 2 → Fin 4 := ![1, 3]
  let jSin : Fin 2 → Fin 4 := ![2, 3]; let jCos : Fin 2 → Fin 4 := ![0, 1]
  have hμ₁0 : ∀ u : Fin 2, ![ct * m 0, ct * m 2] u ≠ 0 := fun u ↦ by
    fin_cases u <;> [exact mul_ne_zero hct hm0; exact mul_ne_zero hct hm2]
  have hν₁0 : ∀ v : Fin 2, ![cs * k 2, cs * k 3] v ≠ 0 := fun v ↦ by
    fin_cases v <;> [exact mul_ne_zero hcs hk2; exact mul_ne_zero hcs hk3]
  have hzero := eq_zero_of_ae_prod_sum_sin_cos_eq_zero_on_Icc hα₁β₁ hα₁β₁
    hμ₁0 (injective_abs_fin2 hct hm02) (injective_abs_fin2 hct hm13)
    hν₁0 (injective_abs_fin2 hcs hk23) (injective_abs_fin2 hcs hk01)
    Finset.univ Finset.univ Finset.univ Finset.univ
    (fun u v ↦ C (iSin u) (jSin v)) (fun u v ↦ C (iSin u) (jCos v))
    (fun u v ↦ C (iCos u) (jSin v)) (fun u v ↦ C (iCos u) (jCos v)) ?_
  · rw [ex1Case1System_def]
    intro i j
    refine sub_eq_zero.mp ?_
    change C i j = 0
    fin_cases i <;> fin_cases j
    · exact hzero.2.1 0 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.2.1 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    · exact hzero.1 0 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.1 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    · exact hzero.2.2.2 0 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.2.2.2 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    · exact hzero.2.2.1 0 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.2.2.1 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    · exact hzero.2.1 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.2.1 1 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    · exact hzero.1 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.1 1 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    · exact hzero.2.2.2 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.2.2.2 1 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    · exact hzero.2.2.1 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    · exact hzero.2.2.1 1 (Finset.mem_univ _) 1 (Finset.mem_univ _)
  · filter_upwards [ae_restrict_of_ae hK_ae, ae_restrict_mem measurableSet_Icc] with t ht htIcc
    have hind : (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t = 1 :=
      Set.indicator_of_mem (Set.Icc_subset_Icc hα hβ htIcc) _
    filter_upwards [ht] with s hs
    simp only [K, Pi.zero_apply, Fin.sum_univ_four, Fin.sum_univ_two, ex1TrigBaseLeft_apply,
      ex1TrigRight_apply, hind, one_mul, iSin, iCos, jSin, jCos, ct, cs,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      show (0 : Fin 4).1 = 0 from rfl, show (1 : Fin 4).1 = 1 from rfl,
      show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl] at hs ⊢
    norm_num only [↓reduceIte] at hs ⊢
    have harg : ∀ x y z : ℝ, 2 * Real.pi / z * x * y = 2 * Real.pi * x * y / z :=
      fun _ _ _ ↦ by ring
    simp_rw [harg]
    linear_combination hs

/-- Counterexample on `Lp ℝ 2 volume` (`[α, β] = [α₁, β₁] = [0, 1]`, `lamT = lamS = 1`) showing
that pairwise distinctness of all 16 ordered pairs `(m_i / lamT, k_j / lamS)` does not imply
`ex1Case1System` from `A ∘L B = δ • (B ∘L (A ∘L A))`, even when `A ≠ 0` and `B ≠ 0`. -/
theorem ex1Case1System_counterexample_distinct_pairs :
    ∃ (m k θA θB : Fin 4 → ℝ) (δ : ℝ),
      let A := ex1TrigOp 2 2 0 1 0 1 1 1 m k θA
      let B := ex1TrigOp 2 2 0 1 0 1 1 1 m k θB
      (∀ i j u w : Fin 4, (i, j) ≠ (u, w) → (m i / 1, k j / 1) ≠ (m u / 1, k w / 1)) ∧
      A ≠ 0 ∧ B ≠ 0 ∧
      A ∘L B = δ • (B ∘L (A ∘L A)) ∧
      ¬ ex1Case1System 0 1 0 1 1 1 m k δ θA θB := by
  let m : Fin 4 → ℝ := ![1 / 4, 0, 1, 2]
  let k : Fin 4 → ℝ := ![1 / 4, -(1 / 4), 1, 2]
  let θA : Fin 4 → ℝ := ![1, 0, 0, 0]
  let θB : Fin 4 → ℝ := ![2, -1, 0, 0]
  have hθA2 : θA 2 = 0 := rfl; have hθA3 : θA 3 = 0 := rfl
  have hθB2 : θB 2 = 0 := rfl; have hθB3 : θB 3 = 0 := rfl
  have hc0_eq : ex1TrigRight 1 k 0 = fun s ↦ Real.cos (Real.pi / 2 * s) := by
    ext s; simp only [ex1TrigRight_apply, k, show (0 : Fin 4).1 < 2 by decide, ↓reduceIte,
      Matrix.cons_val_zero]; congr 1; ring
  have hc01 : ex1TrigRight 1 k 1 = ex1TrigRight 1 k 0 := by
    ext s; simp only [ex1TrigRight_apply, k, show (1 : Fin 4).1 < 2 by decide,
      show (0 : Fin 4).1 < 2 by decide, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 2 * Real.pi * -(1 / 4) * s / 1 = -(2 * Real.pi * (1 / 4) * s / 1) by ring,
      Real.cos_neg]
  have hq00 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigBaseLeft 0 1 1 m 0)
      (ex1TrigRight 1 k 0) = 1 / Real.pi := by
    have hae : ex1TrigBaseLeft 0 1 1 m 0 =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun s ↦ Real.sin (Real.pi / 2 * s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [ex1TrigBaseLeft_apply, m, Set.indicator_of_mem hs, one_mul,
        show (0 : Fin 4).1 % 2 = 0 by decide, ↓reduceIte, Matrix.cons_val_zero]; congr 1; ring
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ -Real.cos (Real.pi * x) / (2 * Real.pi))
        (Real.sin (Real.pi / 2 * s) * Real.cos (Real.pi / 2 * s)) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
          (-Real.sin (Real.pi * s) * Real.pi) s := (Real.hasDerivAt_cos _).comp s h1
      convert hcos.neg.div_const (2 * Real.pi) using 1
      rw [show Real.pi * s = 2 * (Real.pi / 2 * s) by ring, Real.sin_two_mul]
      have := Real.pi_ne_zero; field_simp
    have hcont : Continuous (fun s : ℝ ↦ Real.sin (Real.pi / 2 * s) * Real.cos (Real.pi / 2 * s)) :=
      by fun_prop
    rw [pairingQ_congr_ae_left _ _ hae, hc0_eq, pairingQ_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hcont.intervalIntegrable 0 1)]
    have := Real.pi_ne_zero; simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
    field_simp; ring
  have hq10 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigBaseLeft 0 1 1 m 1)
      (ex1TrigRight 1 k 0) = 2 / Real.pi := by
    have hae : ex1TrigBaseLeft 0 1 1 m 1 =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp [ex1TrigBaseLeft_apply, m, Set.indicator_of_mem hs]
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ 2 / Real.pi * Real.sin (Real.pi / 2 * x))
        (1 * Real.cos (Real.pi / 2 * s)) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 * x) (Real.pi / 2) s := by
        simpa using (hasDerivAt_id s).const_mul (Real.pi / 2)
      have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi / 2 * x))
          (Real.cos (Real.pi / 2 * s) * (Real.pi / 2)) s := (Real.hasDerivAt_sin _).comp s h1
      convert hsin.const_mul (2 / Real.pi) using 1; have := Real.pi_ne_zero; field_simp
    have hcont : Continuous (fun s : ℝ ↦ (1 : ℝ) * Real.cos (Real.pi / 2 * s)) := by fun_prop
    rw [pairingQ_congr_ae_left _ _ hae, hc0_eq, pairingQ_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hcont.intervalIntegrable 0 1)]
    simp [Real.sin_pi_div_two]
  have hmem_x0 : MemLp ((Set.Icc (0 : ℝ) 1).indicator (ex1TrigRight 1 k 0)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (ex1TrigRight_memLp 2 0 1 1 k 0)
  let x0 : Lp ℝ 2 volume := hmem_x0.toLp _
  have hx0_ae : (x0 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] ex1TrigRight 1 k 0 := by
    filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp hmem_x0),
      ae_restrict_mem measurableSet_Icc] with s hs hsIcc
    rw [hs, Set.indicator_of_mem hsIcc]
  have hq_pos : 0 < pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k 0) x0 := by
    rw [pairingQ_congr_ae_right _ _ _ hx0_ae, hc0_eq,
      pairingQ_trig_cos_sq (by norm_num : (0 : ℝ) ≤ 1)]
    exact trigSigma2_pos (by norm_num) _
  refine ⟨m, k, θA, θB, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j u w hne heq
    apply hne
    rcases Prod.mk.inj heq with ⟨hm, hk⟩
    have hi : i = u := by
      fin_cases i <;> fin_cases u <;> simp [m] at hm <;> norm_num at hm <;> rfl
    have hj : j = w := by
      fin_cases j <;> fin_cases w <;> simp [k] at hk <;> norm_num at hk <;> rfl
    exact Prod.ext hi hj
  · intro hA0
    have hAx0 : ((ex1TrigOp 2 2 0 1 0 1 1 1 m k θA x0 : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] 0 := by
      rw [hA0, zero_apply]; exact Lp.coeFn_zero ℝ 2 volume
    have hae_sin : (fun t ↦ pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k 0) x0 *
          Real.sin (Real.pi / 2 * t) + 0 * Real.cos (Real.pi / 2 * t))
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [ae_restrict_of_ae (coeFn_sepIntOp_sum (Set.Icc (0 : ℝ) 1)
          (ex1TrigLeft_memLp 2 0 1 1 m θA) (ex1TrigRight_memLp 2 0 1 1 k) x0),
        ae_restrict_of_ae hAx0, ae_restrict_mem measurableSet_Icc] with t ht hz htIcc
      change (ex1TrigOp 2 2 0 1 0 1 1 1 m k θA x0 : ℝ → ℝ) t = 0 at hz
      rw [ex1TrigOp_apply, ht] at hz
      simp only [Fin.sum_univ_four, ex1TrigLeft_apply, hθA2, hθA3, ex1TrigBaseLeft_apply, θA, m,
        Set.indicator_of_mem htIcc, one_mul, zero_mul, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, show (0 : Fin 4).1 % 2 = 0 by decide, ↓reduceIte] at hz
      simp only [Pi.zero_apply, zero_mul, add_zero]
      rw [show Real.pi / 2 * t = 2 * Real.pi * (1 / 4) * t / 1 by ring]; linarith
    exact hq_pos.ne' (eq_zero_of_ae_sin_cos_eq_zero_on_Icc (by norm_num : (0 : ℝ) < 1)
      (div_ne_zero Real.pi_ne_zero two_ne_zero) hae_sin).1
  · intro hB0
    have hBx0 : ((ex1TrigOp 2 2 0 1 0 1 1 1 m k θB x0 : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] 0 := by
      rw [hB0, zero_apply]; exact Lp.coeFn_zero ℝ 2 volume
    set q0 := pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigRight 1 k 0) x0
    have hcont : ContinuousOn (fun t : ℝ ↦ 2 * Real.sin (Real.pi / 2 * t) * q0 - q0)
        (Set.Icc 0 1) := by fun_prop
    have hae_B : (fun t ↦ 2 * Real.sin (Real.pi / 2 * t) * q0 - q0)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [ae_restrict_of_ae (coeFn_sepIntOp_sum (Set.Icc (0 : ℝ) 1)
          (ex1TrigLeft_memLp 2 0 1 1 m θB) (ex1TrigRight_memLp 2 0 1 1 k) x0),
        ae_restrict_of_ae hBx0, ae_restrict_mem measurableSet_Icc] with t ht hz htIcc
      change (ex1TrigOp 2 2 0 1 0 1 1 1 m k θB x0 : ℝ → ℝ) t = 0 at hz
      rw [ex1TrigOp_apply, ht] at hz
      simp only [Fin.sum_univ_four, ex1TrigLeft_apply, hθB2, hθB3, ex1TrigBaseLeft_apply, hc01, θB,
        m, Set.indicator_of_mem htIcc, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (0 : Fin 4).1 % 2 = 0 by decide, show ¬ (1 : Fin 4).1 % 2 = 0 by decide,
        ↓reduceIte, mul_zero, zero_mul, zero_div, Real.cos_zero, add_zero] at hz
      simp only [Pi.zero_apply]
      rw [show Real.pi / 2 * t = 2 * Real.pi * (1 / 4) * t / 1 by ring]; linarith
    have h0 := ae_eq_zero_of_continuousOn_Icc (by norm_num : (0 : ℝ) < 1) hcont hae_B 0
      (Set.left_mem_Icc.mpr (by norm_num))
    simp only [mul_zero, Real.sin_zero, zero_mul, zero_sub, neg_eq_zero] at h0
    exact hq_pos.ne' h0
  · rw [ex1TrigOp_comp_eq_smul_comp_sq_iff]
    refine Filter.Eventually.of_forall fun r ↦ ?_
    simp only [zero_mul, Finset.sum_const_zero, Fin.sum_univ_four, ex1TrigLeft_apply, hθA2, hθA3,
      θA, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, one_mul, hc01]
    have hb0 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigLeft 0 1 1 m θB 0)
        (ex1TrigRight 1 k 0) = 2 * (1 / Real.pi) := by
      rw [ex1TrigLeft_eq_smul, pairingQ_smul_left, hq00]; simp [θB]
    have hb1 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigLeft 0 1 1 m θB 1)
        (ex1TrigRight 1 k 0) = -1 * (2 / Real.pi) := by
      rw [ex1TrigLeft_eq_smul, pairingQ_smul_left, hq10]; simp [θB]
    have hb2 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigLeft 0 1 1 m θB 2)
        (ex1TrigRight 1 k 0) = 0 := by rw [ex1TrigLeft_eq_smul, pairingQ_smul_left, hθB2, zero_mul]
    have hb3 : pairingQ volume (Set.Icc (0 : ℝ) 1) (ex1TrigLeft 0 1 1 m θB 3)
        (ex1TrigRight 1 k 0) = 0 := by rw [ex1TrigLeft_eq_smul, pairingQ_smul_left, hθB3, zero_mul]
    rw [hb0, hb1, hb2, hb3]; ring
  · rw [ex1Case1System_def]
    intro hsys
    have h00 := hsys 0 0
    simp only [hq00, θA, θB, Matrix.cons_val_zero, zero_mul] at h00
    exact one_div_ne_zero Real.pi_ne_zero (by linarith)

end ExampleOneCaseOneSystem

end Papers.arxiv_2305_04144
