module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v3), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.MonotoneOperator.PseudoMonotone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Core Definitions for ALCOR (arXiv:2311.04600)

This module defines the mathematical objects of the ALCOR resource allocation and time-sharing
framework from Behmandpoor, Eisen, Patrinos, and Moonen (`arXiv:2311.04600v3`):

* Active channel matrix `H_ξ`, user selection vector (USV) embedding, and unconstrained resource
  allocation (`eq:URA`, Definition `def:TSV`), plus Shannon data-rate utilities (`eq:data_rate`).
* Product Bernoulli probability measure `usvMeasure` (`D^ξ(κ)`) and activation probability maps
  `kappaMap` (`eq:F`) and `clampedKappaMap` (`algorithm.tex`).
* Time-sharing operator `timeSharingOp` (`F`), stochastic sample average `sampleAvgF` (`eq:meanF`),
  and inclusion operator `inclusionOp` (`T = -F + N_{ℝ₊ᴺ}`, built from `MonotoneOperator.opAdd`,
  `MonotoneOperator.ofFun`, `Optimization.erealIndicator`, and `Optimization.normalCone`).
* Projection onto the nonnegative orthant (`posPart`), weak Minty variational inequality
  (`SatisfiesWMVI`, reusing `MonotoneOperator.zeroSet` and `MonotoneOperator.SatisfiesWeakMintyOn`
  for Assumption `ass:mappings:3`), the forward operator `operatorH`, and the ALCOR
  extragradient-like recursion (`alg:centralized`) together with its convergence constants.
-/

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2311_04600

public section

/-! ### System Model, USV, and Product Bernoulli Measure -/

/-- The active channel matrix `H_ξ` obtained from the full channel matrix `H ∈ ℂ^{N × N}` by
zeroing out rows and columns corresponding to deactivated users (`ξ i = false`). -/
def activeChannel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (ξ : Fin N → Bool) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if ξ i && ξ j then H i j else 0

@[simp]
theorem activeChannel_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (ξ : Fin N → Bool)
    (i j : Fin N) :
    activeChannel H ξ i j = if ξ i && ξ j then H i j else 0 := by rfl

/-- Embeds a binary user selection vector (USV) `ξ ∈ {0, 1}^N` (Definition `def:TSV`) into the
canonical Euclidean space `ℝ^N`. -/
noncomputable def usvVec {N : ℕ} (ξ : Fin N → Bool) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => if ξ i then (1 : ℝ) else 0)

@[simp]
theorem usvVec_apply {N : ℕ} (ξ : Fin N → Bool) (i : Fin N) :
    usvVec ξ i = if ξ i then (1 : ℝ) else 0 := by rfl

theorem usvVec_injective {N : ℕ} : Function.Injective (@usvVec N) := by
  intro ξ₁ ξ₂ h
  funext i
  have hi : usvVec ξ₁ i = usvVec ξ₂ i := congrArg (fun v => v i) h
  simp only [usvVec_apply] at hi
  cases h₁ : ξ₁ i <;> cases h₂ : ξ₂ i <;> simp_all

/-- Unconstrained resource allocation output (`eq:URA`): active users (`ξ i = true`) receive the
trained policy output `policyOut i`, while deactivated users receive `0`. -/
def uraResource {N : ℕ} (policyOut : Fin N → ℝ) (ξ : Fin N → Bool) : Fin N → ℝ :=
  fun i => if ξ i then policyOut i else 0

@[simp]
theorem uraResource_apply {N : ℕ} (policyOut : Fin N → ℝ) (ξ : Fin N → Bool) (i : Fin N) :
    uraResource policyOut ξ i = if ξ i then policyOut i else 0 := by rfl

/-- Shannon data-rate utility
`R_i(H, p) = log₂(1 + |h_{ii}|² p_i / (σₙ² + ∑_{j ≠ i} |h_{ij}|² p_j))`
(`eq:data_rate`, Section `sec:sim`). -/
noncomputable def shannonDataRate {N : ℕ} (noiseVar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (p : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i =>
    Real.logb 2 (1 + (‖H i i‖ ^ 2 * p i) /
      (noiseVar + ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * p j))

@[simp]
theorem shannonDataRate_apply {N : ℕ} (noiseVar : ℝ) (H : Matrix (Fin N) (Fin N) ℂ)
    (p : Fin N → ℝ) (i : Fin N) :
    shannonDataRate noiseVar H p i =
      Real.logb 2 (1 + (‖H i i‖ ^ 2 * p i) /
        (noiseVar + ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * p j)) := by rfl

/-- Nonnegativity of `shannonDataRate` when `noiseVar > 0` and all transmit powers `p j ≥ 0`. -/
theorem shannonDataRate_nonneg {N : ℕ} {noiseVar : ℝ} (hnoise : 0 < noiseVar)
    (H : Matrix (Fin N) (Fin N) ℂ) {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) (i : Fin N) :
    0 ≤ shannonDataRate noiseVar H p i := by
  rw [shannonDataRate_apply]
  refine Real.logb_nonneg one_lt_two ?_
  have hden : 0 < noiseVar + ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * p j := by
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * p j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hp j)
    linarith
  have hnum : 0 ≤ ‖H i i‖ ^ 2 * p i := mul_nonneg (sq_nonneg _) (hp i)
  linarith [div_nonneg hnum hden.le]

/-- Applying `shannonDataRate` to the active channel matrix `activeChannel H ξ` agrees with
evaluating on the full channel `H` with masked URA powers `uraResource p ξ`. -/
theorem shannonDataRate_activeChannel_eq_uraResource {N : ℕ} (noiseVar : ℝ)
    (H : Matrix (Fin N) (Fin N) ℂ) (p : Fin N → ℝ) (ξ : Fin N → Bool) :
    shannonDataRate noiseVar (activeChannel H ξ) p =
      shannonDataRate noiseVar H (uraResource p ξ) := by
  ext i
  simp only [shannonDataRate_apply, activeChannel_apply, uraResource_apply]
  cases hξ : ξ i
  · simp
  · have hsum :
        (∑ j ∈ Finset.univ.erase i, ‖if ξ j then H i j else 0‖ ^ 2 * p j) =
          ∑ j ∈ Finset.univ.erase i, ‖H i j‖ ^ 2 * if ξ j then p j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      cases ξ j <;> simp
    simp only [Bool.true_and, ↓reduceIte, hsum]

/-- Product Bernoulli probability weight `∏ i, κ_i^{ξ_i} (1 - κ_i)^{1 - ξ_i}` for a USV `ξ`
under activation probabilities `κ : Fin N → ℝ`. -/
def bernoulliWeight {N : ℕ} (κ : Fin N → ℝ) (ξ : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if ξ i then κ i else 1 - κ i

theorem bernoulliWeight_def {N : ℕ} (κ : Fin N → ℝ) (ξ : Fin N → Bool) :
    bernoulliWeight κ ξ = ∏ i : Fin N, if ξ i then κ i else 1 - κ i := by rfl

theorem bernoulliWeight_nonneg {N : ℕ} {κ : Fin N → ℝ}
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) (ξ : Fin N → Bool) :
    0 ≤ bernoulliWeight κ ξ := by
  rw [bernoulliWeight_def]
  refine Finset.prod_nonneg fun i _ => ?_
  cases ξ i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hκ i).2]
  · simp only [↓reduceIte]; exact (hκ i).1

theorem sum_bernoulliWeight {N : ℕ} (κ : Fin N → ℝ) :
    ∑ ξ : Fin N → Bool, bernoulliWeight κ ξ = 1 := by
  simp_rw [bernoulliWeight_def]
  calc
    ∑ ξ : Fin N → Bool, ∏ i : Fin N, (if ξ i then κ i else 1 - κ i)
        = ∏ i : Fin N, ∑ b : Bool, (if b then κ i else 1 - κ i) := by
          simpa using
            (Fintype.prod_sum (fun (i : Fin N) (b : Bool) => if b then κ i else 1 - κ i)).symm
    _ = ∏ _i : Fin N, (1 : ℝ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
    _ = 1 := Finset.prod_const_one

/-- The product Bernoulli distribution `D^ξ(κ)` of the USV `ξ` (Definition `def:TSV`) as a
`MeasureTheory.Measure` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def usvMeasure {N : ℕ} (κ : Fin N → ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)) :=
  MeasureTheory.Measure.sum fun ξ : Fin N → Bool =>
    ENNReal.ofReal (bernoulliWeight κ ξ) • MeasureTheory.Measure.dirac (usvVec ξ)

theorem usvMeasure_def {N : ℕ} (κ : Fin N → ℝ) :
    usvMeasure κ = MeasureTheory.Measure.sum fun ξ : Fin N → Bool =>
      ENNReal.ofReal (bernoulliWeight κ ξ) • MeasureTheory.Measure.dirac (usvVec ξ) := by rfl

/-! ### Nonnegative Orthant, Activation Probability Map, and Time-Sharing Operator -/

/-- The nonnegative orthant `ℝ₊^N = {λ ∈ ℝ^N | ∀ i, 0 ≤ λ_i}` in `EuclideanSpace ℝ (Fin N)`. -/
def nonnegOrthant (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ i, 0 ≤ x i}

@[simp]
theorem mem_nonnegOrthant_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ nonnegOrthant N ↔ ∀ i, 0 ≤ x i := by rfl

theorem zero_mem_nonnegOrthant (N : ℕ) : (0 : EuclideanSpace ℝ (Fin N)) ∈ nonnegOrthant N := by
  intro i; simp

theorem nonnegOrthant_nonempty (N : ℕ) : (nonnegOrthant N).Nonempty :=
  ⟨0, zero_mem_nonnegOrthant N⟩

theorem isClosed_nonnegOrthant (N : ℕ) : IsClosed (nonnegOrthant N) := by
  have heq : nonnegOrthant N = ⋂ i : Fin N, {x : EuclideanSpace ℝ (Fin N) | 0 ≤ x i} := by
    ext x; simp [nonnegOrthant]
  rw [heq]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (EuclideanSpace.proj i).continuous

theorem convex_nonnegOrthant (N : ℕ) : Convex ℝ (nonnegOrthant N) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Activation probability map `κ_i(λ) = (c + λ_i) / max_ℓ (c + λ_ℓ)` (`eq:F` with `c = 1`, and
the generalized form in the remark of Lemma `lem:sufficientAss` for adjustable `c > 0`). -/
noncomputable def kappaMap {N : ℕ} [NeZero N] (c : ℝ) (lam : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i =>
    (c + lam i) / Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam l))

@[simp]
theorem kappaMap_apply {N : ℕ} [NeZero N] (c : ℝ) (lam : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    kappaMap c lam i =
      (c + lam i) / Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam l) := by rfl

theorem kappaMap_denom_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    {lam : EuclideanSpace ℝ (Fin N)} (hlam : lam ∈ nonnegOrthant N) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam l) := by
  have h0 : Fin N := ⟨0, NeZero.pos N⟩
  have hle : c + lam h0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam l) :=
    Finset.le_sup' (fun l => c + lam l) (Finset.mem_univ h0)
  linarith [hlam h0]

theorem kappaMap_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    {lam : EuclideanSpace ℝ (Fin N)} (hlam : lam ∈ nonnegOrthant N) (i : Fin N) :
    0 < kappaMap c lam i := by
  rw [kappaMap_apply]
  exact div_pos (by linarith [hlam i]) (kappaMap_denom_pos hc hlam)

theorem kappaMap_le_one {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    {lam : EuclideanSpace ℝ (Fin N)} (hlam : lam ∈ nonnegOrthant N) (i : Fin N) :
    kappaMap c lam i ≤ 1 := by
  rw [kappaMap_apply, div_le_one (kappaMap_denom_pos hc hlam)]
  exact Finset.le_sup' (fun l => c + lam l) (Finset.mem_univ i)

theorem kappaMap_mem_Icc {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    {lam : EuclideanSpace ℝ (Fin N)} (hlam : lam ∈ nonnegOrthant N) (i : Fin N) :
    kappaMap c lam i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_of_lt (kappaMap_pos hc hlam i), kappaMap_le_one hc hlam i⟩

/-- Stochastic utility gap `F̂(H_ξ) = u^{min} - U^{θ^L}(H_ξ)` (`eq:F`). -/
def hatF {N : ℕ} (uMin : EuclideanSpace ℝ (Fin N))
    (U : Matrix (Fin N) (Fin N) ℂ → EuclideanSpace ℝ (Fin N))
    (Hξ : Matrix (Fin N) (Fin N) ℂ) : EuclideanSpace ℝ (Fin N) :=
  uMin - U Hξ

@[simp]
theorem hatF_def {N : ℕ} (uMin : EuclideanSpace ℝ (Fin N))
    (U : Matrix (Fin N) (Fin N) ℂ → EuclideanSpace ℝ (Fin N))
    (Hξ : Matrix (Fin N) (Fin N) ℂ) :
    hatF uMin U Hξ = uMin - U Hξ := by rfl

/-- Expected time-sharing mapping `F(λ) = u^{min} - E_{ξ ~ D^ξ(κ(λ))}[E_H[U^{θ^L}(H_ξ)]]`
(`eq:F`), parameterized by `c > 0` (`c = 1` in `eq:F`). -/
noncomputable def timeSharingOp {N : ℕ} [NeZero N] (c : ℝ)
    (uMin : EuclideanSpace ℝ (Fin N))
    (expUtil : (Fin N → Bool) → EuclideanSpace ℝ (Fin N))
    (lam : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  uMin - ∑ ξ : Fin N → Bool, bernoulliWeight (kappaMap c lam) ξ • expUtil ξ

theorem timeSharingOp_def {N : ℕ} [NeZero N] (c : ℝ)
    (uMin : EuclideanSpace ℝ (Fin N))
    (expUtil : (Fin N → Bool) → EuclideanSpace ℝ (Fin N))
    (lam : EuclideanSpace ℝ (Fin N)) :
    timeSharingOp c uMin expUtil lam =
      uMin - ∑ ξ : Fin N → Bool, bernoulliWeight (kappaMap c lam) ξ • expUtil ξ := by rfl

/-- Minibatch sample average `F̂̄(H_ξ^k) = (1 / B) ∑_{j=1}^B F̂(H_ξ^{k,j})` (`eq:meanF`). -/
noncomputable def sampleAvgF {N B : ℕ} (samples : Fin B → EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  ((B : ℝ)⁻¹) • ∑ j : Fin B, samples j

theorem sampleAvgF_def {N B : ℕ} (samples : Fin B → EuclideanSpace ℝ (Fin N)) :
    sampleAvgF samples = ((B : ℝ)⁻¹) • ∑ j : Fin B, samples j := by rfl

/-! ### Set-Valued Operators, Normal Cone, Inclusion Problem, and Resolvent -/

/-- Convex indicator function `δ_{ℝ₊^N} : ℝ^N → EReal` taking `0` on `ℝ₊^N` and `+∞` outside. -/
noncomputable def orthantIndicator (N : ℕ) : EuclideanSpace ℝ (Fin N) → EReal :=
  Optimization.erealIndicator (nonnegOrthant N)

theorem orthantIndicator_def (N : ℕ) :
    orthantIndicator N = Optimization.erealIndicator (nonnegOrthant N) := by rfl

/-- Convex subdifferential `A(λ) = ∂δ_{ℝ₊^N}(λ)` of the orthant indicator. -/
noncomputable def orthantSubdiff (N : ℕ) (lam : EuclideanSpace ℝ (Fin N)) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  Optimization.erealSubdifferential (orthantIndicator N) lam

theorem orthantSubdiff_eq_normalCone (N : ℕ) (lam : EuclideanSpace ℝ (Fin N)) :
    orthantSubdiff N lam = Optimization.normalCone (nonnegOrthant N) lam :=
  Optimization.erealSubdifferential_erealIndicator_eq_normalCone (nonnegOrthant N) lam

/-- Explicit coordinate characterization of the normal cone `N_{ℝ₊^N}(λ)`: `v ∈ N_{ℝ₊^N}(λ)` iff
`λ ≥ 0`, `v ≤ 0`, and `λ_i v_i = 0` for all `i`. -/
theorem mem_orthantNormalCone_iff {N : ℕ} {lam v : EuclideanSpace ℝ (Fin N)} :
    v ∈ Optimization.normalCone (nonnegOrthant N) lam ↔
      (∀ i, 0 ≤ lam i) ∧ (∀ i, v i ≤ 0) ∧ (∀ i, lam i * v i = 0) := by
  rw [Optimization.mem_normalCone_iff]
  constructor
  · rintro ⟨hlam, hinner⟩
    have hv_le : ∀ i, v i ≤ 0 := by
      intro i
      let y : EuclideanSpace ℝ (Fin N) :=
        WithLp.toLp 2 (fun j => if j = i then lam i + 1 else lam j)
      have hy : y ∈ nonnegOrthant N := by
        intro j
        by_cases hj : j = i
        · subst hj; simp only [y, ↓reduceIte]; linarith [hlam j]
        · simp only [y, hj, ↓reduceIte]; exact hlam j
      have h := hinner y hy
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simp only [star_trivial, dotProduct, PiLp.sub_apply, y] at h
      have hsum :
          ∑ j : Fin N, ((if j = i then lam i + 1 else lam j) - lam j) * v j = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    have hcomp : ∀ i, lam i * v i = 0 := by
      intro i
      have hle0 : lam i * v i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hlam i) (hv_le i)
      let y : EuclideanSpace ℝ (Fin N) :=
        WithLp.toLp 2 (fun j => if j = i then 0 else lam j)
      have hy : y ∈ nonnegOrthant N := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [y]
        · simp [y, hj, hlam j]
      have h := hinner y hy
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simp only [star_trivial, dotProduct, PiLp.sub_apply, y] at h
      have hsum :
          ∑ j : Fin N, ((if j = i then 0 else lam j) - lam j) * v j = -(lam i * v i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    exact ⟨hlam, hv_le, hcomp⟩
  · rintro ⟨hlam, hv_le, hcomp⟩
    refine ⟨hlam, fun y hy => ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    refine Finset.sum_nonpos fun i _ => ?_
    calc
      (y i - lam i) * v i = y i * v i - lam i * v i := by ring
      _ = y i * v i := by rw [hcomp i, sub_zero]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hy i) (hv_le i)

/-- The normal cone `Optimization.normalCone (nonnegOrthant N)` is set-monotone. -/
theorem orthantNormalCone_monotone (N : ℕ) :
    MonotoneOperator.IsSetMonotone (Optimization.normalCone (nonnegOrthant N)) := by
  intro x x' v v' hv hv'
  rw [Optimization.mem_normalCone_iff] at hv hv'
  have h1 : ⟪v, x' - x⟫_ℝ ≤ 0 := hv.2 x' hv'.1
  have h2 : ⟪v', x - x'⟫_ℝ ≤ 0 := hv'.2 x hv.1
  have hsub : ⟪x - x', v - v'⟫_ℝ = -⟪v, x' - x⟫_ℝ - ⟪v', x - x'⟫_ℝ := by
    rw [real_inner_comm, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  linarith

/-- Monotone inclusion operator `T(λ) = -F(λ) + N_{ℝ₊^N}(λ)` associated with the time-sharing
problem `F(λ) ≤ 0`, `λ ∈ ℝ₊^N` and Algorithm 1 (`H(x) = x + γ F(x)`). -/
noncomputable def inclusionOp {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (lam : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  MonotoneOperator.opAdd (MonotoneOperator.ofFun fun x => -F x)
    (Optimization.normalCone (nonnegOrthant N)) lam

theorem mem_inclusionOp_iff {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lam w : EuclideanSpace ℝ (Fin N)} :
    w ∈ inclusionOp F lam ↔
      ∃ a ∈ Optimization.normalCone (nonnegOrthant N) lam, w = -F lam + a := by
  rw [inclusionOp, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, a, ha, rfl⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hu
    exact ⟨a, ha, by rw [hu]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨-F lam, MonotoneOperator.mem_ofFun_iff.mpr rfl, a, ha, rfl⟩

/-- Literal sign variant `T_lit(λ) = F(λ) + N_{ℝ₊^N}(λ)` written in Appendix A.2
(`eq:timesharing:inclusion`), defined here solely to state the sign counterexample. -/
noncomputable def literalInclusionOp {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (lam : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  MonotoneOperator.opAdd (MonotoneOperator.ofFun F)
    (Optimization.normalCone (nonnegOrthant N)) lam

theorem mem_literalInclusionOp_iff {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lam w : EuclideanSpace ℝ (Fin N)} :
    w ∈ literalInclusionOp F lam ↔
      ∃ a ∈ Optimization.normalCone (nonnegOrthant N) lam, w = F lam + a := by
  rw [literalInclusionOp, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, a, ha, rfl⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hu
    exact ⟨a, ha, by rw [hu]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨F lam, MonotoneOperator.mem_ofFun_iff.mpr rfl, a, ha, rfl⟩

/-- Equivalence of `0 ∈ T(λ)` with feasibility `λ ≥ 0`, `F(λ) ≤ 0`, and complementarity
`λ_i F_i(λ) = 0` (Appendix A.2, conditions 1 and 2). -/
theorem zero_mem_inclusionOp_iff {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lam : EuclideanSpace ℝ (Fin N)} :
    0 ∈ inclusionOp F lam ↔
      (∀ i, 0 ≤ lam i) ∧ (∀ i, F lam i ≤ 0) ∧ (∀ i, lam i * F lam i = 0) := by
  rw [mem_inclusionOp_iff]
  constructor
  · rintro ⟨a, ha, h0⟩
    have haeq : a = F lam := by
      have := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0.symm : a - F lam = 0)
      exact this
    subst haeq
    exact mem_orthantNormalCone_iff.mp ha
  · intro h
    exact ⟨F lam, mem_orthantNormalCone_iff.mpr h, by simp⟩

/-- Componentwise positive part `max(0, h)`, which is the projection onto `ℝ₊^N` and the
resolvent `(id + γ N_{ℝ₊^N})⁻¹(h)` (Algorithm 1, Step 4). -/
noncomputable def posPart {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => max 0 (h i))

@[simp]
theorem posPart_apply {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    posPart h i = max 0 (h i) := by rfl

theorem posPart_mem_nonnegOrthant {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) :
    posPart h ∈ nonnegOrthant N :=
  fun i => le_max_left 0 (h i)

theorem sub_posPart_mem_normalCone {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) :
    h - posPart h ∈ Optimization.normalCone (nonnegOrthant N) (posPart h) := by
  rw [mem_orthantNormalCone_iff]
  refine ⟨posPart_mem_nonnegOrthant h, fun i => ?_, fun i => ?_⟩
  · simp only [PiLp.sub_apply, posPart_apply]
    linarith [le_max_right (0 : ℝ) (h i)]
  · simp only [PiLp.sub_apply, posPart_apply]
    rcases le_total (h i) 0 with hle | hge
    · simp [max_eq_left hle]
    · simp [max_eq_right hge]

theorem posPart_eq_metricProj {N : ℕ} (h : EuclideanSpace ℝ (Fin N)) :
    posPart h = Optimization.metricProj (nonnegOrthant N) h := by
  rw [Optimization.eq_metricProj_iff (nonnegOrthant_nonempty N)
    (isClosed_nonnegOrthant N) (convex_nonnegOrthant N)]
  exact Optimization.mem_normalCone_iff.mp (sub_posPart_mem_normalCone h)

theorem continuous_posPart {N : ℕ} : Continuous (@posPart N) := by
  have heq : (@posPart N) = Optimization.metricProj (nonnegOrthant N) :=
    funext posPart_eq_metricProj
  rw [heq]
  exact Optimization.continuous_metricProj (nonnegOrthant N)

theorem measurable_posPart {N : ℕ} : Measurable (@posPart N) :=
  continuous_posPart.measurable

/-- Nonexpansiveness (`1`-Lipschitzness) of the orthant projection `posPart`. -/
theorem norm_posPart_sub_le {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    ‖posPart x - posPart y‖ ≤ ‖x - y‖ := by
  rw [posPart_eq_metricProj, posPart_eq_metricProj, ← dist_eq_norm, ← dist_eq_norm]
  simpa using (Optimization.lipschitzWith_one_metricProj (nonnegOrthant N)).dist_le_mul x y

/-- Clamped activation probability map `κ(max(0, λ))`, extending `kappaMap` cleanly to all
`λ ∈ ℝ^N` (`algorithm.tex:11`) so probabilities remain in `(0, 1]` on negative iterates. -/
noncomputable def clampedKappaMap {N : ℕ} [NeZero N] (c : ℝ) (lam : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  kappaMap c (posPart lam)

theorem clampedKappaMap_def {N : ℕ} [NeZero N] (c : ℝ) (lam : EuclideanSpace ℝ (Fin N)) :
    clampedKappaMap c lam = kappaMap c (posPart lam) := by rfl

@[simp]
theorem clampedKappaMap_apply {N : ℕ} [NeZero N] (c : ℝ) (lam : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    clampedKappaMap c lam i =
      (c + max 0 (lam i)) /
        Finset.univ.sup' Finset.univ_nonempty (fun l => c + max 0 (lam l)) := by
  simp [clampedKappaMap_def, kappaMap_apply, posPart_apply]

theorem clampedKappaMap_eq_kappaMap {N : ℕ} [NeZero N] (c : ℝ)
    {lam : EuclideanSpace ℝ (Fin N)} (hlam : lam ∈ nonnegOrthant N) :
    clampedKappaMap c lam = kappaMap c lam := by
  rw [clampedKappaMap_def]
  congr 1
  ext i
  rw [posPart_apply, max_eq_right (hlam i)]

theorem clampedKappaMap_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    0 < clampedKappaMap c lam i :=
  kappaMap_pos hc (posPart_mem_nonnegOrthant lam) i

theorem clampedKappaMap_le_one {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    clampedKappaMap c lam i ≤ 1 :=
  kappaMap_le_one hc (posPart_mem_nonnegOrthant lam) i

theorem clampedKappaMap_mem_Icc {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    (lam : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    clampedKappaMap c lam i ∈ Set.Icc (0 : ℝ) 1 :=
  kappaMap_mem_Icc hc (posPart_mem_nonnegOrthant lam) i

/-- Forward operator `H(x) = x + γ F(x)` (`eq:H`). -/
def operatorH {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x + γ • F x

@[simp]
theorem operatorH_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    operatorH F γ x = x + γ • F x := by rfl

/-- Resolvent inclusion (`appendix/conv.tex:178-180`): for `λ = max(0, h)` and `γ > 0`,
`γ⁻¹ • (h - H(λ)) ∈ T(λ)`. -/
theorem resolvent_mem_inclusionOp {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {γ : ℝ} (hγ : 0 < γ) (h : EuclideanSpace ℝ (Fin N)) :
    γ⁻¹ • (h - operatorH F γ (posPart h)) ∈ inclusionOp F (posPart h) := by
  rw [mem_inclusionOp_iff]
  refine ⟨γ⁻¹ • (h - posPart h),
    Optimization.smul_mem_normalCone (inv_nonneg.mpr (le_of_lt hγ))
      (sub_posPart_mem_normalCone h), ?_⟩
  rw [operatorH_def]
  have hγne : γ ≠ 0 := ne_of_gt hγ
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
  field_simp [hγne]
  ring

/-- Distance-to-inclusion bound (`appendix/conv.tex:178`):
`dist(0, T(λ))² ≤ γ⁻² ‖h - H(λ)‖²` for `λ = max(0, h)` and `γ > 0`. -/
theorem infDist_zero_inclusionOp_sq_le {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {γ : ℝ} (hγ : 0 < γ) (h : EuclideanSpace ℝ (Fin N)) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F (posPart h)) ^ 2 ≤
      (1 / γ ^ 2) * ‖h - operatorH F γ (posPart h)‖ ^ 2 := by
  set v := γ⁻¹ • (h - operatorH F γ (posPart h))
  have hv : v ∈ inclusionOp F (posPart h) := resolvent_mem_inclusionOp F hγ h
  have hdist : Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F (posPart h)) ≤ ‖v‖ := by
    simpa [dist_zero_left] using
      Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin N))) hv
  have h0 : 0 ≤ Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F (posPart h)) :=
    Metric.infDist_nonneg
  have hsq : Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F (posPart h)) ^ 2 ≤
      ‖v‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg v]) hdist
  have hnorm : ‖v‖ ^ 2 = (1 / γ ^ 2) * ‖h - operatorH F γ (posPart h)‖ ^ 2 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hγ, mul_pow, inv_pow,
      one_div]
  linarith

/-- Weak Minty Variational Inequality (WMVI, Assumption `ass:mappings:3`): there exists a nonempty
set `S⋆ ⊆ MonotoneOperator.zeroSet T` on which `T` satisfies
`MonotoneOperator.SatisfiesWeakMintyOn (-ρ) S⋆ T`, i.e., `⟨v, λ - λ⋆⟩ ≥ ρ ‖v‖²` for all
`λ⋆ ∈ S⋆` and `(λ, v) ∈ gph T`. -/
def SatisfiesWMVI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → Set E) (Sstar : Set E) (ρ : ℝ) : Prop :=
  Sstar.Nonempty ∧ Sstar ⊆ MonotoneOperator.zeroSet T ∧
    MonotoneOperator.SatisfiesWeakMintyOn (-ρ) Sstar T

theorem satisfiesWMVI_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → Set E} {Sstar : Set E} {ρ : ℝ} :
    SatisfiesWMVI T Sstar ρ ↔
      Sstar.Nonempty ∧ Sstar ⊆ MonotoneOperator.zeroSet T ∧
        ∀ lamStar ∈ Sstar, ∀ lam v, v ∈ T lam → ρ * ‖v‖ ^ 2 ≤ ⟪v, lam - lamStar⟫_ℝ := by
  simp only [SatisfiesWMVI, MonotoneOperator.satisfiesWeakMintyOn_iff, neg_neg]

/-- Characterization of `SatisfiesWMVI` in terms of pointwise `MonotoneOperator.IsWeakMintyAt`. -/
theorem satisfiesWMVI_iff_isWeakMintyAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → Set E} {Sstar : Set E} {ρ : ℝ} :
    SatisfiesWMVI T Sstar ρ ↔
      Sstar.Nonempty ∧ Sstar ⊆ MonotoneOperator.zeroSet T ∧
        ∀ lamStar ∈ Sstar, MonotoneOperator.IsWeakMintyAt (-ρ) T lamStar := by
  simp only [satisfiesWMVI_iff, MonotoneOperator.isWeakMintyAt_iff, neg_neg]

/-! ### ALCOR Algorithm 1 Recursion and Convergence Constants -/

/-- State tuple `(barLamPrev, barLam, hPrev)` of Algorithm 1 (ALCOR) prior to iteration `k`,
satisfying `barLamPrev 0 = barLam 0 = barLamInit` and `hPrev 0 = hInit`. -/
noncomputable def alcorTuple {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ)
    (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)
  | 0, ω => (barLamInit ω, barLamInit ω, hInit ω)
  | k + 1, ω =>
      let st := alcorTuple α γ barG G barLamInit hInit k ω
      let h_k := st.2.1 + γ • barG k ω + (1 - α k) • (st.2.2 - st.1 - γ • barG k ω)
      let lam_k := posPart h_k
      let barLam_next := st.2.1 - α k • (h_k - lam_k - γ • G k ω)
      (st.2.1, barLam_next, h_k)

/-- Base iterate `λ̄^k` of Algorithm 1 (with `λ̄^0 = barLamInit`). -/
noncomputable def alcorBarLam {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N) :=
  (alcorTuple α γ barG G barLamInit hInit k ω).2.1

/-- Previous base iterate `λ̄^{k-1}` of Algorithm 1 (with `λ̄^{-1} = λ̄^0 = barLamInit`). -/
noncomputable def alcorBarLamPrev {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N) :=
  (alcorTuple α γ barG G barLamInit hInit k ω).1

/-- Previous auxiliary iterate `h^{k-1}` of Algorithm 1 (with `h^{-1} = hInit`). -/
noncomputable def alcorHPrev {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N) :=
  (alcorTuple α γ barG G barLamInit hInit k ω).2.2

/-- Intermediate iterate `h^k` of Algorithm 1 (Step 3, `alg:step:2`). -/
noncomputable def alcorH {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N) :=
  alcorBarLam α γ barG G barLamInit hInit k ω + γ • barG k ω +
    (1 - α k) • (alcorHPrev α γ barG G barLamInit hInit k ω -
      alcorBarLamPrev α γ barG G barLamInit hInit k ω - γ • barG k ω)

/-- Projected iterate `λ^k = max(0, h^k)` of Algorithm 1 (Step 4, `alg:step:3`). -/
noncomputable def alcorLam {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N) :=
  posPart (alcorH α γ barG G barLamInit hInit k ω)

@[simp]
theorem alcorBarLam_zero {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    alcorBarLam α γ barG G barLamInit hInit 0 ω = barLamInit ω := by rfl

@[simp]
theorem alcorBarLamPrev_zero {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    alcorBarLamPrev α γ barG G barLamInit hInit 0 ω = barLamInit ω := by rfl

@[simp]
theorem alcorHPrev_zero {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (ω : Ω) :
    alcorHPrev α γ barG G barLamInit hInit 0 ω = hInit ω := by rfl

@[simp]
theorem alcorBarLamPrev_succ {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    alcorBarLamPrev α γ barG G barLamInit hInit (k + 1) ω =
      alcorBarLam α γ barG G barLamInit hInit k ω := by rfl

@[simp]
theorem alcorHPrev_succ {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    alcorHPrev α γ barG G barLamInit hInit (k + 1) ω =
      alcorH α γ barG G barLamInit hInit k ω := by rfl

theorem alcorH_eq {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    alcorH α γ barG G barLamInit hInit k ω =
      alcorBarLam α γ barG G barLamInit hInit k ω + γ • barG k ω +
        (1 - α k) • (alcorHPrev α γ barG G barLamInit hInit k ω -
          alcorBarLamPrev α γ barG G barLamInit hInit k ω - γ • barG k ω) := by rfl

theorem alcorLam_eq {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    alcorLam α γ barG G barLamInit hInit k ω =
      posPart (alcorH α γ barG G barLamInit hInit k ω) := by rfl

theorem alcorBarLam_succ {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) :
    alcorBarLam α γ barG G barLamInit hInit (k + 1) ω =
      alcorBarLam α γ barG G barLamInit hInit k ω -
        α k • (alcorH α γ barG G barLamInit hInit k ω -
          alcorLam α γ barG G barLamInit hInit k ω - γ • G k ω) := by rfl

/-- Componentwise evaluation of `alcorH` at user `i` (`distributedALCOR.tex:6-7`). -/
@[simp]
theorem alcorH_apply {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) (i : Fin N) :
    alcorH α γ barG G barLamInit hInit k ω i =
      alcorBarLam α γ barG G barLamInit hInit k ω i + γ * barG k ω i +
        (1 - α k) * (alcorHPrev α γ barG G barLamInit hInit k ω i -
          alcorBarLamPrev α γ barG G barLamInit hInit k ω i - γ * barG k ω i) := by
  simp [alcorH_eq]

/-- Componentwise evaluation of `alcorLam` at user `i` (`distributedALCOR.tex:6-7`). -/
@[simp]
theorem alcorLam_apply {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) (i : Fin N) :
    alcorLam α γ barG G barLamInit hInit k ω i =
      max 0 (alcorH α γ barG G barLamInit hInit k ω i) := by
  simp [alcorLam_eq]

/-- Componentwise evaluation of `alcorBarLam` at step `k + 1` (`distributedALCOR.tex:6-7`). -/
@[simp]
theorem alcorBarLam_succ_apply {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ) (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)) (k : ℕ) (ω : Ω) (i : Fin N) :
    alcorBarLam α γ barG G barLamInit hInit (k + 1) ω i =
      alcorBarLam α γ barG G barLamInit hInit k ω i -
        α k * (alcorH α γ barG G barLamInit hInit k ω i -
          alcorLam α γ barG G barLamInit hInit k ω i - γ * G k ω i) := by
  simp [alcorBarLam_succ]

/-- Distributed coordinatewise decoupling (`rem:distributed`, `distributedALCOR.tex:6-7`):
for any user `i`, the local ALCOR variables `(barLamPrev, barLam, hPrev, h, lam)` at step `k`
depend solely on the initial local values and local gradient coordinate sequences at index `i`. -/
theorem alcor_coordinatewise_decoupling {N : ℕ} {Ω : Type*}
    (α : ℕ → ℝ) (γ : ℝ)
    (barG₁ G₁ barG₂ G₂ : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit₁ hInit₁ barLamInit₂ hInit₂ : Ω → EuclideanSpace ℝ (Fin N))
    (ω : Ω) (i : Fin N)
    (hBarInit : barLamInit₁ ω i = barLamInit₂ ω i) (hHInit : hInit₁ ω i = hInit₂ ω i) :
    ∀ k : ℕ,
      (∀ m ≤ k, barG₁ m ω i = barG₂ m ω i) →
      (∀ m < k, G₁ m ω i = G₂ m ω i) →
      alcorBarLamPrev α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorBarLamPrev α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i ∧
      alcorBarLam α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorBarLam α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i ∧
      alcorHPrev α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorHPrev α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i ∧
      alcorH α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorH α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i ∧
      alcorLam α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorLam α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i := by
  have hprefix : ∀ k : ℕ,
      (∀ m < k, barG₁ m ω i = barG₂ m ω i) →
      (∀ m < k, G₁ m ω i = G₂ m ω i) →
      alcorBarLamPrev α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorBarLamPrev α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i ∧
      alcorBarLam α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorBarLam α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i ∧
      alcorHPrev α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
        alcorHPrev α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i := by
    intro k
    induction k with
    | zero =>
      intro _ _
      exact ⟨hBarInit, hBarInit, hHInit⟩
    | succ k ih =>
      intro hbarG hG
      obtain ⟨hblp, hbl, hhp⟩ := ih (fun m hm => hbarG m (Nat.lt_succ_of_lt hm))
        (fun m hm => hG m (Nat.lt_succ_of_lt hm))
      have hbarGk : barG₁ k ω i = barG₂ k ω i := hbarG k (Nat.lt_succ_self k)
      have hGk : G₁ k ω i = G₂ k ω i := hG k (Nat.lt_succ_self k)
      have hHk : alcorH α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
          alcorH α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i := by
        simp only [alcorH_apply, hbl, hhp, hblp, hbarGk]
      have hLamk : alcorLam α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
          alcorLam α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i := by
        simp only [alcorLam_apply, hHk]
      refine ⟨hbl, ?_, hHk⟩
      simp only [alcorBarLam_succ_apply, hbl, hHk, hLamk, hGk]
  intro k hbarG hG
  obtain ⟨hblp, hbl, hhp⟩ := hprefix k (fun m hm => hbarG m (Nat.le_of_lt hm)) hG
  have hbarGk : barG₁ k ω i = barG₂ k ω i := hbarG k le_rfl
  have hHk : alcorH α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
      alcorH α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i := by
    simp only [alcorH_apply, hbl, hhp, hblp, hbarGk]
  have hLamk : alcorLam α γ barG₁ G₁ barLamInit₁ hInit₁ k ω i =
      alcorLam α γ barG₂ G₂ barLamInit₂ hInit₂ k ω i := by
    simp only [alcorLam_apply, hHk]
  exact ⟨hblp, hbl, hhp, hHk, hLamk⟩

/-- Constant `A` in Theorem `thm:conv` (`appendix/conv.tex:10`). -/
noncomputable def alcorA (αMax γ L_F : ℝ) : ℝ :=
  3 * (1 / (Real.sqrt αMax * (1 - γ * L_F) ^ 2) + (1 - Real.sqrt αMax) / Real.sqrt αMax)

theorem alcorA_def (αMax γ L_F : ℝ) :
    alcorA αMax γ L_F =
      3 * (1 / (Real.sqrt αMax * (1 - γ * L_F) ^ 2) +
        (1 - Real.sqrt αMax) / Real.sqrt αMax) := by rfl

/-- Constant `μ̄` in Theorem `thm:conv` (`appendix/conv.tex:6`). -/
noncomputable def alcorMuBar (ρ γ αMax αBar L_F : ℝ) : ℝ :=
  2 * (ρ / γ) + (1 - Real.sqrt αMax) / (1 + Real.sqrt αMax) - αMax -
    2 * αBar * γ ^ 2 * L_F ^ 2 * alcorA αMax γ L_F

theorem alcorMuBar_def (ρ γ αMax αBar L_F : ℝ) :
    alcorMuBar ρ γ αMax αBar L_F =
      2 * (ρ / γ) + (1 - Real.sqrt αMax) / (1 + Real.sqrt αMax) - αMax -
        2 * αBar * γ ^ 2 * L_F ^ 2 * alcorA αMax γ L_F := by rfl

/-- Constant `Q` in Theorem `thm:conv` (`appendix/conv.tex:17`). -/
noncomputable def alcorQ (αMax γ L_F : ℝ) : ℝ :=
  γ ^ 2 * alcorA αMax γ L_F + γ ^ 2 * αMax * (alcorA αMax γ L_F / 3 + γ ^ 2)

theorem alcorQ_def (αMax γ L_F : ℝ) :
    alcorQ αMax γ L_F =
      γ ^ 2 * alcorA αMax γ L_F + γ ^ 2 * αMax * (alcorA αMax γ L_F / 3 + γ ^ 2) := by rfl

end

end Papers.arxiv_2311_04600
