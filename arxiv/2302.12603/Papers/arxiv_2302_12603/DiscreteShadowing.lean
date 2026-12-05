module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, Xiao Tang,
   "Parameterized shadowing for nonautonomous dynamics", arXiv:2302.12603,
   https://arxiv.org/abs/2302.12603, DOI: https://doi.org/10.1016/j.jmaa.2023.127584. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Discrete-Time Nonautonomous Shadowing and Exponential Dichotomies

Discrete-time nonautonomous shadowing on real Banach spaces: two-sided invertible linear
propagators, discrete Green kernels and Green sum operators on `ℤ →ᵇ X`, the shadowing contraction
operator and unique shadowing theorem without hyperbolicity, and discrete exponential dichotomies
with parameterized Hyers–Ulam shadowing.

## Main declarations

- `Papers.arxiv_2302_12603.IsLinearDiffSol`,
  `Papers.arxiv_2302_12603.HasNoNonzeroBoundedLinearDiffSol`: homogeneous linear difference
  solutions `x (n + 1) = A n (x n)` on `ℤ` and absence of nonzero bounded solutions.
- `Papers.arxiv_2302_12603.discretePropagator`,
  `Papers.arxiv_2302_12603.discretePropagator_comp`,
  `Papers.arxiv_2302_12603.discretePropagator_symm`,
  `Papers.arxiv_2302_12603.isLinearDiffSol_iff_discretePropagator`: two-sided invertible discrete
  cocycle `\mathcal{A}(m, n)`.
- `Papers.arxiv_2302_12603.discreteGreenKernel`,
  `Papers.arxiv_2302_12603.IsSemilinearDiffSol`,
  `Papers.arxiv_2302_12603.discreteContractionConst`,
  `Papers.arxiv_2302_12603.discreteErrorConst`: discrete Green kernel `\hat{\mathcal{G}}(m, n)`,
  semilinear difference equation, and constants `\hat{q}`, `\hat{L}`.
- `Papers.arxiv_2302_12603.discreteGreenSum`,
  `Papers.arxiv_2302_12603.summable_discreteGreenKernel_apply`,
  `Papers.arxiv_2302_12603.norm_discreteGreenSum_le`,
  `Papers.arxiv_2302_12603.discreteGreenSum_succ`,
  `Papers.arxiv_2302_12603.discreteGreenSumBCF`: discrete Green series operator, norm bounds, and
  `ℤ →ᵇ X` lift.
- `Papers.arxiv_2302_12603.discreteResidual`,
  `Papers.arxiv_2302_12603.discreteShadowingOpFun`,
  `Papers.arxiv_2302_12603.discreteShadowingOp`,
  `Papers.arxiv_2302_12603.norm_discreteShadowingOp_le`,
  `Papers.arxiv_2302_12603.norm_discreteShadowingOp_sub_le`,
  `Papers.arxiv_2302_12603.discreteShadowingOp_eq_iff_isSemilinearDiffSol`: shadowing operator
  `\hat{\mathcal{T}}`.
- `Papers.arxiv_2302_12603.existsUnique_isSemilinearDiffSol`,
  `Papers.arxiv_2302_12603.discreteShadowingFixedPoint`,
  `Papers.arxiv_2302_12603.discreteShadowedSol`: unique discrete shadowing and non-dependent
  shadowed trajectory.
- `Papers.arxiv_2302_12603.HasDiscreteExponentialDichotomy`,
  `Papers.arxiv_2302_12603.HasDiscreteExponentialDichotomy.hasNoNonzeroBoundedLinearDiffSol`,
  `Papers.arxiv_2302_12603.tsum_exp_neg_mul_abs_sub`,
  `Papers.arxiv_2302_12603.existsUnique_isSemilinearDiffSol_of_exponentialDichotomy`: discrete
  exponential dichotomy, two-sided geometric series, and discrete Hyers–Ulam shadowing.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12603`,
`\label{sec: discrete time}`, Section 4 lines 952–1044 and Remark 3 lines 1293–1295):
- `\label{eq: linear difference eq}`: `Papers.arxiv_2302_12603.IsLinearDiffSol`,
  `Papers.arxiv_2302_12603.HasNoNonzeroBoundedLinearDiffSol`.
- `\label{eq: def cocycle}`: `Papers.arxiv_2302_12603.discretePropagator`,
  `Papers.arxiv_2302_12603.discretePropagator_comp`,
  `Papers.arxiv_2302_12603.discretePropagator_symm`,
  `Papers.arxiv_2302_12603.isLinearDiffSol_iff_discretePropagator`.
- `\label{def: G}`: `Papers.arxiv_2302_12603.discreteGreenKernel`,
  `Papers.arxiv_2302_12603.discreteGreenSum`, `Papers.arxiv_2302_12603.discreteGreenSum_succ`,
  `Papers.arxiv_2302_12603.discreteGreenSumBCF`.
- `\label{eq: semilinear disc}`, `\label{contr disc}`, `\label{L disc}`:
  `Papers.arxiv_2302_12603.IsSemilinearDiffSol`,
  `Papers.arxiv_2302_12603.discreteContractionConst`,
  `Papers.arxiv_2302_12603.discreteErrorConst`.
- `\label{theo: shadowing}`: `Papers.arxiv_2302_12603.discreteShadowingOp`,
  `Papers.arxiv_2302_12603.existsUnique_isSemilinearDiffSol`,
  `Papers.arxiv_2302_12603.discreteShadowedSol`.
- Remark 3 (`\label{sec: Hyers-Ulam cont}`, `\label{hh}`):
  `Papers.arxiv_2302_12603.HasDiscreteExponentialDichotomy`,
  `Papers.arxiv_2302_12603.tsum_exp_neg_mul_abs_sub`,
  `Papers.arxiv_2302_12603.existsUnique_isSemilinearDiffSol_of_exponentialDichotomy`.

-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2302_12603

open BoundedContinuousFunction Filter Set Topology

/-! ### Section 4 carriers and two-sided discrete cocycle -/

section PropagatorAndKernel
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A sequence `x : ℤ → X` solves the homogeneous nonautonomous linear difference equation
`x (n + 1) = A n (x n)` for all `n : ℤ`. -/
def IsLinearDiffSol (A : ℤ → X ≃L[ℝ] X) (x : ℤ → X) : Prop := ∀ n : ℤ, x (n + 1) = A n (x n)
lemma isLinearDiffSol_def (A : ℤ → X ≃L[ℝ] X) (x : ℤ → X) :
    IsLinearDiffSol A x ↔ ∀ n : ℤ, x (n + 1) = A n (x n) := Iff.rfl
@[simp, grind =] lemma isLinearDiffSol_iff {A : ℤ → X ≃L[ℝ] X} {x : ℤ → X} :
    IsLinearDiffSol A x ↔ ∀ n : ℤ, x (n + 1) = A n (x n) := Iff.rfl
/-- The homogeneous linear difference equation `x (n + 1) = A n (x n)` admits no nonzero bounded
solution on `ℤ`. -/
def HasNoNonzeroBoundedLinearDiffSol (A : ℤ → X ≃L[ℝ] X) : Prop :=
  ∀ x : ℤ → X, IsLinearDiffSol A x → Bornology.IsBounded (Set.range x) → x = 0
lemma hasNoNonzeroBoundedLinearDiffSol_def (A : ℤ → X ≃L[ℝ] X) :
    HasNoNonzeroBoundedLinearDiffSol A ↔
      ∀ x : ℤ → X, IsLinearDiffSol A x → Bornology.IsBounded (Set.range x) → x = 0 := Iff.rfl
@[simp, grind =] lemma hasNoNonzeroBoundedLinearDiffSol_iff {A : ℤ → X ≃L[ℝ] X} :
    HasNoNonzeroBoundedLinearDiffSol A ↔
      ∀ x : ℤ → X, IsLinearDiffSol A x → Bornology.IsBounded (Set.range x) → x = 0 := Iff.rfl
/-- Forward product `A (n + d - 1) ∘ ⋯ ∘ A n` of `d` steps starting at `n : ℤ`. -/
def discreteForwardProd (A : ℤ → X ≃L[ℝ] X) (n : ℤ) : ℕ → X ≃L[ℝ] X
  | 0 => ContinuousLinearEquiv.refl ℝ X
  | d + 1 => (discreteForwardProd A n d).trans (A (n + d))
/-- Backward product `(A (n - d))⁻¹ ∘ ⋯ ∘ (A (n - 1))⁻¹` of `d` inverse steps from `n : ℤ`. -/
def discreteBackwardProd (A : ℤ → X ≃L[ℝ] X) (n : ℤ) : ℕ → X ≃L[ℝ] X
  | 0 => ContinuousLinearEquiv.refl ℝ X
  | d + 1 => (discreteBackwardProd A n d).trans (A (n - 1 - d)).symm
/-- Two-sided invertible discrete propagator `\mathcal{A}(m, n)` associated with a sequence of
invertible bounded linear operators `A : ℤ → X ≃L[ℝ] X`. -/
def discretePropagator (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) : X ≃L[ℝ] X :=
  match m - n with
  | Int.ofNat d => discreteForwardProd A n d
  | Int.negSucc d => discreteBackwardProd A n (d + 1)
lemma discretePropagator_def (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    discretePropagator A m n = match m - n with
      | Int.ofNat d => discreteForwardProd A n d
      | Int.negSucc d => discreteBackwardProd A n (d + 1) := rfl

private def discreteFund (A : ℤ → X ≃L[ℝ] X) : ℤ → X ≃L[ℝ] X
  | Int.ofNat d => discreteForwardProd A 0 d
  | Int.negSucc d => discreteBackwardProd A 0 (d + 1)
private lemma discreteFund_succ (A : ℤ → X ≃L[ℝ] X) (m : ℤ) :
    discreteFund A (m + 1) = (discreteFund A m).trans (A m) := by
  cases m with
  | ofNat d =>
    change discreteFund A (Int.ofNat (d + 1)) = _; ext x; simp [discreteFund, discreteForwardProd]
  | negSucc d =>
    cases d with
    | zero =>
      change discreteFund A (Int.ofNat 0) = _
      ext x; simp [discreteFund, discreteForwardProd, discreteBackwardProd]
    | succ k =>
      have h2 : (0 : ℤ) - 1 - (k + 1 : ℕ) = Int.negSucc (k + 1) := by omega
      change discreteFund A (Int.negSucc k) = _
      dsimp only [discreteFund, discreteBackwardProd]; rw [h2]; ext x; simp
private lemma discreteFund_pred (A : ℤ → X ≃L[ℝ] X) (m : ℤ) :
    discreteFund A (m - 1) = (discreteFund A m).trans (A (m - 1)).symm := by
  have hm := discreteFund_succ A (m - 1); rw [sub_add_cancel] at hm; ext x; simp [hm]
private lemma discreteForwardProd_eq_fund (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    ∀ d : ℕ, discreteForwardProd A n d = (discreteFund A n).symm.trans (discreteFund A (n + d))
  | 0 => by ext x; simp [discreteForwardProd]
  | d + 1 => by
    have hstep : (n + (d + 1 : ℕ) : ℤ) = (n + d) + 1 := by omega
    rw [discreteForwardProd, discreteForwardProd_eq_fund A n d, hstep, discreteFund_succ]
    ext x; simp
private lemma discreteBackwardProd_eq_fund (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    ∀ d : ℕ, discreteBackwardProd A n d = (discreteFund A n).symm.trans (discreteFund A (n - d))
  | 0 => by ext x; simp [discreteBackwardProd]
  | d + 1 => by
    have hstep : (n - (d + 1 : ℕ) : ℤ) = (n - d) - 1 := by omega
    have hidx : (n - d) - 1 = n - 1 - d := by omega
    rw [discreteBackwardProd, discreteBackwardProd_eq_fund A n d, hstep, discreteFund_pred, hidx]
    ext x; simp
private lemma discretePropagator_eq_fund (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    discretePropagator A m n = (discreteFund A n).symm.trans (discreteFund A m) := by
  rw [discretePropagator_def]; cases h : m - n with
  | ofNat d =>
    have hm : m = n + d := by have : m - n = (d : ℤ) := h; omega
    dsimp only; rw [discreteForwardProd_eq_fund, hm]
  | negSucc d =>
    have hm : m = n - (d + 1 : ℕ) := by have : m - n = -(d + 1 : ℤ) := h; omega
    dsimp only; rw [discreteBackwardProd_eq_fund, hm]

@[simp, grind =] lemma discretePropagator_self (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    discretePropagator A n n = ContinuousLinearEquiv.refl ℝ X := by
  rw [discretePropagator_eq_fund]; ext x; simp
/-- Stepping the left endpoint forward by one applies `A m` on the left for every `m, n : ℤ`. -/
theorem discretePropagator_succ_left (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    discretePropagator A (m + 1) n = (discretePropagator A m n).trans (A m) := by
  rw [discretePropagator_eq_fund, discretePropagator_eq_fund, discreteFund_succ]; ext x; simp
lemma discretePropagator_succ_left_apply (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) (x : X) :
    discretePropagator A (m + 1) n x = A m (discretePropagator A m n x) := by
  rw [discretePropagator_succ_left]; rfl
@[simp, grind =] lemma discretePropagator_succ_self (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    discretePropagator A (n + 1) n = A n := by
  rw [discretePropagator_succ_left, discretePropagator_self]; ext x; simp
/-- Single backward step of the discrete propagator from `n` to `n - 1`. -/
theorem discretePropagator_pred_self (A : ℤ → X ≃L[ℝ] X) (n : ℤ) :
    discretePropagator A (n - 1) n = (A (n - 1)).symm := by
  rw [discretePropagator_eq_fund, discreteFund_pred]; ext x; simp
/-- Two-sided cocycle composition identity
`\mathcal{A}(m, k) \circ \mathcal{A}(k, n) = \mathcal{A}(m, n)` for all `m, k, n : ℤ`. -/
theorem discretePropagator_comp (A : ℤ → X ≃L[ℝ] X) (m k n : ℤ) :
    (discretePropagator A k n).trans (discretePropagator A m k) = discretePropagator A m n := by
  simp only [discretePropagator_eq_fund]; ext x; simp
lemma discretePropagator_comp_apply (A : ℤ → X ≃L[ℝ] X) (m k n : ℤ) (x : X) :
    discretePropagator A m k (discretePropagator A k n x) = discretePropagator A m n x := by
  rw [← discretePropagator_comp A m k n]; rfl
@[simp] lemma discretePropagator_symm (A : ℤ → X ≃L[ℝ] X) (m n : ℤ) :
    (discretePropagator A m n).symm = discretePropagator A n m := by
  simp only [discretePropagator_eq_fund]; ext x; simp
lemma isLinearDiffSol_discretePropagator (A : ℤ → X ≃L[ℝ] X) (n : ℤ) (v : X) :
    IsLinearDiffSol A (fun m ↦ discretePropagator A m n v) :=
  fun m ↦ discretePropagator_succ_left_apply A m n v

/-- A sequence `x : ℤ → X` solves `x (n + 1) = A n (x n)` if and only if it is transported between
all pairs of times by `discretePropagator A`. -/
theorem isLinearDiffSol_iff_discretePropagator {A : ℤ → X ≃L[ℝ] X} {x : ℤ → X} :
    IsLinearDiffSol A x ↔ ∀ m n : ℤ, x m = discretePropagator A m n (x n) := by
  refine ⟨fun hx m n ↦ ?_, fun h n ↦ by simpa using h (n + 1) n⟩
  have hforw : ∀ d : ℕ, x (n + d) = discretePropagator A (n + d) n (x n) := fun d ↦ by
    induction d with
    | zero => simp
    | succ k ih =>
      have hstep : (n + (k + 1 : ℕ) : ℤ) = (n + k) + 1 := by omega
      rw [hstep, hx (n + k), ih, discretePropagator_succ_left_apply]
  have hback : ∀ d : ℕ, x (n - d) = discretePropagator A (n - d) n (x n) := fun d ↦ by
    induction d with
    | zero => simp
    | succ k ih =>
      have hstep : (n - (k + 1 : ℕ) : ℤ) + 1 = n - k := by omega
      exact (A (n - (k + 1 : ℕ))).injective <| by
        rw [← hx (n - (k + 1 : ℕ)), ← discretePropagator_succ_left_apply, hstep, ih]
  cases h : m - n with
  | ofNat d =>
    have hm : m = n + d := by have : m - n = (d : ℤ) := h; omega
    exact hm ▸ hforw d
  | negSucc d =>
    have hm : m = n - (d + 1 : ℕ) := by have : m - n = -(d + 1 : ℤ) := h; omega
    exact hm ▸ hback (d + 1)

/-- Discrete Green kernel `\hat{\mathcal{G}}(m, n)`: `\mathcal{A}(m, n) P_n` for `n ≤ m`, and
`-\mathcal{A}(m, n) (\mathrm{Id} - P_n)` for `m < n`. -/
def discreteGreenKernel (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (m n : ℤ) : X →L[ℝ] X :=
  if n ≤ m then (discretePropagator A m n : X →L[ℝ] X).comp (P n)
  else -((discretePropagator A m n : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P n))
lemma discreteGreenKernel_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (m n : ℤ) :
    discreteGreenKernel A P m n =
      if n ≤ m then (discretePropagator A m n : X →L[ℝ] X).comp (P n)
      else -((discretePropagator A m n : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P n)) := rfl
@[simp, grind =] lemma discreteGreenKernel_of_le (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    {m n : ℤ} (h : n ≤ m) :
    discreteGreenKernel A P m n = (discretePropagator A m n : X →L[ℝ] X).comp (P n) := by
  simp [discreteGreenKernel, h]
@[simp, grind =] lemma discreteGreenKernel_of_lt (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    {m n : ℤ} (h : m < n) : discreteGreenKernel A P m n =
      -((discretePropagator A m n : X →L[ℝ] X).comp (ContinuousLinearMap.id ℝ X - P n)) := by
  simp [discreteGreenKernel, not_le.mpr h]
lemma discreteGreenKernel_self (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (n : ℤ) :
    discreteGreenKernel A P n n = P n := by simp

/-- Off-diagonal homogeneous recurrence for `discreteGreenKernel`: for `k ≠ m + 1`,
`\hat{\mathcal{G}}(m + 1, k) = A_m \circ \hat{\mathcal{G}}(m, k)`. -/
theorem discreteGreenKernel_succ_of_ne (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    {m k : ℤ} (hk : k ≠ m + 1) :
    discreteGreenKernel A P (m + 1) k = (A m : X →L[ℝ] X).comp (discreteGreenKernel A P m k) := by
  rcases le_or_gt k m with hkm | hmk
  · rw [discreteGreenKernel_of_le A P (by omega), discreteGreenKernel_of_le A P hkm]
    ext x; simp [discretePropagator_succ_left_apply]
  · rw [discreteGreenKernel_of_lt A P (by omega), discreteGreenKernel_of_lt A P hmk]
    ext x; simp [discretePropagator_succ_left_apply]
/-- Diagonal jump identity
`\hat{\mathcal{G}}(m + 1, m + 1) - A_m \circ \hat{\mathcal{G}}(m, m + 1) = \mathrm{Id}`. -/
theorem discreteGreenKernel_succ_self_sub (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (m : ℤ) :
    discreteGreenKernel A P (m + 1) (m + 1) -
        (A m : X →L[ℝ] X).comp (discreteGreenKernel A P m (m + 1)) =
      ContinuousLinearMap.id ℝ X := by
  have hpred : discretePropagator A m (m + 1) = (A m).symm := by
    simpa using discretePropagator_pred_self A (m + 1)
  rw [discreteGreenKernel_self, discreteGreenKernel_of_lt A P (lt_add_one m), hpred]
  ext x; simp [sub_eq_add_neg]
/-- A sequence `x : ℤ → X` solves the semilinear nonautonomous difference equation
`x (n + 1) = A n (x n) + f (n, x n)` on `ℤ`. -/
def IsSemilinearDiffSol (A : ℤ → X ≃L[ℝ] X) (f : ℤ × X → X) (x : ℤ → X) : Prop :=
  ∀ n : ℤ, x (n + 1) = A n (x n) + f (n, x n)
lemma isSemilinearDiffSol_def (A : ℤ → X ≃L[ℝ] X) (f : ℤ × X → X) (x : ℤ → X) :
    IsSemilinearDiffSol A f x ↔ ∀ n : ℤ, x (n + 1) = A n (x n) + f (n, x n) := Iff.rfl
@[simp, grind =] lemma isSemilinearDiffSol_iff {A : ℤ → X ≃L[ℝ] X} {f : ℤ × X → X} {x : ℤ → X} :
    IsSemilinearDiffSol A f x ↔ ∀ n : ℤ, x (n + 1) = A n (x n) + f (n, x n) := Iff.rfl
/-- Discrete contraction constant
`\hat{q} = \sup_{m \in \mathbb{Z}} \sum_{n \in \mathbb{Z}} c_{n-1} \|\hat{\mathcal{G}}(m, n)\|`. -/
def discreteContractionConst (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (c : ℤ → ℝ) : ℝ :=
  ⨆ m : ℤ, ∑' n : ℤ, c (n - 1) * ‖discreteGreenKernel A P m n‖
lemma discreteContractionConst_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (c : ℤ → ℝ) :
    discreteContractionConst A P c =
      ⨆ m : ℤ, ∑' n : ℤ, c (n - 1) * ‖discreteGreenKernel A P m n‖ := rfl
lemma tsum_le_discreteContractionConst {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {c : ℤ → ℝ}
    (hbdd : BddAbove (Set.range fun m ↦ ∑' n, c (n - 1) * ‖discreteGreenKernel A P m n‖))
    (m : ℤ) :
    ∑' n : ℤ, c (n - 1) * ‖discreteGreenKernel A P m n‖ ≤ discreteContractionConst A P c :=
  le_ciSup hbdd m
lemma discreteContractionConst_nonneg {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {c : ℤ → ℝ}
    (hc : ∀ n : ℤ, 0 ≤ c n)
    (hbdd : BddAbove (Set.range fun m ↦ ∑' n, c (n - 1) * ‖discreteGreenKernel A P m n‖)) :
    0 ≤ discreteContractionConst A P c :=
  (tsum_nonneg fun n ↦ mul_nonneg (hc (n - 1)) (norm_nonneg _)).trans
    (tsum_le_discreteContractionConst hbdd 0)
/-- Discrete error constant `\hat{L}` defined as the supremum over `m : ℤ` of
`∑' n : ℤ, ε (n - 1) * ‖discreteGreenKernel A P m n‖`. -/
def discreteErrorConst (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (ε : ℤ → ℝ) : ℝ :=
  ⨆ m : ℤ, ∑' n : ℤ, ε (n - 1) * ‖discreteGreenKernel A P m n‖
lemma discreteErrorConst_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (ε : ℤ → ℝ) :
    discreteErrorConst A P ε =
      ⨆ m : ℤ, ∑' n : ℤ, ε (n - 1) * ‖discreteGreenKernel A P m n‖ := rfl
lemma tsum_le_discreteErrorConst {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {ε : ℤ → ℝ}
    (hbdd : BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (m : ℤ) : ∑' n : ℤ, ε (n - 1) * ‖discreteGreenKernel A P m n‖ ≤ discreteErrorConst A P ε :=
  le_ciSup hbdd m
lemma discreteErrorConst_nonneg {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {ε : ℤ → ℝ}
    (hε : ∀ n : ℤ, 0 ≤ ε n)
    (hbdd : BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖)) :
    0 ≤ discreteErrorConst A P ε :=
  (tsum_nonneg fun n ↦ mul_nonneg (hε (n - 1)) (norm_nonneg _)).trans
    (tsum_le_discreteErrorConst hbdd 0)
end PropagatorAndKernel

/-! ### Reusable discrete Green sum operator on `ℤ → X` and `ℤ →ᵇ X` -/

section GreenSum
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Two-sided discrete Green sum `m ↦ ∑' k : ℤ, \hat{\mathcal{G}}(m, k) (g (k - 1))`. -/
def discreteGreenSum (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (g : ℤ → X) (m : ℤ) : X :=
  ∑' k : ℤ, discreteGreenKernel A P m k (g (k - 1))
lemma discreteGreenSum_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (g : ℤ → X) (m : ℤ) :
    discreteGreenSum A P g m = ∑' k : ℤ, discreteGreenKernel A P m k (g (k - 1)) := rfl
@[simp] lemma discreteGreenSum_zero (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (m : ℤ) :
    discreteGreenSum A P 0 m = 0 := by simp [discreteGreenSum]
/-- Bundled discrete Green sum in `ℤ →ᵇ X` given a uniform pointwise norm bound `M`. -/
def discreteGreenSumBCF (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (g : ℤ → X) (M : ℝ) (hM : ∀ m : ℤ, ‖discreteGreenSum A P g m‖ ≤ M) : ℤ →ᵇ X :=
  ofNormedAddCommGroupDiscrete (discreteGreenSum A P g) M hM
lemma discreteGreenSumBCF_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (g : ℤ → X) (M : ℝ) (hM : ∀ m : ℤ, ‖discreteGreenSum A P g m‖ ≤ M) :
    discreteGreenSumBCF A P g M hM =
      ofNormedAddCommGroupDiscrete (discreteGreenSum A P g) M hM := rfl
@[simp, grind =] lemma discreteGreenSumBCF_apply (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (g : ℤ → X) (M : ℝ) (hM : ∀ m : ℤ, ‖discreteGreenSum A P g m‖ ≤ M) (m : ℤ) :
    discreteGreenSumBCF A P g M hM m = discreteGreenSum A P g m := rfl

variable {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}

lemma discreteGreenSum_add {g₁ g₂ : ℤ → X} {m : ℤ}
    (h₁ : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₁ (k - 1))))
    (h₂ : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₂ (k - 1)))) :
    discreteGreenSum A P (g₁ + g₂) m = discreteGreenSum A P g₁ m + discreteGreenSum A P g₂ m := by
  simp only [discreteGreenSum, Pi.add_apply, map_add]; exact h₁.tsum_add h₂
lemma discreteGreenSum_sub {g₁ g₂ : ℤ → X} {m : ℤ}
    (h₁ : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₁ (k - 1))))
    (h₂ : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₂ (k - 1)))) :
    discreteGreenSum A P (g₁ - g₂) m = discreteGreenSum A P g₁ m - discreteGreenSum A P g₂ m := by
  simp only [discreteGreenSum, Pi.sub_apply, map_sub]; exact h₁.tsum_sub h₂
lemma discreteGreenSum_smul (r : ℝ) (g : ℤ → X) (m : ℤ) :
    discreteGreenSum A P (r • g) m = r • discreteGreenSum A P g m := by
  simp only [discreteGreenSum, Pi.smul_apply, map_smul]; exact tsum_const_smul'' r
private lemma norm_discreteGreenKernel_apply_le {g : ℤ → X} {w : ℤ → ℝ} {m : ℤ}
    (hg : ∀ k : ℤ, ‖g (k - 1)‖ ≤ w (k - 1)) (k : ℤ) :
    ‖discreteGreenKernel A P m k (g (k - 1))‖ ≤ w (k - 1) * ‖discreteGreenKernel A P m k‖ :=
  ((discreteGreenKernel A P m k).le_opNorm (g (k - 1))).trans <|
    (mul_le_mul_of_nonneg_left (hg k) (norm_nonneg _)).trans_eq (mul_comm _ _)
private lemma hasSum_discreteGreenKernel_succ {g : ℤ → X} {m : ℤ}
    (hsum : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g (k - 1)))) :
    HasSum (fun k : ℤ ↦ discreteGreenKernel A P (m + 1) k (g (k - 1)))
      (A m (discreteGreenSum A P g m) + g m) := by
  have hA : HasSum (fun k : ℤ ↦ A m (discreteGreenKernel A P m k (g (k - 1))))
      (A m (discreteGreenSum A P g m)) := hsum.hasSum.mapL (A m : X →L[ℝ] X)
  have hdiff : HasSum (fun k : ℤ ↦ discreteGreenKernel A P (m + 1) k (g (k - 1)) -
      A m (discreteGreenKernel A P m k (g (k - 1)))) (g m) := by
    have heq : (fun k : ℤ ↦ discreteGreenKernel A P (m + 1) k (g (k - 1)) -
        A m (discreteGreenKernel A P m k (g (k - 1)))) =
        fun k : ℤ ↦ if k = m + 1 then g m else 0 := by
      ext k; by_cases hk : k = m + 1
      · subst hk; simpa [add_sub_cancel_right] using
          DFunLike.congr_fun (discreteGreenKernel_succ_self_sub A P m) (g m)
      · simp [hk, discreteGreenKernel_succ_of_ne A P hk]
    exact heq ▸ hasSum_ite_eq (m + 1) (g m)
  simpa only [add_sub_cancel] using hA.add hdiff
lemma summable_discreteGreenKernel_succ {g : ℤ → X} {m : ℤ}
    (hsum : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g (k - 1)))) :
    Summable (fun k : ℤ ↦ discreteGreenKernel A P (m + 1) k (g (k - 1))) :=
  (hasSum_discreteGreenKernel_succ hsum).summable

/-- Fundamental nonhomogeneous difference identity for `discreteGreenSum`: if the Green sum series
at `m` is summable, `discreteGreenSum A P g (m + 1) = A m (discreteGreenSum A P g m) + g m`. -/
theorem discreteGreenSum_succ {g : ℤ → X} {m : ℤ}
    (hsum : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g (k - 1)))) :
    discreteGreenSum A P g (m + 1) = A m (discreteGreenSum A P g m) + g m :=
  (hasSum_discreteGreenKernel_succ hsum).tsum_eq

/-- Uniform norm estimate for `discreteGreenSumBCF`. -/
theorem norm_discreteGreenSumBCF_le {g : ℤ → X} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ m : ℤ, ‖discreteGreenSum A P g m‖ ≤ M) :
    ‖discreteGreenSumBCF A P g M hM‖ ≤ M := (norm_le hM₀).mpr hM
lemma discreteGreenSumBCF_add {g₁ g₂ : ℤ → X} {M₁ M₂ M₁₂ : ℝ}
    (hM₁ : ∀ m : ℤ, ‖discreteGreenSum A P g₁ m‖ ≤ M₁)
    (hM₂ : ∀ m : ℤ, ‖discreteGreenSum A P g₂ m‖ ≤ M₂)
    (hM₁₂ : ∀ m : ℤ, ‖discreteGreenSum A P (g₁ + g₂) m‖ ≤ M₁₂)
    (hsum₁ : ∀ m : ℤ, Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₁ (k - 1))))
    (hsum₂ : ∀ m : ℤ, Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₂ (k - 1)))) :
    discreteGreenSumBCF A P (g₁ + g₂) M₁₂ hM₁₂ =
      discreteGreenSumBCF A P g₁ M₁ hM₁ + discreteGreenSumBCF A P g₂ M₂ hM₂ := by
  ext m; exact discreteGreenSum_add (hsum₁ m) (hsum₂ m)
lemma discreteGreenSumBCF_sub {g₁ g₂ : ℤ → X} {M₁ M₂ M₁₂ : ℝ}
    (hM₁ : ∀ m : ℤ, ‖discreteGreenSum A P g₁ m‖ ≤ M₁)
    (hM₂ : ∀ m : ℤ, ‖discreteGreenSum A P g₂ m‖ ≤ M₂)
    (hM₁₂ : ∀ m : ℤ, ‖discreteGreenSum A P (g₁ - g₂) m‖ ≤ M₁₂)
    (hsum₁ : ∀ m : ℤ, Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₁ (k - 1))))
    (hsum₂ : ∀ m : ℤ, Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g₂ (k - 1)))) :
    discreteGreenSumBCF A P (g₁ - g₂) M₁₂ hM₁₂ =
      discreteGreenSumBCF A P g₁ M₁ hM₁ - discreteGreenSumBCF A P g₂ M₂ hM₂ := by
  ext m; exact discreteGreenSum_sub (hsum₁ m) (hsum₂ m)
lemma discreteGreenSumBCF_smul {r : ℝ} {g : ℤ → X} {M M' : ℝ}
    (hM : ∀ m : ℤ, ‖discreteGreenSum A P g m‖ ≤ M)
    (hM' : ∀ m : ℤ, ‖discreteGreenSum A P (r • g) m‖ ≤ M') :
    discreteGreenSumBCF A P (r • g) M' hM' = r • discreteGreenSumBCF A P g M hM := by
  ext m; exact discreteGreenSum_smul r g m

/-- Pointwise norm bound on `discreteGreenSum` from a summable scalar weight `w`. -/
theorem norm_discreteGreenSum_le {g : ℤ → X} {w : ℤ → ℝ} {m : ℤ}
    (hg : ∀ k : ℤ, ‖g (k - 1)‖ ≤ w (k - 1))
    (hw : Summable (fun k : ℤ ↦ w (k - 1) * ‖discreteGreenKernel A P m k‖)) :
    ‖discreteGreenSum A P g m‖ ≤ ∑' k : ℤ, w (k - 1) * ‖discreteGreenKernel A P m k‖ := by
  have hle := norm_discreteGreenKernel_apply_le (A := A) (P := P) (m := m) hg
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hw
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hle hw)
lemma norm_discreteGreenSum_le_mul_discreteErrorConst {g : ℤ → X} {ε : ℤ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ n : ℤ, ‖g n‖ ≤ K * ε n)
    (hε_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hL_bdd : BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (m : ℤ) : ‖discreteGreenSum A P g m‖ ≤ K * discreteErrorConst A P ε := by
  have hw : Summable (fun k : ℤ ↦ (K * ε (k - 1)) * ‖discreteGreenKernel A P m k‖) := by
    simpa only [mul_assoc] using (hε_sum m).mul_left K
  calc
    ‖discreteGreenSum A P g m‖
      ≤ ∑' k : ℤ, (K * ε (k - 1)) * ‖discreteGreenKernel A P m k‖ :=
        norm_discreteGreenSum_le (w := fun n ↦ K * ε n) (fun k ↦ hg (k - 1)) hw
    _ = K * ∑' k : ℤ, ε (k - 1) * ‖discreteGreenKernel A P m k‖ := by
        simp_rw [mul_assoc]; exact tsum_mul_left
    _ ≤ K * discreteErrorConst A P ε :=
        mul_le_mul_of_nonneg_left (tsum_le_discreteErrorConst hL_bdd m) hK
end GreenSum

section CompleteGreenSum
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}
/-- Norm comparison test for summability of the discrete Green sum series on a Banach space. -/
theorem summable_discreteGreenKernel_apply {g : ℤ → X} {w : ℤ → ℝ} {m : ℤ}
    (hg : ∀ k : ℤ, ‖g (k - 1)‖ ≤ w (k - 1))
    (hw : Summable (fun k : ℤ ↦ w (k - 1) * ‖discreteGreenKernel A P m k‖)) :
    Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g (k - 1))) :=
  Summable.of_norm_bounded hw (norm_discreteGreenKernel_apply_le hg)
lemma summable_discreteGreenKernel_of_le_mul {g : ℤ → X} {ε : ℤ → ℝ} {K : ℝ}
    (hg : ∀ n : ℤ, ‖g n‖ ≤ K * ε n)
    (hε_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (m : ℤ) : Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (g (k - 1))) := by
  refine summable_discreteGreenKernel_apply (w := fun n ↦ K * ε n) (fun k ↦ hg (k - 1)) ?_
  simpa only [mul_assoc] using (hε_sum m).mul_left K
end CompleteGreenSum

/-! ### Discrete shadowing operator and unique shadowing theorem -/

section ShadowingDefs
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Perturbed discrete residual `A n (y p n) + f p (n, z n + y p n) - y p (n + 1)`. -/
def discreteResidual (A : ℤ → X ≃L[ℝ] X) (f : E → ℤ × X → X) (y : E → ℤ → X)
    (p : E) (z : ℤ →ᵇ X) (n : ℤ) : X := A n (y p n) + f p (n, z n + y p n) - y p (n + 1)
lemma discreteResidual_def (A : ℤ → X ≃L[ℝ] X) (f : E → ℤ × X → X) (y : E → ℤ → X)
    (p : E) (z : ℤ →ᵇ X) :
    discreteResidual A f y p z = fun n ↦ A n (y p n) + f p (n, z n + y p n) - y p (n + 1) := rfl
@[simp, grind =] lemma discreteResidual_apply (A : ℤ → X ≃L[ℝ] X) (f : E → ℤ × X → X)
    (y : E → ℤ → X) (p : E) (z : ℤ →ᵇ X) (n : ℤ) :
    discreteResidual A f y p z n = A n (y p n) + f p (n, z n + y p n) - y p (n + 1) := rfl
/-- Unbundled discrete shadowing operator function
`n ↦ discreteGreenSum A P (discreteResidual A f y p z) n`. -/
def discreteShadowingOpFun (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) (z : ℤ →ᵇ X) (n : ℤ) : X :=
  discreteGreenSum A P (discreteResidual A f y p z) n
lemma discreteShadowingOpFun_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) (z : ℤ →ᵇ X) (n : ℤ) :
    discreteShadowingOpFun A P f y p z n =
      discreteGreenSum A P (discreteResidual A f y p z) n := rfl
/-- Non-dependent discrete shadowing operator `\hat{\mathcal{T}}_p : (ℤ →ᵇ X) → (ℤ →ᵇ X)`. -/
def discreteShadowingOp (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) (z : ℤ →ᵇ X) : ℤ →ᵇ X := by
  classical
  exact if h : ∃ M : ℝ, ∀ n : ℤ, ‖discreteShadowingOpFun A P f y p z n‖ ≤ M then
    ofNormedAddCommGroupDiscrete (discreteShadowingOpFun A P f y p z) h.choose h.choose_spec
  else 0
lemma discreteShadowingOp_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) (z : ℤ →ᵇ X) :
    discreteShadowingOp A P f y p z =
      @dite (ℤ →ᵇ X) (∃ M : ℝ, ∀ n : ℤ, ‖discreteShadowingOpFun A P f y p z n‖ ≤ M)
        (Classical.propDecidable _)
        (fun h ↦ ofNormedAddCommGroupDiscrete
          (discreteShadowingOpFun A P f y p z) h.choose h.choose_spec) (fun _ ↦ 0) := rfl
/-- Non-dependent fixed point `\mathbf{z}^p : ℤ →ᵇ X` of `discreteShadowingOp A P f y p`. -/
def discreteShadowingFixedPoint (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) : ℤ →ᵇ X := by
  classical
  exact if h : ∃! z : ℤ →ᵇ X, discreteShadowingOp A P f y p z = z then h.choose else 0
lemma discreteShadowingFixedPoint_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) :
    discreteShadowingFixedPoint A P f y p =
      @dite (ℤ →ᵇ X) (∃! z : ℤ →ᵇ X, discreteShadowingOp A P f y p z = z)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl
/-- Non-dependent shadowed trajectory `n ↦ y p n + discreteShadowingFixedPoint A P f y p n`. -/
def discreteShadowedSol (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) (n : ℤ) : X :=
  y p n + discreteShadowingFixedPoint A P f y p n
lemma discreteShadowedSol_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) :
    discreteShadowedSol A P f y p =
      fun n ↦ y p n + discreteShadowingFixedPoint A P f y p n := rfl
@[simp, grind =] lemma discreteShadowedSol_apply (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X)
    (f : E → ℤ × X → X) (y : E → ℤ → X) (p : E) (n : ℤ) :
    discreteShadowedSol A P f y p n = y p n + discreteShadowingFixedPoint A P f y p n := rfl
private lemma norm_discreteResidual_le {A : ℤ → X ≃L[ℝ] X} {f : E → ℤ × X → X}
    {y : E → ℤ → X} {p : E} {c ε : ℤ → ℝ} (hc_nonneg : ∀ n : ℤ, 0 ≤ c n)
    (hf_lip : ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f p (n, x₁) - f p (n, x₂)‖ ≤ c n * ‖x₁ - x₂‖)
    (hy : ∀ n : ℤ, ‖y p (n + 1) - A n (y p n) - f p (n, y p n)‖ ≤ ε n)
    (z : ℤ →ᵇ X) (n : ℤ) : ‖discreteResidual A f y p z n‖ ≤ ε n + c n * ‖z‖ := by
  have hsplit : discreteResidual A f y p z n =
      -(y p (n + 1) - A n (y p n) - f p (n, y p n)) +
        (f p (n, z n + y p n) - f p (n, y p n)) := by rw [discreteResidual_apply]; abel
  rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_neg]
  exact add_le_add (hy n) <| ((hf_lip n (z n + y p n) (y p n)).trans_eq
    (by rw [add_sub_cancel_right])).trans
    (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm n) (hc_nonneg n))
end ShadowingDefs

section ShadowingFixedParam
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {f : E → ℤ × X → X} {y : E → ℤ → X} {p : E}
  {c ε : ℤ → ℝ}
lemma summable_discreteResidual [CompleteSpace X] (hc_nonneg : ∀ n : ℤ, 0 ≤ c n)
    (hf_lip : ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f p (n, x₁) - f p (n, x₂)‖ ≤ c n * ‖x₁ - x₂‖)
    (hc_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ c (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hε_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hy : ∀ n : ℤ, ‖y p (n + 1) - A n (y p n) - f p (n, y p n)‖ ≤ ε n)
    (z : ℤ →ᵇ X) (m : ℤ) :
    Summable (fun k : ℤ ↦ discreteGreenKernel A P m k (discreteResidual A f y p z (k - 1))) := by
  refine summable_discreteGreenKernel_apply (w := fun k ↦ ε k + c k * ‖z‖)
    (fun k ↦ norm_discreteResidual_le hc_nonneg hf_lip hy z (k - 1)) ?_
  have h1 : (fun k : ℤ ↦ (ε (k - 1) + c (k - 1) * ‖z‖) * ‖discreteGreenKernel A P m k‖) =
      fun k : ℤ ↦ ε (k - 1) * ‖discreteGreenKernel A P m k‖ +
        ‖z‖ * (c (k - 1) * ‖discreteGreenKernel A P m k‖) := by ext k; ring
  exact h1 ▸ (hε_sum m).add ((hc_sum m).mul_left ‖z‖)

section OperatorEstimates
variable (hc_nonneg : ∀ n : ℤ, 0 ≤ c n)
  (hf_lip : ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f p (n, x₁) - f p (n, x₂)‖ ≤ c n * ‖x₁ - x₂‖)
  (hc_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ c (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hq_bdd : BddAbove (Set.range fun m ↦ ∑' n, c (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hε_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hL_bdd : BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖))
  (hy : ∀ n : ℤ, ‖y p (n + 1) - A n (y p n) - f p (n, y p n)‖ ≤ ε n)
include hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy

lemma norm_discreteShadowingOpFun_le (z : ℤ →ᵇ X) (m : ℤ) :
    ‖discreteShadowingOpFun A P f y p z m‖ ≤
      discreteErrorConst A P ε + discreteContractionConst A P c * ‖z‖ := by
  have hw_eq : (fun k : ℤ ↦ (ε (k - 1) + c (k - 1) * ‖z‖) * ‖discreteGreenKernel A P m k‖) =
      fun k : ℤ ↦ ε (k - 1) * ‖discreteGreenKernel A P m k‖ +
        ‖z‖ * (c (k - 1) * ‖discreteGreenKernel A P m k‖) := by ext k; ring
  have hw := hw_eq ▸ (hε_sum m).add ((hc_sum m).mul_left ‖z‖)
  calc
    ‖discreteShadowingOpFun A P f y p z m‖
      ≤ ∑' k : ℤ, (ε (k - 1) + c (k - 1) * ‖z‖) * ‖discreteGreenKernel A P m k‖ :=
        norm_discreteGreenSum_le (w := fun k ↦ ε k + c k * ‖z‖)
          (fun k ↦ norm_discreteResidual_le hc_nonneg hf_lip hy z (k - 1)) hw
    _ = (∑' k : ℤ, ε (k - 1) * ‖discreteGreenKernel A P m k‖) +
          ‖z‖ * ∑' k : ℤ, c (k - 1) * ‖discreteGreenKernel A P m k‖ := by
        rw [hw_eq, (hε_sum m).tsum_add ((hc_sum m).mul_left ‖z‖), tsum_mul_left]
    _ ≤ discreteErrorConst A P ε + discreteContractionConst A P c * ‖z‖ := by
        linarith [tsum_le_discreteErrorConst hL_bdd m, mul_le_mul_of_nonneg_left
          (tsum_le_discreteContractionConst hq_bdd m) (norm_nonneg z)]
/-- Pointwise evaluation of `discreteShadowingOp` under the discrete shadowing summability and
boundedness hypotheses. -/
theorem discreteShadowingOp_apply (z : ℤ →ᵇ X) (n : ℤ) :
    discreteShadowingOp A P f y p z n = discreteShadowingOpFun A P f y p z n := by
  have hM : ∃ M : ℝ, ∀ m : ℤ, ‖discreteShadowingOpFun A P f y p z m‖ ≤ M :=
    ⟨discreteErrorConst A P ε + discreteContractionConst A P c * ‖z‖,
      norm_discreteShadowingOpFun_le hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z⟩
  rw [discreteShadowingOp_def, dite_eq_left_of_eq_true (eq_true hM)]; rfl
/-- Affine norm bound `‖discreteShadowingOp A P f y p z‖ ≤ L̂ + q̂ * ‖z‖` on `ℤ →ᵇ X`. -/
theorem norm_discreteShadowingOp_le (z : ℤ →ᵇ X) :
    ‖discreteShadowingOp A P f y p z‖ ≤
      discreteErrorConst A P ε + discreteContractionConst A P c * ‖z‖ := by
  have hC0 : 0 ≤ discreteErrorConst A P ε + discreteContractionConst A P c * ‖z‖ :=
    add_nonneg (discreteErrorConst_nonneg (fun n ↦ (norm_nonneg _).trans (hy n)) hL_bdd)
      (mul_nonneg (discreteContractionConst_nonneg hc_nonneg hq_bdd) (norm_nonneg z))
  refine (norm_le hC0).mpr fun m ↦ ?_
  rw [discreteShadowingOp_apply hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z m]
  exact norm_discreteShadowingOpFun_le hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z m
lemma norm_discreteShadowingOp_zero_le :
    ‖discreteShadowingOp A P f y p 0‖ ≤ discreteErrorConst A P ε := by
  simpa using norm_discreteShadowingOp_le hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy 0
variable [CompleteSpace X]
/-- Global Lipschitz bound on `discreteShadowingOp A P f y p` over `ℤ →ᵇ X`. -/
theorem norm_discreteShadowingOp_sub_le (z₁ z₂ : ℤ →ᵇ X) :
    ‖discreteShadowingOp A P f y p z₁ - discreteShadowingOp A P f y p z₂‖ ≤
      discreteContractionConst A P c * ‖z₁ - z₂‖ := by
  refine (norm_le (mul_nonneg (discreteContractionConst_nonneg hc_nonneg hq_bdd)
    (norm_nonneg _))).mpr fun m ↦ ?_
  have heval₁ := discreteShadowingOp_apply hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z₁ m
  have heval₂ := discreteShadowingOp_apply hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z₂ m
  have hsum₁ := summable_discreteResidual hc_nonneg hf_lip hc_sum hε_sum hy z₁ m
  have hsum₂ := summable_discreteResidual hc_nonneg hf_lip hc_sum hε_sum hy z₂ m
  change ‖discreteShadowingOp A P f y p z₁ m - discreteShadowingOp A P f y p z₂ m‖ ≤ _
  rw [heval₁, heval₂, discreteShadowingOpFun_def, discreteShadowingOpFun_def,
    ← discreteGreenSum_sub hsum₁ hsum₂]
  have hg : ∀ k : ℤ, ‖(discreteResidual A f y p z₁ - discreteResidual A f y p z₂) (k - 1)‖ ≤
      (‖z₁ - z₂‖ * c (k - 1)) := fun k ↦ by
    have hsub : (discreteResidual A f y p z₁ - discreteResidual A f y p z₂) (k - 1) =
        f p (k - 1, z₁ (k - 1) + y p (k - 1)) - f p (k - 1, z₂ (k - 1) + y p (k - 1)) := by
      simp only [Pi.sub_apply, discreteResidual_apply]; abel
    have harg : (z₁ (k - 1) + y p (k - 1)) - (z₂ (k - 1) + y p (k - 1)) = (z₁ - z₂) (k - 1) := by
      simp only [sub_apply]; abel
    rw [hsub]
    exact ((hf_lip (k - 1) _ _).trans_eq (by rw [harg])).trans <|
      (mul_le_mul_of_nonneg_left ((z₁ - z₂).norm_coe_le_norm (k - 1))
        (hc_nonneg (k - 1))).trans_eq (mul_comm _ _)
  have hw : Summable (fun k : ℤ ↦ (‖z₁ - z₂‖ * c (k - 1)) * ‖discreteGreenKernel A P m k‖) := by
    simpa only [mul_assoc] using (hc_sum m).mul_left ‖z₁ - z₂‖
  refine (norm_discreteGreenSum_le (w := fun k ↦ ‖z₁ - z₂‖ * c k) hg hw).trans ?_
  have htsum : (∑' k : ℤ, (‖z₁ - z₂‖ * c (k - 1)) * ‖discreteGreenKernel A P m k‖) =
      ‖z₁ - z₂‖ * ∑' k : ℤ, c (k - 1) * ‖discreteGreenKernel A P m k‖ := by
    simp_rw [mul_assoc]; exact tsum_mul_left
  rw [htsum, mul_comm]
  exact mul_le_mul_of_nonneg_right (tsum_le_discreteContractionConst hq_bdd m) (norm_nonneg _)
lemma lipschitzWith_discreteShadowingOp :
    LipschitzWith ⟨discreteContractionConst A P c, discreteContractionConst_nonneg hc_nonneg hq_bdd⟩
      (discreteShadowingOp A P f y p) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_discreteShadowingOp_sub_le hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z₁ z₂
lemma discreteShadowingOp_succ (z : ℤ →ᵇ X) (n : ℤ) :
    discreteShadowingOp A P f y p z (n + 1) =
      A n (discreteShadowingOp A P f y p z n) + discreteResidual A f y p z n := by
  rw [discreteShadowingOp_apply hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z (n + 1),
    discreteShadowingOp_apply hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z n,
    discreteShadowingOpFun_def, discreteShadowingOpFun_def]
  exact discreteGreenSum_succ (summable_discreteResidual hc_nonneg hf_lip hc_sum hε_sum hy z n)
lemma isSemilinearDiffSol_of_discreteShadowingOp_eq {z : ℤ →ᵇ X}
    (hz : discreteShadowingOp A P f y p z = z) :
    IsSemilinearDiffSol A (f p) (fun n ↦ y p n + z n) := fun n ↦ by
  have hstep := discreteShadowingOp_succ hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z n
  rw [hz, discreteResidual_apply] at hstep
  have h1 : y p (n + 1) + z (n + 1) = A n (y p n) + A n (z n) + f p (n, z n + y p n) := by
    rw [hstep]; abel
  dsimp only; rw [h1, ← map_add, add_comm (z n) (y p n)]
/-- Under `HasNoNonzeroBoundedLinearDiffSol A`, bounded perturbations `z : ℤ →ᵇ X` are fixed points
of `discreteShadowingOp A P f y p` if and only if `n ↦ y p n + z n` solves
`IsSemilinearDiffSol A (f p)`. -/
theorem discreteShadowingOp_eq_iff_isSemilinearDiffSol (hA : HasNoNonzeroBoundedLinearDiffSol A)
    (z : ℤ →ᵇ X) : discreteShadowingOp A P f y p z = z ↔
      IsSemilinearDiffSol A (f p) (fun n ↦ y p n + z n) := by
  refine ⟨isSemilinearDiffSol_of_discreteShadowingOp_eq hc_nonneg hf_lip hc_sum hq_bdd hε_sum
    hL_bdd hy, fun hsol ↦ ?_⟩
  let d : ℤ →ᵇ X := discreteShadowingOp A P f y p z - z
  have hd_lin : IsLinearDiffSol A d := fun n ↦ by
    have hT := discreteShadowingOp_succ hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z n
    have hz_step : y p (n + 1) + z (n + 1) = A n (y p n + z n) + f p (n, y p n + z n) := hsol n
    change discreteShadowingOp A P f y p z (n + 1) - z (n + 1) =
      A n (discreteShadowingOp A P f y p z n - z n)
    have hz_eq : z (n + 1) = A n (z n) + discreteResidual A f y p z n := by
      rw [discreteResidual_apply, add_comm (z n) (y p n)]
      have h1 : z (n + 1) = (y p (n + 1) + z (n + 1)) - y p (n + 1) := by abel
      rw [h1, hz_step, map_add]; abel
    rw [hT, hz_eq, map_sub]; abel
  ext n; exact sub_eq_zero.mp (congr_fun (hA d hd_lin d.isBounded_range) n)

section ContractingFixedPoint
variable (hq : discreteContractionConst A P c < 1)
include hq

/-- When `discreteContractionConst A P c < 1`, `discreteShadowingOp A P f y p` is a global
contraction on `ℤ →ᵇ X`. -/
theorem contractingWith_discreteShadowingOp :
    ContractingWith
      ⟨discreteContractionConst A P c, discreteContractionConst_nonneg hc_nonneg hq_bdd⟩
      (discreteShadowingOp A P f y p) :=
  ⟨Subtype.coe_lt_coe.mp hq,
    lipschitzWith_discreteShadowingOp hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy⟩
lemma existsUnique_discreteShadowingOp_fixedPoint :
    ∃! z : ℤ →ᵇ X, discreteShadowingOp A P f y p z = z := by
  have hcontr := contractingWith_discreteShadowingOp hc_nonneg hf_lip hc_sum hq_bdd hε_sum
    hL_bdd hy hq
  exact ⟨hcontr.fixedPoint (discreteShadowingOp A P f y p), hcontr.fixedPoint_isFixedPt,
    fun z hz ↦ hcontr.fixedPoint_unique hz⟩
lemma discreteShadowingFixedPoint_spec :
    discreteShadowingOp A P f y p (discreteShadowingFixedPoint A P f y p) =
      discreteShadowingFixedPoint A P f y p := by
  have hex := existsUnique_discreteShadowingOp_fixedPoint hc_nonneg hf_lip hc_sum hq_bdd hε_sum
    hL_bdd hy hq
  rw [discreteShadowingFixedPoint_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1
lemma discreteShadowingFixedPoint_eq_of_isFixedPt {z : ℤ →ᵇ X}
    (hz : discreteShadowingOp A P f y p z = z) :
    z = discreteShadowingFixedPoint A P f y p := by
  have hex := existsUnique_discreteShadowingOp_fixedPoint hc_nonneg hf_lip hc_sum hq_bdd hε_sum
    hL_bdd hy hq
  rw [discreteShadowingFixedPoint_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2 z hz
lemma norm_discreteShadowingFixedPoint_le :
    ‖discreteShadowingFixedPoint A P f y p‖ ≤
      discreteErrorConst A P ε / (1 - discreteContractionConst A P c) := by
  set z := discreteShadowingFixedPoint A P f y p
  have hz := discreteShadowingFixedPoint_spec hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy hq
  have hbound := norm_discreteShadowingOp_le hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy z
  rw [hz] at hbound; rw [le_div_iff₀ (sub_pos.mpr hq)]; linarith
lemma isSemilinearDiffSol_discreteShadowedSol :
    IsSemilinearDiffSol A (f p) (discreteShadowedSol A P f y p) :=
  isSemilinearDiffSol_of_discreteShadowingOp_eq hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy
    (discreteShadowingFixedPoint_spec hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy hq)
lemma norm_discreteShadowedSol_sub_le (n : ℤ) :
    ‖discreteShadowedSol A P f y p n - y p n‖ ≤
      discreteErrorConst A P ε / (1 - discreteContractionConst A P c) := by
  rw [discreteShadowedSol_apply, add_sub_cancel_left]
  exact ((discreteShadowingFixedPoint A P f y p).norm_coe_le_norm n).trans
    (norm_discreteShadowingFixedPoint_le hc_nonneg hf_lip hc_sum hq_bdd hε_sum hL_bdd hy hq)
lemma eq_discreteShadowedSol_of_isSemilinearDiffSol (hA : HasNoNonzeroBoundedLinearDiffSol A)
    {x : ℤ → X} {M : ℝ} (hx_sol : IsSemilinearDiffSol A (f p) x)
    (hx_bdd : ∀ n : ℤ, ‖x n - y p n‖ ≤ M) : x = discreteShadowedSol A P f y p := by
  let z : ℤ →ᵇ X := ofNormedAddCommGroupDiscrete (fun n ↦ x n - y p n) M hx_bdd
  have hx_eq : (fun n ↦ y p n + z n) = x := by ext n; change y p n + (x n - y p n) = x n; abel
  have hz_fp := (discreteShadowingOp_eq_iff_isSemilinearDiffSol hc_nonneg hf_lip hc_sum hq_bdd
    hε_sum hL_bdd hy hA z).mpr (hx_eq.symm ▸ hx_sol)
  have hz_eq := discreteShadowingFixedPoint_eq_of_isFixedPt hc_nonneg hf_lip hc_sum hq_bdd
    hε_sum hL_bdd hy hq hz_fp
  ext n; rw [← hx_eq]; change y p n + z n = y p n + discreteShadowingFixedPoint A P f y p n
  rw [hz_eq]
end ContractingFixedPoint
end OperatorEstimates
end ShadowingFixedParam

section ShadowingTheorem
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Parameterized discrete nonautonomous shadowing theorem without hyperbolicity: if the
homogeneous linear difference equation admits no nonzero bounded solution, `\hat{q} < 1`, and
`\hat{L} < \infty`, then for every `p ∈ S` and `ε`-approximate solution `y p`, there exists a unique
exact solution `x` of `IsSemilinearDiffSol A (f p) x` within `\hat{L} / (1 - \hat{q})` of `y p`. -/
theorem existsUnique_isSemilinearDiffSol {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X}
    {f : E → ℤ × X → X} {y : E → ℤ → X} {S : Set E} {c ε : ℤ → ℝ}
    (hA : HasNoNonzeroBoundedLinearDiffSol A) (hc_nonneg : ∀ n : ℤ, 0 ≤ c n)
    (hf_lip : ∀ p ∈ S, ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f p (n, x₁) - f p (n, x₂)‖ ≤ c n * ‖x₁ - x₂‖)
    (hc_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ c (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hq_bdd : BddAbove (Set.range fun m ↦ ∑' n, c (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hq : discreteContractionConst A P c < 1) (hε_pos : ∀ n : ℤ, 0 < ε n)
    (hε_sum : ∀ m : ℤ, Summable (fun n : ℤ ↦ ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hL_bdd : BddAbove (Set.range fun m ↦ ∑' n, ε (n - 1) * ‖discreteGreenKernel A P m n‖))
    (hy : ∀ p ∈ S, ∀ n : ℤ, ‖y p (n + 1) - A n (y p n) - f p (n, y p n)‖ ≤ ε n) :
    ∀ p ∈ S, ∃! x : ℤ → X, IsSemilinearDiffSol A (f p) x ∧ ∀ n : ℤ,
      ‖x n - y p n‖ ≤ discreteErrorConst A P ε / (1 - discreteContractionConst A P c) := by
  have hR0 := div_nonneg (discreteErrorConst_nonneg (fun n ↦ (hε_pos n).le) hL_bdd)
    (sub_nonneg.mpr hq.le)
  intro p hp
  let ball := Metric.closedBall (0 : ℤ →ᵇ X)
    (discreteErrorConst A P ε / (1 - discreteContractionConst A P c))
  have hmaps : MapsTo (discreteShadowingOp A P f y p) ball ball := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    have hpos : 0 < 1 - discreteContractionConst A P c := sub_pos.mpr hq
    have h1 := norm_discreteShadowingOp_le hc_nonneg (hf_lip p hp) hc_sum hq_bdd hε_sum hL_bdd
      (hy p hp) z
    have h2 := mul_le_mul_of_nonneg_left hz (discreteContractionConst_nonneg hc_nonneg hq_bdd)
    have h3 : discreteErrorConst A P ε + discreteContractionConst A P c *
        (discreteErrorConst A P ε / (1 - discreteContractionConst A P c)) =
        discreteErrorConst A P ε / (1 - discreteContractionConst A P c) := by
      field_simp [hpos.ne']; ring
    linarith
  have hcontr := contractingWith_discreteShadowingOp hc_nonneg (hf_lip p hp) hc_sum hq_bdd
    hε_sum hL_bdd (hy p hp) hq
  have hcontr_ball : ContractingWith
      ⟨discreteContractionConst A P c, discreteContractionConst_nonneg hc_nonneg hq_bdd⟩
      (hmaps.restrict (discreteShadowingOp A P f y p) ball ball) :=
    ⟨hcontr.1, fun z₁ z₂ ↦ hcontr.2 z₁.1 z₂.1⟩
  obtain ⟨z, hz_mem, hz_fp, -, -⟩ := hcontr_ball.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps (Metric.mem_closedBall_self hR0) (edist_ne_top _ _)
  rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
  refine ⟨fun n ↦ y p n + z n, ⟨isSemilinearDiffSol_of_discreteShadowingOp_eq hc_nonneg
    (hf_lip p hp) hc_sum hq_bdd hε_sum hL_bdd (hy p hp) hz_fp,
    fun n ↦ (add_sub_cancel_left (y p n) (z n)).symm ▸ (z.norm_coe_le_norm n).trans hz_mem⟩,
    fun x ⟨hx_sol, hx_bdd⟩ ↦ ?_⟩
  rw [eq_discreteShadowedSol_of_isSemilinearDiffSol hc_nonneg (hf_lip p hp) hc_sum hq_bdd hε_sum
    hL_bdd (hy p hp) hq hA hx_sol hx_bdd, discreteShadowedSol_def,
    ← discreteShadowingFixedPoint_eq_of_isFixedPt hc_nonneg (hf_lip p hp) hc_sum hq_bdd hε_sum
      hL_bdd (hy p hp) hq hz_fp]
end ShadowingTheorem

/-! ### Discrete exponential dichotomy and parameterized Hyers–Ulam shadowing -/

section ExponentialDichotomy
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- The homogeneous linear difference equation `x (n + 1) = A n (x n)` admits a discrete
exponential dichotomy with projections `P : ℤ → X →L[ℝ] X` and constants `D, ρ > 0`. -/
def HasDiscreteExponentialDichotomy (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (D ρ : ℝ) : Prop :=
  0 < D ∧ 0 < ρ ∧ (∀ n : ℤ, IsIdempotentElem (P n)) ∧
    (∀ m n : ℤ, (discretePropagator A m n : X →L[ℝ] X).comp (P n) =
      (P m).comp (discretePropagator A m n : X →L[ℝ] X)) ∧
    ∀ m n : ℤ, ‖discreteGreenKernel A P m n‖ ≤ D * Real.exp (-ρ * |(m - n : ℝ)|)
lemma hasDiscreteExponentialDichotomy_def (A : ℤ → X ≃L[ℝ] X) (P : ℤ → X →L[ℝ] X) (D ρ : ℝ) :
    HasDiscreteExponentialDichotomy A P D ρ ↔ 0 < D ∧ 0 < ρ ∧ (∀ n : ℤ, IsIdempotentElem (P n)) ∧
      (∀ m n : ℤ, (discretePropagator A m n : X →L[ℝ] X).comp (P n) =
        (P m).comp (discretePropagator A m n : X →L[ℝ] X)) ∧
      ∀ m n : ℤ, ‖discreteGreenKernel A P m n‖ ≤ D * Real.exp (-ρ * |(m - n : ℝ)|) := Iff.rfl
@[simp, grind =] lemma hasDiscreteExponentialDichotomy_iff {A : ℤ → X ≃L[ℝ] X}
    {P : ℤ → X →L[ℝ] X} {D ρ : ℝ} : HasDiscreteExponentialDichotomy A P D ρ ↔
      0 < D ∧ 0 < ρ ∧ (∀ n : ℤ, IsIdempotentElem (P n)) ∧
        (∀ m n : ℤ, (discretePropagator A m n : X →L[ℝ] X).comp (P n) =
          (P m).comp (discretePropagator A m n : X →L[ℝ] X)) ∧
        ∀ m n : ℤ, ‖discreteGreenKernel A P m n‖ ≤ D * Real.exp (-ρ * |(m - n : ℝ)|) := Iff.rfl
private lemma hasSum_exp_neg_mul_abs_sub {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) :
    HasSum (fun n : ℤ ↦ Real.exp (-ρ * |(m - n : ℝ)|))
      ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))) := by
  have hr1 : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ)
  let f : ℤ → ℝ := fun z ↦ Real.exp (-ρ * |(z : ℝ)|)
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1
  have hnat : HasSum (fun k : ℕ ↦ f k) (1 - Real.exp (-ρ))⁻¹ := hgeom.congr_fun fun k ↦ by
    dsimp [f]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k), mul_comm (-ρ),
      Real.exp_nat_mul]
  have hneg : HasSum (fun k : ℕ ↦ f (-(k : ℤ))) (1 - Real.exp (-ρ))⁻¹ := hgeom.congr_fun fun k ↦ by
    dsimp [f]; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg k),
      mul_comm (-ρ), Real.exp_nat_mul]
  have hzero : HasSum f ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))) := by
    have hsum := HasSum.of_nat_of_neg (f := f) hnat hneg
    have hval : (1 - Real.exp (-ρ))⁻¹ + (1 - Real.exp (-ρ))⁻¹ - f 0 =
        (1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ)) := by
      have hne : 1 - Real.exp (-ρ) ≠ 0 := sub_ne_zero.mpr hr1.ne'
      dsimp [f]; simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero]
      field_simp [hne]; ring
    rwa [hval] at hsum
  refine ((Equiv.subLeft m).hasSum_iff.mpr hzero).congr_fun fun n ↦ ?_
  dsimp [f]; simp [Equiv.subLeft_apply, Int.cast_sub]
lemma summable_exp_neg_mul_abs_sub {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) :
    Summable (fun n : ℤ ↦ Real.exp (-ρ * |(m - n : ℝ)|)) :=
  (hasSum_exp_neg_mul_abs_sub hρ m).summable
/-- Exact two-sided discrete geometric series formula
`∑' n : ℤ, exp (-ρ * |m - n|) = (1 + exp (-ρ)) / (1 - exp (-ρ))` for `0 < ρ`. -/
theorem tsum_exp_neg_mul_abs_sub {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) :
    (∑' n : ℤ, Real.exp (-ρ * |(m - n : ℝ)|)) = (1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ)) :=
  (hasSum_exp_neg_mul_abs_sub hρ m).tsum_eq
variable {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {D ρ : ℝ}
/-- Any linear difference system admitting a discrete exponential dichotomy has no nonzero bounded
solution on `ℤ`. -/
theorem HasDiscreteExponentialDichotomy.hasNoNonzeroBoundedLinearDiffSol
    (hED : HasDiscreteExponentialDichotomy A P D ρ) : HasNoNonzeroBoundedLinearDiffSol A := by
  rcases hED with ⟨hD, hρ, -, hcomm, hG⟩
  intro x hx hbdd; obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max M₀ 0
  have hx_le : ∀ n : ℤ, ‖x n‖ ≤ M := fun n ↦
    (hM₀ (x n) (Set.mem_range_self n)).trans (le_max_left M₀ 0)
  have hx_prop := isLinearDiffSol_iff_discretePropagator.mp hx
  have htend : Tendsto (fun k : ℕ ↦ (D * M) * (Real.exp (-ρ)) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ))).const_mul (D * M)
  have hstep_le : ∀ m n : ℤ, ‖discreteGreenKernel A P m n (x n)‖ ≤
      (D * M) * Real.exp (-ρ * |(m - n : ℝ)|) := fun m n ↦
    ((discreteGreenKernel A P m n).le_opNorm _).trans <|
      (mul_le_mul (hG m n) (hx_le n) (norm_nonneg _)
        (mul_nonneg hD.le (Real.exp_pos _).le)).trans_eq (by ring)
  ext m; change x m = 0
  have hP0 : P m (x m) = 0 := norm_le_zero_iff.mp <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ by
      have hPm : P m (x m) = discreteGreenKernel A P m (m - k) (x (m - k)) := by
        rw [hx_prop m (m - k), discreteGreenKernel_of_le A P (by omega)]
        exact (DFunLike.congr_fun (hcomm m (m - k)) (x (m - k))).symm
      have habs : |(m : ℝ) - ((m - (k : ℤ) : ℤ) : ℝ)| = (k : ℝ) := by
        push_cast; rw [sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg k)]
      rw [hPm]; refine (hstep_le m (m - k)).trans_eq ?_
      rw [habs, mul_comm (-ρ) (k : ℝ), Real.exp_nat_mul]
  have hQ0 : x m - P m (x m) = 0 := norm_le_zero_iff.mp <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds (htend.comp (tendsto_add_atTop_nat 1)) fun k ↦ by
      set n : ℤ := m + (k + 1 : ℕ)
      have hcomm_apply :
          discretePropagator A m n (P n (x n)) = P m (discretePropagator A m n (x n)) :=
        DFunLike.congr_fun (hcomm m n) (x n)
      have hQm : x m - P m (x m) = -(discreteGreenKernel A P m n (x n)) := by
        rw [discreteGreenKernel_of_lt A P (by omega)]
        simp only [neg_apply, ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_sub, neg_neg]
        rw [hcomm_apply, ← hx_prop m n]
      have habs : |(m - n : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
        have hmn : (m : ℝ) - (n : ℝ) = -((k + 1 : ℕ) : ℝ) := by simp only [n]; push_cast; ring
        rw [hmn, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [hQm, norm_neg]; refine (hstep_le m n).trans_eq ?_
      rw [habs, mul_comm (-ρ), Real.exp_nat_mul]; rfl
  rwa [hP0, sub_zero] at hQ0
lemma HasDiscreteExponentialDichotomy.summable_mul_norm_discreteGreenKernel
    (hED : HasDiscreteExponentialDichotomy A P D ρ) (w : ℝ) (m : ℤ) :
    Summable (fun n : ℤ ↦ w * ‖discreteGreenKernel A P m n‖) := by
  rcases hED with ⟨_, hρ, -, -, hG⟩
  refine Summable.of_norm_bounded
    ((summable_exp_neg_mul_abs_sub hρ m).mul_left (|w| * D)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hG m n) (abs_nonneg w)
lemma HasDiscreteExponentialDichotomy.tsum_mul_norm_discreteGreenKernel_le {w : ℝ}
    (hED : HasDiscreteExponentialDichotomy A P D ρ) (hw : 0 ≤ w) (m : ℤ) :
    (∑' n : ℤ, w * ‖discreteGreenKernel A P m n‖) ≤
      w * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))) := by
  have hsum := hED.summable_mul_norm_discreteGreenKernel w m
  rcases hED with ⟨_, hρ, -, -, hG⟩
  refine (hsum.tsum_le_tsum (fun n ↦ by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hG m n) hw)
    ((summable_exp_neg_mul_abs_sub hρ m).mul_left (w * D))).trans_eq ?_
  rw [tsum_mul_left, tsum_exp_neg_mul_abs_sub hρ m]
lemma HasDiscreteExponentialDichotomy.bddAbove_tsum_mul_norm_discreteGreenKernel {w : ℝ}
    (hED : HasDiscreteExponentialDichotomy A P D ρ) (hw : 0 ≤ w) :
    BddAbove (Set.range fun m ↦ ∑' n, w * ‖discreteGreenKernel A P m n‖) :=
  ⟨w * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))),
    by rintro _ ⟨m, rfl⟩; exact hED.tsum_mul_norm_discreteGreenKernel_le hw m⟩
lemma HasDiscreteExponentialDichotomy.discreteContractionConst_const_le {c : ℝ}
    (hED : HasDiscreteExponentialDichotomy A P D ρ) (hc : 0 ≤ c) :
    discreteContractionConst A P (fun _ ↦ c) ≤
      c * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))) :=
  ciSup_le fun m ↦ hED.tsum_mul_norm_discreteGreenKernel_le hc m
lemma HasDiscreteExponentialDichotomy.discreteErrorConst_const_le {ε : ℝ}
    (hED : HasDiscreteExponentialDichotomy A P D ρ) (hε : 0 ≤ ε) :
    discreteErrorConst A P (fun _ ↦ ε) ≤
      ε * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))) :=
  ciSup_le fun m ↦ hED.tsum_mul_norm_discreteGreenKernel_le hε m
end ExponentialDichotomy

section HyersUlamShadowing
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
/-- Parameterized discrete Hyers–Ulam shadowing under discrete exponential dichotomy. -/
theorem existsUnique_isSemilinearDiffSol_of_exponentialDichotomy
    {A : ℤ → X ≃L[ℝ] X} {P : ℤ → X →L[ℝ] X} {D ρ : ℝ}
    {f : E → ℤ × X → X} {y : E → ℤ → X} {S : Set E} {c ε : ℝ}
    (hED : HasDiscreteExponentialDichotomy A P D ρ) (hc : 0 ≤ c)
    (hf_lip : ∀ p ∈ S, ∀ n : ℤ, ∀ x₁ x₂ : X, ‖f p (n, x₁) - f p (n, x₂)‖ ≤ c * ‖x₁ - x₂‖)
    (hq : c * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ))) < 1) (hε : 0 < ε)
    (hy : ∀ p ∈ S, ∀ n : ℤ, ‖y p (n + 1) - A n (y p n) - f p (n, y p n)‖ ≤ ε) :
    ∀ p ∈ S, ∃! x : ℤ → X, IsSemilinearDiffSol A (f p) x ∧ ∀ n : ℤ, ‖x n - y p n‖ ≤
      (ε * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ)))) /
        (1 - c * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ)))) := by
  have hA := hED.hasNoNonzeroBoundedLinearDiffSol
  have hc_sum := hED.summable_mul_norm_discreteGreenKernel c
  have hq_bdd := hED.bddAbove_tsum_mul_norm_discreteGreenKernel hc
  have hq_le := hED.discreteContractionConst_const_le hc
  have hq_const : discreteContractionConst A P (fun _ ↦ c) < 1 := hq_le.trans_lt hq
  have hε_sum := hED.summable_mul_norm_discreteGreenKernel ε
  have hL_bdd := hED.bddAbove_tsum_mul_norm_discreteGreenKernel hε.le
  have hL_le := hED.discreteErrorConst_const_le hε.le
  have hex := existsUnique_isSemilinearDiffSol hA (fun _ ↦ hc) hf_lip hc_sum hq_bdd hq_const
    (fun _ ↦ hε) hε_sum hL_bdd hy
  have hratio_le : discreteErrorConst A P (fun _ ↦ ε) /
      (1 - discreteContractionConst A P (fun _ ↦ c)) ≤
      (ε * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ)))) /
        (1 - c * D * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-ρ)))) :=
    div_le_div₀ ((discreteErrorConst_nonneg (fun _ ↦ hε.le) hL_bdd).trans hL_le) hL_le
      (sub_pos.mpr hq) (sub_le_sub_left hq_le 1)
  intro p hp; obtain ⟨x, ⟨hx_sol, hx_bdd⟩, _⟩ := hex p hp
  refine ⟨x, ⟨hx_sol, fun n ↦ (hx_bdd n).trans hratio_le⟩, fun x' ⟨hx'_sol, hx'_bdd⟩ ↦ ?_⟩
  exact (eq_discreteShadowedSol_of_isSemilinearDiffSol (fun _ ↦ hc) (hf_lip p hp) hc_sum hq_bdd
    hε_sum hL_bdd (hy p hp) hq_const hA hx'_sol hx'_bdd).trans
    (eq_discreteShadowedSol_of_isSemilinearDiffSol (fun _ ↦ hc) (hf_lip p hp) hc_sum hq_bdd
      hε_sum hL_bdd (hy p hp) hq_const hA hx_sol hx_bdd).symm
end HyersUlamShadowing
section NonVacuity
/-- Canonical contracting scalar operator `x ↦ exp (-1) • x` as a continuous linear equivalence. -/
def expNegOneEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.equivOfInverse (Real.exp (-1) • ContinuousLinearMap.id ℝ X)
    (Real.exp 1 • ContinuousLinearMap.id ℝ X)
    (fun x ↦ by simp [smul_smul, ← Real.exp_add]) (fun x ↦ by simp [smul_smul, ← Real.exp_add])
private lemma discreteForwardProd_expNegOneEquiv (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (n : ℤ) : ∀ d : ℕ, ∀ x : X,
      discreteForwardProd (fun _ ↦ expNegOneEquiv X) n d x = (Real.exp (-1)) ^ d • x
  | 0, x => by simp [discreteForwardProd]
  | d + 1, x => by
    rw [discreteForwardProd, ContinuousLinearEquiv.trans_apply,
      discreteForwardProd_expNegOneEquiv X n d x]; simp [expNegOneEquiv, pow_succ, mul_smul]
/-- Every real normed space admits a contracting discrete exponential dichotomy (`D = 1, ρ = 1`). -/
theorem hasDiscreteExponentialDichotomy_expNegOne (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : HasDiscreteExponentialDichotomy (fun _ : ℤ ↦ expNegOneEquiv X)
      (fun _ : ℤ ↦ ContinuousLinearMap.id ℝ X) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl,
    fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl, fun m n ↦ ?_⟩
  rcases le_or_gt n m with hnm | hmn
  · rw [discreteGreenKernel_of_le _ _ hnm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    cases h : m - n with
    | ofNat d =>
      have habs : |(m - n : ℝ)| = (d : ℝ) := by
        have hmn' : (m : ℝ) - (n : ℝ) = (d : ℝ) := by exact_mod_cast h
        rw [hmn', abs_of_nonneg (Nat.cast_nonneg d)]
      have hprop : discretePropagator (fun _ ↦ expNegOneEquiv X) m n x =
          (Real.exp (-1)) ^ d • x := by
        rw [discretePropagator_def, h]; exact discreteForwardProd_expNegOneEquiv X n d x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.coe_coe, hprop, norm_smul, habs, one_mul, ← Real.exp_nat_mul,
        mul_comm (d : ℝ) (-1), Real.norm_of_nonneg (Real.exp_pos _).le, le_rfl]
    | negSucc d => omega
  · rw [discreteGreenKernel_of_lt _ _ hmn, sub_self, ContinuousLinearMap.comp_zero, neg_zero,
      norm_zero]; positivity
/-- Joint hypothesis non-vacuity on `ℕ →ᵇ ℝ` over `Set.Ioo (0 : ℝ) 1`. -/
theorem exists_infiniteDim_discreteShadowing_witness :
    ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∃! x : ℤ → (ℕ →ᵇ ℝ),
      IsSemilinearDiffSol (fun _ ↦ expNegOneEquiv (ℕ →ᵇ ℝ)) (fun q ↦ (1 / 4 : ℝ) • q.2) x ∧
      ∀ n : ℤ, ‖x n - const ℕ (p / 2)‖ ≤ (1 * 1 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1)))) /
        (1 - (1 / 4) * 1 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1)))) := by
  have hem1 : Real.exp (-1) ≤ 1 / 2 := by
    have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by positivity) (by norm_num [he1])
  have hq : (1 / 4 : ℝ) * 1 * ((1 + Real.exp (-1)) / (1 - Real.exp (-1))) < 1 := by
    rw [mul_one, ← mul_div_assoc, div_lt_iff₀ (by linarith)]; linarith
  refine existsUnique_isSemilinearDiffSol_of_exponentialDichotomy
    (hasDiscreteExponentialDichotomy_expNegOne (ℕ →ᵇ ℝ)) (by norm_num)
    (fun _ _ _ _ _ ↦ by dsimp only; rw [← smul_sub (1 / 4 : ℝ), norm_smul,
      Real.norm_of_nonneg (by norm_num)]) hq zero_lt_one fun p hp _ ↦ ?_
  have hstep : const ℕ (p / 2) - expNegOneEquiv (ℕ →ᵇ ℝ) (const ℕ (p / 2)) -
      (1 / 4 : ℝ) • const ℕ (p / 2) = const ℕ ((3 / 4 - Real.exp (-1)) * (p / 2)) := by
    ext k; simp [expNegOneEquiv]; ring
  rw [hstep, norm_const_eq, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith [Real.exp_pos (-1)], by linarith [Real.exp_pos (-1)]⟩)
    (abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩) (abs_nonneg _) zero_le_one).trans_eq
    (mul_one 1)
end NonVacuity
end Papers.arxiv_2302_12603
end
