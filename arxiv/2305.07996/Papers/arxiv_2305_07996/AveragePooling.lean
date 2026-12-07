module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuesheng Xu,
   "Successive Affine Learning for Deep Neural Networks",
   arXiv:2305.07996 (v2), https://arxiv.org/abs/2305.07996. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2305_07996.Defs

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Average Pooling Operator and Successive Affine Learning Foundations

This module formalizes the average pooling operator $\mathcal{P}_\mu$ and the continuous Successive
Affine Learning (SAL) model (both with average pooling and with square weight matrices) from
Sections 3--5 of Yuesheng Xu, *"Successive Affine Learning for Deep Neural Networks"*
(`arXiv:2305.07996v2`):

1. **Average pooling operator**:
   `avgPoolMatrix`, `avgPool`, `avgPoolRightInv`, `avgPool_rightInverse`, `avgPool_surjective`,
   `range_avgPool`, `rank_avgPoolMatrix`, `avgPool_zero`, `avgPoolTo`, and `avgPoolTo_self`.
2. **SAL with average pooling and square-matrix SAL**:
   `IsLocallyBoundedReal`, `salHidden`, `salAtom`, `salGradeFnPt`, `salSuperpositionPt`,
   `salOptErrorPt`, `salPoolErrorPt`, `salAtomLp`, `salFeatureMap`, `salPoolSubspace`,
   `salPoolSubspace_eq_span`, `eq_starProjection_iff_forall_norm_sq_le`,
   `exists_sal_step_minimizer`, `salGradeFnLp`, `salSuperpositionLp`, `salOptErrorLp`,
   `sal_expansion_lp`, `IsSALSequence`, `canonicalSALWeights`, `canonicalSALBiases`,
   `canonicalSALParams_isSALSequence`, `IsSquareSALSequence`, and
   `isSquareSALSequence_iff_isSALSequence`.

## Source correspondence

- Section 3 (`\label{Linear}`, lines 324--464) & Figure 3.2 (`structure_pdf.pdf`, line 454):
  - `\eqref{error-function1}`--`\eqref{total-ff_k+1}` (lines 349--448): `IsSquareSALSequence`,
    `isSquareSALSequence_iff_isSALSequence`
- Section 4 (`\label{Average-Pooling}`, lines 535--664):
  - `\eqref{averagepooling}` (lines 548--554): `avgPoolMatrix`, `avgPool`,
    `avgPool_apply_eq_mulVec`, `avgPool_zero`, `avgPoolRightInv`, `avgPool_rightInverse`,
    `avgPool_surjective`, `range_avgPool`, `rank_avgPoolMatrix`, `avgPoolTo`,
    `avgPoolTo_apply_of_le`, `avgPoolTo_add_eq_avgPool`, `avgPoolTo_surjective_of_le`,
    `avgPoolTo_self`
  - `\eqref{error-function1-pooling}`--`\eqref{Orthogonal-expansion}` (lines 555--650):
    `salHidden`, `salAtom`, `salGradeFnPt`, `salSuperpositionPt`, `salOptErrorPt`,
    `salPoolErrorPt`, `salAtomLp`, `salGradeFnLp`, `salSuperpositionLp`, `salOptErrorLp`,
    `sal_expansion_lp`, `IsSALSequence`, `exists_sal_step_minimizer`, `canonicalSALWeights`,
    `canonicalSALBiases`, `canonicalSALParams_isSALSequence`
- Section 5 (`\eqref{SpaceA-k}`, `\eqref{step(k+1)-G2}`, lines 703--749):
  - `IsLocallyBoundedReal`, `memLp_salHidden`, `salFeatureMap`, `salPoolSubspace`,
    `salPoolSubspace_eq_span`, `eq_starProjection_iff_forall_norm_sq_le`

## Formalization Notes

None in this module; see `Papers/arxiv_2305_07996/Analysis.lean` and
`README.md#formalization-notes` for domain boundedness/measurability in `Lemma \ref{cN_k-inL2}`
and non-orthogonality of distinct-grade increments in the commentary following
`\eqref{Orthogonal-expansion}`.
-/

public section

namespace Papers.arxiv_2305_07996

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix

/-! ### Average Pooling Operator -/

/-- Matrix representation $\mathbf{P}_\mu \in \mathbb{R}^{d \times (d + \mu)}$ of the average
pooling operator $\mathcal{P}_\mu$: entry $(i, k)$ equals $(\mu + 1)^{-1}$ if
$i \le k \le i + \mu$ and $0$ otherwise. -/
noncomputable def avgPoolMatrix (d μ : ℕ) : Matrix (Fin d) (Fin (d + μ)) ℝ :=
  Matrix.of fun i k ↦ if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + μ then 1 / ((μ : ℝ) + 1) else 0

/-- Definitional equation for `avgPoolMatrix`. -/
theorem avgPoolMatrix_def (d μ : ℕ) :
    avgPoolMatrix d μ =
      Matrix.of fun i k ↦ if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + μ then 1 / ((μ : ℝ) + 1) else 0 := by rfl

/-- Entry evaluation of `avgPoolMatrix`. -/
@[simp, grind =]
theorem avgPoolMatrix_apply (d μ : ℕ) (i : Fin d) (k : Fin (d + μ)) :
    avgPoolMatrix d μ i k =
      if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + μ then 1 / ((μ : ℝ) + 1) else 0 := by rfl

/-- Average pooling continuous linear operator $\mathcal{P}_\mu : \mathbb{R}^{d + \mu} \to
\mathbb{R}^d$ given coordinatewise by $(\mathcal{P}_\mu \mathbf{x})_i :=
\frac{1}{\mu + 1} \sum_{j=0}^\mu x_{i + j}$. -/
noncomputable def avgPool (d μ : ℕ) : Euclid (d + μ) →L[ℝ] Euclid d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
        (1 / ((μ : ℝ) + 1)) * ∑ j : Fin (μ + 1), x.ofLp ⟨i.1 + j.1, by omega⟩
      map_add' := fun x y ↦ by
        ext i
        simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

/-- Coordinate evaluation of `avgPool`. -/
@[simp, grind =]
theorem avgPool_apply (d μ : ℕ) (x : Euclid (d + μ)) (i : Fin d) :
    (avgPool d μ x).ofLp i =
      (1 / ((μ : ℝ) + 1)) * ∑ j : Fin (μ + 1), x.ofLp ⟨i.1 + j.1, by omega⟩ := by rfl

/-- Matrix-vector representation $(\mathcal{P}_\mu \mathbf{x}) = \mathbf{P}_\mu \mathbf{x}$ of
the average pooling operator. -/
theorem avgPool_apply_eq_mulVec (d μ : ℕ) (x : Euclid (d + μ)) :
    (avgPool d μ x).ofLp = avgPoolMatrix d μ *ᵥ x.ofLp := by
  ext i
  rw [avgPool_apply, Matrix.mulVec, dotProduct]
  have hsum : (∑ k : Fin (d + μ), avgPoolMatrix d μ i k * x.ofLp k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + μ) ↦ i.1 ≤ k.1 ∧ k.1 ≤ i.1 + μ),
        (1 / ((μ : ℝ) + 1)) * x.ofLp k := by
    simp_rw [avgPoolMatrix_apply, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
  rw [hsum, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun (j : Fin (μ + 1)) _ ↦ (⟨i.1 + j.1, by omega⟩ : Fin (d + μ)))
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · ext
    have := congrArg Fin.val h
    dsimp at this
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.1 - i.1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp
    omega

/-- At $\mu = 0$, the average pooling operator $\mathcal{P}_0 : \mathbb{R}^{d+0} \to \mathbb{R}^d$
acts as the identity coordinatewise. -/
@[simp]
theorem avgPool_zero (d : ℕ) (x : Euclid (d + 0)) (i : Fin d) :
    (avgPool d 0 x).ofLp i = x.ofLp i := by
  rw [avgPool_apply]
  simp

/-- Auxiliary backward-recursion coordinates for the explicit right inverse of $\mathcal{P}_\mu$. -/
noncomputable def avgPoolRightInvCoord (d μ : ℕ) (y : Fin d → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    if _h : r < d then
      ((μ : ℝ) + 1) * y ⟨d - 1 - r, by omega⟩ -
        ∑ j ∈ (Finset.Icc 1 μ).attach,
          have : r + 1 - j.1 < r + 1 := by
            have hj := (Finset.mem_Icc.mp j.2).1
            omega
          avgPoolRightInvCoord d μ y (r + 1 - j.1)
    else 0
termination_by r => r

private theorem avgPoolRightInvCoord_spec (d μ : ℕ) (y : Fin d → ℝ) (r : ℕ) (hr : r < d) :
    (1 / ((μ : ℝ) + 1)) *
      (avgPoolRightInvCoord d μ y (r + 1) +
        ∑ j ∈ Finset.Icc 1 μ, avgPoolRightInvCoord d μ y (r + 1 - j)) =
      y ⟨d - 1 - r, by omega⟩ := by
  have hμ : (μ : ℝ) + 1 ≠ 0 := by positivity
  rw [avgPoolRightInvCoord.eq_def]
  simp only [hr, ↓reduceDIte]
  rw [Finset.sum_attach (Finset.Icc 1 μ) (fun j ↦ avgPoolRightInvCoord d μ y (r + 1 - j)),
    sub_add_cancel]
  field_simp [hμ]

/-- Explicit right-inverse map $\mathbb{R}^d \to \mathbb{R}^{d + \mu}$ for the average pooling
operator $\mathcal{P}_\mu$, constructed by backward triangular substitution. -/
noncomputable def avgPoolRightInv (d μ : ℕ) (y : Euclid d) : Euclid (d + μ) :=
  WithLp.toLp 2 fun k : Fin (d + μ) ↦
    if k.1 < d then avgPoolRightInvCoord d μ y.ofLp (d - k.1) else 0

/-- Definitional equation for `avgPoolRightInv`. -/
theorem avgPoolRightInv_def (d μ : ℕ) (y : Euclid d) :
    avgPoolRightInv d μ y =
      WithLp.toLp 2 fun k : Fin (d + μ) ↦
        if k.1 < d then avgPoolRightInvCoord d μ y.ofLp (d - k.1) else 0 := by rfl

/-- `avgPoolRightInv` is a right inverse of `avgPool d μ`. -/
theorem avgPool_rightInverse (d μ : ℕ) :
    Function.RightInverse (avgPoolRightInv d μ) (avgPool d μ) := by
  intro y
  ext i
  rw [avgPool_apply]
  have hi : i.1 < d := i.2
  have hsplit : (∑ j : Fin (μ + 1), (avgPoolRightInv d μ y).ofLp ⟨i.1 + j.1, by omega⟩) =
      (avgPoolRightInv d μ y).ofLp ⟨i.1, by omega⟩ +
        ∑ j ∈ Finset.Icc 1 μ,
          if h : i.1 + j < d then (avgPoolRightInv d μ y).ofLp ⟨i.1 + j, by omega⟩ else 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_bij (fun (j : Fin μ) _ ↦ j.1 + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ h ↦ by ext; omega)
      (fun m hm ↦ ?_)
      (fun j _ ↦ ?_)
    · obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp
      omega
    · simp only [avgPoolRightInv, WithLp.ofLp_toLp]
      by_cases h : i.1 + (j.1 + 1) < d
      · simp [h]
      · simp [h]
  rw [hsplit]
  have h0 : (avgPoolRightInv d μ y).ofLp ⟨i.1, by omega⟩ =
      avgPoolRightInvCoord d μ y.ofLp ((d - 1 - i.1) + 1) := by
    simp only [avgPoolRightInv, WithLp.ofLp_toLp, hi, ite_true]
    have hd : d - i.1 = d - 1 - i.1 + 1 := by omega
    rw [hd]
  have htail : (∑ j ∈ Finset.Icc 1 μ,
      if h : i.1 + j < d then (avgPoolRightInv d μ y).ofLp ⟨i.1 + j, by omega⟩ else 0) =
      ∑ j ∈ Finset.Icc 1 μ, avgPoolRightInvCoord d μ y.ofLp ((d - 1 - i.1) + 1 - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    by_cases h : i.1 + j < d
    · simp only [h, ↓reduceDIte, avgPoolRightInv, WithLp.ofLp_toLp, ite_true]
      have hd : d - (i.1 + j) = d - 1 - i.1 + 1 - j := by omega
      rw [hd]
    · simp only [h, ↓reduceDIte]
      have hzero : d - 1 - i.1 + 1 - j = 0 := by omega
      rw [hzero, avgPoolRightInvCoord.eq_1]
  rw [h0, htail]
  have hspec := avgPoolRightInvCoord_spec d μ y.ofLp (d - 1 - i.1) (by omega)
  convert hspec using 2
  ext
  dsimp
  omega

/-- Surjectivity of the average pooling operator $\mathcal{P}_\mu : \mathbb{R}^{d + \mu} \to
\mathbb{R}^d$. -/
theorem avgPool_surjective (d μ : ℕ) : Function.Surjective (avgPool d μ) :=
  (avgPool_rightInverse d μ).surjective

/-- The range of $\mathcal{P}_\mu$ is the entire codomain $\mathbb{R}^d$. -/
theorem range_avgPool (d μ : ℕ) : LinearMap.range (avgPool d μ).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (avgPool_surjective d μ)

/-- Full row rank of the average pooling matrix $\mathbf{P}_\mu \in \mathbb{R}^{d \times (d+\mu)}$:
$\mathrm{rank}(\mathbf{P}_\mu) = d$. -/
theorem rank_avgPoolMatrix (d μ : ℕ) : (avgPoolMatrix d μ).rank = d := by
  have hrange : LinearMap.range (avgPoolMatrix d μ).mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := avgPool_surjective d μ (WithLp.toLp 2 y)
    refine ⟨x.ofLp, ?_⟩
    rw [Matrix.mulVecLin_apply, ← avgPool_apply_eq_mulVec, hx, WithLp.ofLp_toLp]
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_pi]
  simp

/-- Width-adapted average pooling operator $\mathcal{P}_{d - t} : \mathbb{R}^d \to \mathbb{R}^t$
for layer width $d \ge t$, avoiding dependent dimension casts. -/
noncomputable def avgPoolTo (t d : ℕ) : Euclid d →L[ℝ] Euclid t :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin t ↦
        (1 / ((d - t : ℕ) + 1 : ℝ)) *
          ∑ j : Fin (d - t + 1), if h : i.1 + j.1 < d then x.ofLp ⟨i.1 + j.1, h⟩ else 0
      map_add' := fun x y ↦ by
        ext i
        change (1 / ((d - t : ℕ) + 1 : ℝ)) *
            ∑ j : Fin (d - t + 1),
              (if h : i.1 + j.1 < d then (x + y).ofLp ⟨i.1 + j.1, h⟩ else 0) =
          (1 / ((d - t : ℕ) + 1 : ℝ)) *
            (∑ j : Fin (d - t + 1), if h : i.1 + j.1 < d then x.ofLp ⟨i.1 + j.1, h⟩ else 0) +
          (1 / ((d - t : ℕ) + 1 : ℝ)) *
            (∑ j : Fin (d - t + 1), if h : i.1 + j.1 < d then y.ofLp ⟨i.1 + j.1, h⟩ else 0)
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i.1 + j.1 < d
        · simp [h]
        · simp [h]
      map_smul' := fun c x ↦ by
        ext i
        change (1 / ((d - t : ℕ) + 1 : ℝ)) *
            ∑ j : Fin (d - t + 1),
              (if h : i.1 + j.1 < d then (c • x).ofLp ⟨i.1 + j.1, h⟩ else 0) =
          c * ((1 / ((d - t : ℕ) + 1 : ℝ)) *
            ∑ j : Fin (d - t + 1), if h : i.1 + j.1 < d then x.ofLp ⟨i.1 + j.1, h⟩ else 0)
        have hsum :
            (∑ j : Fin (d - t + 1),
              if h : i.1 + j.1 < d then (c • x).ofLp ⟨i.1 + j.1, h⟩ else 0) =
            c * ∑ j : Fin (d - t + 1),
              if h : i.1 + j.1 < d then x.ofLp ⟨i.1 + j.1, h⟩ else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : i.1 + j.1 < d
          · simp [h]
          · simp [h]
        rw [hsum]
        ring }

/-- Coordinate evaluation of `avgPoolTo`. -/
theorem avgPoolTo_apply (t d : ℕ) (x : Euclid d) (i : Fin t) :
    (avgPoolTo t d x).ofLp i =
      (1 / ((d - t : ℕ) + 1 : ℝ)) *
        ∑ j : Fin (d - t + 1), if h : i.1 + j.1 < d then x.ofLp ⟨i.1 + j.1, h⟩ else 0 := by rfl

/-- When $t \le d$, `avgPoolTo t d` computes the exact $(\mu + 1)$-point moving average with
$\mu = d - t$. -/
theorem avgPoolTo_apply_of_le {t d : ℕ} (h : t ≤ d) (x : Euclid d) (i : Fin t) :
    (avgPoolTo t d x).ofLp i =
      (1 / ((d - t : ℕ) + 1 : ℝ)) * ∑ j : Fin (d - t + 1), x.ofLp ⟨i.1 + j.1, by omega⟩ := by
  rw [avgPoolTo_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [show i.1 + j.1 < d by omega, ↓reduceDIte]

/-- When $d = t + \mu$, `avgPoolTo t (t + \mu)` coincides with `avgPool t \mu`. -/
theorem avgPoolTo_add_eq_avgPool (t μ : ℕ) (x : Euclid (t + μ)) :
    avgPoolTo t (t + μ) x = avgPool t μ x := by
  ext i
  rw [avgPoolTo_apply_of_le (Nat.le_add_right t μ) x i, avgPool_apply]
  have hsub : t + μ - t = μ := Nat.add_sub_cancel_left t μ
  congr 1
  · rw [hsub]
  · refine Finset.sum_bij (fun (j : Fin (t + μ - t + 1)) _ ↦ (⟨j.1, by omega⟩ : Fin (μ + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun _ _ ↦ rfl)

/-- Surjectivity of `avgPoolTo t d` whenever $t \le d$. -/
theorem avgPoolTo_surjective_of_le {t d : ℕ} (h : t ≤ d) :
    Function.Surjective (avgPoolTo t d) := by
  intro y
  obtain ⟨z, hz⟩ := avgPool_surjective t (d - t) y
  refine ⟨WithLp.toLp 2 (fun k : Fin d ↦ z.ofLp ⟨k.1, by omega⟩), ?_⟩
  ext i
  rw [avgPoolTo_apply_of_le h, ← hz, avgPool_apply]

/-- When $d = t$ ($\mu = 0$), `avgPoolTo t t` is the identity operator on $\mathbb{R}^t$. -/
@[simp]
theorem avgPoolTo_self (t : ℕ) : avgPoolTo t t = ContinuousLinearMap.id ℝ (Euclid t) := by
  ext x i
  rw [avgPoolTo_apply_of_le le_rfl]
  have hsum : (∑ j : Fin (t - t + 1), x.ofLp ⟨i.1 + j.1, by omega⟩) = x.ofLp i := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb
      exfalso
      apply hb
      ext
      dsimp
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp [hsum]

/-! ### Successive Affine Learning (SAL) with Average Pooling -/

/-- Scalar activation local boundedness condition: $|\sigma|$ is bounded above on every compact
interval $[-R, R] \subseteq \mathbb{R}$. -/
def IsLocallyBoundedReal (σ : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, BddAbove (|σ| '' Set.Icc (-R) R)

/-- Unfolding characterization of `IsLocallyBoundedReal`. -/
theorem isLocallyBoundedReal_iff {σ : ℝ → ℝ} :
    IsLocallyBoundedReal σ ↔ ∀ R : ℝ, BddAbove (|σ| '' Set.Icc (-R) R) := by rfl

/-- `IsLocallyBoundedReal σ` is equivalent to `σ` mapping every bounded subset of `ℝ` to a bounded
subset of `ℝ` (matching the hypothesis of Lemma 5.2 in `arXiv:2305.07996v2`). -/
theorem isLocallyBoundedReal_iff_forall_isBounded {σ : ℝ → ℝ} :
    IsLocallyBoundedReal σ ↔
      ∀ S : Set ℝ, Bornology.IsBounded S → Bornology.IsBounded (σ '' S) := by
  constructor
  · intro h S hS
    obtain ⟨R, hR⟩ := hS.subset_closedBall 0
    obtain ⟨M, hM⟩ := h (max R 0)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max M 0)).subset ?_
    rintro _ ⟨x, hxS, rfl⟩
    have hxball : x ∈ Metric.closedBall (0 : ℝ) R := hR hxS
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxball
    have hxIcc : x ∈ Set.Icc (-(max R 0)) (max R 0) :=
      abs_le.mp (hxball.trans (le_max_left R 0))
    have hσx : |σ x| ≤ M := hM ⟨x, hxIcc, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hσx.trans (le_max_left M 0)
  · intro h R
    obtain ⟨M, hM⟩ := (h (Set.Icc (-R) R) isCompact_Icc.isBounded).subset_closedBall 0
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hxIcc, rfl⟩
    have hσx : σ x ∈ Metric.closedBall (0 : ℝ) M := hM ⟨x, hxIcc, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hσx
    exact hσx

/-- Every continuous scalar activation $\sigma : \mathbb{R} \to \mathbb{R}$ is bounded on bounded
subsets of $\mathbb{R}$. -/
theorem Continuous.isLocallyBoundedReal {σ : ℝ → ℝ} (hσ : Continuous σ) :
    IsLocallyBoundedReal σ := fun _ ↦
  (isCompact_Icc.image (continuous_abs.comp hσ)).bddAbove

/-- Hidden-layer neural network $\mathcal{N}_k^P : \mathbb{R}^{m_0} \to \mathbb{R}^{m_k}$
generated by the SAL model, with $\mathcal{N}_0^P(\mathbf{x}) := \mathbf{x}$ and
$\mathcal{N}_{k+1}^P(\mathbf{x}) := \sigma(\mathbf{W}_{k+1}^* \mathcal{N}_k^P(\mathbf{x}) +
\mathbf{b}_{k+1}^*)$. -/
noncomputable def salHidden {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    (k : ℕ) → Euclid (m 0) → Euclid (m k)
  | 0 => id
  | k + 1 => fun x ↦ vecAct σ (affineMap (W k) (b k) (salHidden σ W b k x))

/-- Base case $k = 0$: $\mathcal{N}_0^P(\mathbf{x}) = \mathbf{x}$. -/
@[simp, grind =]
theorem salHidden_zero {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (x : Euclid (m 0)) :
    salHidden σ W b 0 x = x := by rfl

/-- Inductive step: $\mathcal{N}_{k+1}^P(\mathbf{x}) =
\sigma(\mathbf{W}_{k+1}^* \mathcal{N}_k^P(\mathbf{x}) + \mathbf{b}_{k+1}^*)$. -/
@[simp, grind =]
theorem salHidden_succ {m : ℕ → ℕ} (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (x : Euclid (m 0)) :
    salHidden σ W b (k + 1) x =
      vecAct σ (affineMap (W k) (b k) (salHidden σ W b k x)) := by rfl

/-- Borel measurability of $\mathcal{N}_k^P$ when $\sigma$ is Borel measurable. -/
theorem measurable_salHidden {m : ℕ → ℕ} {σ : ℝ → ℝ} (hσ : Measurable σ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    Measurable (salHidden σ W b k) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih =>
    exact (measurable_vecAct hσ _).comp ((measurable_affineMap _ _).comp ih)

/-- Continuity of $\mathcal{N}_k^P$ when $\sigma$ is continuous. -/
theorem continuous_salHidden {m : ℕ → ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    Continuous (salHidden σ W b k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    exact (continuous_vecAct hσ _).comp ((continuous_affineMap _ _).comp ih)

/-- Uniform norm bound on $\mathcal{N}_k^P$ over a bounded domain $\mathbb{D}$ when $\sigma$ is
bounded on compact intervals. -/
theorem exists_bound_salHidden_on {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_bdd : Bornology.IsBounded 𝔻) {σ : ℝ → ℝ} (hσ_bdd : IsLocallyBoundedReal σ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ 𝔻, ‖salHidden σ W b k x‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨R, hR⟩ := h𝔻_bdd.subset_closedBall 0
    refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
    have hx' := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact hx'.trans (le_max_left R 0)
  | succ k ih =>
    obtain ⟨Ck, _, hCk⟩ := ih
    let R : ℝ := (∑ i : Fin (m (k + 1)), ∑ j : Fin (m k), |W k i j|) * Ck + ‖b k‖
    obtain ⟨M₀, hM₀⟩ := hσ_bdd R
    let M : ℝ := max M₀ 0
    have hM0 : 0 ≤ M := le_max_right M₀ 0
    refine ⟨Real.sqrt (m (k + 1)) * M, by positivity, fun x hx ↦ ?_⟩
    rw [salHidden_succ]
    refine norm_vecAct_le_of_coord_bound hM0 fun i ↦ ?_
    have haff : ‖affineMap (W k) (b k) (salHidden σ W b k x)‖ ≤ R := by
      refine (norm_affineMap_le (W k) (b k) (salHidden σ W b k x)).trans ?_
      refine add_le_add_left ?_ _
      exact mul_le_mul_of_nonneg_left (hCk x hx)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hcoord : |(affineMap (W k) (b k) (salHidden σ W b k x)).ofLp i| ≤ R := by
      refine le_trans ?_ haff
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (affineMap (W k) (b k) (salHidden σ W b k x)) i
    exact (hM₀ ⟨_, abs_le.mp hcoord, rfl⟩).trans (le_max_left M₀ 0)

/-- Square-integrability $\mathcal{N}_k^P \in L_2(\mathbb{D}, \mathbb{R}^{m_k})$ on a bounded
measurable domain $\mathbb{D}$ for a measurable locally bounded activation $\sigma$. -/
theorem memLp_salHidden {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    MemLp (salHidden σ W b k) 2 (volume.restrict 𝔻) := by
  obtain ⟨C, _, hC⟩ := exists_bound_salHidden_on h𝔻_bdd hσ_bdd W b k
  exact memLp_domainL2_of_bounded_measurable h𝔻_meas h𝔻_bdd
    (measurable_salHidden hσ_meas W b k) hC

/-- Candidate pooled affine atom $\mathbf{x} \mapsto \mathcal{P}_{\mu_{k+1}}(\mathbf{M}
\mathcal{N}_k^P(\mathbf{x}) + \mathbf{v})$ at grade $k + 1$. -/
noncomputable def salAtom {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1)))
    (x : Euclid (m 0)) : Euclid t :=
  avgPoolTo t (m (k + 1)) (affineMap M v (salHidden σ W b k x))

/-- Definitional equation for `salAtom`. -/
theorem salAtom_def {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1)))
    (x : Euclid (m 0)) :
    salAtom t σ W b k M v x =
      avgPoolTo t (m (k + 1)) (affineMap M v (salHidden σ W b k x)) := by rfl

private theorem salHidden_congr_params {m : ℕ → ℕ} (σ : ℝ → ℝ)
    {W₁ W₂ : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b₁ b₂ : ∀ k : ℕ, Euclid (m (k + 1))} (k : ℕ)
    (hW : ∀ j < k, W₁ j = W₂ j) (hb : ∀ j < k, b₁ j = b₂ j) :
    salHidden σ W₁ b₁ k = salHidden σ W₂ b₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [salHidden_succ,
      ih (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)),
      hW k (Nat.lt_succ_self k), hb k (Nat.lt_succ_self k)]

/-- Pointwise grade-$k$ approximation $\mathbf{f}_k^P$, with $\mathbf{f}_0^P := \mathbf{0}$ and
$\mathbf{f}_{k+1}^P(\mathbf{x}) := \mathcal{P}_{\mu_{k+1}}(\mathbf{W}_{k+1}^*
\mathcal{N}_k^P(\mathbf{x}) + \mathbf{b}_{k+1}^*)$. -/
noncomputable def salGradeFnPt {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    (k : ℕ) → Euclid (m 0) → Euclid t
  | 0 => 0
  | k + 1 => salAtom t σ W b k (W k) (b k)

/-- Base case $k = 0$ of `salGradeFnPt`. -/
@[simp, grind =]
theorem salGradeFnPt_zero {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    salGradeFnPt t σ W b 0 = 0 := by rfl

/-- Recursive step of `salGradeFnPt`. -/
@[simp, grind =]
theorem salGradeFnPt_succ {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salGradeFnPt t σ W b (k + 1) = salAtom t σ W b k (W k) (b k) := by rfl

/-- Pointwise $k$-grade SAL superposition $\overline{\mathbf{f}}_k^P :=
\sum_{j=1}^k \mathbf{f}_j^P$. -/
noncomputable def salSuperpositionPt {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (x : Euclid (m 0)) : Euclid t :=
  ∑ j ∈ Finset.range k, salGradeFnPt t σ W b (j + 1) x

/-- Definitional equation for `salSuperpositionPt`. -/
theorem salSuperpositionPt_def {m : ℕ → ℕ} (t : ℕ) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (x : Euclid (m 0)) :
    salSuperpositionPt t σ W b k x =
      ∑ j ∈ Finset.range k, salGradeFnPt t σ W b (j + 1) x := by rfl

/-- Pointwise optimal error $\mathbf{e}_k^{P*}(\mathbf{x}) :=
\mathbf{f}(\mathbf{x}) - \overline{\mathbf{f}}_k^P(\mathbf{x})$, with
$\mathbf{e}_0^{P*} = \mathbf{f}$. -/
noncomputable def salOptErrorPt {m : ℕ → ℕ} {t : ℕ} (f : Euclid (m 0) → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (x : Euclid (m 0)) : Euclid t :=
  f x - salSuperpositionPt t σ W b k x

/-- Definitional equation for `salOptErrorPt`. -/
theorem salOptErrorPt_def {m : ℕ → ℕ} {t : ℕ} (f : Euclid (m 0) → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (x : Euclid (m 0)) :
    salOptErrorPt f σ W b k x = f x - salSuperpositionPt t σ W b k x := by rfl

/-- Pointwise grade-$(k + 1)$ candidate error function $\mathbf{e}_{k+1}^P(\mathbf{M}, \mathbf{v};
\mathbf{x}) := \mathbf{e}_k^{P*}(\mathbf{x}) - \mathcal{P}_{\mu_{k+1}}(\mathbf{M}
\mathcal{N}_k^P(\mathbf{x}) + \mathbf{v})$. -/
noncomputable def salPoolErrorPt {m : ℕ → ℕ} {t : ℕ} (f : Euclid (m 0) → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1)))
    (x : Euclid (m 0)) : Euclid t :=
  salOptErrorPt f σ W b k x - salAtom t σ W b k M v x

/-- Definitional equation for `salPoolErrorPt`. -/
theorem salPoolErrorPt_def {m : ℕ → ℕ} {t : ℕ} (f : Euclid (m 0) → Euclid t) (σ : ℝ → ℝ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1)))
    (x : Euclid (m 0)) :
    salPoolErrorPt f σ W b k M v x = salOptErrorPt f σ W b k x - salAtom t σ W b k M v x := by rfl

section SalLp

variable {m : ℕ → ℕ} {𝔻 : Set (Euclid (m 0))}
  (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
  {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
include h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd

/-- Square-integrability of `salAtom` on a bounded measurable domain $\mathbb{D}$. -/
theorem memLp_salAtom (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))) :
    MemLp (salAtom t σ W b k M v) 2 (volume.restrict 𝔻) := by
  obtain ⟨Ck, _, hCk⟩ := exists_bound_salHidden_on h𝔻_bdd hσ_bdd W b k
  have hmeas : Measurable (salAtom t σ W b k M v) :=
    (avgPoolTo t (m (k + 1))).continuous.measurable.comp
      ((measurable_affineMap M v).comp (measurable_salHidden hσ_meas W b k))
  let C : ℝ := ‖avgPoolTo t (m (k + 1))‖ *
    ((∑ i : Fin (m (k + 1)), ∑ j : Fin (m k), |M i j|) * Ck + ‖v‖)
  refine memLp_domainL2_of_bounded_measurable h𝔻_meas h𝔻_bdd hmeas (C := C) fun x hx ↦ ?_
  rw [salAtom_def]
  refine ((avgPoolTo t (m (k + 1))).le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_affineMap_le M v (salHidden σ W b k x)).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left (hCk x hx)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Element of $L_2(\mathbb{D}, \mathbb{R}^t)$ corresponding to `salAtom`. -/
noncomputable def salAtomLp (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))) :
    DomainL2 (m 0) t 𝔻 :=
  (memLp_salAtom h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v).toLp _

/-- Almost-everywhere pointwise representative of `salAtomLp`. -/
theorem coeFn_salAtomLp (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))) :
    ⇑(salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v) =ᵐ[volume.restrict 𝔻]
      salAtom t σ W b k M v :=
  MemLp.coeFn_toLp _

/-- Linear parameterization map $(\mathbf{M}, \mathbf{v}) \mapsto
\mathcal{P}_{\mu_{k+1}}(\mathbf{M}\mathcal{N}_k^P(\cdot) + \mathbf{v}) \in
L_2(\mathbb{D}, \mathbb{R}^t)$ at grade $k + 1$. -/
noncomputable def salFeatureMap (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    (Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ × Euclid (m (k + 1))) →ₗ[ℝ]
      DomainL2 (m 0) t 𝔻 where
  toFun p := salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p.1 p.2
  map_add' p q := by
    rw [Lp.ext_iff]
    simp only [Prod.fst_add, Prod.snd_add]
    filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (p.1 + q.1) (p.2 + q.2),
      Lp.coeFn_add (salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p.1 p.2)
        (salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k q.1 q.2),
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p.1 p.2,
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k q.1 q.2] with x hx hadd hp hq
    rw [hx, hadd, Pi.add_apply, hp, hq]
    simp only [salAtom_def, ← map_add]
    congr 1
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, affineMap_apply, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    rw [Lp.ext_iff]
    simp only [Prod.smul_fst, Prod.smul_snd]
    filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (c • p.1) (c • p.2),
      Lp.coeFn_smul c (salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p.1 p.2),
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p.1 p.2] with x hx hsmul hp
    rw [RingHom.id_apply, hx, hsmul, Pi.smul_apply, hp]
    simp only [salAtom_def, ← map_smul]
    congr 1
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, affineMap_apply,
      Matrix.smul_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluation of `salFeatureMap`. -/
@[simp, grind =]
theorem salFeatureMap_apply (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (p : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ × Euclid (m (k + 1))) :
    salFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p =
      salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p.1 p.2 := by rfl

/-- The SAL approximation subspace $\mathcal{A}_{k+1}^P := \mathrm{span}\{\mathcal{P}_{\mu_{k+1}}
[\mathbf{W}\mathcal{N}_k^P(\cdot) + \mathbf{b}] : \mathbf{W}, \mathbf{b}\} \subseteq
L_2(\mathbb{D}, \mathbb{R}^t)$. -/
noncomputable def salPoolSubspace (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) : Submodule ℝ (DomainL2 (m 0) t 𝔻) :=
  LinearMap.range (salFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k)

/-- Membership characterization for `salPoolSubspace`. -/
theorem mem_salPoolSubspace_iff (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (g : DomainL2 (m 0) t 𝔻) :
    g ∈ salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k ↔
      ∃ (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
        salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v = g := by
  rw [salPoolSubspace, LinearMap.mem_range]
  simp only [Prod.exists, salFeatureMap_apply]

/-- Every pooled affine atom belongs to `salPoolSubspace`. -/
theorem salAtomLp_mem_salPoolSubspace (t : ℕ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ)
    (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))) :
    salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v ∈
      salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k :=
  (mem_salPoolSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k _).mpr ⟨M, v, rfl⟩

/-- `salPoolSubspace` equals the linear span of all pooled affine atoms in
$L_2(\mathbb{D}, \mathbb{R}^t)$. -/
theorem salPoolSubspace_eq_span (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k =
      Submodule.span ℝ (Set.range fun
        p : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ × Euclid (m (k + 1)) ↦
        salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k p.1 p.2) := by
  rw [salPoolSubspace, LinearMap.range_eq_map, ← Submodule.span_univ, Submodule.map_span,
    Set.image_univ]
  rfl

/-- Every SAL approximation subspace $\mathcal{A}_{k+1}^P$ is finite-dimensional over
$\mathbb{R}$. -/
instance instFiniteDimensionalSalPoolSubspace (t : ℕ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    FiniteDimensional ℝ (salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k) := by
  rw [salPoolSubspace]
  infer_instance

/-- Every SAL approximation subspace $\mathcal{A}_{k+1}^P$ admits an orthogonal projection in
$L_2(\mathbb{D}, \mathbb{R}^t)$. -/
instance instHasOrthogonalProjectionSalPoolSubspace (t : ℕ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    (salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k).HasOrthogonalProjection := by
  have : CompleteSpace (salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k) :=
    (salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k).isClosed_of_finiteDimensional
      |>.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Orthogonal projection characterization of grade-$(k + 1)$ SAL minimizers: an element
$g \in \mathcal{A}_{k+1}^P$ equals the orthogonal projection of $\mathbf{r}$ onto
$\mathcal{A}_{k+1}^P$ if and only if $g$ minimizes $\|\mathbf{r} - \mathbf{w}\|^2$ over all atoms
$\mathbf{w} \in \mathcal{A}_{k+1}^P$. -/
theorem eq_starProjection_iff_forall_norm_sq_le (t : ℕ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (r g : DomainL2 (m 0) t 𝔻)
    (hg : g ∈ salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k) :
    (salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k).starProjection r = g ↔
      ∀ (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
        ‖r - g‖ ^ 2 ≤ ‖r - salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v‖ ^ 2 := by
  let K := salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k
  constructor
  · intro hproj M v
    rw [← hproj]
    let p : DomainL2 (m 0) t 𝔻 := K.starProjection r
    let w : DomainL2 (m 0) t 𝔻 := salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v
    have hp_mem : p ∈ K := (K.orthogonalProjectionOnto r).2
    have hw_mem : w ∈ K := salAtomLp_mem_salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v
    have hortho : inner ℝ (r - p) (p - w) = 0 :=
      K.starProjection_inner_eq_zero r (p - w) (K.sub_mem hp_mem hw_mem)
    have hsplit : r - w = (r - p) + (p - w) := (sub_add_sub_cancel r p w).symm
    change ‖r - p‖ ^ 2 ≤ ‖r - w‖ ^ 2
    rw [hsplit, norm_add_sq_real, hortho]
    nlinarith [norm_nonneg (p - w)]
  · intro hmin
    refine K.eq_starProjection_of_mem_of_inner_eq_zero hg fun w hw ↦ ?_
    obtain ⟨M, v, rfl⟩ := (mem_salPoolSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k w).mp hw
    obtain ⟨Mg, vg, hge⟩ := (mem_salPoolSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k g).mp hg
    by_cases hwn : ‖salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v‖ = 0
    · rw [norm_eq_zero.mp hwn, inner_zero_right]
    · set wLp := salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v
      have hwn_pos : 0 < ‖wLp‖ ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwn))
      let c : ℝ := inner ℝ (r - g) wLp / ‖wLp‖ ^ 2
      have hcomb : g + c • wLp =
          salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (Mg + c • M) (vg + c • v) := by
        rw [← hge]
        change salFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (Mg, vg) +
            c • salFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (M, v) =
          salFeatureMap h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (Mg + c • M, vg + c • v)
        rw [← map_smul, ← map_add]
        rfl
      have hstep : ‖r - g‖ ^ 2 ≤ ‖(r - g) - c • wLp‖ ^ 2 := by
        rw [← sub_add_eq_sub_sub, hcomb]
        exact hmin (Mg + c • M) (vg + c • v)
      have hnorm_rhs : ‖(r - g) - c • wLp‖ ^ 2 =
          ‖r - g‖ ^ 2 - 2 * inner ℝ (r - g) (c • wLp) + ‖c • wLp‖ ^ 2 :=
        norm_sub_sq_real (r - g) (c • wLp)
      rw [hnorm_rhs, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hstep
      have hcalc : c * inner ℝ (r - g) wLp = (inner ℝ (r - g) wLp) ^ 2 / ‖wLp‖ ^ 2 := by
        simp only [c]; ring
      have hcalc2 : c ^ 2 * ‖wLp‖ ^ 2 = (inner ℝ (r - g) wLp) ^ 2 / ‖wLp‖ ^ 2 := by
        simp only [c]; field_simp [hwn_pos.ne']
      have hsq_le : (inner ℝ (r - g) wLp) ^ 2 / ‖wLp‖ ^ 2 ≤ 0 := by linarith
      have hsq0 : (inner ℝ (r - g) wLp) ^ 2 ≤ 0 := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hsq_le hwn_pos.le
        rwa [div_mul_cancel₀ _ hwn_pos.ne'] at hmul
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))

/-- Unconditional existence of an $L_2$-optimal affine pair $(\mathbf{W}^*, \mathbf{b}^*)$
minimizing $\|\mathbf{r} - \mathcal{P}_{\mu_{k+1}}(\mathbf{W}\mathcal{N}_k^P + \mathbf{b})\|^2$
for any residual $\mathbf{r} \in L_2(\mathbb{D}, \mathbb{R}^t)$. -/
theorem exists_sal_step_minimizer (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) (r : DomainL2 (m 0) t 𝔻) :
    ∃ (Wstar : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (bstar : Euclid (m (k + 1))),
      ∀ (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
        ‖r - salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k Wstar bstar‖ ^ 2 ≤
          ‖r - salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v‖ ^ 2 := by
  let K := salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k
  let proj : DomainL2 (m 0) t 𝔻 := K.starProjection r
  have hp_mem : proj ∈ K := (K.orthogonalProjectionOnto r).2
  obtain ⟨Wstar, bstar, hwb⟩ :=
    (mem_salPoolSubspace_iff h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k proj).mp hp_mem
  refine ⟨Wstar, bstar, ?_⟩
  rw [hwb]
  exact (eq_starProjection_iff_forall_norm_sq_le h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k r proj
    hp_mem).mp rfl

/-- $L_2(\mathbb{D}, \mathbb{R}^t)$ grade-$k$ SAL approximation $\mathbf{f}_k^P$, with
$\mathbf{f}_0^P = 0$. -/
noncomputable def salGradeFnLp (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) : ℕ → DomainL2 (m 0) t 𝔻
  | 0 => 0
  | k + 1 => salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (W k) (b k)

/-- Base case $k = 0$ of `salGradeFnLp`. -/
@[simp, grind =]
theorem salGradeFnLp_zero (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b 0 = 0 := by rfl

/-- Recursive step of `salGradeFnLp`. -/
@[simp, grind =]
theorem salGradeFnLp_succ (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) =
      salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (W k) (b k) := by rfl

/-- Every grade-$(k+1)$ approximation $\mathbf{f}_{k+1}^P$ belongs to $\mathcal{A}_{k+1}^P$. -/
theorem salGradeFnLp_mem_salPoolSubspace (t : ℕ)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) ∈
      salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k :=
  salAtomLp_mem_salPoolSubspace h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k (W k) (b k)

/-- $L_2(\mathbb{D}, \mathbb{R}^t)$ $k$-grade superposition
$\overline{\mathbf{f}}_k^P := \sum_{j=1}^k \mathbf{f}_j^P$. -/
noncomputable def salSuperpositionLp (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) : DomainL2 (m 0) t 𝔻 :=
  ∑ j ∈ Finset.range k, salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)

/-- Definitional equation for `salSuperpositionLp`. -/
theorem salSuperpositionLp_def (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salSuperpositionLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k =
      ∑ j ∈ Finset.range k, salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1) := by rfl

/-- Base case $k = 0$ of `salSuperpositionLp`. -/
@[simp, grind =]
theorem salSuperpositionLp_zero (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    salSuperpositionLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b 0 = 0 := by
  simp [salSuperpositionLp]

/-- Recursive step of `salSuperpositionLp`. -/
@[simp, grind =]
theorem salSuperpositionLp_succ (t : ℕ) (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salSuperpositionLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) =
      salSuperpositionLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k +
        salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) := by
  simp [salSuperpositionLp, Finset.sum_range_succ]

/-- $L_2(\mathbb{D}, \mathbb{R}^t)$ optimal error $\mathbf{e}_k^{P*} :=
\mathbf{f} - \overline{\mathbf{f}}_k^P$. -/
noncomputable def salOptErrorLp {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) : DomainL2 (m 0) t 𝔻 :=
  f - salSuperpositionLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k

/-- Definitional equation for `salOptErrorLp`. -/
theorem salOptErrorLp_def {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k =
      f - salSuperpositionLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k := by rfl

/-- Base case $k = 0$ of `salOptErrorLp`. -/
@[simp, grind =]
theorem salOptErrorLp_zero {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b 0 = f := by
  simp [salOptErrorLp, salSuperpositionLp]

/-- Recursive step of `salOptErrorLp`. -/
@[simp, grind =]
theorem salOptErrorLp_succ {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1) =
      salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k -
        salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) := by
  simp [salOptErrorLp, salSuperpositionLp, Finset.sum_range_succ, sub_add_eq_sub_sub]

/-- Finite-grade SAL decomposition $\mathbf{f} = \sum_{j=1}^k \mathbf{f}_j^P + \mathbf{e}_k^{P*}$
in $L_2(\mathbb{D}, \mathbb{R}^t)$. -/
theorem sal_expansion_lp {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) (k : ℕ) :
    f = (∑ j ∈ Finset.range k, salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (j + 1)) +
      salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k := by
  rw [salOptErrorLp, salSuperpositionLp, add_sub_cancel]

/-- Predicate characterizing parameter sequences $(\mathbf{W}_k^*, \mathbf{b}_k^*)_{k \ge 1}$
generated by the SAL model with average pooling: at each grade $k + 1$,
$(\mathbf{W}_{k+1}^*, \mathbf{b}_{k+1}^*)$ minimizes
$\|\mathbf{e}_k^{P*} - \mathcal{P}_{\mu_{k+1}}(\mathbf{W}\mathcal{N}_k^P + \mathbf{b})\|^2$. -/
def IsSALSequence {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
    ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k -
        salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)‖ ^ 2 ≤
      ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k -
        salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v‖ ^ 2

/-- Unfolding characterization of `IsSALSequence`. -/
theorem isSALSequence_iff {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
    (b : ∀ k : ℕ, Euclid (m (k + 1))) :
    IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b ↔
      ∀ (k : ℕ) (M : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v : Euclid (m (k + 1))),
        ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k -
            salGradeFnLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1)‖ ^ 2 ≤
          ‖salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b k -
            salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b k M v‖ ^ 2 := by rfl

/-- Coherent prefix-preserving recursive construction of a canonical sequence of optimal SAL
parameters $(\mathbf{W}_k^*, \mathbf{b}_k^*)$ for any target
$\mathbf{f} \in L_2(\mathbb{D}, \mathbb{R}^t)$ via finite-dimensional Hilbert projection. -/
noncomputable def canonicalSALParamsAux {t : ℕ} (f : DomainL2 (m 0) t 𝔻) :
    (k : ℕ) →
      (∀ j : Fin k, Matrix (Fin (m (j.1 + 1))) (Fin (m j.1)) ℝ) ×
        (∀ j : Fin k, Euclid (m (j.1 + 1)))
  | 0 =>
    ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | k + 1 =>
    let prev := canonicalSALParamsAux f k
    let Wprev : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ :=
      fun j ↦ if hj : j < k then prev.1 ⟨j, hj⟩ else 0
    let bprev : ∀ j : ℕ, Euclid (m (j + 1)) :=
      fun j ↦ if hj : j < k then prev.2 ⟨j, hj⟩ else 0
    let r := salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f Wprev bprev k
    let hex := exists_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev k r
    let Wk := Classical.choose hex
    let bk := Classical.choose (Classical.choose_spec hex)
    ⟨Fin.snoc prev.1 Wk, Fin.snoc prev.2 bk⟩

/-- Canonical grade-$(k + 1)$ optimal SAL weight matrix $\mathbf{W}_{k+1}^*$. -/
noncomputable def canonicalSALWeights {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (k : ℕ) :
    Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ :=
  (canonicalSALParamsAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f (k + 1)).1 (Fin.last k)

/-- Canonical grade-$(k + 1)$ optimal SAL bias vector $\mathbf{b}_{k+1}^*$. -/
noncomputable def canonicalSALBiases {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (k : ℕ) :
    Euclid (m (k + 1)) :=
  (canonicalSALParamsAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f (k + 1)).2 (Fin.last k)

private theorem canonicalSALParamsAux_prefix {t : ℕ} (f : DomainL2 (m 0) t 𝔻) (n k : ℕ)
    (hk : k < n) :
    (canonicalSALParamsAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f n).1 ⟨k, hk⟩ =
      canonicalSALWeights h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k ∧
    (canonicalSALParamsAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f n).2 ⟨k, hk⟩ =
      canonicalSALBiases h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · obtain ⟨hW, hb⟩ := ih hlt
      constructor
      · rw [canonicalSALParamsAux.eq_2]
        dsimp only
        exact (Fin.snoc_castSucc _ _ ⟨k, hlt⟩).trans hW
      · rw [canonicalSALParamsAux.eq_2]
        dsimp only
        exact (Fin.snoc_castSucc _ _ ⟨k, hlt⟩).trans hb
    · exact ⟨rfl, rfl⟩

private theorem salOptErrorLp_congr_params {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    {W₁ W₂ : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ}
    {b₁ b₂ : ∀ k : ℕ, Euclid (m (k + 1))} (k : ℕ)
    (hW : ∀ j < k, W₁ j = W₂ j) (hb : ∀ j < k, b₁ j = b₂ j) :
    salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W₁ b₁ k =
      salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W₂ b₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [salOptErrorLp_succ, salOptErrorLp_succ,
      ih (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)),
      salGradeFnLp_succ, salGradeFnLp_succ]
    congr 1
    rw [Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W₁ b₁ k (W₁ k) (b₁ k),
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W₂ b₂ k (W₂ k) (b₂ k)] with x hx₁ hx₂
    rw [hx₁, hx₂, salAtom_def, salAtom_def,
      salHidden_congr_params σ k (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)),
      hW k (Nat.lt_succ_self k), hb k (Nat.lt_succ_self k)]

/-- Unconditional existence of an optimal SAL sequence (`IsSALSequence`) for every
$\mathbf{f} \in L_2(\mathbb{D}, \mathbb{R}^t)$ on a bounded measurable domain $\mathbb{D}$
with measurable locally bounded activation $\sigma$. -/
theorem canonicalSALParams_isSALSequence {t : ℕ} (f : DomainL2 (m 0) t 𝔻) :
    IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f
      (canonicalSALWeights h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f)
      (canonicalSALBiases h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f) := by
  intro k M v
  let prev := canonicalSALParamsAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k
  let Wprev : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ :=
    fun j ↦ if hj : j < k then prev.1 ⟨j, hj⟩ else 0
  let bprev : ∀ j : ℕ, Euclid (m (j + 1)) :=
    fun j ↦ if hj : j < k then prev.2 ⟨j, hj⟩ else 0
  have hprefixW : ∀ j < k, Wprev j = canonicalSALWeights h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f j := by
    intro j hj
    simp only [Wprev, hj, ↓reduceDIte]
    exact (canonicalSALParamsAux_prefix h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k j hj).1
  have hprefixb : ∀ j < k, bprev j = canonicalSALBiases h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f j := by
    intro j hj
    simp only [bprev, hj, ↓reduceDIte]
    exact (canonicalSALParamsAux_prefix h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k j hj).2
  let hex := exists_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev k
    (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f Wprev bprev k)
  have hWk : canonicalSALWeights h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k = Classical.choose hex := by
    rw [canonicalSALWeights, canonicalSALParamsAux.eq_2]
    dsimp only
    exact Fin.snoc_last _ _
  have hbk : canonicalSALBiases h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k =
      Classical.choose (Classical.choose_spec hex) := by
    rw [canonicalSALBiases, canonicalSALParamsAux.eq_2]
    dsimp only
    exact Fin.snoc_last _ _
  have herr_eq : salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f
      (canonicalSALWeights h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f)
      (canonicalSALBiases h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f) k =
      salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f Wprev bprev k :=
    (salOptErrorLp_congr_params h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f k hprefixW hprefixb).symm
  have hatom_eq : ∀ (M' : Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ) (v' : Euclid (m (k + 1))),
      salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t
        (canonicalSALWeights h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f)
        (canonicalSALBiases h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f) k M' v' =
      salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev k M' v' := by
    intro M' v'
    rw [Lp.ext_iff]
    filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t
        (canonicalSALWeights h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f)
        (canonicalSALBiases h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f) k M' v',
      coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev k M' v'] with x hx₁ hx₂
    rw [hx₁, hx₂, salAtom_def, salAtom_def, salHidden_congr_params σ k hprefixW hprefixb]
  rw [salGradeFnLp_succ, herr_eq, hatom_eq, hatom_eq, hWk, hbk]
  exact Classical.choose_spec (Classical.choose_spec hex) M v

private noncomputable def salExtendAux {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W₀ : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) (b₀ : Euclid (m 1)) :
    (k : ℕ) →
      (∀ j : Fin (k + 1), Matrix (Fin (m (j.1 + 1))) (Fin (m j.1)) ℝ) ×
        (∀ j : Fin (k + 1), Euclid (m (j.1 + 1)))
  | 0 =>
    ⟨Fin.snoc (fun j ↦ Fin.elim0 j) W₀, Fin.snoc (fun j ↦ Fin.elim0 j) b₀⟩
  | k + 1 =>
    let prev := salExtendAux f W₀ b₀ k
    let Wprev : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ :=
      fun j ↦ if hj : j < k + 1 then prev.1 ⟨j, hj⟩ else 0
    let bprev : ∀ j : ℕ, Euclid (m (j + 1)) :=
      fun j ↦ if hj : j < k + 1 then prev.2 ⟨j, hj⟩ else 0
    let r := salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f Wprev bprev (k + 1)
    let hex := exists_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev (k + 1) r
    ⟨Fin.snoc prev.1 (Classical.choose hex),
     Fin.snoc prev.2 (Classical.choose (Classical.choose_spec hex))⟩

/-- Moreover, if $(\mathbf{W}_1^*, \mathbf{b}_1^*)$ is any given optimal Grade-1 parameter pair
for $\mathbf{f}$, it extends coherently to an infinite optimal SAL sequence (`IsSALSequence`)
agreeing with $(\mathbf{W}_1^*, \mathbf{b}_1^*)$ at Grade 1. -/
theorem exists_salSequence_extending_grade1 {t : ℕ} (f : DomainL2 (m 0) t 𝔻)
    (W₀ : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) (b₀ : Euclid (m 1))
    (hmin0 : ∀ (M : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) (v : Euclid (m 1)),
      ‖f - salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t
          (fun k ↦ if h : k = 0 then h ▸ W₀ else 0)
          (fun k ↦ if h : k = 0 then h ▸ b₀ else 0) 0 W₀ b₀‖ ^ 2 ≤
        ‖f - salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t
          (fun k ↦ if h : k = 0 then h ▸ W₀ else 0)
          (fun k ↦ if h : k = 0 then h ▸ b₀ else 0) 0 M v‖ ^ 2) :
    ∃ (W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ)
      (b : ∀ k : ℕ, Euclid (m (k + 1))),
      W 0 = W₀ ∧ b 0 = b₀ ∧ IsSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b := by
  let Winit : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ :=
    fun k ↦ if h : k = 0 then h ▸ W₀ else 0
  let binit : ∀ k : ℕ, Euclid (m (k + 1)) :=
    fun k ↦ if h : k = 0 then h ▸ b₀ else 0
  let W : ∀ k : ℕ, Matrix (Fin (m (k + 1))) (Fin (m k)) ℝ :=
    fun k ↦ (salExtendAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W₀ b₀ k).1 (Fin.last k)
  let b : ∀ k : ℕ, Euclid (m (k + 1)) :=
    fun k ↦ (salExtendAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W₀ b₀ k).2 (Fin.last k)
  have hpref : ∀ (n k : ℕ) (hk : k < n + 1),
      (salExtendAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W₀ b₀ n).1 ⟨k, hk⟩ = W k ∧
      (salExtendAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W₀ b₀ n).2 ⟨k, hk⟩ = b k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · obtain ⟨hW, hb⟩ := ih k hlt
        constructor
        · rw [salExtendAux.eq_2]
          dsimp only
          exact (Fin.snoc_castSucc _ _ ⟨k, hlt⟩).trans hW
        · rw [salExtendAux.eq_2]
          dsimp only
          exact (Fin.snoc_castSucc _ _ ⟨k, hlt⟩).trans hb
      · exact ⟨rfl, rfl⟩
  have hW0 : W 0 = W₀ := by
    dsimp only [W]; rw [salExtendAux.eq_1]; dsimp only; exact Fin.snoc_last _ _
  have hb0 : b 0 = b₀ := by
    dsimp only [b]; rw [salExtendAux.eq_1]; dsimp only; exact Fin.snoc_last _ _
  refine ⟨W, b, hW0, hb0, fun k M v ↦ ?_⟩
  cases k with
  | zero =>
    have hatom0 : ∀ (M' : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) (v' : Euclid (m 1)),
        salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b 0 M' v' =
          salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Winit binit 0 M' v' := by
      intro M' v'
      rw [Lp.ext_iff]
      filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b 0 M' v',
        coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Winit binit 0 M' v'] with x hx1 hx2
      rw [hx1, hx2, salAtom_def, salAtom_def, salHidden_zero, salHidden_zero]
    rw [salOptErrorLp_zero, salGradeFnLp_succ, hatom0, hatom0, hW0, hb0]
    exact hmin0 M v
  | succ k =>
    let prev := salExtendAux h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W₀ b₀ k
    let Wprev : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ :=
      fun j ↦ if hj : j < k + 1 then prev.1 ⟨j, hj⟩ else 0
    let bprev : ∀ j : ℕ, Euclid (m (j + 1)) :=
      fun j ↦ if hj : j < k + 1 then prev.2 ⟨j, hj⟩ else 0
    have hpW : ∀ j < k + 1, Wprev j = W j := fun j hj ↦ by
      simp only [Wprev, hj, ↓reduceDIte]; exact (hpref k j hj).1
    have hpb : ∀ j < k + 1, bprev j = b j := fun j hj ↦ by
      simp only [bprev, hj, ↓reduceDIte]; exact (hpref k j hj).2
    let hex := exists_sal_step_minimizer h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev (k + 1)
      (salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f Wprev bprev (k + 1))
    have hWk : W (k + 1) = Classical.choose hex := by
      dsimp only [W]; rw [salExtendAux.eq_2]; dsimp only; exact Fin.snoc_last _ _
    have hbk : b (k + 1) = Classical.choose (Classical.choose_spec hex) := by
      dsimp only [b]; rw [salExtendAux.eq_2]; dsimp only; exact Fin.snoc_last _ _
    have herr : salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b (k + 1) =
        salOptErrorLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f Wprev bprev (k + 1) :=
      (salOptErrorLp_congr_params h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f (k + 1) hpW hpb).symm
    have hatom : ∀ (M' : Matrix (Fin (m (k + 2))) (Fin (m (k + 1))) ℝ) (v' : Euclid (m (k + 2))),
        salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) M' v' =
          salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev (k + 1) M' v' := by
      intro M' v'
      rw [Lp.ext_iff]
      filter_upwards [coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t W b (k + 1) M' v',
        coeFn_salAtomLp h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd t Wprev bprev (k + 1) M' v'] with x hx1 hx2
      rw [hx1, hx2, salAtom_def, salAtom_def, salHidden_congr_params σ (k + 1) hpW hpb]
    rw [salGradeFnLp_succ, herr, hatom, hatom, hWk, hbk]
    exact Classical.choose_spec (Classical.choose_spec hex) M v

end SalLp

/-! ### Square-Matrix SAL -/

/-- Square-matrix SAL sequence (Section 3), where all post-input widths equal $t$
($m_0 = s$ and $m_k = t$ for all $k \ge 1$) and no pooling operator is applied ($\mu_k = 0$). -/
def IsSquareSALSequence {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    (f : DomainL2 s t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) : Prop :=
  IsSALSequence (m := fun k ↦ if k = 0 then s else t) h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b

/-- Equivalence of square-matrix SAL and SAL with average pooling when $m_k = t$ ($\mu_k = 0$)
for all $k \ge 1$. -/
theorem isSquareSALSequence_iff_isSALSequence {s t : ℕ} {𝔻 : Set (Euclid s)}
    (h𝔻_meas : MeasurableSet 𝔻) (h𝔻_bdd : Bornology.IsBounded 𝔻)
    {σ : ℝ → ℝ} (hσ_meas : Measurable σ) (hσ_bdd : IsLocallyBoundedReal σ)
    (f : DomainL2 s t 𝔻)
    (W : ∀ k : ℕ, Matrix (Fin t) (Fin (if k = 0 then s else t)) ℝ)
    (b : ∀ _k : ℕ, Euclid t) :
    IsSquareSALSequence h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b ↔
      IsSALSequence (m := fun k ↦ if k = 0 then s else t)
        h𝔻_meas h𝔻_bdd hσ_meas hσ_bdd f W b := by rfl

end Papers.arxiv_2305_07996
