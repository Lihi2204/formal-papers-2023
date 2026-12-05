module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15706.ApproxStationarity
public import Papers.arxiv_2312_15706.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exact Penalty Algorithm and Exactness Theorems for $\ell_0$-Sparse Optimization

Formalization of the algorithm formulation, finite termination, and exactness theory in
Section 6 of Christian Kanzow and Felix Weiß, *An Exact Penalty Approach
for General $\ell_0$-Sparse Optimization Problems* (`arXiv:2312.15706`,
`main_penalty.tex`):

1. **Penalized NLP KKT calculus (`penalizedNLP`)**: Fréchet and gradient stationarity
   decompositions (`fderiv_penalizedNLP_stationarity_apply`, `isKKTPoint_penalizedNLP_iff`),
   plus Lagrangian second-derivative formula (`penalizedNLP_lagrangianSecondDeriv_dx_zero`).
2. **Algorithm 6.1**: `IsPenaltyAlgStep`, multiplier-free
   projection-step variant `IsPenaltyAlgStepProj`, and exact reduction
   `IsPenaltyAlgStepProj.exists_isPenaltyAlgStep`, plus `IsPenaltyAlgSequence`.
3. **Finite termination & exactness**:
   - `\label{thm:AccPointSstat}`: `isSPSStationaryWith_and_spRefNLP_isKKTPoint_of_algTerm`.
   - `\label{Thm:Stat-1}`: `exists_forall_ge_penalizedNLP_isKKTPoint_of_spCpNLP` and
     `exists_forall_ge_penalizedNLP_isKKTPoint_of_spCpScalarNLP`.
   - `\label{Ex:Exact-Counter}` (and Erratum 2): `exactCounterProgram`,
     `isLocalMinOn_spo_exactCounterProgram_zero`, `isSPSStationary_exactCounterProgram_zero`,
     `isKKTPoint_exactCounterProgram_penalizedNLP_iff`,
     `mem_spoCpFeasible_exactCounterPoint_iff`,
     `isKKTPoint_spCpNLP_exactCounterPoint_at_boundary`, `tendsto_exactCounterPoint`.

## Main declarations & source correspondence

- `\label{Psq}`: `SparseProgram.fderiv_penalizedNLP_stationarity_apply`,
  `SparseProgram.isKKTPoint_penalizedNLP_iff`,
  `SparseProgram.penalizedNLP_lagrangianSecondDeriv_dx_zero`.
- `\label{PenaltyAlg}`: `IsPenaltyAlgStep`, `IsPenaltyAlgStepProj`,
  `IsPenaltyAlgStepProj.exists_isPenaltyAlgStep`, `IsPenaltyAlgSequence`,
  `IsPenaltyAlgSequence.tendsto_alpha`.
- `\label{thm:AccPointSstat}`: `isSPSStationaryWith_and_spRefNLP_isKKTPoint_of_algTerm`.
- `\label{Thm:Stat-1}`: `SparseProgram.exists_forall_ge_penalizedNLP_isKKTPoint_of_spCpNLP`,
  `SparseProgram.exists_forall_ge_penalizedNLP_isKKTPoint_of_spCpScalarNLP`.
- `\label{Ex:Exact-Counter}`: `exactCounterProgram`, `exactCounterPoint`,
  `isLocalMinOn_spo_exactCounterProgram_zero`, `isSPSStationary_exactCounterProgram_zero`,
  `isKKTPoint_exactCounterProgram_penalizedNLP_iff`,
  `mem_spoCpFeasible_exactCounterPoint_iff`,
  `isKKTPoint_spCpNLP_exactCounterPoint_at_boundary`, `tendsto_exactCounterPoint`.

## Formalization Notes

- `\label{Ex:Exact-Counter}` (L2271--2276): states that `(x, y) = (1/α)(√2 - 1/α, 1)` fails
  complementarity for all `α ≥ 1/√2`; at `α = 1/√2`, `(x, y) = (0, √2)` satisfies `x * y = 0`
  and is a KKT point of `(SPOcp)`, while strict `α > 1/√2` is required for `x * y ≠ 0`
  (`mem_spoCpFeasible_exactCounterPoint_iff`, `isKKTPoint_spCpNLP_exactCounterPoint_at_boundary`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

/-! ### 1. KKT Calculus and Second Derivatives for `penalizedNLP` -/

section PenalizedHelpers

variable {n : ℕ}

private lemma fderiv_comp_fst_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ φ z.1) (x, y) (dx, dy) = fderiv ℝ φ x dx := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact DFunLike.congr_fun
      ((hφ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ φ z.1) (x, y) := fun h ↦ hφ <| by
      have hc := h.comp (x := x) ((differentiableAt_id (𝕜 := ℝ) (E := E)).prodMk
        (differentiableAt_const (𝕜 := ℝ) y))
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hφ]; simp

private lemma fderiv_comp_snd_apply' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : F → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ ψ z.2) (x, y) (dx, dy) = fderiv ℝ ψ y dy := by
  by_cases hψ : DifferentiableAt ℝ ψ y
  · exact DFunLike.congr_fun
      ((hψ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ ψ z.2) (x, y) := fun h ↦ hψ <| by
      have hc := h.comp y ((differentiableAt_const (𝕜 := ℝ) x).prodMk
        (differentiableAt_id (𝕜 := ℝ) (E := F)))
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hψ]; simp

private lemma fderiv_apply_eq_inner_grad (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ x d = ⟪∇ φ x, d⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]

private lemma fderiv_neg_fun' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x : E) : fderiv ℝ (fun z ↦ -φ z) x = -fderiv ℝ φ x := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact hφ.hasFDerivAt.neg.fderiv
  · have hneg : ¬ DifferentiableAt ℝ (fun z ↦ -φ z) x := fun h ↦ hφ (by simpa using h.neg)
    rw [fderiv_zero_of_not_differentiableAt hneg, fderiv_zero_of_not_differentiableAt hφ, neg_zero]

private lemma fderiv_coord_proj' (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x = EuclideanSpace.proj (𝕜 := ℝ) k :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x)).fderiv

private lemma hasFDerivAt_inner_pair (x y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪w.1, w.2⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x).comp
          (ContinuousLinearMap.snd ℝ _ _)) (x, y) := by
  refine ((isBoundedBilinearMap_inner (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt (x, y)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
  simp only [IsBoundedBilinearMap.deriv_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm dx y, add_comm]

private lemma sum_single_inner_eq (w : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) :
    (∑ k : Fin n, c k * w k) =
      ⟪∑ k : Fin n, c k • EuclideanSpace.single k (1 : ℝ), w⟫_ℝ := by
  rw [sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp

private lemma sum_single_coord_apply (ν : Fin n → ℝ) (k : Fin n) :
    (∑ j : Fin n, ν j • EuclideanSpace.single j (1 : ℝ)) k = ν k := by
  simp [Pi.single_apply]

private lemma differentiableAt_penalizedNLP_obj {n m p : ℕ} (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} {α : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.obj x) (hpen : ∀ k, DifferentiableAt ℝ (pen k) (y k)) :
    DifferentiableAt ℝ (P.penalizedNLP pen α).obj (x, y) := by
  have hc : (P.penalizedNLP pen α).obj =
      fun z ↦ P.obj z.1 + penaltyFun pen z.2 + α * ⟪z.1, z.2⟫_ℝ := rfl
  rw [hc]
  have h1 := hf.comp (x, y) (ContinuousLinearMap.fst ℝ _ _).differentiableAt
  have h2 := (hasFDerivAt_penaltyFun fun k ↦ (hpen k).hasDerivAt).differentiableAt.comp
    (x, y) (ContinuousLinearMap.snd ℝ _ _).differentiableAt
  have h3 := ((hasFDerivAt_inner_pair x y).differentiableAt).const_mul α
  exact (h1.add h2).add h3

end PenalizedHelpers

namespace SparseProgram

section PenalizedCalculus

variable {n m p : ℕ}

/-- Coordinate decomposition of the KKT stationarity residual for `P.penalizedNLP pen α`. -/
theorem fderiv_penalizedNLP_stationarity_apply (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} (α : ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (μ : Fin p → ℝ) (lam : Fin m → ℝ) (νx νy : Fin n → ℝ)
    (hf : DifferentiableAt ℝ P.obj x) (hpen : ∀ k, DifferentiableAt ℝ (pen k) (y k))
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (P.penalizedNLP pen α).obj (x, y) -
      (∑ j, (-μ j) • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y)) -
      (∑ v, Sum.elim lam (Sum.elim νx νy) v •
        fderiv ℝ ((P.penalizedNLP pen α).ineqCon v) (x, y))) (dx, dy) =
      (∑ k : Fin n, ((∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
        (∑ j, μ j • ∇ (P.eqCon j) x) + α • y) k * dx k -
        νx k * dx k)) +
      (∑ k : Fin n, (deriv (pen k) (y k) + α * x k - νy k) * dy k) := by
  have hproj : ∀ (k : Fin n) (w : EuclideanSpace ℝ (Fin n)),
      (EuclideanSpace.proj (𝕜 := ℝ) k) w = w k := fun _ _ ↦ rfl
  have hobj : fderiv ℝ (P.penalizedNLP pen α).obj (x, y) (dx, dy) =
      ⟪∇ P.obj x, dx⟫_ℝ + (∑ k : Fin n, deriv (pen k) (y k) * dy k) +
        α * (⟪y, dx⟫_ℝ + ⟪x, dy⟫_ℝ) := by
    have h1 := hf.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
    have h2 := (hasFDerivAt_penaltyFun fun k ↦ (hpen k).hasDerivAt).comp (x, y)
      (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt
    have h3 := (hasFDerivAt_inner_pair x y).const_mul α
    have hc : (P.penalizedNLP pen α).obj =
        fun z ↦ P.obj z.1 + penaltyFun pen z.2 + α * ⟪z.1, z.2⟫_ℝ := rfl
    rw [hc]
    refine (DFunLike.congr_fun (((h1.fun_add h2).fun_add h3).fderiv) (dx, dy)).trans ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hproj,
      InnerProductSpace.toDual_apply_apply, fderiv_apply_eq_inner_grad]
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hobj, Fintype.sum_sum_type, add_apply, Sum.elim_inl, Sum.elim_inr]
  have heq : ∑ j : Fin p, -μ j * fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y) (dx, dy) =
      -∑ j : Fin p, μ j * ⟪∇ (P.eqCon j) x, dx⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (P.penalizedNLP pen α).eqCon j = fun z ↦ P.eqCon j z.1 := rfl
    rw [hc, fderiv_comp_fst_apply' (P.eqCon j), fderiv_apply_eq_inner_grad]; ring
  have hi1 : ∑ i : Fin m,
      lam i * fderiv ℝ ((P.penalizedNLP pen α).ineqCon (Sum.inl i)) (x, y) (dx, dy) =
      -∑ i : Fin m, lam i * ⟪∇ (P.ineqCon i) x, dx⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : (P.penalizedNLP pen α).ineqCon (Sum.inl i) = fun z ↦ -P.ineqCon i z.1 := rfl
    rw [hc, fderiv_comp_fst_apply' (fun z ↦ -P.ineqCon i z), fderiv_neg_fun',
      neg_apply, fderiv_apply_eq_inner_grad]; ring
  have hi2 : ∑ k : Fin n,
      νx k * fderiv ℝ ((P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inl k))) (x, y) (dx, dy) =
      ∑ k : Fin n, νx k * dx k :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hc : (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inl k)) = fun z ↦ z.1 k := rfl
      rw [hc, fderiv_comp_fst_apply' (fun z : EuclideanSpace ℝ (Fin n) ↦ z k),
        fderiv_coord_proj']; rfl
  have hi3 : ∑ k : Fin n,
      νy k * fderiv ℝ ((P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inr k))) (x, y) (dx, dy) =
      ∑ k : Fin n, νy k * dy k :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hc : (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inr k)) = fun z ↦ z.2 k := rfl
      rw [hc, fderiv_comp_snd_apply' (fun z : EuclideanSpace ℝ (Fin n) ↦ z k),
        fderiv_coord_proj']; rfl
  let r := ∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
    (∑ j, μ j • ∇ (P.eqCon j) x) + α • y
  have hr : ⟪r, dx⟫_ℝ = ⟪∇ P.obj x, dx⟫_ℝ + (∑ i, lam i * ⟪∇ (P.ineqCon i) x, dx⟫_ℝ) +
      (∑ j, μ j * ⟪∇ (P.eqCon j) x, dx⟫_ℝ) + α * ⟪y, dx⟫_ℝ := by
    simp only [r, inner_add_left, sum_inner, real_inner_smul_left]
  have hr_sum : ⟪r, dx⟫_ℝ = ∑ k : Fin n, r k * dx k := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hxy_sum : α * ⟪x, dy⟫_ℝ = ∑ k : Fin n, (α * x k) * dy k := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp; ring
  rw [heq, hi1, hi2, hi3, Finset.sum_sub_distrib]
  have hdx : (∑ k : Fin n, r k * dx k) =
      ⟪∇ P.obj x, dx⟫_ℝ + (∑ i, lam i * ⟪∇ (P.ineqCon i) x, dx⟫_ℝ) +
      (∑ j, μ j * ⟪∇ (P.eqCon j) x, dx⟫_ℝ) + α * ⟪y, dx⟫_ℝ := hr_sum.symm.trans hr
  have hdy : ∑ k : Fin n, (deriv (pen k) (y k) + α * x k - νy k) * dy k =
      (∑ k : Fin n, deriv (pen k) (y k) * dy k) + α * ⟪x, dy⟫_ℝ - ∑ k : Fin n, νy k * dy k := by
    rw [hxy_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdx, hdy]; ring

/-- Explicit KKT characterization for `P.penalizedNLP pen α` at `(x, y)` with multipliers
`(-μ, Sum.elim lam (Sum.elim νx νy))`. -/
theorem isKKTPoint_penalizedNLP_iff (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} (α : ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (μ : Fin p → ℝ) (lam : Fin m → ℝ) (νx νy : Fin n → ℝ)
    (hf : DifferentiableAt ℝ P.obj x) (hpen : ∀ k, DifferentiableAt ℝ (pen k) (y k)) :
    (P.penalizedNLP pen α).IsKKTPoint (x, y) (-μ) (Sum.elim lam (Sum.elim νx νy)) ↔
      P.IsFeasible x ∧ (∀ k, 0 ≤ y k) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ k, 0 ≤ νx k) ∧ (∀ k, 0 ≤ νy k) ∧
      (∀ i, lam i * P.ineqCon i x = 0) ∧ (∀ k, νx k * x k = 0) ∧ (∀ k, νy k * y k = 0) ∧
      (∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
        (∑ j, μ j • ∇ (P.eqCon j) x) + α • y -
        (∑ k, νx k • EuclideanSpace.single k (1 : ℝ)) = 0) ∧
      (∇ (penaltyFun pen) y + α • x -
        (∑ k, νy k • EuclideanSpace.single k (1 : ℝ)) = 0) := by
  let r := ∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
    (∑ j, μ j • ∇ (P.eqCon j) x) + α • y
  let q := ∇ (penaltyFun pen) y + α • x
  have hq_coord : ∀ k, q k = deriv (pen k) (y k) + α * x k := fun k ↦ by
    simp [q, gradient_penaltyFun_apply pen y hpen k]
  constructor
  · rintro ⟨hfeas, hdual, hcomp_in, hstat⟩
    rw [P.isFeasible_penalizedNLP_iff pen α] at hfeas
    refine ⟨hfeas.1, hfeas.2, fun i ↦ hdual (Sum.inl i),
      fun k ↦ hdual (Sum.inr (Sum.inl k)), fun k ↦ hdual (Sum.inr (Sum.inr k)),
      fun i ↦ by simpa using hcomp_in (Sum.inl i),
      fun k ↦ by simpa using hcomp_in (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa using hcomp_in (Sum.inr (Sum.inr k)), ?_, ?_⟩
    · ext k
      have heval := congr_arg (fun L ↦ L ((EuclideanSpace.single k 1, 0) : _ × _)) hstat
      rw [show (∑ j, (-μ) j • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y)) =
          (∑ j, (-μ j) • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y)) from rfl,
        P.fderiv_penalizedNLP_stationarity_apply α μ lam νx νy hf hpen] at heval
      simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_apply] at heval
      have hs : (∑ j : Fin n, (r j * (EuclideanSpace.single k (1 : ℝ)) j -
          νx j * (EuclideanSpace.single k (1 : ℝ)) j)) = r k - νx k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hs] at heval
      simp only [PiLp.sub_apply, PiLp.zero_apply]
      change r k - (∑ j : Fin n, νx j • EuclideanSpace.single j (1 : ℝ)) k = 0
      rw [sum_single_coord_apply, heval]
    · ext k
      have heval := congr_arg (fun L ↦ L ((0, EuclideanSpace.single k 1) : _ × _)) hstat
      rw [show (∑ j, (-μ) j • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y)) =
          (∑ j, (-μ j) • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y)) from rfl,
        P.fderiv_penalizedNLP_stationarity_apply α μ lam νx νy hf hpen] at heval
      simp only [PiLp.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero, zero_add,
        zero_apply] at heval
      have hs : (∑ j : Fin n, (deriv (pen j) (y j) + α * x j - νy j) *
          (EuclideanSpace.single k (1 : ℝ)) j) = deriv (pen k) (y k) + α * x k - νy k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hs] at heval
      simp only [PiLp.sub_apply, PiLp.zero_apply]
      change q k - (∑ j : Fin n, νy j • EuclideanSpace.single j (1 : ℝ)) k = 0
      rw [hq_coord, sum_single_coord_apply, heval]
  · rintro ⟨hx, hy, hlam_nn, hνx_nn, hνy_nn, hcomp, hcx, hcy, hstat_x, hstat_y⟩
    refine ⟨(P.isFeasible_penalizedNLP_iff pen α _).2 ⟨hx, hy⟩, ?_, ?_, ?_⟩
    · rintro (i | (k | k))
      · exact hlam_nn i
      · exact hνx_nn k
      · exact hνy_nn k
    · rintro (i | (k | k))
      · simpa using hcomp i
      · simpa using hcx k
      · simpa using hcy k
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      rw [show (∑ j, (-μ) j • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y)) =
          (∑ j, (-μ j) • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) (x, y)) from rfl,
        P.fderiv_penalizedNLP_stationarity_apply α μ lam νx νy hf hpen]
      have h1 : (∑ k : Fin n, (r k * dx k - νx k * dx k)) = ⟪r - ∑ k, νx k •
          EuclideanSpace.single k (1 : ℝ), dx⟫_ℝ := by
        rw [inner_sub_left, PiLp.inner_apply, ← sum_single_inner_eq dx νx,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
      have h2 : (∑ k : Fin n, (deriv (pen k) (y k) + α * x k - νy k) * dy k) =
          ⟪q - ∑ k, νy k • EuclideanSpace.single k (1 : ℝ), dy⟫_ℝ := by
        rw [inner_sub_left, PiLp.inner_apply, ← sum_single_inner_eq dy νy,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hq_coord k]; simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [h1, h2, hstat_x, hstat_y, inner_zero_left, inner_zero_left, add_zero]; rfl

end PenalizedCalculus

/-- Second Fréchet derivative of the Lagrangian of `P.penalizedNLP pen α` along `(dx, 0)` equals
`P.spLagrangianSecondDeriv xStar lam μ dx dx`. -/
theorem penalizedNLP_lagrangianSecondDeriv_dx_zero {n m p : ℕ} (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} (α : ℝ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) (νx νy : Fin n → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar) (hpen2 : ∀ k, ContDiff ℝ 2 (pen k))
    (dx : EuclideanSpace ℝ (Fin n)) :
    (P.penalizedNLP pen α).lagrangianSecondDeriv (xStar, yStar) (-μ)
        (Sum.elim lam (Sum.elim νx νy)) (dx, 0) (dx, 0) =
      P.spLagrangianSecondDeriv xStar lam μ dx dx := by
  let E := EuclideanSpace ℝ (Fin n)
  let fstL := ContinuousLinearMap.fst ℝ E E
  let sndL := ContinuousLinearMap.snd ℝ E E
  have hnhds : ∀ᶠ z : E × E in 𝓝 (xStar, yStar), DifferentiableAt ℝ P.obj z.1 ∧
      (∀ i, DifferentiableAt ℝ (P.ineqCon i) z.1) ∧
      (∀ j, DifferentiableAt ℝ (P.eqCon j) z.1) := by
    have hc1 : ContinuousAt Prod.fst (xStar, yStar) := continuous_fst.continuousAt
    filter_upwards [hc1.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦
        h.differentiableAt (by norm_num)),
      Filter.eventually_all.2 fun i ↦ hc1.eventually (((hIneq i).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num)),
      Filter.eventually_all.2 fun j ↦ hc1.eventually (((hEq j).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num))] with z hzf hzi hze
    exact ⟨hzf, hzi, hze⟩
  have hpen_diff : ∀ (y : E) (k : Fin n), DifferentiableAt ℝ (pen k) (y k) :=
    fun y k ↦ (hpen2 k).differentiable (by decide) (y k)
  have hev : (fun z : E × E ↦
      fderiv ℝ (fun w ↦ (P.penalizedNLP pen α).lagrangian w (-μ)
        (Sum.elim lam (Sum.elim νx νy))) z)
      =ᶠ[𝓝 (xStar, yStar)] fun z : E × E ↦
        ((fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1).comp fstL +
          (fderiv ℝ (penaltyFun pen) z.2).comp sndL +
          α • ((InnerProductSpace.toDual ℝ E z.2).comp fstL +
            (InnerProductSpace.toDual ℝ E z.1).comp sndL)) -
        (∑ k : Fin n, νx k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL)) -
        (∑ k : Fin n, νy k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)) := by
    filter_upwards [hnhds] with z ⟨hzf, hzi, hze⟩
    have hobj_d : DifferentiableAt ℝ (P.penalizedNLP pen α).obj z :=
      differentiableAt_penalizedNLP_obj P hzf (hpen_diff z.2)
    have heq_d : ∀ j, DifferentiableAt ℝ ((P.penalizedNLP pen α).eqCon j) z :=
      fun j ↦ (hze j).comp z fstL.differentiableAt
    have hineq_d : ∀ v, DifferentiableAt ℝ ((P.penalizedNLP pen α).ineqCon v) z := by
      rintro (i | (k | k))
      · exact ((hzi i).neg).comp z fstL.differentiableAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z fstL.differentiableAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z sndL.differentiableAt
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    rw [(P.penalizedNLP pen α).fderiv_lagrangian _ _ hobj_d heq_d hineq_d,
      show (∑ j, (-μ) j • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) z) =
        (∑ j, (-μ j) • fderiv ℝ ((P.penalizedNLP pen α).eqCon j) z) from rfl,
      P.fderiv_penalizedNLP_stationarity_apply α μ lam νx νy hzf (hpen_diff z.2) u v]
    have hproj : ∀ (k : Fin n) (w : E), (EuclideanSpace.proj (𝕜 := ℝ) k) w = w k := fun _ _ ↦ rfl
    let r := ∇ P.obj z.1 + (∑ i, lam i • ∇ (P.ineqCon i) z.1) +
      (∑ j, μ j • ∇ (P.eqCon j) z.1)
    have hsp_fd : (fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1) (fstL (u, v)) =
        ∑ k : Fin n, r k * u k := by
      have hr : ⟪r, u⟫_ℝ = (fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1) u := by
        rw [P.fderiv_spLagrangian lam μ hzf hzi hze]
        simp only [r, inner_add_left, sum_inner, real_inner_smul_left, add_apply, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          fderiv_apply_eq_inner_grad]
      rw [show fstL (u, v) = u from rfl, ← hr, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    have hpen_fd : (fderiv ℝ (penaltyFun pen) z.2) (sndL (u, v)) =
        ∑ k : Fin n, deriv (pen k) (z.2 k) * v k := by
      rw [show sndL (u, v) = v from rfl,
        (hasFDerivAt_penaltyFun fun k ↦ (hpen_diff z.2 k).hasDerivAt).fderiv]
      simp [hproj]
    have hrhs : ((fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1).comp fstL +
          (fderiv ℝ (penaltyFun pen) z.2).comp sndL +
          α • ((InnerProductSpace.toDual ℝ E z.2).comp fstL +
            (InnerProductSpace.toDual ℝ E z.1).comp sndL) -
          ∑ k : Fin n, νx k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL) -
          ∑ k : Fin n, νy k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)) (u, v) =
        (∑ k : Fin n, r k * u k) + (∑ k : Fin n, deriv (pen k) (z.2 k) * v k) +
          α * (⟪z.2, u⟫_ℝ + ⟪z.1, v⟫_ℝ) -
          (∑ k : Fin n, νx k * u k) - (∑ k : Fin n, νy k * v k) := by
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, hsp_fd, hpen_fd]
      rfl
    rw [hrhs]
    have h1 : (∑ k : Fin n, ((r + α • z.2) k * u k - νx k * u k)) =
        (∑ k : Fin n, r k * u k) + α * ⟪z.2, u⟫_ℝ - ∑ k : Fin n, νx k * u k := by
      have hdot : α * ⟪z.2, u⟫_ℝ = ∑ k : Fin n, (α * z.2 k) * u k := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp; ring
      rw [hdot, Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : (∑ k : Fin n, (deriv (pen k) (z.2 k) + α * z.1 k - νy k) * v k) =
        (∑ k : Fin n, deriv (pen k) (z.2 k) * v k) + α * ⟪z.1, v⟫_ℝ -
          ∑ k : Fin n, νy k * v k := by
      have hdot : α * ⟪z.1, v⟫_ℝ = ∑ k : Fin n, (α * z.1 k) * v k := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp; ring
      rw [hdot, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    change (∑ k : Fin n, ((r + α • z.2) k * u k - νx k * u k)) +
      (∑ k : Fin n, (deriv (pen k) (z.2 k) + α * z.1 k - νy k) * v k) = _
    rw [h1, h2]; ring
  rw [Optimization.NonlinearProgram.lagrangianSecondDeriv_apply, hev.fderiv_eq]
  have hd_sp : HasFDerivAt (fun z : E × E ↦
      (fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1).comp fstL)
      (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip fstL).comp
        ((P.spLagrangianSecondDeriv xStar lam μ).comp fstL)) (xStar, yStar) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip fstL).hasFDerivAt.comp (xStar, yStar) <|
      ((((P.contDiffAt_spLagrangian lam μ hf hIneq hEq).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp (xStar, yStar)
          fstL.hasFDerivAt)
  let penHess : E →L[ℝ] StrongDual ℝ E :=
    ∑ k : Fin n, deriv (deriv (pen k)) (yStar k) •
      (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (EuclideanSpace.proj (𝕜 := ℝ) k)
  have hd_pen_f : HasFDerivAt (fderiv ℝ (penaltyFun pen)) penHess yStar := by
    have heq : fderiv ℝ (penaltyFun pen) =
        fun z ↦ ∑ k : Fin n, deriv (pen k) (z k) • EuclideanSpace.proj (𝕜 := ℝ) k :=
      funext fun z ↦ (hasFDerivAt_penaltyFun fun k ↦ (hpen_diff z k).hasDerivAt).fderiv
    rw [heq]; refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hd2 : HasDerivAt (deriv (pen k)) (deriv (deriv (pen k)) (yStar k)) (yStar k) :=
      ((((hpen2 k).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv').differentiable
        one_ne_zero (yStar k)).hasDerivAt
    refine ((hd2.comp_hasFDerivAt yStar
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).smul_const
        (EuclideanSpace.proj (𝕜 := ℝ) k)).congr_fderiv ?_
    ext v w; simp; ring
  have hd_pen : HasFDerivAt (fun z : E × E ↦ (fderiv ℝ (penaltyFun pen) z.2).comp sndL)
      (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip sndL).comp
        (penHess.comp sndL)) (xStar, yStar) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip sndL).hasFDerivAt.comp (xStar, yStar)
      (hd_pen_f.comp (xStar, yStar) sndL.hasFDerivAt)
  let toDualL : E →L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  have hd_cross : HasFDerivAt (fun z : E × E ↦
      α • ((InnerProductSpace.toDual ℝ E z.2).comp fstL +
        (InnerProductSpace.toDual ℝ E z.1).comp sndL))
      (α • (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip fstL).comp (toDualL.comp sndL) +
        ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip sndL).comp (toDualL.comp fstL)))
      (xStar, yStar) :=
    ((((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip fstL).hasFDerivAt.comp (xStar, yStar)
      (toDualL.hasFDerivAt.comp (xStar, yStar) sndL.hasFDerivAt)).add
      (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip sndL).hasFDerivAt.comp (xStar, yStar)
        (toDualL.hasFDerivAt.comp (xStar, yStar) fstL.hasFDerivAt))).const_smul α
  have hd_c1 : HasFDerivAt (fun _ : E × E ↦
      ∑ k : Fin n, νx k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL)) 0 (xStar, yStar) :=
    hasFDerivAt_const (𝕜 := ℝ)
      (∑ k : Fin n, νx k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL)) (xStar, yStar)
  have hd_c2 : HasFDerivAt (fun _ : E × E ↦
      ∑ k : Fin n, νy k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)) 0 (xStar, yStar) :=
    hasFDerivAt_const (𝕜 := ℝ)
      (∑ k : Fin n, νy k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)) (xStar, yStar)
  have hd_tot := ((((hd_sp.add hd_pen).add hd_cross).sub hd_c1).sub hd_c2).fderiv
  refine (DFunLike.congr_fun (DFunLike.congr_fun hd_tot (dx, 0)) (dx, 0)).trans ?_
  simp only [fstL, sndL, toDualL, add_apply, smul_apply, sub_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply,
    map_zero, add_zero, smul_zero]

/-! ### 2. Exact Penalty Algorithm and Finite Termination -/

section AlgorithmDefs

/-- Step-2 approximate KKT condition of `Algorithm~\ref{PenaltyAlg}` at penalty parameter `α`
and tolerance `ε` for iterate `(x, y)` and multipliers `(lam, μ, νx, νy)`. -/
def IsPenaltyAlgStep {n m p : ℕ} (P : SparseProgram n m p) (pen : Fin n → ℝ → ℝ)
    (α ε : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (νx νy : Fin n → ℝ) : Prop :=
  (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ k, 0 ≤ νx k) ∧ (∀ k, 0 ≤ νy k) ∧
  ‖∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) + (∑ j, μ j • ∇ (P.eqCon j) x) -
    (∑ k, νx k • EuclideanSpace.single k (1 : ℝ)) + α • y‖ ≤ ε ∧
  ‖∇ (penaltyFun pen) y - (∑ k, νy k • EuclideanSpace.single k (1 : ℝ)) + α • x‖ ≤ ε ∧
  (∀ i : Fin m, |min (-P.ineqCon i x) (lam i)| ≤ ε) ∧
  ‖WithLp.toLp 2 (fun j : Fin p ↦ P.eqCon j x)‖ ≤ ε ∧
  (∀ k : Fin n, min (x k) (νx k) ≤ ε) ∧
  (∀ k : Fin n, min (y k) (νy k) ≤ ε)

lemma isPenaltyAlgStep_def {n m p : ℕ} (P : SparseProgram n m p) (pen : Fin n → ℝ → ℝ)
    (α ε : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (νx νy : Fin n → ℝ) :
    IsPenaltyAlgStep P pen α ε x y lam μ νx νy =
      ((∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ k, 0 ≤ νx k) ∧ (∀ k, 0 ≤ νy k) ∧
        ‖∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) + (∑ j, μ j • ∇ (P.eqCon j) x) -
          (∑ k, νx k • EuclideanSpace.single k (1 : ℝ)) + α • y‖ ≤ ε ∧
        ‖∇ (penaltyFun pen) y - (∑ k, νy k • EuclideanSpace.single k (1 : ℝ)) + α • x‖ ≤ ε ∧
        (∀ i : Fin m, |min (-P.ineqCon i x) (lam i)| ≤ ε) ∧
        ‖WithLp.toLp 2 (fun j : Fin p ↦ P.eqCon j x)‖ ≤ ε ∧
        (∀ k : Fin n, min (x k) (νx k) ≤ ε) ∧
        (∀ k : Fin n, min (y k) (νy k) ≤ ε)) := rfl

@[simp, grind =] lemma isPenaltyAlgStep_iff {n m p : ℕ} (P : SparseProgram n m p)
    (pen : Fin n → ℝ → ℝ) (α ε : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (μ : Fin p → ℝ) (νx νy : Fin n → ℝ) :
    IsPenaltyAlgStep P pen α ε x y lam μ νx νy ↔
      (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ k, 0 ≤ νx k) ∧ (∀ k, 0 ≤ νy k) ∧
      ‖∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) + (∑ j, μ j • ∇ (P.eqCon j) x) -
        (∑ k, νx k • EuclideanSpace.single k (1 : ℝ)) + α • y‖ ≤ ε ∧
      ‖∇ (penaltyFun pen) y - (∑ k, νy k • EuclideanSpace.single k (1 : ℝ)) + α • x‖ ≤ ε ∧
      (∀ i : Fin m, |min (-P.ineqCon i x) (lam i)| ≤ ε) ∧
      ‖WithLp.toLp 2 (fun j : Fin p ↦ P.eqCon j x)‖ ≤ ε ∧
      (∀ k : Fin n, min (x k) (νx k) ≤ ε) ∧
      (∀ k : Fin n, min (y k) (νy k) ≤ ε) := Iff.rfl

/-- Multiplier-free projected-gradient step-2 variant from `\label{PenaltyAlg}` (L2158--2161),
replacing the explicit sign-constraint multipliers `(νx, νy)` by projections onto `[0, ∞)^n`. -/
def IsPenaltyAlgStepProj {n m p : ℕ} (P : SparseProgram n m p) (pen : Fin n → ℝ → ℝ)
    (α ε : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) : Prop :=
  (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧ (∀ i, 0 ≤ lam i) ∧
  ‖WithLp.toLp 2 (fun k ↦ max 0 (x k - (∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
    (∑ j, μ j • ∇ (P.eqCon j) x) + α • y) k)) - x‖ ≤ ε ∧
  ‖WithLp.toLp 2 (fun k ↦ max 0 (y k - (∇ (penaltyFun pen) y + α • x) k)) - y‖ ≤ ε ∧
  (∀ i : Fin m, |min (-P.ineqCon i x) (lam i)| ≤ ε) ∧
  ‖WithLp.toLp 2 (fun j : Fin p ↦ P.eqCon j x)‖ ≤ ε

lemma isPenaltyAlgStepProj_def {n m p : ℕ} (P : SparseProgram n m p) (pen : Fin n → ℝ → ℝ)
    (α ε : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    IsPenaltyAlgStepProj P pen α ε x y lam μ =
      ((∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧ (∀ i, 0 ≤ lam i) ∧
        ‖WithLp.toLp 2 (fun k ↦ max 0 (x k - (∇ P.obj x + (∑ i, lam i • ∇ (P.ineqCon i) x) +
          (∑ j, μ j • ∇ (P.eqCon j) x) + α • y) k)) - x‖ ≤ ε ∧
        ‖WithLp.toLp 2 (fun k ↦ max 0 (y k - (∇ (penaltyFun pen) y + α • x) k)) - y‖ ≤ ε ∧
        (∀ i : Fin m, |min (-P.ineqCon i x) (lam i)| ≤ ε) ∧
        ‖WithLp.toLp 2 (fun j : Fin p ↦ P.eqCon j x)‖ ≤ ε) := rfl

private lemma norm_sub_single_le_of_proj_le {n : ℕ} (x v : EuclideanSpace ℝ (Fin n))
    (hx : ∀ k, 0 ≤ x k) {ε : ℝ}
    (hproj : ‖WithLp.toLp 2 (fun k ↦ max 0 (x k - v k)) - x‖ ≤ ε) :
    ∃ ν : Fin n → ℝ, (∀ k, 0 ≤ ν k) ∧
      ‖v - ∑ k, ν k • EuclideanSpace.single k (1 : ℝ)‖ ≤ ε ∧
      ∀ k, min (x k) (ν k) ≤ ε := by
  classical
  let ν : Fin n → ℝ := fun k ↦ if x k - v k ≤ 0 then v k else 0
  have hcoord : ∀ k, |v k - ν k| ≤ |max (0 : ℝ) (x k - v k) - x k| := fun k ↦ by
    by_cases hle : x k - v k ≤ 0
    · simp only [ν, hle, ↓reduceIte, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [not_le] at hle
      simp only [ν, ite_eq_right (not_le.2 hle), sub_zero, max_eq_right hle.le]
      rw [show x k - v k - x k = -v k by ring, abs_neg]
  have hnorm : ‖v - ∑ k, ν k • EuclideanSpace.single k (1 : ℝ)‖ ≤
      ‖WithLp.toLp 2 (fun k ↦ max 0 (x k - v k)) - x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_single : (∑ j : Fin n, ν j • EuclideanSpace.single j (1 : ℝ)) k = ν k :=
      sum_single_coord_apply ν k
    simp only [Real.norm_eq_abs, PiLp.sub_apply, hk_single]
    exact sq_le_sq.2 (by simpa [abs_abs] using hcoord k)
  refine ⟨ν, fun k ↦ ?_, hnorm.trans hproj, fun k ↦ ?_⟩
  · dsimp only [ν]; split_ifs with hle
    · linarith [hx k]
    · exact le_rfl
  · by_cases hle : x k - v k ≤ 0
    · have hmin : min (x k) (ν k) ≤ x k := min_le_left _ _
      have hxk_le : x k ≤ ‖WithLp.toLp 2 (fun k ↦ max 0 (x k - v k)) - x‖ := by
        have hcomp := PiLp.norm_apply_le (WithLp.toLp 2 (fun k ↦ max 0 (x k - v k)) - x) k
        simpa [Real.norm_eq_abs, max_eq_left hle, abs_of_nonneg (hx k)] using hcomp
      exact hmin.trans (hxk_le.trans hproj)
    · simp only [ν, hle, ↓reduceIte, min_le_iff]; right
      exact le_trans (norm_nonneg _) hproj

/-- **Bridge from the multiplier-free projection test (`IsPenaltyAlgStepProj`) to
`IsPenaltyAlgStep`**: every projected-gradient iterate admits nonnegative sign multipliers
`(νx, νy)` satisfying all step-2 inequalities with the same tolerance `ε` (L2158--2162). -/
theorem IsPenaltyAlgStepProj.exists_isPenaltyAlgStep {n m p : ℕ} {P : SparseProgram n m p}
    {pen : Fin n → ℝ → ℝ} {α ε : ℝ} {x y : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    {μ : Fin p → ℝ} (h : IsPenaltyAlgStepProj P pen α ε x y lam μ) :
    ∃ νx νy : Fin n → ℝ, IsPenaltyAlgStep P pen α ε x y lam μ νx νy := by
  rcases h with ⟨hx, hy, hlam, hpx, hpy, hg, hh⟩
  obtain ⟨νx, hνx_nn, hνx_norm, hνx_min⟩ :=
    norm_sub_single_le_of_proj_le x _ hx hpx
  obtain ⟨νy, hνy_nn, hνy_norm, hνy_min⟩ :=
    norm_sub_single_le_of_proj_le y _ hy hpy
  refine ⟨νx, νy, hx, hy, hlam, hνx_nn, hνy_nn, ?_, ?_, hg, hh, hνx_min, hνy_min⟩
  · simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hνx_norm
  · simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hνy_norm

/-- Non-terminating sequence generated by `Algorithm~\ref{PenaltyAlg}`
with `εSeq k ≥ 0`, `εSeq k → 0`, `α₀ > 0`, `β > 1`, and `αSeq k = α₀ * β ^ k`. -/
def IsPenaltyAlgSequence {n m p : ℕ} (P : SparseProgram n m p) (pen : Fin n → ℝ → ℝ)
    (α₀ β : ℝ) (αSeq εSeq : ℕ → ℝ) (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n))
    (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ) (νxSeq νySeq : ℕ → Fin n → ℝ) : Prop :=
  0 < α₀ ∧ 1 < β ∧ (∀ k, αSeq k = α₀ * β ^ k) ∧
  (∀ k, 0 ≤ εSeq k) ∧ Tendsto εSeq atTop (𝓝 0) ∧
  ∀ k, IsPenaltyAlgStep P pen (αSeq k) (εSeq k) (xSeq k) (ySeq k)
    (lamSeq k) (μSeq k) (νxSeq k) (νySeq k)

lemma isPenaltyAlgSequence_def {n m p : ℕ} (P : SparseProgram n m p) (pen : Fin n → ℝ → ℝ)
    (α₀ β : ℝ) (αSeq εSeq : ℕ → ℝ) (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n))
    (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ) (νxSeq νySeq : ℕ → Fin n → ℝ) :
    IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq =
      (0 < α₀ ∧ 1 < β ∧ (∀ k, αSeq k = α₀ * β ^ k) ∧
        (∀ k, 0 ≤ εSeq k) ∧ Tendsto εSeq atTop (𝓝 0) ∧
        ∀ k, IsPenaltyAlgStep P pen (αSeq k) (εSeq k) (xSeq k) (ySeq k)
          (lamSeq k) (μSeq k) (νxSeq k) (νySeq k)) := rfl

/-- Penalty parameters `αSeq k = α₀ * β ^ k` with `α₀ > 0` and `β > 1` satisfy `0 < αSeq k`
and diverge to `+∞`. -/
theorem IsPenaltyAlgSequence.tendsto_alpha {n m p : ℕ} {P : SparseProgram n m p}
    {pen : Fin n → ℝ → ℝ} {α₀ β : ℝ} {αSeq εSeq : ℕ → ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ}
    {μSeq : ℕ → Fin p → ℝ} {νxSeq νySeq : ℕ → Fin n → ℝ}
    (h : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq) :
    (∀ k, 0 < αSeq k) ∧ Tendsto αSeq atTop atTop := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [h.2.2.1 k]; exact mul_pos h.1 (pow_pos (by linarith [h.2.1]) k)
  · rw [show αSeq = fun k ↦ α₀ * β ^ k from funext h.2.2.1]
    exact (tendsto_pow_atTop_atTop_of_one_lt h.2.1).const_mul_atTop h.1

/-- **Finite termination at `δ = 0`**: if `Algorithm~\ref{PenaltyAlg}`
terminates in finitely many steps with `δ = 0` (`ε = 0` and `∑ x*_i y*_i ≤ 0`), then `x*` is
S-stationary (`P.IsSPSStationaryWith x* lam μ`), `y* = canonicalY s x*`, and `(x*, y*)` is a KKT
point of both `(SPOref)` and `(SPOcp)`. -/
theorem isSPSStationaryWith_and_spRefNLP_isKKTPoint_of_algTerm {n m p : ℕ}
    {P : SparseProgram n m p} {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {α ε : ℝ} {xStar yStar : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {μ : Fin p → ℝ}
    {νx νy : Fin n → ℝ} (hf : DifferentiableAt ℝ P.obj xStar)
    (hε0 : 0 ≤ ε) (hstep : IsPenaltyAlgStep P pen α ε xStar yStar lam μ νx νy)
    (hstop_eps : ε ≤ 0) (hstop_comp : ∑ i : Fin n, xStar i * yStar i ≤ 0) :
    P.IsSPSStationaryWith xStar lam μ ∧
      yStar = canonicalY s xStar ∧
      (∃ γ νx', (P.spRefNLP pen).IsKKTPoint (xStar, yStar)
        (Sum.elim (-μ) γ) (Sum.elim lam νx')) ∧
      (∃ γ νx' νy', (P.spCpNLP pen).IsKKTPoint (xStar, yStar)
        (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx' νy'))) := by
  rcases hstep with ⟨hx, hy, hlam, hνx, hνy, hres1, hres2, hmin_g, hnorm_h, hmin_x, hmin_y⟩
  have hε : ε = 0 := le_antisymm hstop_eps hε0
  subst hε
  have hxy : ∀ i : Fin n, xStar i * yStar i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hx j) (hy j)).1
      (le_antisymm hstop_comp (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j) (hy j)))
      i (Finset.mem_univ i)
  have hh0 : ∀ j : Fin p, P.eqCon j xStar = 0 := fun j ↦ by
    have hn0 : WithLp.toLp 2 (fun j : Fin p ↦ P.eqCon j xStar) = 0 :=
      norm_le_zero_iff.1 hnorm_h
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) hn0
  have hg_and_comp : (∀ i : Fin m, P.ineqCon i xStar ≤ 0) ∧
      (∀ i : Fin m, lam i * P.ineqCon i xStar = 0) := by
    have hmin0 : ∀ i, min (-P.ineqCon i xStar) (lam i) = 0 := fun i ↦
      abs_nonpos_iff.1 (hmin_g i)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hle : 0 ≤ -P.ineqCon i xStar := (hmin0 i) ▸ min_le_left _ _
      linarith
    · rcases min_choice (-P.ineqCon i xStar) (lam i) with h | h
      · have h0 : -P.ineqCon i xStar = 0 := h.symm.trans (hmin0 i)
        rw [show P.ineqCon i xStar = 0 by linarith, mul_zero]
      · have h0 : lam i = 0 := h.symm.trans (hmin0 i)
        rw [h0, zero_mul]
  have hfeas : P.IsFeasible xStar := ⟨hg_and_comp.1, hh0, hx⟩
  have hv1 : ∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) +
      (∑ j, μ j • ∇ (P.eqCon j) xStar) -
      (∑ k, νx k • EuclideanSpace.single k (1 : ℝ)) + α • yStar = 0 :=
    norm_le_zero_iff.1 hres1
  have hv2 : ∇ (penaltyFun pen) yStar -
      (∑ k, νy k • EuclideanSpace.single k (1 : ℝ)) + α • xStar = 0 :=
    norm_le_zero_iff.1 hres2
  have hS : P.IsSPSStationaryWith xStar lam μ := by
    refine ⟨hfeas, fun i hxi ↦ ?_, hlam, hg_and_comp.2⟩
    have hxi_pos : 0 < xStar i := lt_of_le_of_ne (hx i) hxi.symm
    have hyi0 : yStar i = 0 := (mul_eq_zero.1 (hxy i)).resolve_left hxi
    have hν0 : νx i = 0 := by
      have hmn := hmin_x i
      rcases min_choice (xStar i) (νx i) with h | h
      · linarith [h ▸ hmn]
      · exact le_antisymm (h ▸ hmn) (hνx i)
    have heval := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hv1
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, sum_single_coord_apply, hν0, hyi0, mul_zero, sub_zero, add_zero] at heval
    exact heval
  have hy_eq : yStar = canonicalY s xStar := by
    ext i
    by_cases hxi : xStar i = 0
    · rw [canonicalY_apply_of_eq_zero s hxi]
      have heval := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hv2
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, sum_single_coord_apply, hxi, mul_zero, add_zero,
        gradient_penaltyFun_apply pen yStar (fun k ↦ (hdiff k) _)] at heval
      have hderiv_nn : 0 ≤ deriv (pen i) (yStar i) := by linarith [hνy i]
      have hy_ge : s i ≤ yStar i := ((hpen i).deriv_nonneg_iff (hdiff i) (yStar i)).1 hderiv_nn
      have hy_pos : 0 < yStar i := lt_of_lt_of_le (hpen i).s_pos hy_ge
      have hν0 : νy i = 0 := by
        have hmn := hmin_y i
        rcases min_choice (yStar i) (νy i) with h | h
        · linarith [h ▸ hmn]
        · exact le_antisymm (h ▸ hmn) (hνy i)
      rw [hν0, sub_zero] at heval
      exact ((hpen i).deriv_eq_zero_iff (hdiff i) (yStar i)).1 heval
    · rw [canonicalY_apply_of_ne_zero s hxi]
      exact (mul_eq_zero.1 (hxy i)).resolve_left hxi
  have href := (P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff lam μ hf).1 hS
  have hcp := (P.exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint hpen hdiff lam μ hf).1
    href
  refine ⟨hS, hy_eq, ?_, ?_⟩
  · rw [← hy_eq] at href; exact href
  · rw [← hy_eq] at hcp; exact hcp

end AlgorithmDefs

/-! ### 3. Forward Exactness, Counterexample,
and Local Exactness -/

section ForwardExactness

variable {n m p : ℕ}

/-- **Forward exactness**: if `(xStar, yStar)` is a KKT point of
`P.spCpNLP pen`, then there exists `αStar > 0` such that `(xStar, yStar)` is a KKT point of
`P.penalizedNLP pen α` for every `α ≥ αStar`. -/
theorem exists_forall_ge_penalizedNLP_isKKTPoint_of_spCpNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μCp : Fin p ⊕ Fin n → ℝ} {lamCp : Fin m ⊕ Fin n ⊕ Fin n → ℝ}
    (hf : DifferentiableAt ℝ P.obj xStar)
    (hkkt : (P.spCpNLP pen).IsKKTPoint (xStar, yStar) μCp lamCp) :
    ∃ αStar > 0, ∀ α ≥ αStar, ∃ μP lamP,
      (P.penalizedNLP pen α).IsKKTPoint (xStar, yStar) μP lamP := by
  have hy_eq : yStar = canonicalY s xStar :=
    P.snd_eq_canonicalY_of_spCpNLP_isKKTPoint hpen hdiff hf hkkt
  subst hy_eq
  let lam : Fin m → ℝ := fun i ↦ lamCp (Sum.inl i)
  let μ : Fin p → ℝ := fun j ↦ -μCp (Sum.inl j)
  have hS : P.IsSPSStationaryWith xStar lam μ := by
    have hμ_eq : Sum.elim (-μ) (fun k ↦ μCp (Sum.inr k)) = μCp := by
      ext (j | k) <;> simp [μ]
    have hlam_eq : Sum.elim lam (Sum.elim (fun k ↦ lamCp (Sum.inr (Sum.inl k)))
        (fun k ↦ lamCp (Sum.inr (Sum.inr k)))) = lamCp := by ext (i | (k | k)) <;> rfl
    rw [← hμ_eq, ← hlam_eq] at hkkt
    exact (P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff lam μ hf).2
      ((P.exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint hpen hdiff lam μ hf).2
        ⟨_, _, _, hkkt⟩)
  rcases hS with ⟨hx, hstat, hlam_nn, hcomp⟩
  let r := ∇ P.obj xStar + (∑ i, lam i • ∇ (P.ineqCon i) xStar) +
    (∑ j, μ j • ∇ (P.eqCon j) xStar)
  let bound : Fin n → ℝ := fun k ↦
    if xStar k = 0 then |r k| / s k else |deriv (pen k) 0| / xStar k
  have hbound_nn : ∀ k, 0 ≤ bound k := fun k ↦ by
    dsimp only [bound]; split_ifs
    · exact div_nonneg (abs_nonneg _) (hpen k).s_pos.le
    · exact div_nonneg (abs_nonneg _) (hx.coord_nonneg k)
  let αStar : ℝ := 1 + ∑ k : Fin n, bound k
  have hαStar_pos : 0 < αStar := by
    have hsum_nn : 0 ≤ ∑ k : Fin n, bound k := Finset.sum_nonneg fun k _ ↦ hbound_nn k
    linarith
  refine ⟨αStar, hαStar_pos, fun α hα ↦ ?_⟩
  let νx : Fin n → ℝ := fun k ↦ if xStar k = 0 then r k + α * s k else 0
  let νy : Fin n → ℝ := fun k ↦ if xStar k = 0 then 0 else deriv (pen k) 0 + α * xStar k
  refine ⟨-μ, Sum.elim lam (Sum.elim νx νy),
    (P.isKKTPoint_penalizedNLP_iff α μ lam νx νy hf (fun k ↦ (hdiff k) _)).2
      ⟨hx, canonicalY_nonneg (fun k ↦ (hpen k).s_pos.le) xStar, hlam_nn,
        fun k ↦ ?_, fun k ↦ ?_, hcomp, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩⟩
  · dsimp only [νx]; split_ifs with hxk; swap; · exact le_rfl
    have hb : bound k ≤ ∑ j, bound j :=
      Finset.single_le_sum (fun j _ ↦ hbound_nn j) (Finset.mem_univ k)
    have hbk_eq : bound k = |r k| / s k := by simp [bound, hxk]
    have hbk : |r k| / s k ≤ α := by dsimp only [αStar] at hα; linarith
    have hmul := mul_le_mul_of_nonneg_right hbk (hpen k).s_pos.le
    rw [div_mul_cancel₀ _ (hpen k).s_pos.ne'] at hmul
    linarith [neg_abs_le (r k)]
  · dsimp only [νy]; split_ifs with hxk; · exact le_rfl
    have hxk_pos : 0 < xStar k := lt_of_le_of_ne (hx.coord_nonneg k) (Ne.symm hxk)
    have hb : bound k ≤ ∑ j, bound j :=
      Finset.single_le_sum (fun j _ ↦ hbound_nn j) (Finset.mem_univ k)
    have hbk_eq : bound k = |deriv (pen k) 0| / xStar k := by simp [bound, hxk]
    have hbk : |deriv (pen k) 0| / xStar k ≤ α := by dsimp only [αStar] at hα; linarith
    have hmul := mul_le_mul_of_nonneg_right hbk hxk_pos.le
    rw [div_mul_cancel₀ _ hxk] at hmul
    linarith [neg_abs_le (deriv (pen k) 0)]
  · dsimp only [νx]; by_cases hxk : xStar k = 0 <;> simp [hxk]
  · dsimp only [νy]; by_cases hxk : xStar k = 0 <;> simp [hxk]
  · ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, sum_single_coord_apply]
    by_cases hxk : xStar k = 0
    · simp only [νx, hxk, ↓reduceIte, canonicalY_apply_of_eq_zero s hxk]
      change r k + α * s k - (r k + α * s k) = 0; ring
    · have hrk : r k = 0 := hstat k hxk
      simp only [νx, hxk, ↓reduceIte, canonicalY_apply_of_ne_zero s hxk, mul_zero, add_zero]
      change r k - 0 = 0; linarith
  · ext k
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, sum_single_coord_apply,
      gradient_penaltyFun_apply pen _ (fun j ↦ (hdiff j) _)]
    by_cases hxk : xStar k = 0
    · have hdk : deriv (pen k) (s k) = 0 := ((hpen k).deriv_eq_zero_iff (hdiff k) (s k)).2 rfl
      simp only [νy, hxk, ↓reduceIte, canonicalY_apply_of_eq_zero s hxk, hdk, mul_zero,
        add_zero, sub_zero]
    · simp only [νy, hxk, ↓reduceIte, canonicalY_apply_of_ne_zero s hxk]; ring

/-- Scalar-complementarity variant of `\label{Thm:Stat-1}` for `P.spCpScalarNLP pen`. -/
theorem exists_forall_ge_penalizedNLP_isKKTPoint_of_spCpScalarNLP (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hdiff : ∀ k, Differentiable ℝ (pen k))
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μSc : Fin p ⊕ Unit → ℝ} {lamSc : Fin m ⊕ Fin n ⊕ Fin n → ℝ}
    (hf : DifferentiableAt ℝ P.obj xStar)
    (hkkt : (P.spCpScalarNLP pen).IsKKTPoint (xStar, yStar) μSc lamSc) :
    ∃ αStar > 0, ∀ α ≥ αStar, ∃ μP lamP,
      (P.penalizedNLP pen α).IsKKTPoint (xStar, yStar) μP lamP := by
  have hy_eq : yStar = canonicalY s xStar :=
    P.snd_eq_canonicalY_of_spCpScalarNLP_isKKTPoint hpen hdiff hf hkkt
  subst hy_eq
  have hsc_ex : ∃ μSc lamSc,
      (P.spCpScalarNLP pen).IsKKTPoint (xStar, canonicalY s xStar) μSc lamSc := ⟨μSc, lamSc, hkkt⟩
  obtain ⟨_, lamCp, hkkt_cp⟩ :=
    ((P.sp_kkt_equivalence_tfae hpen hdiff hf).out 4 3).mp hsc_ex
  exact P.exists_forall_ge_penalizedNLP_isKKTPoint_of_spCpNLP hpen hdiff hf hkkt_cp

end ForwardExactness

section ExactCounterExample

/-- Sparse optimization program `\label{Ex:Exact-Counter}` (L2260):
$\min_{x \ge 0} (-x + \|x\|_0)$. -/
def exactCounterProgram : SparseProgram 1 0 0 where
  obj := fun x ↦ -x 0
  ineqCon := Fin.elim0
  eqCon := Fin.elim0

@[simp, grind =] lemma exactCounterProgram_obj (x : EuclideanSpace ℝ (Fin 1)) :
    exactCounterProgram.obj x = -x 0 := rfl

/-- Explicit stationary candidate pair `(1/α) * (√2 - 1/α, 1)` from `\label{Ex:Exact-Counter}`
(L2273). -/
noncomputable def exactCounterPoint (α : ℝ) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 ![((Real.sqrt 2 - 1 / α) / α)], WithLp.toLp 2 ![(1 / α)])

lemma exactCounterPoint_fst (α : ℝ) :
    (exactCounterPoint α).1 0 = (Real.sqrt 2 - 1 / α) / α := rfl

lemma exactCounterPoint_snd (α : ℝ) :
    (exactCounterPoint α).2 0 = 1 / α := rfl

/-- `0` is a local minimizer of `spoObj exactCounterProgram.obj 1` on `feasibleSet` (L2263). -/
theorem isLocalMinOn_spo_exactCounterProgram_zero :
    IsLocalMinOn (spoObj exactCounterProgram.obj 1) exactCounterProgram.feasibleSet 0 := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  have hball : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in 𝓝 0, ‖x‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) one_pos] with x hx
    simpa [Metric.mem_ball, dist_zero_right] using hx
  filter_upwards [hball] with x hx_ball hfeas
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hne : x 0 ≠ 0 := fun h0 ↦ hx0 (by ext k; fin_cases k; exact h0)
    have hl0 : EuclideanSpace.l0Norm x = 1 := by
      rw [EuclideanSpace.l0Norm_def, show Finset.univ.filter (fun k : Fin 1 ↦ x k ≠ 0) = {0} by
        ext k; fin_cases k; simp [hne], Finset.card_singleton]
    have hlt1 : x 0 < 1 := by
      have h := PiLp.norm_apply_le x (0 : Fin 1)
      have := lt_of_le_of_lt h hx_ball
      rw [Real.norm_eq_abs] at this; exact (abs_lt.1 this).2
    have h0_val : spoObj exactCounterProgram.obj 1 0 = 0 := by
      simp [spoObj_apply, EuclideanSpace.l0Norm_def]
    rw [h0_val, spoObj_apply, hl0]
    simp only [exactCounterProgram_obj, Nat.cast_one, mul_one]
    linarith

/-- `0` is S-stationary for `exactCounterProgram` (L2263). -/
theorem isSPSStationary_exactCounterProgram_zero :
    exactCounterProgram.IsSPSStationary (0 : EuclideanSpace ℝ (Fin 1)) := by
  refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
    ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ le_rfl⟩,
      fun k hk ↦ absurd (by fin_cases k; rfl) hk, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

/-- For `α > 0`, `exactCounterPoint α` is a KKT point of `Pen(α)` (using `quadPenaltyB 1`)
if and only if `1 / √2 ≤ α` (L2271--2276). -/
theorem isKKTPoint_exactCounterProgram_penalizedNLP_iff {α : ℝ} (hα : 0 < α) :
    (∃ μP lamP, (exactCounterProgram.penalizedNLP (fun _ ↦ quadPenaltyB 1) α).IsKKTPoint
      (exactCounterPoint α) μP lamP) ↔ 1 / Real.sqrt 2 ≤ α := by
  have hf : DifferentiableAt ℝ exactCounterProgram.obj (exactCounterPoint α).1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.neg
  have hpen : ∀ k : Fin 1, DifferentiableAt ℝ (quadPenaltyB 1) ((exactCounterPoint α).2 k) :=
    fun k ↦ (hasDerivAt_quadPenaltyB 1 _).differentiableAt
  have hgrad_f : ∇ exactCounterProgram.obj (exactCounterPoint α).1 =
      -EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    have hg : HasGradientAt exactCounterProgram.obj
        (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (exactCounterPoint α).1 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.neg.congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    exact hg.gradient
  have hx_nonneg_iff : 0 ≤ (exactCounterPoint α).1 0 ↔ 1 / Real.sqrt 2 ≤ α := by
    rw [exactCounterPoint_fst, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
      · have hle : 1 / α ≤ Real.sqrt 2 := by linarith
        have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        rw [div_le_iff₀ hα] at hle; exact (div_le_iff₀ hsqrt_pos).2 (by linarith)
      · linarith
    · intro hle
      left; refine ⟨?_, hα.le⟩
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have h1 : 1 ≤ Real.sqrt 2 * α := by linarith [(div_le_iff₀ hsqrt_pos).1 hle]
      have h2 : 1 / α ≤ Real.sqrt 2 := (div_le_iff₀ hα).2 h1
      linarith
  constructor
  · rintro ⟨μP, lamP, hkkt⟩
    have hfeas := (exactCounterProgram.isFeasible_penalizedNLP_iff _ α _).1 hkkt.1
    exact hx_nonneg_iff.1 (hfeas.1.coord_nonneg 0)
  · intro hle
    refine ⟨Fin.elim0, Sum.elim Fin.elim0 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)),
      (exactCounterProgram.isKKTPoint_penalizedNLP_iff α Fin.elim0 Fin.elim0 0 0 hf hpen).2
        ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
            fun k ↦ by fin_cases k; exact hx_nonneg_iff.2 hle⟩,
          fun k ↦ by
            fin_cases k
            change 0 ≤ (exactCounterPoint α).2 0
            rw [exactCounterPoint_snd]; positivity,
          fun i ↦ Fin.elim0 i, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
          fun i ↦ Fin.elim0 i, fun _ ↦ zero_mul _, fun _ ↦ zero_mul _, ?_, ?_⟩⟩
    · ext k; rw [Subsingleton.elim k 0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_single_coord_apply,
        Pi.zero_apply, sub_zero, PiLp.zero_apply]
      rw [hgrad_f]
      simp only [PiLp.neg_apply,
        show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 by simp,
        exactCounterPoint_snd]
      field_simp [hα.ne']; ring
    · ext k; rw [Subsingleton.elim k 0]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        sum_single_coord_apply, Pi.zero_apply, sub_zero, PiLp.zero_apply,
        gradient_penaltyFun_apply _ _ hpen 0, deriv_quadPenaltyB,
        exactCounterPoint_fst, exactCounterPoint_snd]
      field_simp [hα.ne']; ring

/-- **Complementarity / Erratum 2 refinement**: for `0 < α`,
`exactCounterPoint α` satisfies complementarity `(SPOcp)` (and even is a KKT point of `(SPOcp)`)
if and only if `α = 1 / √2`; for all `α > 1 / √2`, `exactCounterPoint α` fails `x * y = 0`. -/
theorem mem_spoCpFeasible_exactCounterPoint_iff {α : ℝ} (hα : 0 < α) :
    exactCounterPoint α ∈ spoCpFeasible exactCounterProgram.feasibleSet ↔ α = 1 / Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · rintro ⟨hfeas, _, _, hcomp⟩
    have h0 := hcomp 0
    rw [exactCounterPoint_fst, exactCounterPoint_snd] at h0
    rcases mul_eq_zero.1 h0 with h1 | h2
    · have hnum : Real.sqrt 2 - 1 / α = 0 := (div_eq_zero_iff.1 h1).resolve_right hα.ne'
      have heq : 1 / α = Real.sqrt 2 := by linarith
      have : α * Real.sqrt 2 = 1 := by
        calc α * Real.sqrt 2 = α * (1 / α) := by rw [heq]
          _ = 1 := mul_one_div_cancel hα.ne'
      exact eq_div_of_mul_eq hsqrt_pos.ne' this
    · exfalso; have := (one_div_pos.2 hα).ne'; exact this h2
  · rintro rfl
    have hpt : exactCounterPoint (1 / Real.sqrt 2) =
        (0, WithLp.toLp 2 ![Real.sqrt 2]) := by
      ext k <;> simp [exactCounterPoint]
    rw [hpt]
    refine ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ le_rfl⟩, fun _ ↦ le_rfl,
      fun k ↦ by fin_cases k; simp, fun k ↦ by fin_cases k; simp⟩

/-- At the boundary `α = 1 / √2`, `exactCounterPoint α = (0, √2)` is an actual KKT point of
`(SPOcp)` (`exactCounterProgram.spCpNLP`). -/
theorem isKKTPoint_spCpNLP_exactCounterPoint_at_boundary :
    ∃ μCp lamCp, (exactCounterProgram.spCpNLP (fun _ ↦ quadPenaltyB 1)).IsKKTPoint
      (exactCounterPoint (1 / Real.sqrt 2)) μCp lamCp := by
  have hpt : exactCounterPoint (1 / Real.sqrt 2) =
      (0, canonicalY (fun _ ↦ Real.sqrt 2) (0 : EuclideanSpace ℝ (Fin 1))) := by
    ext k
    · simp [exactCounterPoint]
    · simp [exactCounterPoint,
        canonicalY_apply_of_eq_zero _ (show (0 : EuclideanSpace ℝ (Fin 1)) k = 0 from rfl)]
  rw [hpt]
  have hf : DifferentiableAt ℝ exactCounterProgram.obj (0 : EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.neg
  have hpen : IsSparsePenaltyFamily (n := 1) 1 (fun _ ↦ quadPenaltyB 1) (fun _ ↦ Real.sqrt 2) :=
    fun _ ↦ by simpa using isSparsePenaltyComponent_quadPenaltyB zero_lt_one
  have hdiff : ∀ k : Fin 1, Differentiable ℝ (quadPenaltyB 1) :=
    fun _ t ↦ (hasDerivAt_quadPenaltyB 1 t).differentiableAt
  exact ((exactCounterProgram.sp_kkt_equivalence_tfae hpen hdiff hf).out 1 3).mp
    isSPSStationary_exactCounterProgram_zero

/-- As `α → ∞`, `exactCounterPoint α → (0, 0)`, which is not a KKT point of `(SPOcp)`
(L2277--2283). -/
theorem tendsto_exactCounterPoint :
    Tendsto exactCounterPoint atTop (𝓝 ((0, 0) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ∧
      ¬ ∃ μCp lamCp, (exactCounterProgram.spCpNLP (fun _ ↦ quadPenaltyB 1)).IsKKTPoint
        ((0, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) μCp lamCp := by
  have hnorm1 : ∀ t : ℝ, ‖WithLp.toLp 2 ![t]‖ = |t| := fun t ↦ by
    simp [PiLp.norm_eq_of_L2, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  refine ⟨Tendsto.prodMk_nhds ?_ ?_, ?_⟩
  · have h0 : Tendsto (fun α : ℝ ↦ (Real.sqrt 2 - 1 / α) / α) atTop (𝓝 0) := by
      have hsub : Tendsto (fun α : ℝ ↦ Real.sqrt 2 - 1 / α) atTop (𝓝 (Real.sqrt 2)) := by
        simpa using tendsto_const_nhds.sub
          (by simpa using tendsto_inv_atTop_zero : Tendsto (fun α : ℝ ↦ 1 / α) atTop (𝓝 0))
      simpa using hsub.div_atTop tendsto_id
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simpa [exactCounterPoint, hnorm1] using h0.abs
  · have h0 : Tendsto (fun α : ℝ ↦ 1 / α) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (𝓝 0))
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simpa [exactCounterPoint, hnorm1] using h0.abs
  · rintro ⟨μCp, lamCp, hkkt⟩
    have hf : DifferentiableAt ℝ exactCounterProgram.obj (0 : EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.neg
    have hpen : IsSparsePenaltyFamily (n := 1) 1 (fun _ ↦ quadPenaltyB 1)
        (fun _ ↦ Real.sqrt 2) := fun _ ↦ by
      simpa using isSparsePenaltyComponent_quadPenaltyB zero_lt_one
    have hdiff : ∀ k : Fin 1, Differentiable ℝ (quadPenaltyB 1) :=
      fun _ t ↦ (hasDerivAt_quadPenaltyB 1 t).differentiableAt
    have heq := exactCounterProgram.snd_eq_canonicalY_of_spCpNLP_isKKTPoint hpen hdiff hf hkkt
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    have hs : canonicalY (fun _ ↦ Real.sqrt 2) (0 : EuclideanSpace ℝ (Fin 1)) 0 = Real.sqrt 2 :=
      canonicalY_apply_of_eq_zero _ (show (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 from rfl)
    simp only [PiLp.zero_apply, hs] at hval
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    linarith

end ExactCounterExample

end SparseProgram

end Papers.arxiv_2312_15706
