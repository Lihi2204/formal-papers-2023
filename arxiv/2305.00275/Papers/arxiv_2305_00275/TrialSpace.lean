module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Zhang, Yanli Wang, Zhennan Zhou,
   "A spectral method for a Fokker-Planck equation in neuroscience with applications in neural
   networks with learning rules", arXiv:2305.00275 (v1, 2023-04-29),
   https://arxiv.org/abs/2305.00275v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00275.Defs
public import Papers.arxiv_2305_00275.ShenBasis

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial

/-!
# Truncated Spectral Trial Space, Dimension, and Boundary-Slope Identities

Formalization of the truncated `(2N + 3)`-dimensional spectral trial space `W_N`, its basis and
dimension, and its boundary/reset slope and blow-up coefficient relations from Sections 3.1.1,
3.1.2, and 5.3.1 of Pei Zhang, Yanli Wang, and Zhennan Zhou, *A spectral method for a
Fokker-Planck equation in neuroscience with applications in neural networks with learning rules*
(`arXiv:2305.00275v1`), proved under standard Lean axioms:

- Truncated trial basis `trialBasis`, spectral expansion `trialCombination`, and trial space
  `trialSpace` (`W_N`) of dimension `finrank = 2N + 3` (`trialSpaceBasis`, `finrank_trialSpace`),
  together with `finrank_w1Subspace = 3` and boundary/reset slope identities (`eq:lambda`).
- Direct coefficient-to-firing-rate identities (`numerical_test.tex`, Eq. (5.6)) relating
  `λ₃ = ∂_v p_N(V_F, t) = -N(t) / a(N(t))` and `∂_v p_N(V_R^+, t) = λ₂ + λ₃`.
- Absence of nonzero constant functions in `trialSpace` (`const_mem_trialSpace_iff`).

## Main declarations

- `Papers.arxiv_2305_00275.shenLeftBasisFun`, `Papers.arxiv_2305_00275.shenRightBasisFun`,
  `Papers.arxiv_2305_00275.trialBasis`, `Papers.arxiv_2305_00275.trialCombination`,
  `Papers.arxiv_2305_00275.trialSpace`, `Papers.arxiv_2305_00275.trialSpaceBasis`,
  `Papers.arxiv_2305_00275.finrank_trialSpace`, `Papers.arxiv_2305_00275.finrank_w1Subspace`.
- `Papers.arxiv_2305_00275.trialCombLeftPoly`, `Papers.arxiv_2305_00275.trialCombRightPoly`,
  `Papers.arxiv_2305_00275.derivWithin_trialCombination_jump`,
  `Papers.arxiv_2305_00275.trialCombination_firingRate_coeff`,
  `Papers.arxiv_2305_00275.const_mem_trialSpace_iff`.

## Source correspondence

- `scheme.tex`:
  - Eq. (3.10) (`\label{eq:lambda}`, lines 124–136) and line 188: `w1Expansion` and
    `trialCombination` endpoint/reset derivative evaluations.
  - Eqs. (3.24)–(3.25) (`\label{eq:trial_function}`,
    lines 249–258) and line 418: `trialBasis`, `trialCombination`, `trialSpace`,
    `trialSpaceBasis`, `finrank_trialSpace`, `const_mem_trialSpace_iff`.
- `numerical_test.tex`:
  - Eq. (5.6) (line 195, blow-up expansion coefficient identities):
    `trialCombination_firingRate_coeff`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_00275

open Set Filter Topology Polynomial

/-! ### Private Piecewise-Polynomial Calculus Helpers -/

@[simp] private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (v : ℝ) :
    (∑ i ∈ s, f i).eval v = ∑ i ∈ s, (f i).eval v :=
  map_sum (Polynomial.evalRingHom v) f s

private def piecewisePoly (V_R : ℝ) (pL pR : ℝ[X]) (v : ℝ) : ℝ :=
  if v < V_R then pL.eval v else pR.eval v

private lemma piecewisePoly_of_lt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : v < V_R) :
    piecewisePoly V_R pL pR v = pL.eval v := by simp [piecewisePoly, hv]
private lemma piecewisePoly_of_ge {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : V_R ≤ v) :
    piecewisePoly V_R pL pR v = pR.eval v := by simp [piecewisePoly, not_lt.2 hv]

private lemma continuous_piecewisePoly {V_R : ℝ} {pL pR : ℝ[X]}
    (hcont : pL.eval V_R = pR.eval V_R) : Continuous (piecewisePoly V_R pL pR) := by
  have heq : piecewisePoly V_R pL pR = fun v ↦ if V_R ≤ v then pR.eval v else pL.eval v := by
    ext v; by_cases hv : v < V_R <;> simp [piecewisePoly, hv, le_of_not_gt, not_le_of_gt]
  rw [heq]; refine continuous_if_le continuous_const continuous_id pR.continuousOn
    pL.continuousOn fun v (hv : V_R = v) ↦ ?_
  rw [← hv, hcont]

private lemma hasDerivAt_piecewisePoly_of_lt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : v < V_R) :
    HasDerivAt (piecewisePoly V_R pL pR) (pL.derivative.eval v) v :=
  (pL.hasDerivAt v).congr_of_eventuallyEq
    (by filter_upwards [Iio_mem_nhds hv] with w hw using piecewisePoly_of_lt pL pR hw)
private lemma hasDerivAt_piecewisePoly_of_gt {V_R : ℝ} (pL pR : ℝ[X]) {v : ℝ} (hv : V_R < v) :
    HasDerivAt (piecewisePoly V_R pL pR) (pR.derivative.eval v) v :=
  (pR.hasDerivAt v).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hv] with w hw using piecewisePoly_of_ge pL pR hw.le)

private lemma derivWithin_piecewisePoly_V_min {V_min V_R : ℝ} (hL : V_min < V_R) (pL pR : ℝ[X]) :
    derivWithin (piecewisePoly V_R pL pR) (Ici V_min) V_min = pL.derivative.eval V_min :=
  ((hasDerivAt_piecewisePoly_of_lt pL pR hL).hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Ici V_min)
private lemma derivWithin_piecewisePoly_V_F {V_R V_F : ℝ} (hR : V_R < V_F) (pL pR : ℝ[X]) :
    derivWithin (piecewisePoly V_R pL pR) (Iic V_F) V_F = pR.derivative.eval V_F :=
  ((hasDerivAt_piecewisePoly_of_gt pL pR hR).hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Iic V_F)
private lemma derivWithin_piecewisePoly_left_V_R {V_R : ℝ} {pL pR : ℝ[X]}
    (hcont : pL.eval V_R = pR.eval V_R) :
    derivWithin (piecewisePoly V_R pL pR) (Iio V_R) V_R = pL.derivative.eval V_R :=
  ((pL.hasDerivAt V_R).hasDerivWithinAt.congr (fun _ hw ↦ piecewisePoly_of_lt pL pR hw)
    (by simp [piecewisePoly, hcont])).derivWithin (uniqueDiffWithinAt_Iio V_R)
private lemma derivWithin_piecewisePoly_right_V_R (V_R : ℝ) (pL pR : ℝ[X]) :
    derivWithin (piecewisePoly V_R pL pR) (Ioi V_R) V_R = pR.derivative.eval V_R :=
  ((pR.hasDerivAt V_R).hasDerivWithinAt.congr (fun _ hw ↦ piecewisePoly_of_ge pL pR (le_of_lt hw))
    (piecewisePoly_of_ge pL pR le_rfl)).derivWithin (uniqueDiffWithinAt_Ioi V_R)

/-! ### Truncated Trial Space `W_N`, Basis Dimension, and Boundary Slope Extraction -/

/-- Left-subinterval Shen basis function `h^L_k(v)` extended by `0` on `[V_R, ∞)`. -/
def shenLeftBasisFun (V_min V_R : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  if v < V_R then (shenIntervalPoly V_min V_R k).eval v else 0

lemma shenLeftBasisFun_def (V_min V_R : ℝ) (k : ℕ) (v : ℝ) :
    shenLeftBasisFun V_min V_R k v =
      if v < V_R then (shenIntervalPoly V_min V_R k).eval v else 0 := by rfl

/-- Right-subinterval Shen basis function `h^R_k(v)` extended by `0` on `(-∞, V_R)`. -/
def shenRightBasisFun (V_R V_F : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  if v < V_R then 0 else (shenIntervalPoly V_R V_F k).eval v

lemma shenRightBasisFun_def (V_R V_F : ℝ) (k : ℕ) (v : ℝ) :
    shenRightBasisFun V_R V_F k v =
      if v < V_R then 0 else (shenIntervalPoly V_R V_F k).eval v := by rfl

/-- Indexed trial basis `{ψ_k}_{k=0}^{2N+2}` of `W_N` (`scheme.tex` line 254). -/
def trialBasis (V_min V_R V_F : ℝ) (N : ℕ) (k : Fin (2 * N + 3)) (v : ℝ) : ℝ :=
  if k.1 < N then shenLeftBasisFun V_min V_R k.1 v
  else if k.1 < 2 * N then shenRightBasisFun V_R V_F (k.1 - N) v
  else if k.1 = 2 * N then basisG1 V_min V_R V_F v
  else if k.1 = 2 * N + 1 then basisG2 V_min V_R V_F v
  else basisG3 V_min V_R V_F v

lemma trialBasis_def (V_min V_R V_F : ℝ) (N : ℕ) (k : Fin (2 * N + 3)) (v : ℝ) :
    trialBasis V_min V_R V_F N k v =
      if k.1 < N then shenLeftBasisFun V_min V_R k.1 v
      else if k.1 < 2 * N then shenRightBasisFun V_R V_F (k.1 - N) v
      else if k.1 = 2 * N then basisG1 V_min V_R V_F v
      else if k.1 = 2 * N + 1 then basisG2 V_min V_R V_F v
      else basisG3 V_min V_R V_F v := by rfl

@[simp] theorem trialBasis_left (V_min V_R V_F : ℝ) {N j : ℕ} (hj : j < N) :
    trialBasis V_min V_R V_F N ⟨j, by omega⟩ = shenLeftBasisFun V_min V_R j := by
  ext v; simp [trialBasis, hj]
@[simp] theorem trialBasis_right (V_min V_R V_F : ℝ) {N j : ℕ} (hj : j < N) :
    trialBasis V_min V_R V_F N ⟨N + j, by omega⟩ = shenRightBasisFun V_R V_F j := by
  ext v; simp [trialBasis, show ¬N + j < N by omega, show N + j < 2 * N by omega]
@[simp] theorem trialBasis_g1 (V_min V_R V_F : ℝ) (N : ℕ) :
    trialBasis V_min V_R V_F N ⟨2 * N, by omega⟩ = basisG1 V_min V_R V_F := by
  ext v; simp [trialBasis, show ¬2 * N < N by omega]
@[simp] theorem trialBasis_g2 (V_min V_R V_F : ℝ) (N : ℕ) :
    trialBasis V_min V_R V_F N ⟨2 * N + 1, by omega⟩ = basisG2 V_min V_R V_F := by
  ext v; simp [trialBasis, show ¬2 * N + 1 < N by omega, show ¬2 * N + 1 < 2 * N by omega]
@[simp] theorem trialBasis_g3 (V_min V_R V_F : ℝ) (N : ℕ) :
    trialBasis V_min V_R V_F N ⟨2 * N + 2, by omega⟩ = basisG3 V_min V_R V_F := by
  ext v; simp [trialBasis, show ¬2 * N + 2 < N by omega, show ¬2 * N + 2 < 2 * N by omega]

/-- Spectral trial expansion `p_N(v) = ∑_{k=0}^{2N+2} uHat_k ψ_k(v)` (Eq. (3.25)). -/
def trialCombination (V_min V_R V_F : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) (v : ℝ) : ℝ :=
  ∑ k, uHat k * trialBasis V_min V_R V_F N k v

lemma trialCombination_def (V_min V_R V_F : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) (v : ℝ) :
    trialCombination V_min V_R V_F N uHat v = ∑ k, uHat k * trialBasis V_min V_R V_F N k v := by
  rfl

@[simp] lemma trialCombination_zero (V_min V_R V_F : ℝ) (N : ℕ) (v : ℝ) :
    trialCombination V_min V_R V_F N 0 v = 0 := by
  simp [trialCombination]

lemma trialCombination_add (V_min V_R V_F : ℝ) (N : ℕ)
    (u₁ u₂ : Fin (2 * N + 3) → ℝ) (v : ℝ) :
    trialCombination V_min V_R V_F N (u₁ + u₂) v =
      trialCombination V_min V_R V_F N u₁ v + trialCombination V_min V_R V_F N u₂ v := by
  simp [trialCombination, add_mul, Finset.sum_add_distrib]

lemma trialCombination_smul (V_min V_R V_F : ℝ) (N : ℕ)
    (c : ℝ) (u : Fin (2 * N + 3) → ℝ) (v : ℝ) :
    trialCombination V_min V_R V_F N (c • u) v = c * trialCombination V_min V_R V_F N u v := by
  simp [trialCombination, mul_assoc, Finset.mul_sum]

@[simp] lemma trialCombination_single_one (V_min V_R V_F : ℝ) (N : ℕ) (k : Fin (2 * N + 3)) :
    trialCombination V_min V_R V_F N (Pi.single k 1) = trialBasis V_min V_R V_F N k := by
  ext v; simp [trialCombination, Pi.single_apply]

/-- Truncated trial function space `W_N = span{ψ_0, ..., ψ_{2N+2}}` (Eq. (3.24)). -/
def trialSpace (V_min V_R V_F : ℝ) (N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range (trialBasis V_min V_R V_F N))

lemma trialSpace_def (V_min V_R V_F : ℝ) (N : ℕ) :
    trialSpace V_min V_R V_F N = Submodule.span ℝ (Set.range (trialBasis V_min V_R V_F N)) := by
  rfl

/-- Membership characterization `f ∈ W_N ↔ ∃ uHat, f = trialCombination ... uHat`. -/
theorem mem_trialSpace_iff_exists_trialCombination (V_min V_R V_F : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    f ∈ trialSpace V_min V_R V_F N ↔
      ∃ uHat : Fin (2 * N + 3) → ℝ, f = trialCombination V_min V_R V_F N uHat := by
  rw [trialSpace_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · ext v; rw [← hc]; simp [trialCombination]
  · ext v; rw [hc]; simp [trialCombination]

private lemma sum_fin_two_mul_add_three {M : Type*} [AddCommMonoid M] (N : ℕ)
    (f : Fin (2 * N + 3) → M) :
    (∑ k, f k) = (∑ j : Fin N, f ⟨j.1, by omega⟩) + (∑ j : Fin N, f ⟨N + j.1, by omega⟩) +
      (f ⟨2 * N, by omega⟩ + f ⟨2 * N + 1, by omega⟩ + f ⟨2 * N + 2, by omega⟩) := by
  let g : ℕ → M := fun i ↦ if h : i < 2 * N + 3 then f ⟨i, h⟩ else 0
  have hg : ∀ i (h : i < 2 * N + 3), g i = f ⟨i, h⟩ := fun i h ↦ by simp [g, h]
  have h0 : (∑ k, f k) = ∑ i ∈ Finset.range ((N + N) + 3), g i := by
    rw [show (N + N) + 3 = 2 * N + 3 by omega, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ (hg k.1 k.2).symm
  rw [h0, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · congr 1 <;> (rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ hg _ _)
  · have hN : N + N = 2 * N := by omega
    rw [hN, add_zero, hg (2 * N) (by omega), hg (2 * N + 1) (by omega), hg (2 * N + 2) (by omega)]

/-- Three-block decomposition of `trialCombination` matching Eq. (3.25). -/
theorem trialCombination_eq_split (V_min V_R V_F : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ)
    (v : ℝ) :
    trialCombination V_min V_R V_F N uHat v =
      (∑ j : Fin N, uHat ⟨j.1, by omega⟩ * shenLeftBasisFun V_min V_R j.1 v) +
        (∑ j : Fin N, uHat ⟨N + j.1, by omega⟩ * shenRightBasisFun V_R V_F j.1 v) +
        w1Expansion V_min V_R V_F (uHat ⟨2 * N, by omega⟩) (uHat ⟨2 * N + 1, by omega⟩)
          (uHat ⟨2 * N + 2, by omega⟩) v := by
  rw [trialCombination_def, sum_fin_two_mul_add_three]; simp [w1Expansion_def]

private lemma w1Expansion_eq_trialCombination_zero (V_min V_R V_F lam₁ lam₂ lam₃ : ℝ) :
    w1Expansion V_min V_R V_F lam₁ lam₂ lam₃ =
      trialCombination V_min V_R V_F 0 ![lam₁, lam₂, lam₃] := by
  ext v; simp [trialCombination_eq_split]

/-- Left-branch polynomial of `trialCombination V_min V_R V_F N uHat` on `(-∞, V_R)`. -/
def trialCombLeftPoly (V_min V_R : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) : ℝ[X] :=
  (∑ j : Fin N, C (uHat ⟨j.1, by omega⟩) * shenIntervalPoly V_min V_R j.1) +
    (C (uHat ⟨2 * N, by omega⟩) * basisG1BranchPoly V_min V_R +
      C (uHat ⟨2 * N + 1, by omega⟩) * basisG2BranchPoly V_min V_R)

/-- Right-branch polynomial of `trialCombination V_min V_R V_F N uHat` on `[V_R, ∞)`. -/
def trialCombRightPoly (V_R V_F : ℝ) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) : ℝ[X] :=
  (∑ j : Fin N, C (uHat ⟨N + j.1, by omega⟩) * shenIntervalPoly V_R V_F j.1) +
    (C (uHat ⟨2 * N, by omega⟩) * basisG1BranchPoly V_F V_R +
      C (uHat ⟨2 * N + 1, by omega⟩) * basisG2BranchPoly V_F V_R +
      C (uHat ⟨2 * N + 2, by omega⟩) * basisG3RightPoly V_R V_F)

private lemma trialCombination_eq_piecewisePoly (V_min V_R V_F : ℝ) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) :
    trialCombination V_min V_R V_F N uHat =
      piecewisePoly V_R (trialCombLeftPoly V_min V_R N uHat)
        (trialCombRightPoly V_R V_F N uHat) := by
  ext v; rw [trialCombination_eq_split, w1Expansion_def, basisG1_apply_eq_ite,
    basisG2_apply_eq_ite, basisG3_apply_eq_ite]
  simp only [piecewisePoly, trialCombLeftPoly, trialCombRightPoly, shenLeftBasisFun,
    shenRightBasisFun]
  split_ifs <;> simp

/-- Pointwise evaluation of `trialCombination` via `trialCombLeftPoly` and `trialCombRightPoly`. -/
lemma trialCombination_apply_eq_ite (V_min V_R V_F : ℝ) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) (v : ℝ) :
    trialCombination V_min V_R V_F N uHat v =
      if v < V_R then (trialCombLeftPoly V_min V_R N uHat).eval v
      else (trialCombRightPoly V_R V_F N uHat).eval v :=
  congr_fun (trialCombination_eq_piecewisePoly V_min V_R V_F N uHat) v

lemma trialCombLeftPoly_eval {V_min V_R : ℝ} (hL : V_min < V_R) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) :
    (trialCombLeftPoly V_min V_R N uHat).eval V_min = 0 ∧
      (trialCombLeftPoly V_min V_R N uHat).eval V_R = uHat ⟨2 * N, by omega⟩ :=
  ⟨by simp [trialCombLeftPoly,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hL _)).1],
   by simp [trialCombLeftPoly,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hL _)).2.1,
        basisG1BranchPoly_eval_reset hL.ne]⟩

lemma trialCombRightPoly_eval {V_R V_F : ℝ} (hR : V_R < V_F) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) :
    (trialCombRightPoly V_R V_F N uHat).eval V_R = uHat ⟨2 * N, by omega⟩ ∧
      (trialCombRightPoly V_R V_F N uHat).eval V_F = 0 :=
  ⟨by simp [trialCombRightPoly,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hR _)).1,
        basisG1BranchPoly_eval_reset hR.ne'],
   by simp [trialCombRightPoly,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hR _)).2.1]⟩

/-- Continuity of branch polynomials across `V_R` (`pL(V_R) = pR(V_R)`). -/
lemma trialCombPoly_eval_V_R_eq {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    (trialCombLeftPoly V_min V_R N uHat).eval V_R =
      (trialCombRightPoly V_R V_F N uHat).eval V_R :=
  (trialCombLeftPoly_eval hL N uHat).2.trans (trialCombRightPoly_eval hR N uHat).1.symm

/-- Endpoint derivative evaluations for `trialCombLeftPoly` and `trialCombRightPoly`. -/
lemma trialCombPoly_deriv_eval {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    (trialCombLeftPoly V_min V_R N uHat).derivative.eval V_min = 0 ∧
      (trialCombLeftPoly V_min V_R N uHat).derivative.eval V_R =
        uHat ⟨2 * N + 1, by omega⟩ ∧
      (trialCombRightPoly V_R V_F N uHat).derivative.eval V_R =
        uHat ⟨2 * N + 1, by omega⟩ + uHat ⟨2 * N + 2, by omega⟩ ∧
      (trialCombRightPoly V_R V_F N uHat).derivative.eval V_F =
        uHat ⟨2 * N + 2, by omega⟩ :=
  ⟨by simp [trialCombLeftPoly, derivative_add,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hL _)).2.2.1],
   by simp [trialCombLeftPoly, derivative_add,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hL _)).2.2.2,
        basisG2BranchPoly_deriv_eval_reset hL.ne],
   by simp [trialCombRightPoly, derivative_add,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hR _)).2.2.1,
        basisG2BranchPoly_deriv_eval_reset hR.ne', (basisG3RightPoly_deriv_eval hR).1],
   by simp [trialCombRightPoly, derivative_add,
        (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hR _)).2.2.2,
        (basisG3RightPoly_deriv_eval hR).2]⟩

/-- Continuity of `trialCombination V_min V_R V_F N uHat` on `ℝ` when `V_min < V_R < V_F`. -/
theorem continuous_trialCombination {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    Continuous (trialCombination V_min V_R V_F N uHat) :=
  trialCombination_eq_piecewisePoly V_min V_R V_F N uHat ▸
    continuous_piecewisePoly (trialCombPoly_eval_V_R_eq hL hR N uHat)

/-- Continuity of every trial basis function `trialBasis V_min V_R V_F N k` on `ℝ`. -/
theorem continuous_trialBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (k : Fin (2 * N + 3)) :
    Continuous (trialBasis V_min V_R V_F N k) := by
  rw [← trialCombination_single_one]; exact continuous_trialCombination hL hR N _

@[simp] theorem trialCombination_apply_V_min {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (_hR : V_R < V_F) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    trialCombination V_min V_R V_F N uHat V_min = 0 := by
  rw [trialCombination_eq_piecewisePoly, piecewisePoly_of_lt _ _ hL,
    (trialCombLeftPoly_eval hL N uHat).1]
@[simp] theorem trialCombination_apply_V_R {V_min V_R V_F : ℝ} (_hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    trialCombination V_min V_R V_F N uHat V_R = uHat ⟨2 * N, by omega⟩ := by
  rw [trialCombination_eq_piecewisePoly, piecewisePoly_of_ge _ _ le_rfl,
    (trialCombRightPoly_eval hR N uHat).1]
@[simp] theorem trialCombination_apply_V_F {V_min V_R V_F : ℝ} (_hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    trialCombination V_min V_R V_F N uHat V_F = 0 := by
  rw [trialCombination_eq_piecewisePoly, piecewisePoly_of_ge _ _ hR.le,
    (trialCombRightPoly_eval hR N uHat).2]

/-- No nonzero constant function belongs to `trialSpace` (`scheme.tex` line 418: "For the LGM,
the test function space does not contain constants"). -/
theorem const_mem_trialSpace_iff {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (c : ℝ) :
    (fun _ : ℝ ↦ c) ∈ trialSpace V_min V_R V_F N ↔ c = 0 := by
  constructor
  · intro hc
    obtain ⟨uHat, huHat⟩ := (mem_trialSpace_iff_exists_trialCombination V_min V_R V_F N _).1 hc
    have hval := congr_fun huHat V_min
    simpa [trialCombination_apply_V_min hL hR] using hval
  · rintro rfl; exact (trialSpace V_min V_R V_F N).zero_mem

/-- Vanishing left Neumann derivative `∂_v p_N(V_min) = 0` for any trial combination. -/
theorem derivWithin_trialCombination_V_min {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    derivWithin (trialCombination V_min V_R V_F N uHat) (Ici V_min) V_min = 0 := by
  rw [trialCombination_eq_piecewisePoly, derivWithin_piecewisePoly_V_min hL]
  simp [trialCombLeftPoly, derivative_add,
    (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hL _)).2.2.1]

/-- Threshold slope extraction `∂_v p_N(V_F^-) = uHat_{2N+2}` (`scheme.tex` line 188). -/
theorem derivWithin_trialCombination_V_F {V_min V_R V_F : ℝ} (hR : V_R < V_F) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) :
    derivWithin (trialCombination V_min V_R V_F N uHat) (Iic V_F) V_F =
      uHat ⟨2 * N + 2, by omega⟩ := by
  rw [trialCombination_eq_piecewisePoly, derivWithin_piecewisePoly_V_F hR]
  simp [trialCombRightPoly, derivative_add,
    (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hR _)).2.2.2,
    (basisG3RightPoly_deriv_eval hR).2]

/-- Right-sided reset slope `∂_v p_N(V_R^+) = uHat_{2N+1} + uHat_{2N+2}` (Eq. (3.10)). -/
theorem derivWithin_trialCombination_right_V_R {V_min V_R V_F : ℝ} (hR : V_R < V_F) (N : ℕ)
    (uHat : Fin (2 * N + 3) → ℝ) :
    derivWithin (trialCombination V_min V_R V_F N uHat) (Ioi V_R) V_R =
      uHat ⟨2 * N + 1, by omega⟩ + uHat ⟨2 * N + 2, by omega⟩ := by
  rw [trialCombination_eq_piecewisePoly, derivWithin_piecewisePoly_right_V_R]
  simp [trialCombRightPoly, derivative_add,
    (mem_homogPolySubmodule_iff.1 (shenIntervalPoly_mem_homogPolySubmodule hR _)).2.2.1,
    basisG2BranchPoly_deriv_eval_reset hR.ne', (basisG3RightPoly_deriv_eval hR).1]

/-- Left-sided reset slope `∂_v p_N(V_R^-) = uHat_{2N+1}` (Eq. (3.10)). -/
theorem derivWithin_trialCombination_left_V_R {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    derivWithin (trialCombination V_min V_R V_F N uHat) (Iio V_R) V_R =
      uHat ⟨2 * N + 1, by omega⟩ := by
  rw [trialCombination_eq_piecewisePoly,
    derivWithin_piecewisePoly_left_V_R (trialCombPoly_eval_V_R_eq hL hR N uHat)]
  exact (trialCombPoly_deriv_eval hL hR N uHat).2.1

/-- Exact dynamic reset-jump identity `∂_v p_N(V_R^-) = ∂_v p_N(V_R^+) - ∂_v p_N(V_F^-)` for all
trial expansions in `W_N`. -/
theorem derivWithin_trialCombination_jump {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) (uHat : Fin (2 * N + 3) → ℝ) :
    derivWithin (trialCombination V_min V_R V_F N uHat) (Iio V_R) V_R =
      derivWithin (trialCombination V_min V_R V_F N uHat) (Ioi V_R) V_R -
        derivWithin (trialCombination V_min V_R V_F N uHat) (Iic V_F) V_F := by
  rw [derivWithin_trialCombination_left_V_R hL hR, derivWithin_trialCombination_right_V_R hR,
    derivWithin_trialCombination_V_F hR]; ring

/-- Expansion-coefficient firing-rate identities during blow-up (`numerical_test.tex`, Eq. (5.6),
line 195): for any trial trajectory `p_N(v, t) = trialCombination V_min V_R V_F N (uHat t) v` with
non-singular firing-rate denominator `1 + a₁ λ₃(t) > 0` (`λ₃ = uHat_{2N+2}`, `λ₂ = uHat_{2N+1}`),
`λ₃(t) = ∂_v p_N(V_F^-, t) = -N(t) / a(N(t))` and `∂_v p_N(V_R^+, t) = λ₂(t) + λ₃(t)`. -/
theorem trialCombination_firingRate_coeff {V_min V_R V_F a₀ a₁ : ℝ}
    (hR : V_R < V_F) (ha₀ : 0 < a₀) (N : ℕ) (uHat : ℝ → Fin (2 * N + 3) → ℝ) (t : ℝ)
    (hden : 0 < 1 + a₁ * uHat t ⟨2 * N + 2, by omega⟩) :
    let p : ℝ → ℝ → ℝ := fun v s ↦ trialCombination V_min V_R V_F N (uHat s) v
    let N_t : ℝ := firingRate V_F a₀ a₁ p t
    uHat t ⟨2 * N + 2, by omega⟩ = derivWithin (fun v ↦ p v t) (Iic V_F) V_F ∧
      uHat t ⟨2 * N + 2, by omega⟩ = -N_t / diffusionCoeff a₀ a₁ N_t ∧
      derivWithin (fun v ↦ p v t) (Ioi V_R) V_R =
        uHat t ⟨2 * N + 1, by omega⟩ + uHat t ⟨2 * N + 2, by omega⟩ := by
  intro p N_t
  have hslope : derivWithin (fun v ↦ p v t) (Iic V_F) V_F = uHat t ⟨2 * N + 2, by omega⟩ :=
    derivWithin_trialCombination_V_F hR N (uHat t)
  have hNt : N_t = firingRateFromSlope a₀ a₁ (uHat t ⟨2 * N + 2, by omega⟩) := by
    simp only [N_t, firingRate_def, boundarySlopeVF_def, hslope]
  have ha_pos : 0 < diffusionCoeff a₀ a₁ N_t := by
    rw [hNt]; exact diffusionCoeff_firingRateFromSlope_pos ha₀ hden
  have hrel : N_t = -diffusionCoeff a₀ a₁ N_t * uHat t ⟨2 * N + 2, by omega⟩ :=
    (firingRate_eq_iff hden.ne').2 hNt
  refine ⟨hslope.symm, ?_, derivWithin_trialCombination_right_V_R hR N (uHat t)⟩
  exact (eq_div_iff ha_pos.ne').2 (by linarith [hrel])

/-- Continuity of `w1Expansion` when `V_min < V_R < V_F`. -/
theorem continuous_w1Expansion {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (lam₁ lam₂ lam₃ : ℝ) : Continuous (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) :=
  w1Expansion_eq_trialCombination_zero V_min V_R V_F lam₁ lam₂ lam₃ ▸
    continuous_trialCombination hL hR 0 _

@[simp] theorem w1Expansion_apply_V_min {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (lam₁ lam₂ lam₃ : ℝ) : w1Expansion V_min V_R V_F lam₁ lam₂ lam₃ V_min = 0 := by
  simp [w1Expansion_def, hL]
@[simp] theorem w1Expansion_apply_V_R {V_min V_R V_F : ℝ} (hR : V_R < V_F)
    (lam₁ lam₂ lam₃ : ℝ) : w1Expansion V_min V_R V_F lam₁ lam₂ lam₃ V_R = lam₁ := by
  simp [w1Expansion_def, hR]
@[simp] theorem w1Expansion_apply_V_F {V_min V_R V_F : ℝ} (hR : V_R < V_F)
    (lam₁ lam₂ lam₃ : ℝ) : w1Expansion V_min V_R V_F lam₁ lam₂ lam₃ V_F = 0 := by
  simp [w1Expansion_def, hR]

/-- Vanishing left slope of `w1Expansion` at `V_min`. -/
theorem derivWithin_w1Expansion_V_min {V_min V_R V_F : ℝ} (hL : V_min < V_R) (lam₁ lam₂ lam₃ : ℝ) :
    derivWithin (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) (Ici V_min) V_min = 0 := by
  simpa [w1Expansion_eq_trialCombination_zero] using
    derivWithin_trialCombination_V_min (V_F := V_F) hL 0 ![lam₁, lam₂, lam₃]

/-- Left-sided slope of `w1Expansion` at `V_R^-` equals `lam₂` (Eq. (3.10)). -/
theorem derivWithin_w1Expansion_left_V_R {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (lam₁ lam₂ lam₃ : ℝ) :
    derivWithin (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) (Iio V_R) V_R = lam₂ := by
  simpa [w1Expansion_eq_trialCombination_zero] using
    derivWithin_trialCombination_left_V_R hL hR 0 ![lam₁, lam₂, lam₃]

/-- Right-sided slope of `w1Expansion` at `V_R^+` equals `lam₂ + lam₃` (Eq. (3.10)). -/
theorem derivWithin_w1Expansion_right_V_R {V_min V_R V_F : ℝ} (hR : V_R < V_F)
    (lam₁ lam₂ lam₃ : ℝ) :
    derivWithin (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) (Ioi V_R) V_R = lam₂ + lam₃ := by
  simpa [w1Expansion_eq_trialCombination_zero] using
    derivWithin_trialCombination_right_V_R (V_min := V_min) hR 0 ![lam₁, lam₂, lam₃]

/-- Threshold slope of `w1Expansion` at `V_F^-` equals `lam₃` (Eq. (3.10)). -/
theorem derivWithin_w1Expansion_V_F {V_min V_R V_F : ℝ} (hR : V_R < V_F) (lam₁ lam₂ lam₃ : ℝ) :
    derivWithin (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) (Iic V_F) V_F = lam₃ := by
  simpa [w1Expansion_eq_trialCombination_zero] using
    derivWithin_trialCombination_V_F (V_min := V_min) hR 0 ![lam₁, lam₂, lam₃]

/-- Reset jump identity for `w1Expansion` at `V_R`. -/
theorem derivWithin_w1Expansion_jump {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (lam₁ lam₂ lam₃ : ℝ) :
    derivWithin (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) (Iio V_R) V_R =
      derivWithin (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) (Ioi V_R) V_R -
        derivWithin (w1Expansion V_min V_R V_F lam₁ lam₂ lam₃) (Iic V_F) V_F := by
  simpa [w1Expansion_eq_trialCombination_zero] using
    derivWithin_trialCombination_jump hL hR 0 ![lam₁, lam₂, lam₃]

/-- Linear independence of `trialBasis` restricted to `(V_min, V_F)`. -/
theorem linearIndependent_trialBasis_restrict_Ioo {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) :
    LinearIndependent ℝ
      (fun k : Fin (2 * N + 3) ↦ (Ioo V_min V_F).domRestrict (trialBasis V_min V_R V_F N k)) := by
  rw [Fintype.linearIndependent_iff]; intro uHat h0
  have heq : ∀ v ∈ Ioo V_min V_F, trialCombination V_min V_R V_F N uHat v = 0 := fun v hv ↦ by
    simpa [trialCombination, Finset.sum_apply] using congr_fun h0 ⟨v, hv⟩
  have hPL : trialCombLeftPoly V_min V_R N uHat = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hL).mono fun v hv ↦ ?_)
    have hv' := heq v ⟨hv.1, hv.2.trans hR⟩
    rwa [trialCombination_eq_piecewisePoly, piecewisePoly_of_lt _ _ hv.2] at hv'
  have hPR : trialCombRightPoly V_R V_F N uHat = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hR).mono fun v hv ↦ ?_)
    have hv' := heq v ⟨hL.trans hv.1, hv.2⟩
    rwa [trialCombination_eq_piecewisePoly, piecewisePoly_of_ge _ _ hv.1.le] at hv'
  have h_g1 : uHat ⟨2 * N, by omega⟩ = 0 := by
    simpa [(trialCombLeftPoly_eval hL N uHat).2] using congr_arg (Polynomial.eval V_R) hPL
  have h_g2 : uHat ⟨2 * N + 1, by omega⟩ = 0 := by
    have h := congr_arg (fun p : ℝ[X] ↦ p.derivative.eval V_R) hPL
    simpa [(trialCombPoly_deriv_eval hL hR N uHat).2.1] using h
  have h_g3 : uHat ⟨2 * N + 2, by omega⟩ = 0 := by
    have h := congr_arg (fun p : ℝ[X] ↦ p.derivative.eval V_F) hPR
    simpa [(trialCombPoly_deriv_eval hL hR N uHat).2.2.2] using h
  have hSL : ∀ j : Fin N, uHat ⟨j.1, by omega⟩ = 0 :=
    Fintype.linearIndependent_iff.1 (linearIndependent_shenIntervalPoly hL N) _
      (by simpa [trialCombLeftPoly, h_g1, h_g2, Algebra.smul_def] using hPL)
  have hSR : ∀ j : Fin N, uHat ⟨N + j.1, by omega⟩ = 0 :=
    Fintype.linearIndependent_iff.1 (linearIndependent_shenIntervalPoly hR N) _
      (by simpa [trialCombRightPoly, h_g1, h_g2, h_g3, Algebra.smul_def] using hPR)
  intro ⟨v, hv⟩
  by_cases hv1 : v < N
  · exact hSL ⟨v, hv1⟩
  · by_cases hv2 : v < 2 * N
    · simpa [show N + (v - N) = v by omega] using hSR ⟨v - N, by omega⟩
    · rcases (show v = 2 * N ∨ v = 2 * N + 1 ∨ v = 2 * N + 2 by omega) with rfl | rfl | rfl <;>
        assumption

/-- Linear independence of `trialBasis` restricted to `[V_min, V_F]`. -/
theorem linearIndependent_trialBasis_restrict_Icc {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) (N : ℕ) :
    LinearIndependent ℝ
      (fun k : Fin (2 * N + 3) ↦ (Icc V_min V_F).domRestrict (trialBasis V_min V_R V_F N k)) :=
  LinearIndependent.of_comp
    ({ toFun := fun f v ↦ f ⟨v.1, Ioo_subset_Icc_self v.2⟩, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : (Icc V_min V_F → ℝ) →ₗ[ℝ] (Ioo V_min V_F → ℝ))
    (linearIndependent_trialBasis_restrict_Ioo hL hR N)

/-- Linear independence of `trialBasis V_min V_R V_F N` in `ℝ → ℝ`. -/
theorem linearIndependent_trialBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F)
    (N : ℕ) : LinearIndependent ℝ (trialBasis V_min V_R V_F N) :=
  LinearIndependent.of_comp
    ({ toFun := (Ioo V_min V_F).domRestrict, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : (ℝ → ℝ) →ₗ[ℝ] (Ioo V_min V_F → ℝ))
    (linearIndependent_trialBasis_restrict_Ioo hL hR N)

/-- Basis of `trialSpace V_min V_R V_F N` (`W_N`) indexed by `Fin (2 * N + 3)`. -/
def trialSpaceBasis {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) :
    Module.Basis (Fin (2 * N + 3)) ℝ (trialSpace V_min V_R V_F N) :=
  Module.Basis.span (linearIndependent_trialBasis hL hR N)

/-- Dimension `dim W_N = 2N + 3` (`scheme.tex` line 254). -/
theorem finrank_trialSpace {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) (N : ℕ) :
    Module.finrank ℝ (trialSpace V_min V_R V_F N) = 2 * N + 3 := by
  rw [trialSpace_def, finrank_span_eq_card (linearIndependent_trialBasis hL hR N), Fintype.card_fin]

private lemma trialBasis_zero_eq_w1Basis (V_min V_R V_F : ℝ) :
    trialBasis V_min V_R V_F 0 =
      ![basisG1 V_min V_R V_F, basisG2 V_min V_R V_F, basisG3 V_min V_R V_F] := by
  ext i v; fin_cases i <;> simp [trialBasis]

/-- Linear independence of `g₁, g₂, g₃` restricted to `[V_min, V_F]`. -/
theorem linearIndependent_w1Basis_restrict_Icc {V_min V_R V_F : ℝ} (hL : V_min < V_R)
    (hR : V_R < V_F) :
    LinearIndependent ℝ (fun i : Fin 3 ↦
      (Icc V_min V_F).domRestrict
        (![basisG1 V_min V_R V_F, basisG2 V_min V_R V_F, basisG3 V_min V_R V_F] i)) := by
  simpa [trialBasis_zero_eq_w1Basis] using linearIndependent_trialBasis_restrict_Icc hL hR 0

/-- Linear independence of `g₁, g₂, g₃` in `ℝ → ℝ`. -/
theorem linearIndependent_w1Basis {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) :
    LinearIndependent ℝ ![basisG1 V_min V_R V_F, basisG2 V_min V_R V_F, basisG3 V_min V_R V_F] := by
  simpa [trialBasis_zero_eq_w1Basis] using linearIndependent_trialBasis hL hR 0

/-- Dimension `dim W₁ = 3` (`scheme.tex` line 50). -/
theorem finrank_w1Subspace {V_min V_R V_F : ℝ} (hL : V_min < V_R) (hR : V_R < V_F) :
    Module.finrank ℝ (w1Subspace V_min V_R V_F) = 3 := by
  rw [w1Subspace_def, finrank_span_eq_card (linearIndependent_w1Basis hL hR), Fintype.card_fin]

end Papers.arxiv_2305_00275

end
