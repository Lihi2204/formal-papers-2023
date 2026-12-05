module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.PersistenceOfExcitation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Persistent Excitation Equivalences and High-Order Tuner Lyapunov Geometry

Formalization in Lean with standard axioms of the persistent excitation definitions (Section IV.A.3)
and Lyapunov quadratic forms of Sunbochen Tang and Anuradha M. Annaswamy, *Indirect Adaptive
Optimal Control in the Presence of Input Saturation*, `arXiv:2303.06221`:

1. **Persistent excitation definitions, quantifier-order discrepancy, and equivalence**:
   - Integral quadratic persistent excitation `IsPersistentlyExciting` (Definition 1) and
     subinterval-average persistent excitation `IsPersistentlyExcitingSubinterval` (Definition 2),
     together with `isPersistentlyExciting_iff_isContinuousPersistentlyExciting`
     bridging to `Matrix.IsContinuousPersistentlyExciting`.
   - Explicit `Fin 2` witness `printedPEQuantifierOrder_unsat_fin2` showing that quantifying
     `∃ t₂` before `∀ ω` in Definition 2 is unsatisfiable for every interval-integrable signal.
   - Equivalence `isPersistentlyExciting_iff_subinterval_of_lipschitz` (and derivative form
     `isPersistentlyExciting_iff_subinterval`) for Lipschitz regressors.
2. **Matrix Frobenius norms, High-Order Tuner Lyapunov candidate, and block-weighted forms**:
   - Matrix Frobenius inner products and weighted Frobenius norms (`frobInner`, `frobNormSq`,
     `weightedFrobSq`, `blockFrobSq`), combined adaptive state norm `adaptiveErrorNormSq`, and
     High-Order Tuner Lyapunov candidates `hotLyapunov` and `blockHotLyapunov`.

## Main declarations

- `Papers.arxiv_2303_06221.IsPersistentlyExciting`,
  `Papers.arxiv_2303_06221.IsPersistentlyExcitingSubinterval`,
  `Papers.arxiv_2303_06221.isPersistentlyExciting_iff_isContinuousPersistentlyExciting`,
  `Papers.arxiv_2303_06221.printedPEQuantifierOrder_unsat_fin2`,
  `Papers.arxiv_2303_06221.not_printedPEQuantifierOrder_pe_fin2`,
  `Papers.arxiv_2303_06221.isPersistentlyExciting_iff_subinterval_of_lipschitz`,
  `Papers.arxiv_2303_06221.isPersistentlyExciting_iff_subinterval`.
- `Papers.arxiv_2303_06221.frobInner`, `Papers.arxiv_2303_06221.frobNormSq`,
  `Papers.arxiv_2303_06221.weightedFrobSq`, `Papers.arxiv_2303_06221.blockFrobSq`,
  `Papers.arxiv_2303_06221.blockFrobSq_nonneg`,
  `Papers.arxiv_2303_06221.blockFrobSq_masked_bounds`,
  `Papers.arxiv_2303_06221.outerVec`, `Papers.arxiv_2303_06221.matrixRow`,
  `Papers.arxiv_2303_06221.adaptiveErrorNormSq`, `Papers.arxiv_2303_06221.hotLyapunov`,
  `Papers.arxiv_2303_06221.blockHotLyapunov`,
  `Papers.arxiv_2303_06221.blockHotLyapunov_nonneg`,
  `Papers.arxiv_2303_06221.blockHotLyapunov_masked_bounds`.

## Source correspondence

Anchored to `main.tex` (lines 312–322 and 389–405):
- Definition 1, Definition 2, `\label{equ:PE}`: `IsPersistentlyExciting`,
  `IsPersistentlyExcitingSubinterval`, `printedPEQuantifierOrder_unsat_fin2`,
  `isPersistentlyExciting_iff_subinterval_of_lipschitz`, `isPersistentlyExciting_iff_subinterval`.

## Formalization notes

In `main.tex` (line 400), Definition 2 quantifies `∃ t₂` before
`∀ ω` (`‖ω‖ = 1`), which is unsatisfiable in dimension `≥ 2`
(`printedPEQuantifierOrder_unsat_fin2`); `IsPersistentlyExcitingSubinterval` restores the standard
`∀ ω, ‖ω‖ = 1 → ∃ t₂` order.
-/

public section

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace

namespace Optimization

/-- Matrix-weighted inner product `⟪u, R v⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def weightedInner {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪u, R.toEuclideanLin v⟫_ℝ

/-- Definitional unfolding of `weightedInner`. -/
theorem weightedInner_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInner R u v = ⟪u, R.toEuclideanLin v⟫_ℝ := rfl

/-- Adjointness of `Matrix.toEuclideanLin` with respect to matrix transpose. -/
theorem isAdjointPair_toEuclideanLin_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetry of `weightedInner` for symmetric matrices. -/
theorem weightedInner_symm {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = R)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInner R u v = weightedInner R v u := by
  rw [weightedInner_def, weightedInner_def, real_inner_comm,
    isAdjointPair_toEuclideanLin_transpose, hR]

/-- Negation in the second argument of `weightedInner`. -/
theorem weightedInner_neg_right {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInner R u (-v) = -weightedInner R u v := by
  simp [weightedInner_def]

/-- Scalar multiplication in the second argument of `weightedInner`. -/
theorem weightedInner_smul_right {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInner R u (c • v) = c * weightedInner R u v := by
  simp [weightedInner_def, real_inner_smul_right]

/-- Subtraction in the first argument of `weightedInner`. -/
theorem weightedInner_sub_left {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    weightedInner R (u - v) w = weightedInner R u w - weightedInner R v w := by
  simp [weightedInner_def, inner_sub_left]

/-- Right inverse cancellation for `weightedInner` when `R` is invertible. -/
theorem weightedInner_inv_cancel_right {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedInner R u (R⁻¹.toEuclideanLin v) = ⟪u, v⟫_ℝ := by
  rw [weightedInner_def]
  have hmul : R.toEuclideanLin (R⁻¹.toEuclideanLin v) = (R * R⁻¹).toEuclideanLin v := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmul, Matrix.mul_nonsing_inv R hR, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Matrix-weighted squared norm `⟪u, R u⟫_ℝ` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def weightedNormSq {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪u, R.toEuclideanLin u⟫_ℝ

/-- Definitional unfolding of `weightedNormSq`. -/
theorem weightedNormSq_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq R u = ⟪u, R.toEuclideanLin u⟫_ℝ := rfl

/-- Explicit double-sum expansion of `weightedNormSq`. -/
theorem weightedNormSq_eq_sum {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq R u = ∑ i : Fin n, ∑ j : Fin n, u i * R i j * u j := by
  simp only [weightedNormSq_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `weightedNormSq` for positive semidefinite matrices. -/
theorem weightedNormSq_nonneg {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosSemidef)
    (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedNormSq R u := by
  have h := hR.dotProduct_mulVec_nonneg u.ofLp
  simpa [weightedNormSq_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, star_trivial, mul_comm] using h

/-- Strict positivity of `weightedNormSq` for positive definite matrices and nonzero vectors. -/
theorem weightedNormSq_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    0 < weightedNormSq R u := by
  have hu' : u.ofLp ≠ 0 := fun h ↦ hu (by ext i; exact congrFun h i)
  have h := hR.dotProduct_mulVec_pos hu'
  simpa [weightedNormSq_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, star_trivial, mul_comm] using h

/-- `weightedNormSq R 0 = 0`. -/
@[simp]
theorem weightedNormSq_zero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    weightedNormSq R 0 = 0 := by
  simp [weightedNormSq_def]

/-- `weightedNormSq R (-u) = weightedNormSq R u`. -/
@[simp]
theorem weightedNormSq_neg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq R (-u) = weightedNormSq R u := by
  simp [weightedNormSq_def]

/-- Quadratic scaling `weightedNormSq R (c • u) = c ^ 2 * weightedNormSq R u`. -/
theorem weightedNormSq_smul {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq R (c • u) = c ^ 2 * weightedNormSq R u := by
  simp only [weightedNormSq_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `weightedNormSq 1 u = ‖u‖ ^ 2`. -/
@[simp]
theorem weightedNormSq_one {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq (1 : Matrix (Fin n) (Fin n) ℝ) u = ‖u‖ ^ 2 := by
  simp [weightedNormSq_def, Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- `weightedNormSq 0 u = 0`. -/
@[simp]
theorem weightedNormSq_zero_matrix {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq (0 : Matrix (Fin n) (Fin n) ℝ) u = 0 := by
  simp [weightedNormSq_def]

/-- Linear scaling in the matrix argument of `weightedNormSq`. -/
theorem weightedNormSq_smul_matrix {n : ℕ} (c : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq (c • R) u = c * weightedNormSq R u := by
  simp [weightedNormSq_def, Matrix.toEuclideanLin, map_smul, real_inner_smul_right]

/-- Subtraction in the matrix argument of `weightedNormSq`. -/
theorem weightedNormSq_sub_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq (A - B) u = weightedNormSq A u - weightedNormSq B u := by
  simp [weightedNormSq_def, Matrix.toEuclideanLin, map_sub, inner_sub_right]

/-- Expansion of `weightedNormSq R (u + v)` for symmetric `R`. -/
theorem weightedNormSq_add_eq {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = R)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq R (u + v) =
      weightedNormSq R u + 2 * weightedInner R u v + weightedNormSq R v := by
  have hsym := weightedInner_symm hR v u
  simp only [weightedNormSq_def, map_add, inner_add_left, inner_add_right]
  change weightedInner R u u + weightedInner R v u +
      (weightedInner R u v + weightedInner R v v) =
      weightedInner R u u + 2 * weightedInner R u v + weightedInner R v v
  rw [hsym]; ring

/-- Expansion of `weightedNormSq R (u - v)` for symmetric `R`. -/
theorem weightedNormSq_sub_eq {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = R)
    (u v : EuclideanSpace ℝ (Fin n)) :
    weightedNormSq R (u - v) =
      weightedNormSq R u - 2 * weightedInner R u v + weightedNormSq R v := by
  rw [sub_eq_add_neg, weightedNormSq_add_eq hR, weightedInner_neg_right, weightedNormSq_neg]
  ring

/-- Matrix-weighted metric projection of `u` onto `C` with respect to `R`. -/
noncomputable def weightedProj {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (R : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if u ∈ C then u else
    if h : ∃ p ∈ C, ∀ y ∈ C, weightedNormSq R (u - p) ≤ weightedNormSq R (u - y) then
      h.choose
    else u

/-- Points already in `C` are fixed by `weightedProj C R`. -/
theorem weightedProj_eq_self {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Matrix (Fin n) (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ C) :
    weightedProj C R u = u := by
  classical
  simp [weightedProj, hu]

private lemma exists_weightedNormSq_lower_bound {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ weightedNormSq R v := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ weightedNormSq R v) := by
      have hlin : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ R.toEuclideanLin v) :=
        R.toEuclideanLin.continuous_of_finiteDimensional
      exact continuous_id.inner hlin
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, ?_⟩
      simp
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hsphere_ne
        hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀_mem
      norm_num at hu₀_mem
    refine ⟨weightedNormSq R u₀, weightedNormSq_pos hR hu₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hv_pos.ne']
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hv_pos.ne']
      calc weightedNormSq R u₀ * ‖v‖ ^ 2
          ≤ weightedNormSq R w * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hu₀_min hw_mem) (sq_nonneg ‖v‖)
        _ = ‖v‖ ^ 2 * weightedNormSq R w := mul_comm _ _
        _ = weightedNormSq R v := by conv_rhs => rw [hv_eq, weightedNormSq_smul]

private lemma exists_weightedProj_min {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Matrix (Fin n) (Fin n) ℝ} (hCne : C.Nonempty) (hCcl : IsClosed C) (hR : R.PosDef)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∃ p ∈ C, ∀ y ∈ C, weightedNormSq R (u - p) ≤ weightedNormSq R (u - y) := by
  obtain ⟨y₀, hy₀⟩ := hCne
  obtain ⟨c, hc_pos, hc_le⟩ := exists_weightedNormSq_lower_bound hR
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ weightedNormSq R (u - y)
  have hf_cont : Continuous f := by
    have hsub : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ u - y) :=
      continuous_const.sub continuous_id
    have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ R.toEuclideanLin (u - y)) :=
      R.toEuclideanLin.continuous_of_finiteDimensional.comp hsub
    exact hsub.inner hlin
  let S : Set (EuclideanSpace ℝ (Fin n)) := C ∩ {y | f y ≤ f y₀}
  have hS_ne : S.Nonempty := ⟨y₀, hy₀, show f y₀ ≤ f y₀ from le_rfl⟩
  have hS_cl : IsClosed S := hCcl.inter (isClosed_le hf_cont continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall u]
    refine ⟨Real.sqrt (f y₀ / c), fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have h1 : c * ‖u - y‖ ^ 2 ≤ f y₀ := (hc_le (u - y)).trans hy.2
    have h2 : ‖u - y‖ ^ 2 ≤ f y₀ / c := (le_div_iff₀' hc_pos).mpr h1
    exact Real.le_sqrt_of_sq_le h2
  have hS_cpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_cl hS_bdd
  obtain ⟨p, hpS, hpmin⟩ := hS_cpt.exists_isMinOn hS_ne hf_cont.continuousOn
  refine ⟨p, hpS.1, fun y hy ↦ ?_⟩
  by_cases hfy : f y ≤ f y₀
  · exact hpmin ⟨hy, hfy⟩
  · exact hpS.2.trans (le_of_not_ge hfy)

/-- Membership of `weightedProj C R u` in `C`. -/
theorem weightedProj_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Matrix (Fin n) (Fin n) ℝ} (hCne : C.Nonempty) (hCcl : IsClosed C) (_hCcvx : Convex ℝ C)
    (hR : R.PosDef) (u : EuclideanSpace ℝ (Fin n)) :
    weightedProj C R u ∈ C := by
  classical
  by_cases hu : u ∈ C
  · simp [weightedProj, hu]
  · have hex := exists_weightedProj_min hCne hCcl hR u
    simp only [weightedProj, hu, ↓reduceIte, hex, ↓reduceDIte]
    exact hex.choose_spec.1

/-- Minimality of `weightedProj C R u` for `y ↦ weightedNormSq R (u - y)` on `C`. -/
theorem weightedNormSq_sub_weightedProj_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Matrix (Fin n) (Fin n) ℝ} (hCne : C.Nonempty) (hCcl : IsClosed C) (_hCcvx : Convex ℝ C)
    (hR : R.PosDef) (u : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C) :
    weightedNormSq R (u - weightedProj C R u) ≤ weightedNormSq R (u - y) := by
  classical
  by_cases hu : u ∈ C
  · simp only [weightedProj, hu, ↓reduceIte, sub_self, weightedNormSq_zero]
    exact weightedNormSq_nonneg hR.posSemidef (u - y)
  · have hex := exists_weightedProj_min hCne hCcl hR u
    simp only [weightedProj, hu, ↓reduceIte, hex, ↓reduceDIte]
    exact hex.choose_spec.2 y hy

private lemma weightedProj_vi_iff_isMinOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Matrix (Fin n) (Fin n) ℝ} (hCcvx : Convex ℝ C) (hR : R.PosDef)
    {u p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ C) :
    (∀ y ∈ C, weightedInner R (u - p) (y - p) ≤ 0) ↔
      (∀ y ∈ C, weightedNormSq R (u - p) ≤ weightedNormSq R (u - y)) := by
  have hRs : Rᵀ = R := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  constructor
  · intro hvi y hy
    have hrew : u - y = (u - p) - (y - p) := by abel
    rw [hrew, weightedNormSq_sub_eq hRs (u - p) (y - p)]
    linarith [hvi y hy, weightedNormSq_nonneg hR.posSemidef (y - p)]
  · intro hmin y hy
    by_contra hpos
    push Not at hpos
    have hnorm_pos : 0 < weightedNormSq R (y - p) := by
      refine weightedNormSq_pos hR fun h0 ↦ ?_
      have hinner0 : weightedInner R (u - p) (y - p) = 0 := by simp [h0, weightedInner_def]
      linarith
    let t : ℝ := min 1 (weightedInner R (u - p) (y - p) / weightedNormSq R (y - p))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hpos hnorm_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_q : t ≤ weightedInner R (u - p) (y - p) / weightedNormSq R (y - p) :=
      min_le_right _ _
    have hcomb_mem : (1 - t) • p + t • y ∈ C := hCcvx hp hy (by linarith) ht_pos.le (by ring)
    have hcomb_eq : u - ((1 - t) • p + t • y) = (u - p) - t • (y - p) := by
      module
    have hle := hmin _ hcomb_mem
    rw [hcomb_eq, weightedNormSq_sub_eq hRs (u - p) (t • (y - p)),
      weightedInner_smul_right, weightedNormSq_smul] at hle
    have hprod : t * weightedNormSq R (y - p) ≤ weightedInner R (u - p) (y - p) :=
      (le_div_iff₀ hnorm_pos).mp ht_le_q
    nlinarith

/-- Uniqueness of the `R`-weighted minimizer on a closed convex set `C`. -/
theorem eq_weightedProj_of_isMinOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Matrix (Fin n) (Fin n) ℝ} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcvx : Convex ℝ C)
    (hR : R.PosDef) {u p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ C)
    (hmin : ∀ y ∈ C, weightedNormSq R (u - p) ≤ weightedNormSq R (u - y)) :
    p = weightedProj C R u := by
  have hRs : Rᵀ = R := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  set q := weightedProj C R u
  have hq_mem : q ∈ C := weightedProj_mem hCne hCcl hCcvx hR u
  have hvi_p := (weightedProj_vi_iff_isMinOn hCcvx hR hp).mpr hmin q hq_mem
  have hvi_q := (weightedProj_vi_iff_isMinOn hCcvx hR hq_mem).mpr
    (fun y hy ↦ weightedNormSq_sub_weightedProj_le hCne hCcl hCcvx hR u hy) p hp
  have hdiff : weightedNormSq R (p - q) ≤ 0 := by
    have h1 : weightedInner R (p - q) (p - q) =
        weightedInner R (u - q) (p - q) - weightedInner R (u - p) (p - q) := by
      have : p - q = (u - q) - (u - p) := by abel
      rw [this, weightedInner_sub_left]
    have h2 : weightedInner R (u - p) (p - q) = -weightedInner R (u - p) (q - p) := by
      rw [← neg_sub q p, weightedInner_neg_right]
    change weightedInner R (p - q) (p - q) ≤ 0
    rw [h1, h2]
    linarith
  by_contra hne
  have hpos := weightedNormSq_pos hR (sub_ne_zero.mpr hne)
  linarith

/-- Variational inequality characterization of `weightedProj C R u`. -/
theorem eq_weightedProj_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {R : Matrix (Fin n) (Fin n) ℝ} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCcvx : Convex ℝ C)
    (hR : R.PosDef) {u p : EuclideanSpace ℝ (Fin n)} :
    p = weightedProj C R u ↔ p ∈ C ∧ ∀ y ∈ C, weightedInner R (u - p) (y - p) ≤ 0 := by
  constructor
  · rintro rfl
    have hmem := weightedProj_mem hCne hCcl hCcvx hR u
    refine ⟨hmem, (weightedProj_vi_iff_isMinOn hCcvx hR hmem).mpr fun y hy ↦ ?_⟩
    exact weightedNormSq_sub_weightedProj_le hCne hCcl hCcvx hR u hy
  · rintro ⟨hp, hvi⟩
    exact eq_weightedProj_of_isMinOn hCne hCcl hCcvx hR hp
      ((weightedProj_vi_iff_isMinOn hCcvx hR hp).mp hvi)

end Optimization

namespace Papers.arxiv_2303_06221

/-! ### Part 1: Persistent Excitation Definitions, Quantifier Order, and Equivalence -/

/-- Persistent excitation (integral quadratic form, Definition 1): `Φ` is uniformly bounded on
`[t₀, ∞)` and there exist `T > 0` and `α > 0` such that
`α * ‖ω‖ ^ 2 ≤ ∫ τ in t..(t + T), ⟪Φ τ, ω⟫_ℝ ^ 2` for all `t ≥ t₀` and all `ω`. -/
def IsPersistentlyExciting {m : ℕ} (t₀ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ M > 0, (∀ t ≥ t₀, ‖Φ t‖ ≤ M) ∧
    ∃ T > 0, ∃ α > 0, ∀ t ≥ t₀, ∀ ω : EuclideanSpace ℝ (Fin m),
      α * ‖ω‖ ^ 2 ≤ ∫ τ in t..(t + T), ⟪Φ τ, ω⟫_ℝ ^ 2

/-- Definitional unfolding of `IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def {m : ℕ} (t₀ : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsPersistentlyExciting t₀ Φ ↔
      ∃ M > 0, (∀ t ≥ t₀, ‖Φ t‖ ≤ M) ∧
        ∃ T > 0, ∃ α > 0, ∀ t ≥ t₀, ∀ ω : EuclideanSpace ℝ (Fin m),
          α * ‖ω‖ ^ 2 ≤ ∫ τ in t..(t + T), ⟪Φ τ, ω⟫_ℝ ^ 2 :=
  Iff.rfl

/-- Bridge between `IsPersistentlyExciting t₀ Φ` and `PaperLib`'s canonical
`Matrix.IsContinuousPersistentlyExciting` on `[0, ∞)`. -/
theorem isPersistentlyExciting_iff_isContinuousPersistentlyExciting {m : ℕ} (t₀ : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsPersistentlyExciting t₀ Φ ↔
      (∃ M > 0, ∀ t ≥ t₀, ‖Φ t‖ ≤ M) ∧
        ∃ α₀ > 0, ∃ T₀ > 0,
          Matrix.IsContinuousPersistentlyExciting (fun τ i ↦ (Φ (t₀ + τ)) i) α₀ T₀ := by
  have hinner : ∀ (u : EuclideanSpace ℝ (Fin m)) (v : Fin m → ℝ),
      ⟪u, WithLp.toLp 2 v⟫_ℝ = (fun i ↦ u i) ⬝ᵥ v := fun u v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnorm : ∀ v : Fin m → ℝ,
      v ⬝ᵥ v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ ^ 2 := fun v ↦
    (hinner (WithLp.toLp 2 v) v).symm.trans (real_inner_self_eq_norm_sq _)
  have hint_shift : ∀ s T : ℝ, ∀ ω : EuclideanSpace ℝ (Fin m),
      ∫ τ in s..(s + T), ⟪Φ (t₀ + τ), ω⟫_ℝ ^ 2 =
        ∫ u in (t₀ + s)..(t₀ + s + T), ⟪Φ u, ω⟫_ℝ ^ 2 := fun s T ω ↦ by
    rw [add_assoc t₀ s T]
    exact intervalIntegral.integral_comp_add_left (fun u ↦ ⟪Φ u, ω⟫_ℝ ^ 2) t₀
  constructor
  · rintro ⟨M, hM, hbound, T, hT, α, hα, hpe⟩
    refine ⟨⟨M, hM, hbound⟩, α / T, div_pos hα hT, T, hT,
      div_pos hα hT, hT, fun s hs v ↦ ?_⟩
    set ω : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
    have hcongr : (fun τ : ℝ ↦ ((fun i ↦ (Φ (t₀ + τ)) i) ⬝ᵥ v) ^ 2) =
        fun τ ↦ ⟪Φ (t₀ + τ), ω⟫_ℝ ^ 2 := funext fun τ ↦ by rw [hinner]
    rw [hcongr, hint_shift s T ω, hnorm v]
    have hpe' := hpe (t₀ + s) (by linarith) ω
    have hcoef : (α / T) * T * ‖ω‖ ^ 2 = α * ‖ω‖ ^ 2 := by
      field_simp [hT.ne']
    linarith
  · rintro ⟨⟨M, hM, hbound⟩, α₀, hα₀, T₀, hT₀, _, _, hpe⟩
    refine ⟨M, hM, hbound, T₀, hT₀, α₀ * T₀, mul_pos hα₀ hT₀, fun t ht ω ↦ ?_⟩
    set v : Fin m → ℝ := fun i ↦ ω i
    have hω_eq : WithLp.toLp 2 v = ω := rfl
    have hpe' := hpe (t - t₀) (sub_nonneg.mpr ht) v
    have hcongr : (fun τ : ℝ ↦ ((fun i ↦ (Φ (t₀ + τ)) i) ⬝ᵥ v) ^ 2) =
        fun τ ↦ ⟪Φ (t₀ + τ), ω⟫_ℝ ^ 2 := funext fun τ ↦ by
      rw [← hω_eq, hinner (Φ (t₀ + τ)) v]
    rw [hcongr, hint_shift (t - t₀) T₀ ω, show t₀ + (t - t₀) = t by ring, hnorm v, hω_eq] at hpe'
    exact hpe'

/-- Persistent excitation (subinterval average, Definition 2): `Φ` is uniformly
bounded on `[t₀, ∞)` and there exist `T > 0`, `ε > 0`, and `δ₀ ∈ (0, T]` such that for every
`t ≥ t₀` and every unit vector `ω`, there exists `t₂ ∈ [t, t + T - δ₀]` with
`ε ≤ (1 / T) * |∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ|`. -/
def IsPersistentlyExcitingSubinterval {m : ℕ} (t₀ : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ M > 0, (∀ t ≥ t₀, ‖Φ t‖ ≤ M) ∧
    ∃ T > 0, ∃ ε > 0, ∃ δ₀ > 0, δ₀ ≤ T ∧
      ∀ t ≥ t₀, ∀ ω : EuclideanSpace ℝ (Fin m), ‖ω‖ = 1 →
        ∃ t₂ ∈ Icc t (t + T - δ₀), ε ≤ (1 / T) * |∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ|

/-- Definitional unfolding of `IsPersistentlyExcitingSubinterval`. -/
theorem isPersistentlyExcitingSubinterval_def {m : ℕ} (t₀ : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsPersistentlyExcitingSubinterval t₀ Φ ↔
      ∃ M > 0, (∀ t ≥ t₀, ‖Φ t‖ ≤ M) ∧
        ∃ T > 0, ∃ ε > 0, ∃ δ₀ > 0, δ₀ ≤ T ∧
          ∀ t ≥ t₀, ∀ ω : EuclideanSpace ℝ (Fin m), ‖ω‖ = 1 →
            ∃ t₂ ∈ Icc t (t + T - δ₀), ε ≤ (1 / T) * |∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ| :=
  Iff.rfl

/-- Statement-discrepancy witness on `Fin 2`: quantifying `∃ t₂` before `∀ ω` (`‖ω‖ = 1`) in
Definition 2 is unsatisfiable for every interval-integrable signal
`Φ : ℝ → EuclideanSpace ℝ (Fin 2)` and every `t₂, δ₀ : ℝ`, because there always exists a unit
vector `ω` orthogonal to `∫ τ in t₂..(t₂ + δ₀), Φ τ`. -/
theorem printedPEQuantifierOrder_unsat_fin2 (Φ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₂ δ₀ : ℝ)
    (hint : IntervalIntegrable Φ volume t₂ (t₂ + δ₀)) :
    ∃ ω : EuclideanSpace ℝ (Fin 2), ‖ω‖ = 1 ∧ ∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ = 0 := by
  set v : EuclideanSpace ℝ (Fin 2) := ∫ τ in t₂..(t₂ + δ₀), Φ τ
  have hcomm : ∀ ω : EuclideanSpace ℝ (Fin 2),
      ∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ = ⟪v, ω⟫_ℝ := fun ω ↦ by
    simpa [v, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ ω).intervalIntegral_comp_comm hint
  by_cases hv : v = 0
  · refine ⟨!₂[(1 : ℝ), 0], ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    · rw [hcomm, hv, inner_zero_left]
  · set w : EuclideanSpace ℝ (Fin 2) := !₂[-v 1, v 0]
    have hw_norm : ‖w‖ = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]; ring
    have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact norm_pos_iff.mpr hv
    refine ⟨(‖w‖)⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    · rw [hcomm, real_inner_smul_right]
      have horth : ⟪v, w⟫_ℝ = 0 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [horth, mul_zero]

private noncomputable def smoothBump0 (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) (1 / 2) then t ^ 2 * (1 / 2 - t) ^ 2 else 0

private noncomputable def smoothBump1 (t : ℝ) : ℝ :=
  if t ∈ Icc (1 / 2 : ℝ) 1 then (t - 1 / 2) ^ 2 * (1 - t) ^ 2 else 0

private lemma lipschitz_smoothBump0 : ∀ s₁ s₂ : ℝ, |smoothBump0 s₂ - smoothBump0 s₁| ≤
    |s₂ - s₁| := by
  have hp : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ y ∈ Icc (0 : ℝ) (1 / 2),
      |x ^ 2 * (1 / 2 - x) ^ 2 - y ^ 2 * (1 / 2 - y) ^ 2| ≤ |x - y| := fun x hx y hy ↦ by
    have h1 : |x ^ 2 - y ^ 2| ≤ |x - y| := by
      rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
      exact (mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
        (abs_nonneg _)).trans_eq (one_mul _)
    have h2 : |(1 / 2 - x) ^ 2 - (1 / 2 - y) ^ 2| ≤ |x - y| := by
      rw [show (1 / 2 - x) ^ 2 - (1 / 2 - y) ^ 2 = -(1 - x - y) * (x - y) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩)
        (abs_nonneg _)).trans_eq (one_mul _)
    have hx_sq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hy_sq : (1 / 2 - y) ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
    calc |x ^ 2 * (1 / 2 - x) ^ 2 - y ^ 2 * (1 / 2 - y) ^ 2|
        = |x ^ 2 * ((1 / 2 - x) ^ 2 - (1 / 2 - y) ^ 2) +
            (x ^ 2 - y ^ 2) * (1 / 2 - y) ^ 2| := by ring_nf
      _ ≤ |x ^ 2 * ((1 / 2 - x) ^ 2 - (1 / 2 - y) ^ 2)| +
            |(x ^ 2 - y ^ 2) * (1 / 2 - y) ^ 2| := abs_add_le _ _
      _ = x ^ 2 * |(1 / 2 - x) ^ 2 - (1 / 2 - y) ^ 2| +
            |x ^ 2 - y ^ 2| * (1 / 2 - y) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg (1 / 2 - y))]
      _ ≤ (1 / 4) * |x - y| + |x - y| * (1 / 4) := by gcongr
      _ ≤ |x - y| := by linarith [abs_nonneg (x - y)]
  have h0 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ z ∉ Icc (0 : ℝ) (1 / 2),
      |x ^ 2 * (1 / 2 - x) ^ 2| ≤ |x - z| := fun x hx z hz ↦ by
    simp only [mem_Icc, not_and_or, not_le] at hz
    rcases hz with hz0 | hz1
    · have hzx : x ≤ |x - z| := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith
      have h1 : x * (1 / 2 - x) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      calc |x ^ 2 * (1 / 2 - x) ^ 2| = x * (x * (1 / 2 - x) ^ 2) := by
            rw [abs_of_nonneg (by positivity)]; ring
        _ ≤ x * 1 := mul_le_mul_of_nonneg_left h1 hx.1
        _ ≤ |x - z| := by linarith
    · have hzx : 1 / 2 - x ≤ |x - z| := by rw [abs_of_neg (by linarith [hx.2])]; linarith
      have h1 : x ^ 2 * (1 / 2 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
      calc |x ^ 2 * (1 / 2 - x) ^ 2| = (1 / 2 - x) * (x ^ 2 * (1 / 2 - x)) := by
            rw [abs_of_nonneg (by positivity)]; ring
        _ ≤ (1 / 2 - x) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith [hx.2])
        _ ≤ |x - z| := by linarith
  intro s₁ s₂; dsimp only [smoothBump0]
  split_ifs with h1 h2 h3
  · exact hp s₂ h1 s₁ h2
  · rw [sub_zero]; exact h0 s₂ h1 s₁ h2
  · rw [zero_sub, abs_neg, abs_sub_comm]; exact h0 s₁ h3 s₂ h1
  · simp

private lemma smoothBump1_eq_shift (t : ℝ) : smoothBump1 t = smoothBump0 (t - 1 / 2) := by
  dsimp only [smoothBump1, smoothBump0]
  have hmem : t ∈ Icc (1 / 2 : ℝ) 1 ↔ t - 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) := by
    simp only [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  split_ifs with h1 h2 h3
  · ring
  · exact absurd (hmem.mp h1) h2
  · exact absurd (hmem.mpr h3) h1
  · rfl

private lemma integral_smoothBump0 : (∫ τ in (0 : ℝ)..(1 / 2), smoothBump0 τ) = 1 / 960 := by
  have hcongr : ∫ τ in (0 : ℝ)..(1 / 2), smoothBump0 τ =
      ∫ τ in (0 : ℝ)..(1 / 2), τ ^ 2 * (1 / 2 - τ) ^ 2 :=
    intervalIntegral.integral_congr fun τ hτ ↦
      ite_eq_left_iff.mpr fun hnot ↦
        absurd (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hτ) hnot
  rw [hcongr]
  have hprim : ∀ τ ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ ↦ x ^ 5 / 5 - x ^ 4 / 4 + x ^ 3 / 12)
        (τ ^ 2 * (1 / 2 - τ) ^ 2) τ := fun τ _ ↦
    ((((hasDerivAt_id τ).pow 5).div_const 5).sub (((hasDerivAt_id τ).pow 4).div_const 4)).add
      (((hasDerivAt_id τ).pow 3).div_const 12) |>.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))]; norm_num

private lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ τ in a..b, f τ) ^ 2 ≤ (b - a) * ∫ τ in a..b, f τ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, le_refl]
  · have hlen : 0 < b - a := sub_pos.mpr hlt
    set c : ℝ := (∫ τ in a..b, f τ) / (b - a)
    have hint1 := hf.intervalIntegrable_of_Icc (μ := volume) hab
    have hint2 : IntervalIntegrable (fun τ ↦ f τ ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
    have hnonneg : 0 ≤ ∫ τ in a..b, (f τ ^ 2 - 2 * c * f τ + c ^ 2) := by
      have h0 : 0 ≤ ∫ τ in a..b, (f τ - c) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun τ _ ↦ sq_nonneg (f τ - c)
      have heq : (fun τ ↦ f τ ^ 2 - 2 * c * f τ + c ^ 2) = fun τ ↦ (f τ - c) ^ 2 := by
        ext τ; ring
      rwa [heq]
    rw [intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul] at hnonneg
    have hsq : (∫ τ in a..b, f τ) ^ 2 = c ^ 2 * (b - a) ^ 2 := by
      rw [← div_mul_cancel₀ (∫ τ in a..b, f τ) hlen.ne']; ring
    have hc_mul : c * (∫ τ in a..b, f τ) = c ^ 2 * (b - a) := by
      rw [← div_mul_cancel₀ (∫ τ in a..b, f τ) hlen.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hnonneg hlen.le
    nlinarith [hc_mul, hsq]

private lemma continuousOn_of_lipschitz_Ici {m : ℕ} {t₀ L : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin m)} (hL : 0 ≤ L)
    (hΦ : ∀ s₁ ≥ t₀, ∀ s₂ ≥ t₀, ‖Φ s₂ - Φ s₁‖ ≤ L * |s₂ - s₁|) :
    ContinuousOn Φ (Ici t₀) :=
  Metric.continuousOn_iff.mpr fun x hx ε hε ↦ by
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have h1 := hΦ x hx y hy
    have hlt : |y - x| < ε / (L + 1) := by rwa [Real.norm_eq_abs] at hdist
    calc ‖Φ y - Φ x‖ ≤ L * |y - x| := h1
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma isPersistentlyExciting_of_subinterval_lip {m : ℕ} {t₀ L : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin m)} (hL : 0 ≤ L)
    (hΦ : ∀ s₁ ≥ t₀, ∀ s₂ ≥ t₀, ‖Φ s₂ - Φ s₁‖ ≤ L * |s₂ - s₁|)
    (hsub : IsPersistentlyExcitingSubinterval t₀ Φ) :
    IsPersistentlyExciting t₀ Φ := by
  have hcont : ContinuousOn Φ (Ici t₀) := continuousOn_of_lipschitz_Ici hL hΦ
  obtain ⟨M, hM, hbound, T, hT, ε, hε, δ₀, hδ₀_pos, hδ₀_le, hpe⟩ := hsub
  refine ⟨M, hM, hbound, T, hT, ε ^ 2 * T, by positivity, fun t ht ω ↦ ?_⟩
  by_cases hω : ω = 0
  · simp [hω]
  · have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    set u : EuclideanSpace ℝ (Fin m) := (‖ω‖)⁻¹ • ω
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le), inv_mul_cancel₀ hω_pos.ne']
    obtain ⟨t₂, ht₂, havg⟩ := hpe t ht u hu_norm
    have hsub_Icc : Icc t₂ (t₂ + δ₀) ⊆ Icc t (t + T) := fun τ hτ ↦
      ⟨ht₂.1.trans hτ.1, hτ.2.trans (by linarith [ht₂.2])⟩
    have hg_cont : ContinuousOn (fun τ ↦ ⟪Φ τ, u⟫_ℝ) (Icc t (t + T)) :=
      (hcont.mono fun (τ : ℝ) (hτ : τ ∈ Icc t (t + T)) ↦ ht.trans hτ.1).inner
        continuousOn_const
    have hcs := sq_intervalIntegral_le (by linarith : t₂ ≤ t₂ + δ₀) (hg_cont.mono hsub_Icc)
    rw [show t₂ + δ₀ - t₂ = δ₀ by ring] at hcs
    have hmono : ∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, u⟫_ℝ ^ 2 ≤ ∫ τ in t..(t + T), ⟪Φ τ, u⟫_ℝ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set
        (((hg_cont.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Ioc_subset_Ioc ht₂.1 (by linarith [ht₂.2])).eventuallySubset
    have habs_ge : ε * T ≤ |∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, u⟫_ℝ| := by
      have h1 := mul_le_mul_of_nonneg_right havg hT.le
      rw [show ((1 / T) * |∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, u⟫_ℝ|) * T =
        |∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, u⟫_ℝ| by field_simp [hT.ne']] at h1; exact h1
    have hsq_ge : ε ^ 2 * T ^ 2 ≤ (∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, u⟫_ℝ) ^ 2 := by
      have hsq1 := pow_le_pow_left₀ (by positivity) habs_ge 2
      rw [sq_abs] at hsq1; linarith [show (ε * T) ^ 2 = ε ^ 2 * T ^ 2 by ring]
    have hint_nonneg : 0 ≤ ∫ τ in t..(t + T), ⟪Φ τ, u⟫_ℝ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hint_u : ε ^ 2 * T ≤ ∫ τ in t..(t + T), ⟪Φ τ, u⟫_ℝ ^ 2 := by
      have h1 : ε ^ 2 * T ^ 2 ≤ T * ∫ τ in t..(t + T), ⟪Φ τ, u⟫_ℝ ^ 2 :=
        hsq_ge.trans (hcs.trans ((mul_le_mul_of_nonneg_left hmono hδ₀_pos.le).trans
          (mul_le_mul_of_nonneg_right hδ₀_le hint_nonneg)))
      nlinarith
    have hscale : ∀ τ, ⟪Φ τ, ω⟫_ℝ ^ 2 = ‖ω‖ ^ 2 * ⟪Φ τ, u⟫_ℝ ^ 2 := fun τ ↦ by
      conv_lhs =>
        rw [show ω = ‖ω‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hω_pos.ne'],
          real_inner_smul_right]
      ring
    simp_rw [hscale]; rw [intervalIntegral.integral_const_mul]; nlinarith [sq_nonneg ‖ω‖]

private lemma isPersistentlyExcitingSubinterval_of_pe_lip {m : ℕ} {t₀ L : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin m)} (hL : 0 ≤ L)
    (hΦ : ∀ s₁ ≥ t₀, ∀ s₂ ≥ t₀, ‖Φ s₂ - Φ s₁‖ ≤ L * |s₂ - s₁|)
    (hpe : IsPersistentlyExciting t₀ Φ) :
    IsPersistentlyExcitingSubinterval t₀ Φ := by
  have hcont : ContinuousOn Φ (Ici t₀) := continuousOn_of_lipschitz_Ici hL hΦ
  obtain ⟨M, hM, hbound, T, hT, α, hα, hquad⟩ := hpe
  set s : ℝ := Real.sqrt (α / T)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hα hT)
  set δ₀ : ℝ := min (T / 2) (s / (2 * L + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hT) (div_pos hs_pos (by linarith))
  have hδ₀_half : δ₀ ≤ T / 2 := min_le_left _ _
  have hδ₀_lip : δ₀ ≤ s / (2 * L + 1) := min_le_right _ _
  set ε : ℝ := δ₀ * s / (2 * T)
  refine ⟨M, hM, hbound, T, hT, ε, by positivity, δ₀, hδ₀_pos, by linarith, fun t ht ω hω ↦ ?_⟩
  have hsub_Ici : Icc t (t + T) ⊆ Ici t₀ := fun τ hτ ↦ ht.trans hτ.1
  have hg_cont : ContinuousOn (fun τ ↦ ⟪Φ τ, ω⟫_ℝ) (Icc t (t + T)) :=
    (hcont.mono hsub_Ici).inner continuousOn_const
  obtain ⟨τ_star, hτ_star_mem, hτ_star_max⟩ :=
    (isCompact_Icc (a := t) (b := t + T)).exists_isMaxOn ⟨t, left_mem_Icc.mpr (by linarith)⟩
      (hg_cont.pow 2)
  have hmax_sq : α ≤ T * ⟪Φ τ_star, ω⟫_ℝ ^ 2 := by
    have h1 := hquad t ht ω; rw [hω, one_pow, mul_one] at h1
    have h2 : ∫ τ in t..(t + T), ⟪Φ τ, ω⟫_ℝ ^ 2 ≤ ∫ _ in t..(t + T), ⟪Φ τ_star, ω⟫_ℝ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) ((hg_cont.pow 2).intervalIntegrable_of_Icc
        (by linarith)) intervalIntegrable_const fun τ hτ ↦ hτ_star_max hτ
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h2; linarith
  have habs_star : s ≤ |⟪Φ τ_star, ω⟫_ℝ| := by
    have hdiv : s ^ 2 ≤ |⟪Φ τ_star, ω⟫_ℝ| ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (div_nonneg hα.le hT.le), div_le_iff₀ hT]; linarith
    nlinarith [abs_nonneg ⟪Φ τ_star, ω⟫_ℝ]
  have hclose : ∀ τ ∈ Icc t (t + T), |τ - τ_star| ≤ δ₀ →
      |⟪Φ τ, ω⟫_ℝ - ⟪Φ τ_star, ω⟫_ℝ| ≤ s / 2 := fun τ hτ hdist ↦ by
    have h1 : |⟪Φ τ, ω⟫_ℝ - ⟪Φ τ_star, ω⟫_ℝ| ≤ ‖Φ τ - Φ τ_star‖ * ‖ω‖ := by
      rw [← inner_sub_left]; exact abs_real_inner_le_norm _ _
    rw [hω, mul_one] at h1
    have h2 := (hΦ τ_star (hsub_Ici hτ_star_mem) τ (hsub_Ici hτ)).trans
      (mul_le_mul_of_nonneg_left hdist hL)
    have hmul : δ₀ * (2 * L + 1) ≤ s := (le_div_iff₀ (by linarith)).mp hδ₀_lip
    nlinarith
  set t₂ : ℝ := if τ_star ≤ t + T / 2 then τ_star else τ_star - δ₀
  have ht₂_mem : t₂ ∈ Icc t (t + T - δ₀) := by
    dsimp only [t₂]; split_ifs with hle
    · exact ⟨hτ_star_mem.1, by linarith⟩
    · exact ⟨by linarith, by linarith [hτ_star_mem.2]⟩
  have hsub_t₂ : Icc t₂ (t₂ + δ₀) ⊆ Icc t (t + T) := fun τ hτ ↦
    ⟨ht₂_mem.1.trans hτ.1, hτ.2.trans (by linarith [ht₂_mem.2])⟩
  have hdist_t₂ : ∀ τ ∈ Icc t₂ (t₂ + δ₀), |τ - τ_star| ≤ δ₀ := fun τ hτ ↦ by
    rw [abs_le]; dsimp only [t₂] at hτ; split_ifs at hτ <;> constructor <;> linarith [hτ.1, hτ.2]
  refine ⟨t₂, ht₂_mem, ?_⟩
  have hint_abs : δ₀ * (s / 2) ≤ |∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ| := by
    rcases le_or_gt 0 ⟪Φ τ_star, ω⟫_ℝ with hpos | hneg
    · have hstar_ge : s ≤ ⟪Φ τ_star, ω⟫_ℝ := by rwa [abs_of_nonneg hpos] at habs_star
      have hmono : ∫ _ in t₂..(t₂ + δ₀), s / 2 ≤ ∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hg_cont.mono hsub_t₂).intervalIntegrable_of_Icc (by linarith)) fun τ hτ ↦ by
            linarith [(abs_le.mp (hclose τ (hsub_t₂ hτ) (hdist_t₂ τ hτ))).1]
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
      exact hmono.trans (le_abs_self _)
    · have hstar_le : ⟪Φ τ_star, ω⟫_ℝ ≤ -s := by rw [abs_of_neg hneg] at habs_star; linarith
      have hmono : ∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ ≤ ∫ _ in t₂..(t₂ + δ₀), -(s / 2) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hg_cont.mono hsub_t₂).intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
          fun τ hτ ↦ by linarith [(abs_le.mp (hclose τ (hsub_t₂ hτ) (hdist_t₂ τ hτ))).2]
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
      linarith [neg_le_abs (∫ τ in t₂..(t₂ + δ₀), ⟪Φ τ, ω⟫_ℝ)]
  dsimp only [ε]
  rw [show δ₀ * s / (2 * T) = (1 / T) * (δ₀ * (s / 2)) by ring]
  exact mul_le_mul_of_nonneg_left hint_abs (one_div_nonneg.mpr hT.le)

/-- **Equivalence of Persistent Excitation Definitions 1 and 2 (Lipschitz form)**:
when `Φ` is Lipschitz on `[t₀, ∞)`, `IsPersistentlyExciting t₀ Φ` holds if and only if
`IsPersistentlyExcitingSubinterval t₀ Φ` holds. -/
theorem isPersistentlyExciting_iff_subinterval_of_lipschitz {m : ℕ} {t₀ L : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin m)} (hL : 0 ≤ L)
    (hΦ : ∀ s₁ ≥ t₀, ∀ s₂ ≥ t₀, ‖Φ s₂ - Φ s₁‖ ≤ L * |s₂ - s₁|) :
    IsPersistentlyExciting t₀ Φ ↔ IsPersistentlyExcitingSubinterval t₀ Φ :=
  ⟨isPersistentlyExcitingSubinterval_of_pe_lip hL hΦ,
    isPersistentlyExciting_of_subinterval_lip hL hΦ⟩

/-- **Equivalence of Persistent Excitation Definitions 1 and 2 (differentiable form)**: when `Φ` is
differentiable on `[t₀, ∞)` with uniformly bounded derivative `‖Φ' t‖ ≤ L`,
`IsPersistentlyExciting t₀ Φ` holds if and only if `IsPersistentlyExcitingSubinterval t₀ Φ`. -/
theorem isPersistentlyExciting_iff_subinterval {m : ℕ} {t₀ L : ℝ}
    {Φ Φ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hΦ' : ∀ t ≥ t₀, HasDerivAt Φ (Φ' t) t ∧ ‖Φ' t‖ ≤ L) :
    IsPersistentlyExciting t₀ Φ ↔ IsPersistentlyExcitingSubinterval t₀ Φ :=
  isPersistentlyExciting_iff_subinterval_of_lipschitz (le_max_right L 0) fun s₁ hs₁ s₂ hs₂ ↦ by
    simpa [Real.norm_eq_abs] using
      (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hΦ' s hs).1.hasDerivWithinAt)
        (fun s hs ↦ (hΦ' s hs).2.trans (le_max_left L 0)) hs₁ hs₂

/-- **Converse quantifier-order separation witness on `Fin 2`**: there exists a Lipschitz signal
`Φ : ℝ → EuclideanSpace ℝ (Fin 2)` supported on `[0, 1]` that satisfies the `∃ t₂ ≥ t₀`
subinterval averaging condition (for `T = 1`, `δ₀ = 1 / 2`, `ε = 1 / 1920`), yet vanishes
identically for `t ≥ 1` and fails both `IsPersistentlyExciting 0 Φ` and
`IsPersistentlyExcitingSubinterval 0 Φ`. This demonstrates why `∀ t ≥ t₀` (rather than
`∃ t₂ ≥ t₀`) is essential in Definition 2. -/
theorem not_printedPEQuantifierOrder_pe_fin2 :
    ∃ Φ : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ s₁ s₂ : ℝ, ‖Φ s₂ - Φ s₁‖ ≤ 2 * |s₂ - s₁|) ∧
        (∀ ω : EuclideanSpace ℝ (Fin 2), ‖ω‖ = 1 →
          ∃ t₂ ≥ (0 : ℝ),
            (1 / 1920 : ℝ) ≤ (1 / 1) * |∫ τ in t₂..(t₂ + 1 / 2), ⟪Φ τ, ω⟫_ℝ|) ∧
        (∀ t ≥ (1 : ℝ), Φ t = 0) ∧
        ¬ IsPersistentlyExciting 0 Φ ∧
        ¬ IsPersistentlyExcitingSubinterval 0 Φ := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[smoothBump0 t, smoothBump1 t]
  have hLip : ∀ s₁ s₂ : ℝ, ‖Φ s₂ - Φ s₁‖ ≤ 2 * |s₂ - s₁| := fun s₁ s₂ ↦ by
    have h0 := lipschitz_smoothBump0 s₁ s₂
    have h1 : |smoothBump1 s₂ - smoothBump1 s₁| ≤ |s₂ - s₁| := by
      rw [smoothBump1_eq_shift, smoothBump1_eq_shift]
      simpa [sub_sub_sub_cancel_right] using lipschitz_smoothBump0 (s₁ - 1 / 2) (s₂ - 1 / 2)
    have hsq : ‖Φ s₂ - Φ s₁‖ ^ 2 ≤ (2 * |s₂ - s₁|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Φ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      have ha : |smoothBump0 s₂ - smoothBump0 s₁| ^ 2 ≤ |s₂ - s₁| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hb : |smoothBump1 s₂ - smoothBump1 s₁| ^ 2 ≤ |s₂ - s₁| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith [sq_nonneg |s₂ - s₁|]
    nlinarith [norm_nonneg (Φ s₂ - Φ s₁), abs_nonneg (s₂ - s₁)]
  have hVanish : ∀ t ≥ (1 : ℝ), Φ t = 0 := fun t ht ↦ by
    ext i; fin_cases i
    · dsimp only [Φ, smoothBump0]
      exact ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]
    · dsimp only [Φ, smoothBump1]
      split_ifs with h
      · rw [le_antisymm h.2 ht]; norm_num
      · rfl
  have hExistsT2 : ∀ ω : EuclideanSpace ℝ (Fin 2), ‖ω‖ = 1 →
      ∃ t₂ ≥ (0 : ℝ), (1 / 1920 : ℝ) ≤ (1 / 1) * |∫ τ in t₂..(t₂ + 1 / 2), ⟪Φ τ, ω⟫_ℝ| := by
    intro ω hω
    have hsum_sq : |ω 0| ^ 2 + |ω 1| ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      simpa using h1
    have hcases : 1 / 2 ≤ |ω 0| ∨ 1 / 2 ≤ |ω 1| := by
      by_contra hnot; push Not at hnot
      have ha : |ω 0| ^ 2 < 1 / 4 := by nlinarith [abs_nonneg (ω 0), hnot.1]
      have hb : |ω 1| ^ 2 < 1 / 4 := by nlinarith [abs_nonneg (ω 1), hnot.2]
      linarith
    have hint_expand : ∀ a b : ℝ,
        (∫ τ in a..b, ⟪Φ τ, ω⟫_ℝ) =
          ω 0 * (∫ τ in a..b, smoothBump0 τ) + ω 1 * (∫ τ in a..b, smoothBump1 τ) := by
      intro a b
      have h0 : IntervalIntegrable smoothBump0 volume a b :=
        ((lipschitzWith_iff_dist_le_mul (K := 1)).mpr fun x y ↦ by
          simpa [Real.dist_eq] using lipschitz_smoothBump0 y x).continuous.intervalIntegrable a b
      have h1 : IntervalIntegrable smoothBump1 volume a b :=
        ((lipschitzWith_iff_dist_le_mul (K := 1)).mpr fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq, smoothBump1_eq_shift, smoothBump1_eq_shift]
          simpa [sub_sub_sub_cancel_right] using
            lipschitz_smoothBump0 (y - 1 / 2) (x - 1 / 2)).continuous.intervalIntegrable a b
      have hfun : (fun τ ↦ ⟪Φ τ, ω⟫_ℝ) = fun τ ↦ ω 0 * smoothBump0 τ + ω 1 * smoothBump1 τ := by
        ext τ; simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hfun, intervalIntegral.integral_add (h0.const_mul (ω 0)) (h1.const_mul (ω 1)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hi0_shift : (∫ τ in (1 / 2 : ℝ)..1, smoothBump0 τ) = 0 := by
      have hcongr : ∫ τ in (1 / 2 : ℝ)..1, smoothBump0 τ = ∫ _ in (1 / 2 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          have hle : (1 / 2 : ℝ) ≤ τ := (uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ hτ).1
          dsimp only [smoothBump0]
          split_ifs with h
          · rw [le_antisymm h.2 hle]; norm_num
          · rfl
      rw [hcongr, intervalIntegral.integral_zero]
    have hi1_init : (∫ τ in (0 : ℝ)..(1 / 2), smoothBump1 τ) = 0 := by
      have hcongr : ∫ τ in (0 : ℝ)..(1 / 2), smoothBump1 τ = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          have hle : τ ≤ 1 / 2 := (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hτ).2
          dsimp only [smoothBump1]
          split_ifs with h
          · rw [le_antisymm hle h.1]; norm_num
          · rfl
      rw [hcongr, intervalIntegral.integral_zero]
    have hi1_shift : (∫ τ in (1 / 2 : ℝ)..1, smoothBump1 τ) = 1 / 960 := by
      simp_rw [smoothBump1_eq_shift]
      rw [intervalIntegral.integral_comp_sub_right smoothBump0 (1 / 2 : ℝ) (a := 1 / 2) (b := 1),
        sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, integral_smoothBump0]
    rcases hcases with h0 | h1
    · refine ⟨0, le_rfl, ?_⟩
      rw [zero_add, hint_expand, integral_smoothBump0, hi1_init, mul_zero,
        add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 960)]; nlinarith
    · refine ⟨1 / 2, by norm_num, ?_⟩
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, hint_expand, hi0_shift,
        hi1_shift, mul_zero, zero_add, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 960)]; nlinarith
  have hNotPE : ¬ IsPersistentlyExciting 0 Φ := by
    rintro ⟨_, _, _, T, hT, α, hα, hpe⟩
    have h0 := hpe 1 zero_le_one !₂[(1 : ℝ), 0]
    have hnorm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hint0 : (∫ τ in (1 : ℝ)..(1 + T), ⟪Φ τ, !₂[(1 : ℝ), 0]⟫_ℝ ^ 2) = 0 := by
      have hcongr : (∫ τ in (1 : ℝ)..(1 + T), ⟪Φ τ, !₂[(1 : ℝ), 0]⟫_ℝ ^ 2) =
          ∫ _ in (1 : ℝ)..(1 + T), (0 : ℝ) :=
        intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [hVanish τ (uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + T) ▸ hτ).1,
            inner_zero_left, zero_pow two_ne_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hnorm, mul_one, hint0] at h0; linarith
  exact ⟨Φ, hLip, hExistsT2, hVanish, hNotPE,
    fun hsub ↦ hNotPE (isPersistentlyExciting_of_subinterval_lip (by norm_num)
      (fun s₁ _ s₂ _ ↦ hLip s₁ s₂) hsub)⟩

/-! ### Part 2: Matrix Frobenius Norms and High-Order Tuner Error State -/

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

/-- Frobenius inner product on real `m × n` matrices via `TauCeti`'s
`Matrix.frobeniusInnerProductSpace`. -/
noncomputable def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ⟪A, B⟫_ℝ

/-- Entrywise expansion `frobInner A B = ∑ i, ∑ j, A i j * B i j`. -/
@[simp]
theorem frobInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j :=
  Matrix.frobenius_real_inner_eq_sum_mul A B

/-- Squared Frobenius norm on real `m × n` matrices via
`Matrix.frobeniusSeminormedAddCommGroup`. -/
noncomputable def frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A‖ ^ 2

/-- Entrywise expansion `frobNormSq A = ∑ i, ∑ j, (A i j) ^ 2`. -/
theorem frobNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  have h1 : ‖A‖ ^ 2 = RCLike.re ⟪A, A⟫_ℝ := norm_sq_eq_re_inner A
  have h2 : ⟪A, A⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, A i j * A i j :=
    Matrix.frobenius_real_inner_eq_sum_mul A A
  simp only [frobNormSq, h1, RCLike.re_to_real, h2, sq]

end FrobeniusBridge

/-- `frobNormSq 0 = 0`. -/
@[simp]
theorem frobNormSq_zero (m n : ℕ) :
    frobNormSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [frobNormSq_def]

/-- Entrywise-weighted Frobenius squared norm `∑ i, ∑ j, w i j * (A i j) ^ 2`. -/
@[expose] def blockFrobSq {m n : ℕ} (w : Fin m → Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, w i j * (A i j) ^ 2

/-- Definitional unfolding of `blockFrobSq`. -/
theorem blockFrobSq_def {m n : ℕ} (w : Fin m → Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    blockFrobSq w A = ∑ i : Fin m, ∑ j : Fin n, w i j * (A i j) ^ 2 := rfl

/-- `blockFrobSq w 0 = 0`. -/
@[simp]
theorem blockFrobSq_zero {m n : ℕ} (w : Fin m → Fin n → ℝ) :
    blockFrobSq w (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [blockFrobSq_def]

/-- Row-weighted Frobenius squared norm `∑ i, ∑ j, w i * (A i j) ^ 2` on real `m × n` matrices. -/
@[expose] def weightedFrobSq {m n : ℕ} (w : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  blockFrobSq (fun i _ ↦ w i) A

/-- Definitional unfolding of `weightedFrobSq`. -/
theorem weightedFrobSq_def {m n : ℕ} (w : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedFrobSq w A = ∑ i : Fin m, ∑ j : Fin n, w i * (A i j) ^ 2 := rfl

/-- `weightedFrobSq w 0 = 0`. -/
@[simp]
theorem weightedFrobSq_zero {m n : ℕ} (w : Fin m → ℝ) :
    weightedFrobSq w (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [weightedFrobSq_def]

/-- Rank-one outer product `u vᵀ` in `Matrix (Fin m) (Fin n) ℝ`. -/
@[expose] noncomputable def outerVec {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Entrywise evaluation of `outerVec`. -/
@[simp]
theorem outerVec_apply {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    outerVec u v i j = u i * v j := rfl

/-- Row `i` of `A : Matrix (Fin m) (Fin n) ℝ` viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def matrixRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ A i j)

/-- Entrywise evaluation of `matrixRow`. -/
@[simp]
theorem matrixRow_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    matrixRow A i j = A i j := rfl

/-- Combined squared Euclidean-Frobenius norm `‖e_u‖^2 + ‖Ξ_a‖_F^2 + ‖Θ_tilde‖_F^2` of the
High-Order Tuner adaptive error state `(e_u, Ξ_a, Θ_tilde)`. -/
@[expose] noncomputable def adaptiveErrorNormSq {n_x n_u p : ℕ}
    (e_u : EuclideanSpace ℝ (Fin n_x)) (Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ) : ℝ :=
  ‖e_u‖ ^ 2 + frobNormSq Ξ_a + frobNormSq Θ_tilde

/-- Definitional unfolding of `adaptiveErrorNormSq`. -/
theorem adaptiveErrorNormSq_def {n_x n_u p : ℕ} (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ) :
    adaptiveErrorNormSq e_u Ξ_a Θ_tilde = ‖e_u‖ ^ 2 + frobNormSq Ξ_a + frobNormSq Θ_tilde := rfl

/-- `adaptiveErrorNormSq 0 0 0 = 0`. -/
@[simp]
theorem adaptiveErrorNormSq_zero (n_x n_u p : ℕ) :
    adaptiveErrorNormSq (0 : EuclideanSpace ℝ (Fin n_x))
      (0 : Matrix (Fin n_u) (Fin p) ℝ) (0 : Matrix (Fin n_u) (Fin p) ℝ) = 0 := by
  simp [adaptiveErrorNormSq_def]

/-- Entry-weighted High-Order Tuner Lyapunov candidate
`V = e_uᵀ P e_u + (1 / γ) ‖Ξ_a‖_w^2 + (1 / γ) ‖Θ_tilde - Ξ_a‖_w^2`. -/
@[expose] noncomputable def blockHotLyapunov {n_x n_u p : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (w : Fin n_u → Fin p → ℝ) (γ : ℝ) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ) : ℝ :=
  Optimization.weightedNormSq P e_u +
    (1 / γ) * blockFrobSq w Ξ_a +
    (1 / γ) * blockFrobSq w (Θ_tilde - Ξ_a)

/-- Definitional unfolding of `blockHotLyapunov`. -/
theorem blockHotLyapunov_def {n_x n_u p : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (w : Fin n_u → Fin p → ℝ) (γ : ℝ) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ) :
    blockHotLyapunov P w γ e_u Ξ_a Θ_tilde =
      Optimization.weightedNormSq P e_u +
        (1 / γ) * blockFrobSq w Ξ_a +
        (1 / γ) * blockFrobSq w (Θ_tilde - Ξ_a) := rfl

/-- `blockHotLyapunov P w γ 0 0 0 = 0`. -/
@[simp]
theorem blockHotLyapunov_zero {n_x n_u p : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (w : Fin n_u → Fin p → ℝ) (γ : ℝ) :
    blockHotLyapunov P w γ (0 : EuclideanSpace ℝ (Fin n_x))
      (0 : Matrix (Fin n_u) (Fin p) ℝ) (0 : Matrix (Fin n_u) (Fin p) ℝ) = 0 := by
  simp [blockHotLyapunov_def]

/-- Nonnegativity of `blockFrobSq` when all weights are nonnegative. -/
theorem blockFrobSq_nonneg {m n : ℕ} {w : Fin m → Fin n → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ blockFrobSq w A :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw i j) (sq_nonneg _)

/-- Upper bound `blockFrobSq w A ≤ w_max * frobNormSq A` when `w i j ≤ w_max` everywhere. -/
theorem blockFrobSq_le_of_le {m n : ℕ} {w : Fin m → Fin n → ℝ} {w_max : ℝ}
    (hw : ∀ i j, w i j ≤ w_max) (A : Matrix (Fin m) (Fin n) ℝ) :
    blockFrobSq w A ≤ w_max * frobNormSq A := by
  simp only [blockFrobSq_def, frobNormSq_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hw i j) (sq_nonneg _)

/-- Two-sided Frobenius coercivity for `blockFrobSq` when `w i j ∈ [w_min, w_max]` on support
`mask i j = true` and `A i j = 0` wherever `mask i j = false`. -/
theorem blockFrobSq_masked_bounds {m n : ℕ} (mask : Fin m → Fin n → Bool)
    {w : Fin m → Fin n → ℝ} {w_min w_max : ℝ}
    (hw_lo : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hw_hi : ∀ i j, mask i j = true → w i j ≤ w_max)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, mask i j = false → A i j = 0) :
    w_min * frobNormSq A ≤ blockFrobSq w A ∧ blockFrobSq w A ≤ w_max * frobNormSq A := by
  simp only [blockFrobSq_def, frobNormSq_def, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_,
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_⟩
  · cases hm : mask i j
    · simp [hA i j hm]
    · exact mul_le_mul_of_nonneg_right (hw_lo i j hm) (sq_nonneg _)
  · cases hm : mask i j
    · simp [hA i j hm]
    · exact mul_le_mul_of_nonneg_right (hw_hi i j hm) (sq_nonneg _)

/-- Nonnegativity of `blockHotLyapunov` when `P.PosSemidef`, `0 < γ`, and `0 ≤ w i j`. -/
theorem blockHotLyapunov_nonneg {n_x n_u p : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    {w : Fin n_u → Fin p → ℝ} {γ : ℝ} (hP : P.PosSemidef) (hγ : 0 < γ)
    (hw : ∀ i j, 0 ≤ w i j) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ) :
    0 ≤ blockHotLyapunov P w γ e_u Ξ_a Θ_tilde := by
  rw [blockHotLyapunov_def]
  have h1 := Optimization.weightedNormSq_nonneg hP e_u
  have h2 := mul_nonneg (by positivity : 0 ≤ 1 / γ) (blockFrobSq_nonneg hw Ξ_a)
  have h3 := mul_nonneg (by positivity : 0 ≤ 1 / γ) (blockFrobSq_nonneg hw (Θ_tilde - Ξ_a))
  linarith

/-- Two-sided quadratic coercivity between `blockHotLyapunov` and `adaptiveErrorNormSq` when
`p_min ‖v‖^2 ≤ vᵀ P v ≤ p_max ‖v‖^2`, `w i j ∈ [w_min, w_max]` on `mask i j = true`, and
`Ξ_a, Θ_tilde` vanish off `mask`. -/
theorem blockHotLyapunov_masked_bounds {n_x n_u p : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    (mask : Fin n_u → Fin p → Bool) {w : Fin n_u → Fin p → ℝ}
    {p_min p_max w_min w_max γ : ℝ} (hw_min : 0 < w_min)
    (hw_max : 0 < w_max) (hγ : 0 < γ)
    (hP_lo : ∀ v : EuclideanSpace ℝ (Fin n_x), p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v)
    (hP_hi : ∀ v : EuclideanSpace ℝ (Fin n_x), Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hw_lo : ∀ i j, mask i j = true → w_min ≤ w i j)
    (hw_hi : ∀ i j, mask i j = true → w i j ≤ w_max)
    {e_u : EuclideanSpace ℝ (Fin n_x)} {Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ}
    (hΞ : ∀ i j, mask i j = false → Ξ_a i j = 0)
    (hΘ : ∀ i j, mask i j = false → Θ_tilde i j = 0) :
    min p_min (w_min / (3 * γ)) * adaptiveErrorNormSq e_u Ξ_a Θ_tilde ≤
        blockHotLyapunov P w γ e_u Ξ_a Θ_tilde ∧
      blockHotLyapunov P w γ e_u Ξ_a Θ_tilde ≤
        max p_max (3 * w_max / γ) * adaptiveErrorNormSq e_u Ξ_a Θ_tilde := by
  have hdiff_mask : ∀ i j, mask i j = false → (Θ_tilde - Ξ_a) i j = 0 := fun i j hm ↦ by
    simp [hΘ i j hm, hΞ i j hm]
  have hΞ_b := blockFrobSq_masked_bounds mask hw_lo hw_hi hΞ
  have hDiff_b := blockFrobSq_masked_bounds mask hw_lo hw_hi hdiff_mask
  have hF_nn : ∀ M : Matrix (Fin n_u) (Fin p) ℝ, 0 ≤ frobNormSq M := fun M ↦ by
    rw [frobNormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hTh_le : frobNormSq Θ_tilde ≤ 2 * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) := by
    simp only [frobNormSq_def, Matrix.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      nlinarith [sq_nonneg (2 * Ξ_a i j - Θ_tilde i j)]
  have hDiff_le : frobNormSq (Θ_tilde - Ξ_a) ≤ 2 * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by
    simp only [frobNormSq_def, Matrix.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      nlinarith [sq_nonneg (Θ_tilde i j + Ξ_a i j)]
  have hsum_lo : frobNormSq Ξ_a + frobNormSq Θ_tilde ≤
      3 * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) := by
    linarith [hTh_le, hF_nn Ξ_a, hF_nn (Θ_tilde - Ξ_a)]
  have hsum_hi : frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a) ≤
      3 * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by
    linarith [hDiff_le, hF_nn Ξ_a, hF_nn Θ_tilde]
  have hlam_lo : (w_min / (3 * γ)) * (frobNormSq Ξ_a + frobNormSq Θ_tilde) ≤
      (1 / γ) * blockFrobSq w Ξ_a + (1 / γ) * blockFrobSq w (Θ_tilde - Ξ_a) := by
    have h1 : (w_min / (3 * γ)) * (frobNormSq Ξ_a + frobNormSq Θ_tilde) ≤
        (w_min / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) := by
      have heq : (w_min / (3 * γ)) * (3 * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a))) =
          (w_min / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) := by field_simp [hγ.ne']
      exact (mul_le_mul_of_nonneg_left hsum_lo (div_nonneg hw_min.le (by positivity))).trans_eq heq
    have h2 : (w_min / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) ≤
        (1 / γ) * blockFrobSq w Ξ_a + (1 / γ) * blockFrobSq w (Θ_tilde - Ξ_a) := by
      have heq : (w_min / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) =
          (1 / γ) * (w_min * frobNormSq Ξ_a) +
            (1 / γ) * (w_min * frobNormSq (Θ_tilde - Ξ_a)) := by field_simp [hγ.ne']
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hΞ_b.1 hDiff_b.1)
        (div_nonneg zero_le_one hγ.le)
      rw [mul_add, mul_add] at hmul; exact heq.trans_le hmul
    exact h1.trans h2
  have hlam_hi : (1 / γ) * blockFrobSq w Ξ_a + (1 / γ) * blockFrobSq w (Θ_tilde - Ξ_a) ≤
      (3 * w_max / γ) * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by
    have h1 : (1 / γ) * blockFrobSq w Ξ_a + (1 / γ) * blockFrobSq w (Θ_tilde - Ξ_a) ≤
        (w_max / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) := by
      have heq : (w_max / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) =
          (1 / γ) * (w_max * frobNormSq Ξ_a) +
            (1 / γ) * (w_max * frobNormSq (Θ_tilde - Ξ_a)) := by field_simp [hγ.ne']
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hΞ_b.2 hDiff_b.2)
        (div_nonneg zero_le_one hγ.le)
      rw [mul_add, mul_add] at hmul; exact hmul.trans_eq heq.symm
    have h2 : (w_max / γ) * (frobNormSq Ξ_a + frobNormSq (Θ_tilde - Ξ_a)) ≤
        (3 * w_max / γ) * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by
      have heq : (w_max / γ) * (3 * (frobNormSq Ξ_a + frobNormSq Θ_tilde)) =
          (3 * w_max / γ) * (frobNormSq Ξ_a + frobNormSq Θ_tilde) := by field_simp [hγ.ne']
      exact (mul_le_mul_of_nonneg_left hsum_hi (div_nonneg hw_max.le hγ.le)).trans_eq heq
    exact h1.trans h2
  rw [adaptiveErrorNormSq_def, blockHotLyapunov_def]
  refine ⟨?_, ?_⟩
  · have he := mul_le_mul_of_nonneg_right (min_le_left p_min (w_min / (3 * γ))) (sq_nonneg ‖e_u‖)
    have hp := mul_le_mul_of_nonneg_right (min_le_right p_min (w_min / (3 * γ)))
      (add_nonneg (hF_nn Ξ_a) (hF_nn Θ_tilde))
    linarith [hP_lo e_u]
  · have he := mul_le_mul_of_nonneg_right (le_max_left p_max (3 * w_max / γ)) (sq_nonneg ‖e_u‖)
    have hp := mul_le_mul_of_nonneg_right (le_max_right p_max (3 * w_max / γ))
      (add_nonneg (hF_nn Ξ_a) (hF_nn Θ_tilde))
    linarith [hP_hi e_u]

/-- Lyapunov function candidate `V = e_uᵀ P e_u + (1 / γ) ‖Ξ_a‖_Λ^2 + (1 / γ) ‖Θ_tilde - Ξ_a‖_Λ^2`
from `\label{equ:Lyapunov}` in shifted error coordinates. -/
@[expose] noncomputable def hotLyapunov {n_x n_u p : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (lam : Fin n_u → ℝ) (γ : ℝ) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ) : ℝ :=
  blockHotLyapunov P (fun i _ ↦ lam i) γ e_u Ξ_a Θ_tilde

/-- Definitional unfolding of `hotLyapunov`. -/
theorem hotLyapunov_def {n_x n_u p : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (lam : Fin n_u → ℝ) (γ : ℝ) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_tilde : Matrix (Fin n_u) (Fin p) ℝ) :
    hotLyapunov P lam γ e_u Ξ_a Θ_tilde =
      Optimization.weightedNormSq P e_u +
        (1 / γ) * weightedFrobSq lam Ξ_a +
        (1 / γ) * weightedFrobSq lam (Θ_tilde - Ξ_a) := rfl

/-- `hotLyapunov P lam γ 0 0 0 = 0`. -/
@[simp]
theorem hotLyapunov_zero {n_x n_u p : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (lam : Fin n_u → ℝ) (γ : ℝ) :
    hotLyapunov P lam γ (0 : EuclideanSpace ℝ (Fin n_x))
      (0 : Matrix (Fin n_u) (Fin p) ℝ) (0 : Matrix (Fin n_u) (Fin p) ℝ) = 0 := by
  simp [hotLyapunov_def]

end Papers.arxiv_2303_06221
