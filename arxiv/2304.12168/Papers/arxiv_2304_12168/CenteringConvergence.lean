module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Papers.arxiv_2304_12168.ApproxSolutions
public import Papers.arxiv_2304_12168.FirstOrderDynamics

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Centering Triangle Algorithm Convergence and Iteration Complexity

Formalizes Section 3.3 convergence and complexity bounds (lines 361–402) and Section 5.1 order
cycling (lines 865, 874–878) of Lau and Kalantari (`arXiv:2304.12168v1`), under standard Lean
axioms.

## Main declarations
- `Papers.arxiv_2304_12168.ctaCycleResidual`,
  `Papers.arxiv_2304_12168.norm_ctaCycleResidual_one_to_five_le_kantorovich_fifteen`,
  `Papers.arxiv_2304_12168.norm_ctaCycleResidual_mul_transpose_one_to_five_le`,
  `Papers.arxiv_2304_12168.posCondNumber`, `Papers.arxiv_2304_12168.ctaEnhancedIndex`,
  `Papers.arxiv_2304_12168.ctaIterOps`
- `Papers.arxiv_2304_12168.tendsto_normal_residual_ctaSymmSolSeq`,
  `Papers.arxiv_2304_12168.tendsto_ctaSymmSolSeq_of_posDef`,
  `Papers.arxiv_2304_12168.tendsto_normal_residual_ctaGenSolSeq`,
  `Papers.arxiv_2304_12168.tendsto_ctaGenSolSeq_pinv_of_solvable`,
  `Papers.arxiv_2304_12168.exists_le_ctaGenEnhancedStep_normal_bound`

## Source correspondence
- Section 3.3, and
  the `O(N t + t^3)` operation-count remark (lines 363–402); Section 5.1 `H = A Aᵀ` implementation
  and `[1, 2, 3, 4, 5]` cycling (lines 865, 874–878).

## Formalization notes
None.
-/
public section
namespace Papers.arxiv_2304_12168
open Matrix Polynomial
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

section Main
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma isSymm_of_psd {k : Type*} {H : Matrix k k ℝ} (hH : H.PosSemidef) : H.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, hH.isHermitian.eq]
private lemma psd_mul_transpose {k l : Type*} [Finite k] [Fintype l] (A : Matrix k l ℝ) :
    (A * Aᵀ).PosSemidef := by simpa only [ctaGenMatrix_def] using posSemidef_ctaGenMatrix A
private lemma mul_mem_residualPolySet {t₁ t₂ : ℕ} {p₁ p₂ : ℝ[X]}
    (hp₁ : p₁ ∈ Polynomial.residualPolySet ℝ t₁) (hp₂ : p₂ ∈ Polynomial.residualPolySet ℝ t₂) :
    p₁ * p₂ ∈ Polynomial.residualPolySet ℝ (t₁ + t₂) := by
  rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE] at hp₁ hp₂ ⊢
  exact ⟨(degree_mul_le p₁ p₂).trans ((add_le_add hp₁.1 hp₂.1).trans_eq (by norm_cast)),
    by rw [eval_mul, hp₁.2, hp₂.2, one_mul]⟩
private lemma opNorm_toEuclideanLin_eq (H : Matrix m m ℝ) :
    ‖H.toEuclideanLin.toContinuousLinearMap‖ = ‖H‖ := by
  rw [show H.toEuclideanLin.toContinuousLinearMap =
    (toEuclideanCLM (n := m) (𝕜 := ℝ) H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) by
      ext x; simp [toEuclideanCLM_apply], l2_opNorm_toEuclideanCLM]

/-- Order-`t` vs. `t`-step first-order residual bound `‖F_t(r)‖ ≤ ‖F_1^{\circ t}(r)‖`. -/
theorem norm_ctaResidualStep_le_ctaResidualSeq_one (H : Matrix m m ℝ) (t : ℕ)
    (r : EuclideanSpace ℝ m) : ‖ctaResidualStep H t r‖ ≤ ‖ctaResidualSeq H 1 r t‖ := by
  suffices ∃ p ∈ Polynomial.residualPolySet ℝ t,
      ctaResidualSeq H 1 r t = (Polynomial.aeval H p).toEuclideanLin r by
    obtain ⟨p, hp, heq⟩ := this; exact heq ▸ norm_ctaResidualStep_le_of_mem_residualPolySet H t r hp
  induction t with
  | zero => exact ⟨1, Polynomial.one_mem_residualPolySet 0, by simp [toEuclideanLin]⟩
  | succ t ih =>
    obtain ⟨pt, hpt, heq⟩ := ih; let rt := ctaResidualSeq H 1 r t
    refine ⟨ctaResidualPoly H 1 rt * pt, Nat.add_comm 1 t ▸
      mul_mem_residualPolySet (ctaResidualPoly_mem_residualPolySet H 1 rt) hpt, ?_⟩
    rw [ctaResidualSeq_succ, map_mul, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
      ← toEuclideanLin, ← heq, aeval_ctaResidualPoly_toEuclideanLin]
/-- Single-step order-`t` Kantorovich contraction bound. -/
theorem norm_ctaResidualStep_le_kantorovich_pow [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (t : ℕ) (r : EuclideanSpace ℝ m) :
    ‖ctaResidualStep H t r‖ ≤ ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) ^ t * ‖r‖ :=
  (norm_ctaResidualStep_le_ctaResidualSeq_one H t r).trans
    (norm_ctaResidualSeq_one_le_kantorovich hH r t)
/-- Multi-step `k`-iteration order-`t` Kantorovich contraction bound. -/
theorem norm_ctaResidualSeq_le_kantorovich_pow [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (t : ℕ) (r₀ : EuclideanSpace ℝ m) (k : ℕ) :
    ‖ctaResidualSeq H t r₀ k‖ ≤
      ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) ^ (t * k) * ‖r₀‖ := by
  have h1 := one_le_l2CondNumber hH.isUnit
  have hρ0 : 0 ≤ (H.l2CondNumber - 1) / (H.l2CondNumber + 1) :=
    div_nonneg (sub_nonneg.mpr h1) (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ctaResidualSeq_succ, Nat.mul_succ, pow_add, mul_comm (_ ^ (t * k))]
    exact (norm_ctaResidualStep_le_kantorovich_pow hH t _).trans
      ((mul_le_mul_of_nonneg_left ih (pow_nonneg hρ0 t)).trans_eq (by ring))
private lemma tendsto_ctaResidualSeq_posDef {H : Matrix m m ℝ} (hH : H.PosDef) {t : ℕ}
    (ht : 1 ≤ t) (r₀ : EuclideanSpace ℝ m) :
    Filter.Tendsto (ctaResidualSeq H t r₀) Filter.atTop (nhds 0) := by
  rcases isEmpty_or_nonempty m with _ | _
  · exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)
  · rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    have h1 := one_le_l2CondNumber hH.isUnit; set ρ := (H.l2CondNumber - 1) / (H.l2CondNumber + 1)
    have hρ0 : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr h1) (by linarith)
    have hρt := pow_lt_one₀ hρ0 ((div_lt_one (by linarith)).mpr (by linarith)) (Nat.ne_of_gt ht)
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ pow_mul ρ t k ▸ norm_ctaResidualSeq_le_kantorovich_pow hH t r₀ k)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hρ0 t) hρt).mul_const _)

/-- Sequential CTA residual operator cycling through `orders : List ℕ`. -/
noncomputable def ctaCycleResidual (H : Matrix m m ℝ) (orders : List ℕ)
    (r₀ : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  orders.foldl (fun r t ↦ ctaResidualStep H t r) r₀
/-- Unfolded `List.foldl` definition of `ctaCycleResidual`. -/
theorem ctaCycleResidual_def (H : Matrix m m ℝ) (orders : List ℕ) (r₀ : EuclideanSpace ℝ m) :
    ctaCycleResidual H orders r₀ = orders.foldl (fun r t ↦ ctaResidualStep H t r) r₀ := by rfl
/-- Cycling through the empty list leaves the residual unchanged. -/
@[simp, grind =] theorem ctaCycleResidual_nil (H : Matrix m m ℝ) (r₀ : EuclideanSpace ℝ m) :
    ctaCycleResidual H [] r₀ = r₀ := by rfl
/-- Cycling through `t :: orders` applies `ctaResidualStep H t` followed by `orders`. -/
@[simp, grind =] theorem ctaCycleResidual_cons (H : Matrix m m ℝ) (t : ℕ) (orders : List ℕ)
    (r₀ : EuclideanSpace ℝ m) :
    ctaCycleResidual H (t :: orders) r₀ = ctaCycleResidual H orders (ctaResidualStep H t r₀) := by
  rfl
/-- Kantorovich contraction bound across an arbitrary list of CTA orders. -/
theorem norm_ctaCycleResidual_le_kantorovich_pow [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (orders : List ℕ) (r₀ : EuclideanSpace ℝ m) :
    ‖ctaCycleResidual H orders r₀‖ ≤
      ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) ^ orders.sum * ‖r₀‖ := by
  have h1 := one_le_l2CondNumber hH.isUnit
  have hρ0 : 0 ≤ (H.l2CondNumber - 1) / (H.l2CondNumber + 1) :=
    div_nonneg (sub_nonneg.mpr h1) (by linarith)
  induction orders generalizing r₀ with
  | nil => simp
  | cons t orders ih =>
    rw [ctaCycleResidual_cons, List.sum_cons, pow_add, mul_comm (_ ^ t)]
    exact (ih _).trans
      ((mul_le_mul_of_nonneg_left (norm_ctaResidualStep_le_kantorovich_pow hH t r₀)
        (pow_nonneg hρ0 orders.sum)).trans_eq (by ring))
/-- Cycling through orders `[1, 2, 3, 4, 5]` contracts at least as fast as `15` unit steps. -/
theorem norm_ctaCycleResidual_one_to_five_le_kantorovich_fifteen [Nonempty m] {H : Matrix m m ℝ}
    (hH : H.PosDef) (r₀ : EuclideanSpace ℝ m) :
    ‖ctaCycleResidual H [1, 2, 3, 4, 5] r₀‖ ≤
      ((H.l2CondNumber - 1) / (H.l2CondNumber + 1)) ^ 15 * ‖r₀‖ := by
  simpa using norm_ctaCycleResidual_le_kantorovich_pow hH [1, 2, 3, 4, 5] r₀
/-- For general invertible square `A`, `A * Aᵀ` is positive definite with
`κ₂(A * Aᵀ) = κ₂(A) ^ 2` and 15-step Kantorovich contraction across `[1, 2, 3, 4, 5]`. -/
theorem norm_ctaCycleResidual_mul_transpose_one_to_five_le [Nonempty m] {A : Matrix m m ℝ}
    (hA : IsUnit A) (r₀ : EuclideanSpace ℝ m) :
    (A * Aᵀ).PosDef ∧
      (A * Aᵀ).l2CondNumber = A.l2CondNumber ^ 2 ∧
      ‖ctaCycleResidual (A * Aᵀ) [1, 2, 3, 4, 5] r₀‖ ≤
        (((A * Aᵀ).l2CondNumber - 1) / ((A * Aᵀ).l2CondNumber + 1)) ^ 15 * ‖r₀‖ ∧
      ‖ctaCycleResidual (A * Aᵀ) [1, 2, 3, 4, 5] r₀‖ ≤
        ((A.l2CondNumber ^ 2 - 1) / (A.l2CondNumber ^ 2 + 1)) ^ 15 * ‖r₀‖ := by
  have hH : (A * Aᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(psd_mul_transpose A).isHermitian, fun v hv ↦ ?_⟩
    let r : EuclideanSpace ℝ m := WithLp.toLp 2 v
    have hr : r ≠ 0 := fun h0 ↦ hv (by simpa [r] using congrArg WithLp.ofLp h0)
    rw [show dotProduct (star v) ((A * Aᵀ) *ᵥ v) = ‖Aᵀ.toEuclideanLin r‖ ^ 2 by
      rw [star_trivial, ← ctaMoment_one_mul_transpose_self, ctaMoment_one_eq_dotProduct]]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun hAT0 ↦ hr ?_)
    have hdet : IsUnit Aᵀ.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hmul := congrArg Aᵀ⁻¹.toEuclideanLin hAT0
    rwa [map_zero, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.nonsing_inv_mul Aᵀ hdet, toLpLin_one, LinearMap.id_apply] at hmul
  have hcond : (A * Aᵀ).l2CondNumber = A.l2CondNumber ^ 2 :=
    Matrix.l2CondNumber_mul_transpose_self A
  have hle := norm_ctaCycleResidual_one_to_five_le_kantorovich_fifteen hH r₀
  exact ⟨hH, hcond, hle, hcond ▸ hle⟩

/-- Set of strictly positive eigenvalues of `H` when `H` is Hermitian, and `∅` otherwise. -/
noncomputable def posEigenSet (H : Matrix m m ℝ) : Set ℝ :=
  if h : H.IsHermitian then {μ ∈ Set.range h.eigenvalues | 0 < μ} else ∅
/-- Explicit `dite` formula for `posEigenSet`. -/
theorem posEigenSet_def (H : Matrix m m ℝ) :
    posEigenSet H = if h : H.IsHermitian then {μ ∈ Set.range h.eigenvalues | 0 < μ} else ∅ := by
  rfl
private lemma posEigenSet_of_isHermitian {H : Matrix m m ℝ} (h : H.IsHermitian) :
    posEigenSet H = {μ ∈ Set.range h.eigenvalues | 0 < μ} := by
  rw [posEigenSet_def, dite_eq_left_of_eq_true (eq_true h)]
private lemma posEigenSet_finite (H : Matrix m m ℝ) : (posEigenSet H).Finite := by
  rw [posEigenSet_def]; split_ifs with h
  · exact (Set.finite_range h.eigenvalues).subset fun _ hμ ↦ hμ.1
  · exact Set.finite_empty
/-- Smallest positive eigenvalue `sInf (posEigenSet H)`. -/
noncomputable def minPosEigen (H : Matrix m m ℝ) : ℝ := sInf (posEigenSet H)
/-- `minPosEigen H` is the infimum of `posEigenSet H`. -/
theorem minPosEigen_def (H : Matrix m m ℝ) : minPosEigen H = sInf (posEigenSet H) := by rfl
/-- Largest positive eigenvalue `sSup (posEigenSet H)`. -/
noncomputable def maxEigen (H : Matrix m m ℝ) : ℝ := sSup (posEigenSet H)
/-- `maxEigen H` is the supremum of `posEigenSet H`. -/
theorem maxEigen_def (H : Matrix m m ℝ) : maxEigen H = sSup (posEigenSet H) := by rfl
/-- Spectral pseudo-condition number `κ⁺ = maxEigen H / minPosEigen H` when `posEigenSet H` is
nonempty, and `1` otherwise. -/
noncomputable def posCondNumber (H : Matrix m m ℝ) : ℝ := by
  classical exact if (posEigenSet H).Nonempty then maxEigen H / minPosEigen H else 1
/-- When `posEigenSet H` is nonempty, `posCondNumber H = maxEigen H / minPosEigen H`. -/
theorem posCondNumber_of_nonempty {H : Matrix m m ℝ} (h : (posEigenSet H).Nonempty) :
    posCondNumber H = maxEigen H / minPosEigen H := by classical simp [posCondNumber, h]
/-- When `posEigenSet H` is empty, `posCondNumber H = 1`. -/
theorem posCondNumber_of_not_nonempty {H : Matrix m m ℝ} (h : ¬ (posEigenSet H).Nonempty) :
    posCondNumber H = 1 := by classical simp [posCondNumber, h]
/-- A positive semidefinite matrix `H` has a positive eigenvalue if and only if `H ≠ 0`. -/
theorem posEigenSet_nonempty_iff_ne_zero {H : Matrix m m ℝ} (hH : H.PosSemidef) :
    (posEigenSet H).Nonempty ↔ H ≠ 0 := by
  rw [posEigenSet_of_isHermitian hH.isHermitian]
  refine ⟨fun ⟨_, ⟨i, rfl⟩, hpos⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hn : ‖hH.isHermitian.eigenvalues‖ = 0 := by
      rw [← hH.isHermitian.l2_opNorm_eq_norm_eigenvalues, h0, norm_zero]
    simp [norm_eq_zero.mp hn] at hpos
  · by_contra hemp; apply hne
    have hd : diagonal hH.isHermitian.eigenvalues = 0 := by
      ext i j; simp only [diagonal_apply]; change _ = (0 : ℝ); split_ifs
      · exact (eq_or_lt_of_le (hH.eigenvalues_nonneg i)).elim Eq.symm fun hp ↦
          False.elim (hemp ⟨_, ⟨i, rfl⟩, hp⟩)
      · rfl
    rw [spectral_conj_eigenvectorUnitary hH.isHermitian, hd, Matrix.mul_zero, Matrix.zero_mul]
/-- Every nonzero positive semidefinite matrix has `0 < minPosEigen H`. -/
theorem minPosEigen_pos_of_posSemidef {H : Matrix m m ℝ} (hH : H.PosSemidef) (hne : H ≠ 0) :
    0 < minPosEigen H := by
  have hm := minPosEigen_def H ▸ IsCompact.sInf_mem (posEigenSet_finite H).isCompact
    ((posEigenSet_nonempty_iff_ne_zero hH).mpr hne)
  rw [posEigenSet_of_isHermitian hH.isHermitian] at hm; exact hm.2
/-- For a nonzero positive semidefinite matrix, `minPosEigen H ≤ maxEigen H`. -/
theorem minPosEigen_le_maxEigen_of_posSemidef {H : Matrix m m ℝ} (hH : H.PosSemidef)
    (hne : H ≠ 0) : minPosEigen H ≤ maxEigen H := by
  obtain ⟨μ, hμ⟩ := (posEigenSet_nonempty_iff_ne_zero hH).mpr hne
  exact (csInf_le (posEigenSet_finite H).bddBelow hμ).trans
    (le_csSup (posEigenSet_finite H).bddAbove hμ)
/-- For a nonzero positive semidefinite matrix, `maxEigen H` equals the spectral norm `‖H‖`. -/
theorem maxEigen_eq_opNorm_of_posSemidef {H : Matrix m m ℝ} (hH : H.PosSemidef) (hne : H ≠ 0) :
    maxEigen H = ‖H‖ := by
  have hm := maxEigen_def H ▸ IsCompact.sSup_mem (posEigenSet_finite H).isCompact
    ((posEigenSet_nonempty_iff_ne_zero hH).mpr hne)
  rw [posEigenSet_of_isHermitian hH.isHermitian] at hm; rcases hm with ⟨⟨j, hj⟩, hpos⟩
  rw [hH.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg hpos.le).mpr fun i ↦ ?_)
  · rw [show maxEigen H = ‖hH.isHermitian.eigenvalues j‖ by
      rw [← hj, Real.norm_of_nonneg (hH.eigenvalues_nonneg j)]]; exact norm_le_pi_norm _ j
  · rw [Real.norm_of_nonneg (hH.eigenvalues_nonneg i)]
    refine (eq_or_lt_of_le (hH.eigenvalues_nonneg i)).elim (fun heq ↦ heq ▸ hpos.le) fun hi ↦
      le_csSup (posEigenSet_finite H).bddAbove ?_
    rw [posEigenSet_of_isHermitian hH.isHermitian]; exact ⟨⟨i, rfl⟩, hi⟩
/-- For any positive semidefinite matrix `H`, `1 ≤ posCondNumber H`. -/
theorem one_le_posCondNumber_of_posSemidef {H : Matrix m m ℝ} (hH : H.PosSemidef) :
    1 ≤ posCondNumber H := by
  by_cases hne : (posEigenSet H).Nonempty
  · rw [posCondNumber_of_nonempty hne]
    have hnz := (posEigenSet_nonempty_iff_ne_zero hH).mp hne
    exact (one_le_div (minPosEigen_pos_of_posSemidef hH hnz)).mpr
      (minPosEigen_le_maxEigen_of_posSemidef hH hnz)
  · rw [posCondNumber_of_not_nonempty hne]
/-- When `H` is positive definite on a nonempty index type, `posCondNumber H = H.l2CondNumber`. -/
theorem posCondNumber_eq_l2CondNumber [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef) :
    posCondNumber H = H.l2CondNumber := by
  have hset : posEigenSet H = Set.range hH.isHermitian.eigenvalues := by
    rw [posEigenSet_of_isHermitian hH.isHermitian]; ext μ
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; rintro ⟨i, rfl⟩; exact hH.eigenvalues_pos i
  have hne : (posEigenSet H).Nonempty := hset ▸ Set.range_nonempty _
  obtain ⟨-, -, -, -, -, -, hcond⟩ := posDef_opNorm_inv_and_cond_eq_eigenvalues hH
  rw [posCondNumber_of_nonempty hne, maxEigen_def, minPosEigen_def, hset, hcond]

private lemma tendsto_zero_of_norm_sq {E : Type*} [SeminormedAddCommGroup E] {u : ℕ → E}
    (h : Filter.Tendsto (fun k ↦ ‖u k‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [sub_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp h
private lemma exists_le_floor_of_sum_le {f : ℕ → ℝ} {B δ : ℝ} (hδ : 0 < δ)
    (hsum : ∀ K, ∑ k ∈ Finset.range K, f k ≤ B) : ∃ k ≤ Nat.floor (B / δ), f k ≤ δ := by
  let N := Nat.floor (B / δ); by_contra hnot; push Not at hnot
  have hc : (∑ _k ∈ Finset.range (N + 1), δ) = ((N : ℝ) + 1) * δ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hlt := hc ▸ Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k hk ↦ hnot k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (B / δ)) hδ
  rw [div_mul_cancel₀ _ hδ.ne'] at hmul; linarith [hsum (N + 1)]
private lemma clusterPt_normal_sol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : ℕ → EuclideanSpace ℝ n} {xBar : EuclideanSpace ℝ n}
    (hcp : ClusterPt xBar (Filter.map x Filter.atTop))
    (hlim : Filter.Tendsto (fun k ↦ Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin (x k))
      Filter.atTop (nhds 0)) :
    (Aᵀ * A).toEuclideanLin xBar = Aᵀ.toEuclideanLin b ∧ A.IsLeastSquaresSol b xBar ∧
      ((∃ u, A.toEuclideanLin u = b) → A.toEuclideanLin xBar = b) := by
  let g := fun z : EuclideanSpace ℝ n ↦ Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin z
  have hg : Continuous g := continuous_const.sub (LinearMap.continuous_of_finiteDimensional _)
  have hcp_g : ClusterPt (g xBar) (Filter.map (g ∘ x) Filter.atTop) := by
    rw [← Filter.map_map]; exact hcp.map hg.continuousAt Filter.tendsto_map
  have hn : (Aᵀ * A).toEuclideanLin xBar = Aᵀ.toEuclideanLin b :=
    (sub_eq_zero.mp (eq_of_nhds_neBot (hcp_g.mono hlim))).symm
  have hls := isLeastSquaresSol_iff_transpose_normal_eq.mpr hn
  refine ⟨hn, hls, fun ⟨u, hu⟩ ↦ ?_⟩
  have hle := isLeastSquaresSol_iff.mp hls u
  rwa [hu, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hle
private lemma exists_clusterPt_normal_sol {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : ℕ → EuclideanSpace ℝ n} (hbdd : Bornology.IsBounded (Set.range x))
    (hlim : Filter.Tendsto (fun k ↦ Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin (x k))
      Filter.atTop (nhds 0)) :
    ∃ xBar : EuclideanSpace ℝ n, ClusterPt xBar (Filter.map x Filter.atTop) ∧
      (Aᵀ * A).toEuclideanLin xBar = Aᵀ.toEuclideanLin b ∧
      ((∃ u, A.toEuclideanLin u = b) → A.toEuclideanLin xBar = b) := by
  obtain ⟨xBar, -, hcp⟩ := hbdd.isCompact_closure.exists_clusterPt
    (f := Filter.map x Filter.atTop) (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
      (Filter.Eventually.of_forall fun k ↦ subset_closure (Set.mem_range_self k))))
  obtain ⟨hn, -, hs⟩ := clusterPt_normal_sol hcp hlim; exact ⟨xBar, hcp, hn, hs⟩
private lemma mul_pinv_of_mem_range {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) : (A * A.pinv).toEuclideanLin b = b := by
  rcases hb with ⟨u, rfl⟩
  exact (isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (isLeastSquaresSol_of_toEuclideanLin_eq rfl)).symm
private lemma pinv_of_mem_range_transpose {A : Matrix m n ℝ} {z : EuclideanSpace ℝ n}
    (hz : z ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    A.pinv.toEuclideanLin (A.toEuclideanLin z) = z := by
  have h1 : Aᵀ.pinv = A.pinvᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A
  have h2 : Aᵀ * A.pinvᵀ = A.pinv * A := by
    rw [← transpose_mul]
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
  have h := mul_pinv_of_mem_range hz
  rwa [h1, h2, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] at h

/-- First-moment upper bound in terms of one-step squared residual decrease. -/
theorem ctaMoment_one_le_opNorm_mul_norm_sq_sub {H : Matrix m m ℝ} (hH : H.PosSemidef) {t : ℕ}
    (ht : 1 ≤ t) (r : EuclideanSpace ℝ m) :
    ctaMoment H r 1 ≤ ‖H‖ * (‖r‖ ^ 2 - ‖ctaResidualStep H t r‖ ^ 2) := by
  rcases eq_or_ne (H.toEuclideanLin r) 0 with hr0 | hr_ne
  · rw [(ctaMoment_one_eq_zero_iff hH r).mpr hr0]
    exact mul_nonneg (norm_nonneg H)
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_ctaResidualStep_le_norm H t r) 2))
  · have hSymm := isSymm_of_psd hH
    have hφ2 := ctaMoment_two_pos_of_toEuclideanLin_ne_zero hSymm hr_ne
    have hle : ctaMoment H r 2 ≤ ‖H‖ * ctaMoment H r 1 := by
      rw [ctaMoment_two_eq_norm_sq hSymm, ← opNorm_toEuclideanLin_eq]
      exact norm_toEuclideanLin_sq_le_opNorm_mul_ctaMoment_one hH r
    have h1 : ctaMoment H r 1 ≤ ‖H‖ * ((ctaMoment H r 1) ^ 2 / ctaMoment H r 2) := by
      rw [← mul_div_assoc, le_div_iff₀ hφ2]; nlinarith [ctaMoment_posSemidef_nonneg hH r 1]
    exact h1.trans (mul_le_mul_of_nonneg_left (by
      linarith [norm_ctaResidualStep_one_sq hSymm r,
        pow_le_pow_left₀ (norm_nonneg _) (norm_ctaResidualStep_anti H r ht) 2]) (norm_nonneg H))
private lemma sum_ctaMoment_one_le_sub {H : Matrix m m ℝ} (hH : H.PosSemidef) {t : ℕ} (ht : 1 ≤ t)
    (r₀ : EuclideanSpace ℝ m) (K : ℕ) :
    ∑ k ∈ Finset.range K, ctaMoment H (ctaResidualSeq H t r₀ k) 1 ≤
      ‖H‖ * (‖r₀‖ ^ 2 - ‖ctaResidualSeq H t r₀ K‖ ^ 2) := by
  calc ∑ k ∈ Finset.range K, ctaMoment H (ctaResidualSeq H t r₀ k) 1
      ≤ ∑ k ∈ Finset.range K,
          ‖H‖ * (‖ctaResidualSeq H t r₀ k‖ ^ 2 - ‖ctaResidualSeq H t r₀ (k + 1)‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [ctaResidualSeq_succ]; exact ctaMoment_one_le_opNorm_mul_norm_sq_sub hH ht _
    _ = ‖H‖ * (‖r₀‖ ^ 2 - ‖ctaResidualSeq H t r₀ K‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ ‖ctaResidualSeq H t r₀ k‖ ^ 2) K,
          ctaResidualSeq_zero]
/-- Partial sums of first moments along `ctaResidualSeq` are bounded by `‖H‖ * ‖r₀‖ ^ 2`. -/
theorem sum_ctaMoment_one_ctaResidualSeq_le {H : Matrix m m ℝ} (hH : H.PosSemidef) {t : ℕ}
    (ht : 1 ≤ t) (r₀ : EuclideanSpace ℝ m) (K : ℕ) :
    ∑ k ∈ Finset.range K, ctaMoment H (ctaResidualSeq H t r₀ k) 1 ≤ ‖H‖ * ‖r₀‖ ^ 2 :=
  (sum_ctaMoment_one_le_sub hH ht r₀ K).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (norm_nonneg H))
/-- First moments `ctaMoment H (ctaResidualSeq H t r₀ k) 1` converge to `0` as `k → ∞`. -/
theorem tendsto_ctaMoment_one_ctaResidualSeq {H : Matrix m m ℝ} (hH : H.PosSemidef) {t : ℕ}
    (ht : 1 ≤ t) (r₀ : EuclideanSpace ℝ m) :
    Filter.Tendsto (fun k ↦ ctaMoment H (ctaResidualSeq H t r₀ k) 1) Filter.atTop (nhds 0) :=
  (summable_of_sum_range_le (fun _ ↦ ctaMoment_posSemidef_nonneg hH _ 1)
    (sum_ctaMoment_one_ctaResidualSeq_le hH ht r₀)).tendsto_atTop_zero
/-- Normal-equation residuals along symmetric CTA iterates `ctaSymmSolSeq` converge to `0`. -/
theorem tendsto_normal_residual_ctaSymmSolSeq {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (b x₀ : EuclideanSpace ℝ m) {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun k ↦ Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin (ctaSymmSolSeq A b x₀ t k))
      Filter.atTop (nhds 0) := by
  refine tendsto_zero_of_norm_sq (squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (by simpa using (tendsto_ctaMoment_one_ctaResidualSeq hA ht
      (A.linearResidual b x₀)).const_mul ‖A.toEuclideanLin.toContinuousLinearMap‖))
  have hs : Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin (ctaSymmSolSeq A b x₀ t k) =
      A.toEuclideanLin (ctaResidualSeq A t (A.linearResidual b x₀) k) := by
    rw [(isSymm_of_psd hA).eq, ← linearResidual_ctaSymmSolSeq, linearResidual_def, map_sub,
      toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  exact hs ▸ norm_toEuclideanLin_sq_le_opNorm_mul_ctaMoment_one hA _
/-- Every cluster point of `ctaSymmSolSeq` solves the normal equation and least-squares problem. -/
theorem isLeastSquaresSol_of_clusterPt_ctaSymmSolSeq {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {b x₀ xBar : EuclideanSpace ℝ m} {t : ℕ} (ht : 1 ≤ t)
    (hcp : ClusterPt xBar (Filter.map (ctaSymmSolSeq A b x₀ t) Filter.atTop)) :
    (Aᵀ * A).toEuclideanLin xBar = Aᵀ.toEuclideanLin b ∧ A.IsLeastSquaresSol b xBar ∧
      ((∃ x, A.toEuclideanLin x = b) → A.toEuclideanLin xBar = b) :=
  clusterPt_normal_sol hcp (tendsto_normal_residual_ctaSymmSolSeq hA b x₀ ht)
/-- Bounded symmetric CTA trajectories admit a normal-equation accumulation point. -/
theorem exists_clusterPt_ctaSymmSolSeq_of_isBounded {A : Matrix m m ℝ} (hA : A.PosSemidef)
    {b x₀ : EuclideanSpace ℝ m} {t : ℕ} (ht : 1 ≤ t)
    (hbdd : Bornology.IsBounded (Set.range (ctaSymmSolSeq A b x₀ t))) :
    ∃ xBar : EuclideanSpace ℝ m,
      ClusterPt xBar (Filter.map (ctaSymmSolSeq A b x₀ t) Filter.atTop) ∧
      (Aᵀ * A).toEuclideanLin xBar = Aᵀ.toEuclideanLin b ∧
      ((∃ x, A.toEuclideanLin x = b) → A.toEuclideanLin xBar = b) :=
  exists_clusterPt_normal_sol hbdd (tendsto_normal_residual_ctaSymmSolSeq hA b x₀ ht)
/-- For positive definite `A`, `ctaSymmSolSeq` converges to the unique solution `A⁻¹ b`. -/
theorem tendsto_ctaSymmSolSeq_of_posDef {A : Matrix m m ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ m) {t : ℕ} (ht : 1 ≤ t) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b ∧
      Filter.Tendsto (ctaSymmSolSeq A b x₀ t) Filter.atTop (nhds (A⁻¹.toEuclideanLin b)) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hc : Continuous (fun r : EuclideanSpace ℝ m ↦ A⁻¹.toEuclideanLin (b - r)) :=
    (LinearMap.continuous_of_finiteDimensional _).comp (continuous_const.sub continuous_id)
  have hlim := (hc.tendsto 0).comp (tendsto_ctaResidualSeq_posDef hA ht (A.linearResidual b x₀))
  rw [sub_zero] at hlim
  refine ⟨by rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply], hlim.congr fun k ↦ ?_⟩
  change A⁻¹.toEuclideanLin (b - ctaResidualSeq A t (A.linearResidual b x₀) k) = _
  rw [← linearResidual_ctaSymmSolSeq, linearResidual_def, sub_sub_cancel, toEuclideanLin,
    ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.nonsing_inv_mul A hdet, toLpLin_one,
    LinearMap.id_apply]

/-- Logarithmic iteration bound achieving `‖ctaResidualSeq H t r₀ k‖ ≤ ε` when `H.PosDef`. -/
theorem norm_ctaResidualSeq_le_of_posDef_log [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef)
    {t : ℕ} (ht : 1 ≤ t) (r₀ : EuclideanSpace ℝ m) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : ((H.l2CondNumber + 1) / (2 * (t : ℝ))) * Real.log (‖r₀‖ / ε) ≤ k) :
    ‖ctaResidualSeq H t r₀ k‖ ≤ ε := by
  rcases le_or_gt ‖r₀‖ ε with hr | hr
  · exact (norm_ctaResidualSeq_anti H t r₀ (Nat.zero_le k)).trans hr
  · have h1 := one_le_l2CondNumber hH.isUnit; set κ := H.l2CondNumber
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt ht))
    have hκ : 0 < κ + 1 := by linarith
    have hρ : (κ - 1) / (κ + 1) ≤ Real.exp (-2 / (κ + 1)) :=
      (show (κ - 1) / (κ + 1) = -2 / (κ + 1) + 1 by field_simp [hκ.ne']; ring) ▸
        Real.add_one_le_exp _
    have hm := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2 * (t : ℝ) / (κ + 1) by positivity)
    have hlog : Real.log (‖r₀‖ / ε) ≤ 2 * (t : ℝ) * k / (κ + 1) :=
      ((show (2 * (t : ℝ) / (κ + 1)) * (((κ + 1) / (2 * t)) * Real.log (‖r₀‖ / ε)) =
        Real.log (‖r₀‖ / ε) by field_simp [hκ.ne', ht0.ne']) ▸ hm).trans_eq (by ring)
    have hexp : ((κ - 1) / (κ + 1)) ^ (t * k) ≤ ε / ‖r₀‖ :=
      (pow_le_pow_left₀ (div_nonneg (by linarith) hκ.le) hρ _).trans <|
        (Real.exp_nat_mul _ _).symm.trans_le <| (Real.exp_le_exp.mpr <| by
          push_cast; rw [Real.log_div hε.ne' (hε.trans hr).ne']
          rw [Real.log_div (hε.trans hr).ne' hε.ne'] at hlog
          linarith [show (t : ℝ) * k * (-2 / (κ + 1)) = -(2 * (t : ℝ) * k / (κ + 1)) by ring]
        ).trans_eq (Real.exp_log (div_pos hε (hε.trans hr)))
    exact (norm_ctaResidualSeq_le_kantorovich_pow hH t r₀ k).trans
      ((mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq
        (div_mul_cancel₀ ε (hε.trans hr).ne'))
private lemma norm_ctaResidualSeq_le_of_ceil [Nonempty m] {H : Matrix m m ℝ} (hH : H.PosDef)
    {t : ℕ} (ht : 1 ≤ t) (r₀ : EuclideanSpace ℝ m) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Nat.ceil ((H.l2CondNumber / (t : ℝ)) * Real.log (max 1 ‖r₀‖ / ε)) ≤ k) :
    ‖ctaResidualSeq H t r₀ k‖ ≤ ε := by
  rcases le_or_gt ‖r₀‖ ε with hr | hr
  · exact (norm_ctaResidualSeq_anti H t r₀ (Nat.zero_le k)).trans hr
  · have hκ := one_le_l2CondNumber hH.isUnit
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt ht))
    have hc : (H.l2CondNumber + 1) / (2 * (t : ℝ)) ≤ H.l2CondNumber / (t : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
    exact norm_ctaResidualSeq_le_of_posDef_log hH ht r₀ hε ((mul_le_mul hc
      (Real.log_le_log (div_pos (hε.trans hr) hε)
        (div_le_div_of_nonneg_right (le_max_right 1 ‖r₀‖) hε.le))
      (Real.log_pos ((one_lt_div hε).mpr hr)).le (div_nonneg (by linarith) ht0.le)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)))
/-- Logarithmic iteration complexity for an `ε`-approximate solution via `ctaSymmSolSeq`. -/
theorem isApproxLinearSol_ctaSymmSolSeq_of_posDef_log [Nonempty m] {A : Matrix m m ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ m) {t : ℕ} (ht : 1 ≤ t) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) {k : ℕ}
    (hk : Nat.ceil ((A.l2CondNumber / (t : ℝ)) *
      Real.log (max 1 ‖A.linearResidual b x₀‖ / ε)) ≤ k) :
    IsApproxLinearSol A b ε (ctaSymmSolSeq A b x₀ t k) := by
  rw [isApproxLinearSol_iff_norm_linearResidual_le, linearResidual_ctaSymmSolSeq]
  exact norm_ctaResidualSeq_le_of_ceil hA ht _ hε.1 hk
/-- Sublinear `O(1 / ε)` and `O(κ⁺ / ε)` stopping-time bounds for `IsCTAStopped`. -/
theorem exists_le_floor_isCTAStopped {H : Matrix m m ℝ} (hH : H.PosSemidef) {t : ℕ} (ht : 1 ≤ t)
    (r₀ : EuclideanSpace ℝ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ Nat.floor (‖H‖ * ‖r₀‖ ^ 2 / ε),
      k ≤ Nat.floor (posCondNumber H * ‖H‖ * ‖r₀‖ ^ 2 / ε) ∧
        IsCTAStopped H ε (ctaResidualSeq H t r₀ k) := by
  obtain ⟨k, hk1, hmom⟩ := exists_le_floor_of_sum_le hε
    (sum_ctaMoment_one_ctaResidualSeq_le hH ht r₀)
  refine ⟨k, hk1, hk1.trans (Nat.floor_mono (div_le_div_of_nonneg_right ?_ hε.le)),
    isCTAStopped_iff.mpr (Or.inr hmom)⟩
  nlinarith [one_le_posCondNumber_of_posSemidef hH, mul_nonneg (norm_nonneg H) (sq_nonneg ‖r₀‖)]
/-- Sublinear iteration bound for `ctaSymmSolSeq` to reach primal or normal tolerance. -/
theorem exists_le_ctaSymmSolSeq_approx_or_normal {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (b x₀ : EuclideanSpace ℝ m) {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ Nat.floor (‖A‖ * ‖A.linearResidual b x₀‖ ^ 2 / ε),
      k ≤ Nat.floor (posCondNumber A * ‖A‖ * ‖A.linearResidual b x₀‖ ^ 2 / ε) ∧
        (IsApproxLinearSol A b ε (ctaSymmSolSeq A b x₀ t k) ∨
          ‖(Aᵀ * A).toEuclideanLin (ctaSymmSolSeq A b x₀ t k) - Aᵀ.toEuclideanLin b‖ ≤
            Real.sqrt ε * ‖A‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨k, hk1, hk2, hstop⟩ := exists_le_floor_isCTAStopped hA ht (A.linearResidual b x₀) hε
  refine ⟨k, hk1, hk2, (isCTAStopped_iff.mp hstop).imp
    (fun hr ↦ by rwa [isApproxLinearSol_iff_norm_linearResidual_le, linearResidual_ctaSymmSolSeq])
    fun hm ↦ ?_⟩
  simpa [opNorm_toEuclideanLin_eq] using norm_normal_ctaSymmEnhancedStep_le hA (j := 0)
    (x := ctaSymmSolSeq A b x₀ t k) (b := b) (ε := ε)
    (by rw [ctaResidualSeq_zero, linearResidual_ctaSymmSolSeq]; exact hm)
/-- Canonical smallest inner step `j ∈ {1, ..., t - 1}` with `φ_1(r^{(j)}) ≤ ε` (`0` if none). -/
noncomputable def ctaEnhancedIndex (H : Matrix m m ℝ) (t : ℕ) (ε : ℝ)
    (r : EuclideanSpace ℝ m) : ℕ := by
  classical
  exact if h : ∃ j, 1 ≤ j ∧ j < t ∧ ctaMoment H (ctaResidualSeq H 1 r j) 1 ≤ ε
    then Nat.find h else 0
/-- Specification of `ctaEnhancedIndex` as the least inner step achieving `φ₁ ≤ ε`. -/
theorem ctaEnhancedIndex_spec {H : Matrix m m ℝ} {t : ℕ} {ε : ℝ} {r : EuclideanSpace ℝ m}
    (hex : ∃ j, 1 ≤ j ∧ j < t ∧ ctaMoment H (ctaResidualSeq H 1 r j) 1 ≤ ε) :
    1 ≤ ctaEnhancedIndex H t ε r ∧ ctaEnhancedIndex H t ε r < t ∧
      ctaMoment H (ctaResidualSeq H 1 r (ctaEnhancedIndex H t ε r)) 1 ≤ ε ∧
      ∀ i, 1 ≤ i → i < ctaEnhancedIndex H t ε r → ε < ctaMoment H (ctaResidualSeq H 1 r i) 1 := by
  classical
  have hdef : ctaEnhancedIndex H t ε r = Nat.find hex := by simp [ctaEnhancedIndex, hex]
  rw [hdef]; obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨h1, h2, h3, fun i hi1 hilt ↦ ?_⟩
  have hnot := Nat.find_min hex hilt; push Not at hnot; exact hnot hi1 (hilt.trans h2)
/-- Enhanced `O(1 / (t ε))` outer-iteration bound for an inner unit step to achieve `φ₁ ≤ ε`. -/
theorem exists_le_floor_div_ctaMoment_one_le {H : Matrix m m ℝ} (hH : H.PosSemidef) {t : ℕ}
    (ht : 1 ≤ t) (r₀ : EuclideanSpace ℝ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ Nat.floor (‖H‖ * ‖r₀‖ ^ 2 / ((t : ℝ) * ε)),
      k ≤ Nat.floor (posCondNumber H * ‖H‖ * ‖r₀‖ ^ 2 / ((t : ℝ) * ε)) ∧
        ∃ j < t, ctaMoment H (ctaResidualSeq H 1 (ctaResidualSeq H t r₀ k) j) 1 ≤ ε := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt ht))
  have htε : 0 < (t : ℝ) * ε := mul_pos ht0 hε
  have houter : ∀ K, ∑ k ∈ Finset.range K,
      (∑ j ∈ Finset.range t, ctaMoment H (ctaResidualSeq H 1 (ctaResidualSeq H t r₀ k) j) 1) ≤
        ‖H‖ * ‖r₀‖ ^ 2 := fun K ↦ by
    calc ∑ k ∈ Finset.range K,
          ∑ j ∈ Finset.range t, ctaMoment H (ctaResidualSeq H 1 (ctaResidualSeq H t r₀ k) j) 1
        ≤ ∑ k ∈ Finset.range K,
            ‖H‖ * (‖ctaResidualSeq H t r₀ k‖ ^ 2 - ‖ctaResidualSeq H t r₀ (k + 1)‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ (sum_ctaMoment_one_le_sub hH le_rfl _ t).trans <| by
            rw [ctaResidualSeq_succ]
            exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _)
              (norm_ctaResidualStep_le_ctaResidualSeq_one H t _) 2) _) (norm_nonneg H)
      _ ≤ ‖H‖ * ‖r₀‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ ‖ctaResidualSeq H t r₀ k‖ ^ 2) K,
            ctaResidualSeq_zero]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (norm_nonneg H)
  obtain ⟨k, hk1, hsum_k⟩ := exists_le_floor_of_sum_le htε houter
  refine ⟨k, hk1, hk1.trans (Nat.floor_mono (div_le_div_of_nonneg_right
    (by nlinarith [one_le_posCondNumber_of_posSemidef hH,
      mul_nonneg (norm_nonneg H) (sq_nonneg ‖r₀‖)]) htε.le)), ?_⟩
  by_contra hnot; push Not at hnot
  have hc : (∑ _j ∈ Finset.range t, ε) = (t : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith [hc ▸ Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt ht))
    fun j hj ↦ hnot j (Finset.mem_range.mp hj)]
/-- Enhanced `O(1 / (t ε))` normal-residual bound for symmetric CTA iterates. -/
theorem exists_le_ctaSymmEnhancedStep_normal_bound {A : Matrix m m ℝ} (hA : A.PosSemidef)
    (b x₀ : EuclideanSpace ℝ m) {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ Nat.floor (‖A‖ * ‖A.linearResidual b x₀‖ ^ 2 / ((t : ℝ) * ε)),
      k ≤ Nat.floor (posCondNumber A * ‖A‖ * ‖A.linearResidual b x₀‖ ^ 2 / ((t : ℝ) * ε)) ∧
        let xk := ctaSymmSolSeq A b x₀ t k; let rk := A.linearResidual b xk
        ¬ IsApproxLinearSol A b ε xk →
          ¬ (‖(Aᵀ * A).toEuclideanLin xk - Aᵀ.toEuclideanLin b‖ ≤
              Real.sqrt ε * ‖A‖ ^ (1 / 2 : ℝ)) →
            ‖(Aᵀ * A).toEuclideanLin (ctaSymmEnhancedStep A (ctaEnhancedIndex A t ε rk) xk rk) -
                Aᵀ.toEuclideanLin b‖ ≤ Real.sqrt ε * ‖A‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨k, hk1, hk2, j, hjt, hmom⟩ :=
    exists_le_floor_div_ctaMoment_one_le hA ht (A.linearResidual b x₀) hε
  refine ⟨k, hk1, hk2, fun _ hnot ↦ ?_⟩
  set xk := ctaSymmSolSeq A b x₀ t k; have hres := linearResidual_ctaSymmSolSeq A b x₀ t k
  have hj : j ≠ 0 := fun hj0 ↦ hnot <| by
    subst hj0; simpa [opNorm_toEuclideanLin_eq] using norm_normal_ctaSymmEnhancedStep_le hA
      (j := 0) (x := xk) (b := b) (ε := ε)
      (by rw [ctaResidualSeq_zero, hres]; exact (ctaResidualSeq_zero A 1 _ ▸ hmom))
  rw [← opNorm_toEuclideanLin_eq]
  exact norm_normal_ctaSymmEnhancedStep_le hA
    (ctaEnhancedIndex_spec ⟨j, Nat.one_le_iff_ne_zero.mpr hj, hjt, hres ▸ hmom⟩).2.2.1

private lemma eq_add_pinv_of_sub_mem {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x₀ z : EuclideanSpace ℝ n} (hz : z - x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    z = x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀ - A.linearResidual b z) := by
  have hd := (pinv_of_mem_range_transpose hz).symm
  have hs : A.toEuclideanLin (z - x₀) = A.linearResidual b x₀ - A.linearResidual b z := by
    rw [linearResidual_def, linearResidual_def, map_sub]; abel
  rw [hs] at hd; exact eq_add_of_sub_eq' hd
private lemma tendsto_add_pinv_of_sub_mem {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x₀ : EuclideanSpace ℝ n} {z : ℕ → EuclideanSpace ℝ n}
    (hmem : ∀ k, z k - x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hres : Filter.Tendsto (fun k ↦ A.linearResidual b (z k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto z Filter.atTop
      (nhds (x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀))) := by
  have hc : Continuous (fun v : EuclideanSpace ℝ m ↦
      x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀ - v)) :=
    continuous_const.add ((LinearMap.continuous_of_finiteDimensional _).comp
      (continuous_const.sub continuous_id))
  have hl : Filter.Tendsto (fun k ↦ x₀ + A.pinv.toEuclideanLin
      (A.linearResidual b x₀ - A.linearResidual b (z k))) Filter.atTop
      (nhds (x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀))) := by
    simpa only [sub_zero, Function.comp_def] using (hc.tendsto 0).comp hres
  exact hl.congr fun k ↦ (eq_add_pinv_of_sub_mem (hmem k)).symm

/-- Normal-equation residuals along general CTA iterates `ctaGenSolSeq` converge to `0`. -/
theorem tendsto_normal_residual_ctaGenSolSeq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun k ↦ Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin (ctaGenSolSeq A b x₀ t k))
      Filter.atTop (nhds 0) := by
  refine tendsto_zero_of_norm_sq ((tendsto_ctaMoment_one_ctaResidualSeq (psd_mul_transpose A)
    ht (A.linearResidual b x₀)).congr fun k ↦ ?_)
  rw [ctaMoment_one_mul_transpose_self, ← linearResidual_ctaGenSolSeq, linearResidual_def,
    map_sub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
/-- Every cluster point of `ctaGenSolSeq` solves the normal equation and least-squares problem. -/
theorem isLeastSquaresSol_of_clusterPt_ctaGenSolSeq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x₀ xBar : EuclideanSpace ℝ n} {t : ℕ} (ht : 1 ≤ t)
    (hcp : ClusterPt xBar (Filter.map (ctaGenSolSeq A b x₀ t) Filter.atTop)) :
    (Aᵀ * A).toEuclideanLin xBar = Aᵀ.toEuclideanLin b ∧ A.IsLeastSquaresSol b xBar ∧
      ((∃ x, A.toEuclideanLin x = b) → A.toEuclideanLin xBar = b) :=
  clusterPt_normal_sol hcp (tendsto_normal_residual_ctaGenSolSeq A b x₀ ht)
/-- Bounded general CTA trajectories admit a normal-equation accumulation point. -/
theorem exists_clusterPt_ctaGenSolSeq_of_isBounded {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x₀ : EuclideanSpace ℝ n} {t : ℕ} (ht : 1 ≤ t)
    (hbdd : Bornology.IsBounded (Set.range (ctaGenSolSeq A b x₀ t))) :
    ∃ xBar : EuclideanSpace ℝ n,
      ClusterPt xBar (Filter.map (ctaGenSolSeq A b x₀ t) Filter.atTop) ∧
      (Aᵀ * A).toEuclideanLin xBar = Aᵀ.toEuclideanLin b ∧
      ((∃ x, A.toEuclideanLin x = b) → A.toEuclideanLin xBar = b) :=
  exists_clusterPt_normal_sol hbdd (tendsto_normal_residual_ctaGenSolSeq A b x₀ ht)
/-- Pseudoinverse representation of `ctaGenSolSeq` via the residual difference from `x₀`. -/
theorem ctaGenSolSeq_eq_add_pinv_sub (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) (t k : ℕ) :
    ctaGenSolSeq A b x₀ t k = x₀ + A.pinv.toEuclideanLin
      (A.linearResidual b x₀ - ctaResidualSeq (A * Aᵀ) t (A.linearResidual b x₀) k) := by
  rw [← linearResidual_ctaGenSolSeq]
  exact eq_add_pinv_of_sub_mem (ctaGenSolSeq_sub_mem_range_transpose A b x₀ t k)

omit [DecidableEq m] [DecidableEq n] in
/-- Full row rank `A.rank = Fintype.card m` implies `(A * Aᵀ).PosDef`. -/
theorem posDef_mul_transpose_self_of_rank_eq_card {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) : (A * Aᵀ).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(psd_mul_transpose A).isHermitian, fun v hv ↦ ?_⟩
  let r : EuclideanSpace ℝ m := WithLp.toLp 2 v
  have hr : r ≠ 0 := fun h0 ↦ hv (by simpa [r] using congrArg WithLp.ofLp h0)
  rw [show dotProduct (star v) ((A * Aᵀ) *ᵥ v) = ‖Aᵀ.toEuclideanLin r‖ ^ 2 by
    rw [star_trivial, ← ctaMoment_one_mul_transpose_self, ctaMoment_one_eq_dotProduct]]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun hAT0 ↦ hr ?_)
  have htop : LinearMap.range A.toEuclideanLin = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← rank_eq_finrank_range_toEuclideanLin, hA, finrank_euclideanSpace])
  obtain ⟨u, hu⟩ : r ∈ LinearMap.range A.toEuclideanLin := htop ▸ Submodule.mem_top
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  calc ‖r‖ ^ 2 = ⟪r, A.toEuclideanLin u⟫_ℝ := by rw [hu, real_inner_self_eq_norm_sq]
    _ = ⟪Aᵀ.toEuclideanLin r, u⟫_ℝ := by
        rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
          conjTranspose_eq_transpose_of_trivial]
    _ = 0 := by rw [hAT0, inner_zero_left]
/-- Under full row rank, `ctaGenSolSeq` converges to `x₀ + A⁺ (b - A x₀)`. -/
theorem tendsto_ctaGenSolSeq_of_rank_eq_card {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) {t : ℕ} (ht : 1 ≤ t) :
    let xInf := x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀)
    A.toEuclideanLin xInf = b ∧
      Filter.Tendsto (ctaGenSolSeq A b x₀ t) Filter.atTop (nhds xInf) := by
  intro xInf
  have htop : LinearMap.range A.toEuclideanLin = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← rank_eq_finrank_range_toEuclideanLin, hA, finrank_euclideanSpace])
  have hp : A.toEuclideanLin (A.pinv.toEuclideanLin (A.linearResidual b x₀)) =
      A.linearResidual b x₀ := by
    simpa [toEuclideanLin, toLpLin_mul_same] using
      mul_pinv_of_mem_range (A := A) (b := A.linearResidual b x₀) (htop ▸ Submodule.mem_top)
  refine ⟨by rw [show xInf = x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀) from rfl, map_add,
      hp, linearResidual_def, add_sub_cancel],
    tendsto_add_pinv_of_sub_mem (ctaGenSolSeq_sub_mem_range_transpose A b x₀ t) ?_⟩
  simpa only [linearResidual_ctaGenSolSeq] using tendsto_ctaResidualSeq_posDef
    (posDef_mul_transpose_self_of_rank_eq_card hA) ht (A.linearResidual b x₀)
private lemma tendsto_ctaResidualSeq_of_solvable {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hsol : ∃ x, A.toEuclideanLin x = b) (x₀ : EuclideanSpace ℝ n) {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto (ctaResidualSeq (A * Aᵀ) t (A.linearResidual b x₀)) Filter.atTop (nhds 0) := by
  have hAT : Filter.Tendsto
      (fun k ↦ Aᵀ.toEuclideanLin (A.linearResidual b (ctaGenSolSeq A b x₀ t k)))
      Filter.atTop (nhds 0) :=
    (tendsto_normal_residual_ctaGenSolSeq A b x₀ ht).congr fun k ↦ by
      rw [linearResidual_def, map_sub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hc := ((LinearMap.continuous_of_finiteDimensional Aᵀ.pinv.toEuclideanLin).tendsto 0).comp hAT
  rw [map_zero] at hc; refine hc.congr fun k ↦ ?_; obtain ⟨xStar, hx⟩ := hsol
  rw [← linearResidual_ctaGenSolSeq]
  exact pinv_of_mem_range_transpose (A := Aᵀ) ⟨xStar - ctaGenSolSeq A b x₀ t k, by
    rw [transpose_transpose, linearResidual_def, ← hx, map_sub]⟩
/-- When `A x = b` is solvable and `x₀ ∈ range Aᵀ`, `ctaGenSolSeq` converges to `A⁺ b`. -/
theorem tendsto_ctaGenSolSeq_pinv_of_solvable {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hsol : ∃ x, A.toEuclideanLin x = b) {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) {t : ℕ} (ht : 1 ≤ t) :
    (∀ k, ctaGenSolSeq A b x₀ t k ∈ LinearMap.range Aᵀ.toEuclideanLin) ∧
      A.toEuclideanLin (A.pinv.toEuclideanLin b) = b ∧
      (∀ x, A.toEuclideanLin x = b → ‖A.pinv.toEuclideanLin b‖ ≤ ‖x‖) ∧
      Filter.Tendsto (ctaGenSolSeq A b x₀ t) Filter.atTop (nhds (A.pinv.toEuclideanLin b)) := by
  have hm : ∀ k, ctaGenSolSeq A b x₀ t k ∈ LinearMap.range Aᵀ.toEuclideanLin := fun k ↦ by
    rw [show ctaGenSolSeq A b x₀ t k = (ctaGenSolSeq A b x₀ t k - x₀) + x₀ by abel]
    exact Submodule.add_mem _ (ctaGenSolSeq_sub_mem_range_transpose A b x₀ t k) hx₀
  have hr : Filter.Tendsto (fun k ↦ A.linearResidual b (ctaGenSolSeq A b x₀ t k))
      Filter.atTop (nhds 0) := by
    simpa only [linearResidual_ctaGenSolSeq] using tendsto_ctaResidualSeq_of_solvable hsol x₀ ht
  have hxInf : x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀) = A.pinv.toEuclideanLin b := by
    rw [linearResidual_def, map_sub, pinv_of_mem_range_transpose hx₀, add_sub_cancel]
  have hlim := tendsto_add_pinv_of_sub_mem (ctaGenSolSeq_sub_mem_range_transpose A b x₀ t) hr
  rw [hxInf] at hlim
  exact ⟨hm, by simpa [toEuclideanLin, toLpLin_mul_same] using mul_pinv_of_mem_range hsol,
    fun x hx ↦ norm_pinv_toEuclideanLin_le (isLeastSquaresSol_of_toEuclideanLin_eq hx), hlim⟩
/-- Enhanced general CTA iterates also converge to `A⁺ b` with bounded `Aᵀ`-preimages. -/
theorem tendsto_ctaGenEnhancedStep_pinv_of_solvable {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hsol : ∃ x, A.toEuclideanLin x = b) {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) {t : ℕ} (ht : 1 ≤ t) (j : ℕ → ℕ) :
    let xHat := fun k ↦ ctaGenEnhancedStep A (j k) (ctaGenSolSeq A b x₀ t k)
      (A.linearResidual b (ctaGenSolSeq A b x₀ t k))
    (∀ k, xHat k ∈ LinearMap.range Aᵀ.toEuclideanLin) ∧
      Filter.Tendsto xHat Filter.atTop (nhds (A.pinv.toEuclideanLin b)) ∧
      ∃ w wHat : ℕ → EuclideanSpace ℝ m,
        Bornology.IsBounded (Set.range w) ∧ Bornology.IsBounded (Set.range wHat) ∧
          (∀ k, ctaGenSolSeq A b x₀ t k = Aᵀ.toEuclideanLin (w k)) ∧
          (∀ k, xHat k = Aᵀ.toEuclideanLin (wHat k)) := by
  intro xHat
  obtain ⟨hm_k, -, -, hlim_x⟩ := tendsto_ctaGenSolSeq_pinv_of_solvable hsol hx₀ ht
  have hsub : ∀ k, xHat k - x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin := fun k ↦ by
    rw [show xHat k - x₀ = (xHat k - ctaGenSolSeq A b x₀ t k) +
      (ctaGenSolSeq A b x₀ t k - x₀) by abel]
    exact Submodule.add_mem _ (ctaGenEnhancedStep_sub_mem_range_transpose A (j k) _ _)
      (ctaGenSolSeq_sub_mem_range_transpose A b x₀ t k)
  have hm_hat : ∀ k, xHat k ∈ LinearMap.range Aᵀ.toEuclideanLin := fun k ↦ by
    rw [show xHat k = (xHat k - x₀) + x₀ by abel]; exact Submodule.add_mem _ (hsub k) hx₀
  have hr0 := tendsto_ctaResidualSeq_of_solvable hsol x₀ ht
  have hr_seq : Filter.Tendsto (fun k ↦ ctaResidualSeq (A * Aᵀ) 1
      (ctaResidualSeq (A * Aᵀ) t (A.linearResidual b x₀) k) (j k)) Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hr0 ⊢; simp only [sub_zero] at hr0 ⊢
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_ctaResidualSeq_anti (A * Aᵀ) 1 _ (Nat.zero_le (j k))) hr0
  have hr_hat : Filter.Tendsto (fun k ↦ A.linearResidual b (xHat k)) Filter.atTop (nhds 0) :=
    hr_seq.congr fun k ↦ by
      dsimp only [xHat]; rw [linearResidual_ctaGenEnhancedStep, linearResidual_ctaGenSolSeq]
  have hxInf : x₀ + A.pinv.toEuclideanLin (A.linearResidual b x₀) = A.pinv.toEuclideanLin b := by
    rw [linearResidual_def, map_sub, pinv_of_mem_range_transpose hx₀, add_sub_cancel]
  have hlim_hat := tendsto_add_pinv_of_sub_mem hsub hr_hat; rw [hxInf] at hlim_hat
  have hc : Continuous Aᵀ.pinv.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  refine ⟨hm_hat, hlim_hat, fun k ↦ Aᵀ.pinv.toEuclideanLin (ctaGenSolSeq A b x₀ t k),
    fun k ↦ Aᵀ.pinv.toEuclideanLin (xHat k),
    Metric.isBounded_range_of_tendsto _ ((hc.tendsto _).comp hlim_x),
    Metric.isBounded_range_of_tendsto _ ((hc.tendsto _).comp hlim_hat), fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [toEuclideanLin, toLpLin_mul_same] using (mul_pinv_of_mem_range (hm_k k)).symm
  · simpa [toEuclideanLin, toLpLin_mul_same] using (mul_pinv_of_mem_range (hm_hat k)).symm
/-- Logarithmic iteration complexity for `ctaGenSolSeq` when `(A * Aᵀ).PosDef`. -/
theorem isApproxLinearSol_ctaGenSolSeq_of_posDef_log [Nonempty m] {A : Matrix m n ℝ}
    (hH : (A * Aᵀ).PosDef) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) {t : ℕ}
    (ht : 1 ≤ t) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {k : ℕ}
    (hk : Nat.ceil (((A * Aᵀ).l2CondNumber / (t : ℝ)) *
      Real.log (max 1 ‖A.linearResidual b x₀‖ / ε)) ≤ k) :
    IsApproxLinearSol A b ε (ctaGenSolSeq A b x₀ t k) := by
  rw [isApproxLinearSol_iff_norm_linearResidual_le, linearResidual_ctaGenSolSeq]
  exact norm_ctaResidualSeq_le_of_ceil hH ht _ hε.1 hk
/-- Sublinear iteration bound for `ctaGenSolSeq` to reach primal or normal tolerance. -/
theorem exists_le_ctaGenSolSeq_approx_or_normal (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ Nat.floor (‖A * Aᵀ‖ * ‖A.linearResidual b x₀‖ ^ 2 / ε),
      k ≤ Nat.floor (posCondNumber (A * Aᵀ) * ‖A * Aᵀ‖ * ‖A.linearResidual b x₀‖ ^ 2 / ε) ∧
        (IsApproxLinearSol A b ε (ctaGenSolSeq A b x₀ t k) ∨
          ‖(Aᵀ * A).toEuclideanLin (ctaGenSolSeq A b x₀ t k) - Aᵀ.toEuclideanLin b‖ ≤
            Real.sqrt ε) := by
  obtain ⟨k, hk1, hk2, hstop⟩ :=
    exists_le_floor_isCTAStopped (psd_mul_transpose A) ht (A.linearResidual b x₀) hε
  refine ⟨k, hk1, hk2, (isCTAStopped_iff.mp hstop).imp
    (fun hr ↦ by rwa [isApproxLinearSol_iff_norm_linearResidual_le, linearResidual_ctaGenSolSeq])
    fun hm ↦ ?_⟩
  simpa using norm_normal_ctaGenEnhancedStep_le (A := A) (j := 0) (x := ctaGenSolSeq A b x₀ t k)
    (b := b) (ε := ε) (by rw [ctaResidualSeq_zero, linearResidual_ctaGenSolSeq]; exact hm)
/-- Enhanced `O(1 / (t ε))` normal-residual bound for general CTA iterates. -/
theorem exists_le_ctaGenEnhancedStep_normal_bound (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≤ Nat.floor (‖A * Aᵀ‖ * ‖A.linearResidual b x₀‖ ^ 2 / ((t : ℝ) * ε)),
      k ≤ Nat.floor (posCondNumber (A * Aᵀ) * ‖A * Aᵀ‖ * ‖A.linearResidual b x₀‖ ^ 2 /
          ((t : ℝ) * ε)) ∧
        let xk := ctaGenSolSeq A b x₀ t k; let rk := A.linearResidual b xk
        ¬ IsApproxLinearSol A b ε xk →
          ¬ (‖(Aᵀ * A).toEuclideanLin xk - Aᵀ.toEuclideanLin b‖ ≤ Real.sqrt ε) →
            ‖(Aᵀ * A).toEuclideanLin
                (ctaGenEnhancedStep A (ctaEnhancedIndex (A * Aᵀ) t ε rk) xk rk) -
                Aᵀ.toEuclideanLin b‖ ≤ Real.sqrt ε := by
  obtain ⟨k, hk1, hk2, j, hjt, hmom⟩ := exists_le_floor_div_ctaMoment_one_le
    (psd_mul_transpose A) ht (A.linearResidual b x₀) hε
  refine ⟨k, hk1, hk2, fun _ hnot ↦ ?_⟩
  set xk := ctaGenSolSeq A b x₀ t k; have hres := linearResidual_ctaGenSolSeq A b x₀ t k
  have hj : j ≠ 0 := fun hj0 ↦ hnot <| by
    subst hj0; simpa using norm_normal_ctaGenEnhancedStep_le (A := A) (j := 0) (x := xk) (b := b)
      (ε := ε) (by
        rw [ctaResidualSeq_zero, hres]; exact (ctaResidualSeq_zero (A * Aᵀ) 1 _ ▸ hmom))
  exact norm_normal_ctaGenEnhancedStep_le
    (ctaEnhancedIndex_spec ⟨j, Nat.one_le_iff_ne_zero.mpr hj, hjt, hres ▸ hmom⟩).2.2.1

/-- Operation-count model `2 * A.nnz * t + t ^ 3` (`O(N t + t^3)`) for one order-`t` CTA step. -/
noncomputable def ctaIterOps {k l : Type*} (A : Matrix k l ℝ) (t : ℕ) : ℕ := 2 * A.nnz * t + t ^ 3
/-- Explicit arithmetic formula `2 * A.nnz * t + t ^ 3` for `ctaIterOps`. -/
theorem ctaIterOps_def {k l : Type*} (A : Matrix k l ℝ) (t : ℕ) :
    ctaIterOps A t = 2 * A.nnz * t + t ^ 3 := by rfl
/-- Zero-order CTA step requires `0` operations in `ctaIterOps`. -/
@[simp, grind =] theorem ctaIterOps_zero_right {k l : Type*} (A : Matrix k l ℝ) :
    ctaIterOps A 0 = 0 := by simp [ctaIterOps_def]
/-- Upper bound `ctaIterOps A t ≤ 2 * (A.nnz * t + t ^ 3)`. -/
theorem ctaIterOps_le_two_mul {k l : Type*} (A : Matrix k l ℝ) (t : ℕ) :
    ctaIterOps A t ≤ 2 * (A.nnz * t + t ^ 3) := by rw [ctaIterOps_def, Nat.mul_assoc]; omega
omit [DecidableEq m] [DecidableEq n] in
/-- Dense dimension bound `ctaIterOps A t ≤ 2 * (card m * card n) * t + t ^ 3`. -/
theorem ctaIterOps_le_card_bound (A : Matrix m n ℝ) (t : ℕ) :
    ctaIterOps A t ≤ 2 * (Fintype.card m * Fintype.card n) * t + t ^ 3 := by
  rw [ctaIterOps_def]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 A.nnz_le_card_mul)) _
end Main

end Papers.arxiv_2304_12168
