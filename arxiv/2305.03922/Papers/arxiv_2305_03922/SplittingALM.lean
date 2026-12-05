module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03922.VariationalPrelim

/-!
# Multi-Block Splitting Penalty Dual-Primal Augmented Lagrangian Method: Algorithm & Metric

This module formalizes the multi-block splitting penalty dual-primal augmented Lagrangian method
algorithmic updates, harmonic dual step-size repair, blockwise primal subproblem well-posedness,
and block metric matrix `H` positivity properties under standard Lean axioms for
`arXiv:2305.03922v1`:

- **Dual step sizes and algorithmic updates**: harmonic dual step size `splitDualStepSize`
  versus the literal printed step size `splitLiteralStepSize`, strict positivity
  `splitDualStepSize_pos` (via `sum_inv_pos_of_pos`), agreement at `p = 1`, strict inequality
  `splitDualStepSize β < splitLiteralStepSize β` for `2 ≤ p`, projected and unprojected dual
  updates `splitDualUpdate`, `splitEqDualUpdate`, `splitLiteralDualUpdate`, blockwise primal
  objectives `splitPrimalObj`, unique primal subproblem solvability
  `existsUnique_splitPrimalBlock`, deterministic iterations `splitStep`, `splitIter`,
  `splitEqStep`, `splitEqIter`, and trajectory predicates `IsSplitPDPALMTraj`,
  `IsEqSplitPDPALMTraj`, and `IsLiteralSplitPDPALMTraj`.
- **Block metric matrix and positive definiteness**: `splitPrimalBlockDiag`,
  `splitStackedMatrix`, `splitMetricMatrix`, bilinear dot-product identity
  `dotProduct_splitMetricMatrix`, explicit sum-of-squares decomposition
  `quadForm_splitMetricMatrix`, and positive definiteness `posDef_splitMetricMatrix`.

## Main declarations

- `Papers.arxiv_2305_03922.posDef_splitBlockMatrix`,
  `Papers.arxiv_2305_03922.splitDualStepSize`,
  `Papers.arxiv_2305_03922.splitLiteralStepSize`,
  `Papers.arxiv_2305_03922.sum_inv_pos_of_pos`,
  `Papers.arxiv_2305_03922.splitDualStepSize_pos`,
  `Papers.arxiv_2305_03922.splitDualStepSize_lt_splitLiteralStepSize`,
  `Papers.arxiv_2305_03922.splitDualUpdate`, `Papers.arxiv_2305_03922.splitEqDualUpdate`,
  `Papers.arxiv_2305_03922.splitLiteralDualUpdate`, `Papers.arxiv_2305_03922.splitPrimalObj`,
  `Papers.arxiv_2305_03922.existsUnique_splitPrimalBlock`,
  `Papers.arxiv_2305_03922.IsSplitPDPALMTraj`, `Papers.arxiv_2305_03922.IsEqSplitPDPALMTraj`,
  `Papers.arxiv_2305_03922.IsLiteralSplitPDPALMTraj`, `Papers.arxiv_2305_03922.splitIter`,
  `Papers.arxiv_2305_03922.splitEqIter`.
- `Papers.arxiv_2305_03922.splitPrimalBlockDiag`,
  `Papers.arxiv_2305_03922.splitStackedMatrix`,
  `Papers.arxiv_2305_03922.splitMetricMatrix`,
  `Papers.arxiv_2305_03922.dotProduct_splitMetricMatrix`,
  `Papers.arxiv_2305_03922.quadForm_splitMetricMatrix`,
  `Papers.arxiv_2305_03922.posDef_splitMetricMatrix`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`), Section 4:
- Problem (`\label{4.1}`), Algorithm 2 (`\label{4.2}`), variational setup (`\label{4.3}`–
  `\label{4.5}`): `splitDualStepSize`, `splitDualUpdate`, `splitEqDualUpdate`, `splitPrimalObj`,
  `existsUnique_splitPrimalBlock`, `IsSplitPDPALMTraj`, `IsEqSplitPDPALMTraj`, `splitIter`,
  `splitEqIter`.
- Metric matrix `H` (`\label{4.7}`): `splitPrimalBlockDiag`, `splitStackedMatrix`,
  `splitMetricMatrix`.
- Proposition 4.1 (`\label{pro4.1}`): `quadForm_splitMetricMatrix`, `posDef_splitMetricMatrix`.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2305_03922

/-! ### 1. Harmonic vs. Literal Dual Step Size and Splitting Algorithm 2 -/

section Algorithm

private lemma quadForm_gram_ofLp_split {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) v.ofLp = ‖Matrix.toEuclideanLin A v‖ ^ 2 := by
  have hmul : (Aᵀ * A).mulVec v.ofLp = Aᵀ.mulVec (Matrix.toEuclideanLin A v).ofLp := by
    rw [← Matrix.mulVec_mulVec]
    rfl
  rw [quadForm_def, hmul, ← inner_toEuclideanLin_right, ← inner_toEuclideanLin_transpose,
    real_inner_self_eq_norm_sq]

private lemma isSymm_splitBlockMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (β : ℝ) (hQ : Q.IsSymm) :
    (β • (Aᵀ * A) + Q).IsSymm := by
  rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_mul, transpose_transpose, hQ.eq]

/-- Positive semidefiniteness of the blockwise penalty-proximal matrix `β • (Aᵀ * A) + Q` when
`0 ≤ β` and `Q` is positive semidefinite. -/
theorem posSemidef_splitBlockMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hβ : 0 ≤ β) (hQ : Q.PosSemidef) :
    (β • (Aᵀ * A) + Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_splitBlockMatrix A β (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian))) fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hstar : star x = x := rfl
  have hux : u.ofLp = x := rfl
  rw [hstar, ← hux, ← quadForm_def, quadForm_add_matrix, quadForm_smul_matrix,
    quadForm_gram_ofLp_split]
  exact add_nonneg (mul_nonneg hβ (sq_nonneg _)) (quadForm_nonneg_of_posSemidef hQ u.ofLp)

/-- Positive definiteness of the blockwise penalty-proximal matrix `β • (Aᵀ * A) + Q` when
`0 < β` and `Q` is positive definite. -/
theorem posDef_splitBlockMatrix {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hβ : 0 < β) (hQ : Q.PosDef) :
    (β • (Aᵀ * A) + Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_splitBlockMatrix A β (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)))
    fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hstar : star x = x := rfl
  have hux : u.ofLp = x := rfl
  rw [hstar, ← hux, ← quadForm_def, quadForm_add_matrix, quadForm_smul_matrix,
    quadForm_gram_ofLp_split]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hβ.le (sq_nonneg _)) (quadForm_pos_of_posDef hQ hx)

/-- Harmonic dual step size `(∑ i : Fin p, (β i)⁻¹)⁻¹` used in the splitting variational analysis
and metric matrix `H`. -/
noncomputable def splitDualStepSize {p : ℕ} (β : Fin p → ℝ) : ℝ :=
  (∑ i : Fin p, (β i)⁻¹)⁻¹

/-- Definitional unfolding of `splitDualStepSize`. -/
theorem splitDualStepSize_def {p : ℕ} (β : Fin p → ℝ) :
    splitDualStepSize β = (∑ i : Fin p, (β i)⁻¹)⁻¹ :=
  rfl

/-- Literal printed dual step size `∑ i : Fin p, β i` displayed in the splitting update equation
of the source paper. -/
def splitLiteralStepSize {p : ℕ} (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, β i

/-- Definitional unfolding of `splitLiteralStepSize`. -/
theorem splitLiteralStepSize_def {p : ℕ} (β : Fin p → ℝ) :
    splitLiteralStepSize β = ∑ i : Fin p, β i :=
  rfl

/-- Strict positivity of the harmonic sum `∑ i : Fin p, (β i)⁻¹` whenever `p ≠ 0` and every
penalty weight `β i` is positive. -/
theorem sum_inv_pos_of_pos {p : ℕ} [NeZero p] {β : Fin p → ℝ} (hβ : ∀ i, 0 < β i) :
    0 < ∑ i : Fin p, (β i)⁻¹ :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hβ i)) Finset.univ_nonempty

/-- Strict positivity of `splitDualStepSize β` whenever `p ≠ 0` and `∀ i, 0 < β i`. -/
theorem splitDualStepSize_pos {p : ℕ} [NeZero p] {β : Fin p → ℝ} (hβ : ∀ i, 0 < β i) :
    0 < splitDualStepSize β :=
  inv_pos.mpr (sum_inv_pos_of_pos hβ)

/-- Inverse formula `(splitDualStepSize β)⁻¹ = ∑ i : Fin p, (β i)⁻¹`. -/
@[simp, grind =]
theorem inv_splitDualStepSize {p : ℕ} (β : Fin p → ℝ) :
    (splitDualStepSize β)⁻¹ = ∑ i : Fin p, (β i)⁻¹ :=
  inv_inv _

/-- For `p = 1`, the harmonic step size `splitDualStepSize β` equals the literal sum
`splitLiteralStepSize β`. -/
theorem splitDualStepSize_eq_of_p_eq_one (β : Fin 1 → ℝ) :
    splitDualStepSize β = splitLiteralStepSize β := by
  simp [splitDualStepSize_def, splitLiteralStepSize_def]

/-- For `2 ≤ p` and positive weights `β i > 0`, Cauchy–Schwarz yields
`p ^ 2 ≤ (∑ i, (β i)⁻¹) * (∑ i, β i)`, so `splitDualStepSize β < splitLiteralStepSize β`. -/
theorem splitDualStepSize_lt_splitLiteralStepSize {p : ℕ} (hp : 2 ≤ p) {β : Fin p → ℝ}
    (hβ : ∀ i, 0 < β i) :
    splitDualStepSize β < splitLiteralStepSize β := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
    (fun i ↦ (Real.sqrt (β i))⁻¹) (fun i ↦ Real.sqrt (β i))
  have hleft : (∑ i : Fin p, (Real.sqrt (β i))⁻¹ * Real.sqrt (β i)) ^ 2 = (p : ℝ) ^ 2 := by
    have hterm : ∀ i : Fin p, (Real.sqrt (β i))⁻¹ * Real.sqrt (β i) = 1 := fun i ↦
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hβ i)).ne'
    simp [hterm]
  have hright1 : (∑ i : Fin p, ((Real.sqrt (β i))⁻¹) ^ 2) = ∑ i : Fin p, (β i)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hβ i).le]
  have hright2 : (∑ i : Fin p, (Real.sqrt (β i)) ^ 2) = ∑ i : Fin p, β i := by
    refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hβ i).le
  rw [hleft, hright1, hright2] at hcs
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hone_lt : (1 : ℝ) < (∑ i : Fin p, β i) * (∑ i : Fin p, (β i)⁻¹) := by
    have h1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    rw [mul_comm]
    exact lt_of_lt_of_le h1 hcs
  have hsum_inv_pos : 0 < ∑ i : Fin p, (β i)⁻¹ := sum_inv_pos_of_pos hβ
  rw [splitDualStepSize_def, splitLiteralStepSize_def, inv_lt_iff_one_lt_mul₀ hsum_inv_pos]
  exact hone_lt

/-- Unprojected equality-constraint dual update `λ - splitDualStepSize β • multiResidual A b x`
for the multi-block splitting penalty dual-primal ALM. -/
noncomputable def splitEqDualUpdate {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    EuclideanSpace ℝ (Fin m) :=
  lam - splitDualStepSize β • multiResidual A b x

/-- Definitional unfolding of `splitEqDualUpdate`. -/
theorem splitEqDualUpdate_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    splitEqDualUpdate A b β lam x = lam - splitDualStepSize β • multiResidual A b x :=
  rfl

/-- General `Λ`-projected dual update
`projDualCone Λ ... (λ - splitDualStepSize β • multiResidual A b x)` for the multi-block
splitting penalty dual-primal ALM. -/
noncomputable def splitDualUpdate {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    EuclideanSpace ℝ (Fin m) :=
  projDualCone Λ hΛne hΛcl hΛcv (lam - splitDualStepSize β • multiResidual A b x)

/-- Definitional unfolding of `splitDualUpdate`. -/
theorem splitDualUpdate_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    splitDualUpdate Λ hΛne hΛcl hΛcv A b β lam x =
      projDualCone Λ hΛne hΛcl hΛcv (lam - splitDualStepSize β • multiResidual A b x) :=
  rfl

/-- Membership `splitDualUpdate Λ ... A b β lam x ∈ Λ` in the dual constraint set. -/
theorem splitDualUpdate_mem {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    splitDualUpdate Λ hΛne hΛcl hΛcv A b β lam x ∈ Λ :=
  projDualCone_mem Λ hΛne hΛcl hΛcv _

/-- On `eqDualCone m`, `splitDualUpdate` coincides with `splitEqDualUpdate`. -/
@[simp, grind =]
theorem splitDualUpdate_eqDualCone {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    splitDualUpdate (eqDualCone m) hne hcl hcv A b β lam x = splitEqDualUpdate A b β lam x :=
  projDualCone_eqDualCone hne hcl hcv _

/-- Coordinatewise nonnegative-orthant projection formula for `splitDualUpdate` on
`ineqDualCone m`. -/
@[simp, grind =]
theorem splitDualUpdate_ineqDualCone_apply {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (hne : (ineqDualCone m).Nonempty) (hcl : IsClosed (ineqDualCone m))
    (hcv : Convex ℝ (ineqDualCone m))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) (j : Fin m) :
    (splitDualUpdate (ineqDualCone m) hne hcl hcv A b β lam x).ofLp j =
      max ((splitEqDualUpdate A b β lam x).ofLp j) 0 :=
  projDualCone_ineqDualCone_apply hne hcl hcv _ j

/-- Literal printed unprojected dual update `λ - (∑ i, β i) • multiResidual A b x` from the
displayed splitting equation. -/
noncomputable def splitLiteralDualUpdate {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    EuclideanSpace ℝ (Fin m) :=
  lam - splitLiteralStepSize β • multiResidual A b x

/-- Definitional unfolding of `splitLiteralDualUpdate`. -/
theorem splitLiteralDualUpdate_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    splitLiteralDualUpdate A b β lam x = lam - splitLiteralStepSize β • multiResidual A b x :=
  rfl

/-- Blockwise primal subproblem objective
`θ_i(x_i) - ⟪2 • λ^{k+1} - λ^k, A_i x_i - b⟫_ℝ + (β_i / 2) * ‖A_i(x_i - x_i^k)‖^2 +
(1 / 2) * ‖x_i - x_i^k‖_{Q_i}^2` for block `i`. -/
noncomputable def splitPrimalObj {n m : ℕ} (θi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Qi : Matrix (Fin n) (Fin n) ℝ) (βi : ℝ)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m))
    (xi : EuclideanSpace ℝ (Fin n)) : ℝ :=
  θi xi - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin Ai xi - b⟫_ℝ +
    (βi / 2) * ‖Matrix.toEuclideanLin Ai (xi - xik)‖ ^ 2 +
    (1 / 2) * quadForm Qi (xi - xik).ofLp

/-- Definitional unfolding of `splitPrimalObj`. -/
theorem splitPrimalObj_def {n m : ℕ} (θi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Qi : Matrix (Fin n) (Fin n) ℝ) (βi : ℝ)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m))
    (xi : EuclideanSpace ℝ (Fin n)) :
    splitPrimalObj θi Ai b Qi βi xik lam lamNext xi =
      θi xi - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin Ai xi - b⟫_ℝ +
        (βi / 2) * ‖Matrix.toEuclideanLin Ai (xi - xik)‖ ^ 2 +
        (1 / 2) * quadForm Qi (xi - xik).ofLp :=
  rfl

/-- Combined-matrix form of `splitPrimalObj` using `β_i • (A_iᵀ * A_i) + Q_i`. -/
theorem splitPrimalObj_eq_combined_quadForm {n m : ℕ} (θi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Qi : Matrix (Fin n) (Fin n) ℝ) (βi : ℝ)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m))
    (xi : EuclideanSpace ℝ (Fin n)) :
    splitPrimalObj θi Ai b Qi βi xik lam lamNext xi =
      θi xi - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin Ai xi - b⟫_ℝ +
        (1 / 2) * quadForm (βi • (Aiᵀ * Ai) + Qi) (xi - xik).ofLp := by
  rw [splitPrimalObj_def, quadForm_add_matrix, quadForm_smul_matrix, quadForm_gram_ofLp_split]
  ring

/-- Decomposition of `splitPrimalObj` as `θ_i + quadRegTerm`. -/
theorem splitPrimalObj_eq_add_quadRegTerm {n m : ℕ} (θi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Qi : Matrix (Fin n) (Fin n) ℝ) (βi : ℝ)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m))
    (xi : EuclideanSpace ℝ (Fin n)) :
    splitPrimalObj θi Ai b Qi βi xik lam lamNext xi =
      θi xi + quadRegTerm (Matrix.toEuclideanLin Aiᵀ ((2 : ℝ) • lamNext - lam))
        ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ (βi • (Aiᵀ * Ai) + Qi) xik xi := by
  rw [splitPrimalObj_eq_combined_quadForm, quadRegTerm_def, inner_sub_right]
  have hadj : ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin Ai xi⟫_ℝ =
      ⟪Matrix.toEuclideanLin Aiᵀ ((2 : ℝ) • lamNext - lam), xi⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  rw [hadj]
  ring

/-- Single-step relation of the `Λ`-projected multi-block splitting penalty dual-primal ALM. -/
def IsSplitPDPALMStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω ωNext : MultiPrimalDual p d m) : Prop :=
  ωNext.snd = splitDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
    ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
      IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) (ω.fst.ofLp i) ω.snd ωNext.snd)
        (X i) (ωNext.fst.ofLp i)

/-- Definitional unfolding of `IsSplitPDPALMStep`. -/
theorem isSplitPDPALMStep_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω ωNext : MultiPrimalDual p d m) :
    IsSplitPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β ω ωNext =
      (ωNext.snd = splitDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i)) :=
  rfl

@[simp, grind =]
theorem isSplitPDPALMStep_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    {ω ωNext : MultiPrimalDual p d m} :
    IsSplitPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β ω ωNext ↔
      ωNext.snd = splitDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i) :=
  Iff.rfl

/-- Trajectory predicate for a sequence generated by the `Λ`-projected multi-block splitting
penalty dual-primal ALM. -/
def IsSplitPDPALMTraj {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω : ℕ → MultiPrimalDual p d m) : Prop :=
  ∀ k : ℕ, IsSplitPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1))

/-- Definitional unfolding of `IsSplitPDPALMTraj`. -/
theorem isSplitPDPALMTraj_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω : ℕ → MultiPrimalDual p d m) :
    IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω =
      ∀ k : ℕ, IsSplitPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1)) :=
  rfl

@[simp, grind =]
theorem isSplitPDPALMTraj_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    {ω : ℕ → MultiPrimalDual p d m} :
    IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β ω ↔
      ∀ k : ℕ, IsSplitPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1)) :=
  Iff.rfl

/-- Single-step relation of the unprojected equality-constraint multi-block splitting penalty
dual-primal ALM. -/
def IsEqSplitPDPALMStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω ωNext : MultiPrimalDual p d m) : Prop :=
  ωNext.snd = splitEqDualUpdate A b β ω.snd ω.fst ∧
    ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
      IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) (ω.fst.ofLp i) ω.snd ωNext.snd)
        (X i) (ωNext.fst.ofLp i)

/-- Definitional unfolding of `IsEqSplitPDPALMStep`. -/
theorem isEqSplitPDPALMStep_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω ωNext : MultiPrimalDual p d m) :
    IsEqSplitPDPALMStep θ X A b Q β ω ωNext =
      (ωNext.snd = splitEqDualUpdate A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i)) :=
  rfl

@[simp, grind =]
theorem isEqSplitPDPALMStep_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    {ω ωNext : MultiPrimalDual p d m} :
    IsEqSplitPDPALMStep θ X A b Q β ω ωNext ↔
      ωNext.snd = splitEqDualUpdate A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i) :=
  Iff.rfl

/-- Trajectory predicate for a sequence generated by the unprojected equality-constraint
multi-block splitting penalty dual-primal ALM. -/
def IsEqSplitPDPALMTraj {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω : ℕ → MultiPrimalDual p d m) : Prop :=
  ∀ k : ℕ, IsEqSplitPDPALMStep θ X A b Q β (ω k) (ω (k + 1))

/-- Definitional unfolding of `IsEqSplitPDPALMTraj`. -/
theorem isEqSplitPDPALMTraj_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω : ℕ → MultiPrimalDual p d m) :
    IsEqSplitPDPALMTraj θ X A b Q β ω =
      ∀ k : ℕ, IsEqSplitPDPALMStep θ X A b Q β (ω k) (ω (k + 1)) :=
  rfl

@[simp, grind =]
theorem isEqSplitPDPALMTraj_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    {ω : ℕ → MultiPrimalDual p d m} :
    IsEqSplitPDPALMTraj θ X A b Q β ω ↔
      ∀ k : ℕ, IsEqSplitPDPALMStep θ X A b Q β (ω k) (ω (k + 1)) :=
  Iff.rfl

/-- Equivalence between `IsSplitPDPALMStep` on `eqDualCone m` and `IsEqSplitPDPALMStep`. -/
theorem isSplitPDPALMStep_eqDualCone_iff_isEqSplitPDPALMStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    {ω ωNext : MultiPrimalDual p d m} :
    IsSplitPDPALMStep θ X (eqDualCone m) hne hcl hcv A b Q β ω ωNext ↔
      IsEqSplitPDPALMStep θ X A b Q β ω ωNext := by
  simp [isSplitPDPALMStep_iff, isEqSplitPDPALMStep_iff]

/-- Equivalence between `IsSplitPDPALMTraj` on `eqDualCone m` and `IsEqSplitPDPALMTraj`. -/
theorem isSplitPDPALMTraj_eqDualCone_iff_isEqSplitPDPALMTraj {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    {ω : ℕ → MultiPrimalDual p d m} :
    IsSplitPDPALMTraj θ X (eqDualCone m) hne hcl hcv A b Q β ω ↔
      IsEqSplitPDPALMTraj θ X A b Q β ω := by
  simp [isSplitPDPALMTraj_iff, isEqSplitPDPALMTraj_iff]

/-- Trajectory predicate for a sequence generated by the literal printed unprojected dual step
`splitLiteralDualUpdate`. -/
def IsLiteralSplitPDPALMTraj {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω : ℕ → MultiPrimalDual p d m) : Prop :=
  ∀ k : ℕ, (ω (k + 1)).snd = splitLiteralDualUpdate A b β (ω k).snd (ω k).fst ∧
    ∀ i : Fin p, (ω (k + 1)).fst.ofLp i ∈ X i ∧
      IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) ((ω k).fst.ofLp i) (ω k).snd
        (ω (k + 1)).snd) (X i) ((ω (k + 1)).fst.ofLp i)

/-- Definitional unfolding of `IsLiteralSplitPDPALMTraj`. -/
theorem isLiteralSplitPDPALMTraj_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (ω : ℕ → MultiPrimalDual p d m) :
    IsLiteralSplitPDPALMTraj θ X A b Q β ω =
      ∀ k : ℕ, (ω (k + 1)).snd = splitLiteralDualUpdate A b β (ω k).snd (ω k).fst ∧
        ∀ i : Fin p, (ω (k + 1)).fst.ofLp i ∈ X i ∧
          IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) ((ω k).fst.ofLp i) (ω k).snd
            (ω (k + 1)).snd) (X i) ((ω (k + 1)).fst.ofLp i) :=
  rfl

@[simp, grind =]
theorem isLiteralSplitPDPALMTraj_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} {β : Fin p → ℝ}
    {ω : ℕ → MultiPrimalDual p d m} :
    IsLiteralSplitPDPALMTraj θ X A b Q β ω ↔
      ∀ k : ℕ, (ω (k + 1)).snd = splitLiteralDualUpdate A b β (ω k).snd (ω k).fst ∧
        ∀ i : Fin p, (ω (k + 1)).fst.ofLp i ∈ X i ∧
          IsMinOn (splitPrimalObj (θ i) (A i) b (Q i) (β i) ((ω k).fst.ofLp i) (ω k).snd
            (ω (k + 1)).snd) (X i) ((ω (k + 1)).fst.ofLp i) :=
  Iff.rfl

/-- Existence and uniqueness of the blockwise primal subproblem minimizer for block `i` when
`X_i` is nonempty closed convex, `θ_i` is convex and lower semicontinuous on `X_i`, `0 < β_i`,
and `Q_i` is positive definite. -/
theorem existsUnique_splitPrimalBlock {n m : ℕ}
    {Xi : Set (EuclideanSpace ℝ (Fin n))} (hXine : Xi.Nonempty) (hXicl : IsClosed Xi)
    {θi : EuclideanSpace ℝ (Fin n) → ℝ} (hθi : ConvexOn ℝ Xi θi)
    (hθi_lsc : LowerSemicontinuousOn θi Xi)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {Qi : Matrix (Fin n) (Fin n) ℝ} {βi : ℝ} (hβi : 0 < βi) (hQi : Qi.PosDef)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    ∃! xiNext : EuclideanSpace ℝ (Fin n),
      xiNext ∈ Xi ∧ IsMinOn (splitPrimalObj θi Ai b Qi βi xik lam lamNext) Xi xiNext := by
  have heq : splitPrimalObj θi Ai b Qi βi xik lam lamNext =
      fun xi ↦ θi xi + quadRegTerm (Matrix.toEuclideanLin Aiᵀ ((2 : ℝ) • lamNext - lam))
        ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ (βi • (Aiᵀ * Ai) + Qi) xik xi := by
    ext xi
    exact splitPrimalObj_eq_add_quadRegTerm θi Ai b Qi βi xik lam lamNext xi
  rw [heq]
  exact existsUnique_quadRegMinOn hXine hXicl hθi hθi_lsc _ _
    (posDef_splitBlockMatrix Ai hβi hQi) xik

/-- Unique primal minimizer selector for a single block `i`. -/
noncomputable def splitPrimalBlock {n m : ℕ}
    (Xi : Set (EuclideanSpace ℝ (Fin n))) (hXine : Xi.Nonempty) (hXicl : IsClosed Xi)
    (θi : EuclideanSpace ℝ (Fin n) → ℝ) (hθi : ConvexOn ℝ Xi θi)
    (hθi_lsc : LowerSemicontinuousOn θi Xi)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Qi : Matrix (Fin n) (Fin n) ℝ) (βi : ℝ) (hβi : 0 < βi) (hQi : Qi.PosDef)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  (existsUnique_splitPrimalBlock hXine hXicl hθi hθi_lsc Ai b hβi hQi xik lam lamNext).choose

/-- Membership `splitPrimalBlock ... ∈ Xi`. -/
theorem splitPrimalBlock_mem {n m : ℕ}
    (Xi : Set (EuclideanSpace ℝ (Fin n))) (hXine : Xi.Nonempty) (hXicl : IsClosed Xi)
    (θi : EuclideanSpace ℝ (Fin n) → ℝ) (hθi : ConvexOn ℝ Xi θi)
    (hθi_lsc : LowerSemicontinuousOn θi Xi)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Qi : Matrix (Fin n) (Fin n) ℝ) (βi : ℝ) (hβi : 0 < βi) (hQi : Qi.PosDef)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    splitPrimalBlock Xi hXine hXicl θi hθi hθi_lsc Ai b Qi βi hβi hQi xik lam lamNext ∈ Xi :=
  (existsUnique_splitPrimalBlock hXine hXicl hθi hθi_lsc Ai b hβi hQi
    xik lam lamNext).choose_spec.1.1

/-- Optimality `IsMinOn (splitPrimalObj ...) Xi (splitPrimalBlock ...)`. -/
theorem splitPrimalBlock_isMinOn {n m : ℕ}
    (Xi : Set (EuclideanSpace ℝ (Fin n))) (hXine : Xi.Nonempty) (hXicl : IsClosed Xi)
    (θi : EuclideanSpace ℝ (Fin n) → ℝ) (hθi : ConvexOn ℝ Xi θi)
    (hθi_lsc : LowerSemicontinuousOn θi Xi)
    (Ai : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Qi : Matrix (Fin n) (Fin n) ℝ) (βi : ℝ) (hβi : 0 < βi) (hQi : Qi.PosDef)
    (xik : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (splitPrimalObj θi Ai b Qi βi xik lam lamNext) Xi
      (splitPrimalBlock Xi hXine hXicl θi hθi hθi_lsc Ai b Qi βi hβi hQi xik lam lamNext) :=
  (existsUnique_splitPrimalBlock hXine hXicl hθi hθi_lsc Ai b hβi hQi
    xik lam lamNext).choose_spec.1.2

/-- Deterministic single-step operator of the `Λ`-projected multi-block splitting penalty
dual-primal ALM. -/
noncomputable def splitStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω : MultiPrimalDual p d m) : MultiPrimalDual p d m :=
  let lamNext := splitDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst
  mkMultiPrimalDual
    (WithLp.toLp 2 fun i ↦ splitPrimalBlock (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i)
      (A i) b (Q i) (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd lamNext)
    lamNext

/-- Definitional unfolding of `splitStep`. -/
theorem splitStep_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω : MultiPrimalDual p d m) :
    splitStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω =
      mkMultiPrimalDual
        (WithLp.toLp 2 fun i ↦ splitPrimalBlock (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i)
          (A i) b (Q i) (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd
          (splitDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst))
        (splitDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst) :=
  rfl

/-- `splitStep` satisfies `IsSplitPDPALMStep`. -/
theorem isSplitPDPALMStep_splitStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω : MultiPrimalDual p d m) :
    IsSplitPDPALMStep θ X Λ hΛne hΛcl hΛcv A b Q β ω
      (splitStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω) := by
  refine ⟨rfl, fun i ↦ ⟨?_, ?_⟩⟩
  · exact splitPrimalBlock_mem (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i) (A i) b (Q i)
      (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd _
  · exact splitPrimalBlock_isMinOn (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i) (A i) b (Q i)
      (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd _

/-- Concrete iterate sequence generated by `splitStep` from initial iterate `ω₀`. -/
noncomputable def splitIter {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) : ℕ → MultiPrimalDual p d m
  | 0 => ω₀
  | k + 1 =>
      splitStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ
        (splitIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ k)

@[simp, grind =]
theorem splitIter_zero {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) :
    splitIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ 0 = ω₀ :=
  rfl

@[simp, grind =]
theorem splitIter_succ {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) (k : ℕ) :
    splitIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ (k + 1) =
      splitStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ
        (splitIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ k) :=
  rfl

/-- Every `splitIter` sequence is a valid `IsSplitPDPALMTraj` trajectory. -/
theorem isSplitPDPALMTraj_splitIter {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) :
    IsSplitPDPALMTraj θ X Λ hΛne hΛcl hΛcv A b Q β
      (splitIter X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ ω₀) :=
  fun _ ↦ isSplitPDPALMStep_splitStep X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ _

/-- Deterministic single-step operator of the unprojected equality-constraint multi-block splitting
penalty dual-primal ALM. -/
noncomputable def splitEqStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω : MultiPrimalDual p d m) : MultiPrimalDual p d m :=
  let lamNext := splitEqDualUpdate A b β ω.snd ω.fst
  mkMultiPrimalDual
    (WithLp.toLp 2 fun i ↦ splitPrimalBlock (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i)
      (A i) b (Q i) (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd lamNext)
    lamNext

/-- Definitional unfolding of `splitEqStep`. -/
theorem splitEqStep_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω : MultiPrimalDual p d m) :
    splitEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω =
      mkMultiPrimalDual
        (WithLp.toLp 2 fun i ↦ splitPrimalBlock (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i)
          (A i) b (Q i) (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd
          (splitEqDualUpdate A b β ω.snd ω.fst))
        (splitEqDualUpdate A b β ω.snd ω.fst) :=
  rfl

/-- On `eqDualCone m`, `splitStep` coincides with `splitEqStep`. -/
@[simp, grind =]
theorem splitStep_eqDualCone {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω : MultiPrimalDual p d m) :
    splitStep X hXne hXcl (eqDualCone m) hne hcl hcv θ hθ hθ_lsc A b Q β hβ hQ ω =
      splitEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω := by
  simp [splitStep_def, splitEqStep_def]

/-- `splitEqStep` satisfies `IsEqSplitPDPALMStep`. -/
theorem isEqSplitPDPALMStep_splitEqStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω : MultiPrimalDual p d m) :
    IsEqSplitPDPALMStep θ X A b Q β ω
      (splitEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω) := by
  refine ⟨rfl, fun i ↦ ⟨?_, ?_⟩⟩
  · exact splitPrimalBlock_mem (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i) (A i) b (Q i)
      (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd _
  · exact splitPrimalBlock_isMinOn (X i) (hXne i) (hXcl i) (θ i) (hθ i) (hθ_lsc i) (A i) b (Q i)
      (β i) (hβ i) (hQ i) (ω.fst.ofLp i) ω.snd _

/-- Concrete iterate sequence generated by `splitEqStep` from initial iterate `ω₀`. -/
noncomputable def splitEqIter {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) : ℕ → MultiPrimalDual p d m
  | 0 => ω₀
  | k + 1 =>
      splitEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ
        (splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ k)

@[simp, grind =]
theorem splitEqIter_zero {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) :
    splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ 0 = ω₀ :=
  rfl

@[simp, grind =]
theorem splitEqIter_succ {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) (k : ℕ) :
    splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ (k + 1) =
      splitEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ
        (splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ k) :=
  rfl

/-- On `eqDualCone m`, `splitIter` coincides with `splitEqIter` at every step. -/
@[simp, grind =]
theorem splitIter_eqDualCone {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) (k : ℕ) :
    splitIter X hXne hXcl (eqDualCone m) hne hcl hcv θ hθ hθ_lsc A b Q β hβ hQ ω₀ k =
      splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Every `splitEqIter` sequence is a valid `IsEqSplitPDPALMTraj` trajectory. -/
theorem isEqSplitPDPALMTraj_splitEqIter {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef)
    (ω₀ : MultiPrimalDual p d m) :
    IsEqSplitPDPALMTraj θ X A b Q β
      (splitEqIter X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ ω₀) :=
  fun _ ↦ isEqSplitPDPALMStep_splitEqStep X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ _

end Algorithm

/-! ### 2. Block Metric Matrix, Sum-of-Squares Decomposition, and Positive Definiteness -/

section MetricMatrix

/-- Block-diagonal primal matrix `diag(β_1 A_1ᵀ A_1 + Q_1, ..., β_p A_pᵀ A_p + Q_p)` indexed on
`Σ i : Fin p, Fin (d i)`. -/
def splitPrimalBlockDiag {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ) :
    Matrix (Σ i : Fin p, Fin (d i)) (Σ i : Fin p, Fin (d i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ β i • ((A i)ᵀ * A i) + Q i

/-- Definitional unfolding of `splitPrimalBlockDiag`. -/
theorem splitPrimalBlockDiag_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ) :
    splitPrimalBlockDiag A Q β =
      Matrix.blockDiagonal' fun i ↦ β i • ((A i)ᵀ * A i) + Q i :=
  rfl

/-- Stacked constraint matrix `[A_1 ... A_p]` mapping `Σ i : Fin p, Fin (d i)` into `Fin m`. -/
def splitStackedMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) :
    Matrix (Fin m) (Σ i : Fin p, Fin (d i)) ℝ :=
  Matrix.of fun j s ↦ A s.1 j s.2

/-- Definitional unfolding of `splitStackedMatrix`. -/
theorem splitStackedMatrix_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) :
    splitStackedMatrix A = Matrix.of fun j s ↦ A s.1 j s.2 :=
  rfl

/-- Multi-block metric matrix `H` for the splitting penalty dual-primal ALM. -/
noncomputable def splitMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ) :
    Matrix ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (splitPrimalBlockDiag A Q β) (-(splitStackedMatrix A)ᵀ)
    (-(splitStackedMatrix A)) ((∑ i : Fin p, (β i)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Definitional unfolding of `splitMetricMatrix`. -/
theorem splitMetricMatrix_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ) :
    splitMetricMatrix A Q β =
      Matrix.fromBlocks (splitPrimalBlockDiag A Q β) (-(splitStackedMatrix A)ᵀ)
        (-(splitStackedMatrix A)) ((∑ i : Fin p, (β i)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
  rfl

/-- Symmetry of `splitMetricMatrix A Q β` whenever every block `Q i` is symmetric. -/
theorem isSymm_splitMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ} (β : Fin p → ℝ)
    (hQ : ∀ i, (Q i).IsSymm) :
    (splitMetricMatrix A Q β).IsSymm := by
  have hdiag : (splitPrimalBlockDiag A Q β).IsSymm := by
    rw [Matrix.IsSymm, splitPrimalBlockDiag_def, Matrix.blockDiagonal'_transpose]
    congr 1
    ext i r s
    exact congrArg (fun M : Matrix (Fin (d i)) (Fin (d i)) ℝ ↦ M r s)
      (isSymm_splitBlockMatrix (A i) (β i) (hQ i)).eq
  rw [Matrix.IsSymm, splitMetricMatrix_def, Matrix.fromBlocks_transpose, hdiag.eq,
    transpose_neg, transpose_neg, transpose_transpose, transpose_smul, transpose_one]

private lemma dotProduct_splitPrimalBlockDiag {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (x y : MultiPrimal p d) :
    dotProduct (fun s : Σ i : Fin p, Fin (d i) ↦ (x.ofLp s.1).ofLp s.2)
        ((splitPrimalBlockDiag A Q β).mulVec (fun s ↦ (y.ofLp s.1).ofLp s.2)) =
      ∑ i : Fin p,
        ⟪x.ofLp i, Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i) (y.ofLp i)⟫_ℝ := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma, splitPrimalBlockDiag_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_toEuclideanLin_right]
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hji
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne (M := fun i ↦ β i • ((A i)ᵀ * A i) + Q i) r s hji.symm,
        zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma dotProduct_splitStackedMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    dotProduct lam.ofLp
        ((splitStackedMatrix A).mulVec (fun s : Σ i : Fin p, Fin (d i) ↦ (x.ofLp s.1).ofLp s.2)) =
      ∑ i : Fin p, ⟪lam, Matrix.toEuclideanLin (A i) (x.ofLp i)⟫_ℝ := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma, splitStackedMatrix_def, Matrix.of_apply]
  have hlhs : (∑ j : Fin m, lam.ofLp j * ∑ i : Fin p, ∑ r : Fin (d i),
      A i j r * (x.ofLp i).ofLp r) =
      ∑ j : Fin m, ∑ i : Fin p, lam.ofLp j * ∑ r : Fin (d i), A i j r * (x.ofLp i).ofLp r := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial]
  exact mul_comm (lam.ofLp j) _

private lemma dotProduct_splitStackedMatrix_transpose {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (x : MultiPrimal p d) (lam : EuclideanSpace ℝ (Fin m)) :
    dotProduct (fun s : Σ i : Fin p, Fin (d i) ↦ (x.ofLp s.1).ofLp s.2)
        ((splitStackedMatrix A)ᵀ.mulVec lam.ofLp) =
      ∑ i : Fin p, ⟪x.ofLp i, Matrix.toEuclideanLin (A i)ᵀ lam⟫_ℝ := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm,
    dotProduct_splitStackedMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_toEuclideanLin_transpose, real_inner_comm]

/-- Bilinear expansion of `dotProduct (multiPrimalDualEquiv p d m u).ofLp
((splitMetricMatrix A Q β).mulVec (multiPrimalDualEquiv p d m v).ofLp)`. -/
theorem dotProduct_splitMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ) (β : Fin p → ℝ)
    (u v : MultiPrimalDual p d m) :
    dotProduct (multiPrimalDualEquiv p d m u).ofLp
        ((splitMetricMatrix A Q β).mulVec (multiPrimalDualEquiv p d m v).ofLp) =
      (∑ i : Fin p,
        ⟪u.fst.ofLp i, Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i) (v.fst.ofLp i) -
          Matrix.toEuclideanLin (A i)ᵀ v.snd⟫_ℝ) +
        ⟪u.snd, -(∑ i : Fin p, Matrix.toEuclideanLin (A i) (v.fst.ofLp i)) +
          (∑ i : Fin p, (β i)⁻¹) • v.snd⟫_ℝ := by
  rw [ofLp_multiPrimalDualEquiv, ofLp_multiPrimalDualEquiv, splitMetricMatrix_def,
    Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  congr 1
  · rw [dotProduct_add, neg_mulVec, dotProduct_neg]
    change dotProduct (fun s : Σ i : Fin p, Fin (d i) ↦ (u.fst.ofLp s.1).ofLp s.2)
        ((splitPrimalBlockDiag A Q β).mulVec (fun s ↦ (v.fst.ofLp s.1).ofLp s.2)) +
      -dotProduct (fun s : Σ i : Fin p, Fin (d i) ↦ (u.fst.ofLp s.1).ofLp s.2)
        ((splitStackedMatrix A)ᵀ.mulVec v.snd.ofLp) = _
    rw [dotProduct_splitPrimalBlockDiag, dotProduct_splitStackedMatrix_transpose,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (inner_sub_right _ _ _).symm
  · rw [dotProduct_add, neg_mulVec, dotProduct_neg, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, inner_add_right, inner_neg_right, inner_sum, real_inner_smul_right]
    change -dotProduct u.snd.ofLp
        ((splitStackedMatrix A).mulVec (fun s ↦ (v.fst.ofLp s.1).ofLp s.2)) +
      (∑ i : Fin p, (β i)⁻¹) * dotProduct u.snd.ofLp v.snd.ofLp = _
    rw [dotProduct_splitStackedMatrix]
    congr 2
    rw [PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Sum-of-squares decomposition for `splitMetricMatrix`:
`ωᵀ H ω = ∑ i, ‖(√(β i))⁻¹ • λ - √(β i) • A_i x_i‖ ^ 2 + ∑ i, quadForm (Q i) x_i`
whenever `∀ i, 0 < β i`. -/
theorem quadForm_splitMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    {β : Fin p → ℝ} (hβ : ∀ i, 0 < β i) (ω : MultiPrimalDual p d m) :
    quadForm (splitMetricMatrix A Q β) (multiPrimalDualEquiv p d m ω).ofLp =
      (∑ i : Fin p, ‖(Real.sqrt (β i))⁻¹ • ω.snd -
          Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2) +
        ∑ i : Fin p, quadForm (Q i) (ω.fst.ofLp i).ofLp := by
  rw [quadForm_def, dotProduct_splitMetricMatrix]
  have hlhs_fst :
      (∑ i : Fin p,
        ⟪ω.fst.ofLp i, Matrix.toEuclideanLin (β i • ((A i)ᵀ * A i) + Q i) (ω.fst.ofLp i) -
          Matrix.toEuclideanLin (A i)ᵀ ω.snd⟫_ℝ) =
      (∑ i : Fin p, (β i * ‖Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2 -
          ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ)) +
        ∑ i : Fin p, quadForm (Q i) (ω.fst.ofLp i).ofLp := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, inner_toEuclideanLin_right, ← quadForm_def, quadForm_add_matrix,
      quadForm_smul_matrix, quadForm_gram_ofLp_split, ← inner_toEuclideanLin_transpose,
      real_inner_comm (Matrix.toEuclideanLin (A i) (ω.fst.ofLp i))]
    ring
  have hlhs_snd :
      ⟪ω.snd, -(∑ i : Fin p, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)) +
          (∑ i : Fin p, (β i)⁻¹) • ω.snd⟫_ℝ =
      ∑ i : Fin p, ((β i)⁻¹ * ‖ω.snd‖ ^ 2 -
          ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ) := by
    rw [inner_add_right, inner_neg_right, inner_sum, real_inner_smul_right,
      real_inner_self_eq_norm_sq, Finset.sum_sub_distrib, ← Finset.sum_mul, add_comm,
      sub_eq_add_neg]
  have hrhs :
      (∑ i : Fin p, ‖(Real.sqrt (β i))⁻¹ • ω.snd -
          Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2) =
      ∑ i : Fin p, ((β i)⁻¹ * ‖ω.snd‖ ^ 2 -
          2 * ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ +
          β i * ‖Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsβ : 0 < Real.sqrt (β i) := Real.sqrt_pos.mpr (hβ i)
    have hsq_sqrt : Real.sqrt (β i) ^ 2 = β i := Real.sq_sqrt (hβ i).le
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsβ.le),
      Real.norm_of_nonneg hsβ.le, mul_pow, mul_pow, inv_pow, hsq_sqrt,
      real_inner_smul_left, real_inner_smul_right]
    have hcancel : (Real.sqrt (β i))⁻¹ *
        (Real.sqrt (β i) * ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ) =
        ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ := by
      rw [← mul_assoc, inv_mul_cancel₀ hsβ.ne', one_mul]
    linarith [hcancel]
  rw [hlhs_fst, hlhs_snd, hrhs, add_comm, ← add_assoc]
  congr 1
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive definiteness of `splitMetricMatrix A Q β` when `p ≠ 0`, `∀ i, 0 < β i`, and
`∀ i, (Q i).PosDef`. -/
theorem posDef_splitMetricMatrix {p : ℕ} [NeZero p] {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} (hβ : ∀ i, 0 < β i) (hQ : ∀ i, (Q i).PosDef) :
    (splitMetricMatrix A Q β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_splitMetricMatrix A β fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hQ i).isHermitian))
    fun v hv ↦ ?_
  let u : EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) := WithLp.toLp 2 v
  let ω : MultiPrimalDual p d m := (multiPrimalDualEquiv p d m).symm u
  have hω_ofLp : (multiPrimalDualEquiv p d m ω).ofLp = v := by
    simp [ω, u]
  have hstar : star v = v := rfl
  rw [hstar, ← hω_ofLp, ← quadForm_def, quadForm_splitMetricMatrix A Q hβ ω]
  by_cases hfst : ∀ i : Fin p, ω.fst.ofLp i = 0
  · have hsnd : ω.snd ≠ 0 := by
      intro hsnd0
      apply hv
      have hωfst0 : ω.fst = 0 := by
        apply WithLp.ofLp_injective 2
        ext i r
        rw [hfst i]
        rfl
      have hω0 : ω = 0 := by
        apply WithLp.ofLp_injective 2
        exact Prod.ext hωfst0 hsnd0
      rw [← hω_ofLp, hω0, map_zero]
      rfl
    have hq_zero : ∑ i : Fin p, quadForm (Q i) (ω.fst.ofLp i).ofLp = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hfst i]; exact quadForm_zero (Q i)
    rw [hq_zero, add_zero]
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ?_
    refine ⟨0, Finset.mem_univ 0, ?_⟩
    rw [hfst 0, map_zero, smul_zero, sub_zero]
    have hsβ_inv : 0 < (Real.sqrt (β 0))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (hβ 0))
    exact sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero hsβ_inv.ne' hsnd))
  · push Not at hfst
    obtain ⟨i₀, hi₀⟩ := hfst
    have hi₀_ofLp : (ω.fst.ofLp i₀).ofLp ≠ 0 := fun h0 ↦ hi₀ (WithLp.ofLp_injective 2 h0)
    have hsum_nn : 0 ≤ ∑ i : Fin p, ‖(Real.sqrt (β i))⁻¹ • ω.snd -
        Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hq_pos : 0 < ∑ i : Fin p, quadForm (Q i) (ω.fst.ofLp i).ofLp :=
      Finset.sum_pos' (fun i _ ↦ quadForm_nonneg_of_posSemidef (hQ i).posSemidef _)
        ⟨i₀, Finset.mem_univ i₀, quadForm_pos_of_posDef (hQ i₀) hi₀_ofLp⟩
    exact add_pos_of_nonneg_of_pos hsum_nn hq_pos

end MetricMatrix

end Papers.arxiv_2305_03922
