module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, Kevin Harms, "Half precision
   wave simulation", arXiv:2310.00236, https://arxiv.org/abs/2310.00236. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredFourthOrder
public import PaperLib.NumericalAnalysis.FiniteDifference.StaggeredLeapfrog
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2310_00236.ElasticWave

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Staggered Elastic Leapfrog, CFL Stability, and Marmousi2 fp16 Range

Formalization of the discrete staggered fourth-order elastic leapfrog scheme, CFL stability
analysis, and Marmousi2 IEEE-754 `fp16` dynamic-range verification from Appendix A of Longfei
Gao and Kevin Harms, *Half precision wave simulation* (`arXiv:2310.00236`,
https://arxiv.org/abs/2310.00236), proved under standard Lean axioms:

1. **Discrete staggered fourth-order elastic leapfrog and CFL stability**: `elasticCouplingMatrix`,
   `elasticMv`, `elasticMp`, `elasticMpInv`, `elasticLeapfrog_energy_step_eq`,
   `elasticLeapfrog_energy_conserved`, `elasticDivCurl_identity`, uniform and heterogeneous CFL
   `PosDef` stability, strict energy positivity, and `elasticLeapfrog_fourByFour_witness`.
2. **Marmousi2 `fp16` range**: `marmousi2_params_in_fp16_normal_range` and Poisson-solid witness.

## Main declarations

* `Papers.arxiv_2310_00236.elasticCouplingMatrix`, `Papers.arxiv_2310_00236.elasticMv`,
  `Papers.arxiv_2310_00236.elasticMp`, `Papers.arxiv_2310_00236.elasticMpInv`,
  `Papers.arxiv_2310_00236.elasticLeapfrogStep`,
  `Papers.arxiv_2310_00236.elasticLeapfrogTraj`,
  `Papers.arxiv_2310_00236.elasticLeapfrog_energy_step_eq`,
  `Papers.arxiv_2310_00236.elasticLeapfrog_energy_conserved`,
  `Papers.arxiv_2310_00236.elasticDivCurl_identity`,
  `Papers.arxiv_2310_00236.elasticCFL_uniform_posDef`,
  `Papers.arxiv_2310_00236.elasticLeapfrogEnergy_pos_of_uniform_cfl`,
  `Papers.arxiv_2310_00236.elasticCFL_heterogeneous_posDef`,
  `Papers.arxiv_2310_00236.elasticLeapfrogEnergy_pos_of_heterogeneous_cfl`,
  `Papers.arxiv_2310_00236.elasticLeapfrog_fourByFour_witness`.
* `Papers.arxiv_2310_00236.marmousi2_params_in_fp16_normal_range`,
  `Papers.arxiv_2310_00236.marmousi2_lambda_poisson_zero_witness`.

## Source correspondence

* `main.tex`, Appendix A (`\label{App_elastic}`, lines 1080–1165):
  discrete staggered leapfrog energy conservation (lines 1100–1164) and Marmousi2 range
  (lines 1086–1087).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_00236

open PaperLib

/-! ### 3. Discrete Staggered Fourth-Order Elastic Leapfrog and CFL Stability -/

section DiscreteElasticLeapfrog

/-- Staggered fourth-order elastic coupling matrix `G` mapping stress components
`(σ_xx, σ_yy, σ_xy)` to velocity right-hand sides `(vx, vy)`. -/
noncomputable def elasticCouplingMatrix (Nx Ny : ℕ) (hx hy : ℝ) :
    Matrix ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny)) (Fin 3 × (ZMod Nx × ZMod Ny)) ℝ :=
  Matrix.of fun a b ↦ match a, b.1 with
    | Sum.inl p, 0 => Matrix.staggered4DiffPlusX Nx Ny hx p b.2 | Sum.inl _, 1 => 0
    | Sum.inl p, 2 => Matrix.staggered4DiffMinusY Nx Ny hy p b.2 | Sum.inr _, 0 => 0
    | Sum.inr p, 1 => Matrix.staggered4DiffPlusY Nx Ny hy p b.2
    | Sum.inr p, 2 => Matrix.staggered4DiffMinusX Nx Ny hx p b.2

/-- Definitional expansion of `elasticCouplingMatrix`. -/
theorem elasticCouplingMatrix_def (Nx Ny : ℕ) (hx hy : ℝ) :
    elasticCouplingMatrix Nx Ny hx hy =
      Matrix.of fun a b ↦ match a, b.1 with
        | Sum.inl p, 0 => Matrix.staggered4DiffPlusX Nx Ny hx p b.2 | Sum.inl _, 1 => 0
        | Sum.inl p, 2 => Matrix.staggered4DiffMinusY Nx Ny hy p b.2 | Sum.inr _, 0 => 0
        | Sum.inr p, 1 => Matrix.staggered4DiffPlusY Nx Ny hy p b.2
        | Sum.inr p, 2 => Matrix.staggered4DiffMinusX Nx Ny hx p b.2 := rfl

/-- Action of `elasticCouplingMatrix` on stress vector `σ` at `vx` (`Sum.inl p`). -/
theorem elasticCouplingMatrix_mulVec_inl (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (σ : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) (p : ZMod Nx × ZMod Ny) :
    (elasticCouplingMatrix Nx Ny hx hy *ᵥ σ) (Sum.inl p) =
      (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ fun q ↦ σ (0, q)) p +
        (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ fun q ↦ σ (2, q)) p := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    elasticCouplingMatrix_def]

/-- Action of `elasticCouplingMatrix` on stress vector `σ` at `vy` (`Sum.inr p`). -/
theorem elasticCouplingMatrix_mulVec_inr (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (σ : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) (p : ZMod Nx × ZMod Ny) :
    (elasticCouplingMatrix Nx Ny hx hy *ᵥ σ) (Sum.inr p) =
      (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ fun q ↦ σ (1, q)) p +
        (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ fun q ↦ σ (2, q)) p := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    elasticCouplingMatrix_def]

/-- Adjoint action `-(Gᵀ *ᵥ v)` on component `0` (`σ_xx`) equals `D_x^- v_x`. -/
theorem neg_elasticCouplingMatrix_transpose_mulVec_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (q : ZMod Nx × ZMod Ny) :
    (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (0, q) =
      (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ fun p ↦ v (Sum.inl p)) q := by
  rw [Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, elasticCouplingMatrix_def, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [Matrix.staggered4DiffMinusX_eq_neg_transpose]
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Adjoint action `-(Gᵀ *ᵥ v)` on component `1` (`σ_yy`) equals `D_y^- v_y`. -/
theorem neg_elasticCouplingMatrix_transpose_mulVec_one (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (q : ZMod Nx × ZMod Ny) :
    (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (1, q) =
      (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ fun p ↦ v (Sum.inr p)) q := by
  rw [Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, elasticCouplingMatrix_def, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Matrix.staggered4DiffMinusY_eq_neg_transpose]
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Adjoint action `-(Gᵀ *ᵥ v)` on component `2` (`σ_xy`) equals `D_y^+ v_x + D_x^+ v_y`. -/
theorem neg_elasticCouplingMatrix_transpose_mulVec_two (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (hx hy : ℝ) (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) (q : ZMod Nx × ZMod Ny) :
    (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (2, q) =
      (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ fun p ↦ v (Sum.inl p)) q +
        (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ fun p ↦ v (Sum.inr p)) q := by
  rw [Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, elasticCouplingMatrix_def, Matrix.of_apply]
  have hY : -(Matrix.staggered4DiffMinusY Nx Ny hy)ᵀ = Matrix.staggered4DiffPlusY Nx Ny hy := by
    rw [Matrix.staggered4DiffMinusY_eq_neg_transpose, Matrix.transpose_neg,
      Matrix.transpose_transpose, neg_neg]
  have hX : -(Matrix.staggered4DiffMinusX Nx Ny hx)ᵀ = Matrix.staggered4DiffPlusX Nx Ny hx := by
    rw [Matrix.staggered4DiffMinusX_eq_neg_transpose, Matrix.transpose_neg,
      Matrix.transpose_transpose, neg_neg]
  rw [← hY, ← hX]; simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]; ring

/-- Velocity diagonal mass matrix `elasticMv` with density weight `ρ` on both `vx` and `vy`. -/
noncomputable def elasticMv (Nx Ny : ℕ) (ρ : ZMod Nx × ZMod Ny → ℝ) :
    Matrix ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny))
      ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny)) ℝ := Matrix.diagonal (Sum.elim ρ ρ)

/-- Definitional expansion of `elasticMv`. -/
theorem elasticMv_def (Nx Ny : ℕ) (ρ : ZMod Nx × ZMod Ny → ℝ) :
    elasticMv Nx Ny ρ = Matrix.diagonal (Sum.elim ρ ρ) := rfl

/-- Symmetry of `elasticMv`. -/
theorem elasticMv_isSymm (Nx Ny : ℕ) (ρ : ZMod Nx × ZMod Ny → ℝ) :
    (elasticMv Nx Ny ρ).IsSymm := Matrix.isSymm_diagonal _

/-- Positive definiteness of `elasticMv` whenever `0 < ρ q` for all `q`. -/
theorem elasticMv_posDef (Nx Ny : ℕ) {ρ : ZMod Nx × ZMod Ny → ℝ}
    (hρ : ∀ q, 0 < ρ q) : (elasticMv Nx Ny ρ).PosDef := by
  rw [elasticMv_def, Matrix.posDef_diagonal_iff]; rintro (q | q) <;> exact hρ q

/-- Block-diagonal stress compliance mass matrix `elasticMp`. -/
noncomputable def elasticMp (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ) :
    Matrix (Fin 3 × (ZMod Nx × ZMod Ny)) (Fin 3 × (ZMod Nx × ZMod Ny)) ℝ :=
  Matrix.of fun a b ↦
    if a.2 = b.2 then elasticComplianceMatrix (lam a.2) (mu a.2) a.1 b.1 else 0

/-- Definitional expansion of `elasticMp`. -/
theorem elasticMp_def (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ) :
    elasticMp Nx Ny lam mu = Matrix.of fun a b ↦
      if a.2 = b.2 then elasticComplianceMatrix (lam a.2) (mu a.2) a.1 b.1 else 0 := rfl

/-- Entrywise evaluation of `elasticMp`. -/
@[simp, grind =]
theorem elasticMp_apply (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ)
    (a b : Fin 3 × (ZMod Nx × ZMod Ny)) : elasticMp Nx Ny lam mu a b =
      if a.2 = b.2 then elasticComplianceMatrix (lam a.2) (mu a.2) a.1 b.1 else 0 := rfl

/-- Block-diagonal stress stiffness matrix `elasticMpInv`, inverse to `elasticMp`. -/
noncomputable def elasticMpInv (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ) :
    Matrix (Fin 3 × (ZMod Nx × ZMod Ny)) (Fin 3 × (ZMod Nx × ZMod Ny)) ℝ :=
  Matrix.of fun a b ↦
    if a.2 = b.2 then elasticStiffnessMatrix (lam a.2) (mu a.2) a.1 b.1 else 0

/-- Definitional expansion of `elasticMpInv`. -/
theorem elasticMpInv_def (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ) :
    elasticMpInv Nx Ny lam mu = Matrix.of fun a b ↦
      if a.2 = b.2 then elasticStiffnessMatrix (lam a.2) (mu a.2) a.1 b.1 else 0 := rfl

/-- Entrywise evaluation of `elasticMpInv`. -/
@[simp, grind =]
theorem elasticMpInv_apply (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ)
    (a b : Fin 3 × (ZMod Nx × ZMod Ny)) : elasticMpInv Nx Ny lam mu a b =
      if a.2 = b.2 then elasticStiffnessMatrix (lam a.2) (mu a.2) a.1 b.1 else 0 := rfl

private lemma blockDiag_isSymm {ι : Type*} [DecidableEq ι] (B : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ q, (B q).IsSymm) :
    (Matrix.of (fun a b : Fin 3 × ι ↦ if a.2 = b.2 then B a.2 a.1 b.1 else 0)).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : b.2 = a.2
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne),
      ite_eq_left_iff.mpr (fun hne ↦ absurd h.symm hne), h, (hB a.2).apply]
  · rw [ite_eq_right_iff.mpr (fun he ↦ absurd he h),
      ite_eq_right_iff.mpr (fun he ↦ absurd he.symm h)]

/-- Symmetry of `elasticMp`. -/
theorem elasticMp_isSymm (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ) :
    (elasticMp Nx Ny lam mu).IsSymm :=
  blockDiag_isSymm _ fun q ↦ elasticComplianceMatrix_isSymm (lam q) (mu q)

/-- Symmetry of `elasticMpInv`. -/
theorem elasticMpInv_isSymm (Nx Ny : ℕ) (lam mu : ZMod Nx × ZMod Ny → ℝ) :
    (elasticMpInv Nx Ny lam mu).IsSymm :=
  blockDiag_isSymm _ fun q ↦ elasticStiffnessMatrix_isSymm (lam q) (mu q)

private lemma blockDiag_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 3 × ι → ℝ) (i : Fin 3) (p : ι) :
    (Matrix.of (fun a b : Fin 3 × ι ↦ if a.2 = b.2 then B a.2 a.1 b.1 else 0) *ᵥ σ) (i, p) =
      (B p *ᵥ fun k ↦ σ (k, p)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by simp only [hq.symm, ite_false])
    (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp only [ite_true]

private lemma dotProduct_blockDiag_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 3 × ι → ℝ) :
    dotProduct σ (Matrix.of (fun a b : Fin 3 × ι ↦ if a.2 = b.2 then B a.2 a.1 b.1 else 0) *ᵥ σ) =
      ∑ q : ι, dotProduct (fun k ↦ σ (k, q)) (B q *ᵥ fun k ↦ σ (k, q)) := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [blockDiag_mulVec_apply]

/-- Blockwise quadratic-form formula for `elasticMp`. -/
theorem dotProduct_elasticMp_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (lam mu : ZMod Nx × ZMod Ny → ℝ) (σ : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) :
    dotProduct σ (elasticMp Nx Ny lam mu *ᵥ σ) = ∑ q : ZMod Nx × ZMod Ny,
      dotProduct (fun k ↦ σ (k, q)) (elasticComplianceMatrix (lam q) (mu q) *ᵥ fun k ↦ σ (k, q)) :=
  dotProduct_blockDiag_mulVec (fun q ↦ elasticComplianceMatrix (lam q) (mu q)) σ

/-- Blockwise quadratic-form formula for `elasticMpInv`. -/
theorem dotProduct_elasticMpInv_mulVec (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (lam mu : ZMod Nx × ZMod Ny → ℝ) (σ : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) :
    dotProduct σ (elasticMpInv Nx Ny lam mu *ᵥ σ) = ∑ q : ZMod Nx × ZMod Ny,
      dotProduct (fun k ↦ σ (k, q)) (elasticStiffnessMatrix (lam q) (mu q) *ᵥ fun k ↦ σ (k, q)) :=
  dotProduct_blockDiag_mulVec (fun q ↦ elasticStiffnessMatrix (lam q) (mu q)) σ

private lemma blockDiag_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    (B : ι → Matrix (Fin 3) (Fin 3) ℝ) (hB : ∀ q, (B q).PosDef)
    (hSymm : (Matrix.of (fun a b : Fin 3 × ι ↦ if a.2 = b.2 then B a.2 a.1 b.1 else 0)).IsSymm) :
    (Matrix.of (fun a b : Fin 3 × ι ↦ if a.2 = b.2 then B a.2 a.1 b.1 else 0)).PosDef := by
  cases nonempty_fintype ι; rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hSymm, fun σ hσ ↦ ?_⟩
  rw [star_trivial, dotProduct_blockDiag_mulVec]
  have hex : ∃ q : ι, (fun k ↦ σ (k, q)) ≠ 0 := by
    by_contra hall; push Not at hall; apply hσ; ext ⟨k, q⟩; exact congrFun (hall q) k
  obtain ⟨q₀, hq₀⟩ := hex
  refine Finset.sum_pos' (fun q _ ↦ ?_) ⟨q₀, Finset.mem_univ q₀, ?_⟩
  · simpa only [star_trivial] using (hB q).posSemidef.dotProduct_mulVec_nonneg _
  · simpa only [star_trivial] using (hB q₀).dotProduct_mulVec_pos hq₀

/-- Positive definiteness of `elasticMp` whenever `0 < mu q` and `0 < lam q + mu q` for all `q`. -/
theorem elasticMp_posDef (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] {lam mu : ZMod Nx × ZMod Ny → ℝ}
    (hmu : ∀ q, 0 < mu q) (hlm : ∀ q, 0 < lam q + mu q) : (elasticMp Nx Ny lam mu).PosDef :=
  blockDiag_posDef (fun q ↦ elasticComplianceMatrix (lam q) (mu q))
    (fun q ↦ elasticComplianceMatrix_posDef_of_lame (hmu q) (hlm q))
    (elasticMp_isSymm Nx Ny lam mu)

/-- Positive definiteness of `elasticMpInv` whenever `0 < mu q` and `0 < lam q + mu q` for all
`q`. -/
theorem elasticMpInv_posDef (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] {lam mu : ZMod Nx × ZMod Ny → ℝ}
    (hmu : ∀ q, 0 < mu q) (hlm : ∀ q, 0 < lam q + mu q) : (elasticMpInv Nx Ny lam mu).PosDef :=
  blockDiag_posDef (fun q ↦ elasticStiffnessMatrix (lam q) (mu q))
    (fun q ↦ elasticStiffnessMatrix_posDef_of_lame (hmu q) (hlm q))
    (elasticMpInv_isSymm Nx Ny lam mu)

/-- Left-inverse identity `elasticMpInv * elasticMp = 1`. -/
theorem elasticMpInv_mul_elasticMp (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {lam mu : ZMod Nx × ZMod Ny → ℝ} (hmu : ∀ q, mu q ≠ 0) (hlm : ∀ q, lam q + mu q ≠ 0) :
    elasticMpInv Nx Ny lam mu * elasticMp Nx Ny lam mu = 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hpq : p = q
  · subst hpq
    simp only [elasticMpInv_apply, elasticMp_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M ↦ M i j)
      (elasticStiffnessMatrix_mul_elasticComplianceMatrix (hmu p) (hlm p))
  · simp [elasticMpInv_apply, elasticMp_apply, hpq]

/-- Single discrete elastic staggered leapfrog update `(vPrev, σCur) ↦ (vNext, σNext)`. -/
noncomputable def elasticLeapfrogStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρ lam mu : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ)
    (s : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ)
    (vPrev : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (σCur : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) :
    ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) × (Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) :=
  let G := elasticCouplingMatrix Nx Ny hx hy; let MpInv := elasticMpInv Nx Ny lam mu
  let vNext := NumericalAnalysis.staggeredLeapfrogStepV (Sum.elim ρ ρ) G dt vPrev σCur
  (vNext, σCur + dt • (MpInv *ᵥ (-(Gᵀ *ᵥ vNext) + s)))

/-- `elasticLeapfrogStep` satisfies `NumericalAnalysis.IsStaggeredLeapfrogStep`. -/
theorem isStaggeredLeapfrogStep_elasticLeapfrogStep (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρ lam mu : ZMod Nx × ZMod Ny → ℝ} (hρ : ∀ q, ρ q ≠ 0) (hmu : ∀ q, mu q ≠ 0)
    (hlm : ∀ q, lam q + mu q ≠ 0) (hx hy dt : ℝ)
    (s : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ)
    (vPrev : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (σCur : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) :
    let step := elasticLeapfrogStep Nx Ny ρ lam mu hx hy dt s vPrev σCur
    NumericalAnalysis.IsStaggeredLeapfrogStep (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
      (elasticCouplingMatrix Nx Ny hx hy) dt s vPrev step.1 σCur step.2 := by
  intro step; refine ⟨?_, ?_⟩
  · ext a; rw [elasticMv_def, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change Sum.elim ρ ρ a * (NumericalAnalysis.staggeredLeapfrogStepV (Sum.elim ρ ρ)
      (elasticCouplingMatrix Nx Ny hx hy) dt vPrev σCur a - vPrev a) =
      dt * (elasticCouplingMatrix Nx Ny hx hy *ᵥ σCur) a
    rw [NumericalAnalysis.staggeredLeapfrogStepV_apply, add_sub_cancel_left]
    have hρa : Sum.elim ρ ρ a ≠ 0 := by rcases a with q | q <;> exact hρ q
    rw [mul_left_comm dt, ← mul_assoc, mul_inv_cancel₀ hρa, one_mul]
  · have hcomm : elasticMp Nx Ny lam mu * elasticMpInv Nx Ny lam mu = 1 :=
      mul_eq_one_comm.mp (elasticMpInv_mul_elasticMp Nx Ny hmu hlm)
    change elasticMp Nx Ny lam mu *ᵥ
        ((σCur + dt • (elasticMpInv Nx Ny lam mu *ᵥ
          (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ step.1) + s))) - σCur) =
      dt • (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ step.1) + s)
    rw [add_sub_cancel_left, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcomm, Matrix.one_mulVec]

/-- Multi-step discrete elastic staggered leapfrog trajectory from `(v₀, σ₀)`. -/
noncomputable def elasticLeapfrogTraj (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρ lam mu : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ)
    (s : ℕ → Fin 3 × (ZMod Nx × ZMod Ny) → ℝ)
    (v₀ : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (σ₀ : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) :
    ℕ → ((ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) × (Fin 3 × (ZMod Nx × ZMod Ny) → ℝ)
  | 0 => (v₀, σ₀)
  | n + 1 =>
    let cur := elasticLeapfrogTraj Nx Ny ρ lam mu hx hy dt s v₀ σ₀ n
    elasticLeapfrogStep Nx Ny ρ lam mu hx hy dt (s n) cur.1 cur.2

/-- `elasticLeapfrogTraj` satisfies `NumericalAnalysis.IsStaggeredLeapfrogTrajectory`. -/
theorem isStaggeredLeapfrogTrajectory_elasticLeapfrogTraj (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρ lam mu : ZMod Nx × ZMod Ny → ℝ} (hρ : ∀ q, ρ q ≠ 0) (hmu : ∀ q, mu q ≠ 0)
    (hlm : ∀ q, lam q + mu q ≠ 0) (hx hy dt : ℝ)
    (s : ℕ → Fin 3 × (ZMod Nx × ZMod Ny) → ℝ)
    (v₀ : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ)
    (σ₀ : Fin 3 × (ZMod Nx × ZMod Ny) → ℝ) :
    NumericalAnalysis.IsStaggeredLeapfrogTrajectory (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
      (elasticCouplingMatrix Nx Ny hx hy) dt s
      (fun n ↦ (elasticLeapfrogTraj Nx Ny ρ lam mu hx hy dt s v₀ σ₀ n).1)
      (fun n ↦ (elasticLeapfrogTraj Nx Ny ρ lam mu hx hy dt s v₀ σ₀ n).2) := fun n ↦
  isStaggeredLeapfrogStep_elasticLeapfrogStep Nx Ny hρ hmu hlm hx hy dt (s n) _ _

/-- Exact forced single-step energy balance via
`NumericalAnalysis.staggeredLeapfrogEnergy_step_eq`. -/
theorem elasticLeapfrog_energy_step_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρ lam mu : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) {s₀ s₁ v₀ v₁ v₂ σ₀ σ₁ σ₂}
    (h0 : NumericalAnalysis.IsStaggeredLeapfrogStep (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
      (elasticCouplingMatrix Nx Ny hx hy) dt s₀ v₀ v₁ σ₀ σ₁)
    (h1 : NumericalAnalysis.IsStaggeredLeapfrogStep (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
      (elasticCouplingMatrix Nx Ny hx hy) dt s₁ v₁ v₂ σ₁ σ₂) :
    2 * (NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
          v₂ σ₁ σ₂ -
        NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
          v₁ σ₀ σ₁) =
      dt * dotProduct σ₁ (s₁ + s₀) :=
  NumericalAnalysis.staggeredLeapfrogEnergy_step_eq (elasticMv_isSymm Nx Ny ρ)
    (elasticMp_isSymm Nx Ny lam mu) (elasticCouplingMatrix Nx Ny hx hy) dt h0 h1

/-- Exact unforced discrete energy conservation via
`NumericalAnalysis.staggeredLeapfrogEnergy_conserved`. -/
theorem elasticLeapfrog_energy_conserved (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (ρ lam mu : ZMod Nx × ZMod Ny → ℝ) (hx hy dt : ℝ) {v σ}
    (htraj : NumericalAnalysis.IsStaggeredLeapfrogTrajectory (elasticMv Nx Ny ρ)
      (elasticMp Nx Ny lam mu) (elasticCouplingMatrix Nx Ny hx hy) dt (fun _ _ ↦ 0) v σ)
    (n : ℕ) :
    NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
        (v (n + 1)) (σ n) (σ (n + 1)) =
      NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv Nx Ny ρ) (elasticMp Nx Ny lam mu)
        (v 1) (σ 0) (σ 1) :=
  NumericalAnalysis.staggeredLeapfrogEnergy_conserved (elasticMv_isSymm Nx Ny ρ)
    (elasticMp_isSymm Nx Ny lam mu) (elasticCouplingMatrix Nx Ny hx hy) dt htraj n

private lemma dotProduct_mulVec_adj {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
  calc dotProduct (A *ᵥ x) y = dotProduct y (A *ᵥ x) := dotProduct_comm _ _
    _ = dotProduct (y ᵥ* A) x := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (Aᵀ *ᵥ y) x := by rw [← Matrix.mulVec_transpose]
    _ = dotProduct x (Aᵀ *ᵥ y) := dotProduct_comm _ _

private lemma dotProduct_staggered4DiffMinusX_staggered4DiffMinusY (Nx Ny : ℕ)
    [NeZero Nx] [NeZero Ny] (hx hy : ℝ) (vx vy : ZMod Nx × ZMod Ny → ℝ) :
    dotProduct (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx)
        (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) =
      dotProduct (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx)
        (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) := by
  rw [dotProduct_mulVec_adj]
  have hTx : (Matrix.staggered4DiffMinusX Nx Ny hx)ᵀ = -Matrix.staggered4DiffPlusX Nx Ny hx := by
    rw [Matrix.staggered4DiffMinusX_eq_neg_transpose, Matrix.transpose_neg,
      Matrix.transpose_transpose]
  have hTy : Matrix.staggered4DiffMinusY Nx Ny hy = -(Matrix.staggered4DiffPlusY Nx Ny hy)ᵀ :=
    Matrix.staggered4DiffMinusY_eq_neg_transpose Nx Ny hy
  rw [hTx, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    Matrix.staggered4DiffPlusX_mul_staggered4DiffMinusY_comm, ← Matrix.mulVec_mulVec,
    dotProduct_neg]
  conv_lhs => rw [hTy, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  exact (dotProduct_mulVec_adj (Matrix.staggered4DiffPlusY Nx Ny hy) vx
    (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy)).symm

private lemma dotProduct_coupling_quadratic (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (lam mu : ZMod Nx × ZMod Ny → ℝ) (hx hy : ℝ)
    (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) :
    let G := elasticCouplingMatrix Nx Ny hx hy
    dotProduct v ((G * elasticMpInv Nx Ny lam mu * Gᵀ) *ᵥ v) =
      dotProduct (-(Gᵀ *ᵥ v)) (elasticMpInv Nx Ny lam mu *ᵥ (-(Gᵀ *ᵥ v))) := by
  intro G
  have hGm : (G * elasticMpInv Nx Ny lam mu * Gᵀ) *ᵥ v =
      G *ᵥ (elasticMpInv Nx Ny lam mu *ᵥ (Gᵀ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hGm, dotProduct_comm v, dotProduct_mulVec_adj G, dotProduct_comm,
    Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Periodic staggered `div`–`curl` identity for constant Lamé parameters `(lam, mu)`. -/
theorem elasticDivCurl_identity (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (lam mu hx hy : ℝ) (v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ) :
    let G := elasticCouplingMatrix Nx Ny hx hy
    let MpInv := elasticMpInv Nx Ny (fun _ ↦ lam) (fun _ ↦ mu)
    let vx : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inl q)
    let vy : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inr q)
    dotProduct v ((G * MpInv * Gᵀ) *ᵥ v) =
      (lam + 2 * mu) * ∑ q : ZMod Nx × ZMod Ny,
          ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
            (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 +
        mu * ∑ q : ZMod Nx × ZMod Ny,
          ((Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q -
            (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q) ^ 2 := by
  intro G MpInv vx vy; dsimp only [MpInv]
  rw [dotProduct_coupling_quadratic, dotProduct_elasticMpInv_mulVec]
  set dxv := Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx
  set dyv := Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy
  set pxv := Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx
  set pyv := Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy
  have hcell : ∀ q : ZMod Nx × ZMod Ny,
      dotProduct (fun k ↦ (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (k, q))
          (elasticStiffnessMatrix lam mu *ᵥ
            fun k ↦ (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (k, q)) =
        (lam + 2 * mu) * (dxv q ^ 2 + dyv q ^ 2) + 2 * lam * (dxv q * dyv q) +
          mu * (pxv q + pyv q) ^ 2 := fun q ↦ by
    rw [dotProduct_elasticStiffnessMatrix_mulVec,
      neg_elasticCouplingMatrix_transpose_mulVec_zero Nx Ny hx hy v q,
      neg_elasticCouplingMatrix_transpose_mulVec_one Nx Ny hx hy v q,
      neg_elasticCouplingMatrix_transpose_mulVec_two Nx Ny hx hy v q]
    change mu * (dxv q - dyv q) ^ 2 + (lam + mu) * (dxv q + dyv q) ^ 2 +
      mu * (pxv q + pyv q) ^ 2 = _; ring
  simp_rw [hcell, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcross := dotProduct_staggered4DiffMinusX_staggered4DiffMinusY Nx Ny hx hy vx vy
  change ∑ q, dxv q * dyv q = ∑ q, pxv q * pyv q at hcross
  have hmc : ∀ q, pyv q * pxv q = pxv q * pyv q := fun q ↦ mul_comm _ _
  have hdiv : ∑ q, (dxv q + dyv q) ^ 2 =
      ∑ q, (dxv q ^ 2 + dyv q ^ 2) + 2 * ∑ q, dxv q * dyv q := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  have hcurl : ∑ q, (pyv q - pxv q) ^ 2 =
      ∑ q, (pxv q ^ 2 + pyv q ^ 2) - 2 * ∑ q, pxv q * pyv q := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      hmc]; ring
  have hplus : ∑ q, (pxv q + pyv q) ^ 2 =
      ∑ q, (pxv q ^ 2 + pyv q ^ 2) + 2 * ∑ q, pxv q * pyv q := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  rw [hplus, hdiv, hcurl, hcross]; ring

private lemma sum_sq_div_add_curl_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (vx vy : ZMod Nx × ZMod Ny → ℝ) :
    ∑ q : ZMod Nx × ZMod Ny, ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
          (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 +
      ∑ q : ZMod Nx × ZMod Ny, ((Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q -
          (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q) ^ 2 =
      ∑ q : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q ^ 2 +
        ∑ q : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q ^ 2 +
        ∑ q : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q ^ 2 +
        ∑ q : ZMod Nx × ZMod Ny, (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q ^ 2 := by
  have hcross := dotProduct_staggered4DiffMinusX_staggered4DiffMinusY Nx Ny hx hy vx vy
  change ∑ q, (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q *
      (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q =
    ∑ q, (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q *
      (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q at hcross
  have hmc : ∀ q, (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q *
      (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q =
      (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q *
      (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q := fun q ↦ mul_comm _ _
  simp_rw [add_sq, sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hmc]; linarith [hcross]

private lemma sum_sq_staggered4_all_le (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (vx vy : ZMod Nx × ZMod Ny → ℝ) :
    ∑ q, (Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q ^ 2 +
        ∑ q, (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q ^ 2 +
        ∑ q, (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q ^ 2 +
        ∑ q, (Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q ^ 2 ≤
      (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) * (∑ q, vx q ^ 2 + ∑ q, vy q ^ 2) := by
  have hbx := Matrix.sum_sq_staggered4DiffMinusX_mulVec_le Nx Ny hx vx
  have hby := Matrix.sum_sq_staggered4DiffPlusY_mulVec_le Nx Ny hy vx
  have hcx := Matrix.sum_sq_staggered4DiffMinusY_mulVec_le Nx Ny hy vy
  have hcy := Matrix.sum_sq_staggered4DiffPlusX_mulVec_le Nx Ny hx vy
  simp only [mul_pow, sq_abs] at hbx hby hcx hcy; linarith

private lemma sum_sq_vel_pos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ} (hv : v ≠ 0) :
    0 < ∑ q : ZMod Nx × ZMod Ny, v (Sum.inl q) ^ 2 +
      ∑ q : ZMod Nx × ZMod Ny, v (Sum.inr q) ^ 2 := by
  have hex : ∃ a, v a ≠ 0 := by by_contra h0; push Not at h0; exact hv (funext h0)
  rcases hex with ⟨q | q, hq⟩
  · have hx := Finset.sum_pos' (fun r _ ↦ sq_nonneg (v (Sum.inl r)))
      ⟨q, Finset.mem_univ q, sq_pos_of_ne_zero hq⟩
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ sq_nonneg (v (Sum.inr r))]
  · have hy := Finset.sum_pos' (fun r _ ↦ sq_nonneg (v (Sum.inr r)))
      ⟨q, Finset.mem_univ q, sq_pos_of_ne_zero hq⟩
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ sq_nonneg (v (Sum.inl r))]

private lemma schur_isSymm (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (ρ lam mu : ZMod Nx × ZMod Ny → ℝ)
    (hx hy dt : ℝ) :
    (elasticMv Nx Ny ρ - (dt ^ 2 / 4 : ℝ) • (elasticCouplingMatrix Nx Ny hx hy *
      elasticMpInv Nx Ny lam mu * (elasticCouplingMatrix Nx Ny hx hy)ᵀ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, (elasticMv_isSymm Nx Ny ρ).eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (elasticMpInv_isSymm Nx Ny lam mu).eq, Matrix.mul_assoc]

private lemma schur_posDef_of_bounds (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρ lam mu : ZMod Nx × ZMod Ny → ℝ} {hx hy dt c B : ℝ}
    (hMv : ∀ v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ,
      c * (∑ q, v (Sum.inl q) ^ 2 + ∑ q, v (Sum.inr q) ^ 2) ≤
        dotProduct v (elasticMv Nx Ny ρ *ᵥ v))
    (hG : ∀ v : (ZMod Nx × ZMod Ny) ⊕ (ZMod Nx × ZMod Ny) → ℝ,
      dotProduct v ((elasticCouplingMatrix Nx Ny hx hy * elasticMpInv Nx Ny lam mu *
        (elasticCouplingMatrix Nx Ny hx hy)ᵀ) *ᵥ v) ≤
        B * (∑ q, v (Sum.inl q) ^ 2 + ∑ q, v (Sum.inr q) ^ 2))
    (hB : (dt ^ 2 / 4 : ℝ) * B < c) :
    (elasticMv Nx Ny ρ - (dt ^ 2 / 4 : ℝ) • (elasticCouplingMatrix Nx Ny hx hy *
      elasticMpInv Nx Ny lam mu * (elasticCouplingMatrix Nx Ny hx hy)ᵀ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨schur_isSymm Nx Ny ρ lam mu hx hy dt, fun v hv ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hdt_quad := mul_le_mul_of_nonneg_left (hG v) (by positivity : 0 ≤ dt ^ 2 / 4)
  have hstrict := mul_lt_mul_of_pos_right hB (sum_sq_vel_pos hv)
  linarith [hMv v]

/-- Sharp uniform-medium CFL stability theorem for the staggered fourth-order elastic leapfrog
scheme: `(7 / 6) * cp * |dt| * √(hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1` implies Schur-complement `PosDef`. -/
theorem elasticCFL_uniform_posDef (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρ cp cs hx hy dt : ℝ} (hρ : 0 < ρ) (hcs : 0 < cs) (hcp : cs < cp)
    (hcfl : (7 / 6 : ℝ) * cp * |dt| * Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1) :
    let G := elasticCouplingMatrix Nx Ny hx hy
    let Mv := elasticMv Nx Ny (fun _ ↦ ρ)
    let MpInv := elasticMpInv Nx Ny (fun _ ↦ lameLambda ρ cp cs) (fun _ ↦ lameMu ρ cs)
    (Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)).PosDef := by
  intro G Mv MpInv; have hcp_pos : 0 < cp := hcs.trans hcp
  have hcfl_sq : (7 / 6 : ℝ) ^ 2 * cp ^ 2 * dt ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1 := by
    have hsq := pow_lt_pow_left₀ hcfl (by positivity : 0 ≤ (7 / 6 : ℝ) * cp * |dt| *
      Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity), one_pow] at hsq
    linarith
  refine schur_posDef_of_bounds Nx Ny (c := ρ)
    (B := ρ * cp ^ 2 * (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) ?_ ?_ ?_
  · intro v
    simp only [elasticMv_def, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    have ht : ∀ x : ℝ, x * (ρ * x) = ρ * x ^ 2 := fun x ↦ by ring
    simp_rw [ht]; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  · intro v; set vx : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inl q)
    set vy : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inr q); rw [elasticDivCurl_identity]
    have hlam2mu := lameLambda_add_two_lameMu ρ cp cs
    have hmu_le : lameMu ρ cs ≤ ρ * cp ^ 2 := by
      rw [lameMu_def]; exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hcp.le) hρ.le
    have h1 : (lameLambda ρ cp cs + 2 * lameMu ρ cs) *
          ∑ q, ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
            (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 +
          lameMu ρ cs * ∑ q, ((Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q -
            (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q) ^ 2 ≤
        ρ * cp ^ 2 * (∑ q, ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
            (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q) ^ 2 +
          ∑ q, ((Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q -
            (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q) ^ 2) := by
      rw [hlam2mu]
      nlinarith [Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ sq_nonneg
        ((Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx) q +
          (Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy) q),
        Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ sq_nonneg
          ((Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy) q -
            (Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx) q)]
    rw [sum_sq_div_add_curl_eq] at h1
    exact le_trans h1 (by
      calc ρ * cp ^ 2 * _ ≤ ρ * cp ^ 2 * ((7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) *
            (∑ q, vx q ^ 2 + ∑ q, vy q ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_sq_staggered4_all_le Nx Ny hx hy vx vy) (by positivity)
        _ = _ := by ring)
  · have hmul := mul_lt_mul_of_pos_right hcfl_sq hρ; rw [one_mul] at hmul; linarith

/-- Strict positivity of discrete elastic energy under the sharp uniform CFL bound. -/
theorem elasticLeapfrogEnergy_pos_of_uniform_cfl (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρ cp cs hx hy dt : ℝ} (hρ : 0 < ρ) (hcs : 0 < cs) (hcp : cs < cp)
    (hcfl : (7 / 6 : ℝ) * cp * |dt| * Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1)
    {v σCur σNext}
    (hpStep : elasticMp Nx Ny (fun _ ↦ lameLambda ρ cp cs) (fun _ ↦ lameMu ρ cs) *ᵥ
        (σNext - σCur) = dt • (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)))
    (hne : v ≠ 0 ∨ (1 / 2 : ℝ) • (σCur + σNext) ≠ 0) :
    0 < NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv Nx Ny (fun _ ↦ ρ))
      (elasticMp Nx Ny (fun _ ↦ lameLambda ρ cp cs) (fun _ ↦ lameMu ρ cs)) v σCur σNext :=
  NumericalAnalysis.staggeredLeapfrogEnergy_pos_of_cfl
    (elasticCFL_uniform_posDef Nx Ny hρ hcs hcp hcfl)
    (elasticMp_posDef Nx Ny (fun _ ↦ lameMu_pos hρ hcs)
      (fun _ ↦ lameLambda_add_lameMu_pos hρ hcs.le hcp))
    (elasticMpInv_mul_elasticMp Nx Ny (fun _ ↦ (lameMu_pos hρ hcs).ne')
      (fun _ ↦ (lameLambda_add_lameMu_pos hρ hcs.le hcp).ne'))
    hpStep hne

/-- Heterogeneous-medium CFL stability theorem (covering Marmousi2-type variable media):
when `0 < ρ_min ≤ ρ q ≤ ρ_max` and `0 < cs_min ≤ cs q < cp q ≤ cp_max`, the CFL condition
`(7 / 6) * √(2 * (ρ_max / ρ_min)) * cp_max * |dt| * √(hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1` implies
positive definiteness of `elasticMv - (dt^2 / 4) • (G * elasticMpInv * Gᵀ)`. -/
theorem elasticCFL_heterogeneous_posDef (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρ cp cs : ZMod Nx × ZMod Ny → ℝ} {ρ_min ρ_max cs_min cp_max hx hy dt : ℝ}
    (hρ_min : 0 < ρ_min) (hρ_lo : ∀ q, ρ_min ≤ ρ q) (hρ_hi : ∀ q, ρ q ≤ ρ_max)
    (hcs_min : 0 < cs_min) (hcs_lo : ∀ q, cs_min ≤ cs q)
    (hcs_lt : ∀ q, cs q < cp q) (hcp_hi : ∀ q, cp q ≤ cp_max)
    (hcfl : (7 / 6 : ℝ) * Real.sqrt (2 * (ρ_max / ρ_min)) * cp_max * |dt| *
      Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1) :
    let G := elasticCouplingMatrix Nx Ny hx hy
    let Mv := elasticMv Nx Ny ρ
    let MpInv := elasticMpInv Nx Ny
      (fun q ↦ lameLambda (ρ q) (cp q) (cs q)) (fun q ↦ lameMu (ρ q) (cs q))
    (Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)).PosDef := by
  intro G Mv MpInv
  have hρ_max_pos : 0 < ρ_max := lt_of_lt_of_le hρ_min ((hρ_lo 0).trans (hρ_hi 0))
  have hcp_max_pos : 0 < cp_max :=
    lt_of_lt_of_le (lt_of_lt_of_le hcs_min ((hcs_lo 0).trans (hcs_lt 0).le)) (hcp_hi 0)
  have hcfl_sq : (7 / 6 : ℝ) ^ 2 * (2 * (ρ_max / ρ_min)) * cp_max ^ 2 * dt ^ 2 *
      (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1 := by
    have hsq := pow_lt_pow_left₀ hcfl (by positivity : 0 ≤ (7 / 6 : ℝ) *
      Real.sqrt (2 * (ρ_max / ρ_min)) * cp_max * |dt| * Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2))
      (by norm_num : 2 ≠ 0)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), one_pow] at hsq; linarith
  refine schur_posDef_of_bounds Nx Ny (c := ρ_min)
    (B := 2 * ρ_max * cp_max ^ 2 * (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) ?_ ?_ ?_
  · intro v
    have hmv_eq : dotProduct v (Mv *ᵥ v) =
        ∑ q, ρ q * (v (Sum.inl q) ^ 2 + v (Sum.inr q) ^ 2) := by
      simp only [Mv, elasticMv_def, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr]
      have ht : ∀ a b : ℝ, b * (a * b) = a * b ^ 2 := fun a b ↦ by ring
      simp_rw [ht, mul_add, Finset.sum_add_distrib]
    rw [hmv_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (hρ_lo q) (by positivity)
  · intro v; set vx : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inl q)
    set vy : ZMod Nx × ZMod Ny → ℝ := fun q ↦ v (Sum.inr q)
    rw [dotProduct_coupling_quadratic, dotProduct_elasticMpInv_mulVec]
    set dxv := Matrix.staggered4DiffMinusX Nx Ny hx *ᵥ vx
    set dyv := Matrix.staggered4DiffMinusY Nx Ny hy *ᵥ vy
    set pxv := Matrix.staggered4DiffPlusY Nx Ny hy *ᵥ vx
    set pyv := Matrix.staggered4DiffPlusX Nx Ny hx *ᵥ vy
    have hcell : ∀ q : ZMod Nx × ZMod Ny,
        dotProduct (fun k ↦ (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (k, q))
            (elasticStiffnessMatrix (lameLambda (ρ q) (cp q) (cs q)) (lameMu (ρ q) (cs q)) *ᵥ
              fun k ↦ (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (k, q)) ≤
          2 * ρ_max * cp_max ^ 2 * (dxv q ^ 2 + dyv q ^ 2 + pxv q ^ 2 + pyv q ^ 2) := fun q ↦ by
      have hρq : 0 < ρ q := lt_of_lt_of_le hρ_min (hρ_lo q)
      have hcsq : 0 < cs q := lt_of_lt_of_le hcs_min (hcs_lo q)
      have hstiff := dotProduct_elasticStiffnessMatrix_mulVec_le hρq.le hcsq.le (hcs_lt q).le
        (fun k ↦ (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (k, q))
      rw [neg_elasticCouplingMatrix_transpose_mulVec_zero Nx Ny hx hy v q,
        neg_elasticCouplingMatrix_transpose_mulVec_one Nx Ny hx hy v q,
        neg_elasticCouplingMatrix_transpose_mulVec_two Nx Ny hx hy v q] at hstiff
      have hmul1 : ρ q * cp q ^ 2 ≤ ρ_max * cp_max ^ 2 := mul_le_mul (hρ_hi q)
        ((sq_le_sq₀ (hcsq.trans (hcs_lt q)).le hcp_max_pos.le).mpr (hcp_hi q))
        (by positivity) hρ_max_pos.le
      have hmul2 : ρ q * cs q ^ 2 ≤ ρ_max * cp_max ^ 2 := mul_le_mul (hρ_hi q)
        ((sq_le_sq₀ hcsq.le hcp_max_pos.le).mpr ((hcs_lt q).le.trans (hcp_hi q)))
        (by positivity) hρ_max_pos.le
      have h2_2 : ρ q * cs q ^ 2 * (pxv q + pyv q) ^ 2 ≤
          2 * ρ_max * cp_max ^ 2 * (pxv q ^ 2 + pyv q ^ 2) :=
        (mul_le_mul hmul2 (show (pxv q + pyv q) ^ 2 ≤ 2 * (pxv q ^ 2 + pyv q ^ 2) by
          nlinarith [sq_nonneg (pxv q - pyv q)])
          (by positivity) (by positivity)).trans_eq (by ring)
      have h1_2 : 2 * ρ q * cp q ^ 2 * (dxv q ^ 2 + dyv q ^ 2) ≤
          2 * ρ_max * cp_max ^ 2 * (dxv q ^ 2 + dyv q ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      change _ ≤ 2 * ρ q * cp q ^ 2 * (dxv q ^ 2 + dyv q ^ 2) +
        ρ q * cs q ^ 2 * (pxv q + pyv q) ^ 2 at hstiff; linarith
    have hle : ∑ q, dotProduct (fun k ↦ (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (k, q))
          (elasticStiffnessMatrix (lameLambda (ρ q) (cp q) (cs q)) (lameMu (ρ q) (cs q)) *ᵥ
            fun k ↦ (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)) (k, q)) ≤
        ∑ q : ZMod Nx × ZMod Ny,
          2 * ρ_max * cp_max ^ 2 * (dxv q ^ 2 + dyv q ^ 2 + pxv q ^ 2 + pyv q ^ 2) :=
      Finset.sum_le_sum fun q _ ↦ hcell q
    rw [← Finset.mul_sum] at hle; simp_rw [Finset.sum_add_distrib] at hle
    have hsum_ord : ∑ x, dxv x ^ 2 + ∑ x, dyv x ^ 2 + ∑ x, pxv x ^ 2 + ∑ x, pyv x ^ 2 =
        ∑ q, dxv q ^ 2 + ∑ q, pxv q ^ 2 + ∑ q, dyv q ^ 2 + ∑ q, pyv q ^ 2 := by ring
    rw [hsum_ord] at hle
    have hbound := mul_le_mul_of_nonneg_left
      (sum_sq_staggered4_all_le Nx Ny hx hy vx vy) (by positivity : 0 ≤ 2 * ρ_max * cp_max ^ 2)
    exact (hle.trans hbound).trans_eq (by
      generalize ∑ q, vx q ^ 2 + ∑ q, vy q ^ 2 = S
      ring)
  · have h1 := mul_lt_mul_of_pos_right hcfl_sq hρ_min
    have hEq : ((7 / 6 : ℝ) ^ 2 * (2 * (ρ_max / ρ_min)) * cp_max ^ 2 * dt ^ 2 *
        (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) * ρ_min = (dt ^ 2 / 4 : ℝ) * (2 * ρ_max * cp_max ^ 2 *
        (7 / 3 : ℝ) ^ 2 * (hx⁻¹ ^ 2 + hy⁻¹ ^ 2)) := by field_simp; ring
    rwa [hEq, one_mul] at h1

/-- Strict positivity of discrete heterogeneous elastic energy under the heterogeneous CFL bound. -/
theorem elasticLeapfrogEnergy_pos_of_heterogeneous_cfl (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ρ cp cs : ZMod Nx × ZMod Ny → ℝ} {ρ_min ρ_max cs_min cp_max hx hy dt : ℝ}
    (hρ_min : 0 < ρ_min) (hρ_lo : ∀ q, ρ_min ≤ ρ q) (hρ_hi : ∀ q, ρ q ≤ ρ_max)
    (hcs_min : 0 < cs_min) (hcs_lo : ∀ q, cs_min ≤ cs q)
    (hcs_lt : ∀ q, cs q < cp q) (hcp_hi : ∀ q, cp q ≤ cp_max)
    (hcfl : (7 / 6 : ℝ) * Real.sqrt (2 * (ρ_max / ρ_min)) * cp_max * |dt| *
      Real.sqrt (hx⁻¹ ^ 2 + hy⁻¹ ^ 2) < 1)
    {v σCur σNext}
    (hpStep : elasticMp Nx Ny (fun q ↦ lameLambda (ρ q) (cp q) (cs q))
        (fun q ↦ lameMu (ρ q) (cs q)) *ᵥ (σNext - σCur) =
      dt • (-((elasticCouplingMatrix Nx Ny hx hy)ᵀ *ᵥ v)))
    (hne : v ≠ 0 ∨ (1 / 2 : ℝ) • (σCur + σNext) ≠ 0) :
    0 < NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv Nx Ny ρ)
      (elasticMp Nx Ny (fun q ↦ lameLambda (ρ q) (cp q) (cs q))
        (fun q ↦ lameMu (ρ q) (cs q))) v σCur σNext :=
  NumericalAnalysis.staggeredLeapfrogEnergy_pos_of_cfl
    (elasticCFL_heterogeneous_posDef Nx Ny hρ_min hρ_lo hρ_hi hcs_min hcs_lo hcs_lt hcp_hi hcfl)
    (elasticMp_posDef Nx Ny
      (fun q ↦ lameMu_pos (lt_of_lt_of_le hρ_min (hρ_lo q)) (lt_of_lt_of_le hcs_min (hcs_lo q)))
      (fun q ↦ lameLambda_add_lameMu_pos (lt_of_lt_of_le hρ_min (hρ_lo q))
        (lt_of_lt_of_le hcs_min (hcs_lo q)).le (hcs_lt q)))
    (elasticMpInv_mul_elasticMp Nx Ny
      (fun q ↦ (lameMu_pos (lt_of_lt_of_le hρ_min (hρ_lo q))
        (lt_of_lt_of_le hcs_min (hcs_lo q))).ne')
      (fun q ↦ (lameLambda_add_lameMu_pos (lt_of_lt_of_le hρ_min (hρ_lo q))
        (lt_of_lt_of_le hcs_min (hcs_lo q)).le (hcs_lt q)).ne'))
    hpStep hne

/-- Concrete `4 × 4` heterogeneous Marmousi2-scale elastic staggered leapfrog witness verifying
`IsStaggeredLeapfrogTrajectory`, exact energy conservation, and strict energy positivity. -/
theorem elasticLeapfrog_fourByFour_witness (n : ℕ) :
    let ρ : ZMod 4 × ZMod 4 → ℝ := fun q ↦ if q.1 = 0 then 2.5 else 2.1
    let cs : ZMod 4 × ZMod 4 → ℝ := fun q ↦ if q.1 = 0 then 1.5 else 1.1
    let cp : ZMod 4 × ZMod 4 → ℝ := fun q ↦ if q.1 = 0 then 4.5 else 2.2
    let lam : ZMod 4 × ZMod 4 → ℝ := fun q ↦ lameLambda (ρ q) (cp q) (cs q)
    let mu : ZMod 4 × ZMod 4 → ℝ := fun q ↦ lameMu (ρ q) (cs q)
    let dt : ℝ := 1 / 20; let s : ℕ → Fin 3 × (ZMod 4 × ZMod 4) → ℝ := fun _ _ ↦ 0
    let v₀ : (ZMod 4 × ZMod 4) ⊕ (ZMod 4 × ZMod 4) → ℝ := fun _ ↦ 0
    let σ₀ : Fin 3 × (ZMod 4 × ZMod 4) → ℝ := fun b ↦ if b = (2, (0, 0)) then 1 else 0
    let traj := elasticLeapfrogTraj 4 4 ρ lam mu 1 1 dt s v₀ σ₀
    NumericalAnalysis.IsStaggeredLeapfrogTrajectory (elasticMv 4 4 ρ) (elasticMp 4 4 lam mu)
        (elasticCouplingMatrix 4 4 1 1) dt s (fun k ↦ (traj k).1) (fun k ↦ (traj k).2) ∧
      NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv 4 4 ρ) (elasticMp 4 4 lam mu)
          (traj (n + 1)).1 (traj n).2 (traj (n + 1)).2 =
        NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv 4 4 ρ) (elasticMp 4 4 lam mu)
          (traj 1).1 (traj 0).2 (traj 1).2 ∧
      0 < NumericalAnalysis.staggeredLeapfrogEnergy (elasticMv 4 4 ρ) (elasticMp 4 4 lam mu)
        (traj (n + 1)).1 (traj n).2 (traj (n + 1)).2 := by
  intro ρ cs cp lam mu dt s v₀ σ₀ traj
  have hρ_lo : ∀ q, (2.1 : ℝ) ≤ ρ q := fun q ↦ by dsimp [ρ]; split_ifs <;> norm_num
  have hρ_hi : ∀ q, ρ q ≤ (2.5 : ℝ) := fun q ↦ by dsimp [ρ]; split_ifs <;> norm_num
  have hcs_lo : ∀ q, (1.1 : ℝ) ≤ cs q := fun q ↦ by dsimp [cs]; split_ifs <;> norm_num
  have hcs_lt : ∀ q, cs q < cp q := fun q ↦ by dsimp [cs, cp]; split_ifs <;> norm_num
  have hcp_hi : ∀ q, cp q ≤ (4.5 : ℝ) := fun q ↦ by dsimp [cp]; split_ifs <;> norm_num
  have htraj := isStaggeredLeapfrogTrajectory_elasticLeapfrogTraj 4 4
    (fun q ↦ (lt_of_lt_of_le (by norm_num) (hρ_lo q)).ne')
    (fun q ↦ (lameMu_pos (lt_of_lt_of_le (by norm_num) (hρ_lo q))
      (lt_of_lt_of_le (by norm_num) (hcs_lo q))).ne')
    (fun q ↦ (lameLambda_add_lameMu_pos (lt_of_lt_of_le (by norm_num) (hρ_lo q))
      (lt_of_lt_of_le (by norm_num) (hcs_lo q)).le (hcs_lt q)).ne') 1 1 dt s v₀ σ₀
  have hcons := elasticLeapfrog_energy_conserved 4 4 ρ lam mu 1 1 dt htraj n
  have hcfl : (7 / 6 : ℝ) * Real.sqrt (2 * ((2.5 : ℝ) / 2.1)) * 4.5 * |dt| *
      Real.sqrt ((1 : ℝ)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2) < 1 := by
    have hsq : ((7 / 6 : ℝ) * Real.sqrt (2 * ((2.5 : ℝ) / 2.1)) * 4.5 * |dt| *
        Real.sqrt ((1 : ℝ)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        show (1 : ℝ)⁻¹ ^ 2 + (1 : ℝ)⁻¹ ^ 2 = 2 by norm_num, Real.sq_sqrt (by positivity)]
      norm_num [dt]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hp0 : elasticMp 4 4 lam mu *ᵥ ((traj 1).2 - (traj 0).2) =
      dt • (-((elasticCouplingMatrix 4 4 1 1)ᵀ *ᵥ (traj 1).1)) := by
    have hp := (htraj 0).2; have hzero : s 0 = 0 := rfl; simpa [hzero] using hp
  have hv1_ne : (traj 1).1 ≠ 0 := by
    intro h0; have hval := congrFun h0 (Sum.inr (1, 0))
    have hstepv : (traj 1).1 (Sum.inr (1, 0)) =
        dt * ((ρ (1, 0))⁻¹ * (elasticCouplingMatrix 4 4 1 1 *ᵥ σ₀) (Sum.inr (1, 0))) := by
      simp [traj, elasticLeapfrogTraj, elasticLeapfrogStep, v₀]
    rw [elasticCouplingMatrix_mulVec_inr] at hstepv
    have h1 : (Matrix.staggered4DiffPlusY 4 4 1 *ᵥ fun q ↦ σ₀ (1, q)) (1, 0) = 0 := by
      rw [Matrix.staggered4DiffPlusY_mulVec]
      simp [show ∀ q, σ₀ (1, q) = 0 from fun q ↦ by simp [σ₀]]
    have h2 : (Matrix.staggered4DiffMinusX 4 4 1 *ᵥ fun q ↦ σ₀ (2, q)) (1, 0) = -(9 / 8 : ℝ) := by
      rw [Matrix.staggered4DiffMinusX_mulVec, show ((1 : ZMod 4) - 1, (0 : ZMod 4)) = (0, 0)
        from by decide]
      simp [σ₀, show ((1 : ZMod 4) - 2, (0 : ZMod 4)) ≠ (0, 0) from by decide,
        show ((1 : ZMod 4), (0 : ZMod 4)) ≠ (0, 0) from by decide,
        show ((1 : ZMod 4) + 1, (0 : ZMod 4)) ≠ (0, 0) from by decide]
    have hρ10 : ρ (1, 0) = 2.1 := by
      dsimp [ρ]; simp only [show ((1 : ZMod 4), (0 : ZMod 4)).1 ≠ 0 by decide, ite_false]
    rw [h1, h2, hρ10] at hstepv; rw [hstepv] at hval; norm_num [dt] at hval
  exact ⟨htraj, hcons, hcons.symm ▸ elasticLeapfrogEnergy_pos_of_heterogeneous_cfl 4 4
    (by norm_num) hρ_lo hρ_hi (by norm_num) hcs_lo hcs_lt hcp_hi hcfl hp0 (Or.inl hv1_ne)⟩

end DiscreteElasticLeapfrog

/-! ### 4. Marmousi2 Parameter Range in IEEE-754 `fp16` -/

section Marmousi2FP16

private lemma binary16_precision_eq : FloatingPoint.binary16Format.precision = 11 :=
  FloatingPoint.binary16Format_params.1

private lemma in_fp16_of_bounds {x : ℝ}
    (hlo : FloatingPoint.smallestNormal FloatingPoint.binary16Format ≤ |x|)
    (hhi : |x| ≤ FloatingPoint.largestFinite FloatingPoint.binary16Format) :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary16Format
      (FloatingPoint.rnBinade 11 x) := by
  simpa only [binary16_precision_eq] using FloatingPoint.isFiniteBinaryFloat_rnBinade hlo hhi

private lemma in_fp16_of_pos_bounds {x : ℝ} (hx : 0 < x)
    (hlo : FloatingPoint.smallestNormal FloatingPoint.binary16Format ≤ x)
    (hhi : x ≤ FloatingPoint.largestFinite FloatingPoint.binary16Format) :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary16Format
      (FloatingPoint.rnBinade 11 x) :=
  in_fp16_of_bounds (by rwa [abs_of_pos hx]) (by rwa [abs_of_pos hx])

/-- Verification of the Marmousi2 parameter range in IEEE-754 `fp16` (`binary16Format`). -/
theorem marmousi2_params_in_fp16_normal_range {ρ cs cp : ℝ}
    (hρ_lo : 2.0293 ≤ ρ) (hρ_hi : ρ ≤ 2.6230)
    (hcs_lo : 1.0117 ≤ cs) (hcs_cp : cs < cp) (hcp_hi : cp ≤ 4.6992) :
    let fmt := FloatingPoint.binary16Format; let lo := FloatingPoint.smallestNormal fmt
    let hi := FloatingPoint.largestFinite fmt
    (lo ≤ ρ ∧ ρ ≤ hi ∧ FloatingPoint.IsFiniteBinaryFloat fmt (FloatingPoint.rnBinade 11 ρ)) ∧
    (lo ≤ ρ⁻¹ ∧ ρ⁻¹ ≤ hi ∧
      FloatingPoint.IsFiniteBinaryFloat fmt (FloatingPoint.rnBinade 11 ρ⁻¹)) ∧
    (lo ≤ cs ∧ cs ≤ hi ∧ FloatingPoint.IsFiniteBinaryFloat fmt (FloatingPoint.rnBinade 11 cs)) ∧
    (lo ≤ cp ∧ cp ≤ hi ∧ FloatingPoint.IsFiniteBinaryFloat fmt (FloatingPoint.rnBinade 11 cp)) ∧
    (lo ≤ lameMu ρ cs ∧ lameMu ρ cs ≤ hi ∧
      FloatingPoint.IsFiniteBinaryFloat fmt (FloatingPoint.rnBinade 11 (lameMu ρ cs))) ∧
    (lo ≤ lameLambda ρ cp cs + 2 * lameMu ρ cs ∧
      lameLambda ρ cp cs + 2 * lameMu ρ cs ≤ hi ∧
      FloatingPoint.IsFiniteBinaryFloat fmt
        (FloatingPoint.rnBinade 11 (lameLambda ρ cp cs + 2 * lameMu ρ cs))) ∧
    (|lameLambda ρ cp cs| ≤ hi ∧
      ((lo ≤ |lameLambda ρ cp cs| ∨ lameLambda ρ cp cs = 0) →
        FloatingPoint.IsFiniteBinaryFloat fmt
          (FloatingPoint.rnBinade 11 (lameLambda ρ cp cs)))) := by
  intro fmt lo hi
  have hlo_lt : lo < 1 / 10000 := by linarith [FloatingPoint.binary16_smallestNormal_bounds.2]
  have hhi_eq : hi = 65504 := FloatingPoint.binary16_largestFinite_eq
  have hρ_pos : 0 < ρ := by linarith
  have hcs_pos : 0 < cs := by linarith
  have hcp_pos : 0 < cp := by linarith
  have hρ_inv_bounds : lo ≤ ρ⁻¹ ∧ ρ⁻¹ ≤ hi :=
    ⟨by linarith [(inv_le_inv₀ (by norm_num) hρ_pos).mpr hρ_hi],
     by linarith [(inv_le_inv₀ hρ_pos (by norm_num)).mpr hρ_lo]⟩
  have hcs_ub : cs ≤ 4.6992 := by linarith
  have hcp_lb : 1.0117 ≤ cp := by linarith
  have hmu_bounds : lo ≤ lameMu ρ cs ∧ lameMu ρ cs ≤ hi := by
    rw [lameMu_def]
    have hcs_sq_lo : (1.0117 : ℝ) ^ 2 ≤ cs ^ 2 := by nlinarith
    have hcs_sq_hi : cs ^ 2 ≤ (4.6992 : ℝ) ^ 2 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hlam2mu_bounds : lo ≤ lameLambda ρ cp cs + 2 * lameMu ρ cs ∧
      lameLambda ρ cp cs + 2 * lameMu ρ cs ≤ hi := by
    rw [lameLambda_add_two_lameMu]
    have hcp_sq_lo : (1.0117 : ℝ) ^ 2 ≤ cp ^ 2 := by nlinarith
    have hcp_sq_hi : cp ^ 2 ≤ (4.6992 : ℝ) ^ 2 := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hlam_hi : |lameLambda ρ cp cs| ≤ hi := by
    rw [lameLambda_def, abs_mul, abs_of_pos hρ_pos]
    have h1 := sq_le_sq' (by linarith) hcs_lo
    have h2 := sq_le_sq' (by linarith) hcs_ub
    have h3 := sq_le_sq' (by linarith) hcp_lb
    have h4 := sq_le_sq' (by linarith) hcp_hi
    have habs : |cp ^ 2 - 2 * cs ^ 2| ≤ 2 * (4.6992 : ℝ) ^ 2 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    linarith [mul_le_mul hρ_hi habs (abs_nonneg _) (by norm_num)]
  refine ⟨⟨by linarith, by linarith, in_fp16_of_pos_bounds hρ_pos (by linarith) (by linarith)⟩,
    ⟨hρ_inv_bounds.1, hρ_inv_bounds.2,
      in_fp16_of_pos_bounds (inv_pos.mpr hρ_pos) hρ_inv_bounds.1 hρ_inv_bounds.2⟩,
    ⟨by linarith, by linarith, in_fp16_of_pos_bounds hcs_pos (by linarith) (by linarith)⟩,
    ⟨by linarith, by linarith, in_fp16_of_pos_bounds hcp_pos (by linarith) (by linarith)⟩,
    ⟨hmu_bounds.1, hmu_bounds.2,
      in_fp16_of_pos_bounds (lameMu_pos hρ_pos hcs_pos) hmu_bounds.1 hmu_bounds.2⟩,
    ⟨hlam2mu_bounds.1, hlam2mu_bounds.2,
      in_fp16_of_pos_bounds (lameLambda_add_two_lameMu_pos hρ_pos hcp_pos)
        hlam2mu_bounds.1 hlam2mu_bounds.2⟩,
    ⟨hlam_hi, fun hcond ↦ ?_⟩⟩
  rcases hcond with hge | h0
  · exact in_fp16_of_bounds hge hlam_hi
  · rw [h0, FloatingPoint.rnBinade_zero]; exact FloatingPoint.isFiniteBinaryFloat_zero fmt

/-- Poisson-solid witness inside the Marmousi2 parameter box (`ρ = 2.5`, `cs = 2`, `cp = 2 * √2`)
where `lameLambda ρ cp cs = 0 < smallestNormal binary16Format`. -/
theorem marmousi2_lambda_poisson_zero_witness :
    let ρ : ℝ := 2.5; let cs : ℝ := 2; let cp : ℝ := 2 * Real.sqrt 2
    2.0293 ≤ ρ ∧ ρ ≤ 2.6230 ∧ 1.0117 ≤ cs ∧ cs < cp ∧ cp ≤ 4.6992 ∧
      lameLambda ρ cp cs = 0 ∧
      |lameLambda ρ cp cs| < FloatingPoint.smallestNormal FloatingPoint.binary16Format := by
  intro ρ cs cp
  have hrt_lo : (1.41 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrt_hi : Real.sqrt 2 < (1.42 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlam0 : lameLambda ρ cp cs = 0 := by
    rw [lameLambda_def, show cp ^ 2 = 2 * cs ^ 2 by
      dsimp [cp, cs]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num, sub_self, mul_zero]
  refine ⟨by norm_num [ρ], by norm_num [ρ], by norm_num [cs], by linarith, by linarith, hlam0, ?_⟩
  rw [hlam0, abs_zero]; exact FloatingPoint.smallestNormal_pos FloatingPoint.binary16Format

end Marmousi2FP16

end Papers.arxiv_2310_00236
