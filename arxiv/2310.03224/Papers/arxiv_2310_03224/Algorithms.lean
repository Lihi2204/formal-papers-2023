module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Papers.arxiv_2310_03224.Operators

/-!
# One-Bit Singular Value Thresholding Algorithms and Adaptive Bregman Dithering

Formalization of Section III of Arian Eamaz, Farhang Yeganegi, and Mojtaba
Soltanalian, *"Matrix Completion from One-Bit Dither Samples"* (`arXiv:2310.03224v1`), under
standard Lean axioms:

- **Section III.A**: the OB-SVT-I Lagrangian (`obSvtILagrangian`), its exact
  proximal completion-of-squares decomposition via `Matrix.nuclearProxObj`, global minimizer
  characterization via `Matrix.singularValueThreshold`
  (`isMin_obSvtILagrangian_iff_eq_obSvtIPrimal`), primal–dual updates (`obSvtIPrimal`,
  `obSvtIDual`), and noisy OB-SVT-I Lagrangians and indicator-gated updates
  (`noisyObSvtILagrangianPos`, `noisyObSvtILagrangian`,
  `isMin_noisyObSvtILagrangian_iff_eq_obSvtIPrimal`, `noisyObSvtIGrad`, `noisyObSvtIDual`).
- **Section III.B**: the OB-SVT-II positive-part Lagrangian (`obSvtIILagrangian`), dual update
  (`obSvtIIDual`), dual monotonicity, and fixed-point feasibility characterization.
- **Section III.C**: the block-sparse sketch matrix (`blockSparseSketch`), sketched measurement
  operator and adjoint (`sketchedMCOp`, `sketchedMCAdjoint`), sketched Lagrangian
  (`randomizedObSvtLagrangian`), and Randomized OB-SVT updates (`randomizedObSvtPrimal`,
  `randomizedObSvtDual`).
- **Section III.D**: vector and matrix Bregman divergences via
  `Optimization.subgradBregmanDiv`, equivalence of minimizers between the Bregman subgradient
  subproblem and the shifted-threshold subproblem in both vector
  and nuclear-norm matrix settings, and adaptive one-bit dither threshold updates
  (`adaptiveDitherUpdate`, `adaptiveDitherObjective`).

## Main declarations

- `Papers.arxiv_2310_03224.obSvtILagrangian`,
  `Papers.arxiv_2310_03224.obSvtILagrangian_eq_nuclearProxObj`,
  `Papers.arxiv_2310_03224.obSvtIPrimal`, `Papers.arxiv_2310_03224.obSvtIDual`,
  `Papers.arxiv_2310_03224.isMin_obSvtILagrangian_iff_eq_obSvtIPrimal`,
  `Papers.arxiv_2310_03224.obSvtIDual_nonneg`,
  `Papers.arxiv_2310_03224.noisyObSvtILagrangianPos`,
  `Papers.arxiv_2310_03224.noisyObSvtILagrangian`,
  `Papers.arxiv_2310_03224.noisyObSvtILagrangianPos_eq_of_le`,
  `Papers.arxiv_2310_03224.isMin_noisyObSvtILagrangian_iff_eq_obSvtIPrimal`,
  `Papers.arxiv_2310_03224.noisyObSvtIGradGlobal`,
  `Papers.arxiv_2310_03224.noisyObSvtIGrad`,
  `Papers.arxiv_2310_03224.noisyObSvtIGradGlobal_eq_noisyObSvtIGrad_of_le`,
  `Papers.arxiv_2310_03224.noisyObSvtIGrad_eq_vecPosPart_of_nonneg`,
  `Papers.arxiv_2310_03224.exists_noisyObSvtIGradGlobal_ne_noisyObSvtIGrad`,
  `Papers.arxiv_2310_03224.noisyObSvtIDual`.
- `Papers.arxiv_2310_03224.obSvtIILagrangian`, `Papers.arxiv_2310_03224.obSvtIIDual`,
  `Papers.arxiv_2310_03224.le_obSvtIIDual_of_nonneg`,
  `Papers.arxiv_2310_03224.obSvtIIDual_eq_self_iff`.
- `Papers.arxiv_2310_03224.blockSparseSketch`,
  `Papers.arxiv_2310_03224.blockSparseSketch_mulVec`,
  `Papers.arxiv_2310_03224.sketchedMCOp`, `Papers.arxiv_2310_03224.sketchedMCAdjoint`,
  `Papers.arxiv_2310_03224.frobeniusBilin_sketchedMCAdjoint_left`,
  `Papers.arxiv_2310_03224.randomizedObSvtLagrangian`,
  `Papers.arxiv_2310_03224.randomizedObSvtPrimal`,
  `Papers.arxiv_2310_03224.randomizedObSvtDual`.
- `Papers.arxiv_2310_03224.vecBregmanDist`,
  `Papers.arxiv_2310_03224.vecBregmanDist_eq_subgradBregmanDiv`,
  `Papers.arxiv_2310_03224.matBregmanDist`,
  `Papers.arxiv_2310_03224.matBregmanDist_eq_subgradBregmanDiv`,
  `Papers.arxiv_2310_03224.vecBregmanSubgradUpdate_eq`,
  `Papers.arxiv_2310_03224.isMin_vecBregmanSubproblem_iff_isMin_shiftedObj`,
  `Papers.arxiv_2310_03224.matBregmanSubgradUpdate_eq`,
  `Papers.arxiv_2310_03224.isMin_matNuclearBregmanSubproblem_iff_isMin_shiftedObj`,
  `Papers.arxiv_2310_03224.adaptiveDitherUpdate`,
  `Papers.arxiv_2310_03224.le_adaptiveDitherUpdate`,
  `Papers.arxiv_2310_03224.adaptiveDitherObjective`.

## Source correspondence

- `OB-MC-ver02.tex`:
  - Section III.A:
    `obSvtILagrangian`, `obSvtIPrimal`, `obSvtIDual`,
    `isMin_obSvtILagrangian_iff_eq_obSvtIPrimal`, `noisyObSvtILagrangianPos`,
    `noisyObSvtILagrangian`, `noisyObSvtILagrangianPos_eq_of_le`,
    `isMin_noisyObSvtILagrangian_iff_eq_obSvtIPrimal`, `noisyObSvtIGradGlobal`,
    `noisyObSvtIGrad`, `exists_noisyObSvtIGradGlobal_ne_noisyObSvtIGrad`, `noisyObSvtIDual`.
  - Section III.B:
    `obSvtIILagrangian`, `obSvtIIDual`, `le_obSvtIIDual_of_nonneg`, `obSvtIIDual_eq_self_iff`.
  - Section III.C:
    `blockSparseSketch`, `blockSparseSketch_mulVec`, `sketchedMCOp`, `sketchedMCAdjoint`,
    `randomizedObSvtLagrangian`, `randomizedObSvtPrimal`, `randomizedObSvtDual`.
  - Section III.D:
    `vecBregmanDist`, `vecBregmanDist_eq_subgradBregmanDiv`, `matBregmanDist`,
    `matBregmanDist_eq_subgradBregmanDiv`, `vecBregmanSubgradUpdate_eq`,
    `isMin_vecBregmanSubproblem_iff_isMin_shiftedObj`, `matBregmanSubgradUpdate_eq`,
    `isMin_matNuclearBregmanSubproblem_iff_isMin_shiftedObj`, `adaptiveDitherUpdate`,
    `adaptiveDitherObjective`.

## Formalization Notes

- Section III.A (`OB-MC-ver02.tex:547-572`, `\eqref{Steph_10}`): the source text defines the
  noisy OB-SVT-I dual residual using the global vector event indicator
  `1_{(A(X^{(k)}) ≤ t)}` (`noisyObSvtIGradGlobal`), which zeros the entire residual vector on
  mixed-sign iterates where one coordinate satisfies `A(X^{(k)})_p > t_p` while another violates
  `A(X^{(k)})_q < t_q - (σ_z)_q`. The repaired coordinatewise update `noisyObSvtIGrad` gates each
  coordinate individually (`if A(X^{(k)}) p ≤ t p ... else 0`), coincides with
  `noisyObSvtIGradGlobal` when `A(X^{(k)}) ≤ t`, and equals `((t - σ_z) - A(X^{(k)}))⁺` when
  `0 ≤ σ_z`; see `exists_noisyObSvtIGradGlobal_ne_noisyObSvtIGrad`.
-/

public section

namespace Papers.arxiv_2310_03224

open scoped Matrix InnerProductSpace

/-! ### 1. OB-SVT-I (Noiseless and Noisy Formulations) -/

section ObSvtI

variable {I J : Type*} {m : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- Lagrangian `L(X, y) = τ ‖X‖_* + (1/2) ‖X‖_F² + yᵀ (t - A(X))` for noiseless one-bit matrix
completion. -/
noncomputable def obSvtILagrangian [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y : Fin m × Ω → ℝ) : ℝ :=
  τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
    ∑ p : Fin m × Ω, y p * (t p - oneBitMCOp Ω R X p)

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `obSvtILagrangian`. -/
theorem obSvtILagrangian_def [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y : Fin m × Ω → ℝ) :
    obSvtILagrangian Ω R t τ X y =
      τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
        ∑ p : Fin m × Ω, y p * (t p - oneBitMCOp Ω R X p) := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Completion-of-squares decomposition relating `obSvtILagrangian` to
`Matrix.nuclearProxObj τ (A*(y)) X`. -/
theorem obSvtILagrangian_eq_nuclearProxObj [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (t : Fin m × Ω → ℝ) (τ : ℝ)
    (X : Matrix I J ℝ) (y : Fin m × Ω → ℝ) :
    obSvtILagrangian Ω R t τ X y =
      Matrix.nuclearProxObj τ (oneBitMCAdjoint Ω R y) X -
        (1 / 2 : ℝ) * ‖oneBitMCAdjoint Ω R y‖ ^ 2 +
        ∑ p : Fin m × Ω, y p * t p := by
  rw [obSvtILagrangian_def, Matrix.nuclearProxObj_def]
  have hsub : ‖X - oneBitMCAdjoint Ω R y‖ ^ 2 =
      ‖X‖ ^ 2 - 2 * Matrix.frobeniusBilin I J X (oneBitMCAdjoint Ω R y) +
        ‖oneBitMCAdjoint Ω R y‖ ^ 2 := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq,
      ← Matrix.frobeniusBilin_self_eq_norm_sq]
    simp only [map_sub, LinearMap.sub_apply, Matrix.frobeniusBilin_symm (oneBitMCAdjoint Ω R y) X]
    ring
  have hadj := frobeniusBilin_oneBitMCAdjoint_left Ω R y X
  rw [Matrix.frobeniusBilin_symm] at hadj
  have hsum :
      (∑ p : Fin m × Ω, y p * (t p - oneBitMCOp Ω R X p)) =
        (∑ p : Fin m × Ω, y p * t p) - ∑ p : Fin m × Ω, y p * oneBitMCOp Ω R X p := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum, ← hadj, hsub]
  ring

/-- Primal singular value thresholding step `X^{(k)} = D_τ(A*(y^{(k-1)}))` of OB-SVT-I and
OB-SVT-II. -/
noncomputable def obSvtIPrimal [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (τ : ℝ) (y : Fin m × Ω → ℝ) : Matrix I J ℝ :=
  Matrix.singularValueThreshold τ (oneBitMCAdjoint Ω R y)

/-- Definitional expansion of `obSvtIPrimal`. -/
theorem obSvtIPrimal_def [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (τ : ℝ) (y : Fin m × Ω → ℝ) :
    obSvtIPrimal Ω R τ y = Matrix.singularValueThreshold τ (oneBitMCAdjoint Ω R y) := by rfl

/-- Exact equivalence between the primal Lagrangian minimization problem `argmin_X L(X, y)` and
the singular value thresholding update `obSvtIPrimal Ω R τ y` for `0 ≤ τ`. -/
theorem isMin_obSvtILagrangian_iff_eq_obSvtIPrimal [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (t : Fin m × Ω → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (y : Fin m × Ω → ℝ) (X₀ : Matrix I J ℝ) :
    (∀ X : Matrix I J ℝ, obSvtILagrangian Ω R t τ X₀ y ≤ obSvtILagrangian Ω R t τ X y) ↔
      X₀ = obSvtIPrimal Ω R τ y := by
  rw [obSvtIPrimal_def, ← Matrix.isMin_nuclearProxObj_iff_eq_singularValueThreshold hτ]
  refine forall_congr' fun X ↦ ?_
  rw [obSvtILagrangian_eq_nuclearProxObj Ω R t τ X₀ y,
    obSvtILagrangian_eq_nuclearProxObj Ω R t τ X y]
  constructor <;> intro h <;> linarith

/-- Dual Uzawa projection update `y^{(k)} = (y^{(k-1)} + δ_k (t - A(X^{(k)})))⁺` of OB-SVT-I. -/
def obSvtIDual (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (δ : ℝ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    Fin m × Ω → ℝ :=
  vecPosPart (y + δ • (t - oneBitMCOp Ω R Xk))

/-- Definitional expansion of `obSvtIDual`. -/
theorem obSvtIDual_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (δ : ℝ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    obSvtIDual Ω R t δ y Xk = vecPosPart (y + δ • (t - oneBitMCOp Ω R Xk)) := by rfl

@[simp, grind =]
theorem obSvtIDual_apply (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (δ : ℝ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) (p : Fin m × Ω) :
    obSvtIDual Ω R t δ y Xk p = posPart (y p + δ * (t p - oneBitMCOp Ω R Xk p)) := by
  simp [obSvtIDual_def]

/-- Every OB-SVT-I dual iterate `obSvtIDual` is entrywise nonnegative. -/
theorem obSvtIDual_nonneg (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (δ : ℝ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) (p : Fin m × Ω) :
    0 ≤ obSvtIDual Ω R t δ y Xk p := by
  rw [obSvtIDual_apply]
  exact posPart_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Noisy OB-SVT-I Lagrangian with positive-part constraint
`L^n(X, y₁) = τ ‖X‖_* + (1/2) ‖X‖_F² + y₁ᵀ ((t - A(X))⁺ - σ_z)`. -/
noncomputable def noisyObSvtILagrangianPos [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y₁ : Fin m × Ω → ℝ) : ℝ :=
  τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
    ∑ p : Fin m × Ω, y₁ p * (vecPosPart (t - oneBitMCOp Ω R X) p - σz p)

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `noisyObSvtILagrangianPos`. -/
theorem noisyObSvtILagrangianPos_def [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y₁ : Fin m × Ω → ℝ) :
    noisyObSvtILagrangianPos Ω R t σz τ X y₁ =
      τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
        ∑ p : Fin m × Ω, y₁ p * (vecPosPart (t - oneBitMCOp Ω R X) p - σz p) := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Simplified noisy OB-SVT-I Lagrangian on the active branch `A(X) ≤ t`:
`L^n(X, y₁) = τ ‖X‖_* + (1/2) ‖X‖_F² + y₁ᵀ (t - σ_z - A(X))`. -/
noncomputable def noisyObSvtILagrangian [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y₁ : Fin m × Ω → ℝ) : ℝ :=
  obSvtILagrangian Ω R (t - σz) τ X y₁

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `noisyObSvtILagrangian`. -/
theorem noisyObSvtILagrangian_def [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y₁ : Fin m × Ω → ℝ) :
    noisyObSvtILagrangian Ω R t σz τ X y₁ =
      τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
        ∑ p : Fin m × Ω, y₁ p * (t p - σz p - oneBitMCOp Ω R X p) := by rfl

/-- On the active branch `A(X) ≤ t`, `noisyObSvtILagrangianPos` equals `noisyObSvtILagrangian`. -/
theorem noisyObSvtILagrangianPos_eq_of_le [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y₁ : Fin m × Ω → ℝ)
    (hle : oneBitMCOp Ω R X ≤ t) :
    noisyObSvtILagrangianPos Ω R t σz τ X y₁ = noisyObSvtILagrangian Ω R t σz τ X y₁ := by
  simp only [noisyObSvtILagrangianPos_def, noisyObSvtILagrangian_def]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hnn : 0 ≤ t p - oneBitMCOp Ω R X p := sub_nonneg.mpr (hle p)
  rw [vecPosPart_apply, Pi.sub_apply, posPart_eq_self_of_nonneg hnn]
  ring

/-- Global minimizer characterization of `noisyObSvtILagrangian` via `obSvtIPrimal` for `0 ≤ τ`. -/
theorem isMin_noisyObSvtILagrangian_iff_eq_obSvtIPrimal [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (y₁ : Fin m × Ω → ℝ) (X₀ : Matrix I J ℝ) :
    (∀ X : Matrix I J ℝ,
      noisyObSvtILagrangian Ω R t σz τ X₀ y₁ ≤ noisyObSvtILagrangian Ω R t σz τ X y₁) ↔
      X₀ = obSvtIPrimal Ω R τ y₁ :=
  isMin_obSvtILagrangian_iff_eq_obSvtIPrimal Ω R (t - σz) hτ y₁ X₀

/-- Coordinatewise-indicator repair of the noisy OB-SVT-I residual (`\eqref{Steph_10}`):
`p ↦ ((t p - σ_z p) - A(X^{(k)}) p)⁺` when `A(X^{(k)}) p ≤ t p` and `0` otherwise. Unlike the
source text's global vector indicator (`noisyObSvtIGradGlobal`), this gates each coordinate
independently so mixed-sign iterates still update violated entries. -/
noncomputable def noisyObSvtIGrad (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) : Fin m × Ω → ℝ := by
  classical
  exact fun p ↦
    if oneBitMCOp Ω R Xk p ≤ t p then
      posPart ((t p - σz p) - oneBitMCOp Ω R Xk p)
    else 0

@[simp, grind =]
theorem noisyObSvtIGrad_apply (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) (p : Fin m × Ω) :
    noisyObSvtIGrad Ω R t σz Xk p =
      (by classical
        exact if oneBitMCOp Ω R Xk p ≤ t p then
          posPart ((t p - σz p) - oneBitMCOp Ω R Xk p)
        else 0) := by rfl

/-- Literal global-indicator noisy OB-SVT-I residual from `OB-MC-ver02.tex:547-572`
(`\eqref{Steph_10}`): `((t - σ_z) - A(X^{(k)}))⁺ 1_{(A(X^{(k)}) ≤ t)}`, which vanishes identically
whenever any single coordinate exceeds `t_p`. -/
noncomputable def noisyObSvtIGradGlobal (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) : Fin m × Ω → ℝ :=
  by classical
    exact if oneBitMCOp Ω R Xk ≤ t then
      vecPosPart ((t - σz) - oneBitMCOp Ω R Xk)
    else 0

/-- Definitional expansion of `noisyObSvtIGradGlobal`. -/
theorem noisyObSvtIGradGlobal_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    noisyObSvtIGradGlobal Ω R t σz Xk =
      (by classical
        exact if oneBitMCOp Ω R Xk ≤ t then
          vecPosPart ((t - σz) - oneBitMCOp Ω R Xk)
        else 0) := by rfl

/-- Coincidence lemma: under `A(X^{(k)}) ≤ t`, the global-indicator formula `noisyObSvtIGradGlobal`
agrees with the coordinatewise repair `noisyObSvtIGrad`. -/
theorem noisyObSvtIGradGlobal_eq_noisyObSvtIGrad_of_le (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (t σz : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ)
    (hle : oneBitMCOp Ω R Xk ≤ t) :
    noisyObSvtIGradGlobal Ω R t σz Xk = noisyObSvtIGrad Ω R t σz Xk := by
  ext p
  rw [noisyObSvtIGradGlobal_def, noisyObSvtIGrad_apply]
  split_ifs with h1
  · rw [vecPosPart_apply, Pi.sub_apply, Pi.sub_apply]
  · exact False.elim (h1 (hle p))

/-- When `0 ≤ σ_z`, the coordinatewise indicator repair `noisyObSvtIGrad` simplifies unconditionally
to `((t - σ_z) - A(X^{(k)}))⁺`. -/
theorem noisyObSvtIGrad_eq_vecPosPart_of_nonneg (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) {σz : Fin m × Ω → ℝ} (hσ : 0 ≤ σz) (Xk : Matrix I J ℝ) :
    noisyObSvtIGrad Ω R t σz Xk = vecPosPart ((t - σz) - oneBitMCOp Ω R Xk) := by
  ext p
  rw [noisyObSvtIGrad_apply, vecPosPart_apply, Pi.sub_apply, Pi.sub_apply]
  split_ifs with hp
  · rfl
  · have hlt : t p < oneBitMCOp Ω R Xk p := lt_of_not_ge hp
    have hσp : 0 ≤ σz p := hσ p
    exact (posPart_eq_zero_of_nonpos (by linarith)).symm

/-- Separation witness (`2 × 2`) showing `noisyObSvtIGradGlobal` (`\eqref{Steph_10}`) vanishes on
mixed-sign iterates where `A(X^{(k)})` satisfies `t` at one coordinate and violates `t - σ_z` at
another, while the coordinatewise repair `noisyObSvtIGrad` remains nonzero. -/
theorem exists_noisyObSvtIGradGlobal_ne_noisyObSvtIGrad :
    ∃ (Ω : Finset (Fin 2 × Fin 2)) (R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (t σz : Fin 1 × Ω → ℝ) (Xk : Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ σz ∧ (∀ ℓ : Fin 1, ∀ ω ∈ Ω, (R ℓ ω.1 ω.2) ^ 2 = 1) ∧
        noisyObSvtIGradGlobal Ω R t σz Xk = 0 ∧ noisyObSvtIGrad Ω R t σz Xk ≠ 0 := by
  let Ω : Finset (Fin 2 × Fin 2) := Finset.univ
  let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of (fun _ _ ↦ (1 : ℝ))
  let t : Fin 1 × Ω → ℝ := 0
  let σz : Fin 1 × Ω → ℝ := fun _ ↦ (1 : ℝ)
  let Xk : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
  refine ⟨Ω, R, t, σz, Xk, fun _ ↦ by norm_num, fun _ _ _ ↦ by simp [R], ?_, ?_⟩
  · have hnle : ¬ oneBitMCOp Ω R Xk ≤ t := fun hle ↦ by
      have h00 := hle ⟨0, ⟨(0, 0), Finset.mem_univ _⟩⟩
      simp [oneBitMCOp_apply, R, t, Xk] at h00
      norm_num at h00
    simp [noisyObSvtIGradGlobal_def, hnle]
  · intro heq
    have h11 := congrFun heq ⟨0, ⟨(1, 1), Finset.mem_univ _⟩⟩
    simp [noisyObSvtIGrad_apply, oneBitMCOp_apply, R, t, σz, Xk, posPart_def] at h11
    norm_num at h11

/-- Noisy OB-SVT-I dual update `y₁^{(k)} = (y₁^{(k-1)} + δ_k g^{(k)})⁺`. -/
noncomputable def noisyObSvtIDual (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (δ : ℝ) (y₁ : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    Fin m × Ω → ℝ :=
  vecPosPart (y₁ + δ • noisyObSvtIGrad Ω R t σz Xk)

/-- Definitional expansion of `noisyObSvtIDual`. -/
theorem noisyObSvtIDual_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (δ : ℝ) (y₁ : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    noisyObSvtIDual Ω R t σz δ y₁ Xk =
      vecPosPart (y₁ + δ • noisyObSvtIGrad Ω R t σz Xk) := by rfl

@[simp, grind =]
theorem noisyObSvtIDual_apply (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t σz : Fin m × Ω → ℝ) (δ : ℝ) (y₁ : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) (p : Fin m × Ω) :
    noisyObSvtIDual Ω R t σz δ y₁ Xk p =
      posPart (y₁ p + δ * noisyObSvtIGrad Ω R t σz Xk p) := by
  simp [noisyObSvtIDual_def]

end ObSvtI

/-! ### 2. OB-SVT-II -/

section ObSvtII

variable {I J : Type*} {m : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- Positive-part equality-reformulated Lagrangian
`L^{(1)}(X, y) = τ ‖X‖_* + (1/2) ‖X‖_F² + yᵀ (t - A(X))⁺` for OB-SVT-II. -/
noncomputable def obSvtIILagrangian [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y : Fin m × Ω → ℝ) : ℝ :=
  τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
    ∑ p : Fin m × Ω, y p * vecPosPart (t - oneBitMCOp Ω R X) p

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `obSvtIILagrangian`. -/
theorem obSvtIILagrangian_def [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) (y : Fin m × Ω → ℝ) :
    obSvtIILagrangian Ω R t τ X y =
      τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
        ∑ p : Fin m × Ω, y p * vecPosPart (t - oneBitMCOp Ω R X) p := by rfl

/-- Dual update `y^{(k)} = y^{(k-1)} + δ_k (t - A(X^{(k)}))⁺` of OB-SVT-II. -/
def obSvtIIDual (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (δ : ℝ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    Fin m × Ω → ℝ :=
  y + δ • vecPosPart (t - oneBitMCOp Ω R Xk)

/-- Definitional expansion of `obSvtIIDual`. -/
theorem obSvtIIDual_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (δ : ℝ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    obSvtIIDual Ω R t δ y Xk = y + δ • vecPosPart (t - oneBitMCOp Ω R Xk) := by rfl

@[simp, grind =]
theorem obSvtIIDual_apply (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) (δ : ℝ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) (p : Fin m × Ω) :
    obSvtIIDual Ω R t δ y Xk p = y p + δ * posPart (t p - oneBitMCOp Ω R Xk p) := by
  simp [obSvtIIDual_def]

/-- For `0 ≤ δ`, the OB-SVT-II dual update is entrywise nondecreasing (`y ≤ obSvtIIDual`). -/
theorem le_obSvtIIDual_of_nonneg (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    y ≤ obSvtIIDual Ω R t δ y Xk := fun p ↦ by
  simp only [obSvtIIDual_apply, le_add_iff_nonneg_right]
  exact mul_nonneg hδ (posPart_nonneg _)

/-- For `0 < δ`, the OB-SVT-II dual update is stationary (`y^{(k)} = y^{(k-1)}`) if and only if
`X^{(k)}` satisfies all linear inequality constraints `t ≤ A(X^{(k)})`. -/
theorem obSvtIIDual_eq_self_iff (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (t : Fin m × Ω → ℝ) {δ : ℝ} (hδ : 0 < δ) (y : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    obSvtIIDual Ω R t δ y Xk = y ↔ t ≤ oneBitMCOp Ω R Xk := by
  rw [funext_iff, Pi.le_def]
  refine forall_congr' fun p ↦ ?_
  rw [obSvtIIDual_apply, add_eq_left, mul_eq_zero, or_iff_right hδ.ne',
    posPart_eq_zero_iff, sub_nonpos]

end ObSvtII

/-! ### 3. Randomized Sketched OB-SVT -/

section RandomizedObSvt

variable {I J : Type*} {m s : ℕ}

/-- Block-sparse sketch matrix `S ∈ ℝ^{s × (m m')}` selecting the `ℓ₀`-th dither block via a
dense block `G ∈ ℝ^{s × m'}` and zeroing all other dither blocks. -/
def blockSparseSketch (Ω : Finset (I × J)) (ℓ₀ : Fin m)
    (G : Matrix (Fin s) Ω ℝ) : Matrix (Fin s) (Fin m × Ω) ℝ :=
  Matrix.of fun row p ↦ if p.1 = ℓ₀ then G row p.2 else 0

/-- Definitional expansion of `blockSparseSketch`. -/
theorem blockSparseSketch_def (Ω : Finset (I × J)) (ℓ₀ : Fin m)
    (G : Matrix (Fin s) Ω ℝ) :
    blockSparseSketch Ω ℓ₀ G = Matrix.of fun row p ↦ if p.1 = ℓ₀ then G row p.2 else 0 := by rfl

@[simp, grind =]
theorem blockSparseSketch_apply (Ω : Finset (I × J)) (ℓ₀ : Fin m)
    (G : Matrix (Fin s) Ω ℝ) (row : Fin s) (p : Fin m × Ω) :
    blockSparseSketch Ω ℓ₀ G row p = if p.1 = ℓ₀ then G row p.2 else 0 := by rfl

/-- Applying `blockSparseSketch Ω ℓ₀ G` to a stacked vector `v : Fin m × Ω → ℝ` extracts the
`ℓ₀`-th block `ω ↦ v (ℓ₀, ω)` multiplied by `G`. -/
@[simp]
theorem blockSparseSketch_mulVec (Ω : Finset (I × J)) (ℓ₀ : Fin m)
    (G : Matrix (Fin s) Ω ℝ) (v : Fin m × Ω → ℝ) :
    blockSparseSketch Ω ℓ₀ G *ᵥ v = G *ᵥ (fun ω : Ω ↦ v (ℓ₀, ω)) := by
  ext row
  simp only [Matrix.mulVec, dotProduct, blockSparseSketch_apply, Fintype.sum_prod_type]
  simp [ite_mul]

/-- Sketched measurement operator `M(X) = S *ᵥ A(X)`. -/
def sketchedMCOp (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (X : Matrix I J ℝ) : Fin s → ℝ :=
  S *ᵥ oneBitMCOp Ω R X

/-- Definitional expansion of `sketchedMCOp`. -/
theorem sketchedMCOp_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (X : Matrix I J ℝ) :
    sketchedMCOp Ω R S X = S *ᵥ oneBitMCOp Ω R X := by rfl

@[simp, grind =]
theorem sketchedMCOp_apply (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (X : Matrix I J ℝ) (row : Fin s) :
    sketchedMCOp Ω R S X row = (S *ᵥ oneBitMCOp Ω R X) row := by rfl

/-- Adjoint `M*(y_s) = A*(Sᵀ *ᵥ y_s)` of the sketched measurement operator `sketchedMCOp`. -/
noncomputable def sketchedMCAdjoint (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (ys : Fin s → ℝ) : Matrix I J ℝ :=
  oneBitMCAdjoint Ω R (Sᵀ *ᵥ ys)

/-- Definitional expansion of `sketchedMCAdjoint`. -/
theorem sketchedMCAdjoint_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (ys : Fin s → ℝ) :
    sketchedMCAdjoint Ω R S ys = oneBitMCAdjoint Ω R (Sᵀ *ᵥ ys) := by rfl

/-- Exact adjoint identity `⟨M*(y_s), X⟩_F = ⟨y_s, M(X)⟩_2`. -/
theorem frobeniusBilin_sketchedMCAdjoint_left [Fintype I] [Fintype J] (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (S : Matrix (Fin s) (Fin m × Ω) ℝ)
    (ys : Fin s → ℝ) (X : Matrix I J ℝ) :
    Matrix.frobeniusBilin I J (sketchedMCAdjoint Ω R S ys) X =
      ∑ row : Fin s, ys row * sketchedMCOp Ω R S X row := by
  rw [sketchedMCAdjoint_def, frobeniusBilin_oneBitMCAdjoint_left, sketchedMCOp_def]
  change (Sᵀ *ᵥ ys) ⬝ᵥ oneBitMCOp Ω R X = ys ⬝ᵥ (S *ᵥ oneBitMCOp Ω R X)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

open scoped Matrix.Norms.Frobenius in
/-- Sketched Lagrangian `L^{(2)}(X, y_s) = τ ‖X‖_* + (1/2) ‖X‖_F² + y_sᵀ (S t - M(X))⁺` for
Randomized OB-SVT. -/
noncomputable def randomizedObSvtLagrangian [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ) (τ : ℝ)
    (X : Matrix I J ℝ) (ys : Fin s → ℝ) : ℝ :=
  τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
    ∑ row : Fin s, ys row * vecPosPart (S *ᵥ t - sketchedMCOp Ω R S X) row

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `randomizedObSvtLagrangian`. -/
theorem randomizedObSvtLagrangian_def [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ) (τ : ℝ)
    (X : Matrix I J ℝ) (ys : Fin s → ℝ) :
    randomizedObSvtLagrangian Ω R S t τ X ys =
      τ * Matrix.nuclearNorm X + (1 / 2 : ℝ) * ‖X‖ ^ 2 +
        ∑ row : Fin s, ys row * vecPosPart (S *ᵥ t - sketchedMCOp Ω R S X) row := by rfl

/-- Primal singular value thresholding update `X^{(k)} = D_τ(M*(y_s^{(k-1)}))` of Randomized
OB-SVT. -/
noncomputable def randomizedObSvtPrimal [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (τ : ℝ) (ys : Fin s → ℝ) : Matrix I J ℝ :=
  Matrix.singularValueThreshold τ (sketchedMCAdjoint Ω R S ys)

/-- Definitional expansion of `randomizedObSvtPrimal`. -/
theorem randomizedObSvtPrimal_def [Fintype I] [Fintype J] [DecidableEq J]
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (τ : ℝ) (ys : Fin s → ℝ) :
    randomizedObSvtPrimal Ω R S τ ys =
      Matrix.singularValueThreshold τ (sketchedMCAdjoint Ω R S ys) := by rfl

/-- Dual update `y_s^{(k)} = y_s^{(k-1)} + δ_k (S t - M(X^{(k)}))⁺` of Randomized OB-SVT. -/
def randomizedObSvtDual (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ) (δ : ℝ)
    (ys : Fin s → ℝ) (Xk : Matrix I J ℝ) : Fin s → ℝ :=
  ys + δ • vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk)

/-- Definitional expansion of `randomizedObSvtDual`. -/
theorem randomizedObSvtDual_def (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ) (δ : ℝ)
    (ys : Fin s → ℝ) (Xk : Matrix I J ℝ) :
    randomizedObSvtDual Ω R S t δ ys Xk =
      ys + δ • vecPosPart (S *ᵥ t - sketchedMCOp Ω R S Xk) := by rfl

@[simp, grind =]
theorem randomizedObSvtDual_apply (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (S : Matrix (Fin s) (Fin m × Ω) ℝ) (t : Fin m × Ω → ℝ) (δ : ℝ)
    (ys : Fin s → ℝ) (Xk : Matrix I J ℝ) (row : Fin s) :
    randomizedObSvtDual Ω R S t δ ys Xk row =
      ys row + δ * posPart ((S *ᵥ t) row - sketchedMCOp Ω R S Xk row) := by
  simp [randomizedObSvtDual_def]

end RandomizedObSvt

/-! ### 4. Adaptive Thresholding With Bregman Iterative Method -/

section AdaptiveBregman

/-- Vector Bregman divergence `D_g^p(u, v) = g(u) - g(v) - pᵀ (u - v)`. -/
def vecBregmanDist {n : Type*} [Fintype n] (g : (n → ℝ) → ℝ) (p u v : n → ℝ) : ℝ :=
  g u - g v - ∑ i : n, p i * (u i - v i)

/-- Definitional expansion of `vecBregmanDist`. -/
theorem vecBregmanDist_def {n : Type*} [Fintype n] (g : (n → ℝ) → ℝ) (p u v : n → ℝ) :
    vecBregmanDist g p u v = g u - g v - ∑ i : n, p i * (u i - v i) := by rfl

/-- Exact bridge from `vecBregmanDist` to `Optimization.subgradBregmanDiv` on
`EuclideanSpace ℝ n`. -/
theorem vecBregmanDist_eq_subgradBregmanDiv {n : Type*} [Fintype n]
    (g : (n → ℝ) → ℝ) (p u v : n → ℝ) :
    vecBregmanDist g p u v =
      Optimization.subgradBregmanDiv (fun w : EuclideanSpace ℝ n ↦ g w.ofLp)
        (WithLp.toLp 2 p) (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [vecBregmanDist_def, Optimization.subgradBregmanDiv_def, PiLp.inner_apply]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (p i) (u i - v i)

/-- Nonnegativity of `vecBregmanDist g p u v` whenever `p` lies in `Optimization.hilbertSubdiff`
at `v`. -/
theorem vecBregmanDist_nonneg_of_mem_hilbertSubdiff {n : Type*} [Fintype n]
    {g : (n → ℝ) → ℝ} {p v : n → ℝ}
    (hp : WithLp.toLp 2 p ∈
      Optimization.hilbertSubdiff (fun w : EuclideanSpace ℝ n ↦ g w.ofLp) (WithLp.toLp 2 v))
    (u : n → ℝ) :
    0 ≤ vecBregmanDist g p u v := by
  rw [vecBregmanDist_eq_subgradBregmanDiv]
  exact Optimization.subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff hp

@[simp]
theorem vecBregmanDist_self {n : Type*} [Fintype n] (g : (n → ℝ) → ℝ) (p v : n → ℝ) :
    vecBregmanDist g p v v = 0 := by
  simp [vecBregmanDist_def]

/-- Matrix Bregman divergence `D_g^P(U, V) = g(U) - g(V) - ⟨P, U - V⟩_F`. -/
def matBregmanDist {I J : Type*} [Fintype I] [Fintype J]
    (g : Matrix I J ℝ → ℝ) (P U V : Matrix I J ℝ) : ℝ :=
  g U - g V - Matrix.frobeniusBilin I J P (U - V)

/-- Definitional expansion of `matBregmanDist`. -/
theorem matBregmanDist_def {I J : Type*} [Fintype I] [Fintype J]
    (g : Matrix I J ℝ → ℝ) (P U V : Matrix I J ℝ) :
    matBregmanDist g P U V = g U - g V - Matrix.frobeniusBilin I J P (U - V) := by rfl

open scoped Matrix.Norms.Frobenius in
/-- Exact bridge from `matBregmanDist` to `Optimization.subgradBregmanDiv` on `Matrix I J ℝ`
equipped with the Frobenius inner product. -/
theorem matBregmanDist_eq_subgradBregmanDiv {I J : Type*} [Fintype I] [Fintype J]
    (g : Matrix I J ℝ → ℝ) (P U V : Matrix I J ℝ) :
    matBregmanDist g P U V = Optimization.subgradBregmanDiv g P U V := by
  rw [matBregmanDist_def, Optimization.subgradBregmanDiv_def,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobeniusBilin_apply]

/-- Under the Bregman subgradient invariant `p^{(k)} = Aᵀ (b^{(k+1)} - b)`, the subgradient
update `p^{(k+1)} = p^{(k)} + Aᵀ (b - A x^{(k+1)})` and the threshold-shift update
`b^{(k+2)} = b + (b^{(k+1)} - A x^{(k+1)})` preserve the invariant
`p^{(k+1)} = Aᵀ (b^{(k+2)} - b)`. -/
theorem vecBregmanSubgradUpdate_eq {q n : Type*} [Fintype q] [Fintype n]
    (A : Matrix q n ℝ) (b bk1 : q → ℝ) (xk1 : n → ℝ) :
    let pk : n → ℝ := Aᵀ *ᵥ (bk1 - b)
    let bk2 : q → ℝ := b + (bk1 - A *ᵥ xk1)
    pk + Aᵀ *ᵥ (b - A *ᵥ xk1) = Aᵀ *ᵥ (bk2 - b) := by
  intro pk bk2
  dsimp only [pk, bk2]
  rw [← Matrix.mulVec_add]
  congr 1
  ext i; simp [Pi.add_apply, Pi.sub_apply]

/-- Under `p^{(k)} = Aᵀ (b^{(k+1)} - b)`, the vector Bregman subproblem objective
`D_g^{p^{(k)}}(x, x^{(k)}) + (1/2) ‖A x - b‖₂²` and the shifted-threshold objective
`g(x) + (1/2) ‖A x - b^{(k+1)}‖₂²` differ by a constant independent of `x`. -/
theorem vecBregmanSubproblem_sub_shiftedObj_const {q n : Type*} [Fintype q] [Fintype n]
    (g : (n → ℝ) → ℝ) (A : Matrix q n ℝ) (b bk1 : q → ℝ) (xk x : n → ℝ) :
    let pk : n → ℝ := Aᵀ *ᵥ (bk1 - b)
    (vecBregmanDist g pk x xk + (1 / 2 : ℝ) * ∑ i : q, ((A *ᵥ x) i - b i) ^ 2) -
      (g x + (1 / 2 : ℝ) * ∑ i : q, ((A *ᵥ x) i - bk1 i) ^ 2) =
      -g xk + (∑ j : n, pk j * xk j) +
        (1 / 2 : ℝ) * (∑ i : q, (b i) ^ 2) -
        (1 / 2 : ℝ) * (∑ i : q, (bk1 i) ^ 2) := by
  intro pk
  have hdot : (∑ j : n, pk j * x j) = ∑ i : q, (bk1 i - b i) * (A *ᵥ x) i := by
    change pk ⬝ᵥ x = (bk1 - b) ⬝ᵥ (A *ᵥ x)
    dsimp only [pk]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [vecBregmanDist_def]
  have hlin : (∑ j : n, pk j * (x j - xk j)) =
      (∑ j : n, pk j * x j) - (∑ j : n, pk j * xk j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hlin, hdot]
  have hsq :
      (∑ i : q, ((A *ᵥ x) i - b i) ^ 2) - (∑ i : q, ((A *ᵥ x) i - bk1 i) ^ 2) =
        2 * (∑ i : q, (bk1 i - b i) * (A *ᵥ x) i) +
          (∑ i : q, (b i) ^ 2) - (∑ i : q, (bk1 i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Equivalence of global minimizers between the vector Bregman subgradient subproblem and the
shifted-threshold subproblem (in particular for `g(x) = ‖x‖₁`). -/
theorem isMin_vecBregmanSubproblem_iff_isMin_shiftedObj {q n : Type*} [Fintype q] [Fintype n]
    (g : (n → ℝ) → ℝ) (A : Matrix q n ℝ) (b bk1 : q → ℝ) (xk x₀ : n → ℝ) :
    let pk : n → ℝ := Aᵀ *ᵥ (bk1 - b)
    (∀ x : n → ℝ,
      vecBregmanDist g pk x₀ xk + (1 / 2 : ℝ) * ∑ i : q, ((A *ᵥ x₀) i - b i) ^ 2 ≤
        vecBregmanDist g pk x xk + (1 / 2 : ℝ) * ∑ i : q, ((A *ᵥ x) i - b i) ^ 2) ↔
    (∀ x : n → ℝ,
      g x₀ + (1 / 2 : ℝ) * ∑ i : q, ((A *ᵥ x₀) i - bk1 i) ^ 2 ≤
        g x + (1 / 2 : ℝ) * ∑ i : q, ((A *ᵥ x) i - bk1 i) ^ 2) := by
  intro pk
  refine forall_congr' fun x ↦ ?_
  have h₀ := vecBregmanSubproblem_sub_shiftedObj_const g A b bk1 xk x₀
  have hx := vecBregmanSubproblem_sub_shiftedObj_const g A b bk1 xk x
  dsimp only [pk] at h₀ hx ⊢
  constructor <;> intro h <;> linarith

/-- Matrix Bregman subgradient invariant preservation for `oneBitMCOp` and `oneBitMCAdjoint`:
under `P^{(k)} = A*(b^{(k+1)} - b)`, the subgradient step
`P^{(k+1)} = P^{(k)} + A*(b - A(X^{(k+1)}))` and add-back step
`b^{(k+2)} = b + (b^{(k+1)} - A(X^{(k+1)}))` satisfy `P^{(k+1)} = A*(b^{(k+2)} - b)`. -/
theorem matBregmanSubgradUpdate_eq {I J : Type*} {m : ℕ} (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (b bk1 : Fin m × Ω → ℝ) (Xk1 : Matrix I J ℝ) :
    let Pk : Matrix I J ℝ := oneBitMCAdjoint Ω R (bk1 - b)
    let bk2 : Fin m × Ω → ℝ := b + (bk1 - oneBitMCOp Ω R Xk1)
    Pk + oneBitMCAdjoint Ω R (b - oneBitMCOp Ω R Xk1) = oneBitMCAdjoint Ω R (bk2 - b) := by
  intro Pk bk2
  dsimp only [Pk, bk2]
  rw [← oneBitMCAdjoint_add]
  congr 1
  ext p; simp [Pi.add_apply, Pi.sub_apply]

/-- Equivalence of global minimizers between the matrix nuclear-norm Bregman subproblem
`D_{τ ‖·‖_*}^{P^{(k)}}(X, X^{(k)}) + (1/2) ‖A(X) - b‖₂²` and the shifted-measurement nuclear-norm
subproblem `τ ‖X‖_* + (1/2) ‖A(X) - b^{(k+1)}‖₂²` under `P^{(k)} = A*(b^{(k+1)} - b)`. -/
theorem isMin_matNuclearBregmanSubproblem_iff_isMin_shiftedObj
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {m : ℕ}
    (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ) (τ : ℝ)
    (b bk1 : Fin m × Ω → ℝ) (Xk X₀ : Matrix I J ℝ) :
    let Pk : Matrix I J ℝ := oneBitMCAdjoint Ω R (bk1 - b)
    let Jτ : Matrix I J ℝ → ℝ := fun X ↦ τ * Matrix.nuclearNorm X
    (∀ X : Matrix I J ℝ,
      matBregmanDist Jτ Pk X₀ Xk +
        (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (oneBitMCOp Ω R X₀ p - b p) ^ 2 ≤
      matBregmanDist Jτ Pk X Xk +
        (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - b p) ^ 2) ↔
    (∀ X : Matrix I J ℝ,
      Jτ X₀ + (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (oneBitMCOp Ω R X₀ p - bk1 p) ^ 2 ≤
      Jτ X + (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - bk1 p) ^ 2) := by
  intro Pk Jτ
  have hconst : ∀ X : Matrix I J ℝ,
      (matBregmanDist Jτ Pk X Xk +
        (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - b p) ^ 2) -
      (Jτ X + (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - bk1 p) ^ 2) =
      -Jτ Xk + Matrix.frobeniusBilin I J Pk Xk +
        (1 / 2 : ℝ) * (∑ p : Fin m × Ω, (b p) ^ 2) -
        (1 / 2 : ℝ) * (∑ p : Fin m × Ω, (bk1 p) ^ 2) := fun X ↦ by
    rw [matBregmanDist_def, (Matrix.frobeniusBilin I J Pk).map_sub]
    have hadj : Matrix.frobeniusBilin I J Pk X =
        ∑ p : Fin m × Ω, (bk1 p - b p) * oneBitMCOp Ω R X p := by
      dsimp only [Pk]
      simpa only [Pi.sub_apply] using frobeniusBilin_oneBitMCAdjoint_left Ω R (bk1 - b) X
    rw [hadj]
    have hsq :
        (∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - b p) ^ 2) -
          (∑ p : Fin m × Ω, (oneBitMCOp Ω R X p - bk1 p) ^ 2) =
          2 * (∑ p : Fin m × Ω, (bk1 p - b p) * oneBitMCOp Ω R X p) +
            (∑ p : Fin m × Ω, (b p) ^ 2) - (∑ p : Fin m × Ω, (bk1 p) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  refine forall_congr' fun X ↦ ?_
  have h₀ := hconst X₀
  have hX := hconst X
  constructor <;> intro h <;> linarith

/-- Adaptive one-bit dither threshold update `t^{(k+1)} = t + (t^{(k)} - B vec(X^{(k)}))⁺`. -/
def adaptiveDitherUpdate {I J : Type*} {m : ℕ} (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (t tk : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    Fin m × Ω → ℝ :=
  t + vecPosPart (tk - oneBitMCOp Ω R Xk)

/-- Definitional expansion of `adaptiveDitherUpdate`. -/
theorem adaptiveDitherUpdate_def {I J : Type*} {m : ℕ} (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (t tk : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    adaptiveDitherUpdate Ω R t tk Xk = t + vecPosPart (tk - oneBitMCOp Ω R Xk) := by rfl

@[simp, grind =]
theorem adaptiveDitherUpdate_apply {I J : Type*} {m : ℕ} (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (t tk : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) (p : Fin m × Ω) :
    adaptiveDitherUpdate Ω R t tk Xk p = t p + posPart (tk p - oneBitMCOp Ω R Xk p) := by
  simp [adaptiveDitherUpdate_def]

/-- The updated adaptive threshold `adaptiveDitherUpdate Ω R t tk Xk` is entrywise at least `t`. -/
theorem le_adaptiveDitherUpdate {I J : Type*} {m : ℕ} (Ω : Finset (I × J))
    (R : Fin m → Matrix I J ℝ) (t tk : Fin m × Ω → ℝ) (Xk : Matrix I J ℝ) :
    t ≤ adaptiveDitherUpdate Ω R t tk Xk := fun p ↦ by
  simp only [adaptiveDitherUpdate_apply, le_add_iff_nonneg_right]
  exact posPart_nonneg _

/-- Adaptive Bregman one-bit matrix completion objective
`τ ‖X‖_* + (1/2) ‖(t^{(k+1)} - B vec(X))⁺‖₂²`. -/
noncomputable def adaptiveDitherObjective {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {m : ℕ} (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (tk1 : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) : ℝ :=
  τ * Matrix.nuclearNorm X +
    (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (vecPosPart (tk1 - oneBitMCOp Ω R X) p) ^ 2

/-- Definitional expansion of `adaptiveDitherObjective`. -/
theorem adaptiveDitherObjective_def {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {m : ℕ} (Ω : Finset (I × J)) (R : Fin m → Matrix I J ℝ)
    (tk1 : Fin m × Ω → ℝ) (τ : ℝ) (X : Matrix I J ℝ) :
    adaptiveDitherObjective Ω R tk1 τ X =
      τ * Matrix.nuclearNorm X +
        (1 / 2 : ℝ) * ∑ p : Fin m × Ω, (vecPosPart (tk1 - oneBitMCOp Ω R X) p) ^ 2 := by rfl

end AdaptiveBregman

end Papers.arxiv_2310_03224
