module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Shuhao Yan, Eilyan Bitar, "A
   Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance",
   arXiv:2304.06783v2, https://arxiv.org/abs/2304.06783v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2304_06783.Example
public import Papers.arxiv_2304_06783.QuadraticDuality
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Semidefinite Programming Reformulation and Numerical Experiments (Sections IV-C and V)

Formalization of Section IV-C (`Reformulation.tex`) and Section V (`Experiments.tex`) of Al Taha,
Yan, and Bitar, *A Distributionally Robust Approach to Regret Optimal Control using the Wasserstein
Distance* (`arXiv:2304.06783`), inside `namespace Papers.«arxiv-2304.06783»`, under standard Lean
axioms:

1. **Block Schur Complement & Matrix Square Root Helpers**: strict positive-definiteness Schur
   complement equivalence `posDef_fromBlocks_iff_sub_mul_inv_mul_posDef` for real symmetric block
   matrices `Matrix.fromBlocks A B Bᵀ D` with `D.PosDef`.
2. **MROC SDP Formulation (`eq:sdp for MROC`, `eq:lmi 1`, `eq:lmi 2`)**: the `2 × 2` strict LMI
   `mrocLMI₁`, the `3 × 3` PSD LMI `mrocLMI₂` using `CFC.sqrt M₀`, Schur-complement equivalences
   `mrocLMI₁_posDef_iff` and `mrocLMI₂_posSemidef_iff`, trace bound and attainment
   (`trace_le_of_mrocLMI₂_posSemidef`, `trace_mrocSDPOptX_eq`), and the SDP program
   `mrocSDPObjective`, `mrocSDPFeasible`, `mrocSDPOptimalValue`.
3. **Theorem 4 (`thm:sdp of MROC`, `sdp_reformulation_mroc`) & Lossless Remark**: strict positivity
   of `λ_max(C_K)` when `K^\star ∉ Kset`, exact equality between `mrocOptimalValue` and
   `mrocSDPOptimalValue` under `0 < r` and `P₀ ≪ volume`, and the lossless remark when
   `K^\star ∈ Kset` (`mrocOptimalValue_eq_zero_of_mem`).
4. **Section V (`Experiments.tex`)**: one-dimensional controlled random walk (`x_{t+1} = x_t +
   u_t + w_t`, `Q = I`, `R = I`), empirical second-moment matrix `eq:M_hat` and equality with
   `secondMomentMatrix` of the empirical measure, DROC quadratic matrix and SDP reformulation
   (`droc_strong_duality_reformulation`), zero-radius collapse (`r = 0`) to ambiguity-free
   stochastic control, and a joint intended-domain witness satisfying every hypothesis of
   `sdp_reformulation_mroc`.

## Main declarations

- `posDef_fromBlocks_iff_sub_mul_inv_mul_posDef`.
- `mrocLMI₁`, `mrocLMI₁_def`, `mrocLMI₂`, `mrocLMI₂_def`, `mrocLMI₁_posDef_iff`,
  `mrocLMI₂_posSemidef_iff`, `trace_le_of_mrocLMI₂_posSemidef`, `mrocSDPObjective`,
  `mrocSDPFeasible`, `mrocSDPOptimalValue`.
- `pos_maxEigenvalue_regretMatrix_of_not_mem`, `sdp_reformulation_mroc`,
  `mrocOptimalValue_eq_zero_of_mem`.
- `randomWalkA`, `randomWalkB`, `randomWalkQ`, `randomWalkR`, `randomWalkStateRollout`,
  `posSemidef_randomWalkQ`, `posDef_randomWalkR`, `empiricalSecondMomentMatrix`,
  `posSemidef_empiricalSecondMomentMatrix`, `secondMomentMatrix_empiricalMeasure`,
  `hasFiniteMoment_multivariateGaussian`, `absolutelyContinuous_multivariateGaussian`,
  `drocCostMatrix`, `drocCostMatrix_eq_regretMatrix_add`, `droc_strong_duality_reformulation`,
  `mrocOptimalValue_zero_radius`, `drocOptimalValue_zero_radius`,
  `drocOptimalValue_zero_radius_eq_optimal_add_mrocOptimalValue`,
  `mroc_sdp_intended_domain_witness`.

## Source correspondence

`Reformulation.tex` (`\label{sec:reformulation}`, Section IV-C):
`\label{thm:sdp of MROC}`, `\label{eq:sdp for MROC}`, `\label{eq:lmi 1}`, `\label{eq:lmi 2}`,
`\label{eq:write inner max as min}`, `\label{eq:nonlinear matrix inequality}`, and the lossless
remark.
`Experiments.tex` (`\label{sec:experiments}`, Section V):
controlled random walk, `\label{eq:M_hat}`, DROC SDP reformulation, and zero-radius collapse.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2304_06783

/-! ### Section 1: Block Schur Complement & Matrix Square Root Helpers -/

section BlockSchurHelpers

/-- Strict positive-definiteness Schur complement equivalence for real block matrices
`fromBlocks A B Bᵀ D` when `D.PosDef`. -/
theorem posDef_fromBlocks_iff_sub_mul_inv_mul_posDef {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have := Fintype.ofFinite m
  let _ : Invertible D := hD.isUnit.invertible
  have hB : Bᵀ = Bᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial B).symm
  have hschur_herm :
      (Matrix.fromBlocks A B Bᵀ D).IsHermitian ↔ (A - B * D⁻¹ * Bᵀ).IsHermitian := by
    simpa only [hB] using Matrix.IsHermitian.fromBlocks₂₂ A B hD.isHermitian
  rw [hB, Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
    ← hB, hschur_herm]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h w hw ↦ ?_⟩
  · have hne : x ⊕ᵥ -((D⁻¹ * Bᵀ) *ᵥ x) ≠ 0 := fun h0 ↦
      hx (funext fun i ↦ by simpa using congrFun h0 (Sum.inl i))
    have hpos := h hne
    rw [Matrix.dotProduct_mulVec, hB,
      Matrix.schur_complement_eq₂₂ A B x (-((D⁻¹ * Bᴴ) *ᵥ x)) hD.isHermitian,
      add_neg_cancel, star_zero, Matrix.zero_vecMul, dotProduct_zero,
      zero_add, ← Matrix.dotProduct_mulVec] at hpos
    exact hpos
  · rw [Matrix.dotProduct_mulVec, ← Sum.elim_comp_inl_inr w, hB,
      Matrix.schur_complement_eq₂₂ A B (w ∘ Sum.inl) (w ∘ Sum.inr) hD.isHermitian]
    by_cases hx : w ∘ Sum.inl = 0
    · have hy : w ∘ Sum.inr ≠ 0 := fun hy0 ↦ hw (by
        ext (i | j)
        · exact congrFun hx i
        · exact congrFun hy0 j)
      have hterm : (D⁻¹ * Bᴴ) *ᵥ (w ∘ Sum.inl) + w ∘ Sum.inr = w ∘ Sum.inr := by
        rw [hx, Matrix.mulVec_zero, zero_add]
      rw [hterm, hx, star_zero, Matrix.zero_vecMul, dotProduct_zero, add_zero,
        ← Matrix.dotProduct_mulVec]
      exact hD.dotProduct_mulVec_pos hy
    · have h1 : 0 ≤ star ((D⁻¹ * Bᴴ) *ᵥ (w ∘ Sum.inl) + w ∘ Sum.inr) ᵥ* D ⬝ᵥ
          ((D⁻¹ * Bᴴ) *ᵥ (w ∘ Sum.inl) + w ∘ Sum.inr) := by
        rw [← Matrix.dotProduct_mulVec]
        exact hD.posSemidef.dotProduct_mulVec_nonneg _
      have h2 : 0 < star (w ∘ Sum.inl) ᵥ* (A - B * D⁻¹ * Bᴴ) ⬝ᵥ (w ∘ Sum.inl) := by
        rw [← Matrix.dotProduct_mulVec]
        exact h hx
      linarith

end BlockSchurHelpers

/-! ### Section 2: MROC SDP Formulation (`eq:sdp for MROC`, `eq:lmi 1`, `eq:lmi 2`) -/

section MROCSDPDefs

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u] [DecidableEq ι_u]

/-- `2 × 2` strict LMI matrix (`eq:lmi 1`) enforcing `γ I ≻ C_K`. -/
@[expose] def mrocLMI₁ [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) :
    Matrix (ι_x ⊕ ι_u) (ι_x ⊕ ι_u) ℝ :=
  Matrix.fromBlocks (γ • 1) (K - optimalNoncausalGain F G Q R)ᵀ
    (K - optimalNoncausalGain F G Q R) (controlHessian F Q R)⁻¹

theorem mrocLMI₁_def [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) :
    mrocLMI₁ F G Q R K γ = Matrix.fromBlocks (γ • 1) (K - optimalNoncausalGain F G Q R)ᵀ
      (K - optimalNoncausalGain F G Q R) (controlHessian F Q R)⁻¹ := rfl

@[simp, grind =]
theorem mrocLMI₁_apply [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) (i j : ι_x ⊕ ι_u) :
    mrocLMI₁ F G Q R K γ i j = Matrix.fromBlocks (γ • 1) (K - optimalNoncausalGain F G Q R)ᵀ
      (K - optimalNoncausalGain F G Q R) (controlHessian F Q R)⁻¹ i j := rfl

/-- `3 × 3` PSD LMI matrix (`eq:lmi 2`) enforcing
`X ⪰ γ M₀^{1/2} (γ I - C_K)⁻¹ (γ M₀^{1/2})ᵀ`. -/
@[expose] def mrocLMI₂ [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) (X : Matrix ι_x ι_x ℝ) :
    Matrix (ι_x ⊕ (ι_x ⊕ ι_u)) (ι_x ⊕ (ι_x ⊕ ι_u)) ℝ :=
  Matrix.fromBlocks X
    (Matrix.fromCols (γ • CFC.sqrt M₀) (0 : Matrix ι_x ι_u ℝ))
    (Matrix.fromRows (γ • CFC.sqrt M₀) (0 : Matrix ι_u ι_x ℝ))
    (mrocLMI₁ F G Q R K γ)

theorem mrocLMI₂_def [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) (X : Matrix ι_x ι_x ℝ) :
    mrocLMI₂ F G Q M₀ R K γ X = Matrix.fromBlocks X
      (Matrix.fromCols (γ • CFC.sqrt M₀) (0 : Matrix ι_x ι_u ℝ))
      (Matrix.fromRows (γ • CFC.sqrt M₀) (0 : Matrix ι_u ι_x ℝ))
      (mrocLMI₁ F G Q R K γ) := rfl

@[simp, grind =]
theorem mrocLMI₂_apply [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) (X : Matrix ι_x ι_x ℝ)
    (i j : ι_x ⊕ (ι_x ⊕ ι_u)) :
    mrocLMI₂ F G Q M₀ R K γ X i j = Matrix.fromBlocks X
      (Matrix.fromCols (γ • CFC.sqrt M₀) (0 : Matrix ι_x ι_u ℝ))
      (Matrix.fromRows (γ • CFC.sqrt M₀) (0 : Matrix ι_u ι_x ℝ))
      (mrocLMI₁ F G Q R K γ) i j := rfl

omit [DecidableEq ι_u] in
/-- SDP objective `γ (r² - tr(M₀)) + tr(X)` of `eq:sdp for MROC`. -/
@[expose] def mrocSDPObjective (r : ℝ) (M₀ : Matrix ι_x ι_x ℝ) (γ : ℝ)
    (X : Matrix ι_x ι_x ℝ) : ℝ :=
  γ * (r ^ 2 - M₀.trace) + X.trace

omit [DecidableEq ι_u] in
theorem mrocSDPObjective_def (r : ℝ) (M₀ : Matrix ι_x ι_x ℝ) (γ : ℝ) (X : Matrix ι_x ι_x ℝ) :
    mrocSDPObjective r M₀ γ X = γ * (r ^ 2 - M₀.trace) + X.trace := rfl

omit [DecidableEq ι_u] in
@[simp, grind =]
theorem mrocSDPObjective_apply (r : ℝ) (M₀ : Matrix ι_x ι_x ℝ) (γ : ℝ) (X : Matrix ι_x ι_x ℝ) :
    mrocSDPObjective r M₀ γ X = γ * (r ^ 2 - M₀.trace) + X.trace := rfl

/-- Feasible set of the MROC SDP (`eq:sdp for MROC`) in variables `(K, γ, X)`. -/
@[expose] def mrocSDPFeasible [DecidableEq ι_x] (Kset : Set (Matrix ι_u ι_x ℝ))
    (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) :
    Set (Matrix ι_u ι_x ℝ × ℝ × Matrix ι_x ι_x ℝ) :=
  {p | p.1 ∈ Kset ∧ 0 ≤ p.2.1 ∧ p.2.2.PosSemidef ∧ (mrocLMI₁ F G Q R p.1 p.2.1).PosDef ∧
    (mrocLMI₂ F G Q M₀ R p.1 p.2.1 p.2.2).PosSemidef}

theorem mrocSDPFeasible_def [DecidableEq ι_x] (Kset : Set (Matrix ι_u ι_x ℝ))
    (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) :
    mrocSDPFeasible Kset F G Q M₀ R =
      {p | p.1 ∈ Kset ∧ 0 ≤ p.2.1 ∧ p.2.2.PosSemidef ∧ (mrocLMI₁ F G Q R p.1 p.2.1).PosDef ∧
        (mrocLMI₂ F G Q M₀ R p.1 p.2.1 p.2.2).PosSemidef} := rfl

@[simp, grind =]
theorem mem_mrocSDPFeasible_iff [DecidableEq ι_x] (Kset : Set (Matrix ι_u ι_x ℝ))
    (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)
    (p : Matrix ι_u ι_x ℝ × ℝ × Matrix ι_x ι_x ℝ) :
    p ∈ mrocSDPFeasible Kset F G Q M₀ R ↔
      p.1 ∈ Kset ∧ 0 ≤ p.2.1 ∧ p.2.2.PosSemidef ∧ (mrocLMI₁ F G Q R p.1 p.2.1).PosDef ∧
        (mrocLMI₂ F G Q M₀ R p.1 p.2.1 p.2.2).PosSemidef := Iff.rfl

/-- Optimal value (in `EReal`) of the MROC SDP `eq:sdp for MROC`. -/
@[expose] def mrocSDPOptimalValue [DecidableEq ι_x] (Kset : Set (Matrix ι_u ι_x ℝ))
    (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) (r : ℝ) : EReal :=
  ⨅ p ∈ mrocSDPFeasible Kset F G Q M₀ R, (mrocSDPObjective r M₀ p.2.1 p.2.2 : EReal)

theorem mrocSDPOptimalValue_def [DecidableEq ι_x] (Kset : Set (Matrix ι_u ι_x ℝ))
    (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) (r : ℝ) :
    mrocSDPOptimalValue Kset F G Q M₀ R r =
      ⨅ p ∈ mrocSDPFeasible Kset F G Q M₀ R, (mrocSDPObjective r M₀ p.2.1 p.2.2 : EReal) := rfl

@[simp, grind =]
theorem mrocSDPOptimalValue_apply [DecidableEq ι_x] (Kset : Set (Matrix ι_u ι_x ℝ))
    (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) (r : ℝ) :
    mrocSDPOptimalValue Kset F G Q M₀ R r =
      ⨅ p ∈ mrocSDPFeasible Kset F G Q M₀ R, (mrocSDPObjective r M₀ p.2.1 p.2.2 : EReal) := rfl

end MROCSDPDefs

section MROCSDPCharacterization

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u] [DecidableEq ι_u]

/-- Schur-complement equivalence for `eq:lmi 1`:
`mrocLMI₁ F G Q R K γ ≻ 0 ↔ γ I - C_K ≻ 0`. -/
theorem mrocLMI₁_posDef_iff [DecidableEq ι_x] {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ}
    {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix ι_u ι_x ℝ)
    (γ : ℝ) :
    (mrocLMI₁ F G Q R K γ).PosDef ↔ (γ • 1 - regretMatrix F G Q R K).PosDef := by
  have hDinv : (controlHessian F Q R)⁻¹.PosDef := posDef_inv_controlHessian hQ hR
  have hDdet : IsUnit (controlHessian F Q R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_controlHessian hQ hR)
  have hsub :
      (γ • (1 : Matrix ι_x ι_x ℝ) -
          (K - optimalNoncausalGain F G Q R)ᵀ * ((controlHessian F Q R)⁻¹)⁻¹ *
            (K - optimalNoncausalGain F G Q R)ᵀᵀ) =
        γ • 1 - regretMatrix F G Q R K := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hDdet, Matrix.transpose_transpose, regretMatrix_def,
      Matrix.mul_assoc]
  have heq : mrocLMI₁ F G Q R K γ =
      Matrix.fromBlocks (γ • 1) (K - optimalNoncausalGain F G Q R)ᵀ
        (K - optimalNoncausalGain F G Q R)ᵀᵀ (controlHessian F Q R)⁻¹ := by
    rw [mrocLMI₁_def, Matrix.transpose_transpose]
  rw [heq, posDef_fromBlocks_iff_sub_mul_inv_mul_posDef _ _ hDinv, hsub]

/-- Schur-complement equivalence for `eq:lmi 2`:
when `γ I - C_K ≻ 0`, `mrocLMI₂ F G Q M₀ R K γ X ⪰ 0` if and only if
`γ M₀^{1/2} * (γ I - C_K)⁻¹ * (γ M₀^{1/2})ᵀ ≤ X`. -/
theorem mrocLMI₂_posSemidef_iff [DecidableEq ι_x] {F : Matrix ι_x ι_u ℝ}
    {G Q M₀ : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {K : Matrix ι_u ι_x ℝ} {γ : ℝ} (hCγ : (γ • 1 - regretMatrix F G Q R K).PosDef)
    (X : Matrix ι_x ι_x ℝ) :
    (mrocLMI₂ F G Q M₀ R K γ X).PosSemidef ↔
      (γ • CFC.sqrt M₀) * (γ • 1 - regretMatrix F G Q R K)⁻¹ * (γ • CFC.sqrt M₀)ᵀ ≤ X := by
  have hsqrt : (CFC.sqrt M₀)ᵀ = CFC.sqrt M₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₀)).isHermitian.eq]
  have hLMI₁ : (mrocLMI₁ F G Q R K γ).PosDef := (mrocLMI₁_posDef_iff hQ hR K γ).mpr hCγ
  have hDinv : (controlHessian F Q R)⁻¹.PosDef := posDef_inv_controlHessian hQ hR
  have hDdet : IsUnit (controlHessian F Q R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_controlHessian hQ hR)
  have hswap_iff :
      (mrocLMI₂ F G Q M₀ R K γ X).PosSemidef ↔
        ((mrocLMI₂ F G Q M₀ R K γ X).submatrix Sum.swap Sum.swap).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv (Equiv.sumComm (ι_x ⊕ ι_u) ι_x)).symm
  have hB :
      (Matrix.fromCols (γ • CFC.sqrt M₀) (0 : Matrix ι_x ι_u ℝ))ᴴ =
        Matrix.fromRows (γ • CFC.sqrt M₀) (0 : Matrix ι_u ι_x ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
      Matrix.transpose_smul, hsqrt, Matrix.transpose_zero]
  have hsub :
      (mrocLMI₂ F G Q M₀ R K γ X).submatrix Sum.swap Sum.swap =
        Matrix.fromBlocks (mrocLMI₁ F G Q R K γ)
          (Matrix.fromRows (γ • CFC.sqrt M₀) (0 : Matrix ι_u ι_x ℝ))
          (Matrix.fromRows (γ • CFC.sqrt M₀) (0 : Matrix ι_u ι_x ℝ))ᴴ X := by
    rw [mrocLMI₂_def, Matrix.fromBlocks_submatrix_sum_swap_sum_swap]
    congr 1
    rw [← hB, Matrix.conjTranspose_conjTranspose]
  have hschur :
      Matrix.quadOverLin (Matrix.fromRows (γ • CFC.sqrt M₀) (0 : Matrix ι_u ι_x ℝ))
          (mrocLMI₁ F G Q R K γ) =
        (γ • CFC.sqrt M₀) * (γ • 1 - regretMatrix F G Q R K)⁻¹ * (γ • CFC.sqrt M₀)ᵀ := by
    let B₁ : Matrix ι_x ι_u ℝ := (K - optimalNoncausalGain F G Q R)ᵀ
    let D₁ : Matrix ι_u ι_u ℝ := (controlHessian F Q R)⁻¹
    let S₁ : Matrix ι_x ι_x ℝ := γ • 1 - B₁ * D₁⁻¹ * B₁ᵀ
    have hS₁_eq : S₁ = γ • 1 - regretMatrix F G Q R K := by
      simp only [S₁, B₁, D₁, Matrix.nonsing_inv_nonsing_inv _ hDdet, Matrix.transpose_transpose,
        regretMatrix_def, Matrix.mul_assoc]
    let _ : Invertible D₁ := hDinv.isUnit.invertible
    have hinv_S₁_aux : γ • 1 - B₁ * ⅟D₁ * B₁ᵀ = S₁ := by simp [S₁, invOf_eq_nonsing_inv]
    have hS₁'_unit : IsUnit (γ • 1 - B₁ * ⅟D₁ * B₁ᵀ) := hinv_S₁_aux ▸ hS₁_eq ▸ hCγ.isUnit
    let _ : Invertible (γ • 1 - B₁ * ⅟D₁ * B₁ᵀ) := hS₁'_unit.invertible
    have hLMI₁_eq : mrocLMI₁ F G Q R K γ = Matrix.fromBlocks (γ • 1) B₁ B₁ᵀ D₁ := by
      simp only [mrocLMI₁_def, B₁, D₁, Matrix.transpose_transpose]
    have hLMI₁_inv : IsUnit (Matrix.fromBlocks (γ • 1) B₁ B₁ᵀ D₁) := hLMI₁_eq ▸ hLMI₁.isUnit
    let _ : Invertible (Matrix.fromBlocks (γ • 1) B₁ B₁ᵀ D₁) := hLMI₁_inv.invertible
    have hinv_blocks :
        (mrocLMI₁ F G Q R K γ)⁻¹ =
          Matrix.fromBlocks S₁⁻¹ (-(S₁⁻¹ * B₁ * D₁⁻¹))
            (-(D₁⁻¹ * B₁ᵀ * S₁⁻¹)) (D₁⁻¹ + D₁⁻¹ * B₁ᵀ * S₁⁻¹ * B₁ * D₁⁻¹) := by
      rw [hLMI₁_eq, ← invOf_eq_nonsing_inv,
        Matrix.invOf_fromBlocks₂₂_eq (γ • 1) B₁ B₁ᵀ D₁]
      simp only [invOf_eq_nonsing_inv]
      rfl
    rw [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial, hinv_blocks,
      Matrix.transpose_fromRows, Matrix.transpose_smul, hsqrt,
      Matrix.transpose_zero, Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul, add_zero,
      Matrix.zero_mul, add_zero, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero, hS₁_eq]
  rw [hswap_iff, hsub, hLMI₁.posSemidef_fromBlocks_iff_quadOverLin_le, hschur]

/-- Optimal `X` matrix attaining the trace minimum subject to `eq:lmi 2`. -/
@[expose] def mrocSDPOptX [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) : Matrix ι_x ι_x ℝ :=
  (γ • CFC.sqrt M₀) * (γ • 1 - regretMatrix F G Q R K)⁻¹ * (γ • CFC.sqrt M₀)ᵀ

theorem mrocSDPOptX_def [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) :
    mrocSDPOptX F G Q M₀ R K γ =
      (γ • CFC.sqrt M₀) * (γ • 1 - regretMatrix F G Q R K)⁻¹ * (γ • CFC.sqrt M₀)ᵀ := rfl

@[simp, grind =]
theorem mrocSDPOptX_apply [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q M₀ : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (γ : ℝ) (i j : ι_x) :
    mrocSDPOptX F G Q M₀ R K γ i j =
      ((γ • CFC.sqrt M₀) * (γ • 1 - regretMatrix F G Q R K)⁻¹ * (γ • CFC.sqrt M₀)ᵀ) i j := rfl

/-- `mrocSDPOptX` is positive semidefinite when `γ I - C_K ≻ 0`. -/
theorem posSemidef_mrocSDPOptX [DecidableEq ι_x] {F : Matrix ι_x ι_u ℝ}
    {G Q M₀ : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ} {K : Matrix ι_u ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - regretMatrix F G Q R K).PosDef) :
    (mrocSDPOptX F G Q M₀ R K γ).PosSemidef := by
  rw [mrocSDPOptX_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hCγ.inv.posSemidef.mul_mul_conjTranspose_same (γ • CFC.sqrt M₀)

/-- Trace of `mrocSDPOptX` equals `γ² tr(M₀ (γ I - C_K)⁻¹)` whenever `M₀ ⪰ 0`. -/
theorem trace_mrocSDPOptX_eq [DecidableEq ι_x] (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    {M₀ : Matrix ι_x ι_x ℝ} (hM₀ : M₀.PosSemidef) (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ)
    (γ : ℝ) :
    (mrocSDPOptX F G Q M₀ R K γ).trace =
      γ ^ 2 * (M₀ * (γ • 1 - regretMatrix F G Q R K)⁻¹).trace := by
  have hsqrt : (CFC.sqrt M₀)ᵀ = CFC.sqrt M₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₀)).isHermitian.eq]
  rw [mrocSDPOptX_def, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, ← sq, hsqrt,
    hM₀.trace_sqrt_mul_mul_sqrt, Matrix.trace_mul_comm]

/-- Lower bound on `tr(X)` for any `X` satisfying `eq:lmi 2`. -/
theorem trace_le_of_mrocLMI₂_posSemidef [DecidableEq ι_x] {F : Matrix ι_x ι_u ℝ}
    {G Q M₀ : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hM₀ : M₀.PosSemidef) {K : Matrix ι_u ι_x ℝ} {γ : ℝ}
    (hCγ : (γ • 1 - regretMatrix F G Q R K).PosDef) {X : Matrix ι_x ι_x ℝ}
    (hLMI₂ : (mrocLMI₂ F G Q M₀ R K γ X).PosSemidef) :
    γ ^ 2 * (M₀ * (γ • 1 - regretMatrix F G Q R K)⁻¹).trace ≤ X.trace := by
  have hle : mrocSDPOptX F G Q M₀ R K γ ≤ X :=
    (mrocLMI₂_posSemidef_iff hQ hR hCγ X).mp hLMI₂
  have htr : 0 ≤ (X - mrocSDPOptX F G Q M₀ R K γ).trace :=
    (Matrix.le_iff.mp hle).trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg, trace_mrocSDPOptX_eq F G Q hM₀ R K γ] at htr
  exact htr

end MROCSDPCharacterization

/-! ### Section 3: Theorem 5 (`thm:sdp of MROC`) & Lossless Remark -/

section MROCSDPTheorem

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u] [DecidableEq ι_u]

/-- If `K^\star ∉ Kset`, then for every `K ∈ Kset` the regret matrix `C_K` has strictly positive
maximum eigenvalue (`λ_max(C_K) > 0`). -/
theorem pos_maxEigenvalue_regretMatrix_of_not_mem [Nonempty ι_x] [DecidableEq ι_x]
    {Kset : Set (Matrix ι_u ι_x ℝ)} {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ}
    {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hKstar : optimalNoncausalGain F G Q R ∉ Kset) {K : Matrix ι_u ι_x ℝ} (hK : K ∈ Kset) :
    0 < (isHermitian_regretMatrix (F := F) (G := G) hQ hR K).maxEigenvalue := by
  have hC : (regretMatrix F G Q R K).PosSemidef := posSemidef_regretMatrix hQ hR K
  have hHerm := isHermitian_regretMatrix (F := F) (G := G) hQ hR K
  have hnn : 0 ≤ hHerm.maxEigenvalue :=
    (hC.eigenvalues_nonneg (Classical.arbitrary ι_x)).trans
      (hHerm.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι_x))
  refine lt_of_le_of_ne hnn fun hzero ↦ hKstar ?_
  have hle_zero : ∀ w : ι_x → ℝ, w ⬝ᵥ (regretMatrix F G Q R K *ᵥ w) ≤ 0 := fun w ↦ by
    have hle := hHerm.dotProduct_le_maxEigenvalue_mul w
    have hmul : hHerm.maxEigenvalue * (w ⬝ᵥ w) ≤ 0 := by rw [← hzero, zero_mul]
    exact hle.trans hmul
  have hzero_mat : regretMatrix F G Q R K = 0 := by
    ext i j
    have heq (x : ι_x → ℝ) : x ⬝ᵥ (regretMatrix F G Q R K *ᵥ x) = 0 :=
      le_antisymm (hle_zero x) (by simpa using hC.dotProduct_mulVec_nonneg x)
    have hdiag (x : ι_x → ℝ) : regretMatrix F G Q R K *ᵥ x = 0 :=
      hC.dotProduct_mulVec_zero_iff.mp (by simpa using heq x)
    have hj := congrFun (hdiag (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using hj
  have hdiff : K - optimalNoncausalGain F G Q R = 0 := by
    ext i j
    have hcol : (K - optimalNoncausalGain F G Q R) *ᵥ Pi.single j 1 = 0 := by
      have hquad : ((K - optimalNoncausalGain F G Q R) *ᵥ Pi.single j 1) ⬝ᵥ
          (controlHessian F Q R *ᵥ ((K - optimalNoncausalGain F G Q R) *ᵥ Pi.single j 1)) = 0 := by
        have hdot : Pi.single j (1 : ℝ) ⬝ᵥ (regretMatrix F G Q R K *ᵥ Pi.single j 1) = 0 := by
          rw [hzero_mat, Matrix.zero_mulVec, dotProduct_zero]
        rwa [regretMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
      have hmul0 := (posDef_controlHessian hQ hR).posSemidef.dotProduct_mulVec_zero_iff.mp
        (by simpa only [star_trivial] using hquad)
      exact (posDef_controlHessian hQ hR).mulVec_injective
        (hmul0.trans (Matrix.mulVec_zero _).symm)
    simpa [Matrix.mulVec_single] using congrFun hcol i
  rwa [← sub_eq_zero.mp hdiff]

private lemma iSup_coe_eq_coe_sSup {α : Type*} {s : Set α} {f : α → ℝ}
    (hne : (f '' s).Nonempty) (hbdd : BddAbove (f '' s)) :
    (⨆ a ∈ s, (f a : EReal)) = ((sSup (f '' s) : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨a, ha, rfl⟩)) ?_
  obtain ⟨ub, hub⟩ := hbdd
  have htop : (⨆ a ∈ s, (f a : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top ub)
      (iSup₂_le fun a ha ↦ EReal.coe_le_coe_iff.mpr (hub ⟨a, ha, rfl⟩))
  have ⟨_, a₀, ha₀, _⟩ := hne
  have hbot : (⨆ a ∈ s, (f a : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (f a₀))
      (le_iSup₂ (f := fun a (_ : a ∈ s) ↦ (f a : EReal)) a₀ ha₀)
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  refine csSup_le hne ?_
  rintro _ ⟨a, ha, rfl⟩
  have hle : (f a : EReal) ≤ ⨆ a ∈ s, (f a : EReal) :=
    le_iSup₂ (f := fun a (_ : a ∈ s) ↦ (f a : EReal)) a ha
  exact EReal.coe_le_coe_iff.mp (hle.trans_eq (EReal.coe_toReal htop hbot).symm)

private lemma coe_sInf_eq_iInf_coe {α : Type*} {s : Set α} {f : α → ℝ}
    (hne : (f '' s).Nonempty) (hbdd : BddBelow (f '' s)) :
    ((sInf (f '' s) : ℝ) : EReal) = ⨅ a ∈ s, (f a : EReal) := by
  refine le_antisymm (le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨a, ha, rfl⟩)) ?_
  obtain ⟨lb, hlb⟩ := hbdd
  have hbot : (⨅ a ∈ s, (f a : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot lb)
      (le_iInf₂ fun a ha ↦ EReal.coe_le_coe_iff.mpr (hlb ⟨a, ha, rfl⟩))
  have ⟨_, a₀, ha₀, _⟩ := hne
  have htop : (⨅ a ∈ s, (f a : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (f a₀))
      (iInf₂_le (f := fun a (_ : a ∈ s) ↦ (f a : EReal)) a₀ ha₀)
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  refine le_csInf hne ?_
  rintro _ ⟨a, ha, rfl⟩
  have hle : (⨅ a ∈ s, (f a : EReal)) ≤ (f a : EReal) :=
    iInf₂_le (f := fun a (_ : a ∈ s) ↦ (f a : EReal)) a ha
  exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal htop hbot).trans_le hle)

private lemma worstCaseExpectedRegret_eq_iInf_quadDual [Nonempty ι_x] [DecidableEq ι_x]
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume) {r : ℝ} (hr : 0 < r)
    {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {K : Matrix ι_u ι_x ℝ}
    (hC_max : (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_regretMatrix (F := F) (G := G) hQ hR K)).maxEigenvalue ≠ 0) :
    worstCaseExpectedRegret (Optimization.wassersteinMomentBall 2 P₀ r) F G Q R K =
      ⨅ γ ∈ {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - regretMatrix F G Q R K).PosDef},
        (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id)
          (regretMatrix F G Q R K) γ : EReal) := by
  have hC_symm : (regretMatrix F G Q R K).IsSymm := isSymm_regretMatrix hQ hR K
  have hstrong := strong_duality_quadratic hP₀ hAC hr hC_symm hC_max
  have heq :
      worstCaseExpectedRegret (Optimization.wassersteinMomentBall 2 P₀ r) F G Q R K =
        ((sSup ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x,
            w.ofLp ⬝ᵥ (regretMatrix F G Q R K *ᵥ w.ofLp) ∂P) ''
          Optimization.wassersteinMomentBall 2 P₀ r) : ℝ) : EReal) := by
    have hpt (P : Measure (EuclideanSpace ℝ ι_x)) :
        (expectedRegret F G Q R K P : EReal) =
          ((∫ w : EuclideanSpace ℝ ι_x,
              w.ofLp ⬝ᵥ (regretMatrix F G Q R K *ᵥ w.ofLp) ∂P : ℝ) : EReal) :=
      congrArg (fun x : ℝ ↦ (x : EReal)) (integral_controllerRegret_eq_quadForm hQ hR K P)
    rw [worstCaseExpectedRegret_def, iSup_congr fun P ↦ iSup_congr fun _ ↦ hpt P]
    exact iSup_coe_eq_coe_sSup hstrong.1 hstrong.2.1
  have heq_dual :
      ((sInf (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id)
          (regretMatrix F G Q R K) ''
          {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - regretMatrix F G Q R K).PosDef}) : ℝ) : EReal) =
        ⨅ γ ∈ {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - regretMatrix F G Q R K).PosDef},
          (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id)
            (regretMatrix F G Q R K) γ : EReal) :=
    coe_sInf_eq_iInf_coe hstrong.2.2.1 hstrong.2.2.2.1
  rw [heq, hstrong.2.2.2.2, heq_dual]

/-- **Theorem 4 (`thm:sdp of MROC`)**: under `0 < r`, `K^\star ∉ Kset`, `P₀ ≪ volume`, and
`TauCeti.HasFiniteMoment 2 P₀`, the MROC optimal value over the type-2 Wasserstein ball equals the
optimal value of the SDP `eq:sdp for MROC`. -/
theorem sdp_reformulation_mroc [Nonempty ι_x] [DecidableEq ι_x]
    {Kset : Set (Matrix ι_u ι_x ℝ)} {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume) {r : ℝ} (hr : 0 < r)
    {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hKstar : optimalNoncausalGain F G Q R ∉ Kset) :
    mrocOptimalValue Kset (Optimization.wassersteinMomentBall 2 P₀ r) F G Q R =
      mrocSDPOptimalValue Kset F G Q (ProbabilityTheory.secondMomentMatrix P₀ id) R r := by
  set M₀ := ProbabilityTheory.secondMomentMatrix P₀ id
  have hM₀ : M₀.PosSemidef := ProbabilityTheory.posSemidef_secondMomentMatrix hP₀.memLp_id
  rw [mrocOptimalValue_def, mrocSDPOptimalValue_def]
  refine le_antisymm (le_iInf₂ fun p hp ↦ ?_) (le_iInf₂ fun K hK ↦ ?_)
  · rcases p with ⟨K, γ, X⟩
    rcases (mem_mrocSDPFeasible_iff Kset F G Q M₀ R _).mp hp with
      ⟨hK, hγ, _, hLMI₁, hLMI₂⟩
    have hCγ : (γ • 1 - regretMatrix F G Q R K).PosDef := (mrocLMI₁_posDef_iff hQ hR K γ).mp hLMI₁
    have hC_max : (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_regretMatrix (F := F) (G := G) hQ hR K)).maxEigenvalue ≠ 0 := by
      have hpos := pos_maxEigenvalue_regretMatrix_of_not_mem hQ hR hKstar hK
      convert hpos.ne'
    have hwc := worstCaseExpectedRegret_eq_iInf_quadDual hP₀ hAC hr hQ hR hC_max
    have hdual_le :
        (quadDualObjective r M₀ (regretMatrix F G Q R K) γ : EReal) ≤
          (mrocSDPObjective r M₀ γ X : EReal) := by
      rw [EReal.coe_le_coe_iff, quadDualObjective_def, mrocSDPObjective_def]
      linarith [trace_le_of_mrocLMI₂_posSemidef hQ hR hM₀ hCγ hLMI₂]
    refine (iInf₂_le K hK).trans ?_
    rw [hwc]
    exact (iInf₂_le γ ⟨hγ, hCγ⟩).trans hdual_le
  · have hC_max : (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_regretMatrix (F := F) (G := G) hQ hR K)).maxEigenvalue ≠ 0 := by
      have hpos := pos_maxEigenvalue_regretMatrix_of_not_mem hQ hR hKstar hK
      convert hpos.ne'
    rw [worstCaseExpectedRegret_eq_iInf_quadDual hP₀ hAC hr hQ hR hC_max]
    refine le_iInf₂ fun γ ⟨hγ, hCγ⟩ ↦ ?_
    let X := mrocSDPOptX F G Q M₀ R K γ
    have hX_psd : X.PosSemidef := posSemidef_mrocSDPOptX hCγ
    have hLMI₁ : (mrocLMI₁ F G Q R K γ).PosDef := (mrocLMI₁_posDef_iff hQ hR K γ).mpr hCγ
    have hLMI₂ : (mrocLMI₂ F G Q M₀ R K γ X).PosSemidef :=
      (mrocLMI₂_posSemidef_iff hQ hR hCγ X).mpr le_rfl
    have hp_feas : (K, γ, X) ∈ mrocSDPFeasible Kset F G Q M₀ R := ⟨hK, hγ, hX_psd, hLMI₁, hLMI₂⟩
    refine (iInf₂_le (K, γ, X) hp_feas).trans_eq ?_
    rw [EReal.coe_eq_coe_iff, mrocSDPObjective_def, quadDualObjective_def,
      trace_mrocSDPOptX_eq F G Q hM₀ R K γ]

/-- **Lossless Remark** (`Reformulation.tex:248`): if `K^\star ∈ Kset` and `Pset` is nonempty,
then `K^\star` achieves zero worst-case expected regret and `mrocOptimalValue = 0`. -/
theorem mrocOptimalValue_eq_zero_of_mem {Kset : Set (Matrix ι_u ι_x ℝ)}
    {Pset : Set (Measure (EuclideanSpace ℝ ι_x))} (hPset : Pset.Nonempty)
    {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hKstar : optimalNoncausalGain F G Q R ∈ Kset) :
    worstCaseExpectedRegret Pset F G Q R (optimalNoncausalGain F G Q R) = 0 ∧
      mrocOptimalValue Kset Pset F G Q R = 0 := by
  have hwc : worstCaseExpectedRegret Pset F G Q R (optimalNoncausalGain F G Q R) = 0 := by
    rw [worstCaseExpectedRegret_def]
    simp_rw [expectedRegret_optimalNoncausalGain, EReal.coe_zero]
    rcases hPset with ⟨P, hP⟩
    exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl)
      (le_iSup₂ (f := fun _ (_ : _ ∈ Pset) ↦ (0 : EReal)) P hP)
  have hmroc : mrocOptimalValue Kset Pset F G Q R = 0 := by
    rw [mrocOptimalValue_def]
    refine le_antisymm ((iInf₂_le _ hKstar).trans_eq hwc) (le_iInf₂ fun K _ ↦ ?_)
    rcases hPset with ⟨P, hP⟩
    have hnn : (0 : EReal) ≤ (expectedRegret F G Q R K P : EReal) := by
      rw [EReal.coe_nonneg, integral_controllerRegret_eq_quadForm hQ hR K P]
      exact integral_nonneg fun w ↦ by
        simpa using (posSemidef_regretMatrix hQ hR K).dotProduct_mulVec_nonneg w.ofLp
    exact hnn.trans (le_iSup₂ (f := fun P (_ : P ∈ Pset) ↦
      (expectedRegret F G Q R K P : EReal)) P hP)
  exact ⟨hwc, hmroc⟩

end MROCSDPTheorem

/-! ### Section 4: Section V (`Experiments.tex`) — Random Walk, Empirical Moment, DROC SDP,
Zero-Radius Collapse, and Joint Intended-Domain Witness -/

section Experiments

/-- State matrix `A_t = [1]` (`n = 1`) for the controlled random walk in Section V. -/
@[expose] def randomWalkA (T : ℕ) : Fin T → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

theorem randomWalkA_def (T : ℕ) :
    randomWalkA T = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

@[simp, grind =]
theorem randomWalkA_apply (T : ℕ) (t : Fin T) :
    randomWalkA T t = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Input matrix `B_t = [1]` (`n = 1, m = 1`) for the controlled random walk in Section V. -/
@[expose] def randomWalkB (T : ℕ) : Fin T → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

theorem randomWalkB_def (T : ℕ) :
    randomWalkB T = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

@[simp, grind =]
theorem randomWalkB_apply (T : ℕ) (t : Fin T) :
    randomWalkB T t = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- State cost matrix `Q = I` on `StateTrajIdx T 1` (`Experiments.tex:8`). -/
@[expose] def randomWalkQ (T : ℕ) : Matrix (StateTrajIdx T 1) (StateTrajIdx T 1) ℝ := 1

theorem randomWalkQ_def (T : ℕ) :
    randomWalkQ T = (1 : Matrix (StateTrajIdx T 1) (StateTrajIdx T 1) ℝ) := rfl

@[simp, grind =]
theorem randomWalkQ_apply (T : ℕ) (i j : StateTrajIdx T 1) :
    randomWalkQ T i j = (1 : Matrix (StateTrajIdx T 1) (StateTrajIdx T 1) ℝ) i j := rfl

/-- Input cost matrix `R = I` on `InputTrajIdx T 1` (`Experiments.tex:8`). -/
@[expose] def randomWalkR (T : ℕ) : Matrix (InputTrajIdx T 1) (InputTrajIdx T 1) ℝ := 1

theorem randomWalkR_def (T : ℕ) :
    randomWalkR T = (1 : Matrix (InputTrajIdx T 1) (InputTrajIdx T 1) ℝ) := rfl

@[simp, grind =]
theorem randomWalkR_apply (T : ℕ) (i j : InputTrajIdx T 1) :
    randomWalkR T i j = (1 : Matrix (InputTrajIdx T 1) (InputTrajIdx T 1) ℝ) i j := rfl

/-- State rollout of the controlled random walk `x_{t+1} = x_t + u_t + w_t`. -/
@[expose] def randomWalkStateRollout (T : ℕ) (x₀ : Fin 1 → ℝ) (u w : Fin T → Fin 1 → ℝ) :
    Fin (T + 1) → Fin 1 → ℝ :=
  ltvStateRollout (randomWalkA T) (randomWalkB T) x₀ u w

theorem randomWalkStateRollout_def (T : ℕ) (x₀ : Fin 1 → ℝ) (u w : Fin T → Fin 1 → ℝ) :
    randomWalkStateRollout T x₀ u w =
      ltvStateRollout (randomWalkA T) (randomWalkB T) x₀ u w := rfl

@[simp, grind =]
theorem randomWalkStateRollout_zero (T : ℕ) (x₀ : Fin 1 → ℝ) (u w : Fin T → Fin 1 → ℝ) :
    randomWalkStateRollout T x₀ u w 0 = x₀ := by
  rw [randomWalkStateRollout_def, ltvStateRollout_zero]

@[simp, grind =]
theorem randomWalkStateRollout_succ (T : ℕ) (x₀ : Fin 1 → ℝ) (u w : Fin T → Fin 1 → ℝ)
    (t : Fin T) :
    randomWalkStateRollout T x₀ u w t.succ 0 =
      randomWalkStateRollout T x₀ u w t.castSucc 0 + u t 0 + w t 0 := by
  rw [randomWalkStateRollout_def, ltvStateRollout_succ]
  simp [randomWalkA_apply, randomWalkB_apply, Matrix.one_mulVec]

/-- `randomWalkQ T` is positive semidefinite. -/
theorem posSemidef_randomWalkQ (T : ℕ) : (randomWalkQ T).PosSemidef := by
  rw [randomWalkQ_def]; exact Matrix.PosSemidef.one

/-- `randomWalkR T` is positive definite. -/
theorem posDef_randomWalkR (T : ℕ) : (randomWalkR T).PosDef := by
  rw [randomWalkR_def]; exact Matrix.PosDef.one

/-- Empirical second-moment matrix `M₀ = (1 / N) ∑_{i=1}^N w^{(i)} {w^{(i)}}ᵀ` (`eq:M_hat`). -/
@[expose] def empiricalSecondMomentMatrix {ι_x : Type*} {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ ι_x) : Matrix ι_x ι_x ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (w i).ofLp (w i).ofLp

theorem empiricalSecondMomentMatrix_def {ι_x : Type*} {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ ι_x) :
    empiricalSecondMomentMatrix w =
      (N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (w i).ofLp (w i).ofLp := rfl

@[simp, grind =]
theorem empiricalSecondMomentMatrix_apply {ι_x : Type*} {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ ι_x) (j k : ι_x) :
    empiricalSecondMomentMatrix w j k = (N : ℝ)⁻¹ * ∑ i : Fin N, w i j * w i k := by
  simp [empiricalSecondMomentMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical second-moment matrix (`eq:M_hat`) is positive semidefinite. -/
theorem posSemidef_empiricalSecondMomentMatrix {ι_x : Type*} [Finite ι_x] {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ ι_x) : (empiricalSecondMomentMatrix w).PosSemidef := by
  rw [empiricalSecondMomentMatrix_def]
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul (by positivity)
  simpa using Matrix.posSemidef_vecMulVec_self_star (w i).ofLp

/-- Empirical probability measure `(1 / N) ∑_{i=1}^N δ_{w^{(i)}}`. -/
@[expose] def empiricalMeasure {ι_x : Type*} {N : ℕ} (w : Fin N → EuclideanSpace ℝ ι_x) :
    Measure (EuclideanSpace ℝ ι_x) :=
  (ENNReal.ofReal (N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (w i)

theorem empiricalMeasure_def {ι_x : Type*} {N : ℕ} (w : Fin N → EuclideanSpace ℝ ι_x) :
    empiricalMeasure w = (ENNReal.ofReal (N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (w i) := rfl

@[simp, grind =]
theorem empiricalMeasure_apply {ι_x : Type*} {N : ℕ} (w : Fin N → EuclideanSpace ℝ ι_x)
    (s : Set (EuclideanSpace ℝ ι_x)) :
    empiricalMeasure w s =
      ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ i : Fin N, Measure.dirac (w i)) s := rfl

/-- When `0 < N`, `empiricalMeasure w` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {ι_x : Type*} {N : ℕ} (hN : 0 < N)
    (w : Fin N → EuclideanSpace ℝ ι_x) : IsProbabilityMeasure (empiricalMeasure w) := by
  refine ⟨?_⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalMeasure_def, smul_apply, sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hN_ne,
    ENNReal.ofReal_one]

/-- `empiricalMeasure w` has finite second moment. -/
theorem hasFiniteMoment_empiricalMeasure {ι_x : Type*} [Fintype ι_x] {N : ℕ}
    (w : Fin N → EuclideanSpace ℝ ι_x) :
    TauCeti.HasFiniteMoment 2 (empiricalMeasure w) := by
  rw [empiricalMeasure_def]
  refine TauCeti.HasFiniteMoment.smul_measure ?_ ENNReal.ofReal_ne_top
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ ι_x)
    (s := Finset.univ.image w) ?_
  rw [ae_iff, sum_apply]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const]
  intro i
  rw [Measure.dirac_apply', Set.indicator_of_notMem]
  · intro hnot
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · exact (Finset.univ.image w).measurableSet.compl

/-- `ProbabilityTheory.secondMomentMatrix (empiricalMeasure w) id` equals
`empiricalSecondMomentMatrix w` (`eq:M_hat`) whenever `0 < N`. -/
theorem secondMomentMatrix_empiricalMeasure {ι_x : Type*} {N : ℕ} (hN : 0 < N)
    (w : Fin N → EuclideanSpace ℝ ι_x) :
    ProbabilityTheory.secondMomentMatrix (empiricalMeasure w) id =
      empiricalSecondMomentMatrix w := by
  ext j k
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι_x ↦ x j * x k) := by
    exact (measurable_pi_apply j |>.comp (WithLp.measurable_ofLp 2 _)).mul
      (measurable_pi_apply k |>.comp (WithLp.measurable_ofLp 2 _))
  have hint (i : Fin N) :
      Integrable (fun x : EuclideanSpace ℝ ι_x ↦ x j * x k) (Measure.dirac (w i)) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_dirac' _ hmeas.eNorm]
    exact eNorm_lt_top
  rw [ProbabilityTheory.secondMomentMatrix_apply, empiricalMeasure_def, integral_smul_measure]
  change (ENNReal.ofReal (N : ℝ)⁻¹).toReal •
      ∫ x : EuclideanSpace ℝ ι_x, x j * x k ∂∑ i, Measure.dirac (w i) =
    empiricalSecondMomentMatrix w j k
  rw [integral_finsetSum_measure fun i _ ↦ hint i]
  have hdir (i : Fin N) :
      ∫ x : EuclideanSpace ℝ ι_x, x j * x k ∂Measure.dirac (w i) = w i j * w i k :=
    integral_dirac' _ (w i) hmeas.stronglyMeasurable
  simp_rw [hdir]
  simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹), smul_eq_mul,
    empiricalSecondMomentMatrix_apply]

/-- Every multivariate Gaussian distribution `ProbabilityTheory.multivariateGaussian μ S` on
`EuclideanSpace ℝ ι_x` has finite second moment (`Experiments.tex:9, 28`). -/
theorem hasFiniteMoment_multivariateGaussian {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]
    (μ : EuclideanSpace ℝ ι_x) (S : Matrix ι_x ι_x ℝ) :
    TauCeti.HasFiniteMoment 2 (ProbabilityTheory.multivariateGaussian μ S) := by
  have : ProbabilityTheory.IsGaussian (ProbabilityTheory.multivariateGaussian μ S) :=
    ProbabilityTheory.isGaussian_multivariateGaussian
  refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
  have hid : MemLp id 2 (ProbabilityTheory.multivariateGaussian μ S) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  exact (memLp_congr_eNorm hid.aestronglyMeasurable
    (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
    (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).mp hid

/-- When `S.PosDef`, `ProbabilityTheory.multivariateGaussian μ S` is absolutely continuous with
respect to Lebesgue measure `volume` (`Experiments.tex:9, 28`). -/
theorem absolutelyContinuous_multivariateGaussian {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]
    (μ : EuclideanSpace ℝ ι_x) {S : Matrix ι_x ι_x ℝ} (hS : S.PosDef) :
    ProbabilityTheory.multivariateGaussian μ S ≪ volume := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _

section DROCSDP

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u]

/-- DROC quadratic cost matrix `C_K^{DRO} := (F K + G)ᵀ Q (F K + G) + Kᵀ R K`. -/
@[expose] def drocCostMatrix (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)
    (K : Matrix ι_u ι_x ℝ) : Matrix ι_x ι_x ℝ :=
  (F * K + G)ᵀ * Q * (F * K + G) + Kᵀ * R * K

theorem drocCostMatrix_def (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) :
    drocCostMatrix F G Q R K = (F * K + G)ᵀ * Q * (F * K + G) + Kᵀ * R * K := rfl

@[simp, grind =]
theorem drocCostMatrix_apply (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) (K : Matrix ι_u ι_x ℝ) (i j : ι_x) :
    drocCostMatrix F G Q R K i j =
      ((F * K + G)ᵀ * Q * (F * K + G) + Kᵀ * R * K) i j := rfl

/-- Under `Q ⪰ 0` and `R ≻ 0`, `C_K^{DRO}` is positive semidefinite and symmetric. -/
theorem posSemidef_drocCostMatrix {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ}
    {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix ι_u ι_x ℝ) :
    (drocCostMatrix F G Q R K).PosSemidef := by
  rw [drocCostMatrix_def]
  exact (hQ.conjTranspose_mul_mul_same (F * K + G)).add
    (hR.posSemidef.conjTranspose_mul_mul_same K)

theorem isSymm_drocCostMatrix {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ}
    {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix ι_u ι_x ℝ) :
    (drocCostMatrix F G Q R K).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_drocCostMatrix hQ hR K).isHermitian

/-- Decomposition `C_K^{DRO} = C_K + Gᵀ (Q - Q F D⁻¹ Fᵀ Q) G` (`Experiments.tex:31`). -/
theorem drocCostMatrix_eq_regretMatrix_add [DecidableEq ι_u] {F : Matrix ι_x ι_u ℝ}
    {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix ι_u ι_x ℝ) :
    drocCostMatrix F G Q R K =
      regretMatrix F G Q R K +
        Gᵀ * (Q - Q * F * (controlHessian F Q R)⁻¹ * Fᵀ * Q) * G := by
  classical
  let M : Matrix ι_x ι_x ℝ := regretMatrix F G Q R K +
    Gᵀ * (Q - Q * F * (controlHessian F Q R)⁻¹ * Fᵀ * Q) * G
  change drocCostMatrix F G Q R K = M
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hC_symm : (drocCostMatrix F G Q R K).IsSymm := isSymm_drocCostMatrix hQ hR K
  have hM_symm : M.IsSymm := by
    have h1 := (isHermitian_regretMatrix (F := F) (G := G) hQ hR K).isSymm
    have h2 : (Gᵀ * (Q - Q * F * (controlHessian F Q R)⁻¹ * Fᵀ * Q) * G).IsSymm := by
      have hDinv_symm : ((controlHessian F Q R)⁻¹).IsHermitian :=
        (posDef_inv_controlHessian hQ hR).isHermitian
      ext i j
      simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_transpose,
        hQ_symm.eq, hDinv_symm.isSymm.eq, Matrix.mul_assoc]
    exact h1.add h2
  have hquad (w : ι_x → ℝ) :
      w ⬝ᵥ (drocCostMatrix F G Q R K *ᵥ w) = w ⬝ᵥ (M *ᵥ w) := by
    have h1 := quadControlCost_feedback_eq_dotProduct F G Q R K w
    have h2 := quadControlCost_eq_add_optimal (F := F) (G := G) hQ hR (K *ᵥ w) w
    have h3 := controllerRegret_eq_dotProduct_regretMatrix (F := F) (G := G) hQ hR K w
    have h4 := quadControlCost_optimalNoncausalControl (F := F) (G := G) hQ hR w
    have hreg : (K *ᵥ w - optimalNoncausalControl F G Q R w) ⬝ᵥ
          (controlHessian F Q R *ᵥ (K *ᵥ w - optimalNoncausalControl F G Q R w)) =
        w ⬝ᵥ (regretMatrix F G Q R K *ᵥ w) := by
      rw [← h3, controllerRegret_def, h2, add_sub_cancel_right]
    rw [← drocCostMatrix_def] at h1
    rw [← h1, h2, h4, hreg, show M = regretMatrix F G Q R K +
      Gᵀ * (Q - Q * F * (controlHessian F Q R)⁻¹ * Fᵀ * Q) * G from rfl,
      Matrix.add_mulVec, dotProduct_add]
  have hdiff_zero (w : ι_x → ℝ) :
      w ⬝ᵥ ((drocCostMatrix F G Q R K - M) *ᵥ w) = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad w, sub_self]
  have hdiff_symm : (drocCostMatrix F G Q R K - M).IsSymm := hC_symm.sub hM_symm
  have hunit (v w : ι_x) :
      Pi.single v (1 : ℝ) ⬝ᵥ ((drocCostMatrix F G Q R K - M) *ᵥ Pi.single w 1) =
        (drocCostMatrix F G Q R K - M) v w := by
    rw [single_dotProduct, one_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply]
  have hdiag (v : ι_x) : (drocCostMatrix F G Q R K - M) v v = 0 := by
    rw [← hunit v v, hdiff_zero]
  ext i j
  have hij := hdiff_zero (Pi.single i 1 + Pi.single j 1)
  have hsymm_ji : (drocCostMatrix F G Q R K - M) j i = (drocCostMatrix F G Q R K - M) i j := by
    simpa using congrFun (congrFun hdiff_symm.eq i) j
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hunit i i, hunit i j,
    hunit j i, hunit j j, hdiag i, hdiag j, hsymm_ji] at hij
  have : (drocCostMatrix F G Q R K - M) i j = 0 := by linarith
  exact sub_eq_zero.mp (by simpa [Matrix.sub_apply] using this)

/-- **DROC SDP / Strong Duality Reformulation** (`Experiments.tex:31`): for `0 < r`,
`P₀ ≪ volume` with finite second moment, and controllers with `λ_max(C_K^{DRO}) ≠ 0`,
DROC equals
`⨅ K ∈ Kset, ⨅ γ ∈ {0 ≤ γ ∧ γ I - C_K^{DRO} ≻ 0}, quadDualObjective r M₀ C_K^{DRO} γ`. -/
theorem droc_strong_duality_reformulation [Nonempty ι_x] [DecidableEq ι_x]
    {Kset : Set (Matrix ι_u ι_x ℝ)} {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (hAC : P₀ ≪ volume) {r : ℝ} (hr : 0 < r)
    {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hmax : ∀ K ∈ Kset, (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_drocCostMatrix (F := F) (G := G) hQ hR K)).maxEigenvalue ≠ 0) :
    drocOptimalValue Kset (Optimization.wassersteinMomentBall 2 P₀ r) F G Q R =
      ⨅ K ∈ Kset, ⨅ γ ∈ {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - drocCostMatrix F G Q R K).PosDef},
        (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id)
          (drocCostMatrix F G Q R K) γ : EReal) := by
  rw [drocOptimalValue_def]
  refine iInf_congr fun K ↦ iInf_congr fun hK ↦ ?_
  have hC_symm : (drocCostMatrix F G Q R K).IsSymm := isSymm_drocCostMatrix hQ hR K
  have hstrong := strong_duality_quadratic hP₀ hAC hr hC_symm (hmax K hK)
  have hwc :
      (⨆ P ∈ Optimization.wassersteinMomentBall 2 P₀ r, (expectedCost F G Q R K P : EReal)) =
        ((sSup ((fun P ↦ ∫ w : EuclideanSpace ℝ ι_x,
            w.ofLp ⬝ᵥ (drocCostMatrix F G Q R K *ᵥ w.ofLp) ∂P) ''
          Optimization.wassersteinMomentBall 2 P₀ r) : ℝ) : EReal) := by
    have hpt (P : Measure (EuclideanSpace ℝ ι_x)) :
        (expectedCost F G Q R K P : EReal) =
          ((∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (drocCostMatrix F G Q R K *ᵥ w.ofLp) ∂P : ℝ) :
            EReal) := by
      refine congrArg (fun x : ℝ ↦ (x : EReal)) ?_
      rw [expectedCost_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
        simpa [drocCostMatrix_def] using quadControlCost_feedback_eq_dotProduct F G Q R K w.ofLp)
    rw [iSup_congr fun P ↦ iSup_congr fun _ ↦ hpt P]
    exact iSup_coe_eq_coe_sSup hstrong.1 hstrong.2.1
  have heq_dual :
      ((sInf (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id)
          (drocCostMatrix F G Q R K) ''
          {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - drocCostMatrix F G Q R K).PosDef}) : ℝ) : EReal) =
        ⨅ γ ∈ {γ : ℝ | 0 ≤ γ ∧ (γ • 1 - drocCostMatrix F G Q R K).PosDef},
          (quadDualObjective r (ProbabilityTheory.secondMomentMatrix P₀ id)
            (drocCostMatrix F G Q R K) γ : EReal) :=
    coe_sInf_eq_iInf_coe hstrong.2.2.1 hstrong.2.2.2.1
  rw [hwc, hstrong.2.2.2.2, heq_dual]

end DROCSDP

section ZeroRadiusCollapse

variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u]

/-- **Zero-radius collapse for MROC** (`Experiments.tex:35`): at `r = 0`, the ambiguity set
collapses to `{P₀}` and `mrocOptimalValue` reduces to `⨅ K ∈ Kset, (expectedRegret F G Q R K P₀)`.
-/
theorem mrocOptimalValue_zero_radius [DecidableEq ι_u] (Kset : Set (Matrix ι_u ι_x ℝ))
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) :
    mrocOptimalValue Kset (Optimization.wassersteinMomentBall 2 P₀ 0) F G Q R =
      ⨅ K ∈ Kset, (expectedRegret F G Q R K P₀ : EReal) := by
  rw [mrocOptimalValue_def, Optimization.wassersteinMomentBall_zero_eq_singleton
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hP₀]
  simp [worstCaseExpectedRegret_def]

/-- **Zero-radius collapse for DROC** (`Experiments.tex:35`): at `r = 0`, `drocOptimalValue`
reduces to the ambiguity-free stochastic optimal control problem
`⨅ K ∈ Kset, (expectedCost F G Q R K P₀)`. -/
theorem drocOptimalValue_zero_radius (Kset : Set (Matrix ι_u ι_x ℝ))
    {P₀ : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P₀]
    (hP₀ : TauCeti.HasFiniteMoment 2 P₀) (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) :
    drocOptimalValue Kset (Optimization.wassersteinMomentBall 2 P₀ 0) F G Q R =
      ⨅ K ∈ Kset, (expectedCost F G Q R K P₀ : EReal) := by
  rw [drocOptimalValue_def, Optimization.wassersteinMomentBall_zero_eq_singleton
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hP₀]
  simp

/-- **Zero-radius DROC vs. MROC cost offset** (`Experiments.tex:35`): at `r = 0`, DROC and MROC
differ only by the controller-independent optimal noncausal expected cost `𝔼_{P₀}[J(K^\star w, w)]`.
-/
theorem drocOptimalValue_zero_radius_eq_optimal_add_mrocOptimalValue [DecidableEq ι_u]
    (Kset : Set (Matrix ι_u ι_x ℝ)) {P₀ : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P₀] (hP₀ : TauCeti.HasFiniteMoment 2 P₀)
    (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) :
    drocOptimalValue Kset (Optimization.wassersteinMomentBall 2 P₀ 0) F G Q R =
      (expectedCost F G Q R (optimalNoncausalGain F G Q R) P₀ : EReal) +
        mrocOptimalValue Kset (Optimization.wassersteinMomentBall 2 P₀ 0) F G Q R := by
  rw [drocOptimalValue_zero_radius Kset hP₀, mrocOptimalValue_zero_radius Kset hP₀]
  have hrew : (⨅ K ∈ Kset, (expectedCost F G Q R K P₀ : EReal)) =
      ⨅ K ∈ Kset, ((expectedCost F G Q R (optimalNoncausalGain F G Q R) P₀ : EReal) +
        (expectedRegret F G Q R K P₀ : EReal)) := by
    refine iInf_congr fun K ↦ iInf_congr fun _ ↦ ?_
    rw [expectedCost_eq_optimal_add_expectedRegret F G Q R K hP₀, EReal.coe_add]
  rw [hrew]
  set c : EReal := (expectedCost F G Q R (optimalNoncausalGain F G Q R) P₀ : EReal)
  have hc_bot : c ≠ ⊥ := EReal.coe_ne_bot _
  have hc_top : c ≠ ⊤ := EReal.coe_ne_top _
  refine le_antisymm ?_ (le_iInf₂ fun K hK ↦ add_le_add_right (iInf₂_le K hK) c)
  rw [add_comm c]
  refine (EReal.sub_le_iff_le_add (Or.inl hc_bot) (Or.inl hc_top)).mp (le_iInf₂ fun K hK ↦ ?_)
  rw [EReal.sub_le_iff_le_add (Or.inl hc_bot) (Or.inl hc_top), add_comm]
  exact iInf₂_le K hK

end ZeroRadiusCollapse

section IntendedDomainWitness

/-- **Joint intended-domain witness** for Theorem 4 (`sdp_reformulation_mroc`): on the scalar
single-stage system (`T = 1, n = 1, m = 1`, `Q = exampleQ`, `R = exampleR 1`,
`Kset = causalControllerSet 1 1 1`, `r = 1`) with standard Gaussian nominal distribution
`P₀ = stdGaussian (EuclideanSpace ℝ (StateTrajIdx 1 1))`, every hypothesis of
`sdp_reformulation_mroc` holds jointly and the theorem conclusion fires cleanly. -/
theorem mroc_sdp_intended_domain_witness :
    let P₀ : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1)) :=
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (StateTrajIdx 1 1))
    IsProbabilityMeasure P₀ ∧
      TauCeti.HasFiniteMoment 2 P₀ ∧
      P₀ ≪ volume ∧
      (0 : ℝ) < 1 ∧
      exampleQ.PosSemidef ∧
      (exampleR 1).PosDef ∧
      optimalNoncausalGain exampleF exampleG exampleQ (exampleR 1) ∉ causalControllerSet 1 1 1 ∧
      mrocOptimalValue (causalControllerSet 1 1 1) (Optimization.wassersteinMomentBall 2 P₀ 1)
          exampleF exampleG exampleQ (exampleR 1) =
        mrocSDPOptimalValue (causalControllerSet 1 1 1) exampleF exampleG exampleQ
          (ProbabilityTheory.secondMomentMatrix P₀ id) (exampleR 1) 1 := by
  let P₀ : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (StateTrajIdx 1 1))
  have hprob : IsProbabilityMeasure P₀ := inferInstance
  have hP₀ : TauCeti.HasFiniteMoment 2 P₀ := by
    refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
    have hid : MemLp id 2 P₀ := ProbabilityTheory.IsGaussian.memLp_two_id
    exact (memLp_congr_eNorm hid.aestronglyMeasurable
      (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
      (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).mp hid
  have hAC : P₀ ≪ volume := by
    dsimp [P₀]
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hQ : exampleQ.PosSemidef := posSemidef_exampleQ
  have hR : (exampleR 1).PosDef := posDef_exampleR one_pos
  have hKstar : optimalNoncausalGain exampleF exampleG exampleQ (exampleR 1) ∉
      causalControllerSet 1 1 1 := by
    rw [example_optimalNoncausalGain_eq one_pos, mem_causalControllerSet_one_iff,
      exampleOptimalNoncausalGain_apply]
    norm_num
  exact ⟨hprob, hP₀, hAC, one_pos, hQ, hR, hKstar,
    sdp_reformulation_mroc hP₀ hAC one_pos hQ hR hKstar⟩

end IntendedDomainWitness

end Experiments

end Papers.arxiv_2304_06783
