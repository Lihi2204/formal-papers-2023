module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Paulina Sepulveda-Salas, Maciej
   Paszyński, "Solver algorithm for stabilized space-time formulation of advection-dominated
   diffusion problem", arXiv:2306.16514, https://arxiv.org/abs/2306.16514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16514.Defs
import all Papers.arxiv_2306_16514.Defs
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import Mathlib.LinearAlgebra.Span.Basic

/-!
# Discrete `5 × 5` Constrained Least-Squares Saddle-Point System

Formalizes the discrete `5 × 5` block linear system in Section 4 (`\label{Sec:Stabilization}`)
of `arXiv:2306.16514` (*Solver algorithm for stabilized space-time formulation of
advection-dominated diffusion problem*):

1. `stabilizedSystemMatrix` and `stabilizedSystemVec`: the `5 × 5` Galerkin block matrix and
   unknown vector `(c_φ, c_{σ_*}, c_{σ_x}, c_{σ_y}, c_λ)` on
   `(Fin n ⊕ Fin N) ⊕ ((Fin N ⊕ Fin N) ⊕ Fin N)`.
2. `solvesExpandedConstraintSystem_iff_blockMatrix5`: exact equivalence between the expanded
   four-equation constrained least-squares system `SolvesExpandedConstraintSystem`
   (`\eqref{eq:constraint-problem}`) on `V₀ = span{e_0..e_{n-1}}` and `Uₕ = Qₕ = span{e_0..e_{N-1}}`
   and the `5 × 5` block matrix system.

## Main declarations

* `stabilizedSystemMatrix`, `stabilizedSystemMatrix_def`
* `stabilizedSystemVec`, `stabilizedSystemVec_def`
* `solvesExpandedConstraintSystem_iff_blockMatrix5`

## Source correspondence & formalization notes

* `camwa.tex` (`arXiv:2306.16514`), Section 4
  (`\label{Sec:Stabilization}`, eq. `\eqref{eq:constraint-problem}`).
* Formalization notes (`README.md#formalization-notes`): block shape `M_{φσ} ∈ ℝ^{n × N}`
  in Section 4 vs. Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16514

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Matrix NNReal

section DiscreteSaddlePointSystem

private lemma forall_mem_span_range_linearMap_eq_zero {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] (g : ι → E) (ℓ : E →ₗ[ℝ] ℝ) :
    (∀ x ∈ Submodule.span ℝ (Set.range g), ℓ x = 0) ↔ ∀ i : ι, ℓ (g i) = 0 := by
  change Submodule.span ℝ (Set.range g) ≤ LinearMap.ker ℓ ↔ _
  rw [Submodule.span_le, Set.range_subset_iff]
  rfl

/-- `5 × 5` block coefficient matrix of the constrained least-squares system
`\eqref{eq:constraint-problem}` (with dimension-consistent block layout from Section 5). -/
@[expose] def stabilizedSystemMatrix {ΩT : Opens SpaceTimePoint} {N n : ℕ}
    (ε : ℝ) (β : SpacePoint) (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) :
    Matrix ((Fin n ⊕ Fin N) ⊕ ((Fin N ⊕ Fin N) ⊕ Fin N))
      ((Fin n ⊕ Fin N) ⊕ ((Fin N ⊕ Fin N) ⊕ Fin N)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (phiMassMatrix hn e + kStiffMatrix ε β hn e) (-phiSigmaMassMatrix hn e)
      (-(phiSigmaMassMatrix hn e)ᵀ) (massMatrix e))
    (Matrix.fromBlocks
      (Matrix.fromCols (-(advDiffMatrix ε (β 0) 0 hn e)ᵀ) (-(advDiffMatrix ε (β 1) 1 hn e)ᵀ))
      0 (Matrix.fromCols 0 0) (derivMatrix 2 e)ᵀ)
    (Matrix.fromBlocks
      (Matrix.fromRows (-advDiffMatrix ε (β 0) 0 hn e) (-advDiffMatrix ε (β 1) 1 hn e))
      (Matrix.fromRows 0 0) 0 (derivMatrix 2 e))
    (Matrix.fromBlocks3 (massMatrix e) 0 (derivMatrix 0 e)ᵀ 0 (massMatrix e)
      (derivMatrix 1 e)ᵀ (derivMatrix 0 e) (derivMatrix 1 e) 0)

theorem stabilizedSystemMatrix_def {ΩT : Opens SpaceTimePoint} {N n : ℕ}
    (ε : ℝ) (β : SpacePoint) (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) :
    stabilizedSystemMatrix ε β hn e =
      Matrix.fromBlocks
        (Matrix.fromBlocks (phiMassMatrix hn e + kStiffMatrix ε β hn e) (-phiSigmaMassMatrix hn e)
          (-(phiSigmaMassMatrix hn e)ᵀ) (massMatrix e))
        (Matrix.fromBlocks
          (Matrix.fromCols (-(advDiffMatrix ε (β 0) 0 hn e)ᵀ) (-(advDiffMatrix ε (β 1) 1 hn e)ᵀ))
          0 (Matrix.fromCols 0 0) (derivMatrix 2 e)ᵀ)
        (Matrix.fromBlocks
          (Matrix.fromRows (-advDiffMatrix ε (β 0) 0 hn e) (-advDiffMatrix ε (β 1) 1 hn e))
          (Matrix.fromRows 0 0) 0 (derivMatrix 2 e))
        (Matrix.fromBlocks3 (massMatrix e) 0 (derivMatrix 0 e)ᵀ 0 (massMatrix e)
          (derivMatrix 1 e)ᵀ (derivMatrix 0 e) (derivMatrix 1 e) 0) := rfl

/-- 5-block coefficient vector `(c_φ, c_{σ_*}, c_{σ_x}, c_{σ_y}, c_λ)`. -/
@[expose] def stabilizedSystemVec {n N : ℕ}
    (cφ : Fin n → ℝ) (cσstar cσx cσy clam : Fin N → ℝ) :
    (Fin n ⊕ Fin N) ⊕ ((Fin N ⊕ Fin N) ⊕ Fin N) → ℝ :=
  Sum.elim (Sum.elim cφ cσstar) (Matrix.vec3 cσx cσy clam)

theorem stabilizedSystemVec_def {n N : ℕ}
    (cφ : Fin n → ℝ) (cσstar cσx cσy clam : Fin N → ℝ) :
    stabilizedSystemVec cφ cσstar cσx cσy clam =
      Sum.elim (Sum.elim cφ cσstar) (Matrix.vec3 cσx cσy clam) := rfl

private lemma stabilizedSystemVec_ext_iff {n N : ℕ}
    (x₁ y₁ : Fin n → ℝ) (x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ : Fin N → ℝ) :
    stabilizedSystemVec x₁ x₂ x₃ x₄ x₅ = stabilizedSystemVec y₁ y₂ y₃ y₄ y₅ ↔
      x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ ∧ x₄ = y₄ ∧ x₅ = y₅ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ by rw [h1, h2, h3, h4, h5]⟩
  · ext i; exact congrFun h (Sum.inl (Sum.inl i))
  · ext i; exact congrFun h (Sum.inl (Sum.inr i))
  · ext i; simpa only [stabilizedSystemVec_def, Sum.elim_inr, Matrix.vec3_inl_inl] using
      congrFun h (Sum.inr (Sum.inl (Sum.inl i)))
  · ext i; simpa only [stabilizedSystemVec_def, Sum.elim_inr, Matrix.vec3_inl_inr] using
      congrFun h (Sum.inr (Sum.inl (Sum.inr i)))
  · ext i; simpa only [stabilizedSystemVec_def, Sum.elim_inr, Matrix.vec3_inr] using
      congrFun h (Sum.inr (Sum.inr i))

private lemma stabilizedSystemMatrix_mulVec_vec {ΩT : Opens SpaceTimePoint} {N n : ℕ}
    (ε : ℝ) (β : SpacePoint) (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2)
    (cφ : Fin n → ℝ) (cσstar cσx cσy clam : Fin N → ℝ) :
    stabilizedSystemMatrix ε β hn e *ᵥ stabilizedSystemVec cφ cσstar cσx cσy clam =
      stabilizedSystemVec
        ((phiMassMatrix hn e + kStiffMatrix ε β hn e) *ᵥ cφ - phiSigmaMassMatrix hn e *ᵥ cσstar -
          (advDiffMatrix ε (β 0) 0 hn e)ᵀ *ᵥ cσx - (advDiffMatrix ε (β 1) 1 hn e)ᵀ *ᵥ cσy)
        (-(phiSigmaMassMatrix hn e)ᵀ *ᵥ cφ + massMatrix e *ᵥ cσstar + (derivMatrix 2 e)ᵀ *ᵥ clam)
        (-advDiffMatrix ε (β 0) 0 hn e *ᵥ cφ + massMatrix e *ᵥ cσx + (derivMatrix 0 e)ᵀ *ᵥ clam)
        (-advDiffMatrix ε (β 1) 1 hn e *ᵥ cφ + massMatrix e *ᵥ cσy + (derivMatrix 1 e)ᵀ *ᵥ clam)
        (derivMatrix 2 e *ᵥ cσstar + derivMatrix 0 e *ᵥ cσx + derivMatrix 1 e *ᵥ cσy) := by
  ext ((i | i) | ((i | i) | i)) <;>
    simp only [stabilizedSystemMatrix_def, stabilizedSystemVec_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.fromBlocks3_apply₁₁, Matrix.fromBlocks3_apply₁₂,
      Matrix.fromBlocks3_apply₁₃, Matrix.fromBlocks3_apply₂₁, Matrix.fromBlocks3_apply₂₂,
      Matrix.fromBlocks3_apply₂₃, Matrix.fromBlocks3_apply₃₁, Matrix.fromBlocks3_apply₃₂,
      Matrix.fromBlocks3_apply₃₃, Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr,
      Matrix.zero_apply, zero_mul, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
      Pi.add_apply, Pi.sub_apply, Finset.sum_const_zero, add_zero, zero_add] <;>
    ring

private lemma w1p_value_sum {ΩT : Opens SpaceTimePoint} {m : ℕ}
    (c : Fin m → ℝ) (v : Fin m → W1p volume ΩT 2) :
    W1p.value (∑ j : Fin m, c j • v j) = ∑ j : Fin m, c j • W1p.value (v j) := by
  simp only [← W1p.valueL_apply, map_sum, map_smul]

private lemma blockMatrix5_row1_iff {ΩT : Opens SpaceTimePoint} {N n : ℕ}
    (ε : ℝ) (β : SpacePoint) (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2)
    (cφ : Fin n → ℝ) (cσstar cσx cσy : Fin N → ℝ) :
    (∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin n ↦ e (Fin.castLE hn i)),
        ⟪W1p.value (∑ j : Fin n, cφ j • e (Fin.castLE hn j)), W1p.value w⟫_ℝ +
          (⟪advDiffOpX ε β (∑ j : Fin n, cφ j • e (Fin.castLE hn j)), advDiffOpX ε β w⟫_ℝ +
            ⟪advDiffOpY ε β (∑ j : Fin n, cφ j • e (Fin.castLE hn j)), advDiffOpY ε β w⟫_ℝ) -
          ⟪W1p.value (∑ j : Fin N, cσstar j • e j), W1p.value w⟫_ℝ -
          (⟪W1p.value (∑ j : Fin N, cσx j • e j), advDiffOpX ε β w⟫_ℝ +
            ⟪W1p.value (∑ j : Fin N, cσy j • e j), advDiffOpY ε β w⟫_ℝ) = 0) ↔
      (phiMassMatrix hn e + kStiffMatrix ε β hn e) *ᵥ cφ - phiSigmaMassMatrix hn e *ᵥ cσstar -
        (advDiffMatrix ε (β 0) 0 hn e)ᵀ *ᵥ cσx - (advDiffMatrix ε (β 1) 1 hn e)ᵀ *ᵥ cσy = 0 := by
  let φ_h := ∑ j : Fin n, cφ j • e (Fin.castLE hn j)
  let σx_h := ∑ j : Fin N, cσx j • e j
  let σy_h := ∑ j : Fin N, cσy j • e j
  let σs_h := ∑ j : Fin N, cσstar j • e j
  have hopX (u : W1p volume ΩT 2) : advDiffOpX ε β u = advDiffCompOp ε (β 0) 0 u := by
    rw [advDiffOpX_apply, advDiffCompOp_apply]
  have hopY (u : W1p volume ΩT 2) : advDiffOpY ε β u = advDiffCompOp ε (β 1) 1 u := by
    rw [advDiffOpY_apply, advDiffCompOp_apply]
  let ℓ₁ : W1p volume ΩT 2 →ₗ[ℝ] ℝ :=
    (innerSL ℝ (W1p.value φ_h - W1p.value σs_h)).toLinearMap.comp W1p.valueL.toLinearMap +
      (innerSL ℝ (advDiffOpX ε β φ_h - W1p.value σx_h)).toLinearMap.comp
        (advDiffOpX ε β).toLinearMap +
      (innerSL ℝ (advDiffOpY ε β φ_h - W1p.value σy_h)).toLinearMap.comp
        (advDiffOpY ε β).toLinearMap
  have hℓ₁ (w : W1p volume ΩT 2) : ℓ₁ w =
      ⟪W1p.value φ_h, W1p.value w⟫_ℝ +
        (⟪advDiffOpX ε β φ_h, advDiffOpX ε β w⟫_ℝ + ⟪advDiffOpY ε β φ_h, advDiffOpY ε β w⟫_ℝ) -
        ⟪W1p.value σs_h, W1p.value w⟫_ℝ -
        (⟪W1p.value σx_h, advDiffOpX ε β w⟫_ℝ + ⟪W1p.value σy_h, advDiffOpY ε β w⟫_ℝ) := by
    simp only [ℓ₁, LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, W1p.valueL_apply, inner_sub_left]; ring
  have hconv : (∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin n ↦ e (Fin.castLE hn i)),
        ⟪W1p.value φ_h, W1p.value w⟫_ℝ +
          (⟪advDiffOpX ε β φ_h, advDiffOpX ε β w⟫_ℝ + ⟪advDiffOpY ε β φ_h, advDiffOpY ε β w⟫_ℝ) -
          ⟪W1p.value σs_h, W1p.value w⟫_ℝ -
          (⟪W1p.value σx_h, advDiffOpX ε β w⟫_ℝ + ⟪W1p.value σy_h, advDiffOpY ε β w⟫_ℝ) = 0) ↔
      ∀ i : Fin n, ℓ₁ (e (Fin.castLE hn i)) = 0 := by
    refine (forall₂_congr fun w _ ↦ ?_).trans
      (forall_mem_span_range_linearMap_eq_zero (fun i : Fin n ↦ e (Fin.castLE hn i)) ℓ₁)
    rw [hℓ₁]
  rw [hconv, funext_iff]; refine forall_congr' fun i ↦ ?_; rw [hℓ₁]
  simp only [φ_h, σx_h, σy_h, σs_h, w1p_value_sum, map_sum, map_smul, sum_inner,
    real_inner_smul_left, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
    Matrix.add_apply, phiMassMatrix_apply, kStiffMatrix_apply, phiSigmaMassMatrix_apply,
    Matrix.transpose_apply, advDiffMatrix_apply, hopX, hopY, add_mul, Finset.sum_add_distrib,
    mul_comm (cφ _), mul_comm (cσstar _), mul_comm (cσx _), mul_comm (cσy _),
    real_inner_comm (W1p.value (e _)) (advDiffCompOp ε _ _ (e (Fin.castLE hn i)))]
  exact iff_of_eq (congrArg (· = 0) (by abel))

private lemma span_inner_value_partial_eq_zero {ΩT : Opens SpaceTimePoint} {N : ℕ}
    (γ : Fin 3) (e : Fin N → W1p volume ΩT 2)
    (a b : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
    (∀ τ ∈ Submodule.span ℝ (Set.range e),
        ⟪a, W1p.value τ⟫_ℝ + ⟪b, w1pPartialL volume ΩT γ τ⟫_ℝ = 0) ↔
      ∀ i : Fin N, ⟪a, W1p.value (e i)⟫_ℝ + ⟪b, w1pPartialL volume ΩT γ (e i)⟫_ℝ = 0 := by
  let ℓ : W1p volume ΩT 2 →ₗ[ℝ] ℝ :=
    (innerSL ℝ a).toLinearMap.comp W1p.valueL.toLinearMap +
      (innerSL ℝ b).toLinearMap.comp (w1pPartialL volume ΩT γ).toLinearMap
  have hℓ (τ : W1p volume ΩT 2) : ℓ τ = ⟪a, W1p.value τ⟫_ℝ + ⟪b, w1pPartialL volume ΩT γ τ⟫_ℝ := by
    simp only [ℓ, LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, W1p.valueL_apply]
  refine (forall₂_congr fun τ _ ↦ ?_).trans
    ((forall_mem_span_range_linearMap_eq_zero e ℓ).trans (forall_congr' fun i ↦ ?_)) <;> rw [hℓ]

private lemma blockMatrix5_row2_iff {ΩT : Opens SpaceTimePoint} {N n : ℕ}
    (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2) (cφ : Fin n → ℝ) (cσstar clam : Fin N → ℝ) :
    (∀ τstar ∈ Submodule.span ℝ (Set.range e),
        -⟪W1p.value (∑ j : Fin n, cφ j • e (Fin.castLE hn j)), W1p.value τstar⟫_ℝ +
          ⟪W1p.value (∑ j : Fin N, cσstar j • e j), W1p.value τstar⟫_ℝ +
          ⟪∑ j : Fin N, clam j • W1p.value (e j), w1pPartialL volume ΩT 2 τstar⟫_ℝ = 0) ↔
      -(phiSigmaMassMatrix hn e)ᵀ *ᵥ cφ + massMatrix e *ᵥ cσstar +
        (derivMatrix 2 e)ᵀ *ᵥ clam = 0 := by
  let φ_h := ∑ j : Fin n, cφ j • e (Fin.castLE hn j)
  let σs_h := ∑ j : Fin N, cσstar j • e j
  let lam_h := ∑ j : Fin N, clam j • W1p.value (e j)
  have hconv : (∀ τstar ∈ Submodule.span ℝ (Set.range e),
        -⟪W1p.value φ_h, W1p.value τstar⟫_ℝ + ⟪W1p.value σs_h, W1p.value τstar⟫_ℝ +
          ⟪lam_h, w1pPartialL volume ΩT 2 τstar⟫_ℝ = 0) ↔
      ∀ i : Fin N, ⟪W1p.value σs_h - W1p.value φ_h, W1p.value (e i)⟫_ℝ +
        ⟪lam_h, w1pPartialL volume ΩT 2 (e i)⟫_ℝ = 0 :=
    (forall₂_congr fun τstar _ ↦ by
      simp only [inner_sub_left]; exact iff_of_eq (congrArg (· = 0) (by ring))).trans
      (span_inner_value_partial_eq_zero 2 e (W1p.value σs_h - W1p.value φ_h) lam_h)
  rw [hconv, funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [φ_h, σs_h, lam_h, w1p_value_sum, inner_sub_left, sum_inner, real_inner_smul_left,
    Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply,
    Matrix.transpose_apply, phiSigmaMassMatrix_apply, massMatrix_apply, derivMatrix_apply,
    neg_mul, Finset.sum_neg_distrib, mul_comm (cφ _), mul_comm (cσstar _), mul_comm (clam _),
    real_inner_comm (W1p.value (e _)) (W1p.value (e i)),
    real_inner_comm (W1p.value (e _)) (w1pPartialL volume ΩT 2 (e i))]
  exact iff_of_eq (congrArg (· = 0) (by ring))

private lemma blockMatrix5_row34_comp_iff {ΩT : Opens SpaceTimePoint} {N n : ℕ}
    (ε βc : ℝ) (γ : Fin 3) (hn : n ≤ N) (e : Fin N → W1p volume ΩT 2)
    (cφ : Fin n → ℝ) (cσ clam : Fin N → ℝ) :
    (∀ τ ∈ Submodule.span ℝ (Set.range e),
        -⟪advDiffCompOp ε βc γ (∑ j : Fin n, cφ j • e (Fin.castLE hn j)), W1p.value τ⟫_ℝ +
          ⟪W1p.value (∑ j : Fin N, cσ j • e j), W1p.value τ⟫_ℝ +
          ⟪∑ j : Fin N, clam j • W1p.value (e j), w1pPartialL volume ΩT γ τ⟫_ℝ = 0) ↔
      -advDiffMatrix ε βc γ hn e *ᵥ cφ + massMatrix e *ᵥ cσ + (derivMatrix γ e)ᵀ *ᵥ clam = 0 := by
  let φ_h := ∑ j : Fin n, cφ j • e (Fin.castLE hn j)
  let σc_h := ∑ j : Fin N, cσ j • e j
  let lam_h := ∑ j : Fin N, clam j • W1p.value (e j)
  have hconv : (∀ τ ∈ Submodule.span ℝ (Set.range e),
        -⟪advDiffCompOp ε βc γ φ_h, W1p.value τ⟫_ℝ + ⟪W1p.value σc_h, W1p.value τ⟫_ℝ +
          ⟪lam_h, w1pPartialL volume ΩT γ τ⟫_ℝ = 0) ↔
      ∀ i : Fin N, ⟪W1p.value σc_h - advDiffCompOp ε βc γ φ_h, W1p.value (e i)⟫_ℝ +
        ⟪lam_h, w1pPartialL volume ΩT γ (e i)⟫_ℝ = 0 :=
    (forall₂_congr fun τ _ ↦ by
      simp only [inner_sub_left]; exact iff_of_eq (congrArg (· = 0) (by ring))).trans
      (span_inner_value_partial_eq_zero γ e (W1p.value σc_h - advDiffCompOp ε βc γ φ_h) lam_h)
  rw [hconv, funext_iff]; refine forall_congr' fun i ↦ ?_
  simp only [φ_h, σc_h, lam_h, w1p_value_sum, inner_sub_left, map_sum, map_smul, sum_inner,
    real_inner_smul_left, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply,
    Matrix.transpose_apply, advDiffMatrix_apply, massMatrix_apply, derivMatrix_apply,
    neg_mul, Finset.sum_neg_distrib, mul_comm (cφ _), mul_comm (cσ _), mul_comm (clam _),
    real_inner_comm (W1p.value (e _)) (w1pPartialL volume ΩT γ (e i))]
  exact iff_of_eq (congrArg (· = 0) (by ring))

private lemma blockMatrix5_row5_iff {ΩT : Opens SpaceTimePoint} {N : ℕ}
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (e : Fin N → W1p volume ΩT 2) (cσstar cσx cσy : Fin N → ℝ) :
    (∀ μ ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ W1p.value (e i)),
        ⟪w1pPartialL volume ΩT 2 (∑ j : Fin N, cσstar j • e j), μ⟫_ℝ +
          ⟪w1pPartialL volume ΩT 0 (∑ j : Fin N, cσx j • e j) +
            w1pPartialL volume ΩT 1 (∑ j : Fin N, cσy j • e j), μ⟫_ℝ = ⟪f, μ⟫_ℝ) ↔
      derivMatrix 2 e *ᵥ cσstar + derivMatrix 0 e *ᵥ cσx + derivMatrix 1 e *ᵥ cσy =
        fun i ↦ ⟪f, W1p.value (e i)⟫_ℝ := by
  let σs_h := ∑ j : Fin N, cσstar j • e j
  let σx_h := ∑ j : Fin N, cσx j • e j
  let σy_h := ∑ j : Fin N, cσy j • e j
  let ℓ₄ := (innerSL ℝ (w1pPartialL volume ΩT 2 σs_h + w1pPartialL volume ΩT 0 σx_h +
    w1pPartialL volume ΩT 1 σy_h - f)).toLinearMap
  have hℓ₄ (μ : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :
      ℓ₄ μ = ⟪w1pPartialL volume ΩT 2 σs_h, μ⟫_ℝ +
        ⟪w1pPartialL volume ΩT 0 σx_h + w1pPartialL volume ΩT 1 σy_h, μ⟫_ℝ - ⟪f, μ⟫_ℝ := by
    simp only [ℓ₄, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_left,
      inner_add_left]; ring
  have hconv : (∀ μ ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ W1p.value (e i)),
        ⟪w1pPartialL volume ΩT 2 σs_h, μ⟫_ℝ +
          ⟪w1pPartialL volume ΩT 0 σx_h + w1pPartialL volume ΩT 1 σy_h, μ⟫_ℝ = ⟪f, μ⟫_ℝ) ↔
      ∀ i : Fin N, ℓ₄ (W1p.value (e i)) = 0 := by
    refine (forall₂_congr fun μ _ ↦ ?_).trans (forall_mem_span_range_linearMap_eq_zero _ ℓ₄)
    rw [hℓ₄, sub_eq_zero]
  rw [hconv, funext_iff]; refine forall_congr' fun i ↦ ?_; rw [hℓ₄, sub_eq_zero]
  simp only [σs_h, σx_h, σy_h, map_sum, map_smul, sum_inner, real_inner_smul_left,
    inner_add_left, Pi.add_apply, Matrix.mulVec, dotProduct, derivMatrix_apply,
    mul_comm (cσstar _), mul_comm (cσx _), mul_comm (cσy _)]
  rw [add_assoc]

/-- Equivalence between the expanded four-equation saddle-point system
`\eqref{eq:constraint-problem}` on `V₀ = span{e_0..e_{n-1}}` and `Uₕ = Qₕ = span{e_0..e_{N-1}}`
and the `5 × 5` block linear system. -/
theorem solvesExpandedConstraintSystem_iff_blockMatrix5 {ΩT : Opens SpaceTimePoint} {N n : ℕ}
    (ε : ℝ) (β : SpacePoint) (hn : n ≤ N)
    (f : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)))
    (e : Fin N → W1p volume ΩT 2) (cφ : Fin n → ℝ) (cσstar cσx cσy clam : Fin N → ℝ) :
    let V₀ : Submodule ℝ (W1p volume ΩT 2) :=
      Submodule.span ℝ (Set.range fun i : Fin n ↦ e (Fin.castLE hn i))
    let Uₕ : Submodule ℝ (W1p volume ΩT 2) := Submodule.span ℝ (Set.range e)
    let Qₕ : Submodule ℝ (Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint))) :=
      Submodule.span ℝ (Set.range fun i : Fin N ↦ W1p.value (e i))
    let φ_h : W1p volume ΩT 2 := ∑ j : Fin n, cφ j • e (Fin.castLE hn j)
    let σ_h : Fin 3 → W1p volume ΩT 2 :=
      ![∑ j : Fin N, cσx j • e j, ∑ j : Fin N, cσy j • e j, ∑ j : Fin N, cσstar j • e j]
    let lam_h : Lp ℝ 2 (volume.restrict (ΩT : Set SpaceTimePoint)) :=
      ∑ j : Fin N, clam j • W1p.value (e j)
    let fh : Fin N → ℝ := fun i ↦ ⟪f, W1p.value (e i)⟫_ℝ
    SolvesExpandedConstraintSystem ε β f Uₕ V₀ Qₕ σ_h φ_h lam_h ↔
      stabilizedSystemMatrix ε β hn e *ᵥ stabilizedSystemVec cφ cσstar cσx cσy clam =
        stabilizedSystemVec 0 0 0 0 fh := by
  intro V₀ Uₕ Qₕ φ_h σ_h lam_h fh
  dsimp only [V₀, Uₕ, Qₕ]
  refine Iff.trans ?_
    ((iff_of_eq (congrArg (· = stabilizedSystemVec 0 0 0 0 fh)
      (stabilizedSystemMatrix_mulVec_vec ε β hn e cφ cσstar cσx cσy clam))).trans
      (stabilizedSystemVec_ext_iff _ _ _ _ _ _ _ _ _ _)).symm
  have hopX (u : W1p volume ΩT 2) : advDiffOpX ε β u = advDiffCompOp ε (β 0) 0 u := by
    rw [advDiffOpX_apply, advDiffCompOp_apply]
  have hopY (u : W1p volume ΩT 2) : advDiffOpY ε β u = advDiffCompOp ε (β 1) 1 u := by
    rw [advDiffOpY_apply, advDiffCompOp_apply]
  have h1 : (∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin n ↦ e (Fin.castLE hn i)),
        ⟪W1p.value φ_h, W1p.value w⟫_ℝ +
          (⟪advDiffOpX ε β φ_h, advDiffOpX ε β w⟫_ℝ + ⟪advDiffOpY ε β φ_h, advDiffOpY ε β w⟫_ℝ) -
          ⟪W1p.value (σ_h 2), W1p.value w⟫_ℝ -
          (⟪W1p.value (σ_h 0), advDiffOpX ε β w⟫_ℝ + ⟪W1p.value (σ_h 1), advDiffOpY ε β w⟫_ℝ) = 0) ↔
      (phiMassMatrix hn e + kStiffMatrix ε β hn e) *ᵥ cφ - phiSigmaMassMatrix hn e *ᵥ cσstar -
        (advDiffMatrix ε (β 0) 0 hn e)ᵀ *ᵥ cσx - (advDiffMatrix ε (β 1) 1 hn e)ᵀ *ᵥ cσy = 0 :=
    blockMatrix5_row1_iff ε β hn e cφ cσstar cσx cσy
  have h2 : (∀ τstar ∈ Submodule.span ℝ (Set.range e),
        -⟪W1p.value φ_h, W1p.value τstar⟫_ℝ + ⟪W1p.value (σ_h 2), W1p.value τstar⟫_ℝ +
          ⟪lam_h, w1pPartialL volume ΩT 2 τstar⟫_ℝ = 0) ↔
      -(phiSigmaMassMatrix hn e)ᵀ *ᵥ cφ + massMatrix e *ᵥ cσstar + (derivMatrix 2 e)ᵀ *ᵥ clam = 0 :=
    blockMatrix5_row2_iff hn e cφ cσstar clam
  have h4 : (∀ μ ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ W1p.value (e i)),
        ⟪w1pPartialL volume ΩT 2 (σ_h 2), μ⟫_ℝ +
          ⟪w1pPartialL volume ΩT 0 (σ_h 0) + w1pPartialL volume ΩT 1 (σ_h 1), μ⟫_ℝ = ⟪f, μ⟫_ℝ) ↔
      derivMatrix 2 e *ᵥ cσstar + derivMatrix 0 e *ᵥ cσx + derivMatrix 1 e *ᵥ cσy = fh :=
    blockMatrix5_row5_iff f e cσstar cσx cσy
  have heq3 :
      (∀ τx ∈ Submodule.span ℝ (Set.range e), ∀ τy ∈ Submodule.span ℝ (Set.range e),
          -(⟪advDiffOpX ε β φ_h, W1p.value τx⟫_ℝ + ⟪advDiffOpY ε β φ_h, W1p.value τy⟫_ℝ) +
            (⟪W1p.value (σ_h 0), W1p.value τx⟫_ℝ + ⟪W1p.value (σ_h 1), W1p.value τy⟫_ℝ) +
            ⟪lam_h, w1pPartialL volume ΩT 0 τx + w1pPartialL volume ΩT 1 τy⟫_ℝ = 0) ↔
        (-advDiffMatrix ε (β 0) 0 hn e *ᵥ cφ + massMatrix e *ᵥ cσx +
            (derivMatrix 0 e)ᵀ *ᵥ clam = 0) ∧
          (-advDiffMatrix ε (β 1) 1 hn e *ᵥ cφ + massMatrix e *ᵥ cσy +
            (derivMatrix 1 e)ᵀ *ᵥ clam = 0) := by
    have h3x := blockMatrix5_row34_comp_iff (ΩT := ΩT) ε (β 0) 0 hn e cφ cσx clam
    have h3y := blockMatrix5_row34_comp_iff (ΩT := ΩT) ε (β 1) 1 hn e cφ cσy clam
    have hv0 : W1p.value (0 : W1p volume ΩT 2) = 0 := by simp only [← W1p.valueL_apply, map_zero]
    have hzX : ⟪advDiffOpX ε β φ_h, W1p.value (0 : W1p volume ΩT 2)⟫_ℝ = 0 :=
      (congrArg (⟪_, ·⟫_ℝ) hv0).trans (inner_zero_right _)
    have hzY : ⟪advDiffOpY ε β φ_h, W1p.value (0 : W1p volume ΩT 2)⟫_ℝ = 0 :=
      (congrArg (⟪_, ·⟫_ℝ) hv0).trans (inner_zero_right _)
    have hzσx : ⟪W1p.value (σ_h 0), W1p.value (0 : W1p volume ΩT 2)⟫_ℝ = 0 :=
      (congrArg (⟪_, ·⟫_ℝ) hv0).trans (inner_zero_right _)
    have hzσy : ⟪W1p.value (σ_h 1), W1p.value (0 : W1p volume ΩT 2)⟫_ℝ = 0 :=
      (congrArg (⟪_, ·⟫_ℝ) hv0).trans (inner_zero_right _)
    refine ⟨fun h ↦ ⟨h3x.mp fun τx hτx ↦ ?_, h3y.mp fun τy hτy ↦ ?_⟩,
      fun ⟨hx, hy⟩ τx hτx τy hτy ↦ ?_⟩
    · have h0 := h τx hτx 0 (Submodule.zero_mem _)
      have h0' : (-(⟪advDiffOpX ε β φ_h, W1p.value τx⟫_ℝ + 0) +
          (⟪W1p.value (σ_h 0), W1p.value τx⟫_ℝ + 0)) +
          ⟪lam_h, w1pPartialL volume ΩT 0 τx + 0⟫_ℝ = 0 :=
        (congrArg₂ (fun uv w ↦ uv + w = 0)
          (congrArg₂ (fun u v ↦ -u + v)
            (congrArg (⟪advDiffOpX ε β φ_h, W1p.value τx⟫_ℝ + ·) hzY)
            (congrArg (⟪W1p.value (σ_h 0), W1p.value τx⟫_ℝ + ·) hzσy))
          (congrArg (fun x ↦ ⟪lam_h, w1pPartialL volume ΩT 0 τx + x⟫_ℝ)
            (ContinuousLinearMap.map_zero (w1pPartialL volume ΩT 1)))).mp h0
      have h0'' : (-⟪advDiffOpX ε β φ_h, W1p.value τx⟫_ℝ + ⟪W1p.value (σ_h 0), W1p.value τx⟫_ℝ) +
          ⟪lam_h, w1pPartialL volume ΩT 0 τx⟫_ℝ = 0 :=
        (congrArg₂ (fun uv w ↦ uv + w = 0)
          (congrArg₂ (fun u v ↦ -u + v) (add_zero _) (add_zero _))
          (congrArg (fun x ↦ ⟪lam_h, x⟫_ℝ) (add_zero (w1pPartialL volume ΩT 0 τx)))).mp h0'
      exact (congrArg (fun x ↦ -⟪x, W1p.value τx⟫_ℝ + ⟪W1p.value (σ_h 0), W1p.value τx⟫_ℝ +
        ⟪lam_h, w1pPartialL volume ΩT 0 τx⟫_ℝ = 0) (hopX _)).mp h0''
    · have h0 := h 0 (Submodule.zero_mem _) τy hτy
      have h0' : (-(0 + ⟪advDiffOpY ε β φ_h, W1p.value τy⟫_ℝ) +
          (0 + ⟪W1p.value (σ_h 1), W1p.value τy⟫_ℝ)) +
          ⟪lam_h, 0 + w1pPartialL volume ΩT 1 τy⟫_ℝ = 0 :=
        (congrArg₂ (fun uv w ↦ uv + w = 0)
          (congrArg₂ (fun u v ↦ -u + v)
            (congrArg (· + ⟪advDiffOpY ε β φ_h, W1p.value τy⟫_ℝ) hzX)
            (congrArg (· + ⟪W1p.value (σ_h 1), W1p.value τy⟫_ℝ) hzσx))
          (congrArg (fun x ↦ ⟪lam_h, x + w1pPartialL volume ΩT 1 τy⟫_ℝ)
            (ContinuousLinearMap.map_zero (w1pPartialL volume ΩT 0)))).mp h0
      have h0'' : (-⟪advDiffOpY ε β φ_h, W1p.value τy⟫_ℝ + ⟪W1p.value (σ_h 1), W1p.value τy⟫_ℝ) +
          ⟪lam_h, w1pPartialL volume ΩT 1 τy⟫_ℝ = 0 :=
        (congrArg₂ (fun uv w ↦ uv + w = 0)
          (congrArg₂ (fun u v ↦ -u + v) (zero_add _) (zero_add _))
          (congrArg (fun x ↦ ⟪lam_h, x⟫_ℝ) (zero_add (w1pPartialL volume ΩT 1 τy)))).mp h0'
      exact (congrArg (fun x ↦ -⟪x, W1p.value τy⟫_ℝ + ⟪W1p.value (σ_h 1), W1p.value τy⟫_ℝ +
        ⟪lam_h, w1pPartialL volume ΩT 1 τy⟫_ℝ = 0) (hopY _)).mp h0''
    · have hx'' := (congrArg (fun x ↦ -⟪x, W1p.value τx⟫_ℝ + ⟪W1p.value (σ_h 0), W1p.value τx⟫_ℝ +
        ⟪lam_h, w1pPartialL volume ΩT 0 τx⟫_ℝ = 0) (hopX _)).mpr (h3x.mpr hx τx hτx)
      have hy'' := (congrArg (fun x ↦ -⟪x, W1p.value τy⟫_ℝ + ⟪W1p.value (σ_h 1), W1p.value τy⟫_ℝ +
        ⟪lam_h, w1pPartialL volume ΩT 1 τy⟫_ℝ = 0) (hopY _)).mpr (h3y.mpr hy τy hτy)
      have hadd0 := inner_add_right (𝕜 := ℝ) lam_h
        (w1pPartialL volume ΩT 0 τx) (w1pPartialL volume ΩT 1 τy)
      linarith [hx'', hy'', hadd0]
  exact and_congr h1 (and_congr h2 ((and_congr heq3 h4).trans and_assoc))

end DiscreteSaddlePointSystem
end Papers.arxiv_2306_16514
end
