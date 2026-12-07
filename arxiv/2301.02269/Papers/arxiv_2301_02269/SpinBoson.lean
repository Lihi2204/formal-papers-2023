module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v2),
   https://arxiv.org/abs/2301.02269v2, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.LinearPMap
public import Papers.arxiv_2301_02269.OscillatorPhase
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Spin-Boson Hilbert Space, Schwartz Core, Fock Basis, and Pauli Operators

This module constructs the spin-boson Hilbert space `ℂ² ⊗ L²(ℝ; ℂ)` (`EuclideanSpace ℂ (Fin 2) ⊗[ℂ]
Lp ℂ 2 volume`), proves its completeness via its isometric product equivalence, defines the dense
Schwartz core `ℂ² ⊗ 𝓢(ℝ, ℂ)` and the orthonormal Fock Hilbert basis `e_j ⊗ φ_n`, and develops the
two-level Pauli matrix and qubit phase calculus from `TauCeti.pauli`, under standard Lean axioms.

## Main declarations

- **Spin-boson Hilbert space, Schwartz core & Fock basis**:
  - `Papers.arxiv_2301_02269.L2C`, `Papers.arxiv_2301_02269.SpinBosonH`,
    `Papers.arxiv_2301_02269.SpinBosonCore`,
    `Papers.arxiv_2301_02269.instCompleteSpaceSpinBosonH`,
    `Papers.arxiv_2301_02269.instIsBoundedSMulRealSpinBosonH`
  - `Papers.arxiv_2301_02269.e₁`, `Papers.arxiv_2301_02269.e₂`,
    `Papers.arxiv_2301_02269.coreProdEquiv`, `Papers.arxiv_2301_02269.spinBosonProdEquiv`
  - `Papers.arxiv_2301_02269.coreToHilbert`, `Papers.arxiv_2301_02269.schwartzCore`,
    `Papers.arxiv_2301_02269.dense_schwartzCore`, `Papers.arxiv_2301_02269.fockCore`,
    `Papers.arxiv_2301_02269.fockState`, `Papers.arxiv_2301_02269.fockHilbertBasis`
- **Pauli operators, qubit phase rotation & core tensor lift**:
  - `Papers.arxiv_2301_02269.pauliXMat`, `Papers.arxiv_2301_02269.pauliYMat`,
    `Papers.arxiv_2301_02269.pauliZMat`, `Papers.arxiv_2301_02269.pauliPlusMat`,
    `Papers.arxiv_2301_02269.pauliMinusMat`
  - `Papers.arxiv_2301_02269.sigmaX`, `Papers.arxiv_2301_02269.sigmaY`,
    `Papers.arxiv_2301_02269.sigmaZ`, `Papers.arxiv_2301_02269.sigmaPlus`,
    `Papers.arxiv_2301_02269.sigmaMinus`, `Papers.arxiv_2301_02269.projPlus`,
    `Papers.arxiv_2301_02269.projMinus`, `Papers.arxiv_2301_02269.qubitPhase`
  - `Papers.arxiv_2301_02269.coreTensorOp`, `Papers.arxiv_2301_02269.boundedSpinOp`,
    `Papers.arxiv_2301_02269.liftCorePMap`

## Source correspondence

Formalizes the state space, Fock basis, and Pauli operator setup of
`RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v2`):
- Appendix, `lines 351–360`: Pauli matrices `σ_x, σ_y, σ_z, σ_+, σ_-`, common Schwartz core
  `ℂ² ⊗ 𝓢(ℝ, ℂ)`, and Hilbert space `ℂ² ⊗ L²(ℝ, ℂ)`.
- Appendix, `lines 386, 412–418, 716`: qubit rotation `e^{i t ω σ_z / 2} σ_x e^{-i t ω σ_z / 2}`,
  canonical basis `e₁, e₂`, raising/lowering identities, and Fock states `Φ_{j,n} = e_j ⊗ φ_n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

/-! ### 1. Spin-Boson Hilbert Space, Qubit Basis, and Schwartz Core -/

/-- One-dimensional bosonic Hilbert space `L²(ℝ; ℂ)`. -/
abbrev L2C : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Two-level spin-boson Hilbert space `ℂ² ⊗ L²(ℝ; ℂ)`. -/
abbrev SpinBosonH : Type := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] L2C

/-- Algebraic Schwartz core `ℂ² ⊗ 𝓢(ℝ, ℂ)`. -/
abbrev SpinBosonCore : Type := EuclideanSpace ℂ (Fin 2) ⊗[ℂ] 𝓢(ℝ, ℂ)

/-- First canonical basis vector `e₁ = (1, 0)ᵀ` of `ℂ²`. -/
noncomputable def e₁ : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℂ)

/-- Second canonical basis vector `e₂ = (0, 1)ᵀ` of `ℂ²`. -/
noncomputable def e₂ : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single 1 (1 : ℂ)

private theorem e₁_def : e₁ = EuclideanSpace.single 0 (1 : ℂ) := by rfl

private theorem e₂_def : e₂ = EuclideanSpace.single 1 (1 : ℂ) := by rfl

@[simp] theorem e₁_apply_zero : e₁ 0 = 1 := by rw [e₁_def]; simp
@[simp] theorem e₁_apply_one : e₁ 1 = 0 := by rw [e₁_def]; simp
@[simp] theorem e₂_apply_zero : e₂ 0 = 0 := by rw [e₂_def]; simp
@[simp] theorem e₂_apply_one : e₂ 1 = 1 := by rw [e₂_def]; simp

/-- Coordinate decomposition `v = v 0 • e₁ + v 1 • e₂` in `ℂ²`. -/
theorem euclidean_fin2_decomp (v : EuclideanSpace ℂ (Fin 2)) :
    v = v 0 • e₁ + v 1 • e₂ := by
  ext i; fin_cases i <;> simp

private theorem inner_e₁_e₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
  rw [e₁_def, EuclideanSpace.inner_single_right]; simp

private theorem inner_e₂_e₂ : ⟪e₂, e₂⟫_ℂ = 1 := by
  rw [e₂_def, EuclideanSpace.inner_single_right]; simp

@[simp] theorem inner_e₁_e₂ : ⟪e₁, e₂⟫_ℂ = 0 := by
  rw [e₁_def, EuclideanSpace.inner_single_left]; simp

@[simp] theorem inner_e₂_e₁ : ⟪e₂, e₁⟫_ℂ = 0 := by
  rw [e₂_def, EuclideanSpace.inner_single_left]; simp

@[simp] theorem norm_e₁ : ‖e₁‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₁
  rw [inner_e₁_e₁] at h
  have h' : ((‖e₁‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by simpa using h.symm
  simpa using Complex.ofReal_injective h'

@[simp] theorem norm_e₂ : ‖e₂‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₂
  rw [inner_e₂_e₂] at h
  have h' : ((‖e₂‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by simpa using h.symm
  simpa using Complex.ofReal_injective h'

private noncomputable def tensorFinTwoProdEquiv (M : Type*) [AddCommGroup M] [Module ℂ M] :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] M ≃ₗ[ℂ] M × M :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun v ↦
          { toFun := fun x ↦ (v 0 • x, v 1 • x)
            map_add' := fun x y ↦ by simp [smul_add]
            map_smul' := fun c x ↦ by simp [smul_comm _ c] }
        map_add' := fun v w ↦ by ext x <;> simp [add_smul]
        map_smul' := fun c v ↦ by ext x <;> simp [smul_smul] })
    { toFun := fun p ↦ e₁ ⊗ₜ[ℂ] p.1 + e₂ ⊗ₜ[ℂ] p.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, TensorProduct.tmul_smul, smul_add]; rfl }
    (by ext p <;> simp [TensorProduct.lift.tmul])
    (by
      apply TensorProduct.ext'
      intro v x
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        TensorProduct.lift.tmul, LinearMap.id_apply]
      conv_rhs => rw [euclidean_fin2_decomp v, TensorProduct.add_tmul]
      simp [TensorProduct.smul_tmul'])

/-- Linear equivalence `ℂ² ⊗ 𝓢(ℝ, ℂ) ≃ₗ[ℂ] 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`. -/
noncomputable def coreProdEquiv : SpinBosonCore ≃ₗ[ℂ] 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) :=
  tensorFinTwoProdEquiv 𝓢(ℝ, ℂ)

@[simp]
theorem coreProdEquiv_tmul (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    coreProdEquiv (v ⊗ₜ[ℂ] ψ) = (v 0 • ψ, v 1 • ψ) := by rfl

@[simp]
theorem coreProdEquiv_symm_apply (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    coreProdEquiv.symm p = e₁ ⊗ₜ[ℂ] p.1 + e₂ ⊗ₜ[ℂ] p.2 := by rfl

/-- Canonical component decomposition `Ψ = e₁ ⊗ ψ₁ + e₂ ⊗ ψ₂` on `SpinBosonCore`. -/
theorem spinBosonCore_decomp (Ψ : SpinBosonCore) :
    Ψ = e₁ ⊗ₜ[ℂ] (coreProdEquiv Ψ).1 + e₂ ⊗ₜ[ℂ] (coreProdEquiv Ψ).2 :=
  (coreProdEquiv.symm_apply_apply Ψ).symm

/-- Isometric isomorphism `ℂ² ⊗ L²(ℝ; ℂ) ≃ₗᵢ[ℂ] WithLp 2 (L²(ℝ; ℂ) × L²(ℝ; ℂ))`. -/
noncomputable def spinBosonProdEquiv : SpinBosonH ≃ₗᵢ[ℂ] WithLp 2 (L2C × L2C) :=
  let e := (tensorFinTwoProdEquiv L2C).trans (WithLp.linearEquiv 2 ℂ (L2C × L2C)).symm
  { e with
    norm_map' := fun t ↦ by
      have hinner : ∀ u v : SpinBosonH, ⟪e u, e v⟫_ℂ = ⟪u, v⟫_ℂ := by
        intro u v
        refine TensorProduct.inductionOn (motive := fun u ↦ ⟪e u, e v⟫_ℂ = ⟪u, v⟫_ℂ) u
          (fun x₁ y₁ ↦ ?_)
          (fun u₁ u₂ hu₁ hu₂ ↦ by rw [map_add, inner_add_left, inner_add_left, hu₁, hu₂])
        refine TensorProduct.inductionOn
          (motive := fun v ↦ ⟪e (x₁ ⊗ₜ[ℂ] y₁), e v⟫_ℂ = ⟪x₁ ⊗ₜ[ℂ] y₁, v⟫_ℂ) v
          (fun x₂ y₂ ↦ ?_)
          (fun v₁ v₂ hv₁ hv₂ ↦ by rw [map_add, inner_add_right, inner_add_right, hv₁, hv₂])
        rw [WithLp.prod_inner_apply]
        change ⟪x₁ 0 • y₁, x₂ 0 • y₂⟫_ℂ + ⟪x₁ 1 • y₁, x₂ 1 • y₂⟫_ℂ =
          ⟪x₁ ⊗ₜ[ℂ] y₁, x₂ ⊗ₜ[ℂ] y₂⟫_ℂ
        rw [TensorProduct.inner_tmul, EuclideanSpace.inner_eq_star_dotProduct,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, starRingEnd_apply]
        ring
      have h := hinner t t
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e t),
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) t] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h) }

@[simp]
theorem spinBosonProdEquiv_tmul (v : EuclideanSpace ℂ (Fin 2)) (f : L2C) :
    spinBosonProdEquiv (v ⊗ₜ[ℂ] f) = WithLp.toLp 2 (v 0 • f, v 1 • f) := by rfl

@[simp]
theorem spinBosonProdEquiv_symm_apply (p : WithLp 2 (L2C × L2C)) :
    spinBosonProdEquiv.symm p = e₁ ⊗ₜ[ℂ] p.fst + e₂ ⊗ₜ[ℂ] p.snd := by rfl

/-- Canonical component decomposition `Ψ = e₁ ⊗ f₁ + e₂ ⊗ f₂` on `SpinBosonH`. -/
theorem spinBosonH_decomp (Ψ : SpinBosonH) :
    Ψ = e₁ ⊗ₜ[ℂ] (spinBosonProdEquiv Ψ).fst + e₂ ⊗ₜ[ℂ] (spinBosonProdEquiv Ψ).snd :=
  (spinBosonProdEquiv.symm_apply_apply Ψ).symm

/-- Completeness of the spin-boson Hilbert space `ℂ² ⊗ L²(ℝ; ℂ)`. -/
scoped instance instCompleteSpaceSpinBosonH : CompleteSpace SpinBosonH :=
  spinBosonProdEquiv.toIsometryEquiv.completeSpace

/-- Bounded real scalar multiplication on `SpinBosonH` (providing `ContinuousSMul ℝ SpinBosonH`). -/
scoped instance instIsBoundedSMulRealSpinBosonH : IsBoundedSMul ℝ SpinBosonH where
  dist_smul_pair' x y₁ y₂ := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero, ← smul_sub, ← algebraMap_smul ℂ,
      norm_smul, norm_algebraMap']
  dist_pair_smul' x₁ x₂ y := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero, ← sub_smul, ← algebraMap_smul ℂ,
      norm_smul, norm_algebraMap']

/-- Canonical `ℂ`-linear embedding `ℂ² ⊗ 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ² ⊗ L²(ℝ; ℂ)`. -/
noncomputable def coreToHilbert : SpinBosonCore →ₗ[ℂ] SpinBosonH :=
  TensorProduct.map LinearMap.id toL2CLM.toLinearMap

@[simp]
theorem coreToHilbert_tmul (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    coreToHilbert (v ⊗ₜ[ℂ] ψ) = v ⊗ₜ[ℂ] toL2CLM ψ := by rfl

theorem spinBosonProdEquiv_coreToHilbert (Ψ : SpinBosonCore) :
    spinBosonProdEquiv (coreToHilbert Ψ) =
      WithLp.toLp 2 (toL2CLM (coreProdEquiv Ψ).1, toL2CLM (coreProdEquiv Ψ).2) := by
  conv_lhs => rw [spinBosonCore_decomp Ψ, map_add, coreToHilbert_tmul, coreToHilbert_tmul,
    map_add, spinBosonProdEquiv_tmul, spinBosonProdEquiv_tmul]
  apply WithLp.ofLp_injective 2
  ext <;> simp

/-- Injectivity of `coreToHilbert : ℂ² ⊗ 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ² ⊗ L²(ℝ; ℂ)`. -/
theorem coreToHilbert_injective : Function.Injective coreToHilbert := by
  intro Ψ₁ Ψ₂ h
  apply coreProdEquiv.injective
  have hp := congrArg (WithLp.ofLp ∘ spinBosonProdEquiv) h
  simp only [Function.comp_apply, spinBosonProdEquiv_coreToHilbert, WithLp.ofLp_toLp,
    Prod.mk.injEq] at hp
  exact Prod.ext (toL2CLM_injective hp.1) (toL2CLM_injective hp.2)

/-- Density of `ℂ² ⊗ 𝓢(ℝ, ℂ)` in `ℂ² ⊗ L²(ℝ; ℂ)`. -/
theorem denseRange_coreToHilbert : DenseRange coreToHilbert := by
  rw [denseRange_iff_closure_range]
  ext Ψ
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨_, ⟨φ₁, rfl⟩, h₁⟩ := Metric.mem_closure_iff.mp
    (denseRange_toL2CLM.closure_range ▸ Set.mem_univ (spinBosonProdEquiv Ψ).fst) (ε / 2) hε2
  obtain ⟨_, ⟨φ₂, rfl⟩, h₂⟩ := Metric.mem_closure_iff.mp
    (denseRange_toL2CLM.closure_range ▸ Set.mem_univ (spinBosonProdEquiv Ψ).snd) (ε / 2) hε2
  refine ⟨coreToHilbert (e₁ ⊗ₜ[ℂ] φ₁ + e₂ ⊗ₜ[ℂ] φ₂), ⟨_, rfl⟩, ?_⟩
  rw [dist_eq_norm, spinBosonH_decomp Ψ, map_add, coreToHilbert_tmul, coreToHilbert_tmul,
    show (e₁ ⊗ₜ[ℂ] (spinBosonProdEquiv Ψ).fst + e₂ ⊗ₜ[ℂ] (spinBosonProdEquiv Ψ).snd) -
        (e₁ ⊗ₜ[ℂ] toL2CLM φ₁ + e₂ ⊗ₜ[ℂ] toL2CLM φ₂) =
      e₁ ⊗ₜ[ℂ] ((spinBosonProdEquiv Ψ).fst - toL2CLM φ₁) +
        e₂ ⊗ₜ[ℂ] ((spinBosonProdEquiv Ψ).snd - toL2CLM φ₂) by
      rw [TensorProduct.tmul_sub, TensorProduct.tmul_sub]; abel]
  calc ‖e₁ ⊗ₜ[ℂ] ((spinBosonProdEquiv Ψ).fst - toL2CLM φ₁) +
          e₂ ⊗ₜ[ℂ] ((spinBosonProdEquiv Ψ).snd - toL2CLM φ₂)‖
      ≤ ‖e₁ ⊗ₜ[ℂ] ((spinBosonProdEquiv Ψ).fst - toL2CLM φ₁)‖ +
          ‖e₂ ⊗ₜ[ℂ] ((spinBosonProdEquiv Ψ).snd - toL2CLM φ₂)‖ := norm_add_le _ _
    _ = ‖(spinBosonProdEquiv Ψ).fst - toL2CLM φ₁‖ +
          ‖(spinBosonProdEquiv Ψ).snd - toL2CLM φ₂‖ := by
        rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, norm_e₁, norm_e₂, one_mul, one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using h₁)
        (by simpa [dist_eq_norm] using h₂)
    _ = ε := add_halves ε

/-- The dense Schwartz core subspace `ℂ² ⊗ 𝓢(ℝ, ℂ) ⊆ ℂ² ⊗ L²(ℝ; ℂ)`. -/
@[expose] noncomputable def schwartzCore : Submodule ℂ SpinBosonH :=
  LinearMap.range coreToHilbert

/-- Definitional unfolding of `schwartzCore`. -/
theorem schwartzCore_def : schwartzCore = LinearMap.range coreToHilbert := by rfl

@[simp]
theorem mem_schwartzCore_iff (Ψ : SpinBosonH) :
    Ψ ∈ schwartzCore ↔ ∃ Φ : SpinBosonCore, coreToHilbert Φ = Ψ := Iff.rfl

theorem coreToHilbert_mem_schwartzCore (Φ : SpinBosonCore) :
    coreToHilbert Φ ∈ schwartzCore := ⟨Φ, rfl⟩

/-- `ℂ² ⊗ 𝓢(ℝ, ℂ)` is dense in `ℂ² ⊗ L²(ℝ; ℂ)`. -/
theorem dense_schwartzCore : Dense (schwartzCore : Set SpinBosonH) := by
  rw [schwartzCore_def, LinearMap.coe_range]
  exact denseRange_coreToHilbert

/-- Fock basis element `e_j ⊗ φ_n` inside `SpinBosonCore`. -/
noncomputable def fockCore (j : Fin 2) (n : ℕ) : SpinBosonCore :=
  EuclideanSpace.single j (1 : ℂ) ⊗ₜ[ℂ] hermiteSchwartzC n

/-- Definitional unfolding of `fockCore`. -/
theorem fockCore_def (j : Fin 2) (n : ℕ) :
    fockCore j n = EuclideanSpace.single j (1 : ℂ) ⊗ₜ[ℂ] hermiteSchwartzC n := by rfl

/-- Normalized spin-boson Fock state `Φ_{j,n} = e_j ⊗ φ_n` in `ℂ² ⊗ L²(ℝ; ℂ)`. -/
noncomputable def fockState (j : Fin 2) (n : ℕ) : SpinBosonH :=
  EuclideanSpace.single j (1 : ℂ) ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n

/-- Definitional unfolding of `fockState`. -/
theorem fockState_def (j : Fin 2) (n : ℕ) :
    fockState j n = EuclideanSpace.single j (1 : ℂ) ⊗ₜ[ℂ] TauCeti.hermiteFunctionLp ℂ n := by rfl

@[simp]
theorem coreToHilbert_fockCore (j : Fin 2) (n : ℕ) :
    coreToHilbert (fockCore j n) = fockState j n := by
  rw [fockCore_def, fockState_def, coreToHilbert_tmul, toL2CLM_hermiteSchwartzC]

theorem fockState_mem_schwartzCore (j : Fin 2) (n : ℕ) :
    fockState j n ∈ schwartzCore := ⟨fockCore j n, coreToHilbert_fockCore j n⟩

@[simp]
theorem norm_fockState (j : Fin 2) (n : ℕ) : ‖fockState j n‖ = 1 := by
  have hsingle : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by
    simp
  rw [fockState_def, TensorProduct.norm_tmul, hsingle, TauCeti.norm_hermiteFunctionLp, one_mul]

/-- Orthonormality of the spin-boson Fock family `(j, n) ↦ Φ_{j,n}`. -/
theorem orthonormal_fockState :
    Orthonormal ℂ (fun p : Fin 2 × ℕ ↦ fockState p.1 p.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨j₁, n₁⟩ ⟨j₂, n₂⟩
  rw [fockState_def, fockState_def, TensorProduct.inner_tmul,
    EuclideanSpace.inner_single_left, TauCeti.inner_hermiteFunctionLp]
  by_cases hj : j₁ = j₂ <;> by_cases hn : n₁ = n₂
  · subst hj; subst hn; simp
  · subst hj; simp [hn]
  · subst hn; simp [hj]
  · simp [hj, hn]

/-- Orthonormal Hilbert basis `(j, n) ↦ e_j ⊗ φ_n` of `ℂ² ⊗ L²(ℝ; ℂ)`. -/
noncomputable def fockHilbertBasis : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockState <| by
    rw [Submodule.eq_bot_iff]
    intro Ψ hΨ
    have horth : ∀ (j : Fin 2) (n : ℕ), ⟪fockState j n, Ψ⟫_ℂ = 0 := by
      intro j n
      have h0 : ⟪Ψ, fockState j n⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hΨ _ (Submodule.subset_span ⟨(j, n), rfl⟩)
      rw [← inner_conj_symm (𝕜 := ℂ) (fockState j n) Ψ, h0, map_zero]
    apply spinBosonProdEquiv.injective
    rw [map_zero]
    apply WithLp.ofLp_injective 2
    ext1
    · apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
      simp only [WithLp.ofLp_zero, Prod.fst_zero, map_zero]
      ext n
      rw [lp.coeFn_zero, Pi.zero_apply, TauCeti.hermiteHilbertBasis_repr_apply]
      have h0 := horth 0 n
      rw [← spinBosonProdEquiv.inner_map_map, fockState_def, spinBosonProdEquiv_tmul,
        WithLp.prod_inner_apply] at h0
      simpa using h0
    · apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
      simp only [WithLp.ofLp_zero, Prod.snd_zero, map_zero]
      ext n
      rw [lp.coeFn_zero, Pi.zero_apply, TauCeti.hermiteHilbertBasis_repr_apply]
      have h1 := horth 1 n
      rw [← spinBosonProdEquiv.inner_map_map, fockState_def, spinBosonProdEquiv_tmul,
        WithLp.prod_inner_apply] at h1
      simpa using h1

@[simp]
theorem coe_fockHilbertBasis :
    ⇑fockHilbertBasis = fun p : Fin 2 × ℕ ↦ fockState p.1 p.2 := by
  ext p
  exact HilbertBasis.coe_mkOfOrthogonalEqBot (v := fun p : Fin 2 × ℕ ↦ fockState p.1 p.2)
    orthonormal_fockState _ ▸ rfl

@[simp]
theorem fockHilbertBasis_repr_apply (Ψ : SpinBosonH) (p : Fin 2 × ℕ) :
    fockHilbertBasis.repr Ψ p = ⟪fockState p.1 p.2, Ψ⟫_ℂ := by
  rw [fockHilbertBasis.repr_apply_apply, coe_fockHilbertBasis]

/-! ### 2. Pauli Matrices, Qubit Phase Rotation, and Core Tensor Lift -/

/-- Pauli `σ_x` matrix `[[0, 1], [1, 0]]` via `TauCeti.pauli`. -/
noncomputable def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Pauli `σ_y` matrix `[[0, -i], [i, 0]]` via `TauCeti.pauli`. -/
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Pauli `σ_z` matrix `[[1, 0], [0, -1]]` via `TauCeti.pauli`. -/
noncomputable def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Raising matrix `σ_+ = [[0, 1], [0, 0]]`. -/
def pauliPlusMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]

/-- Lowering matrix `σ_- = [[0, 0], [1, 0]]`. -/
def pauliMinusMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]

/-- Continuous linear Pauli operator `σ_x` on `ℂ²`. -/
noncomputable def sigmaX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliXMat

/-- Continuous linear Pauli operator `σ_y` on `ℂ²`. -/
noncomputable def sigmaY : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliYMat

/-- Continuous linear Pauli operator `σ_z` on `ℂ²`. -/
noncomputable def sigmaZ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZMat

/-- Qubit raising operator `σ_+` on `ℂ²`. -/
noncomputable def sigmaPlus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliPlusMat

/-- Qubit lowering operator `σ_-` on `ℂ²`. -/
noncomputable def sigmaMinus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliMinusMat

/-- Excited-state projector `P_+ = σ_+ σ_-` on `ℂ²`. -/
noncomputable def projPlus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  sigmaPlus.comp sigmaMinus

/-- Ground-state projector `P_- = σ_- σ_+` on `ℂ²`. -/
noncomputable def projMinus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  sigmaMinus.comp sigmaPlus

/-- Qubit `σ_z`-phase operator `exp(-i θ σ_z / 2)` on `ℂ²`. -/
noncomputable def qubitPhase (θ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (Matrix.of ![![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))), 0],
      ![0, Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]])

theorem projPlus_def : projPlus = sigmaPlus.comp sigmaMinus := by rfl
theorem projMinus_def : projMinus = sigmaMinus.comp sigmaPlus := by rfl

private theorem toEuclideanCLM_apply_coord (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v i = M i 0 * v 0 + M i 1 * v 1 := by
  change (WithLp.toLp 2 (M.mulVec v.ofLp)) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem sigmaX_e₁ : sigmaX e₁ = e₂ := by
  ext i; rw [sigmaX, toEuclideanCLM_apply_coord, pauliXMat, TauCeti.pauli_apply]
  fin_cases i <;> simp

@[simp] theorem sigmaX_e₂ : sigmaX e₂ = e₁ := by
  ext i; rw [sigmaX, toEuclideanCLM_apply_coord, pauliXMat, TauCeti.pauli_apply]
  fin_cases i <;> simp

@[simp] theorem sigmaY_e₁ : sigmaY e₁ = Complex.I • e₂ := by
  ext i; rw [sigmaY, toEuclideanCLM_apply_coord, pauliYMat, TauCeti.pauli_apply]
  fin_cases i <;> simp

@[simp] theorem sigmaY_e₂ : sigmaY e₂ = -(Complex.I • e₁) := by
  ext i; rw [sigmaY, toEuclideanCLM_apply_coord, pauliYMat, TauCeti.pauli_apply]
  fin_cases i <;> simp

@[simp] theorem sigmaZ_e₁ : sigmaZ e₁ = e₁ := by
  ext i; rw [sigmaZ, toEuclideanCLM_apply_coord, pauliZMat, TauCeti.pauli_apply]
  fin_cases i <;> simp

@[simp] theorem sigmaZ_e₂ : sigmaZ e₂ = -e₂ := by
  ext i; rw [sigmaZ, toEuclideanCLM_apply_coord, pauliZMat, TauCeti.pauli_apply]
  fin_cases i <;> simp

@[simp] theorem sigmaPlus_e₁ : sigmaPlus e₁ = 0 := by
  ext i; rw [sigmaPlus, toEuclideanCLM_apply_coord, pauliPlusMat]; fin_cases i <;> simp

@[simp] theorem sigmaPlus_e₂ : sigmaPlus e₂ = e₁ := by
  ext i; rw [sigmaPlus, toEuclideanCLM_apply_coord, pauliPlusMat]; fin_cases i <;> simp

@[simp] theorem sigmaMinus_e₁ : sigmaMinus e₁ = e₂ := by
  ext i; rw [sigmaMinus, toEuclideanCLM_apply_coord, pauliMinusMat]; fin_cases i <;> simp

@[simp] theorem sigmaMinus_e₂ : sigmaMinus e₂ = 0 := by
  ext i; rw [sigmaMinus, toEuclideanCLM_apply_coord, pauliMinusMat]; fin_cases i <;> simp

@[simp] theorem projPlus_e₁ : projPlus e₁ = e₁ := by change sigmaPlus (sigmaMinus e₁) = e₁; simp
@[simp] theorem projPlus_e₂ : projPlus e₂ = 0 := by change sigmaPlus (sigmaMinus e₂) = 0; simp
@[simp] theorem projMinus_e₁ : projMinus e₁ = 0 := by change sigmaMinus (sigmaPlus e₁) = 0; simp
@[simp] theorem projMinus_e₂ : projMinus e₂ = e₂ := by change sigmaMinus (sigmaPlus e₂) = e₂; simp

@[simp] theorem qubitPhase_e₁ (θ : ℝ) :
    qubitPhase θ e₁ = Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) • e₁ := by
  ext i; rw [qubitPhase, toEuclideanCLM_apply_coord]; fin_cases i <;> simp

@[simp] theorem qubitPhase_e₂ (θ : ℝ) :
    qubitPhase θ e₂ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • e₂ := by
  ext i; rw [qubitPhase, toEuclideanCLM_apply_coord]; fin_cases i <;> simp

/-- Extensionality of continuous linear operators on `ℂ²` via `e₁` and `e₂`. -/
theorem clm_fin2_ext {A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (h1 : A e₁ = B e₁) (h2 : A e₂ = B e₂) : A = B := by
  ext v i
  have hv : A v = B v := by
    rw [euclidean_fin2_decomp v, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h2]
  rw [hv]

theorem sigmaPlus_add_sigmaMinus : sigmaPlus + sigmaMinus = sigmaX :=
  clm_fin2_ext (by simp) (by simp)

theorem projPlus_add_projMinus :
    projPlus + projMinus = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) :=
  clm_fin2_ext (by simp) (by simp)

theorem sigmaZ_eq_projPlus_sub_projMinus : sigmaZ = projPlus - projMinus :=
  clm_fin2_ext (by simp) (by simp)

/-- Qubit rotation identity `e^{i θ σ_z / 2} σ_x e^{-i θ σ_z / 2} = cos θ σ_x - sin θ σ_y`. -/
theorem qubitPhase_neg_comp_sigmaX_comp (θ : ℝ) :
    (qubitPhase (-θ)).comp (sigmaX.comp (qubitPhase θ)) =
      (Real.cos θ : ℂ) • sigmaX - (Real.sin θ : ℂ) • sigmaY := by
  apply clm_fin2_ext
  · simp only [comp_apply, sub_apply, smul_apply, qubitPhase_e₁, map_smul, sigmaX_e₁,
      qubitPhase_e₂, sigmaY_e₁, smul_smul]
    rw [← sub_smul, ← Complex.exp_add,
      show -(Complex.I * ((θ / 2 : ℝ) : ℂ)) + Complex.I * ((-θ / 2 : ℝ) : ℂ) =
        ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    congr 1
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · simp only [comp_apply, sub_apply, smul_apply, qubitPhase_e₂, map_smul, sigmaX_e₂,
      qubitPhase_e₁, sigmaY_e₂, smul_neg, sub_neg_eq_add, smul_smul]
    rw [← add_smul, ← Complex.exp_add,
      show Complex.I * ((θ / 2 : ℝ) : ℂ) + -(Complex.I * ((-θ / 2 : ℝ) : ℂ)) =
        (θ : ℂ) * Complex.I by push_cast; ring]
    congr 1
    simpa using Complex.exp_mul_I (θ : ℂ)

@[simp]
theorem adjoint_sigmaX : ContinuousLinearMap.adjoint sigmaX = sigmaX := by
  apply clm_fin2_ext <;> apply ext_inner_left ℂ <;> intro u <;>
    rw [euclidean_fin2_decomp u, ContinuousLinearMap.adjoint_inner_right] <;>
    simp [inner_add_left, inner_smul_left]

@[simp]
theorem adjoint_sigmaY : ContinuousLinearMap.adjoint sigmaY = sigmaY := by
  apply clm_fin2_ext <;> apply ext_inner_left ℂ <;> intro u <;>
    rw [euclidean_fin2_decomp u, ContinuousLinearMap.adjoint_inner_right] <;>
    simp [inner_add_left, inner_smul_left, inner_neg_left, inner_smul_right, inner_neg_right] <;>
    ring

@[simp]
theorem adjoint_sigmaZ : ContinuousLinearMap.adjoint sigmaZ = sigmaZ := by
  apply clm_fin2_ext <;> apply ext_inner_left ℂ <;> intro u <;>
    rw [euclidean_fin2_decomp u, ContinuousLinearMap.adjoint_inner_right] <;>
    simp [inner_add_left, inner_smul_left]

@[simp]
theorem adjoint_sigmaPlus : ContinuousLinearMap.adjoint sigmaPlus = sigmaMinus := by
  apply clm_fin2_ext <;> apply ext_inner_left ℂ <;> intro u <;>
    rw [euclidean_fin2_decomp u, ContinuousLinearMap.adjoint_inner_right] <;>
    simp [inner_add_left, inner_smul_left]

@[simp]
theorem adjoint_sigmaMinus : ContinuousLinearMap.adjoint sigmaMinus = sigmaPlus := by
  rw [← adjoint_sigmaPlus, ContinuousLinearMap.adjoint_adjoint]

/-- Tensor product of a qubit operator on `ℂ²` and a Schwartz operator on `𝓢(ℝ, ℂ)`. -/
noncomputable def coreTensorOp
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) : SpinBosonCore →ₗ[ℂ] SpinBosonCore :=
  TensorProduct.map A.toLinearMap B.toLinearMap

@[simp]
theorem coreTensorOp_tmul
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (B : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (v : EuclideanSpace ℂ (Fin 2)) (ψ : 𝓢(ℝ, ℂ)) :
    coreTensorOp A B (v ⊗ₜ[ℂ] ψ) = A v ⊗ₜ[ℂ] B ψ := by rfl

/-- Bounded operator `A ⊗ I` on `ℂ² ⊗ L²(ℝ; ℂ)`. -/
noncomputable def boundedSpinOp
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    SpinBosonH →L[ℂ] SpinBosonH :=
  A.rTensor L2C

@[simp]
theorem boundedSpinOp_tmul
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (v : EuclideanSpace ℂ (Fin 2)) (f : L2C) :
    boundedSpinOp A (v ⊗ₜ[ℂ] f) = A v ⊗ₜ[ℂ] f := by rfl

theorem boundedSpinOp_coreToHilbert
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (Φ : SpinBosonCore) :
    boundedSpinOp A (coreToHilbert Φ) =
      coreToHilbert (coreTensorOp A (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) Φ) := by
  refine TensorProduct.inductionOn
    (motive := fun Φ ↦ boundedSpinOp A (coreToHilbert Φ) =
      coreToHilbert (coreTensorOp A (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) Φ)) Φ
    (fun v ψ ↦ by simp)
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, map_add, map_add])

@[simp]
theorem adjoint_boundedSpinOp
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ContinuousLinearMap.adjoint (boundedSpinOp A) =
      boundedSpinOp (ContinuousLinearMap.adjoint A) := by
  ext Ψ
  apply ext_inner_left ℂ
  intro Ξ
  rw [ContinuousLinearMap.adjoint_inner_right]
  refine TensorProduct.inductionOn
    (motive := fun Ξ ↦ ⟪(boundedSpinOp A) Ξ, Ψ⟫_ℂ =
      ⟪Ξ, boundedSpinOp (ContinuousLinearMap.adjoint A) Ψ⟫_ℂ) Ξ
    (fun u f ↦ ?_)
    (fun x₁ x₂ h₁ h₂ ↦ by rw [map_add, inner_add_left, inner_add_left, h₁, h₂])
  refine TensorProduct.inductionOn
    (motive := fun Ψ ↦ ⟪(boundedSpinOp A) (u ⊗ₜ[ℂ] f), Ψ⟫_ℂ =
      ⟪u ⊗ₜ[ℂ] f, boundedSpinOp (ContinuousLinearMap.adjoint A) Ψ⟫_ℂ) Ψ
    (fun v g ↦ ?_)
    (fun y₁ y₂ h₁ h₂ ↦ by rw [map_add, inner_add_right, inner_add_right, h₁, h₂])
  rw [boundedSpinOp_tmul, boundedSpinOp_tmul, TensorProduct.inner_tmul,
    TensorProduct.inner_tmul, ← ContinuousLinearMap.adjoint_inner_right]

/-- Lifts a linear endomorphism of `SpinBosonCore` across `coreToHilbert` to a densely-defined
`LinearPMap` on `SpinBosonH` with domain `schwartzCore`. -/
@[expose] noncomputable def liftCorePMap (T : SpinBosonCore →ₗ[ℂ] SpinBosonCore) :
    SpinBosonH →ₗ.[ℂ] SpinBosonH where
  domain := schwartzCore
  toFun :=
    let eqv := LinearEquiv.ofInjective coreToHilbert coreToHilbert_injective
    (coreToHilbert.comp T).comp eqv.symm.toLinearMap

@[simp]
theorem liftCorePMap_domain (T : SpinBosonCore →ₗ[ℂ] SpinBosonCore) :
    (liftCorePMap T).domain = schwartzCore := by rfl

@[simp]
theorem liftCorePMap_coreToHilbert (T : SpinBosonCore →ₗ[ℂ] SpinBosonCore) (Φ : SpinBosonCore) :
    liftCorePMap T ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ =
      coreToHilbert (T Φ) := by
  change coreToHilbert (T ((LinearEquiv.ofInjective coreToHilbert coreToHilbert_injective).symm
    ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)) = coreToHilbert (T Φ)
  congr 2
  exact (LinearEquiv.ofInjective coreToHilbert coreToHilbert_injective).symm_apply_apply Φ

end Papers.arxiv_2301_02269
