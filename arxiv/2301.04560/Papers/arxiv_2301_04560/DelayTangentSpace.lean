module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joar Axås, George Haller, "Model reduction
   for nonlinearizable dynamics via delay-embedded spectral submanifolds", arXiv:2301.04560
   (v1), https://arxiv.org/abs/2301.04560. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04560.VandermondeAlgebra
public import Papers.arxiv_2301_04560.FlowLinearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Delay-Embedded Tangent Spaces and Observability Obstructions (`arXiv:2301.04560v1`)

This module formalizes the tangent-space geometry of delay-embedded spectral submanifolds from
Joar Axås and George Haller, *Model reduction for nonlinearizable dynamics via delay-embedded
spectral submanifolds* (`arXiv:2301.04560v1`, Section 3.1, Section 3.2, and Appendix A.1/A.3):

1. **Complexification image & dimension bridges**: functoriality
   `complexifySubmodule (W.map L) = (complexifySubmodule W).map (complexifyLin L)`, real-to-complex
   finrank bound `Module.finrank ℂ (complexifySubmodule W) ≤ Module.finrank ℝ W`, injectivity
   transfer from complexified range to real differentials, and identification of
   `complexifySubmodule (W.map L)` with `LinearMap.range T.mulVecLin` on eigenvector spans.
2. **Differential of the scalar delay sampling map (`\label{sec:tangentproof}`, Eq. (24))**:
   Fréchet derivative `hasFDerivAt_delaySamplingMap_zero`, modal eigenvector formula
   `complexifyLin (fderiv ℝ (delaySamplingMap μ Φ τ) 0) e_k = c_k * V_{·, k}`, and Vandermonde
   column-space identification under `IsGenericScalarObservable`.
3. **Theorem 1 (`\label{thm:tangent}`, Eq. (10))**: local `C^k` submanifold chart existence for
   the delay-embedded manifold `Mtilde = delaySamplingMap μ Φ τ '' (c.φ '' U)` near
   `delayFixedPoint p (μ 0)` (proved directly via the inverse function theorem without assuming
   Takens's embedding theorem as an axiom) and exact tangent-space identity
   `complexifySubmodule (Dynamics.geomTangentSubspace 1 Mtilde q) = LinearMap.range V.mulVecLin`,
   together with an end-to-end corollary starting directly from a `C^k` vector field `v`
   satisfying `IsAutonomousSystemVectorField v A g`.
4. **Remark 1**: obstruction under non-generic observables (`c_k = 0`),
   proving that `fderiv ℝ (delaySamplingMap μ Φ τ ∘ c.φ) 0` fails to be injective, the image
   tangent dimension drops strictly below `d`, and no `d`-dimensional `C¹` submanifold chart with
   parametrization `delaySamplingMap μ Φ τ ∘ c.φ` exists.
5. **Theorem 3 (`\label{thm:multidim}`, Eq. (12)) & mode-shape rescaling**: flattened
multidimensional delay embedding
   `flatMultiDelaySamplingMap`, Khatri–Rao tangent space
   `LinearMap.range (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVecLin`
   under either Vandermonde or mode-shape rank hypotheses, and invariance under nonzero modal
   rescaling `Ehat.col k = c k • (modalObsJacobian μ e).col k`.

## Main declarations

* `Papers.arxiv_2301_04560.complexifySubmodule_map`,
  `Papers.arxiv_2301_04560.finrank_complexifySubmodule_le`,
  `Papers.arxiv_2301_04560.injective_of_complexifySubmodule_range_eq`: complexification image
  and dimension-rank bridges.
* `Papers.arxiv_2301_04560.hasFDerivAt_delaySamplingMap_zero`,
  `Papers.arxiv_2301_04560.complexifyLin_fderiv_delaySamplingMap_eigenvector`,
  `Papers.arxiv_2301_04560.complexifySubmodule_map_fderiv_delaySamplingMap`: differential and
  Vandermonde range formulas for `delaySamplingMap` at the equilibrium.
* `Papers.arxiv_2301_04560.injective_fderiv_delaySamplingMap_comp_chart`,
  `Papers.arxiv_2301_04560.thm_tangent`, `Papers.arxiv_2301_04560.thm_tangent_of_vectorField`:
  Theorem 1 for scalar delay embeddings.
* `Papers.arxiv_2301_04560.not_injective_fderiv_delaySamplingMap_comp_chart_of_orthogonal`:
  Remark 1 non-genericity obstruction.
* `Papers.arxiv_2301_04560.flatMultiDelaySamplingMap`, `Papers.arxiv_2301_04560.flatKhatriRao`,
  `Papers.arxiv_2301_04560.thm_multidim`,
  `Papers.arxiv_2301_04560.thm_multidim_of_modeShapes`,
  `Papers.arxiv_2301_04560.thm_multidim_modeShapes`: Theorem 3 and
  mode-shape rescaling.

## Source correspondence

* `delaypaper.tex`:
  - Section 3.1, Theorem 1, Eq. (10): `thm_tangent`, `thm_tangent_of_vectorField`.
  - Section 3.1, Remark 1:
    `not_injective_fderiv_delaySamplingMap_comp_chart_of_orthogonal`.
  - Section 3.1, Theorem 3, Eq. (12):
    `flatMultiDelaySamplingMap`, `flatKhatriRao`, `thm_multidim`, `thm_multidim_of_modeShapes`.
  - Section 3.2, Eq. (15)–(16): `thm_multidim_modeShapes`.
  - Appendix A.1 & Appendix A.3:
    `hasFDerivAt_delaySamplingMap_zero`, `complexifyLin_fderiv_delaySamplingMap_eigenvector`,
    `complexifySubmodule_map_fderiv_delaySamplingMap`.
-/

public section

namespace Papers.arxiv_2301_04560

open Filter Matrix Set Topology
open scoped NNReal

/-! ### 1. Complexification Image and Dimension Bridges -/

section ComplexificationImage

/-- Complexification commutes with pushing a real subspace forward along an `ℝ`-linear map. -/
theorem complexifySubmodule_map {m p : ℕ} (W : Submodule ℝ (Fin m → ℝ))
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    complexifySubmodule (W.map L) = (complexifySubmodule W).map (complexifyLin L) := by
  rw [complexifySubmodule_def, Submodule.map_coe, ← Set.image_comp,
    complexifySubmodule_def, Submodule.map_span, ← Set.image_comp]
  congr 1
  exact Set.image_congr fun x _ ↦ (complexifyLin_realToComplex L x).symm

/-- The complex dimension of `complexifySubmodule W` is bounded above by the real dimension of
`W`. -/
theorem finrank_complexifySubmodule_le {m : ℕ} (W : Submodule ℝ (Fin m → ℝ)) :
    Module.finrank ℂ (complexifySubmodule W) ≤ Module.finrank ℝ W := by
  let b := Module.finBasis ℝ W
  have hle : complexifySubmodule W ≤
      Submodule.span ℂ (Set.range fun i : Fin (Module.finrank ℝ W) ↦ realToComplex m (b i).1) := by
    rw [complexifySubmodule_def, Submodule.span_le]
    rintro y ⟨x, hx, rfl⟩
    have hx_sum : (⟨x, hx⟩ : W) = ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr ⟨x, hx⟩).symm
    have hx_val : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hx_sum
    have hsmul : ∀ (r : ℝ) (u : Fin m → ℝ),
        realToComplex m (r • u) = (r : ℂ) • realToComplex m u := by
      intro r u
      ext j
      simp
    have hrtc : realToComplex m x =
        ∑ i, (b.repr ⟨x, hx⟩ i : ℂ) • realToComplex m (b i).1 := by
      calc
        realToComplex m x = realToComplex m (∑ i, b.repr ⟨x, hx⟩ i • (b i).1) :=
          congrArg (realToComplex m) hx_val
        _ = ∑ i, (b.repr ⟨x, hx⟩ i : ℂ) • realToComplex m (b i).1 := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact hsmul (b.repr ⟨x, hx⟩ i) (b i).1
    rw [hrtc]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  calc
    Module.finrank ℂ (complexifySubmodule W)
        ≤ Module.finrank ℂ
            (Submodule.span ℂ
              (Set.range fun i : Fin (Module.finrank ℝ W) ↦ realToComplex m (b i).1)) :=
          Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank ℝ W)) := finrank_range_le_card _
    _ = Module.finrank ℝ W := Fintype.card_fin _

/-- If `complexifySubmodule (LinearMap.range L)` equals `LinearMap.range M.mulVecLin` for an
`m × d` complex matrix `M` with injective `mulVec`, then `L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)` is
injective. -/
theorem injective_of_complexifySubmodule_range_eq {d m : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (M : Matrix (Fin m) (Fin d) ℂ)
    (hM : Function.Injective M.mulVec)
    (hRange : complexifySubmodule (LinearMap.range L) = LinearMap.range M.mulVecLin) :
    Function.Injective L := by
  have hM_lin : Function.Injective M.mulVecLin := hM
  have hfin_M : Module.finrank ℂ (LinearMap.range M.mulVecLin) = d := by
    rw [LinearMap.finrank_range_of_inj hM_lin, Module.finrank_pi, Fintype.card_fin]
  have hfin_cpx : Module.finrank ℂ (complexifySubmodule (LinearMap.range L)) = d := by
    rw [hRange, hfin_M]
  have hle_d : d ≤ Module.finrank ℝ (LinearMap.range L) := by
    calc
      d = Module.finrank ℂ (complexifySubmodule (LinearMap.range L)) := hfin_cpx.symm
      _ ≤ Module.finrank ℝ (LinearMap.range L) :=
          finrank_complexifySubmodule_le (LinearMap.range L)
  have hge_d : Module.finrank ℝ (LinearMap.range L) ≤ d := by
    rw [LinearMap.range_eq_map]
    calc
      Module.finrank ℝ ((⊤ : Submodule ℝ (Fin d → ℝ)).map L)
          ≤ Module.finrank ℝ (⊤ : Submodule ℝ (Fin d → ℝ)) := Submodule.finrank_map_le L ⊤
      _ = Module.finrank ℝ (Fin d → ℝ) := finrank_top ℝ (Fin d → ℝ)
      _ = d := by rw [Module.finrank_pi, Fintype.card_fin]
  have hfin_range : Module.finrank ℝ (LinearMap.range L) = d := le_antisymm hge_d hle_d
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [hfin_range, Module.finrank_pi, Fintype.card_fin] at hrk
  have hker0 : Module.finrank ℝ (LinearMap.ker L) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

/-- If `complexifySubmodule W` is spanned by complex vectors `e_0, ..., e_{d-1}` and
`complexifyLin L (e k) = T.col k` for all `k`, then `complexifySubmodule (W.map L)` equals
`LinearMap.range T.mulVecLin`. -/
theorem complexifySubmodule_map_eq_range_mulVecLin {n d m : ℕ}
    (W : Submodule ℝ (Fin n → ℝ)) (e : Fin d → (Fin n → ℂ))
    (hW : complexifySubmodule W = Submodule.span ℂ (Set.range e))
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (T : Matrix (Fin m) (Fin d) ℂ)
    (hL : ∀ k : Fin d, complexifyLin L (e k) = T.col k) :
    complexifySubmodule (W.map L) = LinearMap.range T.mulVecLin := by
  rw [complexifySubmodule_map, hW, Submodule.map_span, ← Set.range_comp]
  have hcomp : (⇑(complexifyLin L) ∘ e) = T.col := funext hL
  rw [hcomp]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k (1 : ℂ), ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]
  · rintro _ ⟨z, rfl⟩
    have hsum : T *ᵥ z = ∑ k : Fin d, z k • T.col k := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (z k) (Submodule.subset_span ⟨k, rfl⟩)

end ComplexificationImage

/-! ### 2. Differential of the Scalar Delay Sampling Map at the Equilibrium -/

section ScalarDelayDifferential

/-- Fréchet derivative of `delaySamplingMap μ Φ τ` at the fixed point `0`. -/
theorem hasFDerivAt_delaySamplingMap_zero {n p : ℕ} {μ : (Fin n → ℝ) → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0) :
    HasFDerivAt (delaySamplingMap (p := p) μ Φ τ)
      (ContinuousLinearMap.pi fun j : Fin p ↦
        (fderiv ℝ μ 0).comp (fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)) 0 := by
  have hpi :
      HasFDerivAt (fun x (j : Fin p) ↦ μ (Φ (((j : ℕ) : ℝ) * τ) x))
        (ContinuousLinearMap.pi fun j : Fin p ↦
          (fderiv ℝ μ 0).comp (fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)) 0 := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    have hμ_at : HasFDerivAt μ (fderiv ℝ μ 0) (Φ (((j : ℕ) : ℝ) * τ) 0) :=
      (hfix _).symm ▸ hμ.hasFDerivAt
    exact hμ_at.comp 0 (hΦ j).hasFDerivAt
  have heq : (fun x (j : Fin p) ↦ μ (Φ (((j : ℕ) : ℝ) * τ) x)) =
      delaySamplingMap (p := p) μ Φ τ := by
    ext x j
    simp
  rwa [heq] at hpi

/-- Differentiability of `delaySamplingMap μ Φ τ` at `0`. -/
theorem differentiableAt_delaySamplingMap_zero {n p : ℕ} {μ : (Fin n → ℝ) → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0) :
    DifferentiableAt ℝ (delaySamplingMap (p := p) μ Φ τ) 0 :=
  (hasFDerivAt_delaySamplingMap_zero hμ hfix hΦ).differentiableAt

/-- Componentwise evaluation of `fderiv ℝ (delaySamplingMap μ Φ τ) 0`. -/
theorem fderiv_delaySamplingMap_zero_apply {n p : ℕ} {μ : (Fin n → ℝ) → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (w : Fin n → ℝ) (j : Fin p) :
    fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0 w j =
      fderiv ℝ μ 0 (fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 w) := by
  rw [(hasFDerivAt_delaySamplingMap_zero hμ hfix hΦ).fderiv, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply]

/-- Action of `complexifyLin (fderiv ℝ (delaySamplingMap μ Φ τ) 0)` on a complex eigenvector
`e_k` of `A` with eigenvalue `lam_k` (`\label{sec:tangentproof}`, Eq. (24)). -/
theorem complexifyLin_fderiv_delaySamplingMap_eigenvector {n p : ℕ}
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    {e_k : Fin n → ℂ} {lam_k : ℂ}
    (he : (A.map (algebraMap ℝ ℂ)) *ᵥ e_k = lam_k • e_k) (j : Fin p) :
    complexifyLin (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap e_k j =
      complexifyFunctional (fderiv ℝ μ 0).toLinearMap e_k *
        Complex.exp ((((j : ℕ) : ℝ) * τ : ℝ) * lam_k) := by
  have hproj :
      (LinearMap.proj j).comp (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap =
        (fderiv ℝ μ 0).toLinearMap.comp
          (NormedSpace.exp
            ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap := by
    refine LinearMap.ext fun w ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
      fderiv_delaySamplingMap_zero_apply hμ hfix hΦ w j, hΦ_var j]
    rfl
  rw [complexifyLin_apply_eq_complexifyFunctional, hproj]
  have hcomp :
      complexifyFunctional
          ((fderiv ℝ μ 0).toLinearMap.comp
            (NormedSpace.exp
              ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap) e_k =
        complexifyFunctional (fderiv ℝ μ 0).toLinearMap
          (complexifyLin
            (NormedSpace.exp
              ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap e_k) := by
    rw [complexifyFunctional_apply, complexifyFunctional_apply]
    have hre :
        (fun i ↦
          (complexifyLin
            (NormedSpace.exp
              ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap e_k i).re) =
          (NormedSpace.exp
            ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
              (fun i ↦ (e_k i).re) := by
      ext i; simp
    have him :
        (fun i ↦
          (complexifyLin
            (NormedSpace.exp
              ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap e_k i).im) =
          (NormedSpace.exp
            ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
              (fun i ↦ (e_k i).im) := by
      ext i; simp
    rw [hre, him, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [hcomp, complexifyLin_exp_eigenvector A he (((j : ℕ) : ℝ) * τ), map_smul, smul_eq_mul,
    mul_comm]

/-- Image of a real subspace `W` with complexification `span ℂ (range e)` under
`complexifyLin (fderiv ℝ (delaySamplingMap μ Φ τ) 0)` equals `LinearMap.range V.mulVecLin`
for any generic scalar observable `μ`. -/
theorem complexifySubmodule_map_fderiv_delaySamplingMap {n d p : ℕ}
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hμ : IsGenericScalarObservable μ e) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ k : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e k = lam k • e k)
    {W : Submodule ℝ (Fin n → ℝ)}
    (hW : complexifySubmodule W = Submodule.span ℂ (Set.range e)) :
    complexifySubmodule (W.map (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap) =
      LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
  have hμ' := isGenericScalarObservable_iff.mp hμ
  let c : Fin d → ℂ := fun k ↦ complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e k)
  have hcol : ∀ k : Fin d,
      complexifyLin (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap (e k) =
        (delayVandermonde p lam τ * Matrix.diagonal c).col k := by
    intro k
    ext j
    rw [complexifyLin_fderiv_delaySamplingMap_eigenvector hμ'.1 hfix hΦ hΦ_var (he k) j,
      Matrix.col_apply, Matrix.mul_diagonal, delayVandermonde_apply_eq_exp, mul_comm]
    congr 2
    push_cast
    ring
  rw [complexifySubmodule_map_eq_range_mulVecLin W e hW _
    (delayVandermonde p lam τ * Matrix.diagonal c) hcol]
  exact delayVandermonde_mul_diagonal_range p lam τ hμ'.2

end ScalarDelayDifferential

/-! ### 3. Theorem 1: Scalar Delay-Embedded Tangent Space -/

section Theorem1ScalarTangent

private lemma cast_one_le_ne_zero {k : ℕ∞} (hk : 1 ≤ k) : (k : WithTop ℕ∞) ≠ 0 := by
  have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  exact ne_of_gt (lt_of_lt_of_le (by decide) hk')

private lemma exists_open_nhds_zero_mapsTo_flow {n p : ℕ} {k : ℕ∞}
    {U₀ : Set (Fin n → ℝ)} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (τ : ℝ)
    (hfix : ∀ t, Φ t 0 = 0)
    (hΦ_cd : ∀ j : Fin p, ContDiffOn ℝ k (Φ (((j : ℕ) : ℝ) * τ)) U₀) :
    ∃ U₁ : Set (Fin n → ℝ),
      IsOpen U₁ ∧ 0 ∈ U₁ ∧ U₁ ⊆ U₀ ∧
        ∀ j : Fin p, Set.MapsTo (Φ (((j : ℕ) : ℝ) * τ)) U₁ U₀ := by
  have h0U₀ : U₀ ∈ 𝓝 (0 : Fin n → ℝ) := hU₀.mem_nhds h0
  have hev : ∀ j : Fin p, ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), Φ (((j : ℕ) : ℝ) * τ) x ∈ U₀ := by
    intro j
    have hcont : ContinuousAt (Φ (((j : ℕ) : ℝ) * τ)) 0 :=
      ((hΦ_cd j 0 h0).contDiffAt h0U₀).continuousAt
    exact hcont.preimage_mem_nhds ((hfix _).symm ▸ h0U₀)
  have hall : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ),
      x ∈ U₀ ∧ ∀ j : Fin p, Φ (((j : ℕ) : ℝ) * τ) x ∈ U₀ :=
    Filter.Eventually.and h0U₀ (Filter.eventually_all.mpr hev)
  obtain ⟨U₁, hU₁_sub, hU₁, h0U₁⟩ := mem_nhds_iff.mp hall
  exact ⟨U₁, hU₁, h0U₁, fun _ hx ↦ (hU₁_sub hx).1, fun j _ hx ↦ (hU₁_sub hx).2 j⟩

/-- Injectivity of the differential `fderiv ℝ (delaySamplingMap μ Φ τ ∘ c.φ) 0` along a `C^k`
chart `c` tangent to `d` modes with distinct delay multipliers `exp (λ_k τ)` and a generic
scalar observable `μ`. -/
theorem injective_fderiv_delaySamplingMap_comp_chart {n d p : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hμ : IsGenericScalarObservable μ e) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e)) :
    Function.Injective (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0) := by
  have hk0 := cast_one_le_ne_zero hk
  have hμ' := isGenericScalarObservable_iff.mp hμ
  have hφ_diff : DifferentiableAt ℝ c.φ 0 :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt hk0
  have hS_diff : DifferentiableAt ℝ (delaySamplingMap (p := p) μ Φ τ) (c.φ 0) :=
    c.φ_zero.symm ▸ differentiableAt_delaySamplingMap_zero hμ'.1 hfix hΦ
  have hcomp :
      fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0 =
        (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).comp (fderiv ℝ c.φ 0) := by
    rw [fderiv_comp 0 hS_diff hφ_diff, c.φ_zero]
  have hrange :
      LinearMap.range (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap =
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0).map
          (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap := by
    rw [c.geomTangentSubspace_eq_range_fderiv_φ hk, hcomp]
    ext y
    simp [LinearMap.mem_range, Submodule.mem_map]
  have hcpx :
      complexifySubmodule
          (LinearMap.range (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap) =
        LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
    rw [hrange]
    exact complexifySubmodule_map_fderiv_delaySamplingMap hμ hfix hΦ hΦ_var he hM
  exact injective_of_complexifySubmodule_range_eq
    (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap
    (delayVandermonde p lam τ)
    (delayVandermonde_mulVec_injective hd lam τ hinj)
    hcpx

private def recenterSubmanifoldChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ x₁ : V}
    (c : Dynamics.SubmanifoldChart k M N d x₀) (hx : x₀ = x₁) :
    Dynamics.SubmanifoldChart k M N d x₁ :=
  hx ▸ c

private lemma recenterSubmanifoldChart_U {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ x₁ : V}
    (c : Dynamics.SubmanifoldChart k M N d x₀) (hx : x₀ = x₁) :
    (recenterSubmanifoldChart c hx).U = c.U := by
  cases hx; rfl

private lemma recenterSubmanifoldChart_W {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ x₁ : V}
    (c : Dynamics.SubmanifoldChart k M N d x₀) (hx : x₀ = x₁) :
    (recenterSubmanifoldChart c hx).W = c.W := by
  cases hx; rfl

private lemma recenterSubmanifoldChart_φ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ x₁ : V}
    (c : Dynamics.SubmanifoldChart k M N d x₀) (hx : x₀ = x₁) :
    (recenterSubmanifoldChart c hx).φ = c.φ := by
  cases hx; rfl

/-- **Theorem 1 (`\label{thm:tangent}`, Eq. (10))**: Under a generic scalar observable `μ` and
distinct delay multipliers `exp (λ_k τ)` with `d ≤ p`, the delay sampling map embeds a neighborhood
of `0` in the `d`-dimensional `C^k` invariant manifold `M` as a `d`-dimensional `C^k` submanifold
`Mtilde = delaySamplingMap μ Φ τ '' (c.φ '' U)` at `delayFixedPoint p (μ 0)` whose complexified
geometric tangent space equals `LinearMap.range (delayVandermonde p lam τ).mulVecLin`. -/
theorem thm_tangent {n d p : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {U₀ : Set (Fin n → ℝ)} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    {μ : (Fin n → ℝ) → ℝ} (hμ_cd : ContDiffOn ℝ k μ U₀)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hΦ_cd : ∀ j : Fin p, ContDiffOn ℝ k (Φ (((j : ℕ) : ℝ) * τ)) U₀)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hμ : IsGenericScalarObservable μ e) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e)) :
    ∃ (U : Set (Fin d → ℝ)) (W : Set (Fin p → ℝ))
      (c_tilde : Dynamics.SubmanifoldChart k Set.univ
        (delaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U) d (delayFixedPoint p (μ 0))),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ c.U ∧ c.φ '' U ⊆ M ∩ U₀ ∧
      IsOpen W ∧ delayFixedPoint p (μ 0) ∈ W ∧
      c_tilde.U = U ∧ c_tilde.W = W ∧ c_tilde.φ = delaySamplingMap (p := p) μ Φ τ ∘ c.φ ∧
      complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (delaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U) (delayFixedPoint p (μ 0))) =
        LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
  have hk0 := cast_one_le_ne_zero hk
  have hμ' := isGenericScalarObservable_iff.mp hμ
  have hΦ_diff : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 := fun j ↦
    ((hΦ_cd j 0 h0).contDiffAt (hU₀.mem_nhds h0)).differentiableAt hk0
  obtain ⟨U₁, hU₁, h0U₁, hU₁_sub, hU₁_maps⟩ :=
    exists_open_nhds_zero_mapsTo_flow hU₀ h0 τ hfix hΦ_cd
  have hS_cd : ContDiffOn ℝ k (delaySamplingMap (p := p) μ Φ τ) U₁ := by
    refine contDiffOn_pi.mpr fun j ↦ ?_
    have heq : (fun x ↦ μ (Φ (((j : ℕ) : ℝ) * τ) x)) =
        fun x ↦ delaySamplingMap (p := p) μ Φ τ x j := by
      ext x
      rw [delaySamplingMap_apply]
    rw [← heq]
    exact hμ_cd.comp (hΦ_cd j |>.mono hU₁_sub) (hU₁_maps j)
  let U_dom : Set (Fin d → ℝ) := c.U ∩ c.φ ⁻¹' U₁
  have hU_dom : IsOpen U_dom :=
    c.contDiffOn_φ.continuousOn.isOpen_inter_preimage c.isOpen_U hU₁
  have h0_dom : 0 ∈ U_dom := ⟨c.zero_mem_U, by simpa [c.φ_zero] using h0U₁⟩
  have hf_cd : ContDiffOn ℝ k (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) U_dom :=
    hS_cd.comp (c.contDiffOn_φ.mono inter_subset_left) fun _ hu ↦ hu.2
  have hinj_f : Function.Injective (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0) :=
    injective_fderiv_delaySamplingMap_comp_chart hk c hd hinj hμ hfix hΦ_diff hΦ_var he hM
  have hf0_eq : (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0 = delayFixedPoint p (μ 0) := by
    rw [Function.comp_apply, c.φ_zero, delaySamplingMap_zero μ hfix τ]
  obtain ⟨U, W, c_raw, hU, h0U, hU_sub_dom, hW, hf0_W, hcU, hcW, hcφ, hTang⟩ :=
    exists_submanifoldChart_of_injective_fderiv hk hU_dom h0_dom hf_cd hinj_f
  let c_tilde := recenterSubmanifoldChart c_raw hf0_eq
  have hU_sub_cU : U ⊆ c.U := hU_sub_dom.trans inter_subset_left
  have hφU_sub : c.φ '' U ⊆ M ∩ U₀ := by
    rintro _ ⟨u, hu, rfl⟩
    have hmem : c.φ u ∈ c.φ '' c.U := ⟨u, hU_sub_cU hu, rfl⟩
    rw [c.image_φ] at hmem
    exact ⟨hmem.1, hU₁_sub (hU_sub_dom hu).2⟩
  refine ⟨U, W, c_tilde, hU, h0U, hU_sub_cU, hφU_sub, hW, hf0_eq ▸ hf0_W,
    (recenterSubmanifoldChart_U c_raw hf0_eq).trans hcU,
    (recenterSubmanifoldChart_W c_raw hf0_eq).trans hcW,
    (recenterSubmanifoldChart_φ c_raw hf0_eq).trans hcφ, ?_⟩
  rw [← hf0_eq, hTang]
  have hφ_diff : DifferentiableAt ℝ c.φ 0 :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt hk0
  have hS_diff : DifferentiableAt ℝ (delaySamplingMap (p := p) μ Φ τ) (c.φ 0) :=
    c.φ_zero.symm ▸ differentiableAt_delaySamplingMap_zero hμ'.1 hfix hΦ_diff
  have hcomp :
      fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0 =
        (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).comp (fderiv ℝ c.φ 0) := by
    rw [fderiv_comp 0 hS_diff hφ_diff, c.φ_zero]
  have hrange :
      LinearMap.range (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap =
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0).map
          (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap := by
    rw [c.geomTangentSubspace_eq_range_fderiv_φ hk, hcomp]
    ext y
    simp [LinearMap.mem_range, Submodule.mem_map]
  rw [hrange]
  exact complexifySubmodule_map_fderiv_delaySamplingMap hμ hfix hΦ_diff hΦ_var he hM

/-- End-to-end version of Theorem 1 starting directly from a `C^k`
vector field `v` satisfying `IsAutonomousSystemVectorField v A g` on an open neighborhood `U₀` of
`0`, constructing the local flow `Φ : Flow ℝ (Fin n → ℝ)` automatically without assuming flow or
variational hypotheses. -/
theorem thm_tangent_of_vectorField {n d p : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {U₀ : Set (Fin n → ℝ)} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    {v g : (Fin n → ℝ) → (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hv_sys : IsAutonomousSystemVectorField v A g) (hv_cd : ContDiffOn ℝ k v U₀)
    {μ : (Fin n → ℝ) → ℝ} (hμ_cd : ContDiffOn ℝ k μ U₀) {τ : ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hμ : IsGenericScalarObservable μ e)
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e)) :
    ∃ (Φ : Flow ℝ (Fin n → ℝ)) (U : Set (Fin d → ℝ)) (W : Set (Fin p → ℝ))
      (c_tilde : Dynamics.SubmanifoldChart k Set.univ
        (delaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U) d (delayFixedPoint p (μ 0))),
      (∀ t, Φ t 0 = 0) ∧
      (∀ᶠ x in 𝓝 (0 : Fin n → ℝ), ∀ t ∈ Set.uIcc 0 (((p : ℕ) : ℝ) * |τ|),
        Φ t x ∈ U₀ ∧ HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t) ∧
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ c.U ∧ c.φ '' U ⊆ M ∩ U₀ ∧
      IsOpen W ∧ delayFixedPoint p (μ 0) ∈ W ∧
      c_tilde.U = U ∧ c_tilde.W = W ∧ c_tilde.φ = delaySamplingMap (p := p) μ Φ τ ∘ c.φ ∧
      complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (delaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U) (delayFixedPoint p (μ 0))) =
        LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
  obtain ⟨Φ, hfix, _, hΦ_time, hode, hΦ_var⟩ :=
    exists_local_flow_eq_exp_of_contDiffOn hk hU₀ h0 hv_cd hv_sys.apply_zero hv_sys.hasFDerivAt_zero
      (((p : ℕ) : ℝ) * |τ|)
  obtain ⟨U, W, c_tilde, hU, h0U, hU_sub, hφU_sub, hW, hf0_W, hcU, hcW, hcφ, hTang⟩ :=
    thm_tangent hk c hU₀ h0 hμ_cd (fun j ↦ (hΦ_time _).contDiffOn) hd hinj hμ hfix
      (fun j ↦ hΦ_var _) he hM
  exact ⟨Φ, U, W, c_tilde, hfix, hode, hU, h0U, hU_sub, hφU_sub, hW, hf0_W, hcU, hcW, hcφ, hTang⟩

end Theorem1ScalarTangent

/-! ### 4. Remark 1: Non-Generic Observable Obstruction -/

section Remark1NonGenericObstruction

/-- If `Dμ(0) e_k = 0` for an eigenvector `e_k` of `A`, then `e_k` lies in the kernel of
`complexifyLin (fderiv ℝ (delaySamplingMap μ Φ τ) 0)`. -/
theorem complexifyLin_fderiv_delaySamplingMap_eq_zero_of_orthogonal {n p : ℕ}
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    {e_k : Fin n → ℂ} {lam_k : ℂ}
    (he : (A.map (algebraMap ℝ ℂ)) *ᵥ e_k = lam_k • e_k)
    (horth : complexifyFunctional (fderiv ℝ μ 0).toLinearMap e_k = 0) :
    complexifyLin (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap e_k = 0 := by
  ext j
  rw [complexifyLin_fderiv_delaySamplingMap_eigenvector hμ hfix hΦ hΦ_var he j, horth, zero_mul,
    Pi.zero_apply]

/-- **Remark 1**: If a nonzero eigenvector `e_k ∈ (T_0 M)_ℂ` satisfies
`Dμ(0) e_k = 0`, then:
1. `fderiv ℝ (delaySamplingMap μ Φ τ ∘ c.φ) 0` is not injective;
2. the image tangent space `(T_0 M).map (fderiv ℝ (delaySamplingMap μ Φ τ) 0)` has real dimension
   strictly less than `d`; and
3. no `d`-dimensional `C¹` submanifold chart `c_tilde` can have parametrization
   `c_tilde.φ = delaySamplingMap μ Φ τ ∘ c.φ`. -/
theorem not_injective_fderiv_delaySamplingMap_comp_chart_of_orthogonal {n d p : ℕ}
    {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    {e_k : Fin n → ℂ} {lam_k : ℂ}
    (he_ne : e_k ≠ 0)
    (he : (A.map (algebraMap ℝ ℂ)) *ᵥ e_k = lam_k • e_k)
    (he_mem : e_k ∈ complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0))
    (horth : complexifyFunctional (fderiv ℝ μ 0).toLinearMap e_k = 0) :
    ¬ Function.Injective (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0) ∧
      Module.finrank ℝ
          ((Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0).map
            (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap) < d ∧
      ∀ (N : Set (Fin p → ℝ)) (x₀ : Fin p → ℝ)
        (c_tilde : Dynamics.SubmanifoldChart 1 Set.univ N d x₀),
        c_tilde.φ ≠ delaySamplingMap (p := p) μ Φ τ ∘ c.φ := by
  have hk0 := cast_one_le_ne_zero hk
  have hφ_diff : DifferentiableAt ℝ c.φ 0 :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt hk0
  have hS_diff : DifferentiableAt ℝ (delaySamplingMap (p := p) μ Φ τ) (c.φ 0) :=
    c.φ_zero.symm ▸ differentiableAt_delaySamplingMap_zero hμ hfix hΦ
  have hcomp :
      fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0 =
        (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).comp (fderiv ℝ c.φ 0) := by
    rw [fderiv_comp 0 hS_diff hφ_diff, c.φ_zero]
  have he_range : e_k ∈ LinearMap.range (complexifyLin (fderiv ℝ c.φ 0).toLinearMap) := by
    rw [← complexifySubmodule_range, ← c.geomTangentSubspace_eq_range_fderiv_φ hk]
    exact he_mem
  obtain ⟨z, hz⟩ := he_range
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply he_ne
    rw [← hz, hz0, map_zero]
  have hker_cpx :
      complexifyLin (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap z = 0 := by
    have hcomp_lin :
        (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap =
          (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap.comp
            (fderiv ℝ c.φ 0).toLinearMap :=
      LinearMap.ext fun u ↦ congrArg (fun f ↦ f u) hcomp
    rw [hcomp_lin, complexifyLin_comp, LinearMap.comp_apply, hz]
    exact complexifyLin_fderiv_delaySamplingMap_eq_zero_of_orthogonal hμ hfix hΦ hΦ_var he horth
  have hnot_inj_cpx :
      ¬ Function.Injective
          (complexifyLin (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap) := by
    intro hinj_cpx
    apply hz_ne
    apply hinj_cpx
    rw [hker_cpx, map_zero]
  have hnot_inj :
      ¬ Function.Injective (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0) := by
    intro hinj_clm
    apply hnot_inj_cpx
    rw [complexifyLin_injective_iff]
    exact hinj_clm
  refine ⟨hnot_inj, ?_, ?_⟩
  · have hrange_eq :
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0).map
            (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ) 0).toLinearMap =
          LinearMap.range (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap := by
      rw [c.geomTangentSubspace_eq_range_fderiv_φ hk, hcomp]
      ext y
      simp [LinearMap.mem_range, Submodule.mem_map]
    rw [hrange_eq]
    have hker_ne :
        LinearMap.ker (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap ≠ ⊥ := by
      intro hbot
      exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
    have hker_pos :
        0 < Module.finrank ℝ
          (LinearMap.ker (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap) :=
      Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (delaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap
    rw [Module.finrank_pi, Fintype.card_fin] at hrk
    omega
  · intro N x₀ c_tilde hφ_eq
    apply hnot_inj
    rw [← hφ_eq]
    exact c_tilde.injective_fderiv_φ le_rfl

end Remark1NonGenericObstruction

/-! ### 5. Theorem 3 & Mode-Shape Rescaling -/

section Theorem3Multidim

/-- Flattened multidimensional delay sampling map `S : (Fin n → ℝ) → (Fin (q * p) → ℝ)` obtained
from `multiDelaySamplingMap` via `finProdFinEquiv : Fin q × Fin p ≃ Fin (q * p)`. -/
noncomputable def flatMultiDelaySamplingMap {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) : Fin (q * p) → ℝ :=
  fun idx ↦ multiDelaySamplingMap (p := p) μ Φ τ x (finProdFinEquiv.symm idx)

/-- Definitional unfolding of `flatMultiDelaySamplingMap`. -/
lemma flatMultiDelaySamplingMap_def {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) :
    flatMultiDelaySamplingMap (p := p) μ Φ τ =
      fun x idx ↦ multiDelaySamplingMap (p := p) μ Φ τ x (finProdFinEquiv.symm idx) := by
  rfl

/-- Componentwise evaluation of `flatMultiDelaySamplingMap`. -/
@[simp, grind =]
lemma flatMultiDelaySamplingMap_apply {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) (idx : Fin (q * p)) :
    flatMultiDelaySamplingMap (p := p) μ Φ τ x idx =
      multiDelaySamplingMap (p := p) μ Φ τ x (finProdFinEquiv.symm idx) := by
  rfl

/-- Evaluation of `flatMultiDelaySamplingMap` at a paired index `finProdFinEquiv (l, j)`. -/
lemma flatMultiDelaySamplingMap_apply_finProdFinEquiv {n p q : ℕ} (μ : (Fin n → ℝ) → (Fin q → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (x : Fin n → ℝ) (l : Fin q) (j : Fin p) :
    flatMultiDelaySamplingMap (p := p) μ Φ τ x (finProdFinEquiv (l, j)) =
      μ (Φ (((j : ℕ) : ℝ) * τ) x) l := by
  rw [flatMultiDelaySamplingMap_apply, Equiv.symm_apply_apply, multiDelaySamplingMap_apply]

/-- Flattened columnwise Khatri–Rao product `E ⊙ V : Matrix (Fin (q * p)) (Fin d) R` indexed by
`Fin (q * p)` via `finProdFinEquiv`. -/
def flatKhatriRao {q p d : ℕ} {R : Type*} [Mul R]
    (E : Matrix (Fin q) (Fin d) R) (V : Matrix (Fin p) (Fin d) R) :
    Matrix (Fin (q * p)) (Fin d) R :=
  Matrix.of fun idx k ↦ khatriRao E V (finProdFinEquiv.symm idx) k

/-- Definitional unfolding of `flatKhatriRao`. -/
lemma flatKhatriRao_def {q p d : ℕ} {R : Type*} [Mul R]
    (E : Matrix (Fin q) (Fin d) R) (V : Matrix (Fin p) (Fin d) R) :
    flatKhatriRao E V = Matrix.of fun idx k ↦ khatriRao E V (finProdFinEquiv.symm idx) k := by
  rfl

/-- Entrywise evaluation of `flatKhatriRao`. -/
@[simp, grind =]
lemma flatKhatriRao_apply {q p d : ℕ} {R : Type*} [Mul R]
    (E : Matrix (Fin q) (Fin d) R) (V : Matrix (Fin p) (Fin d) R)
    (idx : Fin (q * p)) (k : Fin d) :
    flatKhatriRao E V idx k = khatriRao E V (finProdFinEquiv.symm idx) k := by
  rfl

/-- Injectivity of `(flatKhatriRao E V).mulVec` is equivalent to injectivity of
`(khatriRao E V).mulVec`. -/
theorem flatKhatriRao_mulVec_injective_iff {q p d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (E : Matrix (Fin q) (Fin d) R) (V : Matrix (Fin p) (Fin d) R) :
    Function.Injective (flatKhatriRao E V).mulVec ↔ Function.Injective (khatriRao E V).mulVec := by
  refine ⟨fun h z₁ z₂ hz ↦ h ?_, fun h z₁ z₂ hz ↦ h ?_⟩
  · ext idx
    simpa [Matrix.mulVec, dotProduct] using congrFun hz (finProdFinEquiv.symm idx)
  · ext ⟨l, j⟩
    have hidx := congrFun hz (finProdFinEquiv (l, j))
    simpa [Matrix.mulVec, dotProduct] using hidx

/-- Right-multiplying `E` by a diagonal matrix factors out of `flatKhatriRao E V`. -/
theorem flatKhatriRao_mul_diagonal {q p d : ℕ} {R : Type*} [CommSemiring R]
    (E : Matrix (Fin q) (Fin d) R) (V : Matrix (Fin p) (Fin d) R) (c : Fin d → R) :
    flatKhatriRao (E * Matrix.diagonal c) V = flatKhatriRao E V * Matrix.diagonal c := by
  ext idx k
  simp [flatKhatriRao_apply, khatriRao_apply, Matrix.mul_diagonal, mul_right_comm]

/-- Nonzero modal column rescaling preserves the column space of `flatKhatriRao E V`. -/
theorem flatKhatriRao_range_mul_diagonal {q p d : ℕ} {K : Type*} [Field K]
    (E : Matrix (Fin q) (Fin d) K) (V : Matrix (Fin p) (Fin d) K)
    {c : Fin d → K} (hc : ∀ k, c k ≠ 0) :
    LinearMap.range (flatKhatriRao (E * Matrix.diagonal c) V).mulVecLin =
      LinearMap.range (flatKhatriRao E V).mulVecLin := by
  rw [flatKhatriRao_mul_diagonal]
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨Matrix.diagonal c *ᵥ z, by rwa [Matrix.mulVec_mulVec]⟩,
    fun ⟨z, hz⟩ ↦ ⟨Matrix.diagonal (fun k ↦ (c k)⁻¹) *ᵥ z, ?_⟩⟩
  rw [← Matrix.mulVec_mulVec _ (flatKhatriRao E V) (Matrix.diagonal c),
    Matrix.mulVec_mulVec z (Matrix.diagonal c), Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun k ↦ c k * (c k)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hc]
  rw [hdiag, Matrix.one_mulVec, hz]

/-- Fréchet derivative of `flatMultiDelaySamplingMap μ Φ τ` at the fixed point `0`. -/
theorem hasFDerivAt_flatMultiDelaySamplingMap_zero {n p q : ℕ}
    {μ : (Fin n → ℝ) → (Fin q → ℝ)} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0) :
    HasFDerivAt (flatMultiDelaySamplingMap (p := p) μ Φ τ)
      (ContinuousLinearMap.pi fun idx : Fin (q * p) ↦
        (ContinuousLinearMap.proj (finProdFinEquiv.symm idx).1).comp
          ((fderiv ℝ μ 0).comp
            (fderiv ℝ (Φ ((((finProdFinEquiv.symm idx).2 : ℕ) : ℝ) * τ)) 0))) 0 := by
  have hpi :
      HasFDerivAt
        (fun x (idx : Fin (q * p)) ↦
          μ (Φ ((((finProdFinEquiv.symm idx).2 : ℕ) : ℝ) * τ) x) (finProdFinEquiv.symm idx).1)
        (ContinuousLinearMap.pi fun idx : Fin (q * p) ↦
          (ContinuousLinearMap.proj (finProdFinEquiv.symm idx).1).comp
            ((fderiv ℝ μ 0).comp
              (fderiv ℝ (Φ ((((finProdFinEquiv.symm idx).2 : ℕ) : ℝ) * τ)) 0))) 0 := by
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    have hμ_at :
        HasFDerivAt μ (fderiv ℝ μ 0)
          (Φ ((((finProdFinEquiv.symm idx).2 : ℕ) : ℝ) * τ) 0) :=
      (hfix _).symm ▸ hμ.hasFDerivAt
    have hcomp1 := hμ_at.comp 0 (hΦ (finProdFinEquiv.symm idx).2).hasFDerivAt
    exact (ContinuousLinearMap.proj (finProdFinEquiv.symm idx).1).hasFDerivAt.comp 0 hcomp1
  have heq :
      (fun x (idx : Fin (q * p)) ↦
        μ (Φ ((((finProdFinEquiv.symm idx).2 : ℕ) : ℝ) * τ) x) (finProdFinEquiv.symm idx).1) =
      flatMultiDelaySamplingMap (p := p) μ Φ τ := by
    ext x idx
    rw [flatMultiDelaySamplingMap_apply, multiDelaySamplingMap_apply]
  rwa [heq] at hpi

/-- Action of `complexifyLin (fderiv ℝ (flatMultiDelaySamplingMap μ Φ τ) 0)` on the `k`-th
modal eigenvector `e k` produces column `k` of `flatKhatriRao (modalObsJacobian μ e) V`. -/
theorem complexifyLin_fderiv_flatMultiDelaySamplingMap_eigenvector {n d p q : ℕ}
    {μ : (Fin n → ℝ) → (Fin q → ℝ)} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hμ : DifferentiableAt ℝ μ 0) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (he : ∀ k : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e k = lam k • e k) (k : Fin d) :
    complexifyLin (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ) 0).toLinearMap (e k) =
      (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).col k := by
  ext idx
  set lj := finProdFinEquiv.symm idx
  have hfderiv_eq := (hasFDerivAt_flatMultiDelaySamplingMap_zero hμ hfix hΦ).fderiv
  have hproj :
      (LinearMap.proj idx).comp
          (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ) 0).toLinearMap =
        ((LinearMap.proj lj.1).comp (fderiv ℝ μ 0).toLinearMap).comp
          (NormedSpace.exp
            ((((lj.2 : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap := by
    refine LinearMap.ext fun w ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.proj_apply, ContinuousLinearMap.coe_coe,
      hfderiv_eq, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hΦ_var lj.2]
    rfl
  rw [complexifyLin_apply_eq_complexifyFunctional, hproj]
  have hcomp :
      complexifyFunctional
          (((LinearMap.proj lj.1).comp (fderiv ℝ μ 0).toLinearMap).comp
            (NormedSpace.exp
              ((((lj.2 : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap) (e k) =
        complexifyFunctional ((LinearMap.proj lj.1).comp (fderiv ℝ μ 0).toLinearMap)
          (complexifyLin
            (NormedSpace.exp
              ((((lj.2 : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
            (e k)) := by
    rw [complexifyFunctional_apply, complexifyFunctional_apply]
    have hre :
        (fun i ↦
          (complexifyLin
            (NormedSpace.exp
              ((((lj.2 : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
            (e k) i).re) =
          (NormedSpace.exp
            ((((lj.2 : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
              (fun i ↦ (e k i).re) := by
      ext i; simp
    have him :
        (fun i ↦
          (complexifyLin
            (NormedSpace.exp
              ((((lj.2 : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
            (e k) i).im) =
          (NormedSpace.exp
            ((((lj.2 : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
              (fun i ↦ (e k i).im) := by
      ext i; simp
    rw [hre, him, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [hcomp, complexifyLin_exp_eigenvector A (he k) (((lj.2 : ℕ) : ℝ) * τ), map_smul,
    smul_eq_mul, ← complexifyLin_apply_eq_complexifyFunctional, Matrix.col_apply,
    flatKhatriRao_apply, khatriRao_apply, modalObsJacobian_apply, delayVandermonde_apply_eq_exp,
    mul_comm]
  congr 2
  push_cast
  ring

private theorem thm_multidim_of_khatriRao_injective {n d p q : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {U₀ : Set (Fin n → ℝ)} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    {μ : (Fin n → ℝ) → (Fin q → ℝ)} (hμ_cd : ContDiffOn ℝ k μ U₀)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hΦ_cd : ∀ j : Fin p, ContDiffOn ℝ k (Φ (((j : ℕ) : ℝ) * τ)) U₀)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hKR_inj : Function.Injective
      (khatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVec)
    (hfix : ∀ t, Φ t 0 = 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e)) :
    ∃ (U : Set (Fin d → ℝ)) (W : Set (Fin (q * p) → ℝ))
      (c_tilde : Dynamics.SubmanifoldChart k Set.univ
        (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U) d
        (flatMultiDelaySamplingMap (p := p) μ Φ τ 0)),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ c.U ∧ c.φ '' U ⊆ M ∩ U₀ ∧
      IsOpen W ∧ flatMultiDelaySamplingMap (p := p) μ Φ τ 0 ∈ W ∧
      c_tilde.U = U ∧ c_tilde.W = W ∧ c_tilde.φ = flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ ∧
      complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U)
          (flatMultiDelaySamplingMap (p := p) μ Φ τ 0)) =
        LinearMap.range
          (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVecLin := by
  have hk0 := cast_one_le_ne_zero hk
  have hμ_diff : DifferentiableAt ℝ μ 0 :=
    ((hμ_cd 0 h0).contDiffAt (hU₀.mem_nhds h0)).differentiableAt hk0
  have hΦ_diff : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 := fun j ↦
    ((hΦ_cd j 0 h0).contDiffAt (hU₀.mem_nhds h0)).differentiableAt hk0
  obtain ⟨U₁, hU₁, h0U₁, hU₁_sub, hU₁_maps⟩ :=
    exists_open_nhds_zero_mapsTo_flow hU₀ h0 τ hfix hΦ_cd
  have hS_cd : ContDiffOn ℝ k (flatMultiDelaySamplingMap (p := p) μ Φ τ) U₁ := by
    refine contDiffOn_pi.mpr fun idx ↦ ?_
    set lj := finProdFinEquiv.symm idx
    have hcomp_cd : ContDiffOn ℝ k (fun x ↦ μ (Φ (((lj.2 : ℕ) : ℝ) * τ) x)) U₁ :=
      hμ_cd.comp (hΦ_cd lj.2 |>.mono hU₁_sub) (hU₁_maps lj.2)
    let π : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj lj.1
    have heq : (fun x ↦ π (μ (Φ (((lj.2 : ℕ) : ℝ) * τ) x))) =
        fun x ↦ flatMultiDelaySamplingMap (p := p) μ Φ τ x idx := by
      ext x
      rw [flatMultiDelaySamplingMap_apply, multiDelaySamplingMap_apply]
      rfl
    rw [← heq]
    exact π.contDiff.comp_contDiffOn hcomp_cd
  let U_dom : Set (Fin d → ℝ) := c.U ∩ c.φ ⁻¹' U₁
  have hU_dom : IsOpen U_dom :=
    c.contDiffOn_φ.continuousOn.isOpen_inter_preimage c.isOpen_U hU₁
  have h0_dom : 0 ∈ U_dom := ⟨c.zero_mem_U, by simpa [c.φ_zero] using h0U₁⟩
  have hf_cd : ContDiffOn ℝ k (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ) U_dom :=
    hS_cd.comp (c.contDiffOn_φ.mono inter_subset_left) fun _ hu ↦ hu.2
  have hS_diff : DifferentiableAt ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ) 0 :=
    (hasFDerivAt_flatMultiDelaySamplingMap_zero hμ_diff hfix hΦ_diff).differentiableAt
  have hφ_diff : DifferentiableAt ℝ c.φ 0 :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt hk0
  have hcomp :
      fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0 =
        (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ) 0).comp (fderiv ℝ c.φ 0) := by
    rw [fderiv_comp 0 (c.φ_zero.symm ▸ hS_diff) hφ_diff, c.φ_zero]
  have hrange :
      LinearMap.range (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap =
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0).map
          (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ) 0).toLinearMap := by
    rw [c.geomTangentSubspace_eq_range_fderiv_φ hk, hcomp]
    ext y
    simp [LinearMap.mem_range, Submodule.mem_map]
  have hcpx :
      complexifySubmodule
          (LinearMap.range
            (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap) =
        LinearMap.range
          (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVecLin := by
    rw [hrange]
    exact complexifySubmodule_map_eq_range_mulVecLin
      (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) e hM _
      (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ))
      (complexifyLin_fderiv_flatMultiDelaySamplingMap_eigenvector hμ_diff hfix hΦ_diff hΦ_var he)
  have hinj_f :
      Function.Injective (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0) :=
    injective_of_complexifySubmodule_range_eq
      (fderiv ℝ (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0).toLinearMap
      (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ))
      ((flatKhatriRao_mulVec_injective_iff _ _).mpr hKR_inj)
      hcpx
  have hf0_eq :
      (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ) 0 =
        flatMultiDelaySamplingMap (p := p) μ Φ τ 0 := by
    rw [Function.comp_apply, c.φ_zero]
  obtain ⟨U, W, c_raw, hU, h0U, hU_sub_dom, hW, hf0_W, hcU, hcW, hcφ, hTang⟩ :=
    exists_submanifoldChart_of_injective_fderiv hk hU_dom h0_dom hf_cd hinj_f
  let c_tilde := recenterSubmanifoldChart c_raw hf0_eq
  have hU_sub_cU : U ⊆ c.U := hU_sub_dom.trans inter_subset_left
  have hφU_sub : c.φ '' U ⊆ M ∩ U₀ := by
    rintro _ ⟨u, hu, rfl⟩
    have hmem : c.φ u ∈ c.φ '' c.U := ⟨u, hU_sub_cU hu, rfl⟩
    rw [c.image_φ] at hmem
    exact ⟨hmem.1, hU₁_sub (hU_sub_dom hu).2⟩
  refine ⟨U, W, c_tilde, hU, h0U, hU_sub_cU, hφU_sub, hW, hf0_eq ▸ hf0_W,
    (recenterSubmanifoldChart_U c_raw hf0_eq).trans hcU,
    (recenterSubmanifoldChart_W c_raw hf0_eq).trans hcW,
    (recenterSubmanifoldChart_φ c_raw hf0_eq).trans hcφ, ?_⟩
  rw [← hf0_eq, hTang]
  exact hcpx

/-- **Theorem 3 (`\label{thm:multidim}`, Eq. (12)) — Vandermonde rank regime**: Under a generic
multidimensional observable `μ : (Fin n → ℝ) → (Fin q → ℝ)`, `d ≤ p`, and distinct delay
multipliers `exp (λ_k τ)`, the flattened delay sampling map embeds a neighborhood of `0` in `M`
as a `d`-dimensional `C^k` submanifold whose complexified geometric tangent space is the
Khatri–Rao column space
`LinearMap.range (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVecLin`. -/
theorem thm_multidim {n d p q : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {U₀ : Set (Fin n → ℝ)} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    {μ : (Fin n → ℝ) → (Fin q → ℝ)} (hμ_cd : ContDiffOn ℝ k μ U₀)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hΦ_cd : ∀ j : Fin p, ContDiffOn ℝ k (Φ (((j : ℕ) : ℝ) * τ)) U₀)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hμ : IsGenericMultiObservable μ e) (hfix : ∀ t, Φ t 0 = 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e)) :
    ∃ (U : Set (Fin d → ℝ)) (W : Set (Fin (q * p) → ℝ))
      (c_tilde : Dynamics.SubmanifoldChart k Set.univ
        (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U) d
        (flatMultiDelaySamplingMap (p := p) μ Φ τ 0)),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ c.U ∧ c.φ '' U ⊆ M ∩ U₀ ∧
      IsOpen W ∧ flatMultiDelaySamplingMap (p := p) μ Φ τ 0 ∈ W ∧
      c_tilde.U = U ∧ c_tilde.W = W ∧ c_tilde.φ = flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ ∧
      complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U)
          (flatMultiDelaySamplingMap (p := p) μ Φ τ 0)) =
        LinearMap.range
          (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVecLin :=
  thm_multidim_of_khatriRao_injective hk c hU₀ h0 hμ_cd hΦ_cd
    (khatriRao_mulVec_injective_of_vandermonde hd (modalObsJacobian μ e) lam τ hinj
      (isGenericMultiObservable_iff.mp hμ).2)
    hfix hΦ_var he hM

/-- **Theorem 3 (`\label{thm:multidim}`, Eq. (12)) — full-rank mode-shape regime**: When `0 < p`
and `(modalObsJacobian μ e).mulVec` is injective, the multidimensional delay-embedded tangent space
is given by `flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)` even without `d ≤ p`
or distinct delay multipliers. -/
theorem thm_multidim_of_modeShapes {n d p q : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {U₀ : Set (Fin n → ℝ)} (hU₀ : IsOpen U₀) (h0 : 0 ∈ U₀)
    {μ : (Fin n → ℝ) → (Fin q → ℝ)} (hμ_cd : ContDiffOn ℝ k μ U₀)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {τ : ℝ}
    (hΦ_cd : ∀ j : Fin p, ContDiffOn ℝ k (Φ (((j : ℕ) : ℝ) * τ)) U₀)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hp : 0 < p) (hE_inj : Function.Injective (modalObsJacobian μ e).mulVec)
    (hfix : ∀ t, Φ t 0 = 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e)) :
    ∃ (U : Set (Fin d → ℝ)) (W : Set (Fin (q * p) → ℝ))
      (c_tilde : Dynamics.SubmanifoldChart k Set.univ
        (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U) d
        (flatMultiDelaySamplingMap (p := p) μ Φ τ 0)),
      IsOpen U ∧ 0 ∈ U ∧ U ⊆ c.U ∧ c.φ '' U ⊆ M ∩ U₀ ∧
      IsOpen W ∧ flatMultiDelaySamplingMap (p := p) μ Φ τ 0 ∈ W ∧
      c_tilde.U = U ∧ c_tilde.W = W ∧ c_tilde.φ = flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ ∧
      complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞)
          (flatMultiDelaySamplingMap (p := p) μ Φ τ ∘ c.φ '' U)
          (flatMultiDelaySamplingMap (p := p) μ Φ τ 0)) =
        LinearMap.range
          (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVecLin :=
  thm_multidim_of_khatriRao_injective hk c hU₀ h0 hμ_cd hΦ_cd
    (khatriRao_mulVec_injective_of_modeShapes hp (modalObsJacobian μ e) lam τ hE_inj)
    hfix hΦ_var he hM

/-- **Mode-shape rescaling**: Replacing
`modalObsJacobian μ e` by any columnwise nonzero scalar multiple `Ehat` satisfying
`Ehat.col k = scale k • (modalObsJacobian μ e).col k` (`scale k ≠ 0`) yields the exact same
Khatri–Rao column space
`LinearMap.range (flatKhatriRao Ehat (delayVandermonde p lam τ)).mulVecLin`. -/
theorem thm_multidim_modeShapes {n d p q : ℕ}
    (μ : (Fin n → ℝ) → (Fin q → ℝ)) (e : Fin d → (Fin n → ℂ))
    (lam : Fin d → ℂ) (τ : ℝ)
    (Ehat : Matrix (Fin q) (Fin d) ℂ) (scale : Fin d → ℂ)
    (hscale : ∀ k : Fin d, scale k ≠ 0)
    (hEhat : ∀ k : Fin d, Ehat.col k = scale k • (modalObsJacobian μ e).col k) :
    LinearMap.range (flatKhatriRao Ehat (delayVandermonde p lam τ)).mulVecLin =
      LinearMap.range
        (flatKhatriRao (modalObsJacobian μ e) (delayVandermonde p lam τ)).mulVecLin := by
  have hmat : Ehat = modalObsJacobian μ e * Matrix.diagonal scale := by
    ext l k
    have hlk := congrFun (hEhat k) l
    simpa [Matrix.col_apply, Matrix.mul_diagonal, mul_comm] using hlk
  rw [hmat]
  exact flatKhatriRao_range_mul_diagonal (modalObsJacobian μ e) (delayVandermonde p lam τ) hscale

end Theorem3Multidim

end Papers.arxiv_2301_04560
