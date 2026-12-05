module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhana Kuncheva and Ognyan Kounchev,
"Spectral properties of the Laplacian of temporal networks following a constant block Jacobi
model", arXiv:2301.13159 (v1), https://arxiv.org/abs/2301.13159. Original paper copyright (c)
2023 Zhana Kuncheva and Ognyan Kounchev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacianSpectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2301_13159.Defs
public import Papers.arxiv_2301_13159.SupraLaplacianTheory

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Least-Squares Eigenvector Approximation by Separate Time-Layer Nullspaces

Formalizes the invariant-subspace perturbation and least-squares eigenvector approximation theory of
Section 3 (lines 241–251, 518–543) and Section 4.1 (`\label{sec5}`, Eq. `\label{vApproximate}`,
lines 554–581) in Kuncheva and Kounchev (`arXiv:2301.13159v1`) inside
`namespace Papers.arxiv_2301_13159`. All theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

For a `T`-layer temporal network `G : Fin T → SimpleGraph V`, the zero-padded single-layer degree
root vectors `V^t = layerZeroEuclidVec G t` span a subspace `layerZeroSubspace G` of
`EuclideanSpace ℝ (Fin T × V)` that coincides with the `T`-dimensional kernel of the uncoupled
supra-Laplacian `supraNormLapMatrix G 0` whenever all layers are connected on a nontrivial vertex
set. The least-squares residual `layerZeroApproxError G v = ⨅ α, ‖v - ∑ t, α t • V^t‖` equals the
orthogonal-projection residual `‖v - (layerZeroSubspace G).starProjection v‖` and is attained on
`Fin T → ℝ`.

Using the canonical ascending normalized Laplacian spectrum `SimpleGraph.ascNormLapEigenvalue`, we
define the single-layer normalized algebraic connectivity `normLapSecondEigenvalue` and the
uncoupled spectral gap `uncoupledSpectralGap G = min_t λ₂(L^t) > 0`, establish blockwise coercivity
of `supraNormLapMatrix G 0` on `(layerZeroSubspace G)ᗮ`, prove quantitative upper bounds on
`layerZeroApproxError G v` for unit eigenvectors paired to the `T` smallest eigenvalues, and prove
complementary lower bounds `1 - (‖L - ℒ⁰‖ / μ)² ≤ layerZeroApproxError G v ^ 2` for unit
eigenvectors paired to higher eigenvalues.

## Main declarations

- **Layer-zero subspace, least-squares residual, and regular exactness**:
  `layerZeroEuclidVec`, `inner_layerZeroEuclidVec_of_ne`, `inner_layerZeroEuclidVec_self`,
  `norm_sq_layerZeroEuclidVec`, `linearIndependent_layerZeroEuclidVec`, `layerZeroSubspace`,
  `mem_layerZeroSubspace_iff`, `finrank_layerZeroSubspace`,
  `mem_layerZeroSubspace_iff_supraNormLapMatrix_zero`, `mem_layerZeroSubspace_orthogonal_iff`,
  `layerZeroApproxError`, `bddBelow_range_norm_sub_layerZeroEuclidVec`,
  `layerZeroApproxError_nonneg`, `layerZeroApproxError_le`,
  `layerZeroApproxError_eq_norm_sub_starProjection`, `exists_eq_layerZeroApproxError`,
  `isLeast_layerZeroApproxError`, `layerZeroApproxError_eq_zero_iff`,
  `IsRegularOfDegree.mem_layerZeroSubspace_blockModulated`,
  `IsRegularOfDegree.layerZeroApproxError_blockModulated_eq_zero`.
- **Uncoupled spectral gap and quantitative eigenvector bounds**:
  `normLapSecondEigenvalue`, `normLapSecondEigenvalue_nonneg`, `normLapSecondEigenvalue_le_two`,
  `normLapSecondEigenvalue_bot`, `Connected.rank_normLapMatrix`,
  `Connected.normLapSecondEigenvalue_pos`, `Connected.normLapSecondEigenvalue_mul_norm_sq_le_inner`,
  `Connected.normLapSecondEigenvalue_mul_norm_le`, `uncoupledSpectralGap`,
  `uncoupledSpectralGap_pos`, `uncoupledSpectralGap_mul_norm_sq_le_inner`,
  `uncoupledSpectralGap_mul_norm_le`, `layerZeroApproxError_le_of_eigenvector`,
  `rank_supraNormLapMatrix_zero`, `eigenvalues₀_supraNormLapMatrix_zero_eq_zero`,
  `uncoupledSpectralGap_le_eigenvalues₀_supraNormLapMatrix_zero`,
  `small_eigenvalues₀_le_norm_sub_supraNormLapMatrix_zero`,
  `uncoupledSpectralGap_sub_norm_le_large_eigenvalues₀`,
  `layerZeroApproxError_le_two_mul_norm_sub_div`,
  `layerZeroApproxError_le_two_mul_norm_sub_div_of_small_eigenvalue`,
  `one_sub_div_sq_le_sq_layerZeroApproxError_of_eigenvector`,
  `one_sub_div_sq_le_sq_layerZeroApproxError_of_large_eigenvalue`.

## Source correspondence

Corresponds to `arXiv:2301.13159v1`:
- Section 2 (`\label{sec2}`, lines 181–187, `V^t` and `T`-dimensional nullspace of `ℒ⁰`):
  `layerZeroEuclidVec`, `layerZeroSubspace`, `finrank_layerZeroSubspace`,
  `mem_layerZeroSubspace_iff_supraNormLapMatrix_zero`.
- Section 3 (`\label{sec3}`, lines 241–251 and 518–543, invariant-subspace perturbation of the
  `T` zero eigenvalues vs Fiedler-sensitive higher eigenvalues):
  `normLapSecondEigenvalue`, `Connected.normLapSecondEigenvalue_pos`,
  `uncoupledSpectralGap`, `uncoupledSpectralGap_pos`,
  `small_eigenvalues₀_le_norm_sub_supraNormLapMatrix_zero`,
  `uncoupledSpectralGap_sub_norm_le_large_eigenvalues₀`.
- Section 4.1 (`\label{sec5}`, Eq. `\label{vApproximate}`, lines 554–581, least-squares residual
  for small-eigenvalue eigenvectors and failure for higher eigenvalues):
  `layerZeroApproxError`, `layerZeroApproxError_eq_norm_sub_starProjection`,
  `exists_eq_layerZeroApproxError`, `isLeast_layerZeroApproxError`,
  `layerZeroApproxError_le_of_eigenvector`, `layerZeroApproxError_le_two_mul_norm_sub_div`,
  `layerZeroApproxError_le_two_mul_norm_sub_div_of_small_eigenvalue`,
  `one_sub_div_sq_le_sq_layerZeroApproxError_of_eigenvector`,
  `one_sub_div_sq_le_sq_layerZeroApproxError_of_large_eigenvalue`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_13159

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Layer-Zero Euclidean Subspace and Least-Squares Approximation Error -/

section LayerZeroSubspace

variable {T : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : Fin T → SimpleGraph V)
  [∀ t, DecidableRel (G t).Adj]

/-- Zero-padded `t`-th layer nullvector `V^t` in `EuclideanSpace ℝ (Fin T × V)`, equal to
`(G t).sqrtDegMatrix *ᵥ 1` on layer `t` and `0` on all other layers. -/
@[expose] noncomputable def layerZeroEuclidVec (t : Fin T) : EuclideanSpace ℝ (Fin T × V) :=
  WithLp.toLp 2 (layerZeroVec G t)

/-- Definitional expansion of `layerZeroEuclidVec`. -/
theorem layerZeroEuclidVec_def (t : Fin T) :
    layerZeroEuclidVec G t = WithLp.toLp 2 (layerZeroVec G t) := rfl

@[simp, grind =] theorem layerZeroEuclidVec_ofLp (t : Fin T) :
    (layerZeroEuclidVec G t).ofLp = layerZeroVec G t := rfl

theorem layerZeroEuclidVec_apply_same (t : Fin T) (u : V) :
    (layerZeroEuclidVec G t).ofLp (t, u) = Real.sqrt ((G t).degree u) := by
  simp

theorem layerZeroEuclidVec_apply_of_ne (t : Fin T) {p : Fin T} (hp : p ≠ t)
    (u : V) : (layerZeroEuclidVec G t).ofLp (p, u) = 0 := by
  simp [hp]

/-- Distinct layer nullvectors `layerZeroEuclidVec G s` and `layerZeroEuclidVec G t` (`s ≠ t`) are
orthogonal in `EuclideanSpace ℝ (Fin T × V)`. -/
theorem inner_layerZeroEuclidVec_of_ne {s t : Fin T} (hst : s ≠ t) :
    ⟪layerZeroEuclidVec G s, layerZeroEuclidVec G t⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    layerZeroEuclidVec_ofLp, layerZeroEuclidVec_ofLp]
  exact dotProduct_layerZeroVec_of_ne G hst

/-- Inner product of `layerZeroEuclidVec G t` with itself equals the total degree of `G t`. -/
theorem inner_layerZeroEuclidVec_self (t : Fin T) :
    ⟪layerZeroEuclidVec G t, layerZeroEuclidVec G t⟫_ℝ = ∑ u : V, ((G t).degree u : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, layerZeroEuclidVec_ofLp]
  exact dotProduct_layerZeroVec_self G t

/-- Squared Euclidean norm of `layerZeroEuclidVec G t` equals the total degree of `G t`. -/
theorem norm_sq_layerZeroEuclidVec (t : Fin T) :
    ‖layerZeroEuclidVec G t‖ ^ 2 = ∑ u : V, ((G t).degree u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_layerZeroEuclidVec_self]

/-- On a nontrivial vertex type, `layerZeroEuclidVec G t ≠ 0` whenever `G t` is connected. -/
theorem layerZeroEuclidVec_ne_zero [Nontrivial V] {t : Fin T} (ht : (G t).Connected) :
    layerZeroEuclidVec G t ≠ 0 := by
  intro h
  exact layerZeroVec_ne_zero G ht (congrArg WithLp.ofLp h)

/-- When all time layers are connected on a nontrivial vertex type, `layerZeroEuclidVec G` is
linearly independent over `ℝ`. -/
theorem linearIndependent_layerZeroEuclidVec [Nontrivial V] (hconn : ∀ t, (G t).Connected) :
    LinearIndependent ℝ (layerZeroEuclidVec G) := by
  have heq :
      layerZeroEuclidVec G =
        (WithLp.linearEquiv 2 ℝ (Fin T × V → ℝ)).symm.toLinearMap ∘ layerZeroVec G := rfl
  rw [heq]
  exact (linearIndependent_layerZeroVec G hconn).map' _ (LinearEquiv.ker _)

/-- Each `layerZeroEuclidVec G t` lies in the Euclidean kernel of `supraNormLapMatrix G 0`. -/
@[simp] theorem toEuclideanLin_supraNormLapMatrix_zero_layerZeroEuclidVec (t : Fin T) :
    Matrix.toEuclideanLin (supraNormLapMatrix G 0) (layerZeroEuclidVec G t) = 0 := by
  apply WithLp.ofLp_injective 2
  simpa only [Matrix.toLpLin_apply, layerZeroEuclidVec_ofLp, WithLp.ofLp_zero] using
    supraNormLapMatrix_zero_mulVec_layerZeroVec G t

/-- The Euclidean subspace of `EuclideanSpace ℝ (Fin T × V)` spanned by the separate time-layer
zero eigenvectors `layerZeroEuclidVec G t` (`t : Fin T`). -/
@[expose] noncomputable def layerZeroSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin T × V)) :=
  Submodule.span ℝ (Set.range (layerZeroEuclidVec G))

/-- Definitional expansion of `layerZeroSubspace`. -/
theorem layerZeroSubspace_def :
    layerZeroSubspace G = Submodule.span ℝ (Set.range (layerZeroEuclidVec G)) := rfl

/-- Every generator `layerZeroEuclidVec G t` belongs to `layerZeroSubspace G`. -/
theorem layerZeroEuclidVec_mem_layerZeroSubspace (t : Fin T) :
    layerZeroEuclidVec G t ∈ layerZeroSubspace G :=
  Submodule.subset_span ⟨t, rfl⟩

@[simp, grind =] theorem mem_layerZeroSubspace_iff (v : EuclideanSpace ℝ (Fin T × V)) :
    v ∈ layerZeroSubspace G ↔ ∃ α : Fin T → ℝ, v = ∑ t : Fin T, α t • layerZeroEuclidVec G t := by
  rw [layerZeroSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩

/-- When all time layers are connected on a nontrivial vertex type, `layerZeroSubspace G` has real
dimension `T`. -/
theorem finrank_layerZeroSubspace [Nontrivial V] (hconn : ∀ t, (G t).Connected) :
    Module.finrank ℝ (layerZeroSubspace G) = T := by
  rw [layerZeroSubspace_def, finrank_span_eq_card (linearIndependent_layerZeroEuclidVec G hconn),
    Fintype.card_fin]

/-- Every vector in `layerZeroSubspace G` is annihilated by `supraNormLapMatrix G 0`. -/
theorem toEuclideanLin_supraNormLapMatrix_zero_eq_zero_of_mem {v : EuclideanSpace ℝ (Fin T × V)}
    (hv : v ∈ layerZeroSubspace G) :
    Matrix.toEuclideanLin (supraNormLapMatrix G 0) v = 0 := by
  rcases (mem_layerZeroSubspace_iff G v).mp hv with ⟨α, rfl⟩
  rw [map_sum]
  exact Finset.sum_eq_zero fun t _ ↦ by
    rw [map_smul, toEuclideanLin_supraNormLapMatrix_zero_layerZeroEuclidVec, smul_zero]

/-- When all time layers are connected on a nontrivial vertex type, `layerZeroSubspace G` coincides
with the Euclidean kernel of `supraNormLapMatrix G 0`. -/
theorem mem_layerZeroSubspace_iff_supraNormLapMatrix_zero [Nontrivial V]
    (hconn : ∀ t, (G t).Connected) (v : EuclideanSpace ℝ (Fin T × V)) :
    v ∈ layerZeroSubspace G ↔ Matrix.toEuclideanLin (supraNormLapMatrix G 0) v = 0 := by
  refine ⟨toEuclideanLin_supraNormLapMatrix_zero_eq_zero_of_mem G, fun hv ↦ ?_⟩
  have hv_raw : supraNormLapMatrix G 0 *ᵥ v.ofLp = 0 := by
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hv
  obtain ⟨α, hα⟩ := (supraNormLapMatrix_zero_mulVec_eq_zero_iff G hconn v.ofLp).mp hv_raw
  rw [mem_layerZeroSubspace_iff]
  refine ⟨α, WithLp.ofLp_injective 2 ?_⟩
  simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, layerZeroEuclidVec_ofLp] using hα

/-- A vector `w` lies in `(layerZeroSubspace G)ᗮ` if and only if `w` is orthogonal to every
generator `layerZeroEuclidVec G t`. -/
theorem mem_layerZeroSubspace_orthogonal_iff (w : EuclideanSpace ℝ (Fin T × V)) :
    w ∈ (layerZeroSubspace G)ᗮ ↔ ∀ t : Fin T, ⟪w, layerZeroEuclidVec G t⟫_ℝ = 0 := by
  constructor
  · intro hw t
    rw [real_inner_comm]
    exact hw _ (layerZeroEuclidVec_mem_layerZeroSubspace G t)
  · intro hw u hu
    rcases (mem_layerZeroSubspace_iff G u).mp hu with ⟨α, rfl⟩
    rw [sum_inner]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hw t, mul_zero]

/-- Least-squares Euclidean approximation residual `⨅ α, ‖v - ∑ t, α t • V^t‖` of a vector
`v : EuclideanSpace ℝ (Fin T × V)` by linear combinations of `layerZeroEuclidVec G`. -/
@[expose] noncomputable def layerZeroApproxError (v : EuclideanSpace ℝ (Fin T × V)) : ℝ :=
  ⨅ α : Fin T → ℝ, ‖v - ∑ t : Fin T, α t • layerZeroEuclidVec G t‖

/-- Definitional expansion of `layerZeroApproxError`. -/
theorem layerZeroApproxError_def (v : EuclideanSpace ℝ (Fin T × V)) :
    layerZeroApproxError G v =
      ⨅ α : Fin T → ℝ, ‖v - ∑ t : Fin T, α t • layerZeroEuclidVec G t‖ := rfl

/-- The range of residual norms `α ↦ ‖v - ∑ t, α t • layerZeroEuclidVec G t‖` is bounded below by
`0`. -/
theorem bddBelow_range_norm_sub_layerZeroEuclidVec (v : EuclideanSpace ℝ (Fin T × V)) :
    BddBelow (Set.range fun α : Fin T → ℝ ↦ ‖v - ∑ t : Fin T, α t • layerZeroEuclidVec G t‖) :=
  ⟨0, by rintro _ ⟨α, rfl⟩; exact norm_nonneg _⟩

/-- The least-squares approximation error `layerZeroApproxError G v` is always nonnegative. -/
theorem layerZeroApproxError_nonneg (v : EuclideanSpace ℝ (Fin T × V)) :
    0 ≤ layerZeroApproxError G v := by
  rw [layerZeroApproxError_def]
  exact Real.iInf_nonneg fun _ ↦ norm_nonneg _

/-- Any coefficient vector `α : Fin T → ℝ` upper-bounds `layerZeroApproxError G v`. -/
theorem layerZeroApproxError_le (v : EuclideanSpace ℝ (Fin T × V)) (α : Fin T → ℝ) :
    layerZeroApproxError G v ≤ ‖v - ∑ t : Fin T, α t • layerZeroEuclidVec G t‖ :=
  ciInf_le (bddBelow_range_norm_sub_layerZeroEuclidVec G v) α

/-- Evaluating at `α = 0` shows `layerZeroApproxError G v ≤ ‖v‖`. -/
theorem layerZeroApproxError_le_norm (v : EuclideanSpace ℝ (Fin T × V)) :
    layerZeroApproxError G v ≤ ‖v‖ := by
  simpa using layerZeroApproxError_le G v 0

/-- Exact orthogonal-projection formula: `layerZeroApproxError G v` equals the distance from `v` to
its orthogonal projection onto `layerZeroSubspace G`. -/
theorem layerZeroApproxError_eq_norm_sub_starProjection (v : EuclideanSpace ℝ (Fin T × V)) :
    layerZeroApproxError G v = ‖v - (layerZeroSubspace G).starProjection v‖ := by
  let U := layerZeroSubspace G
  apply le_antisymm
  · obtain ⟨α, hα⟩ := (mem_layerZeroSubspace_iff G (U.starProjection v)).mp
      (U.starProjection_apply_mem v)
    calc layerZeroApproxError G v
        ≤ ‖v - ∑ t : Fin T, α t • layerZeroEuclidVec G t‖ := layerZeroApproxError_le G v α
      _ = ‖v - U.starProjection v‖ := by rw [← hα]
  · rw [layerZeroApproxError_def]
    refine le_ciInf fun α ↦ ?_
    let u : U := ⟨∑ t : Fin T, α t • layerZeroEuclidVec G t,
      (mem_layerZeroSubspace_iff G _).mpr ⟨α, rfl⟩⟩
    have hbdd : BddBelow (Set.range fun x : U ↦ ‖v - (x : EuclideanSpace ℝ (Fin T × V))‖) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    rw [U.starProjection_minimal v]
    exact ciInf_le hbdd u

/-- Existence of an optimal regression coefficient vector `α : Fin T → ℝ` attaining the minimum in
`layerZeroApproxError G v`. -/
theorem exists_eq_layerZeroApproxError (v : EuclideanSpace ℝ (Fin T × V)) :
    ∃ α : Fin T → ℝ,
      ‖v - ∑ t : Fin T, α t • layerZeroEuclidVec G t‖ = layerZeroApproxError G v := by
  obtain ⟨α, hα⟩ := (mem_layerZeroSubspace_iff G ((layerZeroSubspace G).starProjection v)).mp
    ((layerZeroSubspace G).starProjection_apply_mem v)
  exact ⟨α, by rw [← hα, layerZeroApproxError_eq_norm_sub_starProjection]⟩

/-- `layerZeroApproxError G v` is the true minimum (`IsLeast`) of the residual norms over all
`α : Fin T → ℝ`. -/
theorem isLeast_layerZeroApproxError (v : EuclideanSpace ℝ (Fin T × V)) :
    IsLeast (Set.range fun α : Fin T → ℝ ↦ ‖v - ∑ t : Fin T, α t • layerZeroEuclidVec G t‖)
      (layerZeroApproxError G v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨α, hα⟩ := exists_eq_layerZeroApproxError G v
    exact ⟨α, hα⟩
  · rintro _ ⟨α, rfl⟩
    exact layerZeroApproxError_le G v α

@[simp, grind =] theorem layerZeroApproxError_eq_zero_iff (v : EuclideanSpace ℝ (Fin T × V)) :
    layerZeroApproxError G v = 0 ↔ v ∈ layerZeroSubspace G := by
  rw [layerZeroApproxError_eq_norm_sub_starProjection, norm_eq_zero, sub_eq_zero]
  constructor
  · intro hv
    rw [hv]
    exact (layerZeroSubspace G).starProjection_apply_mem v
  · intro hv
    exact ((layerZeroSubspace G).eq_starProjection_of_mem_of_inner_eq_zero hv
      fun w _ ↦ by simp).symm

end LayerZeroSubspace

section RegularExactness

variable {T : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G₀ : SimpleGraph V}
  [DecidableRel G₀.Adj]

/-- On a `d`-regular graph (`0 < d`), any layer-modulated vector with spatial profile
`sqrtPerturbedDegMatrix G₀ ω *ᵥ 1` (such as cosine or sine Fourier modes) lies exactly in
`layerZeroSubspace (fun _ ↦ G₀)`. -/
theorem IsRegularOfDegree.mem_layerZeroSubspace_blockModulated {d : ℕ}
    (hreg : G₀.IsRegularOfDegree d) (hd : 0 < d) (ω : ℝ) (c : Fin T → ℝ) :
    WithLp.toLp 2 (fun q : Fin T × V ↦ c q.1 * (sqrtPerturbedDegMatrix G₀ ω *ᵥ 1) q.2) ∈
      layerZeroSubspace (fun _ : Fin T ↦ G₀) := by
  rw [mem_layerZeroSubspace_iff]
  have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  refine ⟨fun t ↦ c t * (Real.sqrt ((d : ℝ) + 2 * ω) / Real.sqrt (d : ℝ)), ?_⟩
  apply WithLp.ofLp_injective 2
  ext ⟨p, u⟩
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, layerZeroEuclidVec_ofLp,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sqrtPerturbedDegMatrix_mulVec_apply,
    Pi.one_apply, mul_one, perturbedDeg_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hrest :
      ∑ t ∈ Finset.univ.erase p,
          c t * (Real.sqrt ((d : ℝ) + 2 * ω) / Real.sqrt (d : ℝ)) *
            layerZeroVec (fun _ : Fin T ↦ G₀) t (p, u) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      rw [layerZeroVec_apply_of_ne _ t (Finset.ne_of_mem_erase ht).symm u, mul_zero]
  rw [hrest, add_zero, layerZeroVec_apply_same, hreg u, mul_assoc, div_mul_cancel₀ _ hsqrt_ne]

/-- On a `d`-regular graph (`0 < d`), any layer-modulated vector with spatial profile
`sqrtPerturbedDegMatrix G₀ ω *ᵥ 1` has zero least-squares approximation error relative to
`layerZeroSubspace (fun _ ↦ G₀)`. -/
theorem IsRegularOfDegree.layerZeroApproxError_blockModulated_eq_zero {d : ℕ}
    (hreg : G₀.IsRegularOfDegree d) (hd : 0 < d) (ω : ℝ) (c : Fin T → ℝ) :
    layerZeroApproxError (fun _ : Fin T ↦ G₀)
        (WithLp.toLp 2 (fun q : Fin T × V ↦ c q.1 * (sqrtPerturbedDegMatrix G₀ ω *ᵥ 1) q.2)) =
      0 :=
  (layerZeroApproxError_eq_zero_iff _ _).mpr
    (IsRegularOfDegree.mem_layerZeroSubspace_blockModulated hreg hd ω c)

end RegularExactness

/-! ### 2. Uncoupled Spectral Gap and Quantitative Perturbation Bounds -/

section SingleLayerGap

variable {V : Type*} [Fintype V]

/-- Normalized algebraic connectivity `λ₂(L)` of a simple graph `G₀` on a nontrivial finite vertex
set, defined as the index-`1` entry of the canonical ascending normalized Laplacian spectrum
`SimpleGraph.ascNormLapEigenvalue`. -/
@[expose] noncomputable def normLapSecondEigenvalue [Nontrivial V] (G₀ : SimpleGraph V) : ℝ :=
  G₀.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩

/-- Definitional expansion of `normLapSecondEigenvalue`. -/
theorem normLapSecondEigenvalue_def [Nontrivial V] (G₀ : SimpleGraph V) :
    normLapSecondEigenvalue G₀ = G₀.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := rfl

/-- The normalized second eigenvalue `normLapSecondEigenvalue G₀` is nonnegative. -/
theorem normLapSecondEigenvalue_nonneg [Nontrivial V] (G₀ : SimpleGraph V) :
    0 ≤ normLapSecondEigenvalue G₀ :=
  G₀.ascNormLapEigenvalue_nonneg _

/-- The normalized second eigenvalue `normLapSecondEigenvalue G₀` is at most `2`. -/
theorem normLapSecondEigenvalue_le_two [Nontrivial V] (G₀ : SimpleGraph V) :
    normLapSecondEigenvalue G₀ ≤ 2 :=
  G₀.ascNormLapEigenvalue_le_two _

/-- On the disconnected edgeless graph `⊥`, `normLapSecondEigenvalue` vanishes, witnessing that
connectedness is required for positivity. -/
@[simp] theorem normLapSecondEigenvalue_bot [Nontrivial V] :
    normLapSecondEigenvalue (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [normLapSecondEigenvalue_def, SimpleGraph.ascNormLapEigenvalue_apply]
  let hH := (⊥ : SimpleGraph V).isHermitian_normLapMatrix
  have hzero : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr SimpleGraph.normLapMatrix_bot
  rw [← hH.eigenvalues_apply_equivOfCardEq _, hzero, Pi.zero_apply]

/-- On a connected simple graph over a finite vertex type, `G₀.normLapMatrix` has rank
`Fintype.card V - 1`. -/
theorem Connected.rank_normLapMatrix [DecidableEq V] {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    (hconn : G₀.Connected) : G₀.normLapMatrix.rank = Fintype.card V - 1 := by
  classical
  have hker : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' G₀.normLapMatrix)) = 1 := by
    rw [G₀.finrank_ker_toLin'_normLapMatrix, ← Nat.card_eq_fintype_card,
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' G₀.normLapMatrix)
  rw [Module.finrank_pi, hker] at hrn
  have hrank : G₀.normLapMatrix.rank =
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' G₀.normLapMatrix)) := rfl
  omega

/-- On a connected simple graph over a nontrivial vertex type, the normalized algebraic connectivity
`normLapSecondEigenvalue G₀` is strictly positive. -/
theorem Connected.normLapSecondEigenvalue_pos [Nontrivial V] {G₀ : SimpleGraph V}
    (hconn : G₀.Connected) : 0 < normLapSecondEigenvalue G₀ :=
  G₀.ascNormLapEigenvalue_one_pos_iff_connected.mpr hconn

/-- Rayleigh-quotient spectral-gap bound: for every `u : EuclideanSpace ℝ V` orthogonal to
`G₀.sqrtDegMatrix *ᵥ 1`, `normLapSecondEigenvalue G₀ * ‖u‖ ^ 2 ≤ ⟪u, L u⟫_ℝ`. -/
theorem Connected.normLapSecondEigenvalue_mul_norm_sq_le_inner [DecidableEq V] [Nontrivial V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected)
    {u : EuclideanSpace ℝ V}
    (hu : ⟪u, WithLp.toLp 2 (G₀.sqrtDegMatrix *ᵥ 1)⟫_ℝ = 0) :
    normLapSecondEigenvalue G₀ * ‖u‖ ^ 2 ≤
      ⟪u, Matrix.toEuclideanLin G₀.normLapMatrix u⟫_ℝ := by
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  let Tlin := Matrix.toEuclideanLin G₀.normLapMatrix
  have hSymm : Tlin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G₀.isHermitian_normLapMatrix
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := finrank_euclideanSpace
  let b := hSymm.eigenvectorBasis hn
  let ilast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have heig_last : hSymm.eigenvalues hn ilast = 0 := by
    change G₀.isHermitian_normLapMatrix.eigenvalues₀ ilast = 0
    exact G₀.posSemidef_normLapMatrix.eigenvalues₀_eq_zero_of_rank_le
      (Connected.rank_normLapMatrix hconn).le ilast le_rfl
  have hblast_ker : G₀.normLapMatrix *ᵥ (b ilast).ofLp = 0 := by
    have happ := hSymm.apply_eigenvectorBasis hn ilast
    simp only [heig_last, RCLike.ofReal_zero, zero_smul] at happ
    simpa only [Tlin, b, Matrix.toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp happ
  obtain ⟨c, hc⟩ :=
    (normLapMatrix_mulVec_eq_zero_iff_of_connected hconn (b ilast).ofLp).mp hblast_ker
  have hblast_eq : b ilast = c • WithLp.toLp 2 (G₀.sqrtDegMatrix *ᵥ 1) :=
    WithLp.ofLp_injective 2 hc
  have hcoord_last : b.repr u ilast = 0 := by
    rw [b.repr_apply_apply, hblast_eq, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm, hu, mul_zero]
  have hquad := hSymm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn u
  simp only [RCLike.re_to_real] at hquad
  rw [real_inner_comm, hquad]
  have hparseval :
      normLapSecondEigenvalue G₀ * ‖u‖ ^ 2 =
        ∑ i : Fin (Fintype.card V), normLapSecondEigenvalue G₀ * ‖b.repr u i‖ ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    simpa only [b.repr_apply_apply] using (b.sum_sq_norm_inner_right u).symm
  rw [hparseval]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eq_or_ne i ilast with rfl | hne
  · change normLapSecondEigenvalue G₀ * ‖b.repr u ilast‖ ^ 2 ≤
      hSymm.eigenvalues hn ilast * ‖b.repr u ilast‖ ^ 2
    simp [hcoord_last]
  · have hi_le : i ≤ (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev := by
      rw [Fin.le_iff_val_le_val, Fin.val_rev]
      have hilt := i.isLt
      have hne_val : (i : ℕ) ≠ Fintype.card V - 1 := fun h ↦ hne (Fin.ext h)
      change (i : ℕ) ≤ Fintype.card V - (1 + 1)
      omega
    have heig_le : normLapSecondEigenvalue G₀ ≤ hSymm.eigenvalues hn i := by
      rw [normLapSecondEigenvalue_def, SimpleGraph.ascNormLapEigenvalue_apply]
      exact G₀.isHermitian_normLapMatrix.eigenvalues₀_antitone hi_le
    exact mul_le_mul_of_nonneg_right heig_le (sq_nonneg _)

/-- Operator coercivity of `G₀.normLapMatrix` on the orthogonal complement of
`G₀.sqrtDegMatrix *ᵥ 1`: `normLapSecondEigenvalue G₀ * ‖u‖ ≤ ‖L u‖`. -/
theorem Connected.normLapSecondEigenvalue_mul_norm_le [DecidableEq V] [Nontrivial V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected)
    {u : EuclideanSpace ℝ V}
    (hu : ⟪u, WithLp.toLp 2 (G₀.sqrtDegMatrix *ᵥ 1)⟫_ℝ = 0) :
    normLapSecondEigenvalue G₀ * ‖u‖ ≤ ‖Matrix.toEuclideanLin G₀.normLapMatrix u‖ := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hinner := Connected.normLapSecondEigenvalue_mul_norm_sq_le_inner hconn hu
    have hcs :
        ⟪u, Matrix.toEuclideanLin G₀.normLapMatrix u⟫_ℝ ≤
          ‖u‖ * ‖Matrix.toEuclideanLin G₀.normLapMatrix u‖ :=
      real_inner_le_norm u _
    have hmul :
        ‖u‖ * (normLapSecondEigenvalue G₀ * ‖u‖) ≤
          ‖u‖ * ‖Matrix.toEuclideanLin G₀.normLapMatrix u‖ := by
      calc ‖u‖ * (normLapSecondEigenvalue G₀ * ‖u‖)
          = normLapSecondEigenvalue G₀ * ‖u‖ ^ 2 := by ring
        _ ≤ ⟪u, Matrix.toEuclideanLin G₀.normLapMatrix u⟫_ℝ := hinner
        _ ≤ ‖u‖ * ‖Matrix.toEuclideanLin G₀.normLapMatrix u‖ := hcs
    exact le_of_mul_le_mul_left hmul hpos

end SingleLayerGap

section UncoupledGapAndPerturbation

variable {T : ℕ} {V : Type*} [Fintype V]

/-- Minimum normalized algebraic connectivity `min_t λ₂(L^t)` across all `T` time layers of a
temporal network `G`. -/
@[expose] noncomputable def uncoupledSpectralGap [NeZero T] [Nontrivial V]
    (G : Fin T → SimpleGraph V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun t : Fin T ↦ normLapSecondEigenvalue (G t)

/-- Definitional expansion of `uncoupledSpectralGap`. -/
theorem uncoupledSpectralGap_def [NeZero T] [Nontrivial V] (G : Fin T → SimpleGraph V) :
    uncoupledSpectralGap G =
      Finset.univ.inf' Finset.univ_nonempty fun t : Fin T ↦ normLapSecondEigenvalue (G t) := rfl

/-- `uncoupledSpectralGap G` bounds every single-layer second eigenvalue from below. -/
theorem uncoupledSpectralGap_le [NeZero T] [Nontrivial V] (G : Fin T → SimpleGraph V) (t : Fin T) :
    uncoupledSpectralGap G ≤ normLapSecondEigenvalue (G t) :=
  Finset.inf'_le _ (Finset.mem_univ t)

@[simp, grind =] theorem le_uncoupledSpectralGap_iff [NeZero T] [Nontrivial V]
    (G : Fin T → SimpleGraph V) {c : ℝ} :
    c ≤ uncoupledSpectralGap G ↔ ∀ t : Fin T, c ≤ normLapSecondEigenvalue (G t) := by
  rw [uncoupledSpectralGap_def, Finset.le_inf'_iff]
  simp

/-- For a constant temporal network `fun _ ↦ G₀`, `uncoupledSpectralGap` equals
`normLapSecondEigenvalue G₀`. -/
@[simp] theorem uncoupledSpectralGap_const [NeZero T] [Nontrivial V] (G₀ : SimpleGraph V) :
    uncoupledSpectralGap (fun _ : Fin T ↦ G₀) = normLapSecondEigenvalue G₀ := by
  rw [uncoupledSpectralGap_def, Finset.inf'_const]

/-- When all `T` time layers are connected on a nontrivial vertex type,
`0 < uncoupledSpectralGap G`. -/
theorem uncoupledSpectralGap_pos [NeZero T] [Nontrivial V] {G : Fin T → SimpleGraph V}
    (hconn : ∀ t, (G t).Connected) : 0 < uncoupledSpectralGap G := by
  rw [uncoupledSpectralGap_def, Finset.lt_inf'_iff]
  exact fun t _ ↦ Connected.normLapSecondEigenvalue_pos (hconn t)

private lemma euclid_norm_sq_eq_sum_layers (x : EuclideanSpace ℝ (Fin T × V)) :
    ‖x‖ ^ 2 =
      ∑ t : Fin T, ‖(WithLp.toLp 2 fun u : V ↦ x.ofLp (t, u) : EuclideanSpace ℝ V)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

variable [DecidableEq V]

private lemma inner_slice_sqrtDeg_eq_inner_layerZeroEuclidVec (G : Fin T → SimpleGraph V)
    [∀ t, DecidableRel (G t).Adj] (w : EuclideanSpace ℝ (Fin T × V)) (t : Fin T) :
    ⟪(WithLp.toLp 2 fun u : V ↦ w.ofLp (t, u) : EuclideanSpace ℝ V),
        WithLp.toLp 2 ((G t).sqrtDegMatrix *ᵥ 1)⟫_ℝ =
      ⟪w, layerZeroEuclidVec G t⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct, dotProduct, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hrest :
      ∑ p ∈ Finset.univ.erase t,
          ∑ u : V, (layerZeroEuclidVec G t).ofLp (p, u) * w.ofLp (p, u) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun u _ ↦ by
      rw [layerZeroEuclidVec_apply_of_ne G t (Finset.ne_of_mem_erase hp) u, zero_mul]
  rw [hrest, add_zero]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [SimpleGraph.sqrtDegMatrix_mulVec_apply, Pi.one_apply, mul_one,
    layerZeroEuclidVec_apply_same]

/-- Blockwise Rayleigh coercivity of `supraNormLapMatrix G 0` on `(layerZeroSubspace G)ᗮ`. -/
theorem uncoupledSpectralGap_mul_norm_sq_le_inner [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {w : EuclideanSpace ℝ (Fin T × V)} (hw : w ∈ (layerZeroSubspace G)ᗮ) :
    uncoupledSpectralGap G * ‖w‖ ^ 2 ≤
      ⟪w, Matrix.toEuclideanLin (supraNormLapMatrix G 0) w⟫_ℝ := by
  let wt : Fin T → EuclideanSpace ℝ V := fun t ↦ WithLp.toLp 2 fun u ↦ w.ofLp (t, u)
  have horth (t : Fin T) : ⟪wt t, WithLp.toLp 2 ((G t).sqrtDegMatrix *ᵥ 1)⟫_ℝ = 0 := by
    rw [inner_slice_sqrtDeg_eq_inner_layerZeroEuclidVec]
    exact (mem_layerZeroSubspace_orthogonal_iff G w).mp hw t
  have hdecomp :
      ⟪w, Matrix.toEuclideanLin (supraNormLapMatrix G 0) w⟫_ℝ =
        ∑ t : Fin T, ⟪wt t, Matrix.toEuclideanLin (G t).normLapMatrix (wt t)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.toLpLin_apply, supraNormLapMatrix_zero_mulVec_apply, wt, WithLp.ofLp_toLp]
  rw [euclid_norm_sq_eq_sum_layers w, Finset.mul_sum, hdecomp]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  calc uncoupledSpectralGap G * ‖wt t‖ ^ 2
      ≤ normLapSecondEigenvalue (G t) * ‖wt t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (uncoupledSpectralGap_le G t) (sq_nonneg _)
    _ ≤ ⟪wt t, Matrix.toEuclideanLin (G t).normLapMatrix (wt t)⟫_ℝ :=
        Connected.normLapSecondEigenvalue_mul_norm_sq_le_inner (hconn t) (horth t)

/-- Blockwise operator coercivity of `supraNormLapMatrix G 0` on `(layerZeroSubspace G)ᗮ`:
`uncoupledSpectralGap G * ‖w‖ ≤ ‖ℒ⁰ w‖`. -/
theorem uncoupledSpectralGap_mul_norm_le [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {w : EuclideanSpace ℝ (Fin T × V)} (hw : w ∈ (layerZeroSubspace G)ᗮ) :
    uncoupledSpectralGap G * ‖w‖ ≤ ‖Matrix.toEuclideanLin (supraNormLapMatrix G 0) w‖ := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hinner := uncoupledSpectralGap_mul_norm_sq_le_inner hconn hw
    have hcs :
        ⟪w, Matrix.toEuclideanLin (supraNormLapMatrix G 0) w⟫_ℝ ≤
          ‖w‖ * ‖Matrix.toEuclideanLin (supraNormLapMatrix G 0) w‖ :=
      real_inner_le_norm w _
    have hmul :
        ‖w‖ * (uncoupledSpectralGap G * ‖w‖) ≤
          ‖w‖ * ‖Matrix.toEuclideanLin (supraNormLapMatrix G 0) w‖ := by
      calc ‖w‖ * (uncoupledSpectralGap G * ‖w‖)
          = uncoupledSpectralGap G * ‖w‖ ^ 2 := by ring
        _ ≤ ⟪w, Matrix.toEuclideanLin (supraNormLapMatrix G 0) w⟫_ℝ := hinner
        _ ≤ ‖w‖ * ‖Matrix.toEuclideanLin (supraNormLapMatrix G 0) w‖ := hcs
    exact le_of_mul_le_mul_left hmul hpos

/-- Quantitative least-squares eigenvector approximation bound: for any temporal network `G` of
connected graphs on a nontrivial vertex set, any matrix `L : Matrix (Fin T × V) (Fin T × V) ℝ`,
and any unit eigenvector `v` of `L` with eigenvalue `μ`, `layerZeroApproxError G v` is at most
`(|μ| + ‖L - supraNormLapMatrix G 0‖) / uncoupledSpectralGap G`. -/
theorem layerZeroApproxError_le_of_eigenvector [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {L : Matrix (Fin T × V) (Fin T × V) ℝ} {μ : ℝ} {v : EuclideanSpace ℝ (Fin T × V)}
    (hv_norm : ‖v‖ = 1) (hv_eig : Matrix.toEuclideanLin L v = μ • v) :
    layerZeroApproxError G v ≤
      (|μ| + ‖L - supraNormLapMatrix G 0‖) / uncoupledSpectralGap G := by
  let L₀ := supraNormLapMatrix G 0
  let p := (layerZeroSubspace G).starProjection v
  let w := v - p
  have hw_orth : w ∈ (layerZeroSubspace G)ᗮ :=
    (layerZeroSubspace G).sub_starProjection_mem_orthogonal v
  have hp_mem : p ∈ layerZeroSubspace G := (layerZeroSubspace G).starProjection_apply_mem v
  have hL₀_p : Matrix.toEuclideanLin L₀ p = 0 :=
    toEuclideanLin_supraNormLapMatrix_zero_eq_zero_of_mem G hp_mem
  have hL₀_w : Matrix.toEuclideanLin L₀ w = μ • v - Matrix.toEuclideanLin (L - L₀) v := by
    calc Matrix.toEuclideanLin L₀ w
        = Matrix.toEuclideanLin L₀ v - Matrix.toEuclideanLin L₀ p := map_sub _ v p
      _ = Matrix.toEuclideanLin L₀ v := by rw [hL₀_p, sub_zero]
      _ = Matrix.toEuclideanLin L v - Matrix.toEuclideanLin (L - L₀) v := by
          rw [map_sub, LinearMap.sub_apply, sub_sub_cancel]
      _ = μ • v - Matrix.toEuclideanLin (L - L₀) v := by rw [hv_eig]
  have hdiff_le : ‖Matrix.toEuclideanLin (L - L₀) v‖ ≤ ‖L - L₀‖ := by
    calc ‖Matrix.toEuclideanLin (L - L₀) v‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L - L₀) v‖ := by rw [Matrix.toEuclideanCLM_apply]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L - L₀)‖ * ‖v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (L - L₀)).le_opNorm v
      _ = ‖L - L₀‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm, mul_one]
  have hcoercive : uncoupledSpectralGap G * ‖w‖ ≤ |μ| + ‖L - L₀‖ := by
    calc uncoupledSpectralGap G * ‖w‖
        ≤ ‖Matrix.toEuclideanLin L₀ w‖ := uncoupledSpectralGap_mul_norm_le hconn hw_orth
      _ = ‖μ • v - Matrix.toEuclideanLin (L - L₀) v‖ := by rw [hL₀_w]
      _ ≤ ‖μ • v‖ + ‖Matrix.toEuclideanLin (L - L₀) v‖ := norm_sub_le _ _
      _ = |μ| + ‖Matrix.toEuclideanLin (L - L₀) v‖ := by
          rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      _ ≤ |μ| + ‖L - L₀‖ := add_le_add_right hdiff_le _
  rw [layerZeroApproxError_eq_norm_sub_starProjection,
    le_div_iff₀ (uncoupledSpectralGap_pos hconn), mul_comm]
  exact hcoercive

/-- When all `T` time layers are connected on a nontrivial vertex type, `supraNormLapMatrix G 0`
has rank `Fintype.card (Fin T × V) - T`. -/
theorem rank_supraNormLapMatrix_zero [Nontrivial V] {G : Fin T → SimpleGraph V}
    [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected) :
    (supraNormLapMatrix G 0).rank = Fintype.card (Fin T × V) - T := by
  have hker := finrank_ker_supraNormLapMatrix_zero G hconn
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (supraNormLapMatrix G 0))
  rw [Module.finrank_pi, hker] at hrn
  have hcard : T ≤ Fintype.card (Fin T × V) := by
    have hV : 1 < Fintype.card V := Fintype.one_lt_card
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right T (by omega)
  have hrank : (supraNormLapMatrix G 0).rank =
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' (supraNormLapMatrix G 0))) := rfl
  omega

/-- The `T` smallest sorted eigenvalues of `supraNormLapMatrix G 0` vanish when all layers are
connected on a nontrivial vertex type. -/
theorem eigenvalues₀_supraNormLapMatrix_zero_eq_zero [Nontrivial V] {G : Fin T → SimpleGraph V}
    [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {i : Fin (Fintype.card (Fin T × V))} (hi : Fintype.card (Fin T × V) - T ≤ (i : ℕ)) :
    (isHermitian_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl)).eigenvalues₀ i = 0 :=
  (posSemidef_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ le_rfl)).eigenvalues₀_eq_zero_of_rank_le
    (rank_supraNormLapMatrix_zero hconn).le i hi

/-- Every sorted eigenvalue of `supraNormLapMatrix G 0` strictly preceding the `T` zero eigenvalues
is bounded below by `uncoupledSpectralGap G`. -/
theorem uncoupledSpectralGap_le_eigenvalues₀_supraNormLapMatrix_zero [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {i : Fin (Fintype.card (Fin T × V))} (hi : (i : ℕ) < Fintype.card (Fin T × V) - T) :
    uncoupledSpectralGap G ≤
      (isHermitian_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl)).eigenvalues₀ i := by
  let hL₀ := isHermitian_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl)
  let T₀ := Matrix.toEuclideanLin (supraNormLapMatrix G 0)
  have hSymm : T₀.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL₀
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin T × V)) = Fintype.card (Fin T × V) :=
    finrank_euclideanSpace
  have hdim :
      (i : ℕ) + 1 ≤ Module.finrank ℝ (layerZeroSubspace G)ᗮ := by
    have horth := (layerZeroSubspace G).finrank_add_finrank_orthogonal
    rw [finrank_layerZeroSubspace G hconn, hn] at horth
    omega
  obtain ⟨w, hw_mem, hw_norm, hw_le⟩ :=
    hSymm.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hn i (layerZeroSubspace G)ᗮ hdim
  simp only [RCLike.re_to_real] at hw_le
  have hcoercive := uncoupledSpectralGap_mul_norm_sq_le_inner hconn hw_mem
  rw [hw_norm, one_pow, mul_one, real_inner_comm] at hcoercive
  exact hcoercive.trans hw_le

/-- Weyl enclosure for the `T` smallest sorted eigenvalues of any positive-semidefinite matrix `L`:
each lies in `[0, ‖L - supraNormLapMatrix G 0‖]`. -/
theorem small_eigenvalues₀_le_norm_sub_supraNormLapMatrix_zero [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {L : Matrix (Fin T × V) (Fin T × V) ℝ} (hL : L.PosSemidef)
    {i : Fin (Fintype.card (Fin T × V))} (hi : Fintype.card (Fin T × V) - T ≤ (i : ℕ)) :
    0 ≤ hL.isHermitian.eigenvalues₀ i ∧
      hL.isHermitian.eigenvalues₀ i ≤ ‖L - supraNormLapMatrix G 0‖ := by
  refine ⟨hL.eigenvalues₀_nonneg i, ?_⟩
  let hL₀ := isHermitian_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl)
  have hweyl := hL.isHermitian.abs_eigenvalues₀_sub_le_norm hL₀ i
  rw [eigenvalues₀_supraNormLapMatrix_zero_eq_zero hconn hi, sub_zero,
    abs_of_nonneg (hL.eigenvalues₀_nonneg i)] at hweyl
  exact hweyl

/-- Weyl lower bound for all higher eigenvalues (`i < card - T`), formalizing the spectral jump at
index `T + 1` once `2 * ‖L - supraNormLapMatrix G 0‖ < uncoupledSpectralGap G`. -/
theorem uncoupledSpectralGap_sub_norm_le_large_eigenvalues₀ [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {L : Matrix (Fin T × V) (Fin T × V) ℝ} (hL : L.PosSemidef)
    {i : Fin (Fintype.card (Fin T × V))} (hi : (i : ℕ) < Fintype.card (Fin T × V) - T) :
    uncoupledSpectralGap G - ‖L - supraNormLapMatrix G 0‖ ≤ hL.isHermitian.eigenvalues₀ i := by
  let hL₀ := isHermitian_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl)
  have hgap := uncoupledSpectralGap_le_eigenvalues₀_supraNormLapMatrix_zero hconn hi
  have hweyl := (abs_le.mp (hL.isHermitian.abs_eigenvalues₀_sub_le_norm hL₀ i)).1
  linarith

/-- Perturbation bound for any unit eigenvector `v` of `L` paired to an eigenvalue
`0 ≤ μ ≤ ‖L - supraNormLapMatrix G 0‖`:
`layerZeroApproxError G v ≤ 2 * ‖L - supraNormLapMatrix G 0‖ / uncoupledSpectralGap G`. -/
theorem layerZeroApproxError_le_two_mul_norm_sub_div [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {L : Matrix (Fin T × V) (Fin T × V) ℝ} {μ : ℝ} {v : EuclideanSpace ℝ (Fin T × V)}
    (hv_norm : ‖v‖ = 1) (hv_eig : Matrix.toEuclideanLin L v = μ • v) (hμ_nonneg : 0 ≤ μ)
    (hμ_le : μ ≤ ‖L - supraNormLapMatrix G 0‖) :
    layerZeroApproxError G v ≤
      2 * ‖L - supraNormLapMatrix G 0‖ / uncoupledSpectralGap G := by
  calc layerZeroApproxError G v
      ≤ (|μ| + ‖L - supraNormLapMatrix G 0‖) / uncoupledSpectralGap G :=
        layerZeroApproxError_le_of_eigenvector hconn hv_norm hv_eig
    _ ≤ 2 * ‖L - supraNormLapMatrix G 0‖ / uncoupledSpectralGap G := by
        refine div_le_div_of_nonneg_right ?_ (uncoupledSpectralGap_pos hconn).le
        rw [abs_of_nonneg hμ_nonneg]
        linarith

/-- Specialization of `layerZeroApproxError_le_two_mul_norm_sub_div` to any unit eigenvector of a
positive-semidefinite matrix `L` paired to one of its `T` smallest sorted eigenvalues. -/
theorem layerZeroApproxError_le_two_mul_norm_sub_div_of_small_eigenvalue [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {L : Matrix (Fin T × V) (Fin T × V) ℝ} (hL : L.PosSemidef)
    {i : Fin (Fintype.card (Fin T × V))} (hi : Fintype.card (Fin T × V) - T ≤ (i : ℕ))
    {v : EuclideanSpace ℝ (Fin T × V)} (hv_norm : ‖v‖ = 1)
    (hv_eig : Matrix.toEuclideanLin L v = (hL.isHermitian.eigenvalues₀ i) • v) :
    layerZeroApproxError G v ≤
      2 * ‖L - supraNormLapMatrix G 0‖ / uncoupledSpectralGap G := by
  obtain ⟨h0, hle⟩ := small_eigenvalues₀_le_norm_sub_supraNormLapMatrix_zero hconn hL hi
  exact layerZeroApproxError_le_two_mul_norm_sub_div hconn hv_norm hv_eig h0 hle

/-- Complementary lower bound for any unit eigenvector `v` of `L` paired to a positive eigenvalue
`0 < μ`: `1 - (‖L - supraNormLapMatrix G 0‖ / μ) ^ 2 ≤ layerZeroApproxError G v ^ 2`. -/
theorem one_sub_div_sq_le_sq_layerZeroApproxError_of_eigenvector
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj]
    {L : Matrix (Fin T × V) (Fin T × V) ℝ} {μ : ℝ} {v : EuclideanSpace ℝ (Fin T × V)}
    (hμ : 0 < μ) (hv_norm : ‖v‖ = 1) (hv_eig : Matrix.toEuclideanLin L v = μ • v) :
    1 - (‖L - supraNormLapMatrix G 0‖ / μ) ^ 2 ≤ layerZeroApproxError G v ^ 2 := by
  let L₀ := supraNormLapMatrix G 0
  let p := (layerZeroSubspace G).starProjection v
  let w := v - p
  have hp_mem : p ∈ layerZeroSubspace G := (layerZeroSubspace G).starProjection_apply_mem v
  have hw_orth : w ∈ (layerZeroSubspace G)ᗮ :=
    (layerZeroSubspace G).sub_starProjection_mem_orthogonal v
  have hpw_inner : ⟪p, w⟫_ℝ = 0 := hw_orth p hp_mem
  have hv_split : v = p + w := by simp [w]
  have hpyth : ‖p‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    have hsq := norm_add_sq_real p w
    rw [← hv_split, hv_norm, one_pow, hpw_inner, mul_zero, add_zero] at hsq
    linarith
  have hp_inner_v : ⟪p, v⟫_ℝ = ‖p‖ ^ 2 := by
    rw [hv_split, inner_add_right, hpw_inner, add_zero, real_inner_self_eq_norm_sq]
  have hL₀_symm : (Matrix.toEuclideanLin L₀).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl))
  have hL₀_p : Matrix.toEuclideanLin L₀ p = 0 :=
    toEuclideanLin_supraNormLapMatrix_zero_eq_zero_of_mem G hp_mem
  have hp_inner_L₀v : ⟪p, Matrix.toEuclideanLin L₀ v⟫_ℝ = 0 := by
    rw [← hL₀_symm p v, hL₀_p, inner_zero_left]
  have hdiff_le : ‖Matrix.toEuclideanLin (L - L₀) v‖ ≤ ‖L - L₀‖ := by
    calc ‖Matrix.toEuclideanLin (L - L₀) v‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L - L₀) v‖ := by rw [Matrix.toEuclideanCLM_apply]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (L - L₀)‖ * ‖v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (L - L₀)).le_opNorm v
      _ = ‖L - L₀‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv_norm, mul_one]
  have hmul_sq : μ * ‖p‖ ^ 2 ≤ ‖p‖ * ‖L - L₀‖ := by
    calc μ * ‖p‖ ^ 2
        = μ * ⟪p, v⟫_ℝ := by rw [hp_inner_v]
      _ = ⟪p, μ • v⟫_ℝ := by rw [inner_smul_right]
      _ = ⟪p, Matrix.toEuclideanLin L v⟫_ℝ := by rw [hv_eig]
      _ = ⟪p, Matrix.toEuclideanLin L v - Matrix.toEuclideanLin L₀ v⟫_ℝ := by
          rw [inner_sub_right, hp_inner_L₀v, sub_zero]
      _ = ⟪p, Matrix.toEuclideanLin (L - L₀) v⟫_ℝ := by
          rw [map_sub, LinearMap.sub_apply]
      _ ≤ ‖p‖ * ‖Matrix.toEuclideanLin (L - L₀) v‖ := real_inner_le_norm p _
      _ ≤ ‖p‖ * ‖L - L₀‖ := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg p)
  have hp_le : ‖p‖ ≤ ‖L - L₀‖ / μ := by
    rcases eq_or_ne p 0 with hp0 | hp0
    · rw [hp0, norm_zero]
      exact div_nonneg (norm_nonneg _) hμ.le
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hmul : ‖p‖ * (μ * ‖p‖) ≤ ‖p‖ * ‖L - L₀‖ := by
        calc ‖p‖ * (μ * ‖p‖) = μ * ‖p‖ ^ 2 := by ring
          _ ≤ ‖p‖ * ‖L - L₀‖ := hmul_sq
      have hμp : μ * ‖p‖ ≤ ‖L - L₀‖ := le_of_mul_le_mul_left hmul hp_pos
      rw [le_div_iff₀ hμ, mul_comm]
      exact hμp
  have hp_sq_le : ‖p‖ ^ 2 ≤ (‖L - L₀‖ / μ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg p) hp_le 2
  rw [layerZeroApproxError_eq_norm_sub_starProjection]
  change 1 - (‖L - L₀‖ / μ) ^ 2 ≤ ‖w‖ ^ 2
  linarith

/-- Specialization of `one_sub_div_sq_le_sq_layerZeroApproxError_of_eigenvector` to any unit
eigenvector of a positive-semidefinite matrix `L` paired to one of its higher eigenvalues
(`i < card - T`) whenever `‖L - supraNormLapMatrix G 0‖ < uncoupledSpectralGap G`. -/
theorem one_sub_div_sq_le_sq_layerZeroApproxError_of_large_eigenvalue [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {L : Matrix (Fin T × V) (Fin T × V) ℝ} (hL : L.PosSemidef)
    {i : Fin (Fintype.card (Fin T × V))} (hi : (i : ℕ) < Fintype.card (Fin T × V) - T)
    (hsmall : ‖L - supraNormLapMatrix G 0‖ < uncoupledSpectralGap G)
    {v : EuclideanSpace ℝ (Fin T × V)} (hv_norm : ‖v‖ = 1)
    (hv_eig : Matrix.toEuclideanLin L v = (hL.isHermitian.eigenvalues₀ i) • v) :
    1 - (‖L - supraNormLapMatrix G 0‖ /
          (uncoupledSpectralGap G - ‖L - supraNormLapMatrix G 0‖)) ^ 2 ≤
      layerZeroApproxError G v ^ 2 := by
  have hgap_pos : 0 < uncoupledSpectralGap G - ‖L - supraNormLapMatrix G 0‖ :=
    sub_pos.mpr hsmall
  have hμ_ge :
      uncoupledSpectralGap G - ‖L - supraNormLapMatrix G 0‖ ≤ hL.isHermitian.eigenvalues₀ i :=
    uncoupledSpectralGap_sub_norm_le_large_eigenvalues₀ hconn hL hi
  have hμ_pos : 0 < hL.isHermitian.eigenvalues₀ i := lt_of_lt_of_le hgap_pos hμ_ge
  have hbase :=
    one_sub_div_sq_le_sq_layerZeroApproxError_of_eigenvector (G := G) hμ_pos hv_norm hv_eig
  have hdiv :
      ‖L - supraNormLapMatrix G 0‖ / hL.isHermitian.eigenvalues₀ i ≤
        ‖L - supraNormLapMatrix G 0‖ /
          (uncoupledSpectralGap G - ‖L - supraNormLapMatrix G 0‖) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hgap_pos hμ_ge
  have hsq :
      (‖L - supraNormLapMatrix G 0‖ / hL.isHermitian.eigenvalues₀ i) ^ 2 ≤
        (‖L - supraNormLapMatrix G 0‖ /
          (uncoupledSpectralGap G - ‖L - supraNormLapMatrix G 0‖)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hμ_pos.le) hdiv 2
  linarith

end UncoupledGapAndPerturbation

end Papers.arxiv_2301_13159
