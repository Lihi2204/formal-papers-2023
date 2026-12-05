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

public import Papers.arxiv_2301_04560.DelayTangentSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Linearized Delay-Embedded Dynamics and FastSSM Reduction (`arXiv:2301.04560v1`)

This module formalizes the induced delay-embedded dynamics, spectral diagonalization,
observable independence, and `fastSSM` reduced-coordinate theorems from Joar Axås and George
Haller, *Model reduction for nonlinearizable dynamics via delay-embedded spectral submanifolds*
(`arXiv:2301.04560v1`, Sections 2.2, 3.1–3.2, and Appendix A.2):

1. **Chart-induced reduced and delay-embedded vector fields**:
   - `chartReducedVectorField` and `delayEmbeddedVectorField` modeling the induced dynamics
     `f̃ = DS ∘ v ∘ c_M.φ ∘ c_tilde.ψ` on the delay-embedded manifold `Mtilde`.
   - Flow-conjugacy derivative identity `hasDerivAt_delayConjugateFlow_zero` and equilibrium
     vanishing `delayEmbeddedVectorField_center`.
2. **Theorem 2**:
   - `hasFDerivAt_delayEmbeddedVectorField_center`: exact chain-rule differential
     `Df̃(q) = DS(0) ∘ A ∘ Dc_M.φ(0) ∘ Dc_tilde.ψ(q)` at `q = delayFixedPoint p (μ 0)`.
   - `thm_diag_eigenvector`: every column `(delayVandermonde p lam τ).col k` is an eigenvector of
     `complexifyLin (fderiv ℝ f̃ q).toLinearMap` with eigenvalue `lam k`.
   - `thm_diag_on_tangent` and `thm_diag`: action of `complexifyLin (fderiv ℝ f̃ q).toLinearMap` as
     `V * Matrix.diagonal lam * V.pinv` on the delay tangent space, intrinsic `o(‖y - q‖)` Taylor
     expansion along `𝓝[Mtilde] q` for arbitrary charts `c_tilde`, global `V Λ V†` operator
     identity under orthogonal-projection retractions (`thm_diag_of_orthogonal_retraction`), and
     the global linear-system specialization (`p = n`).
3. **Corollary 1**:
   - `thm_noobs`: two dynamical systems (possibly with distinct state dimensions `n₁, n₂`,
     eigenvectors `e₁, e₂`, nonlinearities `g₁, g₂`, and generic scalar observables `μ₁, μ₂`)
     sharing active eigenvalues `lam` and timelag `τ` have identical delay tangent spaces,
     identical delay eigenvectors, and identical linearized tangent-space dynamics.
4. **FastSSM coordinate projection, normal-form conjugacy, and delay orthogonality cost**:
   - `projReducedCoords_eq_id_on_range`,
     `projReducedCoords_diagonalizes_linearized`,
     `normalFormConjugacyResidual_eq_zero_iff`, `hasDerivAt_polyLiftMap_comp_of_conjugacy`, and
     `delayOrthogonalityCost_eq_zero_iff_vandermonde_orthogonal`.

## Source correspondence

* `delaypaper.tex`:
  - Section 2.2, Eq. (2)–(8): `projReducedCoords_eq_id_on_range`,
    `projReducedCoords_diagonalizes_linearized`, `normalFormConjugacyResidual_eq_zero_iff`,
    `hasDerivAt_polyLiftMap_comp_of_conjugacy`.
  - Section 3.1, Theorem 2 & Corollary 1: `thm_diag_eigenvector`, `thm_diag_on_tangent`, `thm_diag`,
    `thm_diag_of_orthogonal_retraction`, `thm_noobs`.
  - Section 3.2, Eq. (19):
    `delayOrthogonalityCost_sq_eq_sum`,
    `delayOrthogonalityCost_eq_zero_iff_vandermonde_orthogonal`.
  - Appendix A.2: `chartReducedVectorField`,
    `delayEmbeddedVectorField`, `hasDerivAt_delayConjugateFlow_zero`,
    `hasFDerivAt_delayEmbeddedVectorField_center`, `linearSystem_delaySamplingMap_bijective`.
-/

public section

namespace Papers.arxiv_2301_04560

open Asymptotics Filter Matrix Set Topology
open scoped ComplexOrder NNReal Matrix.Norms.Frobenius

private lemma cast_one_le_ne_zero {k : ℕ∞} (hk : 1 ≤ k) : (k : WithTop ℕ∞) ≠ 0 := by
  have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  exact ne_of_gt (lt_of_lt_of_le (by decide) hk')

/-! ### 1. Chart-Induced Reduced and Delay-Embedded Vector Fields -/

section InducedDelayDynamics

/-- Chart-induced reduced vector field `f_red(u) = Dc_M.ψ(c_M.φ u)(v(c_M.φ u))` on `Fin d → ℝ`
associated with an ambient vector field `v` and a local submanifold chart `c_M`. -/
noncomputable def chartReducedVectorField {n d : ℕ} {k : ℕ∞} {M : Set (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (v : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin d → ℝ) : Fin d → ℝ :=
  fderiv ℝ c_M.ψ (c_M.φ u) (v (c_M.φ u))

/-- Definitional unfolding of `chartReducedVectorField`. -/
lemma chartReducedVectorField_def {n d : ℕ} {k : ℕ∞} {M : Set (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (v : (Fin n → ℝ) → (Fin n → ℝ)) :
    chartReducedVectorField c_M v = fun u ↦ fderiv ℝ c_M.ψ (c_M.φ u) (v (c_M.φ u)) := by
  rfl

/-- Evaluation of `chartReducedVectorField`. -/
@[simp, grind =]
lemma chartReducedVectorField_apply {n d : ℕ} {k : ℕ∞} {M : Set (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (v : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin d → ℝ) :
    chartReducedVectorField c_M v u = fderiv ℝ c_M.ψ (c_M.φ u) (v (c_M.φ u)) := by
  rfl

/-- If `v 0 = 0`, then `chartReducedVectorField c_M v` vanishes at `0`. -/
lemma chartReducedVectorField_zero {n d : ℕ} {k : ℕ∞} {M : Set (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {v : (Fin n → ℝ) → (Fin n → ℝ)} (hv0 : v 0 = 0) :
    chartReducedVectorField c_M v 0 = 0 := by
  rw [chartReducedVectorField_apply, c_M.φ_zero, hv0, map_zero]

/-- If `v` is locally flow-invariant along `M` at `c_M.φ u` (`u ∈ c_M.U`, `1 ≤ k`), then
`Dc_M.φ(u)(chartReducedVectorField c_M v u) = v(c_M.φ u)`. -/
theorem fderiv_φ_chartReducedVectorField_eq_of_flow {n d : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {u : Fin d → ℝ} (hu : u ∈ c_M.U)
    (hΦ0 : Φ 0 (c_M.φ u) = c_M.φ u)
    (hΦ_deriv : HasDerivAt (fun t ↦ Φ t (c_M.φ u)) (v (c_M.φ u)) 0)
    (hΦ_inv : ∀ᶠ t in 𝓝 (0 : ℝ), Φ t (c_M.φ u) ∈ M) :
    fderiv ℝ c_M.φ u (chartReducedVectorField c_M v u) = v (c_M.φ u) := by
  have hk0 := cast_one_le_ne_zero hk
  have hφu_mem : c_M.φ u ∈ M ∩ c_M.W := by
    rw [← c_M.image_φ]
    exact ⟨u, hu, rfl⟩
  have hφ_diff : DifferentiableAt ℝ c_M.φ u :=
    (c_M.contDiffOn_φ.contDiffAt (c_M.isOpen_U.mem_nhds hu)).differentiableAt hk0
  have hψ_diff : DifferentiableAt ℝ c_M.ψ (c_M.φ u) :=
    (c_M.contDiffOn_ψ.contDiffAt (c_M.isOpen_W.mem_nhds hφu_mem.2)).differentiableAt hk0
  have hψ_at0 : DifferentiableAt ℝ c_M.ψ (Φ 0 (c_M.φ u)) := hΦ0.symm ▸ hψ_diff
  have hγ_deriv :
      HasDerivAt (fun t ↦ c_M.ψ (Φ t (c_M.φ u))) (chartReducedVectorField c_M v u) 0 := by
    have h1 := hψ_at0.hasFDerivAt.comp_hasDerivAt 0 hΦ_deriv
    rwa [hΦ0] at h1
  have hγ0 : c_M.ψ (Φ 0 (c_M.φ u)) = u := by
    rw [hΦ0]
    exact c_M.left_inv u hu
  have hφ_at0 : DifferentiableAt ℝ c_M.φ (c_M.ψ (Φ 0 (c_M.φ u))) := hγ0.symm ▸ hφ_diff
  have hcomp_deriv :
      HasDerivAt (fun t ↦ c_M.φ (c_M.ψ (Φ t (c_M.φ u))))
        (fderiv ℝ c_M.φ u (chartReducedVectorField c_M v u)) 0 := by
    have h1 := hφ_at0.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    rwa [hγ0] at h1
  have hΦ_W : ∀ᶠ t in 𝓝 (0 : ℝ), Φ t (c_M.φ u) ∈ c_M.W := by
    have hcont : ContinuousAt (fun t ↦ Φ t (c_M.φ u)) 0 := hΦ_deriv.continuousAt
    exact hcont.preimage_mem_nhds (hΦ0.symm ▸ c_M.isOpen_W.mem_nhds hφu_mem.2)
  have hev_eq :
      (fun t ↦ c_M.φ (c_M.ψ (Φ t (c_M.φ u)))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t ↦ Φ t (c_M.φ u)) := by
    filter_upwards [hΦ_inv, hΦ_W] with t htM htW
    exact c_M.right_inv (Φ t (c_M.φ u)) ⟨htM, htW⟩
  exact (hcomp_deriv.congr_of_eventuallyEq hev_eq.symm).unique hΦ_deriv

/-- Induced delay-embedded vector field `f̃(y) = DS(c_M.φ(c_tilde.ψ y))(v(c_M.φ(c_tilde.ψ y)))`
in `Fin p → ℝ`. -/
noncomputable def delayEmbeddedVectorField {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    (S : (Fin n → ℝ) → (Fin p → ℝ))
    (v : (Fin n → ℝ) → (Fin n → ℝ))
    (y : Fin p → ℝ) : Fin p → ℝ :=
  fderiv ℝ S (c_M.φ (c_tilde.ψ y)) (v (c_M.φ (c_tilde.ψ y)))

/-- Definitional unfolding of `delayEmbeddedVectorField`. -/
lemma delayEmbeddedVectorField_def {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    (S : (Fin n → ℝ) → (Fin p → ℝ))
    (v : (Fin n → ℝ) → (Fin n → ℝ)) :
    delayEmbeddedVectorField c_M c_tilde S v =
      fun y ↦ fderiv ℝ S (c_M.φ (c_tilde.ψ y)) (v (c_M.φ (c_tilde.ψ y))) := by
  rfl

/-- Evaluation of `delayEmbeddedVectorField`. -/
@[simp, grind =]
lemma delayEmbeddedVectorField_apply {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    (S : (Fin n → ℝ) → (Fin p → ℝ))
    (v : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin p → ℝ) :
    delayEmbeddedVectorField c_M c_tilde S v y =
      fderiv ℝ S (c_M.φ (c_tilde.ψ y)) (v (c_M.φ (c_tilde.ψ y))) := by
  rfl

/-- If `v 0 = 0`, then `q` is an equilibrium of `delayEmbeddedVectorField c_M c_tilde S v`. -/
lemma delayEmbeddedVectorField_center {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    (S : (Fin n → ℝ) → (Fin p → ℝ))
    {v : (Fin n → ℝ) → (Fin n → ℝ)} (hv0 : v 0 = 0) :
    delayEmbeddedVectorField c_M c_tilde S v q = 0 := by
  rw [delayEmbeddedVectorField_apply, c_tilde.ψ_center, c_M.φ_zero, hv0, map_zero]

/-- Conjugate flow `Φ̃(t, y) = S(Φ(t, c_M.φ(c_tilde.ψ y)))` induced on delay-embedded
coordinates. -/
noncomputable def delayConjugateFlow {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    (S : (Fin n → ℝ) → (Fin p → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (y : Fin p → ℝ) : Fin p → ℝ :=
  S (Φ t (c_M.φ (c_tilde.ψ y)))

/-- Definitional unfolding of `delayConjugateFlow`. -/
lemma delayConjugateFlow_def {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    (S : (Fin n → ℝ) → (Fin p → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    delayConjugateFlow c_M c_tilde S Φ = fun t y ↦ S (Φ t (c_M.φ (c_tilde.ψ y))) := by
  rfl

/-- Evaluation of `delayConjugateFlow`. -/
@[simp, grind =]
lemma delayConjugateFlow_apply {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    (S : (Fin n → ℝ) → (Fin p → ℝ))
    (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (y : Fin p → ℝ) :
    delayConjugateFlow c_M c_tilde S Φ t y = S (Φ t (c_M.φ (c_tilde.ψ y))) := by
  rfl

/-- Flow-conjugacy derivative identity: differentiating
`t ↦ delayConjugateFlow c_M c_tilde S Φ t y` at `t = 0` yields
`delayEmbeddedVectorField c_M c_tilde S v y`. -/
theorem hasDerivAt_delayConjugateFlow_zero {n p d : ℕ} {k : ℕ∞}
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    {S : (Fin n → ℝ) → (Fin p → ℝ)} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {v : (Fin n → ℝ) → (Fin n → ℝ)} (y : Fin p → ℝ)
    (hΦ0 : Φ 0 (c_M.φ (c_tilde.ψ y)) = c_M.φ (c_tilde.ψ y))
    (hΦ_deriv : HasDerivAt (fun t ↦ Φ t (c_M.φ (c_tilde.ψ y))) (v (c_M.φ (c_tilde.ψ y))) 0)
    (hS_diff : DifferentiableAt ℝ S (c_M.φ (c_tilde.ψ y))) :
    HasDerivAt (fun t ↦ delayConjugateFlow c_M c_tilde S Φ t y)
      (delayEmbeddedVectorField c_M c_tilde S v y) 0 := by
  have hS0 : DifferentiableAt ℝ S (Φ 0 (c_M.φ (c_tilde.ψ y))) := hΦ0.symm ▸ hS_diff
  have h1 := hS0.hasFDerivAt.comp_hasDerivAt 0 hΦ_deriv
  rwa [hΦ0] at h1

/-- Reduced-coordinate representation of `delayEmbeddedVectorField`: when
`c_tilde.φ =ᶠ[𝓝 0] S ∘ c_M.φ` and `v (c_M.φ u) = Dc_M.φ(u)(chartReducedVectorField c_M v u)`,
`delayEmbeddedVectorField` agrees near `q` with
`Dc_tilde.φ(c_tilde.ψ y)(chartReducedVectorField c_M v (c_tilde.ψ y))`. -/
theorem delayEmbeddedVectorField_eventuallyEq_chartReduced {n p d : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    {S : (Fin n → ℝ) → (Fin p → ℝ)} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    (hS_cd : ContDiffAt ℝ 1 S 0)
    (hφ_eq : c_tilde.φ =ᶠ[𝓝 (0 : Fin d → ℝ)] S ∘ c_M.φ)
    (htang : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ),
      v (c_M.φ u) = fderiv ℝ c_M.φ u (chartReducedVectorField c_M v u)) :
    delayEmbeddedVectorField c_M c_tilde S v =ᶠ[𝓝 q]
      fun y ↦ fderiv ℝ c_tilde.φ (c_tilde.ψ y) (chartReducedVectorField c_M v (c_tilde.ψ y)) := by
  have hk0 := cast_one_le_ne_zero hk
  have hψ_cont : ContinuousAt c_tilde.ψ q :=
    (c_tilde.contDiffOn_ψ.contDiffAt
      (c_tilde.isOpen_W.mem_nhds c_tilde.center_mem_W)).continuousAt
  have hψ_tend : Tendsto c_tilde.ψ (𝓝 q) (𝓝 (0 : Fin d → ℝ)) := by
    simpa [c_tilde.ψ_center] using hψ_cont.tendsto
  have hφ_cont : ContinuousAt c_M.φ 0 :=
    (c_M.contDiffOn_φ.contDiffAt (c_M.isOpen_U.mem_nhds c_M.zero_mem_U)).continuousAt
  have hφ_tend : Tendsto c_M.φ (𝓝 (0 : Fin d → ℝ)) (𝓝 (0 : Fin n → ℝ)) := by
    simpa [c_M.φ_zero] using hφ_cont.tendsto
  obtain ⟨U_S, hU_S, p_S, hp_S⟩ := hS_cd 1 le_rfl
  rw [insert_eq_of_mem (mem_univ (0 : Fin n → ℝ)), nhdsWithin_univ] at hU_S
  obtain ⟨V_S, hV_S_sub, hV_S_open, h0_VS⟩ := mem_nhds_iff.mp hU_S
  have hS_diff_nhds : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), DifferentiableAt ℝ S x := by
    filter_upwards [hV_S_open.mem_nhds h0_VS] with x hx
    exact ((hp_S.differentiableOn one_ne_zero).mono hV_S_sub).differentiableAt
      (hV_S_open.mem_nhds hx)
  have hφ_diff_nhds : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), DifferentiableAt ℝ c_M.φ u := by
    filter_upwards [c_M.isOpen_U.mem_nhds c_M.zero_mem_U] with u hu
    exact (c_M.contDiffOn_φ.differentiableOn hk0).differentiableAt (c_M.isOpen_U.mem_nhds hu)
  obtain ⟨U_eq, hU_eq_sub, hU_eq_open, h0_Ueq⟩ := mem_nhds_iff.mp hφ_eq
  have hfderiv_eq :
      ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), fderiv ℝ c_tilde.φ u = fderiv ℝ (S ∘ c_M.φ) u := by
    filter_upwards [hU_eq_open.mem_nhds h0_Ueq] with u hu
    have h_at_u : c_tilde.φ =ᶠ[𝓝 u] S ∘ c_M.φ :=
      Filter.mem_of_superset (hU_eq_open.mem_nhds hu) hU_eq_sub
    exact h_at_u.fderiv_eq
  have hu_all :
      ∀ᶠ u in 𝓝 (0 : Fin d → ℝ),
        fderiv ℝ S (c_M.φ u) (v (c_M.φ u)) =
          fderiv ℝ c_tilde.φ u (chartReducedVectorField c_M v u) := by
    filter_upwards [htang, hfderiv_eq, hφ_diff_nhds, hφ_tend.eventually hS_diff_nhds] with
      u hu_tang hu_fd hu_φ hu_S
    rw [hu_tang, hu_fd, fderiv_comp u hu_S hu_φ, ContinuousLinearMap.comp_apply]
  exact hψ_tend.eventually hu_all

end InducedDelayDynamics

/-! ### 2. Differential at `q` and Theorem 2 -/

section Theorem2Diagonalization

/-- Chain-rule Fréchet derivative of `delayEmbeddedVectorField c_M c_tilde S v` at the
equilibrium `q`. -/
theorem hasFDerivAt_delayEmbeddedVectorField_center {n p d : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)} {q : Fin p → ℝ}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d q)
    {S : (Fin n → ℝ) → (Fin p → ℝ)}
    {v g : (Fin n → ℝ) → (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ}
    (hS : ContDiffAt ℝ 2 S 0)
    (hv : IsAutonomousSystemVectorField v A g) :
    HasFDerivAt (delayEmbeddedVectorField c_M c_tilde S v)
      ((fderiv ℝ S 0).comp
        (A.mulVecLin.toContinuousLinearMap.comp
          ((fderiv ℝ c_M.φ 0).comp (fderiv ℝ c_tilde.ψ q)))) q := by
  have hk0 := cast_one_le_ne_zero hk
  have hφ_at0 : ContDiffAt ℝ k c_M.φ 0 :=
    c_M.contDiffOn_φ.contDiffAt (c_M.isOpen_U.mem_nhds c_M.zero_mem_U)
  have hφ_diff : HasFDerivAt c_M.φ (fderiv ℝ c_M.φ 0) 0 :=
    (hφ_at0.differentiableAt hk0).hasFDerivAt
  have hL_cont : ContinuousAt (fun u ↦ fderiv ℝ S (c_M.φ u)) 0 := by
    have hS_cont : ContinuousAt (fderiv ℝ S) (c_M.φ 0) :=
      c_M.φ_zero.symm ▸ hS.continuousAt_fderiv (by decide)
    exact hS_cont.comp hφ_at0.continuousAt
  have hvc_zero : v (c_M.φ 0) = 0 := by
    rw [c_M.φ_zero, hv.apply_zero]
  have hvc_deriv :
      HasFDerivAt (fun u ↦ v (c_M.φ u))
        (A.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ c_M.φ 0)) 0 := by
    have hv_at0 : HasFDerivAt v A.mulVecLin.toContinuousLinearMap (c_M.φ 0) :=
      c_M.φ_zero.symm ▸ hv.hasFDerivAt_zero
    exact hv_at0.comp 0 hφ_diff
  have hH_deriv :
      HasFDerivAt (fun u ↦ fderiv ℝ S (c_M.φ u) (v (c_M.φ u)))
        ((fderiv ℝ S 0).comp
          (A.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ c_M.φ 0))) 0 := by
    have hraw := hasFDerivAt_clm_apply_of_zero hL_cont hvc_zero hvc_deriv
    rwa [c_M.φ_zero] at hraw
  have hψ_atq : ContDiffAt ℝ k c_tilde.ψ q :=
    c_tilde.contDiffOn_ψ.contDiffAt (c_tilde.isOpen_W.mem_nhds c_tilde.center_mem_W)
  have hψ_diff : HasFDerivAt c_tilde.ψ (fderiv ℝ c_tilde.ψ q) q :=
    (hψ_atq.differentiableAt hk0).hasFDerivAt
  have hH_atq :
      HasFDerivAt (fun u ↦ fderiv ℝ S (c_M.φ u) (v (c_M.φ u)))
        ((fderiv ℝ S 0).comp
          (A.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ c_M.φ 0))) (c_tilde.ψ q) :=
    c_tilde.ψ_center.symm ▸ hH_deriv
  have hcomp := hH_atq.comp q hψ_diff
  have hcomp_assoc :
      ((fderiv ℝ S 0).comp
          (A.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ c_M.φ 0))).comp
        (fderiv ℝ c_tilde.ψ q) =
      (fderiv ℝ S 0).comp
        (A.mulVecLin.toContinuousLinearMap.comp
          ((fderiv ℝ c_M.φ 0).comp (fderiv ℝ c_tilde.ψ q))) := by
    ext y
    rfl
  rwa [hcomp_assoc] at hcomp

/-- **Theorem 2 — Eigenvector property**:
Every column `(delayVandermonde p lam τ).col idx` of the delay Vandermonde matrix is an
eigenvector of the complexified differential
`complexifyLin (fderiv ℝ (delayEmbeddedVectorField c_M c_tilde S v) q).toLinearMap` with
eigenvalue `lam idx`. -/
theorem thm_diag_eigenvector {n p d : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)}
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d (delayFixedPoint p (μ 0)))
    {v g : (Fin n → ℝ) → (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hS : ContDiffAt ℝ 2 (delaySamplingMap (p := p) μ Φ τ) 0)
    (hv : IsAutonomousSystemVectorField v A g)
    (hμ : IsGenericScalarObservable μ e)
    (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e))
    (hφ_eq : c_tilde.φ =ᶠ[𝓝 (0 : Fin d → ℝ)] delaySamplingMap (p := p) μ Φ τ ∘ c_M.φ)
    (idx : Fin d) :
    complexifyLin
        (fderiv ℝ (delayEmbeddedVectorField c_M c_tilde (delaySamplingMap (p := p) μ Φ τ) v)
          (delayFixedPoint p (μ 0))).toLinearMap
        ((delayVandermonde p lam τ).col idx) =
      lam idx • (delayVandermonde p lam τ).col idx := by
  let S := delaySamplingMap (p := p) μ Φ τ
  let q := delayFixedPoint p (μ 0)
  let f_tilde := delayEmbeddedVectorField c_M c_tilde S v
  let v_k : Fin p → ℂ := (delayVandermonde p lam τ).col idx
  let c_k : ℂ := complexifyFunctional (fderiv ℝ μ 0).toLinearMap (e idx)
  have hk0 := cast_one_le_ne_zero hk
  have hμ' := isGenericScalarObservable_iff.mp hμ
  have hc_ne : c_k ≠ 0 := hμ'.2 idx
  have hSv_k : complexifyLin (fderiv ℝ S 0).toLinearMap (e idx) = c_k • v_k := by
    ext j
    rw [complexifyLin_fderiv_delaySamplingMap_eigenvector hμ'.1 hfix hΦ hΦ_var (he idx) j,
      Pi.smul_apply, smul_eq_mul]
    simp only [v_k, c_k, Matrix.col_apply, delayVandermonde_apply_eq_exp]
    congr 2
    push_cast
    ring
  have he_mem : e idx ∈ LinearMap.range (complexifyLin (fderiv ℝ c_M.φ 0).toLinearMap) := by
    rw [← complexifySubmodule_range, ← c_M.geomTangentSubspace_eq_range_fderiv_φ hk, hM]
    exact Submodule.subset_span ⟨idx, rfl⟩
  obtain ⟨u_k, hu_k⟩ := he_mem
  have hφ_diff : DifferentiableAt ℝ c_M.φ 0 :=
    (c_M.contDiffOn_φ.contDiffAt (c_M.isOpen_U.mem_nhds c_M.zero_mem_U)).differentiableAt hk0
  have hS_diff : DifferentiableAt ℝ S (c_M.φ 0) :=
    c_M.φ_zero.symm ▸ differentiableAt_delaySamplingMap_zero hμ'.1 hfix hΦ
  have hφ_tilde_fd : fderiv ℝ c_tilde.φ 0 = (fderiv ℝ S 0).comp (fderiv ℝ c_M.φ 0) := by
    rw [hφ_eq.fderiv_eq, fderiv_comp 0 hS_diff hφ_diff, c_M.φ_zero]
  have hφ_tilde_uk : complexifyLin (fderiv ℝ c_tilde.φ 0).toLinearMap u_k = c_k • v_k := by
    have hlin : (fderiv ℝ c_tilde.φ 0).toLinearMap =
        (fderiv ℝ S 0).toLinearMap.comp (fderiv ℝ c_M.φ 0).toLinearMap :=
      LinearMap.ext fun w ↦ congrArg (fun L ↦ L w) hφ_tilde_fd
    rw [hlin, complexifyLin_comp, LinearMap.comp_apply, hu_k, hSv_k]
  have hψ_comp_φ :
      complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap
        (complexifyLin (fderiv ℝ c_tilde.φ 0).toLinearMap u_k) = u_k := by
    have hcomp_id :
        (fderiv ℝ c_tilde.ψ q).toLinearMap.comp (fderiv ℝ c_tilde.φ 0).toLinearMap =
          LinearMap.id := by
      refine LinearMap.ext fun w ↦ ?_
      have h1 := congrArg (fun L ↦ L w) (c_tilde.fderiv_ψ_comp_fderiv_φ hk)
      simpa using h1
    rw [← LinearMap.comp_apply, ← complexifyLin_comp, hcomp_id, complexifyLin_id,
      LinearMap.id_apply]
  have hψ_vk : complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap v_k = c_k⁻¹ • u_k := by
    have h1 : complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap (c_k • v_k) = u_k := by
      rw [← hφ_tilde_uk, hψ_comp_φ]
    rw [map_smul] at h1
    calc
      complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap v_k
          = (c_k⁻¹ * c_k) • complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap v_k := by
              rw [inv_mul_cancel₀ hc_ne, one_smul]
      _ = c_k⁻¹ • (c_k • complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap v_k) := by
              rw [smul_smul]
      _ = c_k⁻¹ • u_k := by rw [h1]
  have hf_tilde_fd :
      (fderiv ℝ f_tilde q).toLinearMap =
        (fderiv ℝ S 0).toLinearMap.comp
          (A.mulVecLin.comp
            ((fderiv ℝ c_M.φ 0).toLinearMap.comp (fderiv ℝ c_tilde.ψ q).toLinearMap)) := by
    rw [(hasFDerivAt_delayEmbeddedVectorField_center hk c_M c_tilde hS hv).fderiv]
    ext w j
    rfl
  have hS_lam :
      complexifyLin (fderiv ℝ S 0).toLinearMap (lam idx • e idx) =
        (lam idx * c_k) • v_k := by
    rw [map_smul, hSv_k, smul_smul]
  rw [hf_tilde_fd, complexifyLin_comp, complexifyLin_comp, complexifyLin_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hψ_vk, map_smul, hu_k, complexifyLin_mulVecLin, map_smul,
    Matrix.mulVecLin_apply, he idx, map_smul, hS_lam, smul_smul]
  congr 1
  rw [mul_left_comm, inv_mul_cancel₀ hc_ne, mul_one]

/-- **Theorem 2 — Action on the delay tangent space**:
For every `w` in the complexified delay tangent space `LinearMap.range V.mulVecLin`,
`complexifyLin (fderiv ℝ f̃ q).toLinearMap w = (V * Matrix.diagonal lam * V.pinv) *ᵥ w`. -/
theorem thm_diag_on_tangent {n p d : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)}
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d (delayFixedPoint p (μ 0)))
    {v g : (Fin n → ℝ) → (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hS : ContDiffAt ℝ 2 (delaySamplingMap (p := p) μ Φ τ) 0)
    (hv : IsAutonomousSystemVectorField v A g)
    (hμ : IsGenericScalarObservable μ e)
    (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e))
    (hφ_eq : c_tilde.φ =ᶠ[𝓝 (0 : Fin d → ℝ)] delaySamplingMap (p := p) μ Φ τ ∘ c_M.φ)
    {w : Fin p → ℂ} (hw : w ∈ LinearMap.range (delayVandermonde p lam τ).mulVecLin) :
    complexifyLin
        (fderiv ℝ (delayEmbeddedVectorField c_M c_tilde (delaySamplingMap (p := p) μ Φ τ) v)
          (delayFixedPoint p (μ 0))).toLinearMap w =
      (delayVandermonde p lam τ * Matrix.diagonal lam * (delayVandermonde p lam τ).pinv) *ᵥ w := by
  obtain ⟨z, rfl⟩ := hw
  let V := delayVandermonde p lam τ
  have hdecomp : V *ᵥ z = ∑ idx : Fin d, z idx • V.col idx := by
    ext j
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  rw [Matrix.mulVecLin_apply, hdecomp, map_sum, ← Matrix.mulVecLin_apply, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul, map_smul, Matrix.mulVecLin_apply,
    thm_diag_eigenvector hk c_M c_tilde hS hv hμ hfix hΦ hΦ_var he hM hφ_eq idx,
    delayVandermonde_diag_pinv_mulVec_col hd lam τ hinj idx]

/-- **Theorem 2 — Intrinsic ODE Taylor expansion on `Mtilde` (`\label{thm:diag}`,
Eq. (289)–(290))**: Along `y ∈ Mtilde` near `q = delayFixedPoint p (μ 0)` (for any local
submanifold chart `c_tilde`), the delay-embedded vector field satisfies
`f̃(y) = V Λ V† (y - q) + o(‖y - q‖)` as `y → q` within `Mtilde`. -/
theorem thm_diag {n p d : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)}
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d (delayFixedPoint p (μ 0)))
    {v g : (Fin n → ℝ) → (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hS : ContDiffAt ℝ 2 (delaySamplingMap (p := p) μ Φ τ) 0)
    (hv : IsAutonomousSystemVectorField v A g)
    (hμ : IsGenericScalarObservable μ e)
    (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e))
    (hφ_eq : c_tilde.φ =ᶠ[𝓝 (0 : Fin d → ℝ)] delaySamplingMap (p := p) μ Φ τ ∘ c_M.φ) :
    (fun y : Fin p → ℝ ↦
      realToComplex p
          (delayEmbeddedVectorField c_M c_tilde (delaySamplingMap (p := p) μ Φ τ) v y) -
        (delayVandermonde p lam τ * Matrix.diagonal lam *
          (delayVandermonde p lam τ).pinv) *ᵥ
            realToComplex p (y - delayFixedPoint p (μ 0))) =o[𝓝[Mtilde] (delayFixedPoint p (μ 0))]
      fun y ↦ ‖y - delayFixedPoint p (μ 0)‖ := by
  have hk0 := cast_one_le_ne_zero hk
  let S := delaySamplingMap (p := p) μ Φ τ
  let q := delayFixedPoint p (μ 0)
  let f_tilde := delayEmbeddedVectorField c_M c_tilde S v
  let L : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := fderiv ℝ f_tilde q
  let V := delayVandermonde p lam τ
  let M_op : (Fin p → ℝ) →L[ℝ] (Fin p → ℂ) :=
    ((V * Matrix.diagonal lam * V.pinv).mulVecLin.toContinuousLinearMap).restrictScalars ℝ ∘L
      realToComplexCLM p
  have hf_tilde_deriv : HasFDerivAt f_tilde L q := by
    have hf_raw := hasFDerivAt_delayEmbeddedVectorField_center hk c_M c_tilde hS hv
    change HasFDerivAt f_tilde (fderiv ℝ f_tilde q) q
    rw [hf_raw.fderiv]
    exact hf_raw
  have hf_tilde_q : f_tilde q = 0 := delayEmbeddedVectorField_center c_M c_tilde S hv.apply_zero
  have h1_nhds : (fun y : Fin p → ℝ ↦ realToComplex p (f_tilde y - L (y - q))) =o[𝓝 q]
      fun y ↦ ‖y - q‖ := by
    have ho_raw : (fun y ↦ f_tilde y - L (y - q)) =o[𝓝 q] fun y ↦ y - q := by
      have h := hf_tilde_deriv.isLittleO
      simpa [hf_tilde_q] using h
    have ho_norm : (fun y ↦ f_tilde y - L (y - q)) =o[𝓝 q] fun y ↦ ‖y - q‖ :=
      ho_raw.trans_isBigO (isBigO_refl (fun y ↦ y - q) (𝓝 q)).norm_right
    have hclm := (realToComplexCLM p).isBigO_comp (fun y ↦ f_tilde y - L (y - q)) (𝓝 q)
    simpa [Function.comp_def, realToComplexCLM_apply] using hclm.trans_isLittleO ho_norm
  have h1 : (fun y : Fin p → ℝ ↦ realToComplex p (f_tilde y - L (y - q))) =o[𝓝[Mtilde] q]
      fun y ↦ ‖y - q‖ :=
    h1_nhds.mono nhdsWithin_le_nhds
  have hψ_atq : ContDiffAt ℝ k c_tilde.ψ q :=
    c_tilde.contDiffOn_ψ.contDiffAt (c_tilde.isOpen_W.mem_nhds c_tilde.center_mem_W)
  have hψ_diff : HasFDerivAt c_tilde.ψ (fderiv ℝ c_tilde.ψ q) q :=
    (hψ_atq.differentiableAt hk0).hasFDerivAt
  have hψ_bigO : c_tilde.ψ =O[𝓝 q] fun y ↦ ‖y - q‖ := by
    have hb := hψ_diff.isBigO_sub
    rw [c_tilde.ψ_center] at hb
    simp only [sub_zero] at hb
    exact hb.trans (isBigO_refl (fun y ↦ y - q) (𝓝 q)).norm_right
  have hψ_tend : Tendsto c_tilde.ψ (𝓝[Mtilde] q) (𝓝 (0 : Fin d → ℝ)) := by
    have ht : Tendsto c_tilde.ψ (𝓝 q) (𝓝 (c_tilde.ψ q)) := hψ_atq.continuousAt.tendsto
    rw [c_tilde.ψ_center] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hφ_at0 : ContDiffAt ℝ k c_tilde.φ 0 :=
    c_tilde.contDiffOn_φ.contDiffAt (c_tilde.isOpen_U.mem_nhds c_tilde.zero_mem_U)
  have hφ_diff : HasFDerivAt c_tilde.φ (fderiv ℝ c_tilde.φ 0) 0 :=
    (hφ_at0.differentiableAt hk0).hasFDerivAt
  have hφ_o : (fun u : Fin d → ℝ ↦ c_tilde.φ u - q - fderiv ℝ c_tilde.φ 0 u) =o[𝓝 (0 : Fin d → ℝ)]
      fun u ↦ ‖u‖ := by
    have ho := hφ_diff.isLittleO
    rw [c_tilde.φ_zero] at ho
    simp only [sub_zero] at ho
    exact ho.trans_isBigO (isBigO_refl (fun u : Fin d → ℝ ↦ u) (𝓝 0)).norm_right
  have hφ_ψ_o :
      (fun y : Fin p → ℝ ↦ c_tilde.φ (c_tilde.ψ y) - q - fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y))
        =o[𝓝[Mtilde] q] fun y ↦ ‖y - q‖ :=
    (hφ_o.comp_tendsto hψ_tend).trans_isBigO (hψ_bigO.mono nhdsWithin_le_nhds).norm_left
  have hW_nhdsWithin : Mtilde ∩ c_tilde.W ∈ 𝓝[Mtilde] q :=
    inter_mem_nhdsWithin Mtilde (c_tilde.isOpen_W.mem_nhds c_tilde.center_mem_W)
  have hr_o :
      (fun y : Fin p → ℝ ↦ (y - q) - fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y)) =o[𝓝[Mtilde] q]
        fun y ↦ ‖y - q‖ := by
    refine hφ_ψ_o.congr' ?_ EventuallyEq.rfl
    filter_upwards [hW_nhdsWithin] with y hy
    rw [c_tilde.right_inv y hy]
  let D_err : (Fin p → ℝ) →L[ℝ] (Fin p → ℂ) :=
    ((complexifyLin L.toLinearMap).toContinuousLinearMap.restrictScalars ℝ ∘L
      realToComplexCLM p) - M_op
  have hD_err_apply :
      ∀ w : Fin p → ℝ,
        D_err w =
          complexifyLin L.toLinearMap (realToComplex p w) -
            (V * Matrix.diagonal lam * V.pinv) *ᵥ realToComplex p w := by
    intro w
    simp only [D_err, M_op, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', realToComplexCLM_apply]
    rfl
  have htang_range :
      ∀ y : Fin p → ℝ,
        realToComplex p (fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y)) ∈ LinearMap.range V.mulVecLin := by
    intro y
    have hmem_geom : fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y) ∈
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde q := by
      rw [c_tilde.geomTangentSubspace_eq_range_fderiv_φ hk]
      exact ⟨c_tilde.ψ y, rfl⟩
    have hmem_cpx : realToComplex p (fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y)) ∈
        complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde q) :=
      realToComplex_mem_complexifySubmodule hmem_geom
    have htang_eq :
        complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde q) =
          LinearMap.range V.mulVecLin := by
      rw [c_tilde.geomTangentSubspace_eq_range_fderiv_φ hk]
      have hφ_tilde_fd : fderiv ℝ c_tilde.φ 0 = (fderiv ℝ S 0).comp (fderiv ℝ c_M.φ 0) := by
        have hφ_M_diff : DifferentiableAt ℝ c_M.φ 0 :=
          (c_M.contDiffOn_φ.contDiffAt (c_M.isOpen_U.mem_nhds c_M.zero_mem_U)).differentiableAt hk0
        have hS_diff : DifferentiableAt ℝ S (c_M.φ 0) :=
          c_M.φ_zero.symm ▸ differentiableAt_delaySamplingMap_zero
            (isGenericScalarObservable_iff.mp hμ).1 hfix hΦ
        rw [hφ_eq.fderiv_eq, fderiv_comp 0 hS_diff hφ_M_diff, c_M.φ_zero]
      have hrange :
          LinearMap.range (fderiv ℝ c_tilde.φ 0).toLinearMap =
            (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0).map
              (fderiv ℝ S 0).toLinearMap := by
        rw [c_M.geomTangentSubspace_eq_range_fderiv_φ hk, hφ_tilde_fd]
        ext w
        simp [LinearMap.mem_range, Submodule.mem_map]
      rw [hrange]
      exact complexifySubmodule_map_fderiv_delaySamplingMap hμ hfix hΦ hΦ_var he hM
    rwa [htang_eq] at hmem_cpx
  have h2_raw := D_err.isBigO_comp (fun y ↦ (y - q) - fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y))
    (𝓝[Mtilde] q) |>.trans_isLittleO hr_o
  have h2 :
      (fun y : Fin p → ℝ ↦
        realToComplex p (L (y - q)) -
          (V * Matrix.diagonal lam * V.pinv) *ᵥ realToComplex p (y - q)) =o[𝓝[Mtilde] q]
        fun y ↦ ‖y - q‖ := by
    refine h2_raw.congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
    dsimp only
    have hagree :
        D_err (fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y)) = 0 := by
      have ht := thm_diag_on_tangent hk c_M c_tilde hd hinj hS hv hμ hfix hΦ hΦ_var he hM hφ_eq
        (htang_range y)
      rw [hD_err_apply]
      exact sub_eq_zero.mpr ht
    have hlin : D_err ((y - q) - fderiv ℝ c_tilde.φ 0 (c_tilde.ψ y)) = D_err (y - q) := by
      rw [map_sub, hagree, sub_zero]
    rw [hlin, hD_err_apply, complexifyLin_realToComplex]
    rfl
  have hsum := h1.add h2
  refine hsum.congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [map_sub]
  abel

/-- **Theorem 2 — Global `V Λ V†` operator identity under orthogonal projection retraction**:
When the chart retraction `c_tilde.ψ` satisfies
`complexifyLin ((fderiv ℝ c_tilde.φ 0).comp (fderiv ℝ c_tilde.ψ q)).toLinearMap =`
`(V * V.pinv).mulVecLin` (orthogonal projection onto `T_q Mtilde`), the full complexified
differential on `Fin p → ℂ` equals `(V * Matrix.diagonal lam * V.pinv).mulVecLin` everywhere. -/
theorem thm_diag_of_orthogonal_retraction {n p d : ℕ} {k : ℕ∞} (hk : 1 ≤ k)
    {M : Set (Fin n → ℝ)} {Mtilde : Set (Fin p → ℝ)}
    {μ : (Fin n → ℝ) → ℝ} {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (c_M : Dynamics.SubmanifoldChart k Set.univ M d 0)
    (c_tilde : Dynamics.SubmanifoldChart k Set.univ Mtilde d (delayFixedPoint p (μ 0)))
    {v g : (Fin n → ℝ) → (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    {e : Fin d → (Fin n → ℂ)} {lam : Fin d → ℂ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hS : ContDiffAt ℝ 2 (delaySamplingMap (p := p) μ Φ τ) 0)
    (hv : IsAutonomousSystemVectorField v A g)
    (hμ : IsGenericScalarObservable μ e)
    (hfix : ∀ t, Φ t 0 = 0)
    (hΦ : ∀ j : Fin p, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var : ∀ j : Fin p, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap))
    (he : ∀ idx : Fin d, (A.map (algebraMap ℝ ℂ)) *ᵥ e idx = lam idx • e idx)
    (hM : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M 0) =
      Submodule.span ℂ (Set.range e))
    (hφ_eq : c_tilde.φ =ᶠ[𝓝 (0 : Fin d → ℝ)] delaySamplingMap (p := p) μ Φ τ ∘ c_M.φ)
    (horth_proj :
      complexifyLin
          (((fderiv ℝ c_tilde.φ 0).comp
              (fderiv ℝ c_tilde.ψ (delayFixedPoint p (μ 0)))).toLinearMap) =
        (delayVandermonde p lam τ * (delayVandermonde p lam τ).pinv).mulVecLin) :
    complexifyLin
        (fderiv ℝ (delayEmbeddedVectorField c_M c_tilde (delaySamplingMap (p := p) μ Φ τ) v)
          (delayFixedPoint p (μ 0))).toLinearMap =
      (delayVandermonde p lam τ * Matrix.diagonal lam *
        (delayVandermonde p lam τ).pinv).mulVecLin := by
  let S := delaySamplingMap (p := p) μ Φ τ
  let q := delayFixedPoint p (μ 0)
  let f_tilde := delayEmbeddedVectorField c_M c_tilde S v
  let V := delayVandermonde p lam τ
  refine LinearMap.ext fun w ↦ ?_
  have hproj_mem : (V * V.pinv) *ᵥ w ∈ LinearMap.range V.mulVecLin := by
    refine ⟨V.pinv *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have hψ_proj :
      complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap ((V * V.pinv) *ᵥ w) =
        complexifyLin (fderiv ℝ c_tilde.ψ q).toLinearMap w := by
    have horth_w := LinearMap.congr_fun horth_proj w
    change complexifyLin
        ((fderiv ℝ c_tilde.φ 0).toLinearMap.comp (fderiv ℝ c_tilde.ψ q).toLinearMap) w =
      (V * V.pinv) *ᵥ w at horth_w
    rw [complexifyLin_comp, LinearMap.comp_apply] at horth_w
    rw [← horth_w]
    have hcomp_id :
        (fderiv ℝ c_tilde.ψ q).toLinearMap.comp (fderiv ℝ c_tilde.φ 0).toLinearMap =
          LinearMap.id := by
      refine LinearMap.ext fun u ↦ ?_
      have h1 := congrArg (fun L ↦ L u) (c_tilde.fderiv_ψ_comp_fderiv_φ hk)
      simpa using h1
    rw [← LinearMap.comp_apply, ← complexifyLin_comp, hcomp_id, complexifyLin_id,
      LinearMap.id_apply]
  have hf_tilde_fd :
      (fderiv ℝ f_tilde q).toLinearMap =
        (fderiv ℝ S 0).toLinearMap.comp
          (A.mulVecLin.comp
            ((fderiv ℝ c_M.φ 0).toLinearMap.comp (fderiv ℝ c_tilde.ψ q).toLinearMap)) := by
    rw [(hasFDerivAt_delayEmbeddedVectorField_center hk c_M c_tilde hS hv).fderiv]
    ext u j
    rfl
  have hf_proj_eq :
      complexifyLin (fderiv ℝ f_tilde q).toLinearMap w =
        complexifyLin (fderiv ℝ f_tilde q).toLinearMap ((V * V.pinv) *ᵥ w) := by
    rw [hf_tilde_fd, complexifyLin_comp, complexifyLin_comp, complexifyLin_comp]
    simp only [LinearMap.comp_apply, hψ_proj]
  rw [hf_proj_eq,
    thm_diag_on_tangent hk c_M c_tilde hd hinj hS hv hμ hfix hΦ hΦ_var he hM hφ_eq hproj_mem,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc V.pinv, Matrix.pinv_mul_self_mul_pinv, ← Matrix.mul_assoc]

/-- **Global linear system specialization**:
For a linear system `ẋ = A x` (`Φ t = exp(t A)`) with linear scalar observable
`φ_obs : (Fin n → ℝ) →ₗ[ℝ] ℝ`, the delay sampling map is `ℝ`-linear, and when `p = n` with
invertible modal eigenvector matrix `E`, distinct delay multipliers `exp(λ_k τ)`, and generic
observable `φ_obs`, `delaySamplingMap` is a linear bijection `(Fin n → ℝ) → (Fin n → ℝ)`. -/
theorem linearSystem_delaySamplingMap_bijective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (φ_obs : (Fin n → ℝ) →ₗ[ℝ] ℝ) (τ : ℝ)
    (E : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hE : IsUnit E)
    (hdiag : A.map (algebraMap ℝ ℂ) * E = E * Matrix.diagonal lam)
    (hinj : Function.Injective (fun k : Fin n ↦ Complex.exp (lam k * (τ : ℂ))))
    (hgen : ∀ k : Fin n, complexifyFunctional φ_obs (E.col k) ≠ 0) :
    Function.Bijective
      (delaySamplingMap (p := n) φ_obs
        (fun t x ↦ NormedSpace.exp (t • A.mulVecLin.toContinuousLinearMap) x) τ) := by
  let Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun t x ↦ NormedSpace.exp (t • A.mulVecLin.toContinuousLinearMap) x
  let S_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun j : Fin n ↦
      φ_obs.comp
        (NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).toLinearMap
  have hS_eq : delaySamplingMap (p := n) φ_obs Φ τ = S_lin := by
    ext x j
    rw [delaySamplingMap_apply, LinearMap.pi_apply, LinearMap.comp_apply]
    rfl
  rw [hS_eq]
  have hfix : ∀ t, Φ t 0 = 0 := fun t ↦
    map_zero (NormedSpace.exp (t • A.mulVecLin.toContinuousLinearMap))
  have hΦ_diff : ∀ j : Fin n, DifferentiableAt ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 := fun j ↦
    (NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).differentiableAt
  have hΦ_var : ∀ j : Fin n, fderiv ℝ (Φ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap) := fun j ↦
    (NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A.mulVecLin.toContinuousLinearMap)).fderiv
  have hφ_diff : DifferentiableAt ℝ φ_obs 0 := φ_obs.toContinuousLinearMap.differentiableAt
  have hφ_fderiv : fderiv ℝ φ_obs 0 = φ_obs.toContinuousLinearMap :=
    φ_obs.toContinuousLinearMap.fderiv
  have hS_fderiv :
      fderiv ℝ (delaySamplingMap (p := n) φ_obs Φ τ) 0 = S_lin.toContinuousLinearMap := by
    ext x j
    rw [fderiv_delaySamplingMap_zero_apply hφ_diff hfix hΦ_diff, hΦ_var j, hφ_fderiv]
    rfl
  have he : ∀ k : Fin n, (A.map (algebraMap ℝ ℂ)) *ᵥ E.col k = lam k • E.col k :=
    mulVec_col_of_mul_eq_mul_diagonal (A.map (algebraMap ℝ ℂ)) E lam hdiag
  have hμ_gen : IsGenericScalarObservable φ_obs (fun k ↦ E.col k) := by
    rw [isGenericScalarObservable_iff]
    refine ⟨hφ_diff, fun k ↦ ?_⟩
    rw [hφ_fderiv]
    exact hgen k
  have htop_cpx : complexifySubmodule (⊤ : Submodule ℝ (Fin n → ℝ)) =
      Submodule.span ℂ (Set.range fun k : Fin n ↦ E.col k) := by
    refine le_antisymm ?_ ?_
    · intro z _
      obtain ⟨u, rfl⟩ := hE
      let w : Fin n → ℂ := (u : Matrix (Fin n) (Fin n) ℂ)⁻¹ *ᵥ z
      have hz_eq : z = ∑ k : Fin n, w k • (u : Matrix (Fin n) (Fin n) ℂ).col k := by
        have hw : (u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w = z := by
          simp [w, Matrix.mulVec_mulVec]
        rw [← hw]
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
      rw [hz_eq]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ (w k) (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro z ⟨k, rfl⟩
      rw [SetLike.mem_coe, mem_complexifySubmodule_iff]
      exact ⟨Submodule.mem_top, Submodule.mem_top⟩
  have hrange_cpx :
      complexifySubmodule (LinearMap.range S_lin) =
        LinearMap.range (delayVandermonde n lam τ).mulVecLin := by
    have hmap : (⊤ : Submodule ℝ (Fin n → ℝ)).map S_lin = LinearMap.range S_lin :=
      (LinearMap.range_eq_map S_lin).symm
    have hfd_lin : (fderiv ℝ (delaySamplingMap (p := n) φ_obs Φ τ) 0).toLinearMap = S_lin := by
      rw [hS_fderiv]
      rfl
    rw [← hmap, ← hfd_lin]
    exact complexifySubmodule_map_fderiv_delaySamplingMap hμ_gen hfix hΦ_diff hΦ_var he htop_cpx
  have hinj_S : Function.Injective S_lin :=
    injective_of_complexifySubmodule_range_eq S_lin (delayVandermonde n lam τ)
      (delayVandermonde_mulVec_injective le_rfl lam τ hinj) hrange_cpx
  exact ⟨hinj_S, LinearMap.injective_iff_surjective.mp hinj_S⟩

end Theorem2Diagonalization

/-! ### 3. Corollary 1: Independence of Full Eigenvectors and Observable -/

section Corollary1ObservableIndependence

/-- **Corollary 1**: Two dynamical systems—possibly with different state
dimensions `n₁` and `n₂`, system matrices `A₁, A₂`, nonlinearities `g₁, g₂`, eigenvectors
`e₁, e₂`, and generic scalar observables `μ₁, μ₂`—that share the same active eigenvalues
`lam : Fin d → ℂ` and timelag `τ : ℝ` (`d ≤ p`, distinct `exp (λ_k τ)`) have:
1. identical complexified delay tangent spaces
   (`= LinearMap.range (delayVandermonde p lam τ).mulVecLin`);
2. identical real delay tangent spaces `T_{q₁} M̃₁ = T_{q₂} M̃₂`;
3. identical delay-embedded eigenvectors `(delayVandermonde p lam τ).col idx` with eigenvalues
   `lam idx`; and
4. identical linearized dynamics on the delay tangent space (`Df̃₁(q₁) y = Df̃₂(q₂) y`). -/
theorem thm_noobs {n₁ n₂ p d : ℕ} {k₁ k₂ : ℕ∞} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {M₁ : Set (Fin n₁ → ℝ)} {Mtilde₁ : Set (Fin p → ℝ)}
    {μ₁ : (Fin n₁ → ℝ) → ℝ} {Φ₁ : ℝ → (Fin n₁ → ℝ) → (Fin n₁ → ℝ)}
    (c_M₁ : Dynamics.SubmanifoldChart k₁ Set.univ M₁ d 0)
    (c_tilde₁ : Dynamics.SubmanifoldChart k₁ Set.univ Mtilde₁ d (delayFixedPoint p (μ₁ 0)))
    {v₁ g₁ : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)} {A₁ : Matrix (Fin n₁) (Fin n₁) ℝ}
    {e₁ : Fin d → (Fin n₁ → ℂ)}
    {M₂ : Set (Fin n₂ → ℝ)} {Mtilde₂ : Set (Fin p → ℝ)}
    {μ₂ : (Fin n₂ → ℝ) → ℝ} {Φ₂ : ℝ → (Fin n₂ → ℝ) → (Fin n₂ → ℝ)}
    (c_M₂ : Dynamics.SubmanifoldChart k₂ Set.univ M₂ d 0)
    (c_tilde₂ : Dynamics.SubmanifoldChart k₂ Set.univ Mtilde₂ d (delayFixedPoint p (μ₂ 0)))
    {v₂ g₂ : (Fin n₂ → ℝ) → (Fin n₂ → ℝ)} {A₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    {e₂ : Fin d → (Fin n₂ → ℂ)}
    {lam : Fin d → ℂ} {τ : ℝ}
    (hd : d ≤ p)
    (hinj : Function.Injective (fun idx : Fin d ↦ Complex.exp (lam idx * (τ : ℂ))))
    (hS₁ : ContDiffAt ℝ 2 (delaySamplingMap (p := p) μ₁ Φ₁ τ) 0)
    (hv₁ : IsAutonomousSystemVectorField v₁ A₁ g₁)
    (hμ₁ : IsGenericScalarObservable μ₁ e₁)
    (hfix₁ : ∀ t, Φ₁ t 0 = 0)
    (hΦ₁ : ∀ j : Fin p, DifferentiableAt ℝ (Φ₁ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var₁ : ∀ j : Fin p, fderiv ℝ (Φ₁ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A₁.mulVecLin.toContinuousLinearMap))
    (he₁ : ∀ idx : Fin d, (A₁.map (algebraMap ℝ ℂ)) *ᵥ e₁ idx = lam idx • e₁ idx)
    (hM₁ : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₁ 0) =
      Submodule.span ℂ (Set.range e₁))
    (hφ_eq₁ : c_tilde₁.φ =ᶠ[𝓝 (0 : Fin d → ℝ)] delaySamplingMap (p := p) μ₁ Φ₁ τ ∘ c_M₁.φ)
    (hS₂ : ContDiffAt ℝ 2 (delaySamplingMap (p := p) μ₂ Φ₂ τ) 0)
    (hv₂ : IsAutonomousSystemVectorField v₂ A₂ g₂)
    (hμ₂ : IsGenericScalarObservable μ₂ e₂)
    (hfix₂ : ∀ t, Φ₂ t 0 = 0)
    (hΦ₂ : ∀ j : Fin p, DifferentiableAt ℝ (Φ₂ (((j : ℕ) : ℝ) * τ)) 0)
    (hΦ_var₂ : ∀ j : Fin p, fderiv ℝ (Φ₂ (((j : ℕ) : ℝ) * τ)) 0 =
      NormedSpace.exp ((((j : ℕ) : ℝ) * τ) • A₂.mulVecLin.toContinuousLinearMap))
    (he₂ : ∀ idx : Fin d, (A₂.map (algebraMap ℝ ℂ)) *ᵥ e₂ idx = lam idx • e₂ idx)
    (hM₂ : complexifySubmodule (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₂ 0) =
      Submodule.span ℂ (Set.range e₂))
    (hφ_eq₂ : c_tilde₂.φ =ᶠ[𝓝 (0 : Fin d → ℝ)] delaySamplingMap (p := p) μ₂ Φ₂ τ ∘ c_M₂.φ) :
    complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₁ (delayFixedPoint p (μ₁ 0))) =
      LinearMap.range (delayVandermonde p lam τ).mulVecLin ∧
    complexifySubmodule
        (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₂ (delayFixedPoint p (μ₂ 0))) =
      LinearMap.range (delayVandermonde p lam τ).mulVecLin ∧
    Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₁ (delayFixedPoint p (μ₁ 0)) =
      Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₂ (delayFixedPoint p (μ₂ 0)) ∧
    (∀ idx : Fin d,
      complexifyLin
          (fderiv ℝ
            (delayEmbeddedVectorField c_M₁ c_tilde₁ (delaySamplingMap (p := p) μ₁ Φ₁ τ) v₁)
            (delayFixedPoint p (μ₁ 0))).toLinearMap
          ((delayVandermonde p lam τ).col idx) =
        lam idx • (delayVandermonde p lam τ).col idx ∧
      complexifyLin
          (fderiv ℝ
            (delayEmbeddedVectorField c_M₂ c_tilde₂ (delaySamplingMap (p := p) μ₂ Φ₂ τ) v₂)
            (delayFixedPoint p (μ₂ 0))).toLinearMap
          ((delayVandermonde p lam τ).col idx) =
        lam idx • (delayVandermonde p lam τ).col idx) ∧
    (∀ w ∈ LinearMap.range (delayVandermonde p lam τ).mulVecLin,
      complexifyLin
          (fderiv ℝ
            (delayEmbeddedVectorField c_M₁ c_tilde₁ (delaySamplingMap (p := p) μ₁ Φ₁ τ) v₁)
            (delayFixedPoint p (μ₁ 0))).toLinearMap w =
        complexifyLin
          (fderiv ℝ
            (delayEmbeddedVectorField c_M₂ c_tilde₂ (delaySamplingMap (p := p) μ₂ Φ₂ τ) v₂)
            (delayFixedPoint p (μ₂ 0))).toLinearMap w) ∧
    (∀ y ∈ Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₁ (delayFixedPoint p (μ₁ 0)),
      fderiv ℝ
          (delayEmbeddedVectorField c_M₁ c_tilde₁ (delaySamplingMap (p := p) μ₁ Φ₁ τ) v₁)
          (delayFixedPoint p (μ₁ 0)) y =
        fderiv ℝ
          (delayEmbeddedVectorField c_M₂ c_tilde₂ (delaySamplingMap (p := p) μ₂ Φ₂ τ) v₂)
          (delayFixedPoint p (μ₂ 0)) y) := by
  have hk₁0 := cast_one_le_ne_zero hk₁
  have hk₂0 := cast_one_le_ne_zero hk₂
  have htang₁ :
      complexifySubmodule
          (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₁ (delayFixedPoint p (μ₁ 0))) =
        LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
    rw [c_tilde₁.geomTangentSubspace_eq_range_fderiv_φ hk₁]
    have hφ_M₁_diff : DifferentiableAt ℝ c_M₁.φ 0 :=
      (c_M₁.contDiffOn_φ.contDiffAt (c_M₁.isOpen_U.mem_nhds c_M₁.zero_mem_U)).differentiableAt hk₁0
    have hS₁_diff : DifferentiableAt ℝ (delaySamplingMap (p := p) μ₁ Φ₁ τ) (c_M₁.φ 0) :=
      c_M₁.φ_zero.symm ▸ differentiableAt_delaySamplingMap_zero
        (isGenericScalarObservable_iff.mp hμ₁).1 hfix₁ hΦ₁
    have hfd₁ :
        fderiv ℝ c_tilde₁.φ 0 =
          (fderiv ℝ (delaySamplingMap (p := p) μ₁ Φ₁ τ) 0).comp (fderiv ℝ c_M₁.φ 0) := by
      rw [hφ_eq₁.fderiv_eq, fderiv_comp 0 hS₁_diff hφ_M₁_diff, c_M₁.φ_zero]
    have hrange₁ :
        LinearMap.range (fderiv ℝ c_tilde₁.φ 0).toLinearMap =
          (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₁ 0).map
            (fderiv ℝ (delaySamplingMap (p := p) μ₁ Φ₁ τ) 0).toLinearMap := by
      rw [c_M₁.geomTangentSubspace_eq_range_fderiv_φ hk₁, hfd₁]
      ext w
      simp [LinearMap.mem_range, Submodule.mem_map]
    rw [hrange₁]
    exact complexifySubmodule_map_fderiv_delaySamplingMap hμ₁ hfix₁ hΦ₁ hΦ_var₁ he₁ hM₁
  have htang₂ :
      complexifySubmodule
          (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₂ (delayFixedPoint p (μ₂ 0))) =
        LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
    rw [c_tilde₂.geomTangentSubspace_eq_range_fderiv_φ hk₂]
    have hφ_M₂_diff : DifferentiableAt ℝ c_M₂.φ 0 :=
      (c_M₂.contDiffOn_φ.contDiffAt (c_M₂.isOpen_U.mem_nhds c_M₂.zero_mem_U)).differentiableAt hk₂0
    have hS₂_diff : DifferentiableAt ℝ (delaySamplingMap (p := p) μ₂ Φ₂ τ) (c_M₂.φ 0) :=
      c_M₂.φ_zero.symm ▸ differentiableAt_delaySamplingMap_zero
        (isGenericScalarObservable_iff.mp hμ₂).1 hfix₂ hΦ₂
    have hfd₂ :
        fderiv ℝ c_tilde₂.φ 0 =
          (fderiv ℝ (delaySamplingMap (p := p) μ₂ Φ₂ τ) 0).comp (fderiv ℝ c_M₂.φ 0) := by
      rw [hφ_eq₂.fderiv_eq, fderiv_comp 0 hS₂_diff hφ_M₂_diff, c_M₂.φ_zero]
    have hrange₂ :
        LinearMap.range (fderiv ℝ c_tilde₂.φ 0).toLinearMap =
          (Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) M₂ 0).map
            (fderiv ℝ (delaySamplingMap (p := p) μ₂ Φ₂ τ) 0).toLinearMap := by
      rw [c_M₂.geomTangentSubspace_eq_range_fderiv_φ hk₂, hfd₂]
      ext w
      simp [LinearMap.mem_range, Submodule.mem_map]
    rw [hrange₂]
    exact complexifySubmodule_map_fderiv_delaySamplingMap hμ₂ hfix₂ hΦ₂ hΦ_var₂ he₂ hM₂
  have hreal_tang :
      Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₁ (delayFixedPoint p (μ₁ 0)) =
        Dynamics.geomTangentSubspace (1 : WithTop ℕ∞) Mtilde₂ (delayFixedPoint p (μ₂ 0)) := by
    ext y
    rw [← complexifySubmodule_inter_real, ← complexifySubmodule_inter_real, htang₁, htang₂]
  have hw_eq :
      ∀ w ∈ LinearMap.range (delayVandermonde p lam τ).mulVecLin,
        complexifyLin
            (fderiv ℝ
              (delayEmbeddedVectorField c_M₁ c_tilde₁ (delaySamplingMap (p := p) μ₁ Φ₁ τ) v₁)
              (delayFixedPoint p (μ₁ 0))).toLinearMap w =
          complexifyLin
            (fderiv ℝ
              (delayEmbeddedVectorField c_M₂ c_tilde₂ (delaySamplingMap (p := p) μ₂ Φ₂ τ) v₂)
              (delayFixedPoint p (μ₂ 0))).toLinearMap w := by
    intro w hw
    rw [thm_diag_on_tangent hk₁ c_M₁ c_tilde₁ hd hinj hS₁ hv₁ hμ₁ hfix₁ hΦ₁ hΦ_var₁ he₁ hM₁
        hφ_eq₁ hw,
      thm_diag_on_tangent hk₂ c_M₂ c_tilde₂ hd hinj hS₂ hv₂ hμ₂ hfix₂ hΦ₂ hΦ_var₂ he₂ hM₂
        hφ_eq₂ hw]
  refine ⟨htang₁, htang₂, hreal_tang, fun idx ↦ ?_, hw_eq, fun y hy ↦ ?_⟩
  · exact ⟨thm_diag_eigenvector hk₁ c_M₁ c_tilde₁ hS₁ hv₁ hμ₁ hfix₁ hΦ₁ hΦ_var₁ he₁ hM₁ hφ_eq₁ idx,
      thm_diag_eigenvector hk₂ c_M₂ c_tilde₂ hS₂ hv₂ hμ₂ hfix₂ hΦ₂ hΦ_var₂ he₂ hM₂ hφ_eq₂ idx⟩
  · have hy_cpx : realToComplex p y ∈ LinearMap.range (delayVandermonde p lam τ).mulVecLin := by
      rw [← htang₁]
      exact realToComplex_mem_complexifySubmodule hy
    have hcpx_eq := hw_eq (realToComplex p y) hy_cpx
    rw [complexifyLin_realToComplex, complexifyLin_realToComplex] at hcpx_eq
    exact realToComplex_injective p hcpx_eq

end Corollary1ObservableIndependence

/-! ### 4. FastSSM Reduced Coordinates, Normal-Form Conjugacy & Delay Orthogonality Cost -/

section FastSSMProperties

/-- Reduced-coordinate projection `ξ = T† y` is a left inverse to `T *ᵥ ·`
whenever `T` has full column rank (`Function.Injective T.mulVec`). -/
theorem projReducedCoords_eq_id_on_range {p d : ℕ} (T : Matrix (Fin p) (Fin d) ℂ)
    (hT : Function.Injective T.mulVec) (z : Fin d → ℂ) :
    projReducedCoords T (T *ᵥ z) = z := by
  have hunit : IsUnit (Tᴴ * T) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective T).mpr hT
  have hdet : IsUnit (Tᴴ * T).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [projReducedCoords_apply, Matrix.mulVec_mulVec, Matrix.pinv_eq_of_mulVec_injective hT,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Specialization of `projReducedCoords_eq_id_on_range` to `delayVandermonde p lam τ` under
`d ≤ p` and distinct delay multipliers `exp (λ_k τ)`. -/
theorem projReducedCoords_delayVandermonde_mulVec {p d : ℕ} (hd : d ≤ p)
    (lam : Fin d → ℂ) (τ : ℝ)
    (hinj : Function.Injective (fun k : Fin d ↦ Complex.exp (lam k * (τ : ℂ))))
    (z : Fin d → ℂ) :
    projReducedCoords (delayVandermonde p lam τ) (delayVandermonde p lam τ *ᵥ z) = z :=
  projReducedCoords_eq_id_on_range (delayVandermonde p lam τ)
    (delayVandermonde_mulVec_injective hd lam τ hinj) z

/-- Projecting the linearized delay operator `V Λ V†` via `projReducedCoords V` diagonalizes the
linear dynamics in modal reduced coordinates:
`V† (V Λ V† y) = Λ (V† y)`. -/
theorem projReducedCoords_diagonalizes_linearized {p d : ℕ} (hd : d ≤ p)
    (lam : Fin d → ℂ) (τ : ℝ)
    (hinj : Function.Injective (fun k : Fin d ↦ Complex.exp (lam k * (τ : ℂ))))
    (y : Fin p → ℂ) :
    projReducedCoords (delayVandermonde p lam τ)
        ((delayVandermonde p lam τ * Matrix.diagonal lam *
          (delayVandermonde p lam τ).pinv) *ᵥ y) =
      Matrix.diagonal lam *ᵥ projReducedCoords (delayVandermonde p lam τ) y := by
  let V := delayVandermonde p lam τ
  rw [projReducedCoords_apply, projReducedCoords_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, delayVandermonde_pinv_mul_self hd lam τ hinj,
    Matrix.one_mul]

/-- Every multivariate monomial map `x ↦ ∏ i, x i ^ α_i` is `ℂ`-differentiable everywhere. -/
theorem differentiable_monomialVector (d m : ℕ) : Differentiable ℂ (monomialVector d m) := by
  intro x
  rw [differentiableAt_pi]
  intro α
  have hfun : (fun y : Fin d → ℂ ↦ monomialVector d m y α) =
      fun y : Fin d → ℂ ↦ ∏ i : Fin d, y i ^ (α.1 i : ℕ) := by
    ext y
    rw [monomialVector_apply]
  rw [hfun]
  have hprod : ∀ s : Finset (Fin d),
      DifferentiableAt ℂ (fun y : Fin d → ℂ ↦ ∏ i ∈ s, y i ^ (α.1 i : ℕ)) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      have hterm : DifferentiableAt ℂ (fun y : Fin d → ℂ ↦ y a ^ (α.1 a : ℕ)) x :=
        (differentiableAt_pi.mp differentiableAt_id a).pow (α.1 a : ℕ)
      have heq : (fun y : Fin d → ℂ ↦ ∏ i ∈ insert a s, y i ^ (α.1 i : ℕ)) =
          (fun y : Fin d → ℂ ↦ y a ^ (α.1 a : ℕ)) *
            (fun y : Fin d → ℂ ↦ ∏ i ∈ s, y i ^ (α.1 i : ℕ)) := by
        ext y
        rw [Finset.prod_insert ha, Pi.mul_apply]
      rw [heq]
      exact hterm.mul ih
  exact hprod Finset.univ

/-- Every polynomial lift map `polyLiftMap m M : (Fin d → ℂ) → (Fin p → ℂ)` is
`ℂ`-differentiable everywhere. -/
theorem differentiable_polyLiftMap {p d : ℕ} (m : ℕ)
    (M : Matrix (Fin p) (MonomialExponent d m) ℂ) :
    Differentiable ℂ (polyLiftMap m M) := by
  have hfun : polyLiftMap m M =
      fun x ↦ M.mulVecLin.toContinuousLinearMap (monomialVector d m x) := by
    ext x j
    rw [polyLiftMap_apply]
    rfl
  rw [hfun]
  exact M.mulVecLin.toContinuousLinearMap.differentiable.comp (differentiable_monomialVector d m)

/-- Vanishing of `normalFormConjugacyResidual G H N ζ` is equivalent to the normal-form
conjugacy PDE/algebraic identity `D_ζ(H ζ^{1:h})(N ζ^{1:h}) = G(H ζ^{1:h})^{1:r}`. -/
theorem normalFormConjugacyResidual_eq_zero_iff {d r h : ℕ}
    (G : Matrix (Fin d) (MonomialExponent d r) ℂ)
    (H N : Matrix (Fin d) (MonomialExponent d h) ℂ) (ζ : Fin d → ℂ) :
    normalFormConjugacyResidual G H N ζ = 0 ↔
      fderiv ℂ (polyLiftMap h H) ζ (polyLiftMap h N ζ) =
        polyLiftMap r G (polyLiftMap h H ζ) := by
  rw [normalFormConjugacyResidual_def, sub_eq_zero]

/-- If `ζ(t)` solves the normal-form ODE `ζ'(t) = N ζ(t)^{1:h}` at `t` and
`normalFormConjugacyResidual G H N (ζ t) = 0`, then `ξ(t) = H ζ(t)^{1:h}` solves the reduced-order
ODE `ξ'(t) = G ξ(t)^{1:r}` at `t` (`\label{eq:generalnf}`–`\label{eq:conjugacy}`). -/
theorem hasDerivAt_polyLiftMap_comp_of_conjugacy {d r h : ℕ}
    (G : Matrix (Fin d) (MonomialExponent d r) ℂ)
    (H N : Matrix (Fin d) (MonomialExponent d h) ℂ)
    {ζ : ℝ → (Fin d → ℂ)} {t : ℝ}
    (hζ : HasDerivAt ζ (polyLiftMap h N (ζ t)) t)
    (hconj : normalFormConjugacyResidual G H N (ζ t) = 0) :
    HasDerivAt (fun s ↦ polyLiftMap h H (ζ s))
      (polyLiftMap r G (polyLiftMap h H (ζ t))) t := by
  have hH_diff : DifferentiableAt ℂ (polyLiftMap h H) (ζ t) :=
    differentiable_polyLiftMap h H (ζ t)
  have hH_at :
      HasFDerivAt (polyLiftMap h H) ((fderiv ℂ (polyLiftMap h H) (ζ t)).restrictScalars ℝ) (ζ t) :=
    hH_diff.hasFDerivAt.restrictScalars ℝ
  have hcomp := hH_at.comp_hasDerivAt t hζ
  have hval :
      ((fderiv ℂ (polyLiftMap h H) (ζ t)).restrictScalars ℝ) (polyLiftMap h N (ζ t)) =
        polyLiftMap r G (polyLiftMap h H (ζ t)) := by
    change fderiv ℂ (polyLiftMap h H) (ζ t) (polyLiftMap h N (ζ t)) = _
    exact (normalFormConjugacyResidual_eq_zero_iff G H N (ζ t)).mp hconj
  rwa [hval] at hcomp

/-- Explicit Frobenius-sum representation of `delayOrthogonalityCost p lam κ Δt ^ 2`. -/
theorem delayOrthogonalityCost_sq_eq_sum (p : ℕ) {d : ℕ} (lam : Fin d → ℂ)
    (κ : ℕ) (Δt : ℝ) :
    delayOrthogonalityCost p lam κ Δt ^ 2 =
      ∑ k : Fin d, ∑ l : Fin d,
        ‖((normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt)))ᴴ *
          normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt)) -
            (1 : Matrix (Fin d) (Fin d) ℂ)) k l‖ ^ 2 := by
  let V := normalizeMatrixCols (delayVandermonde p lam ((κ : ℝ) * Δt))
  let S_frob : ℝ :=
    ∑ k : Fin d, ∑ l : Fin d, ‖(Vᴴ * V - (1 : Matrix (Fin d) (Fin d) ℂ)) k l‖ ^ 2
  rw [delayOrthogonalityCost_def]
  change ‖Vᴴ * V - (1 : Matrix (Fin d) (Fin d) ℂ)‖ ^ 2 = S_frob
  have hnonneg : 0 ≤ S_frob :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  have hdef : ‖Vᴴ * V - (1 : Matrix (Fin d) (Fin d) ℂ)‖ = S_frob ^ ((1 : ℝ) / 2) := by
    dsimp only [S_frob]
    rw [Matrix.frobenius_norm_def (Vᴴ * V - (1 : Matrix (Fin d) (Fin d) ℂ))]
    simp only [Real.rpow_two]
  rw [hdef, ← Real.rpow_two, ← Real.rpow_mul hnonneg]
  norm_num

/-- For `0 < p`, `delayOrthogonalityCost p lam κ Δt = 0` holds if and only
if distinct columns of the delay Vandermonde matrix `delayVandermonde p lam (κ * Δt)` are
pairwise Hermitian-orthogonal. -/
theorem delayOrthogonalityCost_eq_zero_iff_vandermonde_orthogonal {p d : ℕ} (hp : 0 < p)
    (lam : Fin d → ℂ) (κ : ℕ) (Δt : ℝ) :
    delayOrthogonalityCost p lam κ Δt = 0 ↔
      ∀ k l : Fin d, k ≠ l →
        ∑ i : Fin p,
          star (delayVandermonde p lam ((κ : ℝ) * Δt) i k) *
            delayVandermonde p lam ((κ : ℝ) * Δt) i l = 0 := by
  let V := delayVandermonde p lam ((κ : ℝ) * Δt)
  have hnrm_pos : ∀ k : Fin d, 0 < Real.sqrt (∑ i : Fin p, ‖V i k‖ ^ 2) := by
    intro k
    refine Real.sqrt_pos.mpr (Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖V i k‖)
      ⟨⟨0, hp⟩, Finset.mem_univ _, ?_⟩)
    have h0 : V ⟨0, hp⟩ k ≠ 0 := by simp [V, delayVandermonde_apply]
    exact sq_pos_of_pos (norm_pos_iff.mpr h0)
  rw [delayOrthogonalityCost_eq_zero_iff_col_orthogonal hp lam κ Δt]
  refine ⟨fun h k l hkl ↦ ?_, fun h k l hkl ↦ ?_⟩
  · have hkl0 := h k l hkl
    set nk : ℝ := Real.sqrt (∑ i : Fin p, ‖V i k‖ ^ 2)
    set nl : ℝ := Real.sqrt (∑ i : Fin p, ‖V i l‖ ^ 2)
    have hnk_ne : (nk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnrm_pos k).ne'
    have hnl_ne : (nl : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnrm_pos l).ne'
    have hterm :
        ∑ i : Fin p,
          star (normalizeMatrixCols V i k) * normalizeMatrixCols V i l =
        (∑ i : Fin p, star (V i k) * V i l) / ((nk : ℂ) * (nl : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [normalizeMatrixCols_apply, (hnrm_pos k).ne', (hnrm_pos l).ne', ↓reduceIte]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
    rw [hterm, div_eq_zero_iff] at hkl0
    exact hkl0.resolve_right (mul_ne_zero hnk_ne hnl_ne)
  · have hkl0 := h k l hkl
    set nk : ℝ := Real.sqrt (∑ i : Fin p, ‖V i k‖ ^ 2)
    set nl : ℝ := Real.sqrt (∑ i : Fin p, ‖V i l‖ ^ 2)
    have hterm :
        ∑ i : Fin p,
          star (normalizeMatrixCols V i k) * normalizeMatrixCols V i l =
        (∑ i : Fin p, star (V i k) * V i l) / ((nk : ℂ) * (nl : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [normalizeMatrixCols_apply, (hnrm_pos k).ne', (hnrm_pos l).ne', ↓reduceIte]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm]
    rw [hterm, hkl0, zero_div]

end FastSSMProperties

end Papers.arxiv_2301_04560
