module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Hongliang Mu, Patrick
   Buchfink, Rudy Geelen, Silke Glas, Boris Kramer, "Symplectic model reduction of Hamiltonian
   systems using data-driven quadratic manifolds", arXiv:2305.15490 (arXiv:2305.15490v2),
   https://arxiv.org/abs/2305.15490. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2305_15490.Defs
public import Papers.arxiv_2305_15490.ManifoldCotangentLift
public import Papers.arxiv_2305_15490.QuadraticCotangentLift
public import Papers.arxiv_2305_15490.QuadraticManifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lyapunov Stability Transfer and Indefinite Hamiltonian Counterexample

This module formalizes equilibrium preservation and Lyapunov stability transfer for symplectic
manifold Galerkin (SMG) and quadratic manifold cotangent lift (SMG-QMCL) reduced-order models from
Section 3.3 of Sharma, Mu, Buchfink, Geelen, Glas, and Kramer (`arXiv:2305.15490`,
`arXiv:2305.15490v2`), stated on the canonical `ODE.IsLyapunovStable` predicate
(`PaperLib.Analysis.ODE.PlanarEquilibrium`) and verified under standard Lean axioms:

1. **Equilibria and equilibrium preservation**: autonomous equilibria `IsEquilibrium` and exact
   preservation of canonical Hamiltonian equilibria pulled back along differentiable embeddings
   (`isEquilibrium_canonicalHamVec_comp_of_isEquilibrium`,
   `isEquilibrium_smg_qmcl_of_isEquilibrium`).
2. **Dirichlet stability criterion and stability transfer**: strict local extrema
   `IsStrictLocalMin` and `IsStrictLocalMax`, their invariance under continuous injective
   pullbacks, the finite-dimensional Lyapunov–Dirichlet theorem via a continuous conserved function
   on local forward trajectories (`isLyapunovStable_of_conserved_strictLocalMin`), Dirichlet's
   stability theorems for canonical Hamiltonian systems, and `ODE.IsLyapunovStable` transfer to
   general injective SMG embeddings and to the SMG-QMCL-ROM
   (`isLyapunovStable_smg_qmcl_of_strictLocalMin`,
   `isLyapunovStable_smg_qmcl_of_strictLocalMax`), instantiated on positive-definite separable
   quadratic Hamiltonians (`isLyapunovStable_smg_qmcl_sepQuad_of_posDef`).
3. **Counterexample for indefinite Hamiltonians**: an explicit 6D-to-4D (`n = 3, r = 2`) linear
   separable canonical Hamiltonian FOM and curved QMCL embedding (`Vqᵀ * Vq = 1`, `Vqbar ≠ 0`,
   `Vqᵀ * Vqbar = 0`) demonstrating that when the FOM Hamiltonian is indefinite, an
   `ODE.IsLyapunovStable` FOM equilibrium in `Set.range qmclMap` can become exponentially unstable
   for the SMG-QMCL-ROM (`exists_lyapunovStable_fom_not_lyapunovStable_smg_qmcl`).

## Main declarations

- `Papers.«arxiv-2305.15490».IsEquilibrium`,
  `Papers.«arxiv-2305.15490».isEquilibrium_canonicalHamVec_comp_of_isEquilibrium`,
  `Papers.«arxiv-2305.15490».isEquilibrium_smg_qmcl_of_isEquilibrium`
- `Papers.«arxiv-2305.15490».IsStrictLocalMin`, `Papers.«arxiv-2305.15490».IsStrictLocalMax`,
  `Papers.«arxiv-2305.15490».isLyapunovStable_of_conserved_strictLocalMin`,
  `Papers.«arxiv-2305.15490».isLyapunovStable_canonicalHamVec_of_strictLocalMin`,
  `Papers.«arxiv-2305.15490».isLyapunovStable_canonicalHamVec_of_strictLocalMax`
- `Papers.«arxiv-2305.15490».isLyapunovStable_smg_of_strictLocalMin`,
  `Papers.«arxiv-2305.15490».isLyapunovStable_smg_of_strictLocalMax`,
  `Papers.«arxiv-2305.15490».isLyapunovStable_smg_qmcl_of_strictLocalMin`,
  `Papers.«arxiv-2305.15490».isLyapunovStable_smg_qmcl_of_strictLocalMax`
- `Papers.«arxiv-2305.15490».isStrictLocalMin_sepQuadHamiltonian_zero_of_posDef`,
  `Papers.«arxiv-2305.15490».isLyapunovStable_smg_qmcl_sepQuad_of_posDef`
- `Papers.«arxiv-2305.15490».exists_lyapunovStable_fom_not_lyapunovStable_smg_qmcl`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`), Section 3.3
  (`\label{sec:symp_quad_jacobian}`, Proposition 2, lines 663–665):
  `IsEquilibrium`, `ODE.IsLyapunovStable`, `isEquilibrium_canonicalHamVec_comp_of_isEquilibrium`,
  `isEquilibrium_smg_qmcl_of_isEquilibrium`, `IsStrictLocalMin`, `IsStrictLocalMax`,
  `isLyapunovStable_of_conserved_strictLocalMin`, `isLyapunovStable_smg_of_strictLocalMin`,
  `isLyapunovStable_smg_of_strictLocalMax`, `isLyapunovStable_smg_qmcl_of_strictLocalMin`,
  `isLyapunovStable_smg_qmcl_of_strictLocalMax`, `isLyapunovStable_smg_qmcl_sepQuad_of_posDef`,
  `exists_lyapunovStable_fom_not_lyapunovStable_smg_qmcl`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped ContDiff Gradient InnerProductSpace Matrix Topology

/-! ### 1. Autonomous equilibria and equilibrium preservation -/

section EquilibriaAndLyapunov

/-- A point `x₀` is an equilibrium of an autonomous vector field `f : E → E` if `f x₀ = 0`. -/
def IsEquilibrium {E : Type*} [Zero E] (f : E → E) (x₀ : E) : Prop :=
  f x₀ = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def {E : Type*} [Zero E] (f : E → E) (x₀ : E) :
    IsEquilibrium f x₀ ↔ f x₀ = 0 := Iff.rfl

/-- Characterization `IsEquilibrium f x₀ ↔ f x₀ = 0`. -/
@[simp, grind =]
theorem isEquilibrium_iff {E : Type*} [Zero E] {f : E → E} {x₀ : E} :
    IsEquilibrium f x₀ ↔ f x₀ = 0 := Iff.rfl

/-- Every FOM equilibrium `Γ z₀` of `canonicalHamVec H` in the image of a differentiable map `Γ`
induces an equilibrium `z₀` of the reduced canonical Hamiltonian vector field
`canonicalHamVec (H ∘ Γ)`. -/
theorem isEquilibrium_canonicalHamVec_comp_of_isEquilibrium {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hΓ : DifferentiableAt ℝ Γ z₀) (hH : DifferentiableAt ℝ H (Γ z₀))
    (hEq : IsEquilibrium (canonicalHamVec H) (Γ z₀)) :
    IsEquilibrium (canonicalHamVec (H ∘ Γ)) z₀ := by
  rw [isEquilibrium_iff, canonicalHamVec_def] at hEq ⊢
  have hGradZero : gradient H (Γ z₀) = 0 := by
    have hMul := congrArg (matCLM (canonicalJ n)ᵀ) hEq
    rwa [← matCLM_mul_apply, transpose_canonicalJ_mul_self, matCLM_one,
      ContinuousLinearMap.id_apply, map_zero] at hMul
  rw [gradient_comp_eq_matCLM_transpose_jacobian hH hΓ, hGradZero, map_zero, map_zero]

/-- Under `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`, every FOM equilibrium
`qmclMap qRef pRef Vq Vqbar z₀` of `canonicalHamVec H` induces an equilibrium `z₀` of the
SMG-QMCL-ROM vector field `canonicalHamVec (qmclReducedHamiltonian H qRef pRef Vq Vqbar)`. -/
theorem isEquilibrium_smg_qmcl_of_isEquilibrium {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {z₀ : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (hH : DifferentiableAt ℝ H (qmclMap qRef pRef Vq Vqbar z₀))
    (hEq : IsEquilibrium (canonicalHamVec H) (qmclMap qRef pRef Vq Vqbar z₀)) :
    IsEquilibrium (canonicalHamVec (qmclReducedHamiltonian H qRef pRef Vq Vqbar)) z₀ := by
  rw [qmclReducedHamiltonian_def]
  exact isEquilibrium_canonicalHamVec_comp_of_isEquilibrium
    (differentiable_qmclMap qRef pRef hVq hOrth z₀) hH hEq

end EquilibriaAndLyapunov

/-! ### 2. Strict local extrema and Dirichlet's Lyapunov stability criterion -/

section DirichletStability

/-- Strict local minimum predicate: `H y₀ < H y` for every `y ≠ y₀` in some open metric ball
around `y₀`. -/
def IsStrictLocalMin {E : Type*} [MetricSpace E] (H : E → ℝ) (y₀ : E) : Prop :=
  ∃ r₀ > 0, ∀ y ∈ Metric.ball y₀ r₀, y ≠ y₀ → H y₀ < H y

/-- Definitional unfolding of `IsStrictLocalMin`. -/
theorem isStrictLocalMin_def {E : Type*} [MetricSpace E] (H : E → ℝ) (y₀ : E) :
    IsStrictLocalMin H y₀ ↔ ∃ r₀ > 0, ∀ y ∈ Metric.ball y₀ r₀, y ≠ y₀ → H y₀ < H y := Iff.rfl

/-- Characterization of `IsStrictLocalMin` via an open metric ball around `y₀`. -/
@[simp, grind =]
theorem isStrictLocalMin_iff {E : Type*} [MetricSpace E] {H : E → ℝ} {y₀ : E} :
    IsStrictLocalMin H y₀ ↔ ∃ r₀ > 0, ∀ y ∈ Metric.ball y₀ r₀, y ≠ y₀ → H y₀ < H y := Iff.rfl

/-- Strict local maximum predicate: `H y < H y₀` for every `y ≠ y₀` in some open metric ball
around `y₀`. -/
def IsStrictLocalMax {E : Type*} [MetricSpace E] (H : E → ℝ) (y₀ : E) : Prop :=
  ∃ r₀ > 0, ∀ y ∈ Metric.ball y₀ r₀, y ≠ y₀ → H y < H y₀

/-- Definitional unfolding of `IsStrictLocalMax`. -/
theorem isStrictLocalMax_def {E : Type*} [MetricSpace E] (H : E → ℝ) (y₀ : E) :
    IsStrictLocalMax H y₀ ↔ ∃ r₀ > 0, ∀ y ∈ Metric.ball y₀ r₀, y ≠ y₀ → H y < H y₀ := Iff.rfl

/-- Characterization of `IsStrictLocalMax` via an open metric ball around `y₀`. -/
@[simp, grind =]
theorem isStrictLocalMax_iff {E : Type*} [MetricSpace E] {H : E → ℝ} {y₀ : E} :
    IsStrictLocalMax H y₀ ↔ ∃ r₀ > 0, ∀ y ∈ Metric.ball y₀ r₀, y ≠ y₀ → H y < H y₀ := Iff.rfl

/-- Negating `H` turns a strict local maximum at `y₀` into a strict local minimum of `-H` at
`y₀`. -/
theorem IsStrictLocalMax.neg {E : Type*} [MetricSpace E] {H : E → ℝ} {y₀ : E}
    (h : IsStrictLocalMax H y₀) : IsStrictLocalMin (fun y ↦ -H y) y₀ := by
  obtain ⟨r₀, hr₀, hlt⟩ := h
  exact ⟨r₀, hr₀, fun y hy hne ↦ neg_lt_neg (hlt y hy hne)⟩

private lemma isLocalMin_of_isStrictLocalMin {E : Type*} [MetricSpace E] {H : E → ℝ} {y₀ : E}
    (h : IsStrictLocalMin H y₀) : IsLocalMin H y₀ := by
  obtain ⟨r₀, hr₀, hlt⟩ := h
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ hr₀) fun y hy ↦ ?_
  by_cases hne : y = y₀
  · subst hne
    exact le_rfl
  · exact (hlt y hy hne).le

/-- Pulling back a strict local minimum along a continuous injective map preserves the strict local
minimum property. -/
theorem IsStrictLocalMin.comp_injective {F E : Type*} [MetricSpace F] [MetricSpace E]
    {H : E → ℝ} {Γ : F → E} {z₀ : F}
    (hMin : IsStrictLocalMin H (Γ z₀)) (hCont : ContinuousAt Γ z₀) (hInj : Function.Injective Γ) :
    IsStrictLocalMin (H ∘ Γ) z₀ := by
  obtain ⟨r₀, hr₀, hlt⟩ := hMin
  obtain ⟨δ₀, hδ₀, hBall⟩ := Metric.continuousAt_iff.mp hCont r₀ hr₀
  refine ⟨δ₀, hδ₀, fun z hz hne ↦ ?_⟩
  exact hlt (Γ z) (hBall hz) (fun hEq ↦ hne (hInj hEq))

/-- Pulling back a strict local maximum along a continuous injective map preserves the strict local
maximum property. -/
theorem IsStrictLocalMax.comp_injective {F E : Type*} [MetricSpace F] [MetricSpace E]
    {H : E → ℝ} {Γ : F → E} {z₀ : F}
    (hMax : IsStrictLocalMax H (Γ z₀)) (hCont : ContinuousAt Γ z₀) (hInj : Function.Injective Γ) :
    IsStrictLocalMax (H ∘ Γ) z₀ := by
  obtain ⟨r₀, hr₀, hlt⟩ := hMax
  obtain ⟨δ₀, hδ₀, hBall⟩ := Metric.continuousAt_iff.mp hCont r₀ hr₀
  refine ⟨δ₀, hδ₀, fun z hz hne ↦ ?_⟩
  exact hlt (Γ z) (hBall hz) (fun hEq ↦ hne (hInj hEq))

private lemma eq_zero_apply_of_continuousOn_hasDerivAt_zero {T : ℝ} {φ : ℝ → ℝ}
    (hCont : ContinuousOn φ (Set.Icc 0 T))
    (hDeriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt φ 0 s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    φ t = φ 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) ht_pos
      (hCont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hDeriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hSub : φ t - φ 0 = 0 := by
      have hc' : (φ t - φ 0) / t = 0 := by simpa [sub_zero] using hc.symm
      exact (div_eq_zero_iff.mp hc').resolve_right ht_pos.ne'
    linarith

private lemma hamiltonian_conserved_of_isLocalForwardODESol {m : ℕ}
    {H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ} (hH : Differentiable ℝ H)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hx : ODE.IsLocalForwardODESol (canonicalHamVec H) Set.univ (x 0) T x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    H (x t) = H (x 0) :=
  eq_zero_apply_of_continuousOn_hasDerivAt_zero
    (hH.continuous.comp_continuousOn hx.continuousOn)
    (fun s hs ↦ hasDerivAt_hamiltonian_along_noncanonical (canonicalJ_transpose m)
      (hH (x s)) (hx.hasDerivAt hs))
    ht

/-- **Lyapunov–Dirichlet stability criterion via a conserved function**: if `z₀` is an equilibrium
of `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` and `V : EuclideanSpace ℝ ι → ℝ` is continuous,
has a strict local minimum at `z₀`, and is conserved along every local forward solution of `f` on
`[0, T]`, then `z₀` satisfies `ODE.IsLyapunovStable f z₀`. -/
theorem isLyapunovStable_of_conserved_strictLocalMin {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {z₀ : EuclideanSpace ℝ ι}
    {V : EuclideanSpace ℝ ι → ℝ}
    (hEq : IsEquilibrium f z₀) (hVCont : Continuous V) (hMin : IsStrictLocalMin V z₀)
    (hCons : ∀ (T : ℝ) (x : ℝ → EuclideanSpace ℝ ι),
      ODE.IsLocalForwardODESol f Set.univ (x 0) T x → ∀ t ∈ Set.Icc 0 T, V (x t) = V (x 0)) :
    ODE.IsLyapunovStable f z₀ := by
  classical
  refine ⟨hEq, fun ε hε ↦ ?_⟩
  by_cases hEmpty : IsEmpty ι
  · refine ⟨1, zero_lt_one, fun T _ x _ _ t _ ↦ ?_⟩
    have hSub : x t = z₀ := Subsingleton.elim (x t) z₀
    simpa [hSub] using hε
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hEmpty
    obtain ⟨r₀, hr₀, hStrict⟩ := hMin
    let ρ := min (ε / 2) (r₀ / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hε) (half_pos hr₀)
    have hρ_lt_ε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hρ_lt_r₀ : ρ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
    let S := Metric.sphere z₀ ρ
    have hS_ne : S.Nonempty := by
      refine ⟨z₀ + ρ • EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      simp [S, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    obtain ⟨zMin, hzMinS, hzMinLe⟩ :=
      (isCompact_sphere z₀ ρ).exists_isMinOn hS_ne hVCont.continuousOn
    have hzMinDist : dist zMin z₀ = ρ := Metric.mem_sphere.mp hzMinS
    have hzMinBall : zMin ∈ Metric.ball z₀ r₀ := by
      rw [Metric.mem_ball, hzMinDist]
      exact hρ_lt_r₀
    have hzMinNe : zMin ≠ z₀ := by
      intro hEqZ
      rw [hEqZ, dist_self] at hzMinDist
      exact hρ_pos.ne hzMinDist
    have hGap : 0 < V zMin - V z₀ := sub_pos.mpr (hStrict zMin hzMinBall hzMinNe)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ :=
      Metric.continuousAt_iff.mp hVCont.continuousAt (V zMin - V z₀) hGap
    let δ := min δ₁ ρ
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hρ_pos
    refine ⟨δ, hδ_pos, fun T _ x hx hx0 t ht ↦ ?_⟩
    by_contra hNotLt
    have hρ_le : ρ ≤ ‖x t - z₀‖ := hρ_lt_ε.le.trans (not_lt.mp hNotLt)
    let g : ℝ → ℝ := fun s ↦ ‖x s - z₀‖
    have hgCont : ContinuousOn g (Set.Icc 0 t) :=
      ((hx.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
    have hg0_lt_ρ : g 0 < ρ := hx0.trans_le (min_le_right δ₁ ρ)
    obtain ⟨s, hsIcc, hsEq⟩ :=
      intermediate_value_Icc ht.1 hgCont ⟨hg0_lt_ρ.le, hρ_le⟩
    have hxsS : x s ∈ S := by
      rw [Metric.mem_sphere, dist_eq_norm]
      exact hsEq
    have hVminLe : V zMin ≤ V (x s) := hzMinLe hxsS
    have hVx0Lt : V (x 0) < V zMin := by
      have hd0 : dist (x 0) z₀ < δ₁ := by
        rw [dist_eq_norm]
        exact hx0.trans_le (min_le_left δ₁ ρ)
      have hAbs := abs_lt.mp (hδ₁_lt hd0)
      linarith [hAbs.2]
    have hVcons : V (x s) = V (x 0) := hCons T x hx s ⟨hsIcc.1, hsIcc.2.trans ht.2⟩
    linarith

private lemma isEquilibrium_canonicalHamVec_of_isLocalMin {m : ℕ}
    {H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ} {z₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hLoc : IsLocalMin H z₀) :
    IsEquilibrium (canonicalHamVec H) z₀ := by
  rw [isEquilibrium_iff, canonicalHamVec_def]
  have hfderiv : fderiv ℝ H z₀ = 0 := hLoc.fderiv_eq_zero
  have hGrad : gradient H z₀ = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hfderiv, zero_apply, inner_zero_left]
  rw [hGrad, map_zero]

/-- **Dirichlet's stability theorem for canonical Hamiltonian systems (strict local minimum)**:
every strict local minimum `z₀` of a differentiable Hamiltonian `H : ℝ^{2m} → ℝ` is a Lyapunov
stable equilibrium (`ODE.IsLyapunovStable`) of `canonicalHamVec H`. -/
theorem isLyapunovStable_canonicalHamVec_of_strictLocalMin {m : ℕ}
    {H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ} {z₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hH : Differentiable ℝ H) (hMin : IsStrictLocalMin H z₀) :
    ODE.IsLyapunovStable (canonicalHamVec H) z₀ :=
  isLyapunovStable_of_conserved_strictLocalMin
    (isEquilibrium_canonicalHamVec_of_isLocalMin (isLocalMin_of_isStrictLocalMin hMin))
    hH.continuous hMin
    (fun _ _ hx _ ht ↦ hamiltonian_conserved_of_isLocalForwardODESol hH hx ht)

/-- **Dirichlet's stability theorem for canonical Hamiltonian systems (strict local maximum)**:
every strict local maximum `z₀` of a differentiable Hamiltonian `H : ℝ^{2m} → ℝ` is a Lyapunov
stable equilibrium (`ODE.IsLyapunovStable`) of `canonicalHamVec H`. -/
theorem isLyapunovStable_canonicalHamVec_of_strictLocalMax {m : ℕ}
    {H : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ} {z₀ : EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hH : Differentiable ℝ H) (hMax : IsStrictLocalMax H z₀) :
    ODE.IsLyapunovStable (canonicalHamVec H) z₀ := by
  have hNegMin : IsStrictLocalMin (fun z ↦ -H z) z₀ := hMax.neg
  have hEq : IsEquilibrium (canonicalHamVec H) z₀ := by
    rw [isEquilibrium_iff, canonicalHamVec_def]
    have hfderiv : fderiv ℝ H z₀ = 0 := by
      have hfNeg : fderiv ℝ (fun z ↦ -H z) z₀ = 0 :=
        (isLocalMin_of_isStrictLocalMin hNegMin).fderiv_eq_zero
      rwa [show (fun z ↦ -H z) = -H from rfl, fderiv_neg, neg_eq_zero] at hfNeg
    have hGrad : gradient H z₀ = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_gradient_left, hfderiv, zero_apply, inner_zero_left]
    rw [hGrad, map_zero]
  exact isLyapunovStable_of_conserved_strictLocalMin hEq hH.continuous.neg hNegMin
    (fun _ _ hx _ ht ↦ neg_inj.mpr (hamiltonian_conserved_of_isLocalForwardODESol hH hx ht))

/-- **Dirichlet stability transfer for general injective SMG embeddings (strict local minimum)**:
if `Γ` is differentiable and injective, `H` is differentiable, and `Γ z₀` is a strict local
minimum of `H`, then `z₀` is a Lyapunov-stable equilibrium (`ODE.IsLyapunovStable`) of the reduced
canonical Hamiltonian system `canonicalHamVec (H ∘ Γ)`. -/
theorem isLyapunovStable_smg_of_strictLocalMin {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hΓ : Differentiable ℝ Γ) (hInj : Function.Injective Γ)
    (hH : Differentiable ℝ H) (hMin : IsStrictLocalMin H (Γ z₀)) :
    ODE.IsLyapunovStable (canonicalHamVec (H ∘ Γ)) z₀ :=
  isLyapunovStable_canonicalHamVec_of_strictLocalMin (hH.comp hΓ)
    (hMin.comp_injective hΓ.continuous.continuousAt hInj)

/-- **Dirichlet stability transfer for general injective SMG embeddings (strict local maximum)**:
if `Γ` is differentiable and injective, `H` is differentiable, and `Γ z₀` is a strict local
maximum of `H`, then `z₀` is a Lyapunov-stable equilibrium (`ODE.IsLyapunovStable`) of the reduced
canonical Hamiltonian system `canonicalHamVec (H ∘ Γ)`. -/
theorem isLyapunovStable_smg_of_strictLocalMax {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hΓ : Differentiable ℝ Γ) (hInj : Function.Injective Γ)
    (hH : Differentiable ℝ H) (hMax : IsStrictLocalMax H (Γ z₀)) :
    ODE.IsLyapunovStable (canonicalHamVec (H ∘ Γ)) z₀ :=
  isLyapunovStable_canonicalHamVec_of_strictLocalMax (hH.comp hΓ)
    (hMax.comp_injective hΓ.continuous.continuousAt hInj)

/-- **Dirichlet Lyapunov stability transfer for the SMG-QMCL-ROM (strict local minimum)**: under
`V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`, if `qmclMap qRef pRef Vq Vqbar z₀` is a strict local minimum
of a differentiable FOM Hamiltonian `H`, then `z₀` is a Lyapunov-stable equilibrium
(`ODE.IsLyapunovStable`) of the SMG-QMCL-ROM
`canonicalHamVec (qmclReducedHamiltonian H qRef pRef Vq Vqbar)`. -/
theorem isLyapunovStable_smg_qmcl_of_strictLocalMin {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {z₀ : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (hH : Differentiable ℝ H)
    (hMin : IsStrictLocalMin H (qmclMap qRef pRef Vq Vqbar z₀)) :
    ODE.IsLyapunovStable (canonicalHamVec (qmclReducedHamiltonian H qRef pRef Vq Vqbar)) z₀ := by
  rw [qmclReducedHamiltonian_def]
  exact isLyapunovStable_smg_of_strictLocalMin (differentiable_qmclMap qRef pRef hVq hOrth)
    (qmclMap_injective qRef pRef hVq hOrth) hH hMin

/-- **Dirichlet Lyapunov stability transfer for the SMG-QMCL-ROM (strict local maximum)**: under
`V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`, if `qmclMap qRef pRef Vq Vqbar z₀` is a strict local maximum
of a differentiable FOM Hamiltonian `H`, then `z₀` is a Lyapunov-stable equilibrium
(`ODE.IsLyapunovStable`) of the SMG-QMCL-ROM
`canonicalHamVec (qmclReducedHamiltonian H qRef pRef Vq Vqbar)`. -/
theorem isLyapunovStable_smg_qmcl_of_strictLocalMax {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {z₀ : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (hH : Differentiable ℝ H)
    (hMax : IsStrictLocalMax H (qmclMap qRef pRef Vq Vqbar z₀)) :
    ODE.IsLyapunovStable (canonicalHamVec (qmclReducedHamiltonian H qRef pRef Vq Vqbar)) z₀ := by
  rw [qmclReducedHamiltonian_def]
  exact isLyapunovStable_smg_of_strictLocalMax (differentiable_qmclMap qRef pRef hVq hOrth)
    (qmclMap_injective qRef pRef hVq hOrth) hH hMax

/-- For positive-definite `H_q` and `H_p`, the origin `0` is a strict local minimum of the
separable quadratic FOM Hamiltonian `sepQuadHamiltonian Hq Hp`. -/
theorem isStrictLocalMin_sepQuadHamiltonian_zero_of_posDef {n : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.PosDef) (hHp : Hp.PosDef) :
    IsStrictLocalMin (sepQuadHamiltonian Hq Hp) 0 := by
  refine ⟨1, zero_lt_one, fun y _ hyNe ↦ ?_⟩
  have hZero : sepQuadHamiltonian Hq Hp 0 = 0 := by
    rw [← pairQP_zero n, sepQuadHamiltonian_pairQP]
    simp
  rw [hZero]
  have hyPair : y = pairQP (fstQ n y) (sndP n y) := (pairQP_fstQ_sndP y).symm
  conv_rhs => rw [hyPair]
  rw [sepQuadHamiltonian_pairQP]
  have hInnerEq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)),
      ⟪u, matCLM M u⟫_ℝ = star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := fun M u ↦ by
    simp [PiLp.inner_apply, matCLM_apply, mulVec, dotProduct, mul_comm]
  rw [hInnerEq Hp, hInnerEq Hq]
  have hNotBothZero : (fstQ n y).ofLp ≠ 0 ∨ (sndP n y).ofLp ≠ 0 := by
    by_contra hBoth
    push Not at hBoth
    apply hyNe
    rw [hyPair, ← pairQP_zero n, pairQP_inj]
    exact ⟨WithLp.ofLp_injective 2 hBoth.1, WithLp.ofLp_injective 2 hBoth.2⟩
  rcases hNotBothZero with hqNe | hpNe
  · have hqPos : 0 < star (fstQ n y).ofLp ⬝ᵥ (Hq *ᵥ (fstQ n y).ofLp) :=
      hHq.dotProduct_mulVec_pos hqNe
    have hpNonneg : 0 ≤ star (sndP n y).ofLp ⬝ᵥ (Hp *ᵥ (sndP n y).ofLp) :=
      hHp.posSemidef.dotProduct_mulVec_nonneg (sndP n y).ofLp
    linarith
  · have hpPos : 0 < star (sndP n y).ofLp ⬝ᵥ (Hp *ᵥ (sndP n y).ofLp) :=
      hHp.dotProduct_mulVec_pos hpNe
    have hqNonneg : 0 ≤ star (fstQ n y).ofLp ⬝ᵥ (Hq *ᵥ (fstQ n y).ofLp) :=
      hHq.posSemidef.dotProduct_mulVec_nonneg (fstQ n y).ofLp
    linarith

/-- Concrete non-vacuous corollary for positive-definite separable linear Hamiltonian systems: when
`H_q` and `H_p` are positive definite, `V_qᵀ V_q = I_r`, and `V_qᵀ V̄_q = 0`, the origin `0` is
Lyapunov stable (`ODE.IsLyapunovStable`) for both the FOM and the SMG-QMCL-ROM anchored at
`qRef = 0, pRef = 0`. -/
theorem isLyapunovStable_smg_qmcl_sepQuad_of_posDef {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.PosDef) (hHp : Hp.PosDef)
    {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    ODE.IsLyapunovStable (canonicalHamVec (sepQuadHamiltonian Hq Hp)) 0 ∧
      ODE.IsLyapunovStable
        (canonicalHamVec (qmclReducedHamiltonian (sepQuadHamiltonian Hq Hp) 0 0 Vq Vqbar)) 0 := by
  have hH : Differentiable ℝ (sepQuadHamiltonian Hq Hp) :=
    (contDiff_sepQuadHamiltonian Hq Hp).differentiable (by simp)
  have hMin0 := isStrictLocalMin_sepQuadHamiltonian_zero_of_posDef hHq hHp
  refine ⟨isLyapunovStable_canonicalHamVec_of_strictLocalMin hH hMin0, ?_⟩
  apply isLyapunovStable_smg_qmcl_of_strictLocalMin 0 0 hVq hOrth hH
  simpa [qmclMap_zero, pairQP_zero] using hMin0

end DirichletStability

/-! ### 3. Indefinite Hamiltonian counterexample to unqualified Lyapunov stability transfer -/

section IndefiniteCounterexample

private def erratumHq : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -1
    | 0, 1 => 4
    | 1, 0 => 4
    | 1, 1 => -9
    | 2, 2 => 1
    | _, _ => 0

private def erratumHp : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => -1
    | 2, 2 => 1
    | _, _ => 0

private def erratumVq : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0

private def erratumIdx11 : TauCeti.upperTriangle 2 := ⟨(1, 1), le_rfl⟩

private def erratumVqbar : Matrix (Fin 3) (TauCeti.upperTriangle 2) ℝ :=
  Matrix.of fun i idx ↦
    if i = 1 ∧ idx = erratumIdx11 then 1 else 0

private noncomputable def erratumLyap (y : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3)) : ℝ :=
  let q0 := y.ofLp (Sum.inl 0)
  let q1 := y.ofLp (Sum.inl 1)
  let q2 := y.ofLp (Sum.inl 2)
  let p0 := y.ofLp (Sum.inr 0)
  let p1 := y.ofLp (Sum.inr 1)
  let p2 := y.ofLp (Sum.inr 2)
  (2 * q0 - q1) ^ 2 + (2 * p0 + p1) ^ 2 +
    7 * (-q0 + 2 * q1) ^ 2 + (p0 + 2 * p1) ^ 2 + q2 ^ 2 + p2 ^ 2

private lemma isSymm_erratumHq : erratumHq.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma isSymm_erratumHp : erratumHp.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma erratumVqbar_mul_apply {α : Type*}
    (B : Matrix (TauCeti.upperTriangle 2) α ℝ) (i : Fin 3) (k : α) :
    (erratumVqbar * B) i k = if i = 1 then B erratumIdx11 k else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single erratumIdx11]
  · simp only [erratumVqbar, Matrix.of_apply, and_true]
    split_ifs <;> simp
  · intro idx _ hne
    simp [erratumVqbar, hne]
  · intro hAbs
    exact absurd (Finset.mem_univ erratumIdx11) hAbs

private lemma matCLM_erratumVqbar_apply (v : EuclideanSpace ℝ (TauCeti.upperTriangle 2))
    (i : Fin 3) :
    (matCLM erratumVqbar v).ofLp i = if i = 1 then v.ofLp erratumIdx11 else 0 := by
  rw [matCLM_apply, mulVec, dotProduct, Finset.sum_eq_single erratumIdx11]
  · simp only [erratumVqbar, Matrix.of_apply, and_true]
    split_ifs <;> simp
  · intro idx _ hne
    simp [erratumVqbar, hne]
  · intro hAbs
    exact absurd (Finset.mem_univ erratumIdx11) hAbs

private lemma canonicalHamVec_qmclReducedHamiltonian_sepQuad_of_orth {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    canonicalHamVec (qmclReducedHamiltonian (sepQuadHamiltonian Hq Hp) qRef pRef Vq Vqbar) yRed =
      matCLM (canonicalJ r * (jacobianMatrix (qmclMap qRef pRef Vq Vqbar) yRed)ᵀ *
        Matrix.fromBlocks Hq 0 0 Hp) (qmclMap qRef pRef Vq Vqbar yRed) := by
  have hHdiff : DifferentiableAt ℝ (sepQuadHamiltonian Hq Hp)
      (qmclMap qRef pRef Vq Vqbar yRed) :=
    (contDiff_sepQuadHamiltonian Hq Hp).differentiable (by simp) _
  have hΓdiff : DifferentiableAt ℝ (qmclMap qRef pRef Vq Vqbar) yRed :=
    differentiable_qmclMap qRef pRef hVq hOrth yRed
  rw [qmclReducedHamiltonian_def, canonicalHamVec_def,
    gradient_comp_eq_matCLM_transpose_jacobian hHdiff hΓdiff,
    gradient_sepQuadHamiltonian hHq hHp, matCLM_mul_apply, matCLM_mul_apply]

private lemma erratum_fom_lyapunovStable :
    ODE.IsLyapunovStable (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp)) 0 := by
  have hEq0 : IsEquilibrium (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp)) 0 := by
    rw [isEquilibrium_iff, ← pairQP_zero 3,
      canonicalHamVec_sepQuadHamiltonian isSymm_erratumHq isSymm_erratumHp, pairQP_zero, map_zero]
  have hCoordCont : ∀ k : Fin 3 ⊕ Fin 3,
      Continuous (fun y : EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) ↦ y.ofLp k) := fun k ↦
    (PiLp.proj 2 (fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) k :
      EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) →L[ℝ] ℝ).continuous
  have hVCont : Continuous erratumLyap := by
    unfold erratumLyap
    have c0 := hCoordCont (Sum.inl 0)
    have c1 := hCoordCont (Sum.inl 1)
    have c2 := hCoordCont (Sum.inl 2)
    have d0 := hCoordCont (Sum.inr 0)
    have d1 := hCoordCont (Sum.inr 1)
    have d2 := hCoordCont (Sum.inr 2)
    exact (((((((continuous_const.mul c0).sub c1).pow 2).add
      (((continuous_const.mul d0).add d1).pow 2)).add
        (continuous_const.mul ((c0.neg.add (continuous_const.mul c1)).pow 2))).add
          ((d0.add (continuous_const.mul d1)).pow 2)).add (c2.pow 2)).add (d2.pow 2)
  have hMin : IsStrictLocalMin erratumLyap 0 := by
    refine ⟨1, zero_lt_one, fun y _ hyNe ↦ ?_⟩
    have hV0 : erratumLyap 0 = 0 := by
      unfold erratumLyap
      norm_num
    rw [hV0]
    have hNormPos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyNe)
    have hNormExpand : ‖y‖ ^ 2 =
        y.ofLp (Sum.inl 0) ^ 2 + y.ofLp (Sum.inl 1) ^ 2 + y.ofLp (Sum.inl 2) ^ 2 +
          y.ofLp (Sum.inr 0) ^ 2 + y.ofLp (Sum.inr 1) ^ 2 + y.ofLp (Sum.inr 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_three]
      ring
    have hLower : ‖y‖ ^ 2 ≤ 2 * erratumLyap y := by
      rw [hNormExpand]
      unfold erratumLyap
      have hSqQ : 0 ≤ (21 * y.ofLp (Sum.inl 0) - 32 * y.ofLp (Sum.inl 1)) ^ 2 := sq_nonneg _
      have hSqP : 0 ≤ (9 * y.ofLp (Sum.inr 0) + 8 * y.ofLp (Sum.inr 1)) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (y.ofLp (Sum.inl 1)), sq_nonneg (y.ofLp (Sum.inr 1)),
        sq_nonneg (y.ofLp (Sum.inl 2)), sq_nonneg (y.ofLp (Sum.inr 2))]
    linarith
  refine isLyapunovStable_of_conserved_strictLocalMin hEq0 hVCont hMin fun T x hx t ht ↦ ?_
  refine eq_zero_apply_of_continuousOn_hasDerivAt_zero
    (hVCont.comp_continuousOn hx.continuousOn) (fun s hs ↦ ?_) ht
  let coord : (Fin 3 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 3 ⊕ Fin 3) →L[ℝ] ℝ :=
    fun k ↦ PiLp.proj 2 (fun _ : Fin 3 ⊕ Fin 3 ↦ ℝ) k
  have hc : ∀ k, HasDerivAt (fun τ ↦ (x τ).ofLp k)
      ((canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s)).ofLp k) s := fun k ↦
    (coord k).hasFDerivAt.comp_hasDerivAt s (hx.hasDerivAt hs)
  have hVec : canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s) =
      pairQP (matCLM erratumHp (sndP 3 (x s))) (-matCLM erratumHq (fstQ 3 (x s))) := by
    conv_lhs => rw [← pairQP_fstQ_sndP (x s)]
    exact canonicalHamVec_sepQuadHamiltonian_pairQP isSymm_erratumHq isSymm_erratumHp _ _
  let q0 := (x s).ofLp (Sum.inl 0)
  let q1 := (x s).ofLp (Sum.inl 1)
  let q2 := (x s).ofLp (Sum.inl 2)
  let p0 := (x s).ofLp (Sum.inr 0)
  let p1 := (x s).ofLp (Sum.inr 1)
  let p2 := (x s).ofLp (Sum.inr 2)
  have hq0' : (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s)).ofLp (Sum.inl 0) =
      p0 := by
    rw [hVec, pairQP_ofLp_inl]
    simp [erratumHp, matCLM_apply, mulVec, dotProduct, Fin.sum_univ_three, p0]
  have hq1' : (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s)).ofLp (Sum.inl 1) =
      -p1 := by
    rw [hVec, pairQP_ofLp_inl]
    simp [erratumHp, matCLM_apply, mulVec, dotProduct, Fin.sum_univ_three, p1]
  have hq2' : (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s)).ofLp (Sum.inl 2) =
      p2 := by
    rw [hVec, pairQP_ofLp_inl]
    simp [erratumHp, matCLM_apply, mulVec, dotProduct, Fin.sum_univ_three, p2]
  have hp0' : (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s)).ofLp (Sum.inr 0) =
      q0 - 4 * q1 := by
    rw [hVec, pairQP_ofLp_inr]
    simp [erratumHq, matCLM_apply, mulVec, dotProduct, Fin.sum_univ_three, q0, q1]
    ring
  have hp1' : (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s)).ofLp (Sum.inr 1) =
      -4 * q0 + 9 * q1 := by
    rw [hVec, pairQP_ofLp_inr]
    simp [erratumHq, matCLM_apply, mulVec, dotProduct, Fin.sum_univ_three, q0, q1]
    ring
  have hp2' : (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp) (x s)).ofLp (Sum.inr 2) =
      -q2 := by
    rw [hVec, pairQP_ofLp_inr]
    simp [erratumHq, matCLM_apply, mulVec, dotProduct, Fin.sum_univ_three, q2]
  have hdq0 := hq0' ▸ hc (Sum.inl 0)
  have hdq1 := hq1' ▸ hc (Sum.inl 1)
  have hdq2 := hq2' ▸ hc (Sum.inl 2)
  have hdp0 := hp0' ▸ hc (Sum.inr 0)
  have hdp1 := hp1' ▸ hc (Sum.inr 1)
  have hdp2 := hp2' ▸ hc (Sum.inr 2)
  have hu1 : HasDerivAt (fun τ ↦ 2 * (x τ).ofLp (Sum.inl 0) - (x τ).ofLp (Sum.inl 1))
      (2 * p0 - (-p1)) s := (hdq0.const_mul 2).sub hdq1
  have hv1 : HasDerivAt (fun τ ↦ 2 * (x τ).ofLp (Sum.inr 0) + (x τ).ofLp (Sum.inr 1))
      (2 * (q0 - 4 * q1) + (-4 * q0 + 9 * q1)) s := (hdp0.const_mul 2).add hdp1
  have hu2 : HasDerivAt (fun τ ↦ -(x τ).ofLp (Sum.inl 0) + 2 * (x τ).ofLp (Sum.inl 1))
      (-p0 + 2 * (-p1)) s := hdq0.neg.add (hdq1.const_mul 2)
  have hv2 : HasDerivAt (fun τ ↦ (x τ).ofLp (Sum.inr 0) + 2 * (x τ).ofLp (Sum.inr 1))
      ((q0 - 4 * q1) + 2 * (-4 * q0 + 9 * q1)) s := hdp0.add (hdp1.const_mul 2)
  have hAll :=
    (((((hu1.pow 2).add (hv1.pow 2)).add ((hu2.pow 2).const_mul 7)).add (hv2.pow 2)).add
      (hdq2.pow 2)).add (hdp2.pow 2)
  refine hAll.congr_deriv ?_
  simp only [q0, q1, q2, p0, p1, p2]
  ring

/-- **Counterexample to unqualified Lyapunov stability transfer**: there exist dimensions
`0 < r < n` (`n = 3, r = 2`), symmetric matrices `Hq, Hp` defining a linear separable canonical
Hamiltonian FOM, orthonormal linear basis `Vq` (`Vqᵀ * Vq = 1`), and a nonzero quadratic basis
`Vqbar ≠ 0` satisfying `Vqᵀ * Vqbar = 0` such that the equilibrium `0` lies in the image of
`qmclMap 0 0 Vq Vqbar` and satisfies `ODE.IsLyapunovStable` for the FOM, yet the corresponding
reduced equilibrium `0` is **not** Lyapunov stable (`¬ ODE.IsLyapunovStable`) for the
SMG-QMCL-ROM. -/
theorem exists_lyapunovStable_fom_not_lyapunovStable_smg_qmcl :
    ∃ (n r : ℕ) (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
      (Vq : Matrix (Fin n) (Fin r) ℝ)
      (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
      (z₀ : EuclideanSpace ℝ (Fin r ⊕ Fin r)),
      0 < r ∧ r < n ∧
      Hq.IsSymm ∧ Hp.IsSymm ∧
      Vqᵀ * Vq = 1 ∧
      Vqbar ≠ 0 ∧
      Vqᵀ * Vqbar = 0 ∧
      ODE.IsLyapunovStable (canonicalHamVec (sepQuadHamiltonian Hq Hp))
        (qmclMap 0 0 Vq Vqbar z₀) ∧
      IsEquilibrium
        (canonicalHamVec (qmclReducedHamiltonian (sepQuadHamiltonian Hq Hp) 0 0 Vq Vqbar)) z₀ ∧
      ¬ ODE.IsLyapunovStable
        (canonicalHamVec (qmclReducedHamiltonian (sepQuadHamiltonian Hq Hp) 0 0 Vq Vqbar)) z₀ := by
  have hVq : erratumVqᵀ * erratumVq = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [erratumVq, Matrix.mul_apply]
  have hVqbarNe : erratumVqbar ≠ 0 := by
    intro hZero
    have h1 := congrArg (fun M : Matrix _ _ ℝ ↦ M 1 erratumIdx11) hZero
    simp [erratumVqbar] at h1
  have hOrth : erratumVqᵀ * erratumVqbar = 0 := by
    ext j idx
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_three,
      erratumVq, erratumVqbar]
    fin_cases j <;> simp
  have hMapZero : qmclMap 0 0 erratumVq erratumVqbar 0 = 0 := by
    rw [qmclMap_zero, pairQP_zero]
  have hFOM : ODE.IsLyapunovStable
      (canonicalHamVec (sepQuadHamiltonian erratumHq erratumHp))
      (qmclMap 0 0 erratumVq erratumVqbar 0) := by
    rw [hMapZero]
    exact erratum_fom_lyapunovStable
  have hEqROM : IsEquilibrium
      (canonicalHamVec
        (qmclReducedHamiltonian (sepQuadHamiltonian erratumHq erratumHp) 0 0
          erratumVq erratumVqbar)) 0 :=
    isEquilibrium_smg_qmcl_of_isEquilibrium 0 0 hVq hOrth
      ((contDiff_sepQuadHamiltonian erratumHq erratumHp).differentiable (by simp) _)
      hFOM.apply_eq_zero
  refine ⟨3, 2, erratumHq, erratumHp, erratumVq, erratumVqbar, 0,
    by decide, by decide, isSymm_erratumHq, isSymm_erratumHp, hVq, hVqbarNe, hOrth,
    hFOM, hEqROM, ?_⟩
  intro hStable
  obtain ⟨δ, hδ, hTraj⟩ := hStable.norm_lt_of_global zero_lt_one
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let E0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have hSliceVec : ∀ s : ℝ,
      canonicalHamVec
        (qmclReducedHamiltonian (sepQuadHamiltonian erratumHq erratumHp) 0 0
          erratumVq erratumVqbar)
        (pairQP (s • e0) (s • e0)) = pairQP (s • e0) (s • e0) := by
    intro s
    let u := s • e0
    have hu1 : u.ofLp 1 = 0 := by simp [u, e0, EuclideanSpace.single]
    have hu0 : u.ofLp 0 = s := by simp [u, e0, EuclideanSpace.single]
    have hKronU : matCLM erratumVqbar (nonRedundantKron u) = 0 := by
      ext i
      rw [matCLM_erratumVqbar_apply]
      simp [erratumIdx11, hu1]
    have hVqbarB_col0 : ∀ (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 3),
        (erratumVqbar * kronDerivMatrix q) i 0 = 0 := by
      intro q i
      rw [erratumVqbar_mul_apply]
      simp [erratumIdx11, kronDerivMatrix_apply]
    have hMetricU : ∀ q : EuclideanSpace ℝ (Fin 2),
        matCLM (qmclMetricMatrix erratumVqbar q) u = u := by
      intro q
      let A := erratumVqbar * kronDerivMatrix q
      have hAu : A *ᵥ u.ofLp = 0 := by
        ext i
        simp [mulVec, dotProduct, Fin.sum_univ_two, A, hVqbarB_col0, hu1]
      ext k
      have hEq : qmclMetricMatrix erratumVqbar q = 1 + Aᵀ * A := by
        simp only [qmclMetricMatrix_def, A, Matrix.transpose_mul, Matrix.mul_assoc]
      simp [matCLM_apply, hEq, add_mulVec, one_mulVec, ← mulVec_mulVec, hAu]
    have hvRedU : ∀ q : EuclideanSpace ℝ (Fin 2), qmclVRed erratumVqbar q u = u := by
      intro q
      calc
        qmclVRed erratumVqbar q u
          = matCLM (qmclMetricMatrix erratumVqbar q)⁻¹
              (matCLM (qmclMetricMatrix erratumVqbar q) u) := by
                rw [qmclVRed_def, hMetricU q]
        _ = u := by
              rw [← matCLM_mul_apply, inv_mul_qmclMetricMatrix, matCLM_one,
                ContinuousLinearMap.id_apply]
    have hVqU : matCLM erratumVq u = s • E0 := by
      ext i
      fin_cases i <;>
        simp [erratumVq, matCLM_apply, mulVec, dotProduct, hu0, hu1, E0, EuclideanSpace.single]
    have hMomConst : ∀ q : EuclideanSpace ℝ (Fin 2),
        mclMomentum (qmclPos 0 erratumVq erratumVqbar) 0 q u = s • E0 := by
      intro q
      rw [← qmclMomentum_eq_mclMomentum 0 0 hVq hOrth q u, qmclMomentum_def, zero_add, hvRedU q,
        matCLM_add, add_apply, hVqU]
      have hZ : matCLM (erratumVqbar * kronDerivMatrix q) u = 0 := by
        ext i
        rw [matCLM_apply, mulVec, dotProduct, Fin.sum_univ_two, hVqbarB_col0 q i, hu1]
        simp
      rw [hZ, add_zero]
    have hPosU : qmclPos 0 erratumVq erratumVqbar u = s • E0 := by
      rw [qmclPos_def, quadApproxMap_def, zero_add, hKronU, add_zero, hVqU]
    have hMapU : qmclMap 0 0 erratumVq erratumVqbar (pairQP u u) = pairQP (s • E0) (s • E0) := by
      rw [qmclMap_pairQP, hPosU, qmclMomentum_eq_mclMomentum 0 0 hVq hOrth u u, hMomConst u]
    have hBu : erratumVqbar * kronDerivMatrix u = 0 := by
      ext i k
      fin_cases k
      · exact hVqbarB_col0 u i
      · rw [erratumVqbar_mul_apply]
        simp [erratumIdx11, kronDerivMatrix_apply, hu1]
    have hJacPosU : jacobianMatrix (qmclPos 0 erratumVq erratumVqbar) u = erratumVq := by
      rw [jacobianMatrix_qmclPos, hBu, add_zero]
    have hJacMomU :
        jacobianMatrix (fun q ↦ mclMomentum (qmclPos 0 erratumVq erratumVqbar) 0 q u) u = 0 := by
      have hConstFn : (fun q ↦ mclMomentum (qmclPos 0 erratumVq erratumVqbar) 0 q u) =
          fun _ ↦ s • E0 := funext hMomConst
      rw [hConstFn]
      exact jacobianMatrix_eq_of_hasFDerivAt
        (by simpa [matCLM_zero] using hasFDerivAt_const (s • E0) u)
    have hJacMapU : jacobianMatrix (qmclMap 0 0 erratumVq erratumVqbar) (pairQP u u) =
        Matrix.fromBlocks erratumVq 0 0 erratumVq := by
      rw [qmclMap_eq_mclMap 0 0 hVq hOrth,
        jacobianMatrix_mclMap (contDiff_qmclPos 0 erratumVq erratumVqbar)
          (isImmersion_qmclPos 0 hVq hOrth) 0 (pairQP u u),
        fstQ_pairQP, sndP_pairQP, hJacPosU, hJacMomU,
        pinv_eq_transpose_of_transpose_mul_self_eq_one hVq, transpose_transpose]
    rw [canonicalHamVec_qmclReducedHamiltonian_sepQuad_of_orth isSymm_erratumHq isSymm_erratumHp
        0 0 hVq hOrth,
      hJacMapU, hMapU, matCLM_mul_apply, matCLM_mul_apply, matCLM_fromBlocks_pairQP]
    simp only [matCLM_zero, zero_apply, add_zero, zero_add, Matrix.fromBlocks_transpose,
      transpose_zero, matCLM_fromBlocks_pairQP, matCLM_canonicalJ_pairQP]
    have hHqE0 : matCLM erratumVqᵀ (matCLM erratumHq (s • E0)) = -u := by
      ext j
      fin_cases j <;>
        simp [erratumVq, erratumHq, matCLM_apply, mulVec, dotProduct, E0, u, e0,
          EuclideanSpace.single]
    have hHpE0 : matCLM erratumVqᵀ (matCLM erratumHp (s • E0)) = u := by
      ext j
      fin_cases j <;>
        simp [erratumVq, erratumHp, matCLM_apply, mulVec, dotProduct, E0, u, e0,
          EuclideanSpace.single]
    rw [hHqE0, hHpE0, neg_neg]
  let c : ℝ := δ / 2
  have hc_pos : 0 < c := half_pos hδ
  let zTraj : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun t ↦ (c * Real.exp t) • pairQP e0 e0
  have hzDeriv : ∀ t,
      HasDerivAt zTraj
        (canonicalHamVec
          (qmclReducedHamiltonian (sepQuadHamiltonian erratumHq erratumHp) 0 0
            erratumVq erratumVqbar) (zTraj t)) t := by
    intro t
    have hPairSmul : zTraj t = pairQP ((c * Real.exp t) • e0) ((c * Real.exp t) • e0) := by
      simp [zTraj, pairQP_smul]
    rw [hPairSmul, hSliceVec (c * Real.exp t), ← hPairSmul]
    have hScalar : HasDerivAt (fun τ ↦ c * Real.exp τ) (c * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul c
    exact hScalar.smul_const (pairQP e0 e0)
  have hzGlobal : ODE.IsGlobalForwardODESol
      (canonicalHamVec
        (qmclReducedHamiltonian (sepQuadHamiltonian erratumHq erratumHp) 0 0
          erratumVq erratumVqbar))
      Set.univ (zTraj 0) zTraj :=
    ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ (hzDeriv t).hasDerivWithinAt⟩
  have hNormPair : ‖pairQP e0 e0‖ ^ 2 = 2 := by
    rw [norm_sq_pairQP]
    simp [e0, EuclideanSpace.single]
    norm_num
  have hz0Norm : ‖zTraj 0 - 0‖ < δ := by
    have hSqLt : ‖zTraj 0 - 0‖ ^ 2 < δ ^ 2 := by
      simp only [zTraj, sub_zero, Real.exp_zero, mul_one, norm_smul, Real.norm_of_nonneg hc_pos.le,
        mul_pow, hNormPair, c]
      nlinarith [sq_pos_of_pos hδ]
    nlinarith [norm_nonneg (zTraj 0 - 0), hδ]
  let tStar : ℝ := max 0 (Real.log (2 / c))
  have htStarNonneg : 0 ≤ tStar := le_max_left _ _
  have hBound := hTraj zTraj hzGlobal hz0Norm tStar htStarNonneg
  have hExpGe : 2 ≤ c * Real.exp tStar := by
    have hLogLe : Real.log (2 / c) ≤ tStar := le_max_right _ _
    have hExpLe : 2 / c ≤ Real.exp tStar := Real.le_exp_of_log_le hLogLe
    rw [mul_comm]
    exact (div_le_iff₀ hc_pos).mp hExpLe
  have hNonneg : 0 ≤ c * Real.exp tStar := mul_nonneg hc_pos.le (Real.exp_pos tStar).le
  have hNormSqStar : ‖zTraj tStar - 0‖ ^ 2 = (c * Real.exp tStar) ^ 2 * 2 := by
    simp only [zTraj, sub_zero, norm_smul, Real.norm_of_nonneg hNonneg, mul_pow, hNormPair]
  nlinarith [norm_nonneg (zTraj tStar - 0)]

end IndefiniteCounterexample

end Papers.arxiv_2305_15490
