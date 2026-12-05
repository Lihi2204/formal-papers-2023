module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Løvbak, Frédéric Blondeel, Adam Lee,
   Lander Vanroye, Andreas Van Barel, Giovanni Samaey, "Reversible random number generation for
   adjoint Monte Carlo simulation of the heat equation", arXiv:2302.02778,
   https://arxiv.org/abs/2302.02778, DOI: https://doi.org/10.1007/978-3-031-59762-6_22. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Discrete Adjoint Optimization and KKT Stationarity

This module formalizes the finite-dimensional discrete PDE-constrained optimization problem, the
implicit-function sensitivity chain rule, the discrete Lagrangian, first-order KKT stationarity,
and the fundamental discrete adjoint gradient identity from Sections 1 and 2 of Emil Løvbak,
Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, and Giovanni Samaey, *Reversible
random number generation for adjoint Monte Carlo simulation of the heat equation*
(`arXiv:2302.02778`).

## Main declarations

- `discreteLagrangian`: the discrete Lagrangian
  $\mathcal{L}(y, u, \lambda) = J(y, u) + \lambda^\top B(y, u)$ on finite-dimensional Euclidean
  coordinate spaces.
- `implicit_objective_hasFDerivAt`: the implicit-function chain rule for the reduced objective
  $u \mapsto J(y(u), u)$ along a local solution branch $B(y(u), u) = 0$.
- `hasFDerivAt_discreteLagrangian_lam`, `hasFDerivAt_discreteLagrangian_y`, and
  `hasFDerivAt_discreteLagrangian_u`: exact partial Fréchet derivatives of `discreteLagrangian`.
- `IsLagrangianStationary`, `isLagrangianStationary_iff_fderiv`, and
  `discreteLagrangian_eq_of_constraint`: first-order KKT stationarity conditions and objective
  equality along the constraint manifold.
- `adjoint_reduced_hasFDerivAt` and `reduced_hasFDerivAt_zero_of_stationary`: the fundamental
  discrete adjoint gradient identity expressing the reduced objective derivative without the
  state-to-control Jacobian $\mathrm{d}y/\mathrm{d}u$.

## Source correspondence

- Discrete constrained optimization and implicit-function chain rule: Section 1, eqs. (2)--(3)
  (`Loevbak.tex`, lines 104--117).
- Discrete Lagrangian, KKT stationarity, objective identity on constraint solutions, and adjoint
  gradient reduction: Section 2, eqs. (4)--(7) and unnumbered identity (`Loevbak.tex`,
  lines 138--150).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02778

open scoped Topology

private lemma hasFDerivAt_pi_unique {β : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin β → ℝ) → E} {f'₁ f'₂ : (Fin β → ℝ) →L[ℝ] E}
    {u : Fin β → ℝ} (h₁ : HasFDerivAt f f'₁ u) (h₂ : HasFDerivAt f f'₂ u) :
    f'₁ = f'₂ := by
  rcases eq_or_ne β 0 with rfl | hβ
  · apply ContinuousLinearMap.ext
    intro w
    have hw : w = 0 := Subsingleton.elim w 0
    rw [hw, map_zero, map_zero]
  · have : Nonempty (Fin β) := ⟨⟨0, Nat.pos_of_ne_zero hβ⟩⟩
    exact h₁.unique h₂

/-! ### Discrete Constrained Optimization and Implicit-Function Chain Rule -/

/-- The discrete Lagrangian $\mathcal{L}(y, u, \lambda) = J(y, u) + \sum_i \lambda_i B_i(y, u)$
for a scalar objective `J` and vector-valued constraint `B` on finite-dimensional Euclidean
spaces. -/
def discreteLagrangian {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y : Fin α → ℝ) (u : Fin β → ℝ) (lam : Fin γ → ℝ) : ℝ :=
  J y u + ∑ i : Fin γ, lam i * B y u i

/-- Unfolding identity for `discreteLagrangian`. -/
theorem discreteLagrangian_def {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ)) :
    discreteLagrangian J B =
      fun y u lam ↦ J y u + ∑ i : Fin γ, lam i * B y u i := rfl

/-- Pointwise evaluation of `discreteLagrangian`. -/
@[simp, grind =]
theorem discreteLagrangian_apply {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y : Fin α → ℝ) (u : Fin β → ℝ) (lam : Fin γ → ℝ) :
    discreteLagrangian J B y u lam = J y u + ∑ i : Fin γ, lam i * B y u i := rfl

/-- Partial Fréchet derivative in the first argument extracted from a joint derivative on a
product space. -/
theorem hasFDerivAt_fst_of_uncurry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {dfE : E →L[ℝ] G} {dfF : F →L[ℝ] G} {y' : E} {u' : F}
    (hf : HasFDerivAt (Function.uncurry f) (dfE.coprod dfF) (y', u')) :
    HasFDerivAt (fun y ↦ f y u') dfE y' := by
  have hpair : HasFDerivAt (fun y : E ↦ (y, u'))
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)) y' :=
    (hasFDerivAt_id y').prodMk (hasFDerivAt_const u' y')
  have hcomp := HasFDerivAt.comp (f := fun y : E ↦ (y, u')) y' hf hpair
  have hmap : (dfE.coprod dfF).comp ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] F)) = dfE := by
    ext v
    simp
  rw [hmap] at hcomp
  exact hcomp

/-- Partial Fréchet derivative in the second argument extracted from a joint derivative on a
product space. -/
theorem hasFDerivAt_snd_of_uncurry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {dfE : E →L[ℝ] G} {dfF : F →L[ℝ] G} {y' : E} {u' : F}
    (hf : HasFDerivAt (Function.uncurry f) (dfE.coprod dfF) (y', u')) :
    HasFDerivAt (fun u ↦ f y' u) dfF u' := by
  have hpair : HasFDerivAt (fun u : F ↦ (y', u))
      ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) u' :=
    (hasFDerivAt_const y' u').prodMk (hasFDerivAt_id u')
  have hcomp := HasFDerivAt.comp (f := fun u : F ↦ (y', u)) u' hf hpair
  have hmap : (dfE.coprod dfF).comp ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) = dfF := by
    ext w
    simp
  rw [hmap] at hcomp
  exact hcomp

/-- Implicit-function chain rule for a constrained discrete optimization problem: along a local
solution branch `B (y u) u = 0` near `u'`, the reduced objective `u ↦ J (y u) u` has Fréchet
derivative `dJu + dJy.comp dy` and the linearized constraint satisfies `dBu + dBy.comp dy = 0`. -/
theorem implicit_objective_hasFDerivAt {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y : (Fin β → ℝ) → (Fin α → ℝ))
    (dy : (Fin β → ℝ) →L[ℝ] (Fin α → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ) (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ)) (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (u' : Fin β → ℝ)
    (hBy : ∀ᶠ u in 𝓝 u', B (y u) u = 0)
    (hy : HasFDerivAt y dy u')
    (hJ : HasFDerivAt (Function.uncurry J) (dJy.coprod dJu) (y u', u'))
    (hB : HasFDerivAt (Function.uncurry B) (dBy.coprod dBu) (y u', u')) :
    HasFDerivAt (fun u ↦ J (y u) u) (dJu + dJy.comp dy) u' ∧
      dBu + dBy.comp dy = 0 := by
  have hpair : HasFDerivAt (fun u ↦ (y u, u))
      (dy.prod (ContinuousLinearMap.id ℝ (Fin β → ℝ))) u' :=
    hy.prodMk (hasFDerivAt_id u')
  have hJcomp := HasFDerivAt.comp (f := fun u ↦ (y u, u)) u' hJ hpair
  have hJmap : (dJy.coprod dJu).comp (dy.prod (ContinuousLinearMap.id ℝ (Fin β → ℝ))) =
      dJu + dJy.comp dy := by
    ext w
    simp [add_comm]
  rw [hJmap] at hJcomp
  have hBcomp := HasFDerivAt.comp (f := fun u ↦ (y u, u)) u' hB hpair
  have hBmap : (dBy.coprod dBu).comp (dy.prod (ContinuousLinearMap.id ℝ (Fin β → ℝ))) =
      dBu + dBy.comp dy := by
    ext w i
    simp [add_comm]
  rw [hBmap] at hBcomp
  have hBzero : HasFDerivAt (fun u ↦ B (y u) u) (0 : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ)) u' :=
    (hasFDerivAt_const (0 : Fin γ → ℝ) u').congr_of_eventuallyEq hBy
  exact ⟨hJcomp, hasFDerivAt_pi_unique hBcomp hBzero⟩

/-! ### KKT Stationarity and Fundamental Discrete Adjoint Gradient Identity -/

/-- Partial Fréchet derivative of `discreteLagrangian` with respect to the Lagrange multiplier
`lam`. -/
theorem hasFDerivAt_discreteLagrangian_lam {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y : Fin α → ℝ) (u : Fin β → ℝ) (lam' : Fin γ → ℝ) :
    HasFDerivAt (fun lam ↦ discreteLagrangian J B y u lam)
      (∑ i : Fin γ, B y u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) lam' := by
  have hterm : ∀ i : Fin γ, HasFDerivAt (fun lam : Fin γ → ℝ ↦ lam i * B y u i)
      (B y u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) lam' := by
    intro i
    have heq : (fun lam : Fin γ → ℝ ↦ lam i * B y u i) =
        (B y u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) := by
      ext lam
      simp [mul_comm]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt
      (B y u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i)
  have hsum : HasFDerivAt (fun lam : Fin γ → ℝ ↦ ∑ i : Fin γ, lam i * B y u i)
      (∑ i : Fin γ, B y u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) lam' :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  exact hsum.const_add (J y u)

/-- Vanishing of the multiplier partial derivative of `discreteLagrangian` is equivalent to the
constraint equation `B y u = 0`. -/
theorem discreteLagrangian_lam_fderiv_eq_zero_iff {α β γ : ℕ}
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y : Fin α → ℝ) (u : Fin β → ℝ) :
    (∑ i : Fin γ, B y u i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) = 0 ↔
      B y u = 0 := by
  constructor
  · intro h
    ext i
    have hi := DFunLike.congr_fun h (Pi.single i (1 : ℝ))
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro k _ hk
      simp [hk]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  · intro h
    simp [h]

/-- Partial Fréchet derivative of `discreteLagrangian` with respect to the state vector `y`. -/
theorem hasFDerivAt_discreteLagrangian_y {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ))
    (y' : Fin α → ℝ) (u' : Fin β → ℝ) (lam' : Fin γ → ℝ)
    (hJy : HasFDerivAt (fun y ↦ J y u') dJy y')
    (hBy : HasFDerivAt (fun y ↦ B y u') dBy y') :
    HasFDerivAt (fun y ↦ discreteLagrangian J B y u' lam')
      (dJy + ∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBy)) y' := by
  have hterm : ∀ i : Fin γ, HasFDerivAt (fun y : Fin α → ℝ ↦ lam' i * B y u' i)
      (lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBy)) y' := by
    intro i
    have hproj : HasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) (B y' u') :=
      ContinuousLinearMap.hasFDerivAt _
    have hcomp : HasFDerivAt (fun y : Fin α → ℝ ↦ B y u' i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBy) y' :=
      HasFDerivAt.comp (f := fun y : Fin α → ℝ ↦ B y u') y' hproj hBy
    exact hcomp.const_smul (lam' i)
  have hsum : HasFDerivAt (fun y : Fin α → ℝ ↦ ∑ i : Fin γ, lam' i * B y u' i)
      (∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBy)) y' :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfull := hJy.add hsum
  have heq : ((fun y : Fin α → ℝ ↦ J y u') +
      fun y : Fin α → ℝ ↦ ∑ i : Fin γ, lam' i * B y u' i) =
      fun y ↦ discreteLagrangian J B y u' lam' := by
    ext y
    rfl
  rwa [heq] at hfull

/-- Partial Fréchet derivative of `discreteLagrangian` with respect to the design vector `u`. -/
theorem hasFDerivAt_discreteLagrangian_u {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (y' : Fin α → ℝ) (u' : Fin β → ℝ) (lam' : Fin γ → ℝ)
    (hJu : HasFDerivAt (fun u ↦ J y' u) dJu u')
    (hBu : HasFDerivAt (fun u ↦ B y' u) dBu u') :
    HasFDerivAt (fun u ↦ discreteLagrangian J B y' u lam')
      (dJu + ∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu)) u' := by
  have hterm : ∀ i : Fin γ, HasFDerivAt (fun u : Fin β → ℝ ↦ lam' i * B y' u i)
      (lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu)) u' := by
    intro i
    have hproj : HasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) (B y' u') :=
      ContinuousLinearMap.hasFDerivAt _
    have hcomp : HasFDerivAt (fun u : Fin β → ℝ ↦ B y' u i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu) u' :=
      HasFDerivAt.comp (f := fun u : Fin β → ℝ ↦ B y' u) u' hproj hBu
    exact hcomp.const_smul (lam' i)
  have hsum : HasFDerivAt (fun u : Fin β → ℝ ↦ ∑ i : Fin γ, lam' i * B y' u i)
      (∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu)) u' :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hfull := hJu.add hsum
  have heq : ((fun u : Fin β → ℝ ↦ J y' u) +
      fun u : Fin β → ℝ ↦ ∑ i : Fin γ, lam' i * B y' u i) =
      fun u ↦ discreteLagrangian J B y' u lam' := by
    ext u
    rfl
  rwa [heq] at hfull

/-- First-order KKT stationarity of `(y', u', lam')` for the discrete Lagrangian: satisfaction
of the constraint equation `B y' u' = 0`, the adjoint equation
$\partial_y J + (\partial_y B)^\top \lambda' = 0$, and the design equation
$\partial_u J + (\partial_u B)^\top \lambda' = 0$. -/
def IsLagrangianStationary {α β γ : ℕ}
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ) (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ)) (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (y' : Fin α → ℝ) (u' : Fin β → ℝ) (lam' : Fin γ → ℝ) : Prop :=
  B y' u' = 0 ∧
    (∀ v : Fin α → ℝ, dJy v + ∑ i : Fin γ, lam' i * dBy v i = 0) ∧
    (∀ w : Fin β → ℝ, dJu w + ∑ i : Fin γ, lam' i * dBu w i = 0)

/-- Unfolding identity for `IsLagrangianStationary`. -/
theorem isLagrangianStationary_def {α β γ : ℕ}
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ) (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ)) (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (y' : Fin α → ℝ) (u' : Fin β → ℝ) (lam' : Fin γ → ℝ) :
    IsLagrangianStationary B dJy dJu dBy dBu y' u' lam' =
      (B y' u' = 0 ∧
        (∀ v : Fin α → ℝ, dJy v + ∑ i : Fin γ, lam' i * dBy v i = 0) ∧
        (∀ w : Fin β → ℝ, dJu w + ∑ i : Fin γ, lam' i * dBu w i = 0)) := rfl

/-- Characterization of `IsLagrangianStationary`. -/
theorem isLagrangianStationary_iff {α β γ : ℕ}
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ) (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ)) (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (y' : Fin α → ℝ) (u' : Fin β → ℝ) (lam' : Fin γ → ℝ) :
    IsLagrangianStationary B dJy dJu dBy dBu y' u' lam' ↔
      B y' u' = 0 ∧
        (∀ v : Fin α → ℝ, dJy v + ∑ i : Fin γ, lam' i * dBy v i = 0) ∧
        (∀ w : Fin β → ℝ, dJu w + ∑ i : Fin γ, lam' i * dBu w i = 0) :=
  Iff.rfl

/-- Characterization of `IsLagrangianStationary` in terms of the vanishing of the three partial
Fréchet derivative continuous linear maps of `discreteLagrangian`. -/
theorem isLagrangianStationary_iff_fderiv {α β γ : ℕ}
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ) (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ)) (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (y' : Fin α → ℝ) (u' : Fin β → ℝ) (lam' : Fin γ → ℝ) :
    IsLagrangianStationary B dJy dJu dBy dBu y' u' lam' ↔
      (∑ i : Fin γ, B y' u' i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i) = 0 ∧
      (dJy + ∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBy)) = 0 ∧
      (dJu + ∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu)) = 0 := by
  rw [isLagrangianStationary_iff, ← discreteLagrangian_lam_fderiv_eq_zero_iff B y' u']
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · intro h
      ext v
      simpa using h v
    · intro h v
      have hv := DFunLike.congr_fun h v
      simpa using hv
  · constructor
    · intro h
      ext w
      simpa using h w
    · intro h w
      have hw := DFunLike.congr_fun h w
      simpa using hw

/-- Whenever the constraint equation `B y' u' = 0` holds, the discrete Lagrangian agrees with
the objective function `J y' u'`. -/
theorem discreteLagrangian_eq_of_constraint {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y' : Fin α → ℝ) (u' : Fin β → ℝ) (lam' : Fin γ → ℝ)
    (hB : B y' u' = 0) :
    discreteLagrangian J B y' u' lam' = J y' u' := by
  simp [hB]

/-- Fundamental Discrete Adjoint Gradient Theorem: along a local solution branch `B (y u) u = 0`
with derivative `dy` at `u'`, if `lam'` solves the adjoint equation at `(y u', u')`, then the
reduced objective `u ↦ J (y u) u` has Fréchet derivative equal to the Lagrangian design partial
derivative `dJu + ∑ i, lam' i • (proj i ∘ dBu)`, eliminating `dy`. -/
theorem adjoint_reduced_hasFDerivAt {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y : (Fin β → ℝ) → (Fin α → ℝ))
    (dy : (Fin β → ℝ) →L[ℝ] (Fin α → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ) (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ)) (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (u' : Fin β → ℝ) (lam' : Fin γ → ℝ)
    (hBy : ∀ᶠ u in 𝓝 u', B (y u) u = 0)
    (hy : HasFDerivAt y dy u')
    (hJ : HasFDerivAt (Function.uncurry J) (dJy.coprod dJu) (y u', u'))
    (hB : HasFDerivAt (Function.uncurry B) (dBy.coprod dBu) (y u', u'))
    (hadj : ∀ v : Fin α → ℝ, dJy v + ∑ i : Fin γ, lam' i * dBy v i = 0) :
    HasFDerivAt (fun u ↦ J (y u) u)
      (dJu + ∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu)) u' := by
  obtain ⟨hJcomp, hchain⟩ := implicit_objective_hasFDerivAt J B y dy dJy dJu dBy dBu u' hBy hy hJ hB
  have hmap : dJu + dJy.comp dy =
      dJu + ∑ i : Fin γ, lam' i •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu) := by
    ext w
    have hadj_w := hadj (dy w)
    have hchain_w : ∀ i : Fin γ, dBy (dy w) i = - dBu w i := by
      intro i
      have hi := congrFun (DFunLike.congr_fun hchain w) i
      simp only [add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply,
        zero_apply, Pi.zero_apply] at hi
      linarith
    have hdJy_w : dJy (dy w) = ∑ i : Fin γ, lam' i * dBu w i := by
      have hsub : dJy (dy w) = - ∑ i : Fin γ, lam' i * dBy (dy w) i :=
        eq_neg_of_add_eq_zero_left hadj_w
      rw [hsub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hchain_w i]
      ring
    simp [hdJy_w]
  rwa [← hmap]

/-- At a KKT stationary point along a local solution branch `B (y u) u = 0`, the reduced objective
`u ↦ J (y u) u` has zero Fréchet derivative at `u'`. -/
theorem reduced_hasFDerivAt_zero_of_stationary {α β γ : ℕ}
    (J : (Fin α → ℝ) → (Fin β → ℝ) → ℝ)
    (B : (Fin α → ℝ) → (Fin β → ℝ) → (Fin γ → ℝ))
    (y : (Fin β → ℝ) → (Fin α → ℝ))
    (dy : (Fin β → ℝ) →L[ℝ] (Fin α → ℝ))
    (dJy : (Fin α → ℝ) →L[ℝ] ℝ) (dJu : (Fin β → ℝ) →L[ℝ] ℝ)
    (dBy : (Fin α → ℝ) →L[ℝ] (Fin γ → ℝ)) (dBu : (Fin β → ℝ) →L[ℝ] (Fin γ → ℝ))
    (u' : Fin β → ℝ) (lam' : Fin γ → ℝ)
    (hBy : ∀ᶠ u in 𝓝 u', B (y u) u = 0)
    (hy : HasFDerivAt y dy u')
    (hJ : HasFDerivAt (Function.uncurry J) (dJy.coprod dJu) (y u', u'))
    (hB : HasFDerivAt (Function.uncurry B) (dBy.coprod dBu) (y u', u'))
    (hStat : IsLagrangianStationary B dJy dJu dBy dBu (y u') u' lam') :
    HasFDerivAt (fun u ↦ J (y u) u) (0 : (Fin β → ℝ) →L[ℝ] ℝ) u' := by
  have hadj := adjoint_reduced_hasFDerivAt J B y dy dJy dJu dBy dBu u' lam' hBy hy hJ hB hStat.2.1
  have hzero : (dJu + ∑ i : Fin γ, lam' i •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin γ ↦ ℝ) i).comp dBu)) = 0 := by
    ext w
    simpa using hStat.2.2 w
  rwa [hzero] at hadj

end Papers.arxiv_2302_02778
