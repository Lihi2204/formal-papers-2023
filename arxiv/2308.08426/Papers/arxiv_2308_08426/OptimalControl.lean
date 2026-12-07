module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v3,
   https://arxiv.org/abs/2308.08426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08426.ImplicitFunction
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Trajectory Carriers and Parameterized Optimal Control KKT Theory

Hilbert-space optimal control trajectory carriers, dynamical rollout equivalence, discrete-time
Lagrangian, and KKT / Pontryagin optimality conditions from Section 3 and Appendix A of Oshin,
Almubarak, and Theodorou, *Differentiable Robust Model Predictive Control* (`arXiv:2308.08426v3`),
verified under standard Lean axioms:

1. **Canonical Hilbert Trajectory Spaces and Parameterized Optimal Control**: finite-horizon $L^2$
   carriers (`OcStateTraj`, `OcControlTraj`, `OcTraj`, `OcCostate`, `OcAugmented`), stagewise
   projections and $L^2$ inner product (`ocAugmented_inner_eq`), dynamical rollout equivalence
   (`IsFeasibleOcTraj`, `ocRolloutTraj`, `isFeasibleOcTraj_iff_eq_ocRolloutTraj`), and parameterized
   optimal control optimality (`ocCost`, `IsParameterizedOcSolution`,
   `IsLocalParameterizedOcSolution`, `isParameterizedOcSolution_quadraticTracking`).
2. **Discrete-Time Lagrangian and KKT / Pontryagin Optimality**: discrete-time Lagrangian
   `ocLagrangian`, backward costate recursion `optimalCostate`, five-block augmented gradient
   `ocLagrangianGradZ`, Fréchet/Hilbert gradient theorem `hasGradientAt_ocLagrangian`, and
   existence and uniqueness of KKT costate multipliers (`optimality_conditions_parameterized_oc`,
   `optimality_conditions_of_isLocalParameterizedOcSolution`).

## Main declarations

- `Papers.arxiv_2308_08426.OcStateTraj`, `Papers.arxiv_2308_08426.OcControlTraj`,
  `Papers.arxiv_2308_08426.OcTraj`, `Papers.arxiv_2308_08426.OcCostate`,
  `Papers.arxiv_2308_08426.OcAugmented`, `Papers.arxiv_2308_08426.ocAugmented_inner_eq`,
  `Papers.arxiv_2308_08426.IsFeasibleOcTraj`, `Papers.arxiv_2308_08426.ocRolloutTraj`,
  `Papers.arxiv_2308_08426.isFeasibleOcTraj_iff_eq_ocRolloutTraj`,
  `Papers.arxiv_2308_08426.ocCost`, `Papers.arxiv_2308_08426.IsParameterizedOcSolution`,
  `Papers.arxiv_2308_08426.IsLocalParameterizedOcSolution`,
  `Papers.arxiv_2308_08426.isParameterizedOcSolution_quadraticTracking`.
- `Papers.arxiv_2308_08426.ocLagrangian`, `Papers.arxiv_2308_08426.optimalCostate`,
  `Papers.arxiv_2308_08426.ocLagrangianGradZ`,
  `Papers.arxiv_2308_08426.hasGradientAt_ocLagrangian`,
  `Papers.arxiv_2308_08426.gradient_ocLagrangian_eq`,
  `Papers.arxiv_2308_08426.optimality_conditions_of_isLocalParameterizedOcSolution`,
  `Papers.arxiv_2308_08426.optimality_conditions_parameterized_oc`.

## Source correspondence

In `sections/3_doc.tex` and
`supplementary/1_optimality_conditions.tex`:
- :
  `Papers.arxiv_2308_08426.OcTraj`, `Papers.arxiv_2308_08426.IsFeasibleOcTraj`,
  `Papers.arxiv_2308_08426.ocRolloutTraj`, `Papers.arxiv_2308_08426.ocCost`,
  `Papers.arxiv_2308_08426.IsParameterizedOcSolution`,
  `Papers.arxiv_2308_08426.IsLocalParameterizedOcSolution`,
  `Papers.arxiv_2308_08426.isParameterizedOcSolution_quadraticTracking`.
- , :
  `Papers.arxiv_2308_08426.ocLagrangian`, `Papers.arxiv_2308_08426.optimalCostate`,
  `Papers.arxiv_2308_08426.ocLagrangianGradZ`,
  `Papers.arxiv_2308_08426.hasGradientAt_ocLagrangian`,
  `Papers.arxiv_2308_08426.optimality_conditions_of_isLocalParameterizedOcSolution`,
  `Papers.arxiv_2308_08426.optimality_conditions_parameterized_oc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open Filter PaperLib Set
open scoped ContDiff Gradient InnerProductSpace NNReal Ring Topology

section SliceHelpers
variable {Z Θ W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma hasFDerivAt_fst_slice {F : Z × Θ → W} {z : Z} {θ : Θ}
    (hF : DifferentiableAt ℝ F (z, θ)) :
    HasFDerivAt (fun z' ↦ F (z', θ)) (fderiv ℝ F (z, θ) ∘L .inl ℝ Z Θ) z :=
  hF.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const θ z))

private lemma hasFDerivAt_snd_slice {F : Z × Θ → W} {z : Z} {θ : Θ}
    (hF : DifferentiableAt ℝ F (z, θ)) :
    HasFDerivAt (fun θ' ↦ F (z, θ')) (fderiv ℝ F (z, θ) ∘L .inr ℝ Z Θ) θ :=
  hF.hasFDerivAt.comp θ ((hasFDerivAt_const z θ).prodMk (hasFDerivAt_id θ))

private lemma fderiv_prod_apply {g : Z × Θ → W} {x dx : Z} {u du : Θ}
    (hg : DifferentiableAt ℝ g (x, u)) : fderiv ℝ g (x, u) (dx, du) =
      fderiv ℝ (fun x' ↦ g (x', u)) x dx + fderiv ℝ (fun u' ↦ g (x, u')) u du := by
  rw [← ContinuousLinearMap.comp_inl_add_comp_inr (fderiv ℝ g (x, u)) (dx, du),
    ← (hasFDerivAt_fst_slice hg).fderiv, ← (hasFDerivAt_snd_slice hg).fderiv]
end SliceHelpers

/-! ### 1. Canonical Hilbert Trajectory Carriers and Parameterized Optimal Control -/

/-- Finite-horizon $L^2$ state trajectory space `Fin (N + 1) → X`. -/
abbrev OcStateTraj (X : Type*) (N : ℕ) : Type _ := PiLp 2 (fun _ : Fin (N + 1) ↦ X)

/-- Finite-horizon $L^2$ control trajectory space `Fin N → U`. -/
abbrev OcControlTraj (U : Type*) (N : ℕ) : Type _ := PiLp 2 (fun _ : Fin N ↦ U)

/-- Primal state-control $L^2$ trajectory space `(x₀, …, x_N, u₀, …, u_{N-1})`. -/
abbrev OcTraj (X U : Type*) (N : ℕ) : Type _ := WithLp 2 (OcStateTraj X N × OcControlTraj U N)

/-- Finite-horizon $L^2$ costate trajectory space `Fin (N + 1) → X`. -/
abbrev OcCostate (X : Type*) (N : ℕ) : Type _ := PiLp 2 (fun _ : Fin (N + 1) ↦ X)

/-- Augmented primal-dual $L^2$ trajectory space `(τ, λ)`. -/
abbrev OcAugmented (X U : Type*) (N : ℕ) : Type _ := WithLp 2 (OcTraj X U N × OcCostate X N)

section BasicProjections
variable {X U : Type*} {N : ℕ}

/-- Bundle state trajectory `x` and control trajectory `u` into `OcTraj X U N`. -/
def mkOcTraj (x : OcStateTraj X N) (u : OcControlTraj U N) : OcTraj X U N :=
  WithLp.toLp 2 (x, u)

theorem mkOcTraj_def (x : OcStateTraj X N) (u : OcControlTraj U N) :
    mkOcTraj x u = WithLp.toLp 2 (x, u) := rfl

/-- State trajectory component of `τ : OcTraj X U N`. -/
def ocTrajState (τ : OcTraj X U N) : OcStateTraj X N := (WithLp.ofLp τ).1

theorem ocTrajState_def (τ : OcTraj X U N) : ocTrajState τ = (WithLp.ofLp τ).1 := rfl

/-- Control trajectory component of `τ : OcTraj X U N`. -/
def ocTrajControl (τ : OcTraj X U N) : OcControlTraj U N := (WithLp.ofLp τ).2

theorem ocTrajControl_def (τ : OcTraj X U N) : ocTrajControl τ = (WithLp.ofLp τ).2 := rfl

@[simp, grind =] lemma ocTrajState_mkOcTraj (x : OcStateTraj X N) (u : OcControlTraj U N) :
    ocTrajState (mkOcTraj x u) = x := rfl
@[simp, grind =] lemma ocTrajControl_mkOcTraj (x : OcStateTraj X N) (u : OcControlTraj U N) :
    ocTrajControl (mkOcTraj x u) = u := rfl
@[simp, grind =] lemma mkOcTraj_eta (τ : OcTraj X U N) :
    mkOcTraj (ocTrajState τ) (ocTrajControl τ) = τ := rfl

/-- Componentwise extensionality for `OcTraj X U N`. -/
theorem ocTraj_ext {τ₁ τ₂ : OcTraj X U N} (hx : ocTrajState τ₁ = ocTrajState τ₂)
    (hu : ocTrajControl τ₁ = ocTrajControl τ₂) : τ₁ = τ₂ := by
  rw [← mkOcTraj_eta τ₁, ← mkOcTraj_eta τ₂, hx, hu]

/-- Bundle primal trajectory `τ` and costate trajectory `lam` into `OcAugmented X U N`. -/
def mkOcAugmented (τ : OcTraj X U N) (lam : OcCostate X N) : OcAugmented X U N :=
  WithLp.toLp 2 (τ, lam)

theorem mkOcAugmented_def (τ : OcTraj X U N) (lam : OcCostate X N) :
    mkOcAugmented τ lam = WithLp.toLp 2 (τ, lam) := rfl

/-- Primal trajectory component of `z : OcAugmented X U N`. -/
def ocAugTraj (z : OcAugmented X U N) : OcTraj X U N := (WithLp.ofLp z).1

theorem ocAugTraj_def (z : OcAugmented X U N) : ocAugTraj z = (WithLp.ofLp z).1 := rfl

/-- State trajectory component of `z : OcAugmented X U N`. -/
def ocAugState (z : OcAugmented X U N) : OcStateTraj X N := ocTrajState (ocAugTraj z)

theorem ocAugState_def (z : OcAugmented X U N) : ocAugState z = ocTrajState (ocAugTraj z) := rfl

/-- Control trajectory component of `z : OcAugmented X U N`. -/
def ocAugControl (z : OcAugmented X U N) : OcControlTraj U N := ocTrajControl (ocAugTraj z)

theorem ocAugControl_def (z : OcAugmented X U N) :
    ocAugControl z = ocTrajControl (ocAugTraj z) := rfl

/-- Costate trajectory component of `z : OcAugmented X U N`. -/
def ocAugCostate (z : OcAugmented X U N) : OcCostate X N := (WithLp.ofLp z).2

theorem ocAugCostate_def (z : OcAugmented X U N) : ocAugCostate z = (WithLp.ofLp z).2 := rfl

@[simp, grind =] lemma ocAugTraj_mkOcAugmented (τ : OcTraj X U N) (lam : OcCostate X N) :
    ocAugTraj (mkOcAugmented τ lam) = τ := rfl
@[simp, grind =] lemma ocAugState_mkOcAugmented (τ : OcTraj X U N) (lam : OcCostate X N) :
    ocAugState (mkOcAugmented τ lam) = ocTrajState τ := rfl
@[simp, grind =] lemma ocAugControl_mkOcAugmented (τ : OcTraj X U N) (lam : OcCostate X N) :
    ocAugControl (mkOcAugmented τ lam) = ocTrajControl τ := rfl
@[simp, grind =] lemma ocAugCostate_mkOcAugmented (τ : OcTraj X U N) (lam : OcCostate X N) :
    ocAugCostate (mkOcAugmented τ lam) = lam := rfl
@[simp, grind =] lemma mkOcAugmented_eta (z : OcAugmented X U N) :
    mkOcAugmented (ocAugTraj z) (ocAugCostate z) = z := rfl

/-- Componentwise extensionality for `OcAugmented X U N`. -/
theorem ocAugmented_ext {z₁ z₂ : OcAugmented X U N} (hx : ocAugState z₁ = ocAugState z₂)
    (hu : ocAugControl z₁ = ocAugControl z₂) (hlam : ocAugCostate z₁ = ocAugCostate z₂) :
    z₁ = z₂ := by rw [← mkOcAugmented_eta z₁, ← mkOcAugmented_eta z₂, ocTraj_ext hx hu, hlam]
end BasicProjections

section AddGroupProjections
variable {X U : Type*} [AddCommGroup X] [AddCommGroup U] {N : ℕ}

@[simp, grind =] lemma ocTrajState_zero : ocTrajState (0 : OcTraj X U N) = 0 := rfl
@[simp, grind =] lemma ocTrajControl_zero : ocTrajControl (0 : OcTraj X U N) = 0 := rfl
@[simp, grind =] lemma ocAugTraj_zero : ocAugTraj (0 : OcAugmented X U N) = 0 := rfl
@[simp, grind =] lemma ocAugState_zero : ocAugState (0 : OcAugmented X U N) = 0 := rfl
@[simp, grind =] lemma ocAugControl_zero : ocAugControl (0 : OcAugmented X U N) = 0 := rfl
@[simp, grind =] lemma ocAugCostate_zero : ocAugCostate (0 : OcAugmented X U N) = 0 := rfl
@[simp, grind =] lemma ocAugState_neg (z : OcAugmented X U N) :
    ocAugState (-z) = -ocAugState z := rfl
@[simp, grind =] lemma ocAugControl_neg (z : OcAugmented X U N) :
    ocAugControl (-z) = -ocAugControl z := rfl
@[simp, grind =] lemma ocAugCostate_neg (z : OcAugmented X U N) :
    ocAugCostate (-z) = -ocAugCostate z := rfl
@[simp, grind =] lemma ocAugState_add (z w : OcAugmented X U N) :
    ocAugState (z + w) = ocAugState z + ocAugState w := rfl
@[simp, grind =] lemma ocAugControl_add (z w : OcAugmented X U N) :
    ocAugControl (z + w) = ocAugControl z + ocAugControl w := rfl
@[simp, grind =] lemma ocAugCostate_add (z w : OcAugmented X U N) :
    ocAugCostate (z + w) = ocAugCostate z + ocAugCostate w := rfl
end AddGroupProjections

section NormedProjections
variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {N : ℕ}

/-- Continuous linear evaluation of the primal trajectory `ocAugTraj` on `OcAugmented X U N`. -/
def ocAugTrajCLM : OcAugmented X U N →L[ℝ] OcTraj X U N :=
  WithLp.fstL 2 ℝ (OcTraj X U N) (OcCostate X N)

theorem ocAugTrajCLM_def :
    ocAugTrajCLM (X := X) (U := U) (N := N) =
      WithLp.fstL 2 ℝ (OcTraj X U N) (OcCostate X N) := rfl
@[simp, grind =] lemma ocAugTrajCLM_apply (z : OcAugmented X U N) :
    ocAugTrajCLM z = ocAugTraj z := rfl

/-- Continuous linear evaluation of the `k`-th state component on `OcAugmented X U N`. -/
def ocAugStateCLM (k : Fin (N + 1)) : OcAugmented X U N →L[ℝ] X :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N + 1) ↦ X) k ∘L
    WithLp.fstL 2 ℝ (OcStateTraj X N) (OcControlTraj U N) ∘L
    WithLp.fstL 2 ℝ (OcTraj X U N) (OcCostate X N)

theorem ocAugStateCLM_def (k : Fin (N + 1)) :
    ocAugStateCLM (X := X) (U := U) k =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N + 1) ↦ X) k ∘L
        WithLp.fstL 2 ℝ (OcStateTraj X N) (OcControlTraj U N) ∘L
        WithLp.fstL 2 ℝ (OcTraj X U N) (OcCostate X N) := rfl
@[simp, grind =] lemma ocAugStateCLM_apply (k : Fin (N + 1)) (z : OcAugmented X U N) :
    ocAugStateCLM k z = ocAugState z k := rfl

/-- Continuous linear evaluation of the `k`-th control component on `OcAugmented X U N`. -/
def ocAugControlCLM (k : Fin N) : OcAugmented X U N →L[ℝ] U :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ U) k ∘L
    WithLp.sndL 2 ℝ (OcStateTraj X N) (OcControlTraj U N) ∘L
    WithLp.fstL 2 ℝ (OcTraj X U N) (OcCostate X N)

theorem ocAugControlCLM_def (k : Fin N) :
    ocAugControlCLM (X := X) (U := U) k =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ U) k ∘L
        WithLp.sndL 2 ℝ (OcStateTraj X N) (OcControlTraj U N) ∘L
        WithLp.fstL 2 ℝ (OcTraj X U N) (OcCostate X N) := rfl
@[simp, grind =] lemma ocAugControlCLM_apply (k : Fin N) (z : OcAugmented X U N) :
    ocAugControlCLM k z = ocAugControl z k := rfl

/-- Continuous linear evaluation of the `k`-th costate component on `OcAugmented X U N`. -/
def ocAugCostateCLM (k : Fin (N + 1)) : OcAugmented X U N →L[ℝ] X :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N + 1) ↦ X) k ∘L
    WithLp.sndL 2 ℝ (OcTraj X U N) (OcCostate X N)

theorem ocAugCostateCLM_def (k : Fin (N + 1)) :
    ocAugCostateCLM (X := X) (U := U) k =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N + 1) ↦ X) k ∘L
        WithLp.sndL 2 ℝ (OcTraj X U N) (OcCostate X N) := rfl
@[simp, grind =] lemma ocAugCostateCLM_apply (k : Fin (N + 1)) (z : OcAugmented X U N) :
    ocAugCostateCLM k z = ocAugCostate z k := rfl
end NormedProjections

/-- Stagewise expansion of the $L^2$ inner product on `OcAugmented X U N`. -/
theorem ocAugmented_inner_eq {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {N : ℕ} (z w : OcAugmented X U N) :
    ⟪z, w⟫_ℝ = (∑ k : Fin (N + 1), ⟪ocAugState z k, ocAugState w k⟫_ℝ) +
      (∑ k : Fin N, ⟪ocAugControl z k, ocAugControl w k⟫_ℝ) +
      (∑ k : Fin (N + 1), ⟪ocAugCostate z k, ocAugCostate w k⟫_ℝ) := by
  simp only [WithLp.prod_inner_apply, PiLp.inner_apply, ocAugState_def, ocAugControl_def,
    ocAugCostate_def, ocAugTraj_def, ocTrajState_def, ocTrajControl_def]

section RolloutAPI
variable {X U Θ : Type*} {N : ℕ} (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (θ : Θ)

/-- Dynamical feasibility of `τ : OcTraj X U N` for `x₀ = ξ θ` and `x_{k+1} = f k x_k u_k θ`. -/
def IsFeasibleOcTraj (τ : OcTraj X U N) : Prop :=
  ocTrajState τ 0 = ξ θ ∧
    ∀ k : Fin N, ocTrajState τ k.succ = f k (ocTrajState τ k.castSucc) (ocTrajControl τ k) θ

theorem isFeasibleOcTraj_def (τ : OcTraj X U N) :
    IsFeasibleOcTraj f ξ θ τ =
      (ocTrajState τ 0 = ξ θ ∧
        ∀ k : Fin N,
          ocTrajState τ k.succ = f k (ocTrajState τ k.castSucc) (ocTrajControl τ k) θ) := rfl

@[simp, grind =] lemma isFeasibleOcTraj_iff (τ : OcTraj X U N) :
    IsFeasibleOcTraj f ξ θ τ ↔
      ocTrajState τ 0 = ξ θ ∧ ∀ k : Fin N,
        ocTrajState τ k.succ = f k (ocTrajState τ k.castSucc) (ocTrajControl τ k) θ := Iff.rfl

/-- Primal trajectory rolled out from `ξ θ` under `u` via `Dynamics.stateRollout`. -/
def ocRolloutTraj (u : OcControlTraj U N) : OcTraj X U N :=
  mkOcTraj (WithLp.toLp 2 fun k : Fin (N + 1) ↦ Dynamics.stateRollout
    (fun t x uOpt ↦
      if ht : t < N then match uOpt with | some v => f ⟨t, ht⟩ x v θ | none => x else x)
    (ξ θ) (fun t ↦ if ht : t < N then some (u ⟨t, ht⟩) else none) k.1) u

@[simp, grind =] lemma ocTrajControl_ocRolloutTraj (u : OcControlTraj U N) :
    ocTrajControl (ocRolloutTraj f ξ θ u) = u := rfl
@[simp, grind =] lemma ocTrajState_ocRolloutTraj_zero (u : OcControlTraj U N) :
    ocTrajState (ocRolloutTraj f ξ θ u) 0 = ξ θ := rfl
@[simp, grind =] lemma ocTrajState_ocRolloutTraj_succ (u : OcControlTraj U N) (k : Fin N) :
    ocTrajState (ocRolloutTraj f ξ θ u) k.succ =
      f k (ocTrajState (ocRolloutTraj f ξ θ u) k.castSucc) (u k) θ := by
  simp only [ocRolloutTraj, mkOcTraj, ocTrajState, WithLp.ofLp_toLp, Fin.val_succ,
    Fin.val_castSucc, Dynamics.stateRollout_succ, k.isLt, ↓reduceDIte, Fin.eta]

/-- Every rolled-out trajectory `ocRolloutTraj f ξ θ u` satisfies `IsFeasibleOcTraj f ξ θ`. -/
theorem isFeasibleOcTraj_ocRolloutTraj (u : OcControlTraj U N) :
    IsFeasibleOcTraj f ξ θ (ocRolloutTraj f ξ θ u) :=
  ⟨ocTrajState_ocRolloutTraj_zero f ξ θ u, ocTrajState_ocRolloutTraj_succ f ξ θ u⟩

/-- Feasibility of `τ` holds if and only if `τ` equals the rollout of `ocTrajControl τ`. -/
theorem isFeasibleOcTraj_iff_eq_ocRolloutTraj (τ : OcTraj X U N) :
    IsFeasibleOcTraj f ξ θ τ ↔ τ = ocRolloutTraj f ξ θ (ocTrajControl τ) := by
  refine ⟨fun ⟨hx₀, hstep⟩ ↦ ocTraj_ext ?_ rfl, fun h ↦ h ▸ isFeasibleOcTraj_ocRolloutTraj ..⟩
  ext ⟨m, hm⟩; induction m with
  | zero => exact hx₀
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_lt_succ hm
    exact (hstep ⟨m, hmN⟩).trans ((congrArg (fun x ↦ f ⟨m, hmN⟩ x (ocTrajControl τ ⟨m, hmN⟩) θ)
      (ih (Nat.lt_succ_of_lt hmN))).trans
        (ocTrajState_ocRolloutTraj_succ f ξ θ (ocTrajControl τ) ⟨m, hmN⟩).symm)
end RolloutAPI

section CostAPI
variable {X U Θ : Type*} {N : ℕ}

/-- Parameterized optimal control cost `(∑ k, ℓ k (x_k) (u_k) θ) + φ (x_N) θ`. -/
def ocCost (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (θ : Θ) (τ : OcTraj X U N) : ℝ :=
  (∑ k : Fin N, ℓ k (ocTrajState τ k.castSucc) (ocTrajControl τ k) θ) +
    φ (ocTrajState τ (Fin.last N)) θ

theorem ocCost_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (θ : Θ) (τ : OcTraj X U N) :
    ocCost ℓ φ θ τ = (∑ k : Fin N, ℓ k (ocTrajState τ k.castSucc) (ocTrajControl τ k) θ) +
      φ (ocTrajState τ (Fin.last N)) θ := rfl
@[simp, grind =] lemma ocCost_apply (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (θ : Θ)
    (τ : OcTraj X U N) :
    ocCost ℓ φ θ τ = (∑ k : Fin N, ℓ k (ocTrajState τ k.castSucc) (ocTrajControl τ k) θ) +
      φ (ocTrajState τ (Fin.last N)) θ := rfl

/-- Global optimality of `τStar` for the parameterized discrete-time optimal control problem. -/
def IsParameterizedOcSolution (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (θ : Θ) (τStar : OcTraj X U N) : Prop :=
  IsFeasibleOcTraj f ξ θ τStar ∧
    ∀ τ, IsFeasibleOcTraj f ξ θ τ → ocCost ℓ φ θ τStar ≤ ocCost ℓ φ θ τ

theorem isParameterizedOcSolution_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (θ : Θ) (τStar : OcTraj X U N) :
    IsParameterizedOcSolution ℓ φ f ξ θ τStar =
      (IsFeasibleOcTraj f ξ θ τStar ∧
        ∀ τ, IsFeasibleOcTraj f ξ θ τ → ocCost ℓ φ θ τStar ≤ ocCost ℓ φ θ τ) := rfl
@[simp, grind =] lemma isParameterizedOcSolution_iff {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ}
    {f : Fin N → X → U → Θ → X} {ξ : Θ → X} {θ : Θ} {τStar : OcTraj X U N} :
    IsParameterizedOcSolution ℓ φ f ξ θ τStar ↔
      IsFeasibleOcTraj f ξ θ τStar ∧
        ∀ τ, IsFeasibleOcTraj f ξ θ τ → ocCost ℓ φ θ τStar ≤ ocCost ℓ φ θ τ := Iff.rfl

/-- Local optimality of `τStar` over `{τ | IsFeasibleOcTraj f ξ θ τ}`. -/
def IsLocalParameterizedOcSolution [TopologicalSpace (OcTraj X U N)]
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X) (ξ : Θ → X)
    (θ : Θ) (τStar : OcTraj X U N) : Prop :=
  IsFeasibleOcTraj f ξ θ τStar ∧ IsLocalMinOn (ocCost ℓ φ θ) {τ | IsFeasibleOcTraj f ξ θ τ} τStar

theorem isLocalParameterizedOcSolution_def [TopologicalSpace (OcTraj X U N)]
    (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X) (ξ : Θ → X)
    (θ : Θ) (τStar : OcTraj X U N) :
    IsLocalParameterizedOcSolution ℓ φ f ξ θ τStar =
      (IsFeasibleOcTraj f ξ θ τStar ∧
        IsLocalMinOn (ocCost ℓ φ θ) {τ | IsFeasibleOcTraj f ξ θ τ} τStar) := rfl
@[simp, grind =] lemma isLocalParameterizedOcSolution_iff [TopologicalSpace (OcTraj X U N)]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}
    {θ : Θ} {τStar : OcTraj X U N} :
    IsLocalParameterizedOcSolution ℓ φ f ξ θ τStar ↔
      IsFeasibleOcTraj f ξ θ τStar ∧
        IsLocalMinOn (ocCost ℓ φ θ) {τ | IsFeasibleOcTraj f ξ θ τ} τStar := Iff.rfl

/-- Every global solution of the parameterized optimal control problem is a local solution. -/
theorem IsParameterizedOcSolution.isLocalParameterizedOcSolution [TopologicalSpace (OcTraj X U N)]
    {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X} {θ : Θ}
    {τStar : OcTraj X U N} (hsol : IsParameterizedOcSolution ℓ φ f ξ θ τStar) :
    IsLocalParameterizedOcSolution ℓ φ f ξ θ τStar :=
  ⟨hsol.1, eventually_inf_principal.mpr <| Eventually.of_forall fun τ hτ ↦ hsol.2 τ hτ⟩

/-- Any feasible reference trajectory `(xRef, uRef)` attains zero cost and is both a global
and local optimal control solution for positive-semidefinite quadratic tracking costs. -/
theorem isParameterizedOcSolution_quadraticTracking {X U Θ : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {N : ℕ}
    (Q : Fin N → X →L[ℝ] X) (R : Fin N → U →L[ℝ] U) (Qf : X →L[ℝ] X)
    (hQ : ∀ k v, 0 ≤ ⟪Q k v, v⟫_ℝ) (hR : ∀ k v, 0 ≤ ⟪R k v, v⟫_ℝ)
    (hQf : ∀ v, 0 ≤ ⟪Qf v, v⟫_ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (θ : Θ)
    (xRef : OcStateTraj X N) (uRef : OcControlTraj U N)
    (hfeas : IsFeasibleOcTraj f ξ θ (mkOcTraj xRef uRef)) :
    let ℓ : Fin N → X → U → Θ → ℝ := fun k x u _ ↦
      ⟪Q k (x - xRef k.castSucc), x - xRef k.castSucc⟫_ℝ +
        ⟪R k (u - uRef k), u - uRef k⟫_ℝ
    let φ : X → Θ → ℝ := fun x _ ↦
      ⟪Qf (x - xRef (Fin.last N)), x - xRef (Fin.last N)⟫_ℝ
    ocCost ℓ φ θ (mkOcTraj xRef uRef) = 0 ∧
      IsParameterizedOcSolution ℓ φ f ξ θ (mkOcTraj xRef uRef) ∧
      IsLocalParameterizedOcSolution ℓ φ f ξ θ (mkOcTraj xRef uRef) := by
  intro ℓ φ
  have hcost0 : ocCost ℓ φ θ (mkOcTraj xRef uRef) = 0 := by
    simp [ocCost_apply, ℓ, φ]
  have hsol : IsParameterizedOcSolution ℓ φ f ξ θ (mkOcTraj xRef uRef) := by
    refine ⟨hfeas, fun τ _ ↦ ?_⟩
    rw [hcost0, ocCost_apply]
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ add_nonneg (hQ k _) (hR k _)) (hQf _)
  exact ⟨hcost0, hsol, hsol.isLocalParameterizedOcSolution⟩
end CostAPI

/-! ### 2. Discrete-Time Lagrangian, Costate Recursion, and KKT Optimality Conditions -/

section LagrangianDefs
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {N : ℕ}

/-- Discrete-time Lagrangian for the parameterized optimal control problem. -/
def ocLagrangian (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) : ℝ :=
  (∑ k : Fin N, (ℓ k (ocAugState z k.castSucc) (ocAugControl z k) θ +
    ⟪ocAugCostate z k.succ,
      f k (ocAugState z k.castSucc) (ocAugControl z k) θ - ocAugState z k.succ⟫_ℝ)) +
    ⟪ocAugCostate z 0, ξ θ - ocAugState z 0⟫_ℝ + φ (ocAugState z (Fin.last N)) θ

theorem ocLagrangian_def (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X)
    (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) : ocLagrangian ℓ φ f ξ z θ =
      (∑ k : Fin N, (ℓ k (ocAugState z k.castSucc) (ocAugControl z k) θ + ⟪ocAugCostate z k.succ,
        f k (ocAugState z k.castSucc) (ocAugControl z k) θ - ocAugState z k.succ⟫_ℝ)) +
        ⟪ocAugCostate z 0, ξ θ - ocAugState z 0⟫_ℝ + φ (ocAugState z (Fin.last N)) θ := rfl

/-- Along any feasible trajectory `τ`, `ocLagrangian` equals `ocCost ℓ φ θ τ` for all `lam`. -/
theorem ocLagrangian_of_isFeasibleOcTraj {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ}
    {f : Fin N → X → U → Θ → X} {ξ : Θ → X} {θ : Θ} {τ : OcTraj X U N}
    (hfeas : IsFeasibleOcTraj f ξ θ τ) (lam : OcCostate X N) :
    ocLagrangian ℓ φ f ξ (mkOcAugmented τ lam) θ = ocCost ℓ φ θ τ := by
  obtain ⟨hx₀, hstep⟩ := hfeas; simp [ocLagrangian_def, hx₀, hstep]
end LagrangianDefs

section CostateRecursion
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {N : ℕ}
  (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X) (θ : Θ)
  (τ : OcTraj X U N)

/-- Backward Pontryagin costate trajectory `λ^*` defined by terminal condition
`λ^*_N = ∇_x φ(x_N, θ)` and backward step `λ^*_k = ∇_x ℓ_k(x_k, u_k, θ) + (D_x f_k)† λ^*_{k+1}`. -/
noncomputable def optimalCostate : OcCostate X N :=
  WithLp.toLp 2 fun i : Fin (N + 1) ↦
    Fin.induction (∇ (fun x ↦ φ x θ) (ocTrajState τ (Fin.last N)))
      (fun j prev ↦
        ∇ (fun x ↦ ℓ j.rev x (ocTrajControl τ j.rev) θ) (ocTrajState τ j.rev.castSucc) +
          (fderiv ℝ (fun x ↦ f j.rev x (ocTrajControl τ j.rev) θ)
            (ocTrajState τ j.rev.castSucc)).adjoint prev) i.rev

@[simp, grind =] lemma optimalCostate_last :
    optimalCostate ℓ φ f θ τ (Fin.last N) = ∇ (fun x ↦ φ x θ) (ocTrajState τ (Fin.last N)) := by
  dsimp only [optimalCostate, WithLp.ofLp_toLp]; rw [Fin.rev_last]; rfl

@[simp, grind =] lemma optimalCostate_castSucc (k : Fin N) :
    optimalCostate ℓ φ f θ τ k.castSucc =
      ∇ (fun x ↦ ℓ k x (ocTrajControl τ k) θ) (ocTrajState τ k.castSucc) +
        (fderiv ℝ (fun x ↦ f k x (ocTrajControl τ k) θ)
          (ocTrajState τ k.castSucc)).adjoint (optimalCostate ℓ φ f θ τ k.succ) := by
  dsimp only [optimalCostate, WithLp.ofLp_toLp]
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, ← Fin.rev_succ]
end CostateRecursion

section RolloutDiff
variable {X U Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {N : ℕ}

private lemma differentiableAt_ocRolloutTraj {f : Fin N → X → U → Θ → X} {ξ : Θ → X} {θ : Θ}
    {τStar : OcTraj X U N} (hfeas : IsFeasibleOcTraj f ξ θ τStar)
    (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ)
      (ocTrajState τStar k.castSucc, ocTrajControl τStar k)) :
    ∃ Dx : OcControlTraj U N →L[ℝ] OcStateTraj X N, HasFDerivAt (ocRolloutTraj f ξ θ)
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (OcStateTraj X N) (OcControlTraj U N)).symm :
          OcStateTraj X N × OcControlTraj U N →L[ℝ] OcTraj X U N) ∘L
        Dx.prod (.id ℝ (OcControlTraj U N))) (ocTrajControl τStar) := by
  set u₀ := ocTrajControl τStar
  have hr : ocRolloutTraj f ξ θ u₀ = τStar :=
    ((isFeasibleOcTraj_iff_eq_ocRolloutTraj f ξ θ τStar).mp hfeas).symm
  have hsd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (fun u ↦ ocTrajState (ocRolloutTraj f ξ θ u) j) u₀ := by
    intro j; induction j using Fin.induction with
    | zero => simpa only [ocTrajState_ocRolloutTraj_zero] using differentiableAt_const (c := ξ θ)
    | succ k ih =>
      have hfk : DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ)
          (ocTrajState (ocRolloutTraj f ξ θ u₀) k.castSucc, u₀ k) := by rw [hr]; exact hf k
      have hcomp := DifferentiableAt.comp (g := fun p : X × U ↦ f k p.1 p.2 θ) u₀ hfk
        (ih.prodMk (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ U) k).differentiableAt)
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦
        ocTrajState_ocRolloutTraj_succ f ξ θ u k)
  let ePi := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (N + 1) ↦ X).symm
  exact ⟨(ePi : (Fin (N + 1) → X) →L[ℝ] OcStateTraj X N) ∘L
      ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun u ↦ ocTrajState (ocRolloutTraj f ξ θ u) j) u₀,
    (WithLp.prodContinuousLinearEquiv 2 ℝ (OcStateTraj X N) (OcControlTraj U N)).symm.hasFDerivAt
      |>.comp u₀ ((ePi.hasFDerivAt.comp u₀
        (hasFDerivAt_pi.mpr fun j ↦ (hsd j).hasFDerivAt)).prodMk (hasFDerivAt_id _))⟩
end RolloutDiff

section OptimalityConditions
variable {X U Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] {N : ℕ}

/-- Explicit five-block augmented gradient vector `∇_z L(z, θ)` in `OcAugmented X U N`. -/
noncomputable def ocLagrangianGradZ (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ)
    (f : Fin N → X → U → Θ → X) (ξ : Θ → X) (z : OcAugmented X U N) (θ : Θ) : OcAugmented X U N :=
  mkOcAugmented (mkOcTraj
    (WithLp.toLp 2 <| Fin.lastCases
      (∇ (fun x ↦ φ x θ) (ocAugState z (Fin.last N)) - ocAugCostate z (Fin.last N))
      (fun k : Fin N ↦ ∇ (fun x ↦ ℓ k x (ocAugControl z k) θ) (ocAugState z k.castSucc) +
        (fderiv ℝ (fun x ↦ f k x (ocAugControl z k) θ)
          (ocAugState z k.castSucc)).adjoint (ocAugCostate z k.succ) -
        ocAugCostate z k.castSucc))
    (WithLp.toLp 2 fun k : Fin N ↦
      ∇ (fun u ↦ ℓ k (ocAugState z k.castSucc) u θ) (ocAugControl z k) +
        (fderiv ℝ (fun u ↦ f k (ocAugState z k.castSucc) u θ)
          (ocAugControl z k)).adjoint (ocAugCostate z k.succ)))
    (WithLp.toLp 2 <| Fin.cases (ξ θ - ocAugState z 0) fun k : Fin N ↦
      f k (ocAugState z k.castSucc) (ocAugControl z k) θ - ocAugState z k.succ)

section GradZSimp
variable (ℓ : Fin N → X → U → Θ → ℝ) (φ : X → Θ → ℝ) (f : Fin N → X → U → Θ → X) (ξ : Θ → X)
  (z : OcAugmented X U N) (θ : Θ)

@[simp, grind =] lemma ocAugState_ocLagrangianGradZ_last :
    ocAugState (ocLagrangianGradZ ℓ φ f ξ z θ) (Fin.last N) =
      ∇ (fun x ↦ φ x θ) (ocAugState z (Fin.last N)) - ocAugCostate z (Fin.last N) := by
  simp [ocLagrangianGradZ]

@[simp, grind =] lemma ocAugState_ocLagrangianGradZ_castSucc (k : Fin N) :
    ocAugState (ocLagrangianGradZ ℓ φ f ξ z θ) k.castSucc =
      ∇ (fun x ↦ ℓ k x (ocAugControl z k) θ) (ocAugState z k.castSucc) +
        (fderiv ℝ (fun x ↦ f k x (ocAugControl z k) θ)
          (ocAugState z k.castSucc)).adjoint (ocAugCostate z k.succ) -
        ocAugCostate z k.castSucc := by
  simp [ocLagrangianGradZ]

@[simp, grind =] lemma ocAugControl_ocLagrangianGradZ (k : Fin N) :
    ocAugControl (ocLagrangianGradZ ℓ φ f ξ z θ) k =
      ∇ (fun u ↦ ℓ k (ocAugState z k.castSucc) u θ) (ocAugControl z k) +
        (fderiv ℝ (fun u ↦ f k (ocAugState z k.castSucc) u θ)
          (ocAugControl z k)).adjoint (ocAugCostate z k.succ) := rfl

@[simp, grind =] lemma ocAugCostate_ocLagrangianGradZ_zero :
    ocAugCostate (ocLagrangianGradZ ℓ φ f ξ z θ) 0 = ξ θ - ocAugState z 0 := by
  simp [ocLagrangianGradZ]

@[simp, grind =] lemma ocAugCostate_ocLagrangianGradZ_succ (k : Fin N) :
    ocAugCostate (ocLagrangianGradZ ℓ φ f ξ z θ) k.succ =
      f k (ocAugState z k.castSucc) (ocAugControl z k) θ - ocAugState z k.succ := by
  simp [ocLagrangianGradZ]
end GradZSimp

section OptimalityTheorems
variable {ℓ : Fin N → X → U → Θ → ℝ} {φ : X → Θ → ℝ} {f : Fin N → X → U → Θ → X} {ξ : Θ → X}

/-- Explicit Hilbert-gradient theorem for `z' ↦ ocLagrangian ℓ φ f ξ z' θ` along `z`. -/
theorem hasGradientAt_ocLagrangian {z : OcAugmented X U N} {θ : Θ}
    (hℓ : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ ℓ k p.1 p.2 θ)
      (ocAugState z k.castSucc, ocAugControl z k))
    (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ)
      (ocAugState z k.castSucc, ocAugControl z k))
    (hφ : DifferentiableAt ℝ (fun x ↦ φ x θ) (ocAugState z (Fin.last N))) :
    HasGradientAt (fun z' ↦ ocLagrangian ℓ φ f ξ z' θ) (ocLagrangianGradZ ℓ φ f ξ z θ) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let S := ocAugStateCLM (X := X) (U := U) (N := N)
  let C := ocAugControlCLM (X := X) (U := U) (N := N)
  let K := ocAugCostateCLM (X := X) (U := U) (N := N)
  have hp (k : Fin N) := ((S k.castSucc).hasFDerivAt (x := z)).prodMk ((C k).hasFDerivAt (x := z))
  have hs (k : Fin N) := (HasFDerivAt.comp (g := fun p : X × U ↦ ℓ k p.1 p.2 θ) z
    (hℓ k).hasFDerivAt (hp k)).fun_add (HasFDerivAt.inner ℝ ((K k.succ).hasFDerivAt (x := z))
      ((HasFDerivAt.comp (g := fun p : X × U ↦ f k p.1 p.2 θ) z (hf k).hasFDerivAt (hp k)).fun_sub
        ((S k.succ).hasFDerivAt (x := z))))
  have hi := HasFDerivAt.inner ℝ ((K 0).hasFDerivAt (x := z))
    ((hasFDerivAt_const (ξ θ) z).sub ((S 0).hasFDerivAt (x := z)))
  have ht := HasFDerivAt.comp (g := fun x ↦ φ x θ) z hφ.hasFDerivAt
    ((S (Fin.last N)).hasFDerivAt (x := z))
  refine (((HasFDerivAt.fun_sum fun k _ ↦ hs k).fun_add hi).fun_add ht).congr_fderiv ?_
  ext dz
  have hℓ_s (k : Fin N) : fderiv ℝ (fun p : X × U ↦ ℓ k p.1 p.2 θ)
      (ocAugState z k.castSucc, ocAugControl z k) (ocAugState dz k.castSucc, ocAugControl dz k) =
      ⟪∇ (fun x ↦ ℓ k x (ocAugControl z k) θ) (ocAugState z k.castSucc),
        ocAugState dz k.castSucc⟫_ℝ +
      ⟪∇ (fun u ↦ ℓ k (ocAugState z k.castSucc) u θ) (ocAugControl z k),
        ocAugControl dz k⟫_ℝ := by
    rw [fderiv_prod_apply (hℓ k), ← inner_gradient_left, ← inner_gradient_left]
  have hf_s (k : Fin N) :=
    fderiv_prod_apply (dx := ocAugState dz k.castSucc) (du := ocAugControl dz k) (hf k)
  simp only [S, C, K, add_apply, sum_apply, sub_apply, neg_apply, zero_sub, Pi.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Function.comp_apply,
    fderivInnerCLM_apply, ocAugStateCLM_apply, ocAugControlCLM_apply, ocAugCostateCLM_apply,
    InnerProductSpace.toDual_apply_apply, ocAugmented_inner_eq, hℓ_s, hf_s, ← inner_gradient_left]
  rw [Fin.sum_univ_castSucc (n := N)
      (f := fun i ↦ ⟪ocAugState (ocLagrangianGradZ ℓ φ f ξ z θ) i, ocAugState dz i⟫_ℝ),
    Fin.sum_univ_succ (n := N)
      (f := fun i ↦ ⟪ocAugCostate (ocLagrangianGradZ ℓ φ f ξ z θ) i, ocAugCostate dz i⟫_ℝ)]
  simp only [ocAugState_ocLagrangianGradZ_castSucc, ocAugState_ocLagrangianGradZ_last,
    ocAugControl_ocLagrangianGradZ, ocAugCostate_ocLagrangianGradZ_zero,
    ocAugCostate_ocLagrangianGradZ_succ, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have htel : (∑ x : Fin N, ⟪ocAugCostate z x.succ, ocAugState dz x.succ⟫_ℝ) +
      ⟪ocAugCostate z 0, ocAugState dz 0⟫_ℝ =
      (∑ x : Fin N, ⟪ocAugCostate z x.castSucc, ocAugState dz x.castSucc⟫_ℝ) +
        ⟪ocAugCostate z (Fin.last N), ocAugState dz (Fin.last N)⟫_ℝ := by
    rw [add_comm, ← Fin.sum_univ_succ (f := fun i ↦ ⟪ocAugCostate z i, ocAugState dz i⟫_ℝ),
      Fin.sum_univ_castSucc]
  linarith

/-- Gradient identity `∇ (fun z' ↦ ocLagrangian ℓ φ f ξ z' θ) z = ocLagrangianGradZ ℓ φ f ξ z θ`. -/
theorem gradient_ocLagrangian_eq {z : OcAugmented X U N} {θ : Θ}
    (hℓ : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ ℓ k p.1 p.2 θ)
      (ocAugState z k.castSucc, ocAugControl z k))
    (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ)
      (ocAugState z k.castSucc, ocAugControl z k))
    (hφ : DifferentiableAt ℝ (fun x ↦ φ x θ) (ocAugState z (Fin.last N))) :
    ∇ (fun z' ↦ ocLagrangian ℓ φ f ξ z' θ) z = ocLagrangianGradZ ℓ φ f ξ z θ :=
  (hasGradientAt_ocLagrangian hℓ hf hφ).gradient

/-- KKT / discrete-time Pontryagin optimality conditions at a local solution `τStar`. -/
theorem optimality_conditions_of_isLocalParameterizedOcSolution {θ : Θ} {τStar : OcTraj X U N}
    (hsol : IsLocalParameterizedOcSolution ℓ φ f ξ θ τStar)
    (hℓ : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ ℓ k p.1 p.2 θ)
      (ocTrajState τStar k.castSucc, ocTrajControl τStar k))
    (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ)
      (ocTrajState τStar k.castSucc, ocTrajControl τStar k))
    (hφ : DifferentiableAt ℝ (fun x ↦ φ x θ) (ocTrajState τStar (Fin.last N))) :
    (∃! lamStar : OcCostate X N,
      ∇ (fun z ↦ ocLagrangian ℓ φ f ξ z θ) (mkOcAugmented τStar lamStar) = 0) ∧
      ∇ (fun z ↦ ocLagrangian ℓ φ f ξ z θ)
        (mkOcAugmented τStar (optimalCostate ℓ φ f θ τStar)) = 0 := by
  set lamStar := optimalCostate ℓ φ f θ τStar
  set zStar := mkOcAugmented τStar lamStar
  set u₀ := ocTrajControl τStar
  set gZ := ocLagrangianGradZ ℓ φ f ξ zStar θ
  obtain ⟨Dx, hRoll⟩ := differentiableAt_ocRolloutTraj hsol.1 hf
  have hr : ocRolloutTraj f ξ θ u₀ = τStar :=
    ((isFeasibleOcTraj_iff_eq_ocRolloutTraj f ξ θ τStar).mp hsol.1).symm
  have htend : Tendsto (ocRolloutTraj f ξ θ) (𝓝 u₀) (𝓝[{τ | IsFeasibleOcTraj f ξ θ τ}] τStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr ▸ hRoll.continuousAt.tendsto,
      Eventually.of_forall (isFeasibleOcTraj_ocRolloutTraj f ξ θ)⟩
  have hmin_u : IsLocalMin (fun u ↦ ocCost ℓ φ θ (ocRolloutTraj f ξ θ u)) u₀ :=
    (htend.eventually hsol.2).mono fun _ hu ↦ by dsimp only; rwa [hr]
  let liftAug : OcTraj X U N → OcAugmented X U N := fun τ ↦ mkOcAugmented τ lamStar
  have hliftAug := (WithLp.prodContinuousLinearEquiv 2 ℝ (OcTraj X U N) (OcCostate X N)
    ).symm.hasFDerivAt.comp (ocRolloutTraj f ξ θ u₀)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const lamStar _))
  have hLagGrad := hasGradientAt_ocLagrangian (ξ := ξ) (z := zStar) hℓ hf hφ
  have hLagFD : HasFDerivAt (fun z' ↦ ocLagrangian ℓ φ f ξ z' θ)
      (InnerProductSpace.toDual ℝ (OcAugmented X U N) gZ)
      (liftAug (ocRolloutTraj f ξ θ u₀)) := by
    have hpt : liftAug (ocRolloutTraj f ξ θ u₀) = zStar := by simp [liftAug, hr, zStar]
    rw [hpt]; exact hasGradientAt_iff_hasFDerivAt.mp hLagGrad
  have heq_cost : (fun u ↦ ocCost ℓ φ θ (ocRolloutTraj f ξ θ u)) =
      (fun z' ↦ ocLagrangian ℓ φ f ξ z' θ) ∘ liftAug ∘ ocRolloutTraj f ξ θ :=
    funext fun u ↦ (ocLagrangian_of_isFeasibleOcTraj
      (isFeasibleOcTraj_ocRolloutTraj f ξ θ u) lamStar).symm
  have hzero_fd := hmin_u.hasFDerivAt_eq_zero (heq_cost ▸ hLagFD.comp u₀ (hliftAug.comp u₀ hRoll))
  have hgX_zero : ∀ j : Fin (N + 1), ocAugState gZ j = 0 :=
    Fin.lastCases (by simp [gZ, zStar, lamStar]) (fun k ↦ by simp [gZ, zStar, lamStar])
  have hgU_zero : ocAugControl gZ = 0 := by
    set gU := ocAugControl gZ
    have hval := DFunLike.congr_fun hzero_fd gU
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply] at hval
    rw [ocAugmented_inner_eq] at hval
    have hsX : (∑ k : Fin (N + 1), ⟪ocAugState gZ k, (Dx gU) k⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hgX_zero k, inner_zero_left]
    have hsL : (∑ k : Fin (N + 1), ⟪ocAugCostate gZ k, (0 : OcCostate X N) k⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    change (∑ k : Fin (N + 1), ⟪ocAugState gZ k, (Dx gU) k⟫_ℝ) +
      (∑ k : Fin N, ⟪gU k, gU k⟫_ℝ) +
      (∑ k : Fin (N + 1), ⟪ocAugCostate gZ k, (0 : OcCostate X N) k⟫_ℝ) = 0 at hval
    rwa [hsX, zero_add, hsL, add_zero, ← PiLp.inner_apply, inner_self_eq_zero] at hval
  have hgLam_zero : ∀ j : Fin (N + 1), ocAugCostate gZ j = 0 :=
    Fin.cases (by simp [gZ, zStar, hsol.1.1]) (fun k ↦ by simp [gZ, zStar, hsol.1.2 k])
  have hgrad_zero : ∇ (fun z ↦ ocLagrangian ℓ φ f ξ z θ) zStar = 0 :=
    hLagGrad.gradient.trans <| ocAugmented_ext (by ext j; exact hgX_zero j) hgU_zero
      (by ext j; exact hgLam_zero j)
  refine ⟨⟨lamStar, hgrad_zero, fun lam hlam ↦ ?_⟩, hgrad_zero⟩
  dsimp only at hlam
  rw [gradient_ocLagrangian_eq (ξ := ξ) (z := mkOcAugmented τStar lam) hℓ hf hφ] at hlam
  have hrev : ∀ r : Fin (N + 1), lam r.rev = lamStar r.rev := Fin.induction
    (by
      have hN : ocAugState (ocLagrangianGradZ ℓ φ f ξ (mkOcAugmented τStar lam) θ)
          (Fin.last N) = 0 := by rw [hlam]; rfl
      simp only [ocAugState_ocLagrangianGradZ_last, ocAugState_mkOcAugmented,
        ocAugCostate_mkOcAugmented, sub_eq_zero] at hN
      rw [Fin.rev_zero, ← hN, optimalCostate_last])
    (fun j ih ↦ by
      have hj : ocAugState (ocLagrangianGradZ ℓ φ f ξ (mkOcAugmented τStar lam) θ)
          j.rev.castSucc = 0 := by rw [hlam]; rfl
      simp only [ocAugState_ocLagrangianGradZ_castSucc, ocAugState_mkOcAugmented,
        ocAugControl_mkOcAugmented, ocAugCostate_mkOcAugmented, sub_eq_zero] at hj
      rw [Fin.rev_succ j, ← hj, ← Fin.rev_castSucc j, ih, Fin.rev_castSucc j,
        optimalCostate_castSucc])
  ext i; simpa only [Fin.rev_rev] using hrev i.rev

/-- KKT / discrete-time Pontryagin optimality conditions at a global solution `τStar`. -/
theorem optimality_conditions_parameterized_oc {θ : Θ} {τStar : OcTraj X U N}
    (hsol : IsParameterizedOcSolution ℓ φ f ξ θ τStar)
    (hℓ : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ ℓ k p.1 p.2 θ)
      (ocTrajState τStar k.castSucc, ocTrajControl τStar k))
    (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun p : X × U ↦ f k p.1 p.2 θ)
      (ocTrajState τStar k.castSucc, ocTrajControl τStar k))
    (hφ : DifferentiableAt ℝ (fun x ↦ φ x θ) (ocTrajState τStar (Fin.last N))) :
    (∃! lamStar : OcCostate X N,
      ∇ (fun z ↦ ocLagrangian ℓ φ f ξ z θ) (mkOcAugmented τStar lamStar) = 0) ∧
      ∇ (fun z ↦ ocLagrangian ℓ φ f ξ z θ)
        (mkOcAugmented τStar (optimalCostate ℓ φ f θ τStar)) = 0 :=
  optimality_conditions_of_isLocalParameterizedOcSolution
    hsol.isLocalParameterizedOcSolution hℓ hf hφ
end OptimalityTheorems
end OptimalityConditions

end Papers.arxiv_2308_08426
