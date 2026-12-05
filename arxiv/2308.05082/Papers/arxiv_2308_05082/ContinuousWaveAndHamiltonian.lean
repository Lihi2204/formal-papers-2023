module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2308_05082.ContinuousAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Continuous Linear Motions, Nonlinear Wave PDE, and Degenerate Hamiltonian Lagrangians

This module formalizes the three classical continuous variational examples from Section 2.1
(`VariationalPrinciples.tex`):

1. `ex:LinearMotions`: autonomous velocity-only Lagrangians `L(u, u_t) = θ(u_t)` yield
   `D²θ(u_t)(u_{tt}) = 0`, solved by affine motions and enforcing `u_{tt} = 0` when `D²θ` is
   nowhere degenerate.
2. `ex:WaveEQ` (`eq:WaveL`, `eq:WaveEQ`): `L(u, u_t, u_x) = (1/2)(u_t^2 - u_x^2) - V(u)` yields
   the nonlinear wave PDE `u_{tt} - u_{xx} + V'(u) = 0`.
3. `ex:DegenerateL` (`eq:DegenerateL`, `eq:HamEQ`): the degenerate first-order Lagrangian
   `L(u, u_t) = (1/2) ⟨J⁻¹ u, u_t⟩ - H(u)` has identically vanishing velocity Hessian and
   recovers Hamilton's equations `J u_t = ∇H(u)`.

## Main declarations

* `Papers.arxiv_2308_05082.linearMotionLagrangian`,
  `Papers.arxiv_2308_05082.isActionStationary_linearMotionLagrangian_iff`,
  `Papers.arxiv_2308_05082.linearMotions_of_nondegenerate_hessian`,
  `Papers.arxiv_2308_05082.linearMotions_affine_stationary`: 1D velocity-only variational
  characterization (`ex:LinearMotions`).
* `Papers.arxiv_2308_05082.waveBoxLagrangian`,
  `Papers.arxiv_2308_05082.boxEulerLagrange_waveBoxLagrangian`,
  `Papers.arxiv_2308_05082.isBoxActionStationary_waveBoxLagrangian_iff`: 2D nonlinear wave PDE
  equivalence (`eq:WaveL`, `eq:WaveEQ`).
* `Papers.arxiv_2308_05082.stdComplexMatrix`,
  `Papers.arxiv_2308_05082.degenerateHamLagrangian`,
  `Papers.arxiv_2308_05082.degenerateHamLagrangian_velocity_hessian_zero`,
  `Papers.arxiv_2308_05082.isActionStationary_degenerateHamLagrangian_iff`: degenerate
  first-order Lagrangian and Hamilton's equations (`eq:DegenerateL`, `eq:HamEQ`).

## Source correspondence

* `VariationalPrinciples.tex`: `ex:LinearMotions` (lines 48–64), `ex:WaveEQ` (`eq:WaveL`,
  `eq:WaveEQ`, lines 66–80), and `ex:DegenerateL` (`eq:DegenerateL`, `eq:HamEQ`, lines 82–97).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology Interval ContDiff InnerProductSpace

namespace Papers.arxiv_2308_05082

/-! ### 1. 1D Variational Calculus & Example `ex:LinearMotions` -/

section LinearMotions

/-- Autonomous velocity-only Lagrangian `L(t, (u, u_t)) = θ(u_t)`. -/
def linearMotionLagrangian {E : Type*} (θ : E → ℝ) : ℝ → E × E → ℝ :=
  fun _ p ↦ θ p.2

theorem linearMotionLagrangian_def {E : Type*} (θ : E → ℝ) (t : ℝ) (p : E × E) :
    linearMotionLagrangian θ t p = θ p.2 := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Euler--Lagrange characterization of velocity-only Lagrangians:**
For `C^2` `θ : E → ℝ` and a `C^2` curve `q : ℝ → E` on `[a, b]`, `q` is a stationary point of
`TauCeti.lagrangianAction (linearMotionLagrangian θ)` if and only if
`D²θ(q'(t))(q''(t)) = 0` for all `t ∈ uIoo a b`. -/
theorem isActionStationary_linearMotionLagrangian_iff {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    {q : ℝ → E} {a b : ℝ} (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 q t) :
    TauCeti.IsActionStationary 2 (linearMotionLagrangian θ) q a b ↔
      ∀ t ∈ uIoo a b, fderiv ℝ (fderiv ℝ θ) (deriv q t) (deriv (deriv q) t) = 0 := by
  have hL : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (Function.uncurry (linearMotionLagrangian θ)) (t, (q t, deriv q t)) :=
    fun t _ ↦ (hθ.comp contDiff_snd.snd).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hq hL]
  refine forall₂_congr fun t ht ↦ ?_
  have hqt := hq t (uIoo_subset_uIcc_self ht)
  have hq'd : DifferentiableAt ℝ (deriv q) t :=
    (hqt.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hq' : HasDerivAt (deriv q) (deriv (deriv q) t) t := hq'd.hasDerivAt
  have hθd : DifferentiableAt ℝ (fderiv ℝ θ) (deriv q t) :=
    (hθ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (deriv q t)
  have hchain : HasDerivAt (fun s ↦ fderiv ℝ θ (deriv q s))
      (fderiv ℝ (fderiv ℝ θ) (deriv q t) (deriv (deriv q) t)) t :=
    hθd.hasFDerivAt.comp_hasDerivAt t hq'
  have heq_f : ∀ s : ℝ, fderiv ℝ (fun u ↦ linearMotionLagrangian θ s (q s, u)) (deriv q s) =
      fderiv ℝ θ (deriv q s) := fun s ↦ rfl
  have hf_zero : fderiv ℝ (fun y ↦ linearMotionLagrangian θ t (y, deriv q t)) (q t) = 0 :=
    (hasFDerivAt_const (θ (deriv q t)) (q t)).fderiv
  simp_rw [heq_f, hf_zero]
  exact ⟨fun hd ↦ by simpa using (hd.unique hchain).symm, fun h0 ↦ h0 ▸ hchain⟩

/-- When `D²θ` is nowhere degenerate (injective everywhere on `E`), `q` is stationary for
`linearMotionLagrangian θ` on `[a, b]` if and only if `q''(t) = 0` on `uIoo a b`. -/
theorem linearMotions_of_nondegenerate_hessian {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (hnondeg : ∀ v : E, Function.Injective (fderiv ℝ (fderiv ℝ θ) v))
    {q : ℝ → E} {a b : ℝ} (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 q t) :
    TauCeti.IsActionStationary 2 (linearMotionLagrangian θ) q a b ↔
      ∀ t ∈ uIoo a b, deriv (deriv q) t = 0 := by
  rw [isActionStationary_linearMotionLagrangian_iff hθ hq]
  refine forall₂_congr fun t _ ↦ ?_
  exact ⟨fun h ↦ hnondeg (deriv q t) (by simpa using h), fun h ↦ by simp [h]⟩

/-- Affine linear motions `q(t) = q₀ + t • v₀` are stationary for `linearMotionLagrangian θ` for
every `C^2` function `θ : E → ℝ` (illustrating non-uniqueness of Lagrangians). -/
theorem linearMotions_affine_stationary {θ : E → ℝ} (hθ : ContDiff ℝ 2 θ)
    (q₀ v₀ : E) (a b : ℝ) :
    TauCeti.IsActionStationary 2 (linearMotionLagrangian θ) (fun t : ℝ ↦ q₀ + t • v₀) a b := by
  have hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (fun t : ℝ ↦ q₀ + t • v₀) t := fun t _ ↦
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  rw [isActionStationary_linearMotionLagrangian_iff hθ hq]
  intro t _
  have hder : (deriv (fun s : ℝ ↦ q₀ + s • v₀)) = fun _ ↦ v₀ := by
    ext s
    exact ((((hasDerivAt_id s).smul_const v₀).const_add q₀).congr_deriv (by simp)).deriv
  rw [hder, deriv_const, map_zero]

end LinearMotions

/-! ### 2. Wave Equation (`ex:WaveEQ`, `eq:WaveL`, `eq:WaveEQ`) -/

section WaveEquationExample

/-- Two-dimensional spacetime wave Lagrangian density
`L(u, u_t, u_x) = (1/2) (u_t^2 - u_x^2) - V(u)`. -/
noncomputable def waveBoxLagrangian (V : ℝ → ℝ) :
    (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → ℝ :=
  fun _ u g ↦ (1 / 2 : ℝ) * (g 0 ^ 2 - g 1 ^ 2) - V u

theorem waveBoxLagrangian_def (V : ℝ → ℝ) (x : Fin 2 → ℝ) (u : ℝ) (g : Fin 2 → ℝ) :
    waveBoxLagrangian V x u g = (1 / 2 : ℝ) * (g 0 ^ 2 - g 1 ^ 2) - V u := rfl

private lemma fderiv_waveBoxLagrangian_snd (V : ℝ → ℝ) (x : Fin 2 → ℝ) (u : ℝ) (g : Fin 2 → ℝ) :
    fderiv ℝ (fun w : Fin 2 → ℝ ↦ waveBoxLagrangian V x u w) g =
      g 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        g 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
  have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0) (ContinuousLinearMap.proj 0) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1) (ContinuousLinearMap.proj 1) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hd0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * w 0 ^ 2)
      (g 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) g :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) g
      (((hasDerivAt_pow 2 (g 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)) h0
  have hd1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * w 1 ^ 2)
      (g 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) g :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) g
      (((hasDerivAt_pow 2 (g 1)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)) h1
  have hfn : (fun w : Fin 2 → ℝ ↦ waveBoxLagrangian V x u w) =
      fun w ↦ (1 / 2 : ℝ) * w 0 ^ 2 - (1 / 2 : ℝ) * w 1 ^ 2 - V u := by
    ext w; rw [waveBoxLagrangian_def]; ring
  rw [hfn]
  exact (((hd0.sub hd1).sub (hasFDerivAt_const (V u) g)).congr_fderiv (by simp)).fderiv

private lemma boxMomentum_wave_zero (V : ℝ → ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    boxMomentum (waveBoxLagrangian V) u 0 x 1 = partialDerivCoord u 0 x := by
  rw [boxMomentum_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    fderiv_waveBoxLagrangian_snd]
  simp [gradCoord_def]

private lemma boxMomentum_wave_one (V : ℝ → ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    boxMomentum (waveBoxLagrangian V) u 1 x 1 = -partialDerivCoord u 1 x := by
  rw [boxMomentum_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    fderiv_waveBoxLagrangian_snd]
  simp [gradCoord_def]

/-- Exact Euler--Lagrange operator for the 2D nonlinear wave Lagrangian:
`EL(L)(u)(x) 1 = -(u_{tt}(x) - u_{xx}(x) + V'(u(x)))`. -/
theorem boxEulerLagrange_waveBoxLagrangian {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {u : (Fin 2 → ℝ) → ℝ} (x : Fin 2 → ℝ) (hu : ContDiffAt ℝ 2 u x) :
    boxEulerLagrange (waveBoxLagrangian V) u x 1 =
      -(fderiv ℝ (partialDerivCoord u 0) x (Pi.single 0 1) -
        fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1) + deriv V (u x)) := by
  have hforce : boxForce (waveBoxLagrangian V) u x 1 = -deriv V (u x) := by
    rw [boxForce_def]
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (gradCoord u x 0 ^ 2 - gradCoord u x 1 ^ 2) -
        V y) (-deriv V (u x)) (u x) := by
      have hVd := ((hV.differentiable one_ne_zero) (u x)).hasDerivAt
      simpa using (hasDerivAt_const (u x) _).fun_sub hVd
    change fderiv ℝ (fun y : ℝ ↦ (1 / 2 : ℝ) * (gradCoord u x 0 ^ 2 - gradCoord u x 1 ^ 2) -
        V y) (u x) 1 = _
    rw [hd.hasFDerivAt.fderiv]
    simp
  have hm0_fn : (fun y ↦ boxMomentum (waveBoxLagrangian V) u 0 y) =
      fun y ↦ partialDerivCoord u 0 y • (ContinuousLinearMap.id ℝ ℝ) := by
    funext y
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v • (1 : ℝ) := by simp
    rw [hv, map_smul, map_smul, boxMomentum_wave_zero]
    simp
  have hm1_fn : (fun y ↦ boxMomentum (waveBoxLagrangian V) u 1 y) =
      fun y ↦ (-partialDerivCoord u 1 y) • (ContinuousLinearMap.id ℝ ℝ) := by
    funext y
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v • (1 : ℝ) := by simp
    rw [hv, map_smul, map_smul, boxMomentum_wave_one]
    simp
  have hpd0 : DifferentiableAt ℝ (partialDerivCoord u 0) x :=
    ((hu.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hpd1 : DifferentiableAt ℝ (partialDerivCoord u 1) x :=
    ((hu.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hdf0 : fderiv ℝ (boxMomentum (waveBoxLagrangian V) u 0) x (Pi.single 0 1) 1 =
      fderiv ℝ (partialDerivCoord u 0) x (Pi.single 0 1) := by
    change fderiv ℝ (fun y ↦ boxMomentum (waveBoxLagrangian V) u 0 y) x (Pi.single 0 1) 1 = _
    rw [hm0_fn]
    have hd : HasFDerivAt (fun y ↦ partialDerivCoord u 0 y • ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.smulRight (fderiv ℝ (partialDerivCoord u 0) x)
          (ContinuousLinearMap.id ℝ ℝ)) x :=
      hpd0.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [hd.fderiv]
    simp
  have hdf1 : fderiv ℝ (boxMomentum (waveBoxLagrangian V) u 1) x (Pi.single 1 1) 1 =
      -fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1) := by
    change fderiv ℝ (fun y ↦ boxMomentum (waveBoxLagrangian V) u 1 y) x (Pi.single 1 1) 1 = _
    rw [hm1_fn]
    have hd : HasFDerivAt (fun y ↦ (-partialDerivCoord u 1 y) • ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.smulRight (-fderiv ℝ (partialDerivCoord u 1) x)
          (ContinuousLinearMap.id ℝ ℝ)) x :=
      hpd1.hasFDerivAt.neg.smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [hd.fderiv]
    simp
  rw [boxEulerLagrange_def, sub_apply, sum_apply, Fin.sum_univ_two, hforce, hdf0, hdf1]
  ring

/-- A `C^2` field `u` is a stationary point of the 2D wave action on `[a, b]` if and only if it
solves the nonlinear wave PDE `u_{tt} - u_{xx} + V'(u) = 0` on `openBox a b`. -/
theorem isBoxActionStationary_waveBoxLagrangian_iff {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V)
    {u : (Fin 2 → ℝ) → ℝ} {a b : Fin 2 → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) :
    IsBoxActionStationary (waveBoxLagrangian V) u a b ↔
      ∀ x ∈ openBox a b,
        fderiv ℝ (partialDerivCoord u 0) x (Pi.single 0 1) -
          fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1) + deriv V (u x) = 0 := by
  have hL : ContDiff ℝ 2
      (fun z : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) ↦ waveBoxLagrangian V z.1 z.2.1 z.2.2) := by
    have h0 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) ↦ z.2.2 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        contDiff_snd.snd
    have h1 : ContDiff ℝ 2 (fun z : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) ↦ z.2.2 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        contDiff_snd.snd
    exact (contDiff_const.mul ((h0.pow 2).sub (h1.pow 2))).sub (hV.comp contDiff_snd.fst)
  rw [isBoxActionStationary_iff_boxEulerLagrange hL hu]
  refine forall₂_congr fun x hx ↦ ?_
  have hEL := boxEulerLagrange_waveBoxLagrangian (hV.of_le one_le_two) x
    (hu x (openBox_subset_Icc a b hx))
  constructor
  · intro h0
    have h1 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) h0
    rw [hEL, zero_apply] at h1
    linarith
  · intro hpde
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v • (1 : ℝ) := by simp
    rw [hv, map_smul, hEL, hpde, neg_zero, smul_zero, zero_apply]

end WaveEquationExample

/-! ### 3. Degenerate Lagrangians and Hamilton's Equations (`ex:DegenerateL`, `eq:DegenerateL`,
`eq:HamEQ`) -/

section DegenerateLagrangianExample

/-- Standard `2m × 2m` symplectic complex-structure block matrix `J = [[0, -I_m], [I_m, 0]]`. -/
def stdComplexMatrix (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem stdComplexMatrix_def (m : ℕ) :
    stdComplexMatrix m = Matrix.fromBlocks 0 (-1) 1 0 := rfl

/-- The standard symplectic complex-structure matrix satisfies `J^2 = -I`. -/
theorem stdComplexMatrix_mul_self (m : ℕ) :
    stdComplexMatrix m * stdComplexMatrix m = -1 := by
  rw [stdComplexMatrix, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- The inverse of the standard symplectic complex-structure matrix `J` is `-J`. -/
theorem stdComplexMatrix_inv (m : ℕ) :
    (stdComplexMatrix m)⁻¹ = -stdComplexMatrix m := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.neg_mul, stdComplexMatrix_mul_self, neg_neg]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The degenerate first-order Hamiltonian Lagrangian
`L(u, u_t) = (1/2) ⟨J⁻¹ u, u_t⟩ - H(u) = -(1/2) ω₀(u, u_t) - H(u)`,
where `J = TauCeti.AlmostComplexStructure.product V` satisfies `J (q, p) = (-p, q)` and
`ω₀ = TauCeti.stdSymplecticForm`. -/
noncomputable def degenerateHamLagrangian (H : V × V → ℝ) : ℝ → (V × V) × (V × V) → ℝ :=
  fun _ p ↦ -(1 / 2 : ℝ) * TauCeti.stdSymplecticForm p.1 p.2 - H p.1

theorem degenerateHamLagrangian_def (H : V × V → ℝ) (t : ℝ) (p : (V × V) × (V × V)) :
    degenerateHamLagrangian H t p = -(1 / 2 : ℝ) * TauCeti.stdSymplecticForm p.1 p.2 - H p.1 :=
  rfl

/-- Explicit inner-product expression `(1/2) ⟨J⁻¹ u, u_t⟩ - H(u)` for `degenerateHamLagrangian`,
since `J⁻¹ (q, p) = (p, -q)`. -/
theorem degenerateHamLagrangian_eq_inner (H : V × V → ℝ) (t : ℝ) (u ut : V × V) :
    degenerateHamLagrangian H t (u, ut) =
      (1 / 2 : ℝ) * (⟪u.2, ut.1⟫_ℝ + ⟪-u.1, ut.2⟫_ℝ) - H u := by
  rw [degenerateHamLagrangian_def, TauCeti.stdSymplecticForm_apply, inner_neg_left, real_inner_comm]
  ring

private noncomputable def sympDualCLM : (V × V) →L[ℝ] StrongDual ℝ (V × V) :=
  ((ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip (ContinuousLinearMap.snd ℝ V V)).comp
      ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ V V)) -
    ((ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip (ContinuousLinearMap.fst ℝ V V)).comp
      ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ V V))

private lemma sympDualCLM_apply (w v : V × V) :
    sympDualCLM w v = TauCeti.stdSymplecticForm w v := by
  simp [sympDualCLM, TauCeti.stdSymplecticForm_apply]

/-- The degenerate Lagrangian `degenerateHamLagrangian H` has identically vanishing velocity
Hessian `∂²L / ∂u_t² = 0`. -/
theorem degenerateHamLagrangian_velocity_hessian_zero (H : V × V → ℝ) (t : ℝ) (u ut : V × V) :
    fderiv ℝ (fun w : V × V ↦ fderiv ℝ (fun v : V × V ↦ degenerateHamLagrangian H t (u, v)) w) ut =
      0 := by
  have hconst : ∀ w : V × V,
      fderiv ℝ (fun v : V × V ↦ degenerateHamLagrangian H t (u, v)) w =
        -(1 / 2 : ℝ) • sympDualCLM u := by
    intro w
    have hfn : (fun v : V × V ↦ degenerateHamLagrangian H t (u, v)) =
        fun v ↦ -(1 / 2 : ℝ) * sympDualCLM u v - H u := by
      ext v; rw [degenerateHamLagrangian_def, sympDualCLM_apply]
    rw [hfn]
    have hd : HasFDerivAt (fun v : V × V ↦ -(1 / 2 : ℝ) * sympDualCLM u v - H u)
        (-(1 / 2 : ℝ) • sympDualCLM u) w := by
      have h1 : HasFDerivAt (fun v : V × V ↦ -(1 / 2 : ℝ) * sympDualCLM u v)
          (-(1 / 2 : ℝ) • sympDualCLM u) w :=
        (sympDualCLM u).hasFDerivAt.const_smul (-(1 / 2 : ℝ))
      exact (h1.sub (hasFDerivAt_const (H u) w)).congr_fderiv (sub_zero _)
    exact hd.fderiv
  have hconst2 : (fun w : V × V ↦ fderiv ℝ (fun v : V × V ↦ degenerateHamLagrangian H t (u, v)) w) =
      fun _ ↦ -(1 / 2 : ℝ) • sympDualCLM u := funext hconst
  rw [hconst2]
  exact congrFun (fderiv_const (𝕜 := ℝ) (E := V × V) (-(1 / 2 : ℝ) • sympDualCLM u)) ut

/-- **Variational characterization of Hamilton's equations:**
A `C^2` curve `q : ℝ → V × V` is a stationary point of `TauCeti.lagrangianAction
(degenerateHamLagrangian H)` on `[a, b]` if and only if it solves Hamilton's first-order equations
`J u_t = ∇H(u)` (expressed dually as `⟪(J q'(t)).1, v.1⟫ + ⟪(J q'(t)).2, v.2⟫ = DH(q(t))(v)`)
for all `t ∈ uIoo a b`. -/
theorem isActionStationary_degenerateHamLagrangian_iff {H : V × V → ℝ} (hH : ContDiff ℝ 2 H)
    {q : ℝ → V × V} {a b : ℝ} (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 q t) :
    TauCeti.IsActionStationary 2 (degenerateHamLagrangian H) q a b ↔
      ∀ t ∈ uIoo a b, ∀ v : V × V,
        ⟪(TauCeti.AlmostComplexStructure.product V (deriv q t)).1, v.1⟫_ℝ +
          ⟪(TauCeti.AlmostComplexStructure.product V (deriv q t)).2, v.2⟫_ℝ =
          fderiv ℝ H (q t) v := by
  have hsymp_cont : ContDiff ℝ 2
      (fun p : (V × V) × (V × V) ↦ TauCeti.stdSymplecticForm p.1 p.2) := by
    have hfun : (fun p : (V × V) × (V × V) ↦ TauCeti.stdSymplecticForm p.1 p.2) =
        fun p ↦ ⟪p.1.1, p.2.2⟫_ℝ - ⟪p.1.2, p.2.1⟫_ℝ :=
      funext fun p ↦ TauCeti.stdSymplecticForm_apply p.1 p.2
    rw [hfun]
    exact (ContDiff.inner ℝ (contDiff_fst.comp contDiff_fst)
      (contDiff_snd.comp contDiff_snd)).sub
      (ContDiff.inner ℝ (contDiff_snd.comp contDiff_fst) (contDiff_fst.comp contDiff_snd))
  have hL : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (Function.uncurry (degenerateHamLagrangian H)) (t, (q t, deriv q t)) := by
    intro t _
    exact ((contDiff_const.mul (hsymp_cont.comp contDiff_snd)).sub
      (hH.comp contDiff_snd.fst)).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hq hL]
  have hmom_eq : ∀ s : ℝ, fderiv ℝ (fun u ↦ degenerateHamLagrangian H s (q s, u)) (deriv q s) =
      -(1 / 2 : ℝ) • sympDualCLM (q s) := by
    intro s
    have hfn : (fun u : V × V ↦ degenerateHamLagrangian H s (q s, u)) =
        fun u ↦ -(1 / 2 : ℝ) * sympDualCLM (q s) u - H (q s) := by
      ext u; rw [degenerateHamLagrangian_def, sympDualCLM_apply]
    rw [hfn]
    have hd : HasFDerivAt (fun u : V × V ↦ -(1 / 2 : ℝ) * sympDualCLM (q s) u - H (q s))
        (-(1 / 2 : ℝ) • sympDualCLM (q s)) (deriv q s) :=
      (((sympDualCLM (q s)).hasFDerivAt.const_smul (-(1 / 2 : ℝ))).sub
        (hasFDerivAt_const (H (q s)) (deriv q s))).congr_fderiv (sub_zero _)
    exact hd.fderiv
  have hforce_eq : ∀ t : ℝ, fderiv ℝ (fun y ↦ degenerateHamLagrangian H t (y, deriv q t)) (q t) =
      (1 / 2 : ℝ) • sympDualCLM (deriv q t) - fderiv ℝ H (q t) := by
    intro t
    let L1 : StrongDual ℝ (V × V) := (1 / 2 : ℝ) • sympDualCLM (deriv q t)
    have hL1_eq : ∀ y : V × V, -(1 / 2 : ℝ) * TauCeti.stdSymplecticForm y (deriv q t) = L1 y := by
      intro y
      simp only [L1, smul_apply, smul_eq_mul, sympDualCLM_apply,
        TauCeti.stdSymplecticForm_apply, real_inner_comm]
      ring
    have hfn : (fun y : V × V ↦ degenerateHamLagrangian H t (y, deriv q t)) =
        fun y ↦ L1 y - H y := by
      ext y
      rw [degenerateHamLagrangian_def, hL1_eq]
    rw [hfn]
    exact (L1.hasFDerivAt.sub ((hH.differentiable two_ne_zero (q t)).hasFDerivAt)).fderiv
  refine forall₂_congr fun t ht ↦ ?_
  have hqt := hq t (uIoo_subset_uIcc_self ht)
  have hq' : HasDerivAt q (deriv q t) t := (hqt.differentiableAt two_ne_zero).hasDerivAt
  have hdm : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) • sympDualCLM (q s))
      (-(1 / 2 : ℝ) • sympDualCLM (deriv q t)) t :=
    ((sympDualCLM (V := V)).hasFDerivAt.comp_hasDerivAt t hq').const_smul (-(1 / 2 : ℝ))
  simp_rw [hmom_eq, hforce_eq]
  have hsym_id : ∀ v : V × V, sympDualCLM (deriv q t) v =
      ⟪(TauCeti.AlmostComplexStructure.product V (deriv q t)).1, v.1⟫_ℝ +
        ⟪(TauCeti.AlmostComplexStructure.product V (deriv q t)).2, v.2⟫_ℝ := by
    intro v
    rw [sympDualCLM_apply, TauCeti.stdSymplecticForm_apply,
      TauCeti.AlmostComplexStructure.product_apply, inner_neg_left]
    ring
  constructor
  · intro hd v
    have heq := congrArg (fun L : StrongDual ℝ (V × V) ↦ L v) (hd.unique hdm)
    simp only [sub_apply, smul_apply, smul_eq_mul] at heq
    rw [← hsym_id v]
    linarith
  · intro hham
    refine hdm.congr_deriv ?_
    apply ContinuousLinearMap.ext; intro v
    have hv := hham v
    rw [← hsym_id v] at hv
    simp only [sub_apply, smul_apply, smul_eq_mul]
    linarith

end DegenerateLagrangianExample

end Papers.arxiv_2308_05082
