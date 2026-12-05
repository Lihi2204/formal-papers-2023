module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.ContinuousSchrodinger
public import Papers.arxiv_2308_05082.ContinuousWaveAndHamiltonian
public import Papers.arxiv_2308_05082.DiscreteSymmetricCriticality
public import Papers.arxiv_2308_05082.DiscreteWaveAndSEStencils
public import Papers.arxiv_2308_05082.SkeletonDiscreteAction

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Exact Discrete Lagrangian Instantiations and Quadrature Observations

This module formalizes Observations 1–3 of Appendix B (`Appendix.tex` `sec:ExactLd`,
lines 172–183):

1. **Unconditional 1D Free Kinetic Instantiation (Observation 1)**:
   `freeKineticBoxLagrangian`, `affineCellDirichletSolver`,
   `boxEulerLagrange_freeKineticBoxLagrangian`,
   `affineCellDirichletSolver_unique`, `exactCellLagrangian_freeKinetic_eq`, and
   `freeKinetic_boxAction_eq_exactDiscreteAction`.
2. **1D ODE Skeleton Collapse (Observation 2)**:
   `ode_cellBoundary_eq_pair` and `ode_meshSkeleton_eq_gridPoints` (`∂X_d = X_d` in 1D).
3. **2D Wave and Schrödinger Cell Quadratures (Observation 3)**:
   `waveAffineInterpolant`, `waveLeftCornerQuadrature_eq_discreteWaveLd`,
   `waveFreeBoxAction_affine_eq_discreteWaveLd`, `schrodingerBilinearInterpolant`,
   `schrodingerBilinearInterpolant_corners`, and `schrodingerMidpointQuadrature_eq_discreteSELd`.

## Main declarations

* `Papers.arxiv_2308_05082.freeKineticBoxLagrangian`,
  `Papers.arxiv_2308_05082.affineCellDirichletSolver`,
  `Papers.arxiv_2308_05082.affineCellDirichletSolver_unique`,
  `Papers.arxiv_2308_05082.exactCellLagrangian_freeKinetic_eq`,
  `Papers.arxiv_2308_05082.freeKinetic_boxAction_eq_exactDiscreteAction`: unconditional 1D free
  kinetic Dirichlet solver and exact discrete action equality (Observation 1).
* `Papers.arxiv_2308_05082.ode_cellBoundary_eq_pair`,
  `Papers.arxiv_2308_05082.ode_meshSkeleton_eq_gridPoints`: 1D skeleton characterization
  (Observation 2).
* `Papers.arxiv_2308_05082.waveAffineInterpolant`,
  `Papers.arxiv_2308_05082.waveLeftCornerQuadrature_eq_discreteWaveLd`,
  `Papers.arxiv_2308_05082.waveFreeBoxAction_affine_eq_discreteWaveLd`,
  `Papers.arxiv_2308_05082.schrodingerBilinearInterpolant`,
  `Papers.arxiv_2308_05082.schrodingerMidpointQuadrature_eq_discreteSELd`: 2D quadrature
  recovering `discreteWaveLd` and `discreteSELd` (Observation 3).

## Source correspondence

* `Appendix.tex`: `sec:ExactLd`, Observations 1–3 (lines 172–183).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace

namespace Papers.arxiv_2308_05082

/-! ### 1. Concrete 1D Free Kinetic Instantiation (Observation 1) -/

section FreeKineticDef

/-- 1D free kinetic Lagrangian `L(x, u, w) = (1 / 2) ‖w 0‖^2` on `Fin 1 → ℝ`. -/
noncomputable def freeKineticBoxLagrangian {E : Type*} [Norm E] :
    (Fin 1 → ℝ) → E → (Fin 1 → E) → ℝ := fun _ _ w ↦ (1 / 2 : ℝ) * ‖w 0‖ ^ 2
theorem freeKineticBoxLagrangian_def {E : Type*} [Norm E] (x : Fin 1 → ℝ) (u : E)
    (w : Fin 1 → E) : freeKineticBoxLagrangian x u w = (1 / 2 : ℝ) * ‖w 0‖ ^ 2 := rfl

private lemma hasFDerivAt_proj_div_sub {k : ℕ} (j : Fin k) (c h : ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (fun y : Fin k → ℝ ↦ (y j - c) / h)
      ((1 / h) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) x := by
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).hasFDerivAt (x := x)
  exact (((hp.sub (hasFDerivAt_const c x)).const_smul (1 / h)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp; ring)).congr_fderiv (by simp)

end FreeKineticDef

section FreeKineticInstantiation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine cell Dirichlet solver on `[t_l, t_{l + 1}] ⊆ Fin 1 → ℝ`. -/
noncomputable def affineCellDirichletSolver {x₀ Δx : Fin 1 → ℝ} (hΔx : 0 < Δx 0)
    (l : Fin 1 → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) (x : Fin 1 → ℝ) : E :=
  let h0 : ∀ r, 0 ≤ Δx r := fun r ↦ Fin.eq_zero r ▸ hΔx.le
  let u₀ := u_bd ⟨gridPoint x₀ Δx l, gridPoint_lower_mem_cellBoundary h0 l⟩
  let u₁ := u_bd ⟨gridPoint x₀ Δx (fun r ↦ l r + 1), gridPoint_upper_mem_cellBoundary h0 l⟩
  u₀ + ((x 0 - gridPoint x₀ Δx l 0) / Δx 0) • (u₁ - u₀)
theorem affineCellDirichletSolver_def {x₀ Δx : Fin 1 → ℝ} (hΔx : 0 < Δx 0)
    (l : Fin 1 → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) (x : Fin 1 → ℝ) :
    let h0 : ∀ r, 0 ≤ Δx r := fun r ↦ Fin.eq_zero r ▸ hΔx.le
    affineCellDirichletSolver hΔx l u_bd x =
      u_bd ⟨gridPoint x₀ Δx l, gridPoint_lower_mem_cellBoundary h0 l⟩ +
        ((x 0 - gridPoint x₀ Δx l 0) / Δx 0) •
          (u_bd ⟨gridPoint x₀ Δx (fun r ↦ l r + 1), gridPoint_upper_mem_cellBoundary h0 l⟩ -
            u_bd ⟨gridPoint x₀ Δx l, gridPoint_lower_mem_cellBoundary h0 l⟩) := rfl

private lemma hasFDerivAt_half_norm_sq (z₀ : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ z₀) z₀ := by
  rw [show (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = fun z ↦ (1 / 2 : ℝ) * ⟪z, z⟫_ℝ from
    funext fun z ↦ by rw [real_inner_self_eq_norm_sq]]
  refine (((hasFDerivAt_id z₀).inner ℝ (hasFDerivAt_id z₀)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; simp [real_inner_comm]; ring

/-- Euler--Lagrange characterization for `freeKineticBoxLagrangian`: at any `C^2` point `x`,
`boxEulerLagrange` equals `-innerSL ℝ (u''(x))`, vanishing iff `u''(x) = 0`. -/
theorem boxEulerLagrange_freeKineticBoxLagrangian {v : (Fin 1 → ℝ) → E} {x : Fin 1 → ℝ}
    (hv : ContDiffAt ℝ 2 v x) :
    boxEulerLagrange (freeKineticBoxLagrangian (E := E)) v x =
      -innerSL ℝ (fderiv ℝ (partialDerivCoord v 0) x (Pi.single 0 1)) ∧
      (boxEulerLagrange (freeKineticBoxLagrangian (E := E)) v x = 0 ↔
        fderiv ℝ (partialDerivCoord v 0) x (Pi.single 0 1) = 0) := by
  have hforce : boxForce (freeKineticBoxLagrangian (E := E)) v x = 0 := by
    rw [boxForce_def]; exact (hasFDerivAt_const _ (v x)).fderiv
  have hmom : ∀ y : Fin 1 → ℝ, boxMomentum (freeKineticBoxLagrangian (E := E)) v 0 y =
      innerSL ℝ (partialDerivCoord v 0 y) := fun y ↦ by
    rw [boxMomentum_def]
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ E) 0).hasFDerivAt
      (x := gradCoord v y)
    have hc := (hasFDerivAt_half_norm_sq (gradCoord v y 0)).comp (gradCoord v y) hp
    have hcf : fderiv ℝ (fun w : Fin 1 → E ↦ (1 / 2 : ℝ) * ‖w 0‖ ^ 2) (gradCoord v y) =
        (innerSL ℝ (gradCoord v y 0)).comp (ContinuousLinearMap.proj 0) := hc.fderiv
    change (fderiv ℝ (fun w : Fin 1 → E ↦ (1 / 2 : ℝ) * ‖w 0‖ ^ 2) (gradCoord v y)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 1 ↦ E) 0) = _
    rw [hcf]; apply ContinuousLinearMap.ext; intro e; simp [gradCoord_def]
  have hpd : DifferentiableAt ℝ (partialDerivCoord v 0) x :=
    ((hv.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hcomp : fderiv ℝ (fun y ↦ innerSL ℝ (partialDerivCoord v 0 y)) x =
      (innerSL ℝ).comp (fderiv ℝ (partialDerivCoord v 0) x) :=
    ((innerSL ℝ).hasFDerivAt.comp x hpd.hasFDerivAt).fderiv
  have hdf : fderiv ℝ (boxMomentum (freeKineticBoxLagrangian (E := E)) v 0) x (Pi.single 0 1) =
      innerSL ℝ (fderiv ℝ (partialDerivCoord v 0) x (Pi.single 0 1)) := by
    rw [funext hmom, hcomp]; rfl
  have hEL : boxEulerLagrange (freeKineticBoxLagrangian (E := E)) v x =
      -innerSL ℝ (fderiv ℝ (partialDerivCoord v 0) x (Pi.single 0 1)) := by
    rw [boxEulerLagrange_def, hforce, Fin.sum_univ_one, hdf, zero_sub]
  refine ⟨hEL, ?_⟩; rw [hEL, neg_eq_zero]
  set a := fderiv ℝ (partialDerivCoord v 0) x (Pi.single 0 1)
  exact ⟨fun h0 ↦ by simpa [inner_self_eq_zero] using congrArg (fun L : StrongDual ℝ E ↦ L a) h0,
    fun ha ↦ by rw [ha, map_zero]⟩

private lemma eq_of_deriv_zero_on_Ioo {p q : ℝ} (hpq : p < q) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Set.Icc p q)) (hd : ∀ τ ∈ Set.Ioo p q, HasDerivAt ψ 0 τ) :
    ψ q = ψ p := by
  obtain ⟨_, _, hsl⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ 0) hpq hc hd
  linarith [(div_eq_zero_iff.mp hsl.symm).resolve_right (sub_ne_zero.mpr hpq.ne')]

private lemma eq_zero_on_Icc_of_second_deriv_zero {a b : ℝ} (hab : a < b) {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (h0a : φ a = 0) (h0b : φ b = 0)
    (hd1 : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (φ' t) t)
    (hd2 : ∀ t ∈ Set.Ioo a b, HasDerivAt φ' 0 t) : ∀ t ∈ Set.Icc a b, φ t = 0 := by
  obtain ⟨t₀, ht₀, hφ'0⟩ := exists_hasDerivAt_eq_zero hab hcont (h0a.trans h0b.symm) hd1
  have hφ'_all : ∀ s ∈ Set.Ioo a b, φ' s = 0 := fun s hs ↦ by
    rcases lt_trichotomy s t₀ with hlt | rfl | hgt
    · have hsub : Set.Icc s t₀ ⊆ Set.Ioo a b := fun τ hτ ↦
        ⟨lt_of_lt_of_le hs.1 hτ.1, lt_of_le_of_lt hτ.2 ht₀.2⟩
      exact (eq_of_deriv_zero_on_Ioo hlt
        (fun τ hτ ↦ (hd2 τ (hsub hτ)).continuousAt.continuousWithinAt)
        fun τ hτ ↦ hd2 τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).symm.trans hφ'0
    · exact hφ'0
    · have hsub : Set.Icc t₀ s ⊆ Set.Ioo a b := fun τ hτ ↦
        ⟨lt_of_lt_of_le ht₀.1 hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩
      exact (eq_of_deriv_zero_on_Ioo hgt
        (fun τ hτ ↦ (hd2 τ (hsub hτ)).continuousAt.continuousWithinAt)
        fun τ hτ ↦ hd2 τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).trans hφ'0
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | halt
  · exact h0a
  · exact (eq_of_deriv_zero_on_Ioo halt (hcont.mono (Set.Icc_subset_Icc_right ht.2)) fun τ hτ ↦ by
      have h := hd1 τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩
      rwa [hφ'_all τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩] at h).trans h0a

/-- **Uniqueness of `C^2` cell Dirichlet solutions for `freeKineticBoxLagrangian`.** -/
theorem affineCellDirichletSolver_unique {x₀ Δx : Fin 1 → ℝ} (hΔx : 0 < Δx 0)
    (l : Fin 1 → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) (v : (Fin 1 → ℝ) → E)
    (hv : ∀ x ∈ cellBox x₀ Δx l, ContDiffAt ℝ 2 v x)
    (hEL : ∀ x ∈ openBox (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)),
      boxEulerLagrange (freeKineticBoxLagrangian (E := E)) v x = 0)
    (hbd : ∀ x : cellBoundary x₀ Δx l, v x.1 = u_bd x) :
    Set.EqOn (affineCellDirichletSolver hΔx l u_bd) v (cellBox x₀ Δx l) := by
  let h0 : ∀ r, 0 ≤ Δx r := fun r ↦ Fin.eq_zero r ▸ hΔx.le
  let a := gridPoint x₀ Δx l 0; let b := gridPoint x₀ Δx (fun r ↦ l r + 1) 0
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  let ι : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hι1 : ι 1 = Pi.single 0 1 := by ext r; rw [Fin.eq_zero r]; simp [ι]
  have hmem_box : ∀ t ∈ Set.Icc a b, ι t ∈ cellBox x₀ Δx l := fun t ht ↦
    ⟨fun r ↦ Fin.eq_zero r ▸ ht.1, fun r ↦ Fin.eq_zero r ▸ ht.2⟩
  have hmem_open : ∀ t ∈ Set.Ioo a b,
      ι t ∈ openBox (gridPoint x₀ Δx l) (gridPoint x₀ Δx (fun r ↦ l r + 1)) := fun t ht ↦ by
    rw [openBox_def]; exact fun r _ ↦ Fin.eq_zero r ▸ ht
  let u₀ := u_bd ⟨gridPoint x₀ Δx l, gridPoint_lower_mem_cellBoundary h0 l⟩
  let u₁ := u_bd ⟨gridPoint x₀ Δx (fun r ↦ l r + 1), gridPoint_upper_mem_cellBoundary h0 l⟩
  let vel : E := (1 / Δx 0) • (u₁ - u₀)
  let g : ℝ → E := fun t ↦ v (ι t) - affineCellDirichletSolver hΔx l u_bd (ι t)
  let g' : ℝ → E := fun t ↦ partialDerivCoord v 0 (ι t) - vel
  have hg_a : g a = 0 := by
    have hpt : ι a = gridPoint x₀ Δx l := by ext r; rw [Fin.eq_zero r]; rfl
    dsimp only [g]; rw [hpt, hbd ⟨_, gridPoint_lower_mem_cellBoundary h0 l⟩,
      affineCellDirichletSolver_def]; simp
  have hg_b : g b = 0 := by
    have hpt : ι b = gridPoint x₀ Δx (fun r ↦ l r + 1) := by ext r; rw [Fin.eq_zero r]; rfl
    have hdiff : (gridPoint x₀ Δx (fun r ↦ l r + 1) 0 - gridPoint x₀ Δx l 0) / Δx 0 = 1 := by
      simp only [gridPoint_apply]; push_cast
      rw [show x₀ 0 + ((l 0 : ℝ) + 1) * Δx 0 - (x₀ 0 + (l 0 : ℝ) * Δx 0) = Δx 0 by ring,
        div_self hΔx.ne']
    dsimp only [g]; rw [hpt, hbd ⟨_, gridPoint_upper_mem_cellBoundary h0 l⟩,
      affineCellDirichletSolver_def, hdiff, one_smul]; simp
  have hg_cont : ContinuousOn g (Set.Icc a b) := ContinuousOn.sub
    (fun t ht ↦ ((hv (ι t) (hmem_box t ht)).continuousAt.comp
      ι.continuous.continuousAt).continuousWithinAt)
    ((continuous_const.add (((continuous_id.sub continuous_const).div_const (Δx 0)).smul
      continuous_const)).continuousOn)
  have hg_d1 : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hv_t : HasDerivAt (fun s ↦ v (ι s)) (partialDerivCoord v 0 (ι t)) t := by
      simpa [Function.comp_def, partialDerivCoord_def, hι1] using
        ((hv (ι t) (hmem_box t ⟨ht.1.le, ht.2.le⟩)).differentiableAt
          two_ne_zero).hasFDerivAt.comp_hasDerivAt t ι.hasFDerivAt.hasDerivAt
    have hl : HasDerivAt (fun s : ℝ ↦ (s - a) / Δx 0) (1 / Δx 0) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const (Δx 0)
    exact hv_t.sub (by simpa [affineCellDirichletSolver_def, ι, a, u₀, u₁, vel] using
      (hl.smul_const (u₁ - u₀)).const_add u₀)
  have hg_d2 : ∀ t ∈ Set.Ioo a b, HasDerivAt g' 0 t := fun t ht ↦ by
    have hv2 := hv (ι t) (hmem_box t ⟨ht.1.le, ht.2.le⟩)
    have hpd_d : DifferentiableAt ℝ (partialDerivCoord v 0) (ι t) :=
      ((hv2.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero
    have h0_el := (boxEulerLagrange_freeKineticBoxLagrangian hv2).2.mp (hEL (ι t) (hmem_open t ht))
    have hpd_t : HasDerivAt (fun s ↦ partialDerivCoord v 0 (ι s)) 0 t := by
      simpa [Function.comp_def, hι1, h0_el] using
        hpd_d.hasFDerivAt.comp_hasDerivAt t ι.hasFDerivAt.hasDerivAt
    simpa [g'] using hpd_t.sub_const vel
  intro x hx; rw [show x = ι (x 0) by ext r; rw [Fin.eq_zero r]; rfl]
  exact (sub_eq_zero.mp <| inner_self_eq_zero.mp <|
    eq_zero_on_Icc_of_second_deriv_zero hab (hg_cont.inner continuousOn_const)
      (by simp [hg_a]) (by simp [hg_b])
      (fun t ht ↦ (hg_d1 t ht).inner ℝ (hasDerivAt_const t (g (x 0))))
      (fun t ht ↦ by simpa using (hg_d2 t ht).inner ℝ (hasDerivAt_const t (g (x 0))))
      (x 0) ⟨hx.1 0, hx.2 0⟩).symm

/-- Closed-form evaluation of `exactCellLagrangian` for `freeKineticBoxLagrangian`. -/
theorem exactCellLagrangian_freeKinetic_eq {x₀ Δx : Fin 1 → ℝ} (hΔx : 0 < Δx 0)
    (l : Fin 1 → ℕ) (u_bd : C(cellBoundary x₀ Δx l, E)) :
    let h0 : ∀ r, 0 ≤ Δx r := fun r ↦ Fin.eq_zero r ▸ hΔx.le
    let u₀ := u_bd ⟨gridPoint x₀ Δx l, gridPoint_lower_mem_cellBoundary h0 l⟩
    let u₁ := u_bd ⟨gridPoint x₀ Δx (fun r ↦ l r + 1), gridPoint_upper_mem_cellBoundary h0 l⟩
    exactCellLagrangian (freeKineticBoxLagrangian (E := E)) x₀ Δx
        (affineCellDirichletSolver hΔx) l u_bd =
      (Δx 0 / 2) * ‖(1 / Δx 0) • (u₁ - u₀)‖ ^ 2 := by
  intro h0 u₀ u₁; rw [exactCellLagrangian_def, boxAction_def]
  have hconst : ∀ x : Fin 1 → ℝ, freeKineticBoxLagrangian x (affineCellDirichletSolver hΔx l u_bd x)
        (gradCoord (affineCellDirichletSolver hΔx l u_bd) x) =
      (1 / 2 : ℝ) * ‖(1 / Δx 0) • (u₁ - u₀)‖ ^ 2 := fun x ↦ by
    rw [freeKineticBoxLagrangian_def]
    have hd := (((hasFDerivAt_proj_div_sub 0 (gridPoint x₀ Δx l 0) (Δx 0) x).smul_const
      (u₁ - u₀)).const_add u₀).fderiv
    have hg : gradCoord (affineCellDirichletSolver hΔx l u_bd) x 0 = (1 / Δx 0) • (u₁ - u₀) := by
      change fderiv ℝ (fun y : Fin 1 → ℝ ↦ u₀ + ((y 0 - gridPoint x₀ Δx l 0) / Δx 0) • (u₁ - u₀)) x
        (Pi.single 0 1) = _; rw [hd]; simp
    rw [hg]
  simp_rw [hconst, setIntegral_const]
  have hle : gridPoint x₀ Δx l ≤ gridPoint x₀ Δx (fun r ↦ l r + 1) := fun r ↦ by
    rw [Fin.eq_zero r]; simp only [gridPoint_apply]; push_cast; linarith
  rw [Measure.real, Real.volume_Icc_pi_toReal hle, Fin.prod_univ_one]
  simp only [gridPoint_apply, smul_eq_mul]; push_cast; ring

/-- **Observation 1 (1D free kinetic theory):** `S(u) = S_d^exact(u|_{∂X_d})`. -/
theorem freeKinetic_boxAction_eq_exactDiscreteAction {x₀ Δx : Fin 1 → ℝ} (hΔx : 0 < Δx 0)
    (N : Fin 1 → ℕ) {u : (Fin 1 → ℝ) → E}
    (hu : ∀ x ∈ Set.Icc x₀ (gridPoint x₀ Δx N), ContDiffAt ℝ 2 u x)
    (hEL : ∀ x ∈ openBox x₀ (gridPoint x₀ Δx N),
      boxEulerLagrange (freeKineticBoxLagrangian (E := E)) u x = 0) :
    let hu_skel : ContinuousOn u (meshSkeleton x₀ Δx N) :=
      ContinuousOn.mono (fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt)
        (meshSkeleton_subset_Icc (fun r ↦ Fin.eq_zero r ▸ hΔx.le) N)
    boxAction (freeKineticBoxLagrangian (E := E)) u x₀ (gridPoint x₀ Δx N) =
      skeletonDiscreteAction x₀ Δx N
        (exactCellLagrangian (freeKineticBoxLagrangian (E := E)) x₀ Δx
          (affineCellDirichletSolver hΔx))
        (restrictToMeshSkeleton x₀ Δx N u hu_skel) :=
  exactDiscreteAction_eq_boxAction_of_unique_dirichlet (fun r ↦ Fin.eq_zero r ▸ hΔx) N
    (continuous_const.mul (((continuous_apply 0).comp continuous_snd.snd).norm.pow 2))
    (fun l _ u_bd v hv_c hEL_c hbd_c ↦
      affineCellDirichletSolver_unique hΔx l u_bd v hv_c hEL_c hbd_c) hu hEL

end FreeKineticInstantiation

/-! ### 2. Observations 2 & 3 — 1D ODE Skeleton and Wave / Schrödinger Quadrature -/

section ConcludingObservations

private lemma fin2_cases_one {α : Type*} (a b : α) :
    (Fin.cases a (fun _ : Fin 1 ↦ b) : Fin 2 → α) 1 = b := rfl

/-- **Observation 2a (`Appendix.tex` line 178):** in 1D (`Fin 1 → ℝ`, `0 < Δx 0`), each cell
boundary `∂X^l` consists of `{gridPoint x₀ Δx l, gridPoint x₀ Δx (fun _ ↦ l 0 + 1)}`. -/
theorem ode_cellBoundary_eq_pair {x₀ Δx : Fin 1 → ℝ} (hΔx : 0 < Δx 0) (l : Fin 1 → ℕ) :
    cellBoundary x₀ Δx l = {gridPoint x₀ Δx l, gridPoint x₀ Δx (fun _ ↦ l 0 + 1)} ∧
      gridPoint x₀ Δx l ≠ gridPoint x₀ Δx (fun _ ↦ l 0 + 1) := by
  have hfun : (fun r : Fin 1 ↦ l r + 1) = (fun _ : Fin 1 ↦ l 0 + 1) := by ext r; rw [Fin.eq_zero r]
  have h0 : ∀ r, 0 ≤ Δx r := fun r ↦ Fin.eq_zero r ▸ hΔx.le
  refine ⟨?_, fun heq ↦ ?_⟩
  · ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hx; rw [cellBoundary_def, cellBox_def, openBox_def] at hx
      obtain ⟨⟨hx1, hx2⟩, hnot⟩ := hx
      by_contra hne; push Not at hne; apply hnot; intro r _; rw [Fin.eq_zero r]
      have hne1 : x 0 ≠ gridPoint x₀ Δx l 0 := fun h ↦ hne.1 (by ext s; rw [Fin.eq_zero s]; exact h)
      have hne2 : x 0 ≠ gridPoint x₀ Δx (fun s ↦ l s + 1) 0 := fun h ↦
        hne.2 (by rw [← hfun]; ext s; rw [Fin.eq_zero s]; exact h)
      exact ⟨lt_of_le_of_ne (hx1 0) hne1.symm, lt_of_le_of_ne (hx2 0) hne2⟩
    · rintro (rfl | rfl)
      · exact gridPoint_lower_mem_cellBoundary h0 l
      · rw [← hfun]; exact gridPoint_upper_mem_cellBoundary h0 l
  · have h := congrFun heq 0; simp only [gridPoint_apply] at h; push_cast at h; linarith

/-- **Observation 2b (`Appendix.tex` line 178): `∂X_d = X_d` in 1D.** -/
theorem ode_meshSkeleton_eq_gridPoints {x₀ Δx : Fin 1 → ℝ} (hΔx : 0 < Δx 0)
    {N : Fin 1 → ℕ} (hN : 0 < N 0) :
    meshSkeleton x₀ Δx N = {x | ∃ i ≤ N 0, x = gridPoint x₀ Δx (fun _ ↦ i)} := by
  ext x; rw [meshSkeleton_def]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
  · rintro ⟨l, hl, hxl⟩; have hl0 : l 0 < N 0 := mem_cellIndices_iff.mp hl 0
    rw [(ode_cellBoundary_eq_pair hΔx l).1] at hxl; rcases hxl with rfl | rfl
    · exact ⟨l 0, hl0.le, by ext r; rw [Fin.eq_zero r]; rfl⟩
    · exact ⟨l 0 + 1, Nat.succ_le_of_lt hl0, rfl⟩
  · rintro ⟨i, hi, rfl⟩; rcases lt_or_eq_of_le hi with hlt | rfl
    · refine ⟨fun _ ↦ i, mem_cellIndices_iff.mpr fun r ↦ Fin.eq_zero r ▸ hlt, ?_⟩
      rw [(ode_cellBoundary_eq_pair hΔx (fun _ ↦ i)).1]; exact Or.inl rfl
    · refine ⟨fun _ ↦ N 0 - 1, mem_cellIndices_iff.mpr fun r ↦ ?_, ?_⟩
      · rw [Fin.eq_zero r]; exact Nat.sub_lt hN zero_lt_one
      · rw [(ode_cellBoundary_eq_pair hΔx (fun _ ↦ N 0 - 1)).1]
        exact Or.inr (by ext r; simp [Nat.sub_add_cancel hN])

/-- 2D affine 3-point cell interpolant on `[t₀, t₀ + Δt] × [x₀, x₀ + Δx] ⊆ Fin 2 → ℝ`. -/
noncomputable def waveAffineInterpolant (t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  u₀₀ + ((x 0 - t₀) / Δt) * (u₁₀ - u₀₀) + ((x 1 - x₀) / Δx) * (u₀₁ - u₀₀)
theorem waveAffineInterpolant_def (t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ : ℝ) (x : Fin 2 → ℝ) :
    waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ x =
      u₀₀ + ((x 0 - t₀) / Δt) * (u₁₀ - u₀₀) + ((x 1 - x₀) / Δx) * (u₀₁ - u₀₀) := rfl

private lemma gradCoord_waveAffineInterpolant (t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ : ℝ) (x : Fin 2 → ℝ) :
    gradCoord (waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁) x 0 = (u₁₀ - u₀₀) / Δt ∧
      gradCoord (waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁) x 1 = (u₀₁ - u₀₀) / Δx := by
  have hd := (((hasFDerivAt_const u₀₀ x).fun_add
    ((hasFDerivAt_proj_div_sub 0 t₀ Δt x).mul_const (u₁₀ - u₀₀))).fun_add
    ((hasFDerivAt_proj_div_sub 1 x₀ Δx x).mul_const (u₀₁ - u₀₀))).fderiv
  change (fderiv ℝ (fun y : Fin 2 → ℝ ↦
      (u₀₀ + (y 0 - t₀) / Δt * (u₁₀ - u₀₀)) + (y 1 - x₀) / Δx * (u₀₁ - u₀₀)) x (Pi.single 0 1) = _)
    ∧ (fderiv ℝ (fun y : Fin 2 → ℝ ↦
      (u₀₀ + (y 0 - t₀) / Δt * (u₁₀ - u₀₀)) + (y 1 - x₀) / Δx * (u₀₁ - u₀₀)) x (Pi.single 1 1) = _)
  rw [hd]; exact ⟨by simp [div_eq_inv_mul, mul_comm], by simp [div_eq_inv_mul, mul_comm]⟩

/-- **Observation 3a (`Appendix.tex` l. 181): Left-corner quadrature recovers `discreteWaveLd`.** -/
theorem waveLeftCornerQuadrature_eq_discreteWaveLd {t₀ x₀ Δt Δx : ℝ} (hΔt : 0 < Δt)
    (hΔx : 0 < Δx) (V : ℝ → ℝ) (u₀₀ u₁₀ u₀₁ : ℝ) :
    let u := waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁
    let p₀₀ : Fin 2 → ℝ := Fin.cases t₀ fun _ ↦ x₀
    let p₁₀ : Fin 2 → ℝ := Fin.cases (t₀ + Δt) fun _ ↦ x₀
    let p₀₁ : Fin 2 → ℝ := Fin.cases t₀ fun _ ↦ x₀ + Δx
    u p₀₀ = u₀₀ ∧ u p₁₀ = u₁₀ ∧ u p₀₁ = u₀₁ ∧
      Δt * Δx * waveBoxLagrangian V p₀₀ (u p₀₀) (gradCoord u p₀₀) =
        Δt * Δx * discreteWaveLd Δt Δx V (u₀₀, u₁₀, u₀₁) := by
  intro u p₀₀ p₁₀ p₀₁
  have hu00 : u p₀₀ = u₀₀ := by simp [u, waveAffineInterpolant_def, p₀₀, fin2_cases_one]
  obtain ⟨hg0, hg1⟩ := gradCoord_waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ p₀₀
  refine ⟨hu00, by simp [u, waveAffineInterpolant_def, p₁₀, fin2_cases_one, div_self hΔt.ne'],
    by simp [u, waveAffineInterpolant_def, p₀₁, fin2_cases_one, div_self hΔx.ne'], ?_⟩
  rw [waveBoxLagrangian_def, discreteWaveLd_def, hu00, hg0, hg1]; ring

/-- When `V = 0`, `waveAffineInterpolant` solves `boxEulerLagrange (waveBoxLagrangian 0) u = 0`
and its **exact** cell integral `boxAction` equals `Δt * Δx * discreteWaveLd`. -/
theorem waveFreeBoxAction_affine_eq_discreteWaveLd {t₀ x₀ Δt Δx : ℝ} (hΔt : 0 < Δt)
    (hΔx : 0 < Δx) (u₀₀ u₁₀ u₀₁ : ℝ) :
    let u := waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁
    let a : Fin 2 → ℝ := Fin.cases t₀ fun _ ↦ x₀
    let b : Fin 2 → ℝ := Fin.cases (t₀ + Δt) fun _ ↦ x₀ + Δx
    (∀ x, boxEulerLagrange (waveBoxLagrangian (fun _ ↦ 0)) u x = 0) ∧
      boxAction (waveBoxLagrangian (fun _ ↦ 0)) u a b =
        Δt * Δx * discreteWaveLd Δt Δx (fun _ ↦ 0) (u₀₀, u₁₀, u₀₁) := by
  intro u a b
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff (n := 2)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff (n := 2)
  have hu_cd : ContDiff ℝ 2 u :=
    (contDiff_const.add (((hp0.sub contDiff_const).div_const Δt).mul contDiff_const)).add
      (((hp1.sub contDiff_const).div_const Δx).mul contDiff_const)
  have hpd0 : partialDerivCoord u 0 = fun _ ↦ (u₁₀ - u₀₀) / Δt :=
    funext fun x ↦ (gradCoord_waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ x).1
  have hpd1 : partialDerivCoord u 1 = fun _ ↦ (u₀₁ - u₀₀) / Δx :=
    funext fun x ↦ (gradCoord_waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ x).2
  refine ⟨fun x ↦ ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro v
    have hEL := boxEulerLagrange_waveBoxLagrangian (V := fun _ ↦ 0) contDiff_const x
      hu_cd.contDiffAt
    rw [hpd0, hpd1, (hasFDerivAt_const _ x).fderiv, (hasFDerivAt_const _ x).fderiv] at hEL
    simp only [zero_apply, deriv_const', sub_zero, add_zero, neg_zero] at hEL
    rw [show v = v • (1 : ℝ) by simp, map_smul, hEL, smul_zero, zero_apply]
  · rw [boxAction_def]
    have hconst : ∀ x : Fin 2 → ℝ, waveBoxLagrangian (fun _ ↦ 0) x (u x) (gradCoord u x) =
        discreteWaveLd Δt Δx (fun _ ↦ 0) (u₀₀, u₁₀, u₀₁) := fun x ↦ by
      obtain ⟨hg0, hg1⟩ := gradCoord_waveAffineInterpolant t₀ x₀ Δt Δx u₀₀ u₁₀ u₀₁ x
      rw [waveBoxLagrangian_def, discreteWaveLd_def, hg0, hg1]; ring
    simp_rw [hconst, setIntegral_const]
    have hle : a ≤ b := fun r ↦ by fin_cases r <;> simp [a, b, fin2_cases_one, hΔt.le, hΔx.le]
    rw [Measure.real, Real.volume_Icc_pi_toReal hle, Fin.prod_univ_two]
    simp [a, b, fin2_cases_one, smul_eq_mul]

/-- 2D bilinear 4-corner cell interpolant on `[t₀, t₀ + Δt] × [x₀, x₀ + Δx] ⊆ Fin 2 → ℝ`. -/
noncomputable def schrodingerBilinearInterpolant (t₀ x₀ Δt Δx : ℝ)
    (Ψ₀₀ Ψ₁₀ Ψ₀₁ Ψ₁₁ : ℂ) (x : Fin 2 → ℝ) : ℂ :=
  let τ : ℝ := (x 0 - t₀) / Δt; let ξ : ℝ := (x 1 - x₀) / Δx
  ((1 - τ) * (1 - ξ)) • Ψ₀₀ + (τ * (1 - ξ)) • Ψ₁₀ + ((1 - τ) * ξ) • Ψ₀₁ + (τ * ξ) • Ψ₁₁
theorem schrodingerBilinearInterpolant_def (t₀ x₀ Δt Δx : ℝ)
    (Ψ₀₀ Ψ₁₀ Ψ₀₁ Ψ₁₁ : ℂ) (x : Fin 2 → ℝ) :
    schrodingerBilinearInterpolant t₀ x₀ Δt Δx Ψ₀₀ Ψ₁₀ Ψ₀₁ Ψ₁₁ x =
      ((1 - (x 0 - t₀) / Δt) * (1 - (x 1 - x₀) / Δx)) • Ψ₀₀ +
        (((x 0 - t₀) / Δt) * (1 - (x 1 - x₀) / Δx)) • Ψ₁₀ +
        ((1 - (x 0 - t₀) / Δt) * ((x 1 - x₀) / Δx)) • Ψ₀₁ +
        (((x 0 - t₀) / Δt) * ((x 1 - x₀) / Δx)) • Ψ₁₁ := rfl

/-- Exact 4-corner interpolation identities for `schrodingerBilinearInterpolant`. -/
theorem schrodingerBilinearInterpolant_corners {t₀ x₀ Δt Δx : ℝ} (hΔt : 0 < Δt) (hΔx : 0 < Δx)
    (Ψ₀₀ Ψ₁₀ Ψ₀₁ Ψ₁₁ : ℂ) :
    let Ψ := schrodingerBilinearInterpolant t₀ x₀ Δt Δx Ψ₀₀ Ψ₁₀ Ψ₀₁ Ψ₁₁
    Ψ (Fin.cases t₀ fun _ ↦ x₀) = Ψ₀₀ ∧ Ψ (Fin.cases (t₀ + Δt) fun _ ↦ x₀) = Ψ₁₀ ∧
      Ψ (Fin.cases t₀ fun _ ↦ x₀ + Δx) = Ψ₀₁ ∧
      Ψ (Fin.cases (t₀ + Δt) fun _ ↦ x₀ + Δx) = Ψ₁₁ :=
  ⟨by simp [schrodingerBilinearInterpolant_def, fin2_cases_one],
   by simp [schrodingerBilinearInterpolant_def, fin2_cases_one, div_self hΔt.ne'],
   by simp [schrodingerBilinearInterpolant_def, fin2_cases_one, div_self hΔx.ne'],
   by simp [schrodingerBilinearInterpolant_def, fin2_cases_one, div_self hΔt.ne', div_self hΔx.ne']⟩

/-- **Observation 3b (`Appendix.tex` l. 181): 2D midpoint quadrature recovers `discreteSELd`.** -/
theorem schrodingerMidpointQuadrature_eq_discreteSELd (hbar : ℝ) {t₀ x₀ Δt Δx : ℝ}
    (hΔt : 0 < Δt) (hΔx : 0 < Δx) (V : ℝ → ℝ) (Ψ₀₀ Ψ₁₀ Ψ₀₁ Ψ₁₁ : ℂ) :
    let Ψ : (Fin 2 → ℝ) → ℂ := schrodingerBilinearInterpolant t₀ x₀ Δt Δx Ψ₀₀ Ψ₁₀ Ψ₀₁ Ψ₁₁
    let u_real : (Fin 2 → ℝ) → ℝ × ℝ := fun x ↦ ((Ψ x).re, (Ψ x).im)
    let p_mid : Fin 2 → ℝ := Fin.cases (t₀ + Δt / 2) fun _ ↦ x₀ + Δx / 2
    Δt * Δx * schrodingerContLagrangian hbar V (Ψ p_mid)
        (partialDerivCoord Ψ 0 p_mid) (partialDerivCoord Ψ 1 p_mid) =
      Δt * Δx * discreteSELd hbar Δt Δx V (Ψ₀₀, Ψ₁₀, Ψ₀₁, Ψ₁₁) ∧
    Δt * Δx * schrodingerBoxLagrangian hbar V p_mid (u_real p_mid) (gradCoord u_real p_mid) =
      Δt * Δx * discreteSELd hbar Δt Δx V (Ψ₀₀, Ψ₁₀, Ψ₀₁, Ψ₁₁) := by
  intro Ψ u_real p_mid
  have hτ_mid : (p_mid 0 - t₀) / Δt = 1 / 2 := by
    simp only [p_mid, Fin.cases_zero]; field_simp [hΔt.ne']; ring
  have hξ_mid : (p_mid 1 - x₀) / Δx = 1 / 2 := by
    simp only [p_mid, fin2_cases_one]; field_simp [hΔx.ne']; ring
  have hΨ_mid : Ψ p_mid = (Ψ₀₀ + Ψ₁₀ + Ψ₀₁ + Ψ₁₁) / 4 := by
    simp only [Ψ, schrodingerBilinearInterpolant_def, hτ_mid, hξ_mid, Complex.real_smul]
    push_cast; ring
  have hτ_fd := hasFDerivAt_proj_div_sub 0 t₀ Δt p_mid
  have hξ_fd := hasFDerivAt_proj_div_sub 1 x₀ Δx p_mid
  have h1τ_fd := (hasFDerivAt_const (1 : ℝ) p_mid).fun_sub hτ_fd
  have h1ξ_fd := (hasFDerivAt_const (1 : ℝ) p_mid).fun_sub hξ_fd
  have hΨ_fd : HasFDerivAt Ψ _ p_mid :=
    ((((h1τ_fd.mul h1ξ_fd).smul_const Ψ₀₀).fun_add ((hτ_fd.mul h1ξ_fd).smul_const Ψ₁₀)).fun_add
      ((h1τ_fd.mul hξ_fd).smul_const Ψ₀₁)).fun_add ((hτ_fd.mul hξ_fd).smul_const Ψ₁₁)
  have hΔtC : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt.ne'
  have hΔxC : (Δx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔx.ne'
  have hdt_mid : partialDerivCoord Ψ 0 p_mid = ((Ψ₁₀ - Ψ₀₀) + (Ψ₁₁ - Ψ₀₁)) / (2 * (Δt : ℂ)) := by
    rw [partialDerivCoord_def, hΨ_fd.fderiv]
    simp only [add_apply, smulRight_apply, sub_apply, zero_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      show (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 by simp,
      hτ_mid, hξ_mid, smul_eq_mul, Complex.real_smul]; push_cast; field_simp [hΔtC]; ring
  have hdx_mid : partialDerivCoord Ψ 1 p_mid = ((Ψ₀₁ - Ψ₀₀) + (Ψ₁₁ - Ψ₁₀)) / (2 * (Δx : ℂ)) := by
    rw [partialDerivCoord_def, hΨ_fd.fderiv]
    simp only [add_apply, smulRight_apply, sub_apply, zero_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      show (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 by simp,
      hτ_mid, hξ_mid, smul_eq_mul, Complex.real_smul]; push_cast; field_simp [hΔxC]; ring
  have hcont_eq : Δt * Δx * schrodingerContLagrangian hbar V (Ψ p_mid)
      (partialDerivCoord Ψ 0 p_mid) (partialDerivCoord Ψ 1 p_mid) =
      Δt * Δx * discreteSELd hbar Δt Δx V (Ψ₀₀, Ψ₁₀, Ψ₀₁, Ψ₁₁) := by
    rw [discreteSELd_def, hΨ_mid, hdt_mid, hdx_mid]
  refine ⟨hcont_eq, ?_⟩
  have hΨ_d : HasFDerivAt Ψ (fderiv ℝ Ψ p_mid) p_mid := hΨ_fd.differentiableAt.hasFDerivAt
  have hu_fd : HasFDerivAt u_real ((Complex.reCLM.comp (fderiv ℝ Ψ p_mid)).prod
      (Complex.imCLM.comp (fderiv ℝ Ψ p_mid))) p_mid :=
    (Complex.reCLM.hasFDerivAt.comp p_mid hΨ_d).prodMk (Complex.imCLM.hasFDerivAt.comp p_mid hΨ_d)
  have hgrad_real : gradCoord u_real p_mid =
      Fin.cases ((partialDerivCoord Ψ 0 p_mid).re, (partialDerivCoord Ψ 0 p_mid).im)
        fun _ ↦ ((partialDerivCoord Ψ 1 p_mid).re, (partialDerivCoord Ψ 1 p_mid).im) := by
    ext j <;> (fin_cases j <;> simp [gradCoord_def, partialDerivCoord_def, hu_fd.fderiv,
      fin2_cases_one])
  rw [hgrad_real, schrodingerBoxLagrangian_eq_schrodingerContLagrangian]; exact hcont_eq

end ConcludingObservations

end Papers.arxiv_2308_05082
