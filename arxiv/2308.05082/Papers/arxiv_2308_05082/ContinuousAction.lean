module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Continuous `(n + 1)`D Action Functional and Euler--Lagrange PDEs

This module formalizes the multidimensional continuous variational principle on a rectangular
spacetime box `[a, b] ⊆ Fin (n + 1) → ℝ` from Section 2.1 (`VariationalPrinciples.tex`
`eq:ActionFunctionalS`, `eq:EL`), proving the divergence-theorem first variation formula and full
equivalence between stationarity and the pointwise Euler--Lagrange equation.

## Main declarations

* `Papers.arxiv_2308_05082.partialDerivCoord`, `Papers.arxiv_2308_05082.gradCoord`,
  `Papers.arxiv_2308_05082.openBox`: coordinate partial derivatives, gradient, and open box.
* `Papers.arxiv_2308_05082.boxAction`, `Papers.arxiv_2308_05082.boxMomentum`,
  `Papers.arxiv_2308_05082.boxForce`, `Papers.arxiv_2308_05082.boxEulerLagrange`: action
  functional and Euler--Lagrange differential operator.
* `Papers.arxiv_2308_05082.IsBoxActionStationary`,
  `Papers.arxiv_2308_05082.hasDerivAt_boxAction_of_vanish_boundary`,
  `Papers.arxiv_2308_05082.isBoxActionStationary_iff_boxEulerLagrange`: first-order
  field-theoretic Hamilton's principle.

## Source correspondence

* `VariationalPrinciples.tex`: Section 2.1 (`eq:ActionFunctionalS`, `eq:EL`, lines 8–22).

## Formalization Notes

None.
-/


@[expose] public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2308_05082

/-! ### 1. Continuous `(n + 1)`D Action and Euler--Lagrange Equations -/

section BoxVariationalPrinciple

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate partial derivative `u_{x_j}(x) = Du(x)(e_j)` along the `j`-th spacetime axis. -/
noncomputable def partialDerivCoord (u : (Fin (n + 1) → ℝ) → E) (j : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) : E :=
  fderiv ℝ u x (Pi.single j 1)

theorem partialDerivCoord_def (u : (Fin (n + 1) → ℝ) → E) (j : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    partialDerivCoord u j x = fderiv ℝ u x (Pi.single j 1) := rfl

/-- First-order coordinate gradient `x ↦ (u_{x_0}(x), ..., u_{x_n}(x))`. -/
noncomputable def gradCoord (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → E :=
  fun j ↦ partialDerivCoord u j x

theorem gradCoord_def (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    gradCoord u x = fun j ↦ partialDerivCoord u j x := rfl

/-- Open spacetime box `∏ j, (a j, b j)` inside `[a, b]`. -/
def openBox (a b : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Ioo (a j) (b j)

theorem openBox_def (a b : Fin (n + 1) → ℝ) :
    openBox a b = Set.pi Set.univ fun j ↦ Set.Ioo (a j) (b j) := rfl

/-- The interior spacetime box `openBox a b` is open. -/
theorem isOpen_openBox (a b : Fin (n + 1) → ℝ) : IsOpen (openBox a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- The open spacetime box `openBox a b` is contained in the closed box `Set.Icc a b`. -/
theorem openBox_subset_Icc (a b : Fin (n + 1) → ℝ) : openBox a b ⊆ Set.Icc a b := by
  intro x hx
  exact ⟨fun j ↦ (hx j (Set.mem_univ j)).1.le, fun j ↦ (hx j (Set.mem_univ j)).2.le⟩

/-- The `(n + 1)`-dimensional continuous action functional on a rectangular spacetime box
`X = [a, b] ⊆ Fin (n + 1) → ℝ`:
`S(u) = ∫_{x ∈ [a, b]} L(x, u(x), u_{x_0}(x), ..., u_{x_n}(x)) dx`. -/
noncomputable def boxAction (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (a b : Fin (n + 1) → ℝ) : ℝ :=
  ∫ x in Set.Icc a b, L x (u x) (gradCoord u x)

theorem boxAction_def (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (a b : Fin (n + 1) → ℝ) :
    boxAction L u a b = ∫ x in Set.Icc a b, L x (u x) (gradCoord u x) := rfl

/-- Partial momentum `∂ L / ∂ u_{x_j}` at `x` along field `u`. -/
noncomputable def boxMomentum (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : StrongDual ℝ E :=
  (fderiv ℝ (fun w : Fin (n + 1) → E ↦ L x (u x) w) (gradCoord u x)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j)

theorem boxMomentum_def (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    boxMomentum L u j x =
      (fderiv ℝ (fun w : Fin (n + 1) → E ↦ L x (u x) w) (gradCoord u x)).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j) := rfl

/-- Partial force `∂ L / ∂ u` at `x` along field `u`. -/
noncomputable def boxForce (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) : StrongDual ℝ E :=
  fderiv ℝ (fun y : E ↦ L x y (gradCoord u x)) (u x)

theorem boxForce_def (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    boxForce L u x = fderiv ℝ (fun y : E ↦ L x y (gradCoord u x)) (u x) := rfl

/-- The first-order Euler--Lagrange operator on `(Fin (n + 1) → ℝ) → E`:
`EL(L)(u)(x) = ∂_u L(x, u, ∇u) - ∑_{j=0}^n d/dx_j (∂_{u_{x_j}} L(x, u, ∇u))`. -/
noncomputable def boxEulerLagrange (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) : StrongDual ℝ E :=
  boxForce L u x - ∑ j : Fin (n + 1), fderiv ℝ (boxMomentum L u j) x (Pi.single j 1)

theorem boxEulerLagrange_def (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ) :
    boxEulerLagrange L u x =
      boxForce L u x - ∑ j : Fin (n + 1), fderiv ℝ (boxMomentum L u j) x (Pi.single j 1) := rfl

/-- Stationarity of `boxAction L · a b` at a `C^2` field `u` with respect to all `C^2` variations
`η` vanishing on the boundary of the box `[a, b]`. -/
structure IsBoxActionStationary (L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (a b : Fin (n + 1) → ℝ) : Prop where
  /-- The candidate field `u` is `C^2` at every point of `[a, b]`. -/
  contDiffAt : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x
  /-- First variation vanishes along every `C^2` variation vanishing on `[a, b] \ openBox a b`. -/
  hasDerivAt : ∀ η : (Fin (n + 1) → ℝ) → E,
    ContDiff ℝ 2 η → (∀ x ∈ Set.Icc a b \ openBox a b, η x = 0) →
    HasDerivAt (fun s : ℝ ↦ boxAction L (fun x ↦ u x + s • η x) a b) 0 0

@[simp, grind =]
theorem isBoxActionStationary_iff {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ} :
    IsBoxActionStationary L u a b ↔
      (∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) ∧
        ∀ η : (Fin (n + 1) → ℝ) → E,
          ContDiff ℝ 2 η → (∀ x ∈ Set.Icc a b \ openBox a b, η x = 0) →
            HasDerivAt (fun s : ℝ ↦ boxAction L (fun x ↦ u x + s • η x) a b) 0 0 :=
  ⟨fun h ↦ ⟨h.contDiffAt, h.hasDerivAt⟩, fun h ↦ ⟨h.1, h.2⟩⟩

private lemma continuousAt_finsetSum {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) {f : ι → X → Y} {x : X}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.fun_add h2

private lemma continuousOn_finsetSum {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.fun_add h2

private lemma contDiffAt_gradCoord {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    {m : ℕ} (hu : ContDiffAt ℝ (m + 1) u x) :
    ContDiffAt ℝ m (gradCoord u) x := by
  rw [contDiffAt_pi]
  intro j
  exact (hu.fderiv_right (m := m) (by norm_cast)).clm_apply contDiffAt_const

private lemma contDiffAt_boxMomentum {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2
      (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (j : Fin (n + 1)) :
    ContDiffAt ℝ 1 (boxMomentum L u j) x := by
  let U : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → (Fin (n + 1) → E) →L[ℝ] ℝ :=
    fun z ↦ fderiv ℝ (fun w : Fin (n + 1) → E ↦ L z.1 z.2.1 w) z.2.2
  have hU : ContDiff ℝ 1 U := by
    refine ContDiff.fderiv (f := fun (z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E))
      (w : Fin (n + 1) → E) ↦ L z.1 z.2.1 w) ?_ contDiff_snd.snd le_rfl
    exact hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
  have hmap : ContDiffAt ℝ 1 (fun y ↦ (y, u y, gradCoord u y)) x :=
    contDiffAt_id.prodMk ((hu.of_le one_le_two).prodMk (contDiffAt_gradCoord hu))
  have hcomp : ContDiffAt ℝ 1 (fun y ↦ U (y, u y, gradCoord u y)) x :=
    hU.contDiffAt.comp x hmap
  exact (ContinuousLinearMap.compL ℝ E (Fin (n + 1) → E) ℝ |>.flip
    (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j)).contDiff.contDiffAt.comp x
    hcomp

private lemma contDiffAt_boxForce {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2
      (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (boxForce L u) x := by
  let F : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → StrongDual ℝ E :=
    fun z ↦ fderiv ℝ (fun y : E ↦ L z.1 y z.2.2) z.2.1
  have hF : ContDiff ℝ 1 F := by
    refine ContDiff.fderiv (f := fun (z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E))
      (y : E) ↦ L z.1 y z.2.2) ?_ contDiff_snd.fst le_rfl
    exact hL.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
  have hmap : ContDiffAt ℝ 1 (fun y ↦ (y, u y, gradCoord u y)) x :=
    contDiffAt_id.prodMk ((hu.of_le one_le_two).prodMk (contDiffAt_gradCoord hu))
  exact hF.contDiffAt.comp x hmap

private lemma continuousOn_boxEulerLagrange
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2
      (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {u : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ}
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) :
    ContinuousOn (boxEulerLagrange L u) (Set.Icc a b) := by
  intro x hx
  have hforce : ContinuousAt (boxForce L u) x :=
    (contDiffAt_boxForce hL (hu x hx)).continuousAt
  have hmom : ∀ j ∈ Finset.univ,
      ContinuousAt (fun y ↦ fderiv ℝ (boxMomentum L u j) y (Pi.single j 1)) x := fun j _ ↦
    (((contDiffAt_boxMomentum hL (hu x hx) j).fderiv_right (m := 0) le_rfl).clm_apply
      contDiffAt_const).continuousAt
  exact (hforce.sub (continuousAt_finsetSum Finset.univ hmom)).continuousWithinAt

private lemma gradCoord_add_smul {u η : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x) (s : ℝ) :
    gradCoord (fun y ↦ u y + s • η y) x = gradCoord u x + s • gradCoord η x := by
  ext j
  simp only [gradCoord_def, partialDerivCoord_def, Pi.add_apply, Pi.smul_apply]
  have hf : fderiv ℝ (fun y ↦ u y + s • η y) x = fderiv ℝ u x + s • fderiv ℝ η x :=
    (hu.hasFDerivAt.fun_add (hη.hasFDerivAt.const_smul s)).fderiv
  rw [hf, add_apply, smul_apply]

private lemma hasDerivAt_boxAction_firstVar
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2
      (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {u η : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ}
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) (hη : ContDiff ℝ 2 η) :
    HasDerivAt (fun s : ℝ ↦ boxAction L (fun x ↦ u x + s • η x) a b)
      (∫ x in Set.Icc a b, boxForce L u x (η x) +
        ∑ j : Fin (n + 1), boxMomentum L u j x (partialDerivCoord η j x)) 0 := by
  let L_unc : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ := fun z ↦ L z.1 z.2.1 z.2.2
  let F : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun s x ↦ L x (u x + s • η x) (gradCoord u x + s • gradCoord η x)
  let F' : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun s x ↦
    fderiv ℝ L_unc (x, u x + s • η x, gradCoord u x + s • gradCoord η x)
      (0, η x, gradCoord η x)
  have hF_eq : ∀ s : ℝ, boxAction L (fun x ↦ u x + s • η x) a b = ∫ x in Set.Icc a b, F s x := by
    intro s
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hud := (hu x hx).differentiableAt two_ne_zero
    have hηd := (hη.differentiable two_ne_zero) x
    simp only [F, gradCoord_add_smul hud hηd s]
  have hF_diff : ∀ x : Fin (n + 1) → ℝ, ∀ s : ℝ, HasDerivAt (fun r ↦ F r x) (F' s x) s := by
    intro x s
    have hpath : HasDerivAt (fun r : ℝ ↦ (x, u x + r • η x, gradCoord u x + r • gradCoord η x))
        (0, η x, gradCoord η x) s := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ x) 0 s := hasDerivAt_const s x
      have h2 : HasDerivAt (fun r : ℝ ↦ u x + r • η x) (η x) s := by
        simpa using ((hasDerivAt_id s).smul_const (η x)).const_add (u x)
      have h3 : HasDerivAt (fun r : ℝ ↦ gradCoord u x + r • gradCoord η x) (gradCoord η x) s := by
        simpa using ((hasDerivAt_id s).smul_const (gradCoord η x)).const_add (gradCoord u x)
      exact h1.prodMk (h2.prodMk h3)
    have hLd := hL.differentiable two_ne_zero (x, u x + s • η x, gradCoord u x + s • gradCoord η x)
    exact hLd.hasFDerivAt.comp_hasDerivAt s hpath
  have hgη_cont : Continuous (gradCoord η) := by
    rw [continuous_pi_iff]
    intro j
    exact (hη.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hF'_contOn : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ F' p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) := by
    have hL' : Continuous (fderiv ℝ L_unc) := hL.continuous_fderiv two_ne_zero
    have hu_prod : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ u p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) := fun p hp ↦
      (hu p.2 hp.2).continuousAt.comp_continuousWithinAt continuousAt_snd.continuousWithinAt
    have hgu_prod : ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ gradCoord u p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) := fun p hp ↦
      (contDiffAt_gradCoord (hu p.2 hp.2)).continuousAt.comp_continuousWithinAt
        continuousAt_snd.continuousWithinAt
    have hp_cont : ContinuousOn
        (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
          (p.2, u p.2 + p.1 • η p.2, gradCoord u p.2 + p.1 • gradCoord η p.2))
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) :=
      continuousOn_snd.prodMk
        ((hu_prod.add
            (continuousOn_fst.smul (hη.continuous.comp continuous_snd).continuousOn)).prodMk
          (hgu_prod.add (continuousOn_fst.smul (hgη_cont.comp continuous_snd).continuousOn)))
    have hdir_cont : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        ((0 : Fin (n + 1) → ℝ), η p.2, gradCoord η p.2)) :=
      continuous_const.prodMk ((hη.continuous.comp continuous_snd).prodMk
        (hgη_cont.comp continuous_snd))
    exact (hL'.comp_continuousOn hp_cont).clm_apply hdir_cont.continuousOn
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc a b, ‖F' s x‖ ≤ C := by
    by_cases hne : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b).Nonempty
    · obtain ⟨⟨s₀, x₀⟩, _, hmax⟩ := hK.exists_isMaxOn hne hF'_contOn.norm
      exact ⟨‖F' s₀ x₀‖, fun s hs x hx ↦ hmax (Set.mk_mem_prod hs hx)⟩
    · refine ⟨0, fun s hs x hx ↦ absurd ⟨(s, x), ⟨hs, hx⟩⟩ hne⟩
  let μ : Measure (Fin (n + 1) → ℝ) := volume.restrict (Set.Icc a b)
  have hu_cont : ContinuousOn u (Set.Icc a b) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have hgu_cont : ContinuousOn (gradCoord u) (Set.Icc a b) := fun x hx ↦
    (contDiffAt_gradCoord (hu x hx)).continuousAt.continuousWithinAt
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) μ := fun s ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    have h_u : ContinuousOn (fun x ↦ u x + s • η x) (Set.Icc a b) :=
      hu_cont.add ((continuous_const.smul hη.continuous).continuousOn)
    have h_g : ContinuousOn (fun x ↦ gradCoord u x + s • gradCoord η x) (Set.Icc a b) :=
      hgu_cont.add (hgη_cont.const_smul s).continuousOn
    exact hL.continuous.comp_continuousOn (continuousOn_id.prodMk (h_u.prodMk h_g))
  have hF_int : Integrable (F 0) μ := by
    have hcont : ContinuousOn (F 0) (Set.Icc a b) := by
      have h0 : ContinuousOn (fun x ↦ L x (u x) (gradCoord u x)) (Set.Icc a b) :=
        hL.continuous.comp_continuousOn (continuousOn_id.prodMk (hu_cont.prodMk hgu_cont))
      simpa [F] using h0
    exact hcont.integrableOn_Icc
  have hF'0_meas : AEStronglyMeasurable (F' 0) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    intro x hx
    exact (hF'_contOn (0, x) ⟨by norm_num, hx⟩).comp
      (continuousAt_const.prodMk continuousAt_id).continuousWithinAt (fun y hy ↦ ⟨by norm_num, hy⟩)
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖F' s x‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x hx s hs ↦ hC s hs x hx
  have hdiff_ae : ∀ᵐ x ∂μ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (F · x) (F' s x) s :=
    Eventually.of_forall fun x s _ ↦ hF_diff x s
  have hC_int : Integrable (fun _ ↦ C) μ :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall hF_meas) hF_int hF'0_meas hbound hC_int hdiff_ae
  have hF0_eq : ∀ x ∈ Set.Icc a b, F' 0 x =
      boxForce L u x (η x) + ∑ j : Fin (n + 1), boxMomentum L u j x (partialDerivCoord η j x) := by
    intro x hx
    have hLd := hL.differentiable two_ne_zero (x, u x, gradCoord u x)
    have hsplit : F' 0 x =
        fderiv ℝ (fun z : E × (Fin (n + 1) → E) ↦ L x z.1 z.2) (u x, gradCoord u x)
          (η x, gradCoord η x) := by
      have hcomp := hLd.hasFDerivAt.comp (u x, gradCoord u x)
        ((hasFDerivAt_const x (u x, gradCoord u x)).prodMk (hasFDerivAt_id (u x, gradCoord u x)))
      have heq := hcomp.fderiv
      change fderiv ℝ (fun z : E × (Fin (n + 1) → E) ↦ L x z.1 z.2) (u x, gradCoord u x) = _
        at heq
      simp only [F', zero_smul, add_zero]
      rw [heq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.id_apply]
    have hLd2 : DifferentiableAt ℝ (fun z : E × (Fin (n + 1) → E) ↦ L x z.1 z.2)
        (u x, gradCoord u x) :=
      hLd.comp (u x, gradCoord u x) ((differentiableAt_const x).prodMk differentiableAt_id)
    rw [hsplit, TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hLd2,
      boxForce_def]
    congr 1
    have hsum := ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ E)
      (fderiv ℝ (fun w : Fin (n + 1) → E ↦ L x (u x) w) (gradCoord u x)) (gradCoord η x)
    exact hsum.symm
  simp_rw [hF_eq]
  refine hres.2.congr_deriv ?_
  exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ hF0_eq x hx

private lemma insertNth_mem_Icc_diff_openBox {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {j : Fin (n + 1)} {c : ℝ} (hc_mem : c = a j ∨ c = b j)
    {y : Fin n → ℝ} (hy : y ∈ Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j)) :
    Fin.insertNth j c y ∈ Set.Icc a b \ openBox a b := by
  refine ⟨⟨?_, ?_⟩, fun hopen ↦ ?_⟩
  · rw [Pi.le_def, Fin.forall_iff_succAbove (p := j)]
    refine ⟨?_, fun m ↦ ?_⟩
    · rw [Fin.insertNth_apply_same]
      rcases hc_mem with rfl | rfl
      · exact le_rfl
      · exact hle j
    · rw [Fin.insertNth_apply_succAbove]
      exact hy.1 m
  · rw [Pi.le_def, Fin.forall_iff_succAbove (p := j)]
    refine ⟨?_, fun m ↦ ?_⟩
    · rw [Fin.insertNth_apply_same]
      rcases hc_mem with rfl | rfl
      · exact hle j
      · exact le_rfl
    · rw [Fin.insertNth_apply_succAbove]
      exact hy.2 m
  · have hj := hopen j (Set.mem_univ j)
    rw [Fin.insertNth_apply_same] at hj
    rcases hc_mem with rfl | rfl
    · exact lt_irrefl (a j) hj.1
    · exact lt_irrefl (b j) hj.2

/-- **Multidimensional first variation formula with boundary-vanishing variations.**
Using `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`, integrating by parts
over `[a, b] ⊆ Fin (n + 1) → ℝ` expresses the first variation directly in terms of
`boxEulerLagrange L u`. -/
theorem hasDerivAt_boxAction_of_vanish_boundary
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2
      (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {u η : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ}
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x)
    (hη : ContDiff ℝ 2 η) (hη_bd : ∀ x ∈ Set.Icc a b \ openBox a b, η x = 0) :
    HasDerivAt (fun s : ℝ ↦ boxAction L (fun x ↦ u x + s • η x) a b)
      (∫ x in Set.Icc a b, boxEulerLagrange L u x (η x)) 0 := by
  have h1 := hasDerivAt_boxAction_firstVar hL hu hη
  by_cases hle : a ≤ b
  · let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x ↦ boxMomentum L u j x (η x)
    let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun j x ↦
      (boxMomentum L u j x).comp (fderiv ℝ η x) +
        (fderiv ℝ (boxMomentum L u j) x).flip (η x)
    have hFc : ∀ j, ContinuousOn (F j) (Set.Icc a b) := fun j x hx ↦
      ((contDiffAt_boxMomentum hL (hu x hx) j).continuousAt.clm_apply
        hη.continuous.continuousAt).continuousWithinAt
    have hFd : ∀ x ∈ openBox a b \ (∅ : Set (Fin (n + 1) → ℝ)), ∀ j,
        HasFDerivAt (F j) (F' j x) x := by
      intro x hx j
      have hxm : x ∈ Set.Icc a b := openBox_subset_Icc a b hx.1
      have hm_d := (contDiffAt_boxMomentum hL (hu x hxm) j).differentiableAt one_ne_zero
      have hη_d := (hη.differentiable two_ne_zero) x
      exact hm_d.hasFDerivAt.clm_apply hη_d.hasFDerivAt
    have hdiv_cont :
        ContinuousOn (fun x ↦ ∑ j : Fin (n + 1), F' j x (Pi.single j 1)) (Set.Icc a b) := by
      refine continuousOn_finsetSum Finset.univ fun j _ x hx ↦ ?_
      have hm1 : ContinuousAt (fun y ↦ fderiv ℝ (boxMomentum L u j) y (Pi.single j 1) (η y)) x :=
        ((((contDiffAt_boxMomentum hL (hu x hx) j).fderiv_right (m := 0) le_rfl).clm_apply
          contDiffAt_const).clm_apply (hη.contDiffAt.of_le (by norm_num))).continuousAt
      have hm2 : ContinuousAt (fun y ↦ boxMomentum L u j y (fderiv ℝ η y (Pi.single j 1))) x :=
        (contDiffAt_boxMomentum hL (hu x hx) j).continuousAt.clm_apply
          (((hη.contDiffAt.fderiv_right (m := 0) one_le_two).clm_apply
            contDiffAt_const).continuousAt)
      simpa [F', add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] using
        (hm2.fun_add hm1).continuousWithinAt
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle F F' ∅
      countable_empty hFc hFd hdiv_cont.integrableOn_Icc
    have hbd_zero : ∑ j : Fin (n + 1),
        ((∫ x in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
            F j (Fin.insertNth j (b j) x)) -
          ∫ x in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
            F j (Fin.insertNth j (a j) x)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hf : (∫ x in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
          F j (Fin.insertNth j (b j) x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hmem := insertNth_mem_Icc_diff_openBox hle (Or.inr rfl) hy
        simp [F, hη_bd _ hmem]
      have hb : (∫ x in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
          F j (Fin.insertNth j (a j) x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        have hmem := insertNth_mem_Icc_diff_openBox hle (Or.inl rfl) hy
        simp [F, hη_bd _ hmem]
      rw [hf, hb, sub_self]
    rw [hbd_zero] at hdiv
    have hdiv_eq :
        ∫ x in Set.Icc a b,
          (∑ j : Fin (n + 1), fderiv ℝ (boxMomentum L u j) x (Pi.single j 1) (η x) +
            ∑ j : Fin (n + 1), boxMomentum L u j x (partialDerivCoord η j x)) = 0 := by
      rw [← hdiv]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      simp [F', partialDerivCoord_def, Finset.sum_add_distrib, add_comm]
    have hint_el : IntegrableOn (fun x ↦ boxEulerLagrange L u x (η x)) (Set.Icc a b) :=
      ((continuousOn_boxEulerLagrange hL hu).clm_apply hη.continuous.continuousOn).integrableOn_Icc
    have hint_div : IntegrableOn
        (fun x ↦ ∑ j : Fin (n + 1), fderiv ℝ (boxMomentum L u j) x (Pi.single j 1) (η x) +
          ∑ j : Fin (n + 1), boxMomentum L u j x (partialDerivCoord η j x)) (Set.Icc a b) := by
      refine ContinuousOn.integrableOn_Icc ?_
      intro x hx
      simpa [F', partialDerivCoord_def, Finset.sum_add_distrib, add_comm] using hdiv_cont x hx
    have hsum_int :
        (∫ x in Set.Icc a b, boxEulerLagrange L u x (η x)) +
          (∫ x in Set.Icc a b,
            ∑ j : Fin (n + 1), fderiv ℝ (boxMomentum L u j) x (Pi.single j 1) (η x) +
            ∑ j : Fin (n + 1), boxMomentum L u j x (partialDerivCoord η j x)) =
          ∫ x in Set.Icc a b, boxForce L u x (η x) +
            ∑ j : Fin (n + 1), boxMomentum L u j x (partialDerivCoord η j x) := by
      rw [← integral_add hint_el hint_div]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      simp only [boxEulerLagrange_def, sub_apply, sum_apply]
      ring
    rw [hdiv_eq, add_zero] at hsum_int
    exact hsum_int ▸ h1
  · have h_empty : Set.Icc a b = ∅ := Set.Icc_eq_empty hle
    simpa [h_empty] using h1

/-- **First-order field-theoretic Hamilton's principle:**
For a `C^2` Lagrangian `L` and a `C^2` field `u : (Fin (n + 1) → ℝ) → E` on `[a, b]`, `u` is a
stationary point of `boxAction L · a b` under all `C^2` variations vanishing on
`[a, b] \ openBox a b` if and only if `u` solves the Euler--Lagrange PDE
`boxEulerLagrange L u x = 0` at every interior point `x ∈ openBox a b`. -/
theorem isBoxActionStationary_iff_boxEulerLagrange
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2
      (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {u : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ}
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) :
    IsBoxActionStationary L u a b ↔ ∀ x ∈ openBox a b, boxEulerLagrange L u x = 0 := by
  constructor
  · intro hstat x₀ hx₀
    ext e
    let g : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ boxEulerLagrange L u x e
    have hg_cont : ContinuousOn g (openBox a b) :=
      ((continuousOn_boxEulerLagrange hL hu).clm_apply continuousOn_const).mono
        (openBox_subset_Icc a b)
    have htest : ∀ ψ : (Fin (n + 1) → ℝ) → ℝ,
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ openBox a b →
        ∫ x, ψ x • g x = 0 := by
      intro ψ hψ _ hψU
      let η : (Fin (n + 1) → ℝ) → E := fun x ↦ ψ x • e
      have hη_cd : ContDiff ℝ 2 η := (hψ.of_le (by simp)).smul contDiff_const
      have hη_bd : ∀ x ∈ Set.Icc a b \ openBox a b, η x = 0 := by
        intro x hx
        have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (hψU h)
        simp [η, hψ0]
      have hvar := hasDerivAt_boxAction_of_vanish_boundary hL hu hη_cd hη_bd
      have h0 := hstat.hasDerivAt η hη_cd hη_bd
      have hint_icc : ∫ x in Set.Icc a b, ψ x • g x = 0 := by
        have heq := hvar.unique h0
        simpa [η, g, map_smul, smul_eq_mul] using heq
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)]
      · exact hint_icc
      · intro x hx
        have hψ0 : ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (openBox_subset_Icc a b (hψU h))
        simp [hψ0]
    have hae := (isOpen_openBox a b).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg_cont.locallyIntegrableOn (isOpen_openBox a b).measurableSet) htest
    have heq := Measure.eqOn_open_of_ae_eq (f := g) (g := 0)
      ((ae_restrict_iff' (isOpen_openBox a b).measurableSet).mpr hae)
      (isOpen_openBox a b) hg_cont continuousOn_const hx₀
    simpa [g] using heq
  · intro hEL
    refine ⟨hu, fun η hη hη_bd ↦ ?_⟩
    refine (hasDerivAt_boxAction_of_vanish_boundary hL hu hη hη_bd).congr_deriv ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    by_cases hx_open : x ∈ openBox a b
    · simp [hEL x hx_open]
    · simp [hη_bd x ⟨hx, hx_open⟩]

end BoxVariationalPrinciple

end Papers.arxiv_2308_05082
