module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, Daniel Levine, Sizhuang
   He, Syed Rizvi, Sacha Levy, David van Dijk, "Operator Learning Meets Numerical Analysis:
   Improving Neural Networks through Iterative Methods", arXiv:2310.01618 (v1),
   https://arxiv.org/abs/2310.01618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Generalities on Operator Differentiation and Mean Value Bounds

This module formalizes Appendix A.1 (`\label{sec:theoretical}`, Subsection "Generalities on
Operator Differentiation", `main.tex` lines 638–689) of Emanuele Zappala, Daniel Levine, Sizhuang
He, Syed Rizvi, Sacha Levy, and David van Dijk, *Operator Learning Meets Numerical Analysis:
Improving Neural Networks through Iterative Methods* (`arXiv:2310.01618v1`), under standard Lean
axioms.

All operators and derivatives are stated on canonical `Mathlib` and
`PaperLib.Analysis.Calculus.Gateaux` carriers (`HasFDerivAt`, `DifferentiableAt`,
`DifferentiableOn`, `fderiv ℝ`, `HasGateauxDerivAt`, `GateauxDifferentiableWithinAt`,
`GateauxDifferentiableAt`, `gateauxDeriv ℝ`, `X →L[ℝ] Y`, and `LipschitzOnWith`), generalizing
from real Banach spaces to arbitrary real normed spaces whenever completeness is not needed in the
proof (while noting that `X →L[ℝ] Y` carries its Mathlib `CompleteSpace` Banach structure whenever
`[CompleteSpace Y]`).

## Main declarations

- `Papers.«arxiv-2310.01618».frechet_implies_gateaux`,
  `Papers.«arxiv-2310.01618».differentiableAt_implies_gateauxDifferentiableAt`,
  `Papers.«arxiv-2310.01618».gateauxDeriv_eq_fderiv_of_differentiableAt`: Fréchet
  differentiability of an operator implies Gâteaux differentiability with the same continuous
  linear derivative.
- `Papers.«arxiv-2310.01618».exists_infiniteDimensional_gateaux_not_frechet`: infinite-dimensional
  Banach space witness on `lp (fun _ : ℕ ↦ ℝ) 2` of a continuous Gâteaux-differentiable operator
  that is not Fréchet differentiable.
- `Papers.«arxiv-2310.01618».segmentSupDerivNorm`: supremum
  `sup_{θ ∈ [0, 1]} ‖T' ((1 - θ) • u + θ • v)‖` of the operator derivative norm along the closed
  segment between `u` and `v`, together with `segmentSupDerivNorm_def`,
  `norm_deriv_le_segmentSupDerivNorm`, and `segmentSupDerivNorm_le_of_forall`.
- `Papers.«arxiv-2310.01618».proposition_mvt_frechet`,
  `Papers.«arxiv-2310.01618».proposition_mvt_gateaux`,
  `Papers.«arxiv-2310.01618».proposition_mvt_fderiv`,
  `Papers.«arxiv-2310.01618».proposition_mvt_gateauxDeriv`: Mean Value Theorem for Fréchet- and
  Gâteaux-differentiable operators along a line segment contained in `U`.
- `Papers.«arxiv-2310.01618».lemma_lip_differentiable_frechet`,
  `Papers.«arxiv-2310.01618».lemma_lip_differentiable_gateaux`,
  `Papers.«arxiv-2310.01618».lemma_lip_differentiable_fderiv`,
  `Papers.«arxiv-2310.01618».lemma_lip_differentiable_gateauxDeriv`: bounded operator derivative
  on a convex domain implies Lipschitz continuity with constant at most `M`.
- `Papers.«arxiv-2310.01618».unitIntervalSquareOp`,
  `Papers.«arxiv-2310.01618».unitIntervalSquareOp_lipschitzOn_ball`,
  `Papers.«arxiv-2310.01618».not_lipschitzWith_unitIntervalSquareOp`: concrete intended-domain
  instantiation on the nonlinear pointwise-squaring operator on an open convex ball in the
  infinite-dimensional Banach space `C(Set.Icc (0 : ℝ) 1, ℝ)`.

## Source correspondence

- `main.tex` lines 642–662 (Fréchet vs. Gâteaux differentiability and failure of the converse in
  infinite dimensions): `frechet_implies_gateaux`,
  `differentiableAt_implies_gateauxDifferentiableAt`,
  `gateauxDeriv_eq_fderiv_of_differentiableAt`,
  `exists_infiniteDimensional_gateaux_not_frechet`.
- `\label{pro:MVT}` (`main.tex` lines 666–671): `proposition_mvt_frechet`,
  `proposition_mvt_gateaux`, `proposition_mvt_fderiv`, `proposition_mvt_gateauxDeriv` (note that
  display equation (15) at line 669 writes `w` in place of the second endpoint `v` introduced in
  line 667 and used in equation (16) at line 685).
- `\label{lem:Lip_Differentiable}` (`main.tex` lines 675–688):
  `lemma_lip_differentiable_frechet`, `lemma_lip_differentiable_gateaux`,
  `lemma_lip_differentiable_fderiv`, `lemma_lip_differentiable_gateauxDeriv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_01618

open Set Filter Metric ContinuousLinearMap
open scoped Topology NNReal ENNReal

/-! ### Fréchet and Gâteaux Differentiation of Operators -/

section FrechetGateaux

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every Fréchet derivative `A : X →L[ℝ] Y` of an operator `T : X → Y` at `u` is also a Gâteaux
derivative of `T` at `u`. -/
theorem frechet_implies_gateaux {T : X → Y} {A : X →L[ℝ] Y} {u : X}
    (hT : HasFDerivAt T A u) : HasGateauxDerivAt T A u :=
  hT.hasGateauxDerivAt

/-- Every operator `T : X → Y` that is Fréchet differentiable at `u` is also Gâteaux
differentiable at `u`. -/
theorem differentiableAt_implies_gateauxDifferentiableAt {T : X → Y} {u : X}
    (hT : DifferentiableAt ℝ T u) : GateauxDifferentiableAt ℝ T u :=
  hT.gateauxDifferentiableAt

/-- When `T : X → Y` is Fréchet differentiable at `u`, its Gâteaux derivative at `u` coincides
with its Fréchet derivative at `u`. -/
theorem gateauxDeriv_eq_fderiv_of_differentiableAt {T : X → Y} {u : X}
    (hT : DifferentiableAt ℝ T u) : gateauxDeriv ℝ T u = fderiv ℝ T u :=
  hT.gateauxDeriv_eq_fderiv

end FrechetGateaux

section InfiniteDimensionalCounterexample

private noncomputable def l2Coord (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      change ‖x n‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) x n)

@[simp]
private lemma l2Coord_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : l2Coord n x = x n :=
  rfl

private noncomputable def l2ProjPlane :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ l2Coord i.val)

private noncomputable def planeInclL2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let j0 : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let j1 : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 1
  j0.comp p0 + j1.comp p1

private lemma l2ProjPlane_planeInclL2 (z : EuclideanSpace ℝ (Fin 2)) :
    l2ProjPlane (planeInclL2 z) = z := by
  ext i
  fin_cases i <;>
    simp [l2ProjPlane, planeInclL2, lp.singleContinuousLinearMap_apply, lp.single_apply]

private lemma not_finiteDimensional_l2 :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let f : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k.val (1 : ℝ)
  have hli : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hci : (∑ j ∈ s, c j • f j) i.val = 0 := by rw [hc]; rfl
    have hsum : (∑ j ∈ s, c j • f j) i.val = c i := by
      rw [lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, f, lp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        have hval : b.val ≠ i.val := Fin.val_ne_of_ne hbi
        simp [Pi.single_eq_of_ne hval.symm]
      · intro hni
        exact False.elim (hni hi)
    linarith
  have hcard := hli.fintype_card_le_finrank
  simp [d] at hcard

/-- On the infinite-dimensional real Banach space `ℓ²(ℕ, ℝ)`, there exists a continuous operator
`T : ℓ²(ℕ, ℝ) → ℓ²(ℕ, ℝ)` that is Gâteaux differentiable at `0` with zero Gâteaux derivative, yet
is not Fréchet differentiable at `0`. -/
theorem exists_infiniteDimensional_gateaux_not_frechet :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ T : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
        Continuous T ∧ GateauxDifferentiableAt ℝ T 0 ∧ ¬ DifferentiableAt ℝ T 0 := by
  refine ⟨not_finiteDimensional_l2, ?_⟩
  let j0 : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let T : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun x ↦ j0 (planarParabolicRidge (l2ProjPlane x))
  have hcont : Continuous T :=
    j0.continuous.comp (continuous_planarParabolicRidge.comp l2ProjPlane.continuous)
  have hproj0 : l2ProjPlane 0 = 0 := map_zero l2ProjPlane
  have hgat_comp :
      HasGateauxDerivAt (fun x ↦ planarParabolicRidge (l2ProjPlane x))
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp l2ProjPlane) 0 :=
    HasGateauxDerivAt.comp_continuousLinearMap l2ProjPlane
      (by simpa [hproj0] using hasGateauxDerivAt_planarParabolicRidge_zero)
  have hgat : HasGateauxDerivAt T (j0.comp ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      l2ProjPlane)) 0 :=
    ContinuousLinearMap.comp_hasGateauxDerivAt j0 hgat_comp
  refine ⟨T, hcont, hgat.gateauxDifferentiableAt, ?_⟩
  intro hdiff
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := l2Coord 0
  have hdiff_plane :
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ e0 (T (planeInclL2 z))) 0 := by
    have h1 : DifferentiableAt ℝ (fun z ↦ T (planeInclL2 z)) 0 :=
      (by simpa using hdiff : DifferentiableAt ℝ T (planeInclL2 0)).comp 0
        planeInclL2.differentiableAt
    exact e0.differentiableAt.comp 0 h1
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ e0 (T (planeInclL2 z))) =
      planarParabolicRidge := by
    ext z
    simp [T, e0, j0, l2ProjPlane_planeInclL2, lp.singleContinuousLinearMap_apply, lp.single_apply]
  rw [heq] at hdiff_plane
  exact not_differentiableAt_planarParabolicRidge_zero hdiff_plane

end InfiniteDimensionalCounterexample

/-! ### Supremum of Operator Derivative Norm Along a Segment -/

section SegmentSupDerivNorm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Supremum `sup_{θ ∈ [0, 1]} ‖T' ((1 - θ) • u + θ • v)‖` of the operator norm of `T'` along the
closed line segment connecting `u` and `v`. -/
noncomputable def segmentSupDerivNorm (T' : X → (X →L[ℝ] Y)) (u v : X) : ℝ :=
  sSup ((fun θ : ℝ ↦ ‖T' ((1 - θ) • u + θ • v)‖) '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `segmentSupDerivNorm`. -/
theorem segmentSupDerivNorm_def (T' : X → (X →L[ℝ] Y)) (u v : X) :
    segmentSupDerivNorm T' u v =
      sSup ((fun θ : ℝ ↦ ‖T' ((1 - θ) • u + θ • v)‖) '' Set.Icc (0 : ℝ) 1) := by
  rfl

/-- `segmentSupDerivNorm T' u v` is always nonnegative. -/
theorem segmentSupDerivNorm_nonneg (T' : X → (X →L[ℝ] Y)) (u v : X) :
    0 ≤ segmentSupDerivNorm T' u v := by
  rw [segmentSupDerivNorm_def]
  apply Real.sSup_nonneg
  rintro _ ⟨θ, _, rfl⟩
  exact norm_nonneg _

/-- Pointwise bound `‖T' ((1 - θ) • u + θ • v)‖ ≤ segmentSupDerivNorm T' u v` for `θ ∈ [0, 1]`
whenever `θ ↦ T' ((1 - θ) • u + θ • v)` is continuous on `[0, 1]`. -/
theorem norm_deriv_le_segmentSupDerivNorm {T' : X → (X →L[ℝ] Y)} {u v : X} {θ : ℝ}
    (hcont : ContinuousOn (fun θ : ℝ ↦ T' ((1 - θ) • u + θ • v)) (Set.Icc (0 : ℝ) 1))
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖T' ((1 - θ) • u + θ • v)‖ ≤ segmentSupDerivNorm T' u v := by
  rw [segmentSupDerivNorm_def]
  exact le_csSup (isCompact_Icc.bddAbove_image hcont.norm) (mem_image_of_mem _ hθ)

/-- Least-upper-bound inequality `segmentSupDerivNorm T' u v ≤ M` from a uniform norm bound along
`θ ∈ [0, 1]`. -/
theorem segmentSupDerivNorm_le_of_forall {T' : X → (X →L[ℝ] Y)} {u v : X} {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖T' ((1 - θ) • u + θ • v)‖ ≤ M) :
    segmentSupDerivNorm T' u v ≤ M := by
  rw [segmentSupDerivNorm_def]
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hM θ hθ

private lemma continuousOn_segment_param {U : Set X} {T' : X → (X →L[ℝ] Y)} {u v : X}
    (hseg : segment ℝ u v ⊆ U) (hT' : ContinuousOn T' U) :
    ContinuousOn (fun θ : ℝ ↦ T' ((1 - θ) • u + θ • v)) (Set.Icc (0 : ℝ) 1) := by
  let γ : ℝ → X := fun θ ↦ (1 - θ) • u + θ • v
  have hγ : Continuous γ := by fun_prop
  have hmaps : MapsTo γ (Set.Icc (0 : ℝ) 1) U := by
    intro θ hθ
    apply hseg
    rw [segment_eq_image ℝ u v]
    exact mem_image_of_mem γ hθ
  exact hT'.comp hγ.continuousOn hmaps

private lemma norm_deriv_le_segmentSupDerivNorm_of_mem_segment {U : Set X}
    {T' : X → (X →L[ℝ] Y)} {u v z : X} (hseg : segment ℝ u v ⊆ U)
    (hT' : ContinuousOn T' U) (hz : z ∈ segment ℝ u v) :
    ‖T' z‖ ≤ segmentSupDerivNorm T' u v := by
  rw [segment_eq_image ℝ u v] at hz
  rcases hz with ⟨θ, hθ, rfl⟩
  exact norm_deriv_le_segmentSupDerivNorm (continuousOn_segment_param hseg hT') hθ

/-! ### Mean Value Theorem for Operators -/

/-- **Mean Value Theorem for Fréchet-differentiable operators**: if the closed segment between `u`
and `v` lies in `U`, `T` has Fréchet derivative `T' x` at every `x ∈ U`, and `T'` is continuous on
`U`, then `‖T u - T v‖ ≤ segmentSupDerivNorm T' u v * ‖u - v‖`. -/
theorem proposition_mvt_frechet {U : Set X} {T : X → Y} {T' : X → (X →L[ℝ] Y)} {u v : X}
    (hseg : segment ℝ u v ⊆ U)
    (hT : ∀ x ∈ U, HasFDerivAt T (T' x) x)
    (hT' : ContinuousOn T' U) :
    ‖T u - T v‖ ≤ segmentSupDerivNorm T' u v * ‖u - v‖ := by
  have h := (convex_segment u v).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := T) (f' := T') (C := segmentSupDerivNorm T' u v)
    (fun z hz ↦ (hT z (hseg hz)).hasFDerivWithinAt)
    (fun z hz ↦ norm_deriv_le_segmentSupDerivNorm_of_mem_segment hseg hT' hz)
    (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
  simpa only [norm_sub_rev] using h

/-- **Mean Value Theorem for Gâteaux-differentiable operators**: if the closed segment between `u`
and `v` lies in `U`, `T` has Gâteaux derivative `T' x` at every `x ∈ U`, and `T'` is continuous on
`U`, then `‖T u - T v‖ ≤ segmentSupDerivNorm T' u v * ‖u - v‖`. -/
theorem proposition_mvt_gateaux {U : Set X} {T : X → Y} {T' : X → (X →L[ℝ] Y)} {u v : X}
    (hseg : segment ℝ u v ⊆ U)
    (hT : ∀ x ∈ U, HasGateauxDerivAt T (T' x) x)
    (hT' : ContinuousOn T' U) :
    ‖T u - T v‖ ≤ segmentSupDerivNorm T' u v * ‖u - v‖ := by
  have h := (convex_segment u v).norm_image_sub_le_of_norm_hasGateauxDerivWithinAt_le
    (f := T) (f' := T') (C := segmentSupDerivNorm T' u v)
    (left_mem_segment ℝ u v) (right_mem_segment ℝ u v)
    (fun z hz ↦ (hT z (hseg hz)).hasGateauxDerivWithinAt (segment ℝ u v))
    (fun z hz ↦ norm_deriv_le_segmentSupDerivNorm_of_mem_segment hseg hT' hz)
  simpa only [norm_sub_rev] using h

/-- Open-domain `fderiv` formulation of the Mean Value Theorem for Fréchet-differentiable
operators: if `U` is open, `segment ℝ u v ⊆ U`, `T` is Fréchet differentiable on `U`, and
`fderiv ℝ T` is continuous on `U`, then
`‖T u - T v‖ ≤ segmentSupDerivNorm (fderiv ℝ T) u v * ‖u - v‖`. -/
theorem proposition_mvt_fderiv {U : Set X} {T : X → Y} {u v : X}
    (hU : IsOpen U) (hseg : segment ℝ u v ⊆ U)
    (hT : DifferentiableOn ℝ T U) (hT' : ContinuousOn (fderiv ℝ T) U) :
    ‖T u - T v‖ ≤ segmentSupDerivNorm (fderiv ℝ T) u v * ‖u - v‖ :=
  proposition_mvt_frechet hseg
    (fun x hx ↦ ((hT x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt) hT'

/-- Open-domain `gateauxDeriv` formulation of the Mean Value Theorem for Gâteaux-differentiable
operators: if `U` is open, `segment ℝ u v ⊆ U`, `T` is Gâteaux differentiable within `U` at every
`x ∈ U`, and `gateauxDeriv ℝ T` is continuous on `U`, then
`‖T u - T v‖ ≤ segmentSupDerivNorm (gateauxDeriv ℝ T) u v * ‖u - v‖`. -/
theorem proposition_mvt_gateauxDeriv {U : Set X} {T : X → Y} {u v : X}
    (hU : IsOpen U) (hseg : segment ℝ u v ⊆ U)
    (hT : ∀ x ∈ U, GateauxDifferentiableWithinAt ℝ T U x)
    (hT' : ContinuousOn (gateauxDeriv ℝ T) U) :
    ‖T u - T v‖ ≤ segmentSupDerivNorm (gateauxDeriv ℝ T) u v * ‖u - v‖ :=
  proposition_mvt_gateaux hseg
    (fun x hx ↦
      (((hT x hx).hasGateauxDerivWithinAt.hasGateauxDerivAt
        (hU.mem_nhds hx)).gateauxDifferentiableAt).hasGateauxDerivAt)
    hT'

/-! ### Lipschitz Criterion for Differentiable Operators -/

/-- **Lipschitz criterion for Fréchet-differentiable operators**: if `U` is convex, `T` has
continuous Fréchet derivative `T'` on `U`, and `‖T' x‖ ≤ M` for all `x ∈ U`, then
`‖T u - T v‖ ≤ M * ‖u - v‖` for all `u, v ∈ U` and `T` is Lipschitz on `U` with Lipschitz constant
`M.toNNReal`. -/
theorem lemma_lip_differentiable_frechet {U : Set X} {T : X → Y} {T' : X → (X →L[ℝ] Y)} {M : ℝ}
    (hU_conv : Convex ℝ U)
    (hT : ∀ x ∈ U, HasFDerivAt T (T' x) x)
    (hT' : ContinuousOn T' U)
    (hbound : ∀ x ∈ U, ‖T' x‖ ≤ M) :
    (∀ u ∈ U, ∀ v ∈ U, ‖T u - T v‖ ≤ M * ‖u - v‖) ∧ LipschitzOnWith M.toNNReal T U := by
  have hnorm : ∀ u ∈ U, ∀ v ∈ U, ‖T u - T v‖ ≤ M * ‖u - v‖ := by
    intro u hu v hv
    have hseg : segment ℝ u v ⊆ U := hU_conv.segment_subset hu hv
    have hmvt := proposition_mvt_frechet hseg hT hT'
    have hsup : segmentSupDerivNorm T' u v ≤ M := by
      apply segmentSupDerivNorm_le_of_forall
      intro θ hθ
      apply hbound
      apply hseg
      rw [segment_eq_image ℝ u v]
      exact mem_image_of_mem (fun t : ℝ ↦ (1 - t) • u + t • v) hθ
    exact hmvt.trans (mul_le_mul_of_nonneg_right hsup (norm_nonneg (u - v)))
  refine ⟨hnorm, lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg (T' u)).trans (hbound u hu)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM]
  exact hnorm u hu v hv

/-- **Lipschitz criterion for Gâteaux-differentiable operators**: if `U` is convex, `T` has
continuous Gâteaux derivative `T'` on `U`, and `‖T' x‖ ≤ M` for all `x ∈ U`, then
`‖T u - T v‖ ≤ M * ‖u - v‖` for all `u, v ∈ U` and `T` is Lipschitz on `U` with Lipschitz constant
`M.toNNReal`. -/
theorem lemma_lip_differentiable_gateaux {U : Set X} {T : X → Y} {T' : X → (X →L[ℝ] Y)} {M : ℝ}
    (hU_conv : Convex ℝ U)
    (hT : ∀ x ∈ U, HasGateauxDerivAt T (T' x) x)
    (hT' : ContinuousOn T' U)
    (hbound : ∀ x ∈ U, ‖T' x‖ ≤ M) :
    (∀ u ∈ U, ∀ v ∈ U, ‖T u - T v‖ ≤ M * ‖u - v‖) ∧ LipschitzOnWith M.toNNReal T U := by
  have hnorm : ∀ u ∈ U, ∀ v ∈ U, ‖T u - T v‖ ≤ M * ‖u - v‖ := by
    intro u hu v hv
    have hseg : segment ℝ u v ⊆ U := hU_conv.segment_subset hu hv
    have hmvt := proposition_mvt_gateaux hseg hT hT'
    have hsup : segmentSupDerivNorm T' u v ≤ M := by
      apply segmentSupDerivNorm_le_of_forall
      intro θ hθ
      apply hbound
      apply hseg
      rw [segment_eq_image ℝ u v]
      exact mem_image_of_mem (fun t : ℝ ↦ (1 - t) • u + t • v) hθ
    exact hmvt.trans (mul_le_mul_of_nonneg_right hsup (norm_nonneg (u - v)))
  refine ⟨hnorm, lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg (T' u)).trans (hbound u hu)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM]
  exact hnorm u hu v hv

/-- Open-convex `fderiv` formulation of the Lipschitz criterion: if `U` is open and convex, `T` is
Fréchet differentiable on `U` with continuous derivative `fderiv ℝ T` on `U`, and
`‖fderiv ℝ T x‖ ≤ M` for all `x ∈ U`, then `‖T u - T v‖ ≤ M * ‖u - v‖` on `U` and `T` is
`M.toNNReal`-Lipschitz on `U`. -/
theorem lemma_lip_differentiable_fderiv {U : Set X} {T : X → Y} {M : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hT : DifferentiableOn ℝ T U)
    (hT' : ContinuousOn (fderiv ℝ T) U)
    (hbound : ∀ x ∈ U, ‖fderiv ℝ T x‖ ≤ M) :
    (∀ u ∈ U, ∀ v ∈ U, ‖T u - T v‖ ≤ M * ‖u - v‖) ∧ LipschitzOnWith M.toNNReal T U :=
  lemma_lip_differentiable_frechet hU_conv
    (fun x hx ↦ ((hT x hx).differentiableAt (hU_open.mem_nhds hx)).hasFDerivAt)
    hT' hbound

/-- Open-convex `gateauxDeriv` formulation of the Lipschitz criterion: if `U` is open and convex,
`T` is Gâteaux differentiable within `U` at every `x ∈ U` with continuous derivative
`gateauxDeriv ℝ T` on `U`, and `‖gateauxDeriv ℝ T x‖ ≤ M` for all `x ∈ U`, then
`‖T u - T v‖ ≤ M * ‖u - v‖` on `U` and `T` is `M.toNNReal`-Lipschitz on `U`. -/
theorem lemma_lip_differentiable_gateauxDeriv {U : Set X} {T : X → Y} {M : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hT : ∀ x ∈ U, GateauxDifferentiableWithinAt ℝ T U x)
    (hT' : ContinuousOn (gateauxDeriv ℝ T) U)
    (hbound : ∀ x ∈ U, ‖gateauxDeriv ℝ T x‖ ≤ M) :
    (∀ u ∈ U, ∀ v ∈ U, ‖T u - T v‖ ≤ M * ‖u - v‖) ∧ LipschitzOnWith M.toNNReal T U :=
  lemma_lip_differentiable_gateaux hU_conv
    (fun x hx ↦
      (((hT x hx).hasGateauxDerivWithinAt.hasGateauxDerivAt
        (hU_open.mem_nhds hx)).gateauxDifferentiableAt).hasGateauxDerivAt)
    hT' hbound

end SegmentSupDerivNorm

/-! ### Intended-Domain Sanity Check on `C([0, 1], ℝ)` -/

section IntendedDomainSanityCheck

/-- Nonlinear pointwise-squaring operator `f ↦ f * f` on the infinite-dimensional real Banach
space `C(Set.Icc (0 : ℝ) 1, ℝ)` of continuous functions on `[0, 1]`. -/
def unitIntervalSquareOp (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  f * f

@[simp]
theorem unitIntervalSquareOp_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalSquareOp f t = f t * f t := by
  rfl

/-- Continuous linear Fréchet derivative `h ↦ 2 • (f * h)` of `unitIntervalSquareOp` at `f`. -/
noncomputable def unitIntervalSquareOpDeriv (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  f • ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) +
    f • ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ)

@[simp]
theorem unitIntervalSquareOpDeriv_apply (f h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    unitIntervalSquareOpDeriv f h = f * h + f * h := by
  rfl

/-- `unitIntervalSquareOp` is genuinely nonlinear (not additive) on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem unitIntervalSquareOp_not_additive :
    ∃ f g : C(Set.Icc (0 : ℝ) 1, ℝ),
      unitIntervalSquareOp (f + g) ≠ unitIntervalSquareOp f + unitIntervalSquareOp g := by
  refine ⟨1, 1, ?_⟩
  intro h
  have h0 := congrArg (fun φ : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ φ ⟨0, left_mem_Icc.mpr zero_le_one⟩) h
  simp only [unitIntervalSquareOp_apply, ContinuousMap.add_apply, ContinuousMap.one_apply] at h0
  norm_num at h0

/-- `unitIntervalSquareOp` has Fréchet derivative `unitIntervalSquareOpDeriv f` at every
`f : C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem hasFDerivAt_unitIntervalSquareOp (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    HasFDerivAt unitIntervalSquareOp (unitIntervalSquareOpDeriv f) f :=
  (hasFDerivAt_id f).mul (hasFDerivAt_id f)

/-- `unitIntervalSquareOp` has Gâteaux derivative `unitIntervalSquareOpDeriv f` at every
`f : C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem hasGateauxDerivAt_unitIntervalSquareOp (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    HasGateauxDerivAt unitIntervalSquareOp (unitIntervalSquareOpDeriv f) f :=
  frechet_implies_gateaux (hasFDerivAt_unitIntervalSquareOp f)

/-- The derivative map `unitIntervalSquareOpDeriv` is continuous on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem continuous_unitIntervalSquareOpDeriv :
    Continuous unitIntervalSquareOpDeriv := by
  let L := ContinuousLinearMap.mul ℝ C(Set.Icc (0 : ℝ) 1, ℝ)
  have heq : unitIntervalSquareOpDeriv = fun f ↦ L f + L f := by
    ext f h
    simp [L, unitIntervalSquareOpDeriv_apply]
  rw [heq]
  exact L.continuous.add L.continuous

/-- Operator-norm bound `‖unitIntervalSquareOpDeriv f‖ ≤ 2 * ‖f‖` on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem norm_unitIntervalSquareOpDeriv_le (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖unitIntervalSquareOpDeriv f‖ ≤ 2 * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [unitIntervalSquareOpDeriv_apply]
  calc
    ‖f * h + f * h‖ ≤ ‖f * h‖ + ‖f * h‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖h‖ + ‖f‖ * ‖h‖ := add_le_add (norm_mul_le f h) (norm_mul_le f h)
    _ = 2 * ‖f‖ * ‖h‖ := by ring

/-- Concrete non-vacuous instantiation on the nonempty open convex ball `Metric.ball 0 r`
(`0 < r`) in the infinite-dimensional Banach space `C(Set.Icc (0 : ℝ) 1, ℝ)`: the nonlinear
operator `unitIntervalSquareOp` satisfies all hypotheses of both the Fréchet and Gâteaux Lipschitz
criteria with derivative bound `2 * r`, hence satisfies `‖f² - g²‖ ≤ (2 * r) * ‖f - g‖` and
`LipschitzOnWith (2 * r).toNNReal` on `Metric.ball 0 r`. -/
theorem unitIntervalSquareOp_lipschitzOn_ball {r : ℝ} (hr : 0 < r) :
    (Metric.ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r).Nonempty ∧
      IsOpen (Metric.ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r) ∧
      Convex ℝ (Metric.ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r) ∧
      (∀ u ∈ Metric.ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r,
        ∀ v ∈ Metric.ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r,
          ‖unitIntervalSquareOp u - unitIntervalSquareOp v‖ ≤ (2 * r) * ‖u - v‖) ∧
      LipschitzOnWith (2 * r).toNNReal unitIntervalSquareOp
        (Metric.ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r) := by
  have hbound : ∀ f ∈ Metric.ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r,
      ‖unitIntervalSquareOpDeriv f‖ ≤ 2 * r := by
    intro f hf
    rw [mem_ball_zero_iff] at hf
    exact (norm_unitIntervalSquareOpDeriv_le f).trans (by linarith)
  have hlip := lemma_lip_differentiable_gateaux
    (convex_ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) r)
    (fun f _ ↦ hasGateauxDerivAt_unitIntervalSquareOp f)
    continuous_unitIntervalSquareOpDeriv.continuousOn
    hbound
  exact ⟨Metric.nonempty_ball.mpr hr, Metric.isOpen_ball, convex_ball 0 r, hlip.1, hlip.2⟩

/-- Sharpness of the bounded-domain hypothesis: `unitIntervalSquareOp` is not globally Lipschitz
on `C(Set.Icc (0 : ℝ) 1, ℝ)` for any constant `K`. -/
theorem not_lipschitzWith_unitIntervalSquareOp (K : ℝ≥0) :
    ¬ LipschitzWith K unitIntervalSquareOp := by
  intro hlip
  let c : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ ((K : ℝ) + 1)
  have hdist := hlip.dist_le_mul c 0
  have t0 : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hnorm_sq : ‖unitIntervalSquareOp c - unitIntervalSquareOp 0‖ ≥ ((K : ℝ) + 1) ^ 2 := by
    have hev :=
      ContinuousMap.norm_coe_le_norm (unitIntervalSquareOp c - unitIntervalSquareOp 0) t0
    have hval : ‖(unitIntervalSquareOp c - unitIntervalSquareOp 0) t0‖ = ((K : ℝ) + 1) ^ 2 := by
      simp [unitIntervalSquareOp, c, sq]
    linarith
  have hnorm_c : ‖c - 0‖ ≤ (K : ℝ) + 1 := by
    rw [sub_zero]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun _ ↦ ?_
    have hpos : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
    simp [c, abs_of_nonneg hpos]
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have hK : (K : ℝ) * ‖c - 0‖ ≤ (K : ℝ) * ((K : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hnorm_c K.coe_nonneg
  nlinarith [K.coe_nonneg]

end IntendedDomainSanityCheck

end Papers.arxiv_2310_01618
