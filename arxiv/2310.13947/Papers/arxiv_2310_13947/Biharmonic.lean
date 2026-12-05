module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi'an Li, Jinran Wu, Yujia Huang, Zhe Ding,
   Xin Tai, Liang Liu, You-Gan Wang, "Augmented physics informed extreme learning machine to
   solve the biharmonic equations via Fourier expansions", arXiv:2310.13947,
   https://arxiv.org/abs/2310.13947. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_13947/README.md.
-/

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Biharmonic Equations, Boundary Value Problems, and Ridge-Atom Calculus

Formalizes the fourth-order biharmonic PDE setup, Dirichlet and Navier boundary conditions,
rectangular-box uniqueness, ridge-atom differential formulas, and the relative $L^2$ error metric
(`REL`) from Sections 1 and 4 of Xi'an Li et al.,
*Augmented physics informed extreme learning machine to solve the biharmonic equations via Fourier
expansions* (`arXiv:2310.13947`).

## Main declarations

- `Papers.arxiv_2310_13947.biharmonic_eq_iteratedLaplacian_two`,
  `Papers.arxiv_2310_13947.biharmonic_eq_sum_diag_add_offDiag`: equivalence between
  `TauCeti.PDE.biharmonic` and `InnerProductSpace.iteratedLaplacian 2`, and split fourth-order
  coordinate expansion into pure fourth-order diagonal terms and mixed second-order terms.
- `Papers.arxiv_2310_13947.laplacian_add_at`,
  `Papers.arxiv_2310_13947.laplacian_sub_at`,
  `Papers.arxiv_2310_13947.laplacian_const_smul_at`,
  `Papers.arxiv_2310_13947.laplacian_const_mul_at`,
  `Papers.arxiv_2310_13947.laplacian_sum_at`,
  `Papers.arxiv_2310_13947.laplacian_linearComb_at`,
  `Papers.arxiv_2310_13947.biharmonic_add_at`,
  `Papers.arxiv_2310_13947.biharmonic_sub_at`,
  `Papers.arxiv_2310_13947.biharmonic_const_smul_at`,
  `Papers.arxiv_2310_13947.biharmonic_const_mul_at`,
  `Papers.arxiv_2310_13947.biharmonic_sum_at`,
  `Papers.arxiv_2310_13947.biharmonic_linearComb_at`: pointwise linearity of `Δ` and `Δ²` on
  finite linear combinations of smooth basis functions.
- `Papers.arxiv_2310_13947.partialDeriv_ridgeAtom`,
  `Papers.arxiv_2310_13947.partialDeriv_partialDeriv_ridgeAtom`,
  `Papers.arxiv_2310_13947.laplacian_ridgeAtom`,
  `Papers.arxiv_2310_13947.fourthGrad_ridgeAtom`,
  `Papers.arxiv_2310_13947.fourthGrad_ridgeAtom_diag_pair`,
  `Papers.arxiv_2310_13947.biharmonic_ridgeAtom`,
  `Papers.arxiv_2310_13947.biharmonic_ridgeAtom_diag_add_offDiag`: exact coordinate,
  Laplacian, and biharmonic chain rules for ridge atoms `x ↦ σ (⟪w, x⟫_ℝ + b)`.
- `Papers.arxiv_2310_13947.normalDeriv`,
  `Papers.arxiv_2310_13947.SolvesBiharmonicDirichlet`,
  `Papers.arxiv_2310_13947.SolvesBiharmonicNavier`,
  `Papers.arxiv_2310_13947.boxOuterNormal`: outward normal derivative, Dirichlet and Navier
  boundary value problems, and canonical outward unit normal on rectangular boxes.
- `Papers.arxiv_2310_13947.biharmonicDirichlet_unique_on_euclideanBox`,
  `Papers.arxiv_2310_13947.eq_zero_on_euclideanBox_of_laplacian_eq_zero`,
  `Papers.arxiv_2310_13947.biharmonicNavier_unique_on_euclideanBox`: uniqueness of classical
  solutions to the biharmonic Dirichlet and Navier problems on `d`-dimensional rectangular boxes.
- `Papers.arxiv_2310_13947.relL2Error`: discrete relative $L^2$ error metric (`REL`), basic
  norm characterization, zero-characterization, scaling invariance, and bounds.
- `Papers.arxiv_2310_13947.witness_dirichlet_and_navier`: nontrivial 2D polynomial witness
  satisfying both Dirichlet and Navier biharmonic BVPs on `(-1, 1) × (-1, 1)`.

## Source correspondence

- `FELM2Biharmonic.tex` (Section 1, equations `(1)`–`(3)`, and
  Section 4.1, definition of `REL`):
  - Biharmonic operator split expansion:
    `biharmonic_eq_sum_diag_add_offDiag`.
  - Outward normal derivative and Dirichlet BVP:
    `normalDeriv`, `SolvesBiharmonicDirichlet`, `boxOuterNormal`,
    `biharmonicDirichlet_unique_on_euclideanBox`.
  - Navier BVP: `SolvesBiharmonicNavier`,
    `biharmonicNavier_unique_on_euclideanBox`.
  - Relative $L^2$ error metric (`REL`): `relL2Error`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_13947

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis Set TopologicalSpace
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Split Fourth-Order Expansion and Linearity of `Δ` and `Δ²` -/

section ExpansionAndLinearity

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `PDE.biharmonic` coincides identically with `InnerProductSpace.iteratedLaplacian 2`. -/
theorem biharmonic_eq_iteratedLaplacian_two (u : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    PDE.biharmonic u x = iteratedLaplacian 2 u x := by
  rw [PDE.biharmonic_apply, iteratedLaplacian_succ, iteratedLaplacian_one]

/-- Split fourth-order coordinate expansion of the biharmonic operator for `C⁴` functions:
`Δ² u x = ∑ i, ∂_i^4 u x + ∑ i, ∑ j ≠ i, ∂_i^2 ∂_j^2 u x`. -/
theorem biharmonic_eq_sum_diag_add_offDiag {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 4 u x) :
    PDE.biharmonic u x =
      (∑ i : Fin d, PDE.fourthGrad u x i i i i) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· ≠ i),
          PDE.fourthGrad u x i i j j := by
  rw [PDE.biharmonic_eq_sum_fourthGrad hu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilter : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
    ext j
    simp [Finset.mem_erase]
  rw [← hfilter, Finset.add_sum_erase Finset.univ
    (fun j ↦ PDE.fourthGrad u x i i j j) (Finset.mem_univ i)]

/-- Pointwise additivity of `Δ` for `C²` functions at `x`. -/
theorem laplacian_add_at {u v : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Δ (fun y ↦ u y + v y) x = Δ u x + Δ v x :=
  (iteratedLaplacian_add_nhds (m := 1) (by simpa using hu) (by simpa using hv)).self_of_nhds

/-- Pointwise subtraction of `Δ` for `C²` functions at `x`. -/
theorem laplacian_sub_at {u v : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Δ (fun y ↦ u y - v y) x = Δ u x - Δ v x :=
  (iteratedLaplacian_sub_nhds (m := 1) (by simpa using hu) (by simpa using hv)).self_of_nhds

/-- Pointwise scalar homogeneity of `Δ` for `C²` functions at `x`. -/
theorem laplacian_const_smul_at {u : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y ↦ c • u y) x = c • Δ u x :=
  (iteratedLaplacian_smul_nhds (m := 1) c (by simpa using hu)).self_of_nhds

/-- Pointwise scalar multiplication of `Δ` for real-valued `C²` functions at `x`. -/
theorem laplacian_const_mul_at {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y ↦ c * u y) x = c * Δ u x :=
  laplacian_const_smul_at c hu

/-- Pointwise linearity of `Δ` over finite sums of `C²` functions at `x`. -/
theorem laplacian_sum_at {ι : Type*} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ s, ContDiffAt ℝ 2 (u k) x) :
    Δ (fun y ↦ ∑ k ∈ s, u k y) x = ∑ k ∈ s, Δ (u k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (laplacian_const (c := (0 : F))) x
  | @insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ 2 (u a) x := hu a (Finset.mem_insert_self a s)
    have hs_cd : ∀ k ∈ s, ContDiffAt ℝ 2 (u k) x := fun k hk ↦
      hu k (Finset.mem_insert_of_mem hk)
    have hsum_cd : ContDiffAt ℝ 2 (fun y ↦ ∑ k ∈ s, u k y) x :=
      ContDiffAt.sum fun k hk ↦ hs_cd k hk
    have hfun : (fun y ↦ ∑ k ∈ insert a s, u k y) =
        fun y ↦ u a y + ∑ k ∈ s, u k y := funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, laplacian_add_at ha_cd hsum_cd, ih hs_cd, Finset.sum_insert ha]

/-- Pointwise linearity of `Δ` on finite real linear combinations of `C²` functions. -/
theorem laplacian_linearComb_at {ι : Type*} (s : Finset ι) (β : ι → ℝ)
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ s, ContDiffAt ℝ 2 (u k) x) :
    Δ (fun y ↦ ∑ k ∈ s, β k * u k y) x = ∑ k ∈ s, β k * Δ (u k) x := by
  rw [laplacian_sum_at s fun k hk ↦ (contDiffAt_const.mul (hu k hk))]
  exact Finset.sum_congr rfl fun k hk ↦ laplacian_const_mul_at (β k) (hu k hk)

/-- Pointwise additivity of `PDE.biharmonic` for `C⁴` functions at `x`. -/
theorem biharmonic_add_at {u v : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 4 u x) (hv : ContDiffAt ℝ 4 v x) :
    PDE.biharmonic (fun y ↦ u y + v y) x =
      PDE.biharmonic u x + PDE.biharmonic v x := by
  rw [biharmonic_eq_iteratedLaplacian_two, biharmonic_eq_iteratedLaplacian_two,
    biharmonic_eq_iteratedLaplacian_two]
  exact (iteratedLaplacian_add_nhds (m := 2) (by simpa using hu) (by simpa using hv)).self_of_nhds

/-- Pointwise subtraction of `PDE.biharmonic` for `C⁴` functions at `x`. -/
theorem biharmonic_sub_at {u v : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 4 u x) (hv : ContDiffAt ℝ 4 v x) :
    PDE.biharmonic (fun y ↦ u y - v y) x =
      PDE.biharmonic u x - PDE.biharmonic v x := by
  rw [biharmonic_eq_iteratedLaplacian_two, biharmonic_eq_iteratedLaplacian_two,
    biharmonic_eq_iteratedLaplacian_two]
  exact (iteratedLaplacian_sub_nhds (m := 2) (by simpa using hu) (by simpa using hv)).self_of_nhds

/-- Pointwise scalar homogeneity of `PDE.biharmonic` for `C⁴` functions at `x`. -/
theorem biharmonic_const_smul_at {u : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : ContDiffAt ℝ 4 u x) :
    PDE.biharmonic (fun y ↦ c • u y) x = c • PDE.biharmonic u x := by
  rw [biharmonic_eq_iteratedLaplacian_two, biharmonic_eq_iteratedLaplacian_two]
  exact (iteratedLaplacian_smul_nhds (m := 2) c (by simpa using hu)).self_of_nhds

/-- Pointwise scalar multiplication of `PDE.biharmonic` for real-valued `C⁴` functions
at `x`. -/
theorem biharmonic_const_mul_at {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : ContDiffAt ℝ 4 u x) :
    PDE.biharmonic (fun y ↦ c * u y) x = c * PDE.biharmonic u x :=
  biharmonic_const_smul_at c hu

/-- Pointwise linearity of `PDE.biharmonic` over finite sums of `C⁴` functions at `x`. -/
theorem biharmonic_sum_at {ι : Type*} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ s, ContDiffAt ℝ 4 (u k) x) :
    PDE.biharmonic (fun y ↦ ∑ k ∈ s, u k y) x =
      ∑ k ∈ s, PDE.biharmonic (u k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact PDE.biharmonic_const (0 : F) x
  | @insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ 4 (u a) x := hu a (Finset.mem_insert_self a s)
    have hs_cd : ∀ k ∈ s, ContDiffAt ℝ 4 (u k) x := fun k hk ↦
      hu k (Finset.mem_insert_of_mem hk)
    have hsum_cd : ContDiffAt ℝ 4 (fun y ↦ ∑ k ∈ s, u k y) x :=
      ContDiffAt.sum fun k hk ↦ hs_cd k hk
    have hfun : (fun y ↦ ∑ k ∈ insert a s, u k y) =
        fun y ↦ u a y + ∑ k ∈ s, u k y := funext fun _ ↦ Finset.sum_insert ha
    rw [hfun, biharmonic_add_at ha_cd hsum_cd, ih hs_cd, Finset.sum_insert ha]

/-- Pointwise linearity of `PDE.biharmonic` on finite real linear combinations of `C⁴`
functions. -/
theorem biharmonic_linearComb_at {ι : Type*} (s : Finset ι) (β : ι → ℝ)
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ s, ContDiffAt ℝ 4 (u k) x) :
    PDE.biharmonic (fun y ↦ ∑ k ∈ s, β k * u k y) x =
      ∑ k ∈ s, β k * PDE.biharmonic (u k) x := by
  rw [biharmonic_sum_at s fun k hk ↦ (contDiffAt_const.mul (hu k hk))]
  exact Finset.sum_congr rfl fun k hk ↦ biharmonic_const_mul_at (β k) (hu k hk)

end ExpansionAndLinearity

/-! ### 2. Ridge-Atom Differential Calculus -/

section RidgeAtoms

variable {d : ℕ}

/-- A ridge atom `y ↦ σ (⟪w, y⟫_ℝ + b)` is differentiable at `x` whenever `σ` is differentiable
at `⟪w, x⟫_ℝ + b`. -/
theorem differentiableAt_ridgeAtom {σ : ℝ → ℝ} {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hσ : DifferentiableAt ℝ σ (⟪w, x⟫_ℝ + b)) :
    DifferentiableAt ℝ (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x :=
  hσ.comp x ((innerSL ℝ w).differentiableAt.add (differentiableAt_const b))

/-- Local `ContDiffAt` regularity of a ridge atom `y ↦ σ (⟪w, y⟫_ℝ + b)`. -/
theorem contDiffAt_ridgeAtom {n : WithTop ℕ∞} {σ : ℝ → ℝ}
    {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ} (hσ : ContDiffAt ℝ n σ (⟪w, x⟫_ℝ + b)) :
    ContDiffAt ℝ n (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x :=
  hσ.comp x ((innerSL ℝ w).contDiff.add contDiff_const).contDiffAt

/-- Global `ContDiff` regularity of a ridge atom `y ↦ σ (⟪w, y⟫_ℝ + b)`. -/
theorem contDiff_ridgeAtom {n : WithTop ℕ∞} {σ : ℝ → ℝ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (hσ : ContDiff ℝ n σ) : ContDiff ℝ n (fun y ↦ σ (⟪w, y⟫_ℝ + b)) :=
  hσ.comp ((innerSL ℝ w).contDiff.add contDiff_const)

/-- First coordinate partial derivative of a ridge atom:
`∂_j (σ (⟪w, ·⟫ + b)) x = σ'(⟪w, x⟫ + b) * w j`. -/
theorem partialDeriv_ridgeAtom {σ : ℝ → ℝ} {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (j : Fin d) (hσ : DifferentiableAt ℝ σ (⟪w, x⟫_ℝ + b)) :
    PDE.partialDeriv j (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x =
      deriv σ (⟪w, x⟫_ℝ + b) * w j := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) (innerSL ℝ w) x :=
    (hasFDerivAt_add_const_iff b).mpr (innerSL ℝ w).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ σ (⟪w, y⟫_ℝ + b))
      (deriv σ (⟪w, x⟫_ℝ + b) • innerSL ℝ w) x :=
    hσ.hasDerivAt.comp_hasFDerivAt x hlin
  rw [PDE.partialDeriv_apply, hcomp.fderiv, smul_apply,
    innerSL_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private lemma partialDeriv_ridge_nhds {σ : ℝ → ℝ} {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hσ : ContDiffAt ℝ 1 σ (⟪w, x⟫_ℝ + b)) (j : Fin d) :
    PDE.partialDeriv j (fun y ↦ σ (⟪w, y⟫_ℝ + b)) =ᶠ[𝓝 x]
      fun y ↦ w j • deriv σ (⟪w, y⟫_ℝ + b) := by
  have hℓ : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) :=
    (innerSL ℝ w).continuous.add continuous_const
  have hev : ∀ᶠ t in 𝓝 (⟪w, x⟫_ℝ + b), DifferentiableAt ℝ σ t :=
    (hσ.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
  filter_upwards [hℓ.continuousAt.eventually hev] with y hy
  rw [partialDeriv_ridgeAtom j hy, smul_eq_mul, mul_comm]

/-- Second coordinate partial derivative of a ridge atom:
`∂_i ∂_j (σ (⟪w, ·⟫ + b)) x = σ''(⟪w, x⟫ + b) * w i * w j`. -/
theorem partialDeriv_partialDeriv_ridgeAtom {σ : ℝ → ℝ}
    {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ} (i j : Fin d)
    (hσ : ContDiffAt ℝ 2 σ (⟪w, x⟫_ℝ + b)) :
    PDE.partialDeriv i (PDE.partialDeriv j (fun y ↦ σ (⟪w, y⟫_ℝ + b))) x =
      iteratedDeriv 2 σ (⟪w, x⟫_ℝ + b) * w i * w j := by
  have hσ1 : ContDiffAt ℝ 1 σ (⟪w, x⟫_ℝ + b) := hσ.of_le (by norm_num)
  have hσ' : DifferentiableAt ℝ (deriv σ) (⟪w, x⟫_ℝ + b) :=
    (hσ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [PDE.partialDeriv_congr_nhds i (partialDeriv_ridge_nhds hσ1 j),
    PDE.partialDeriv_const_smul i (w j) (differentiableAt_ridgeAtom hσ'),
    partialDeriv_ridgeAtom i hσ', smul_eq_mul,
    show deriv (deriv σ) (⟪w, x⟫_ℝ + b) = iteratedDeriv 2 σ (⟪w, x⟫_ℝ + b) by
      rw [← iteratedDeriv_one (f := σ), ← iteratedDeriv_succ]]
  ring

/-- Laplacian of a ridge atom:
`Δ (σ (⟪w, ·⟫ + b)) x = (∑ i, (w i) ^ 2) * σ''(⟪w, x⟫ + b)`. -/
theorem laplacian_ridgeAtom {σ : ℝ → ℝ} {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (⟪w, x⟫_ℝ + b)) :
    Δ (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x =
      (∑ i : Fin d, (w i) ^ 2) * iteratedDeriv 2 σ (⟪w, x⟫_ℝ + b) := by
  rw [PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt (contDiffAt_ridgeAtom hσ)]
  have hterm : ∀ i : Fin d,
      PDE.partialDeriv i (PDE.partialDeriv i (fun y ↦ σ (⟪w, y⟫_ℝ + b))) x =
        (w i) ^ 2 * iteratedDeriv 2 σ (⟪w, x⟫_ℝ + b) := fun i ↦ by
    rw [partialDeriv_partialDeriv_ridgeAtom i i hσ]
    ring
  simp_rw [hterm, ← Finset.sum_mul]

/-- Fourth-order partial derivative tensor of a ridge atom:
`∂_i ∂_j ∂_k ∂_l (σ (⟪w, ·⟫ + b)) x = σ''''(⟪w, x⟫ + b) * w i * w j * w k * w l`. -/
theorem fourthGrad_ridgeAtom {σ : ℝ → ℝ} {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (i j k l : Fin d) (hσ : ContDiffAt ℝ 4 σ (⟪w, x⟫_ℝ + b)) :
    PDE.fourthGrad (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x i j k l =
      iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b) * w i * w j * w k * w l := by
  have hℓ : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b) :=
    (innerSL ℝ w).continuous.add continuous_const
  have hev : ∀ᶠ t in 𝓝 (⟪w, x⟫_ℝ + b), ContDiffAt ℝ 2 σ t :=
    ((hσ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).eventually (by simp))
  have h2_nhds : PDE.partialDeriv k
      (PDE.partialDeriv l (fun y ↦ σ (⟪w, y⟫_ℝ + b))) =ᶠ[𝓝 x]
        fun y ↦ (w k * w l) • iteratedDeriv 2 σ (⟪w, y⟫_ℝ + b) := by
    filter_upwards [hℓ.continuousAt.eventually hev] with y hy
    rw [partialDeriv_partialDeriv_ridgeAtom k l hy, smul_eq_mul]
    ring
  have hσ2 : ContDiffAt ℝ 2 (iteratedDeriv 2 σ) (⟪w, x⟫_ℝ + b) := by
    have hdd : ContDiffAt ℝ 2 (deriv (deriv σ)) (⟪w, x⟫_ℝ + b) :=
      (hσ.derivWithin (m := 3) (by norm_num)).derivWithin (m := 2) (by norm_num)
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hdd
  have hσ2_nhds : ∀ᶠ t in 𝓝 (⟪w, x⟫_ℝ + b), ContDiffAt ℝ 1 (iteratedDeriv 2 σ) t :=
    ((hσ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp))
  have h3_nhds : PDE.partialDeriv j (PDE.partialDeriv k
      (PDE.partialDeriv l (fun y ↦ σ (⟪w, y⟫_ℝ + b)))) =ᶠ[𝓝 x]
        fun y ↦ (w k * w l) •
          PDE.partialDeriv j (fun z ↦ iteratedDeriv 2 σ (⟪w, z⟫_ℝ + b)) y := by
    filter_upwards [h2_nhds.eventually_nhds, hℓ.continuousAt.eventually hσ2_nhds] with y hy hσ2y
    rw [PDE.partialDeriv_congr_nhds j hy]
    exact PDE.partialDeriv_const_smul j (w k * w l)
      (differentiableAt_ridgeAtom (hσ2y.differentiableAt one_ne_zero))
  have hdiff_j : DifferentiableAt ℝ
      (PDE.partialDeriv j (fun z ↦ iteratedDeriv 2 σ (⟪w, z⟫_ℝ + b))) x :=
    (PDE.ContDiffAt.partialDeriv (contDiffAt_ridgeAtom hσ2) (m := 1)
      (by norm_num) j).differentiableAt one_ne_zero
  rw [PDE.fourthGrad_apply, PDE.partialDeriv_congr_nhds i h3_nhds,
    PDE.partialDeriv_const_smul i (w k * w l) hdiff_j,
    partialDeriv_partialDeriv_ridgeAtom i j hσ2, smul_eq_mul]
  have hiter : iteratedDeriv 2 (iteratedDeriv 2 σ) (⟪w, x⟫_ℝ + b) =
      iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b) := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      show 2 + 2 = 4 by norm_num, ← iteratedDeriv_eq_iterate]
  rw [hiter]
  ring

/-- Paired diagonal fourth-order derivative of a ridge atom:
`∂_i^2 ∂_j^2 (σ (⟪w, ·⟫ + b)) x = σ''''(⟪w, x⟫ + b) * (w i) ^ 2 * (w j) ^ 2`. -/
theorem fourthGrad_ridgeAtom_diag_pair {σ : ℝ → ℝ} {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (i j : Fin d) (hσ : ContDiffAt ℝ 4 σ (⟪w, x⟫_ℝ + b)) :
    PDE.fourthGrad (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x i i j j =
      iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b) * (w i) ^ 2 * (w j) ^ 2 := by
  rw [fourthGrad_ridgeAtom i i j j hσ]
  ring

/-- Biharmonic operator applied to a ridge atom:
`Δ² (σ (⟪w, ·⟫ + b)) x = (∑ i, (w i) ^ 2) ^ 2 * σ''''(⟪w, x⟫ + b)`. -/
theorem biharmonic_ridgeAtom {σ : ℝ → ℝ} {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (hσ : ContDiffAt ℝ 4 σ (⟪w, x⟫_ℝ + b)) :
    PDE.biharmonic (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x =
      (∑ i : Fin d, (w i) ^ 2) ^ 2 * iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b) := by
  rw [PDE.biharmonic_eq_sum_fourthGrad (contDiffAt_ridgeAtom hσ)]
  have hterm : ∀ i j : Fin d,
      PDE.fourthGrad (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x i i j j =
        (w i) ^ 2 * ((w j) ^ 2 * iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b)) := fun i j ↦ by
    rw [fourthGrad_ridgeAtom_diag_pair i j hσ]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  ring

/-- Split diagonal + off-diagonal form of `Δ²` on a ridge atom, matching the matrix decomposition
`H_B + ∑_{i ≠ j} H_{ij}` in the FPIELM system:
`Δ² (σ (⟪w, ·⟫ + b)) x = ((∑ i, (w i) ^ 4) + ∑ i, ∑ j ≠ i, (w i) ^ 2 * (w j) ^ 2) * σ''''`. -/
theorem biharmonic_ridgeAtom_diag_add_offDiag {σ : ℝ → ℝ}
    {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ} (hσ : ContDiffAt ℝ 4 σ (⟪w, x⟫_ℝ + b)) :
    PDE.biharmonic (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x =
      ((∑ i : Fin d, (w i) ^ 4) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· ≠ i), (w i) ^ 2 * (w j) ^ 2) *
        iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b) := by
  rw [biharmonic_eq_sum_diag_add_offDiag (contDiffAt_ridgeAtom hσ)]
  have hdiag : ∀ i : Fin d,
      PDE.fourthGrad (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x i i i i =
        (w i) ^ 4 * iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b) := fun i ↦ by
    rw [fourthGrad_ridgeAtom_diag_pair i i hσ]
    ring
  have hoff : ∀ i j : Fin d,
      PDE.fourthGrad (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x i i j j =
        (w i) ^ 2 * (w j) ^ 2 * iteratedDeriv 4 σ (⟪w, x⟫_ℝ + b) := fun i j ↦ by
    rw [fourthGrad_ridgeAtom_diag_pair i j hσ]
    ring
  simp_rw [hdiag, hoff, ← Finset.sum_mul, ← add_mul]

end RidgeAtoms

/-! ### 3. Outward Normal Derivative, Biharmonic BVPs, and Rectangular-Box Uniqueness -/

section BoundaryValueProblems

variable {d : ℕ}

/-- Outward normal directional derivative `∂u / ∂n(x) = ⟪∇ u(x), n(x)⟫` along a vector field
`n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
def normalDeriv (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪PDE.spatialGrad u x, n x⟫_ℝ

theorem normalDeriv_def (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv u n x = ⟪PDE.spatialGrad u x, n x⟫_ℝ := rfl

@[simp, grind =]
theorem normalDeriv_apply (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv u n x = ⟪PDE.spatialGrad u x, n x⟫_ℝ := rfl

/-- `normalDeriv u n x` equals the Fréchet directional derivative `fderiv ℝ u x (n x)`. -/
theorem normalDeriv_eq_fderiv (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv u n x = fderiv ℝ u x (n x) := by
  rw [normalDeriv_apply, PDE.spatialGrad_eq_gradient, inner_gradient_left]

/-- Coordinate expansion of the normal derivative: `∂u / ∂n = ∑ i, (∂_i u) * n_i`. -/
theorem normalDeriv_eq_sum (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv u n x = ∑ i : Fin d, PDE.partialDeriv i u x * n x i := by
  rw [normalDeriv_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PDE.spatialGrad_apply, mul_comm]

theorem normalDeriv_zero (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv (0 : EuclideanSpace ℝ (Fin d) → ℝ) n x = 0 := by
  rw [normalDeriv_eq_fderiv]
  simp

theorem normalDeriv_const (c : ℝ) (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv (fun _ ↦ c) n x = 0 := by
  rw [normalDeriv_eq_fderiv, fderiv_const_apply]
  simp

theorem normalDeriv_add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    normalDeriv (fun y ↦ u y + v y) n x = normalDeriv u n x + normalDeriv v n x := by
  simp only [normalDeriv_eq_fderiv, fderiv_fun_add hu hv, add_apply]

theorem normalDeriv_sub {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    normalDeriv (fun y ↦ u y - v y) n x = normalDeriv u n x - normalDeriv v n x := by
  simp only [normalDeriv_eq_fderiv, fderiv_fun_sub hu hv, sub_apply]

theorem normalDeriv_const_mul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    normalDeriv (fun y ↦ c * u y) n x = c * normalDeriv u n x := by
  simp only [normalDeriv_eq_fderiv, fderiv_const_mul hu, smul_apply, smul_eq_mul]

theorem normalDeriv_sum {ι : Type*} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ s, DifferentiableAt ℝ (u k) x) :
    normalDeriv (fun y ↦ ∑ k ∈ s, u k y) n x = ∑ k ∈ s, normalDeriv (u k) n x := by
  simp only [normalDeriv_eq_fderiv, fderiv_fun_sum hu, sum_apply]

theorem normalDeriv_linearComb {ι : Type*} (s : Finset ι) (β : ι → ℝ)
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ s, DifferentiableAt ℝ (u k) x) :
    normalDeriv (fun y ↦ ∑ k ∈ s, β k * u k y) n x =
      ∑ k ∈ s, β k * normalDeriv (u k) n x := by
  rw [normalDeriv_sum s n fun k hk ↦ (hu k hk).const_mul (β k)]
  exact Finset.sum_congr rfl fun k hk ↦ normalDeriv_const_mul n (β k) (hu k hk)

/-- Normal derivative of a ridge atom `y ↦ σ (⟪w, y⟫_ℝ + b)`:
`∂(σ (⟪w, ·⟫ + b)) / ∂n (x) = σ'(⟪w, x⟫ + b) * ∑ i, w i * n x i`. -/
theorem normalDeriv_ridgeAtom {σ : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin d)} {b : ℝ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hσ : DifferentiableAt ℝ σ (⟪w, x⟫_ℝ + b)) :
    normalDeriv (fun y ↦ σ (⟪w, y⟫_ℝ + b)) n x =
      deriv σ (⟪w, x⟫_ℝ + b) * ∑ i : Fin d, w i * n x i := by
  rw [normalDeriv_eq_sum]
  simp_rw [partialDeriv_ridgeAtom _ hσ, mul_assoc, ← Finset.mul_sum]

/-- Predicate expressing that `u` solves the biharmonic Dirichlet boundary value problem:
`Δ² u = f` on `Ω`, and `u = g`, `∂u / ∂n = h` on `frontier Ω`. -/
def SolvesBiharmonicDirichlet (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g h u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, PDE.biharmonic u x = f x) ∧
    ∀ x ∈ frontier Ω, u x = g x ∧ normalDeriv u n x = h x

theorem solvesBiharmonicDirichlet_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g h u : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesBiharmonicDirichlet Ω n f g h u =
      ((∀ x ∈ Ω, PDE.biharmonic u x = f x) ∧
        ∀ x ∈ frontier Ω, u x = g x ∧ normalDeriv u n x = h x) := rfl

@[simp, grind =]
theorem solvesBiharmonicDirichlet_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g h u : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesBiharmonicDirichlet Ω n f g h u ↔
      (∀ x ∈ Ω, PDE.biharmonic u x = f x) ∧
        ∀ x ∈ frontier Ω, u x = g x ∧ normalDeriv u n x = h x := Iff.rfl

/-- Predicate expressing that `u` solves the biharmonic Navier boundary value problem:
`Δ² u = f` on `Ω`, and `u = g`, `Δ u = k` on `frontier Ω`. -/
def SolvesBiharmonicNavier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g k u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, PDE.biharmonic u x = f x) ∧
    ∀ x ∈ frontier Ω, u x = g x ∧ Δ u x = k x

theorem solvesBiharmonicNavier_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g k u : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesBiharmonicNavier Ω f g k u =
      ((∀ x ∈ Ω, PDE.biharmonic u x = f x) ∧
        ∀ x ∈ frontier Ω, u x = g x ∧ Δ u x = k x) := rfl

@[simp, grind =]
theorem solvesBiharmonicNavier_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g k u : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesBiharmonicNavier Ω f g k u ↔
      (∀ x ∈ Ω, PDE.biharmonic u x = f x) ∧
        ∀ x ∈ frontier Ω, u x = g x ∧ Δ u x = k x := Iff.rfl

/-- Canonical outward unit normal field on `frontier (euclideanBox a b)` obtained by selecting
the first coordinate index hitting a face (`+eᵢ` if `x i = b i`, `-eᵢ` if `x i = a i`). On every
open face of a non-degenerate box (`∀ i, a i < b i`), this is the unique outward unit normal. -/
def boxOuterNormal (a b x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ i : Fin d, x i = b i ∨ x i = a i then
    let i := Fin.find (fun k : Fin d ↦ x k = b k ∨ x k = a k) h
    if x i = b i then EuclideanSpace.single i 1 else -EuclideanSpace.single i 1
  else 0

/-- On an upper open face (`x i = b i` and `a j < x j < b j` for `j ≠ i`), `boxOuterNormal a b x`
equals the outward coordinate basis vector `EuclideanSpace.single i 1`. -/
theorem boxOuterNormal_eq_single_of_upperFace {a b x : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    (hx_face : x i = b i) (hx_int : ∀ j ≠ i, a j < x j ∧ x j < b j) :
    boxOuterNormal a b x = EuclideanSpace.single i 1 := by
  classical
  have hex : ∃ k : Fin d, x k = b k ∨ x k = a k := ⟨i, Or.inl hx_face⟩
  have hfind : Fin.find (fun k : Fin d ↦ x k = b k ∨ x k = a k) hex = i := by
    rw [Fin.find_eq_iff]
    refine ⟨Or.inl hx_face, fun j hj ↦ ?_⟩
    have hjt := hx_int j (ne_of_lt hj)
    rintro (hb | ha) <;> linarith
  dsimp only [boxOuterNormal]
  rw [dite_eq_left hex, hfind, ite_eq_left hx_face]

/-- On a lower open face (`a i < b i`, `x i = a i`, and `a j < x j < b j` for `j ≠ i`),
`boxOuterNormal a b x` equals `-EuclideanSpace.single i 1`. -/
theorem boxOuterNormal_eq_neg_single_of_lowerFace {a b x : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (hi : a i < b i) (hx_face : x i = a i)
    (hx_int : ∀ j ≠ i, a j < x j ∧ x j < b j) :
    boxOuterNormal a b x = -EuclideanSpace.single i 1 := by
  classical
  have hex : ∃ k : Fin d, x k = b k ∨ x k = a k := ⟨i, Or.inr hx_face⟩
  have hfind : Fin.find (fun k : Fin d ↦ x k = b k ∨ x k = a k) hex = i := by
    rw [Fin.find_eq_iff]
    refine ⟨Or.inr hx_face, fun j hj ↦ ?_⟩
    have hjt := hx_int j (ne_of_lt hj)
    rintro (hb | ha) <;> linarith
  dsimp only [boxOuterNormal]
  rw [dite_eq_left hex, hfind, ite_eq_right (by linarith : x i ≠ b i)]

/-- Every boundary point `x ∈ frontier (euclideanBox a b)` lies on some coordinate face
`x i = b i` or `x i = a i` matching `boxOuterNormal a b x`. -/
theorem boxOuterNormal_mem_frontier_cases {a b x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (PDE.euclideanBox a b)) :
    ∃ i : Fin d,
      (x i = b i ∧ boxOuterNormal a b x = EuclideanSpace.single i 1) ∨
        (x i = a i ∧ boxOuterNormal a b x = -EuclideanSpace.single i 1) := by
  classical
  have hbox : x ∈ PDE.euclideanBox a b := by
    simpa only [(PDE.isClosed_euclideanBox a b).closure_eq] using hx.1
  have hnot_int : ¬ ∀ i, a i < x i ∧ x i < b i := by
    intro h
    exact hx.2 (by rw [PDE.interior_euclideanBox]; exact h)
  have hex : ∃ k : Fin d, x k = b k ∨ x k = a k := by
    rw [not_forall] at hnot_int
    obtain ⟨k, hk⟩ := hnot_int
    have hle := (PDE.mem_euclideanBox_iff.mp hbox) k
    rw [not_and_or] at hk
    rcases hk with hna | hnb
    · exact ⟨k, Or.inr (le_antisymm (le_of_not_gt hna) hle.1)⟩
    · exact ⟨k, Or.inl (le_antisymm hle.2 (le_of_not_gt hnb))⟩
  let i := Fin.find (fun k : Fin d ↦ x k = b k ∨ x k = a k) hex
  have hisp : x i = b i ∨ x i = a i := Fin.find_spec hex
  refine ⟨i, ?_⟩
  by_cases hxb : x i = b i
  · exact Or.inl ⟨hxb, by dsimp only [boxOuterNormal]; rw [dite_eq_left hex, ite_eq_left hxb]⟩
  · exact Or.inr ⟨hisp.resolve_left hxb,
      by dsimp only [boxOuterNormal]; rw [dite_eq_left hex, ite_eq_right hxb]⟩

/-- On `frontier (euclideanBox a b)` of a non-degenerate box, `boxOuterNormal a b x` has unit
Euclidean norm. -/
theorem norm_boxOuterNormal_eq_one_of_mem_frontier {a b x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (PDE.euclideanBox a b)) :
    ‖boxOuterNormal a b x‖ = 1 := by
  obtain ⟨i, ⟨_, hval⟩ | ⟨_, hval⟩⟩ := boxOuterNormal_mem_frontier_cases hx
  · rw [hval]
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
  · rw [hval, norm_neg]
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i

/-- On an upper open face of `euclideanBox a b`, the normal derivative along `boxOuterNormal`
reduces to `partialDeriv i u x`. -/
theorem normalDeriv_boxOuterNormal_of_upperFace {a b x : EuclideanSpace ℝ (Fin d)}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (hx_face : x i = b i)
    (hx_int : ∀ j ≠ i, a j < x j ∧ x j < b j) :
    normalDeriv u (boxOuterNormal a b) x = PDE.partialDeriv i u x := by
  rw [normalDeriv_apply, boxOuterNormal_eq_single_of_upperFace i hx_face hx_int,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, PDE.spatialGrad_apply]

/-- On a lower open face of `euclideanBox a b`, the normal derivative along `boxOuterNormal`
reduces to `-partialDeriv i u x`. -/
theorem normalDeriv_boxOuterNormal_of_lowerFace {a b x : EuclideanSpace ℝ (Fin d)}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (hi : a i < b i) (hx_face : x i = a i)
    (hx_int : ∀ j ≠ i, a j < x j ∧ x j < b j) :
    normalDeriv u (boxOuterNormal a b) x = -PDE.partialDeriv i u x := by
  rw [normalDeriv_apply, boxOuterNormal_eq_neg_single_of_lowerFace i hi hx_face hx_int,
    inner_neg_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    PDE.spatialGrad_apply]

/-- The frontier of `interior (euclideanBox a b)` equals `frontier (euclideanBox a b)` whenever
`∀ i, a i < b i`. -/
theorem frontier_interior_euclideanBox {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i) :
    frontier (interior (PDE.euclideanBox a b)) =
      frontier (PDE.euclideanBox a b) := by
  rw [frontier, frontier, PDE.closure_interior_euclideanBox hab, interior_interior,
    (PDE.isClosed_euclideanBox a b).closure_eq]

private lemma continuousOn_spatialGrad_of_contDiffOn {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (PDE.spatialGrad f) U := by
  have hEq : PDE.spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ PDE.spatialGrad_eq_gradient f y
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).contDiffOn.comp
      (hf.fderiv_of_isOpen hU hm) (mapsTo_univ _ _)

private lemma mem_box_and_frontier_of_face {a b x : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ k, a k < b k) {i : Fin d} (hx_face : x i = b i ∨ x i = a i)
    (hx_int : ∀ k ≠ i, a k < x k ∧ x k < b k) :
    x ∈ PDE.euclideanBox a b ∧ x ∈ frontier (PDE.euclideanBox a b) := by
  have hbox : x ∈ PDE.euclideanBox a b := by
    rw [PDE.mem_euclideanBox_iff]
    intro k
    by_cases hki : k = i
    · subst hki
      rcases hx_face with hb | ha
      · exact ⟨(hab k).le.trans_eq hb.symm, hb.le⟩
      · exact ⟨ha.ge, ha.le.trans (hab k).le⟩
    · exact ⟨(hx_int k hki).1.le, (hx_int k hki).2.le⟩
  have hnint : x ∉ interior (PDE.euclideanBox a b) := by
    rw [PDE.interior_euclideanBox, Set.mem_ofPred_eq, not_forall]
    refine ⟨i, ?_⟩
    rcases hx_face with hb | ha
    · exact fun hlt ↦ hlt.2.ne hb
    · exact fun hlt ↦ hlt.1.ne' ha
  exact ⟨hbox, subset_closure hbox, hnint⟩

private lemma partialDeriv_eq_zero_along_face {a b x : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ k, a k < b k) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hsub : PDE.euclideanBox a b ⊆ U) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiffOn ℝ 1 w U) (hbdy_w : ∀ y ∈ frontier (PDE.euclideanBox a b), w y = 0)
    (i j : Fin d) (hji : j ≠ i) (hx_face : x i = b i ∨ x i = a i)
    (hx_int : ∀ k ≠ i, a k < x k ∧ x k < b k) :
    PDE.partialDeriv j w x = 0 := by
  have hxj := hx_int j hji
  have hx_box := (mem_box_and_frontier_of_face hab hx_face hx_int).1
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • EuclideanSpace.single j 1
  let δ : ℝ := min (x j - a j) (b j - x j)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hxj.1) (sub_pos.mpr hxj.2)
  have hγ_fr : ∀ t ∈ Ioo (-δ) δ, γ t ∈ frontier (PDE.euclideanBox a b) := by
    intro t ht
    have ht_abs : |t| < δ := abs_lt.mpr ht
    refine (mem_box_and_frontier_of_face hab (i := i) ?_ ?_).2
    · have hval : γ t i = x i := by
        simp [γ, PiLp.add_apply, PiLp.smul_apply, hji.symm]
      rwa [hval]
    · intro k hki
      by_cases hkj : k = j
      · subst hkj
        have hval : γ t k = x k + t := by simp [γ, PiLp.add_apply, PiLp.smul_apply]
        have hle1 : -t < x k - a k := (neg_le_abs t).trans_lt (ht_abs.trans_le (min_le_left _ _))
        have hle2 : t < b k - x k := (le_abs_self t).trans_lt (ht_abs.trans_le (min_le_right _ _))
        rw [hval]
        exact ⟨by linarith, by linarith⟩
      · have hval : γ t k = x k := by
          simp [γ, PiLp.add_apply, PiLp.smul_apply, hkj]
        rw [hval]
        exact hx_int k hki
  have hw_zero : (w ∘ γ) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with t ht
    exact hbdy_w (γ t) (hγ_fr t ht)
  have hwd : DifferentiableAt ℝ w x :=
    (hw.contDiffAt (hU.mem_nhds (hsub hx_box))).differentiableAt one_ne_zero
  have hγd : HasDerivAt γ (EuclideanSpace.single j 1) 0 := by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add x
  have hwd0 : HasFDerivAt w (fderiv ℝ w x) (γ 0) := by
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0]
    exact hwd.hasFDerivAt
  have hcomp : HasDerivAt (w ∘ γ) (fderiv ℝ w x (EuclideanSpace.single j 1)) 0 :=
    hwd0.comp_hasDerivAt 0 hγd
  rw [PDE.partialDeriv_apply]
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hw_zero)

/-- If `w` is `C⁴` on an open neighborhood of `euclideanBox a b` (`0 < d`, `a i < b i`),
biharmonic on `interior (euclideanBox a b)`, vanishes on `frontier (euclideanBox a b)`, and has
vanishing outward normal derivative `normalDeriv w (boxOuterNormal a b) = 0` on every open face of
`euclideanBox a b`, then `w = 0` on `euclideanBox a b`. -/
theorem eq_zero_on_euclideanBox_of_isBiharmonicOn_normalDeriv (hd : 0 < d)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hsub : PDE.euclideanBox a b ⊆ U) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiffOn ℝ 4 w U)
    (hbih : PDE.IsBiharmonicOn w (interior (PDE.euclideanBox a b)))
    (hbdy_w : ∀ x ∈ frontier (PDE.euclideanBox a b), w x = 0)
    (hbdy_n : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      (x i = b i ∨ x i = a i) → (∀ j ≠ i, a j < x j ∧ x j < b j) →
      normalDeriv w (boxOuterNormal a b) x = 0) :
    ∀ x ∈ PDE.euclideanBox a b, w x = 0 := by
  have hopen_face_grad : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      (x i = b i ∨ x i = a i) → (∀ j ≠ i, a j < x j ∧ x j < b j) →
      PDE.spatialGrad w x = 0 := by
    intro i x hx_face hx_int
    ext j
    rw [PDE.spatialGrad_apply, PiLp.zero_apply]
    by_cases hji : j = i
    · subst hji
      have hn := hbdy_n j x hx_face hx_int
      rcases hx_face with hb | ha
      · rwa [normalDeriv_boxOuterNormal_of_upperFace w j hb hx_int] at hn
      · rwa [normalDeriv_boxOuterNormal_of_lowerFace w j (hab j) ha hx_int, neg_eq_zero] at hn
    · exact partialDeriv_eq_zero_along_face hab hU hsub (hw.of_le (by norm_num)) hbdy_w i j hji
        hx_face hx_int
  have hbdy_grad : ∀ x ∈ frontier (PDE.euclideanBox a b),
      PDE.spatialGrad w x = 0 := by
    intro x hx
    have hx_box : x ∈ PDE.euclideanBox a b := by
      simpa only [(PDE.isClosed_euclideanBox a b).closure_eq] using hx.1
    obtain ⟨i, hcase⟩ := boxOuterNormal_mem_frontier_cases hx
    have hx_face : x i = b i ∨ x i = a i := hcase.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    let m : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ if k = i then x i else (a k + b k) / 2
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • m
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_grad : ∀ t ∈ Ioo (0 : ℝ) 1, PDE.spatialGrad w (γ t) = 0 := by
      intro t ht
      refine hopen_face_grad i (γ t) ?_ (fun k hki ↦ ?_)
      · have hm_i : m i = x i := by simp [m]
        have hxi_eq : γ t i = x i := by
          simp [γ, PiLp.add_apply, PiLp.smul_apply, hm_i]; ring
        rwa [hxi_eq]
      · have hm_k : m k = (a k + b k) / 2 := by simp [m, hki]
        have hxk := (PDE.mem_euclideanBox_iff.mp hx_box) k
        have hval : γ t k = (1 - t) * x k + t * ((a k + b k) / 2) := by
          simp [γ, PiLp.add_apply, PiLp.smul_apply, hm_k]
        rw [hval]
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        constructor <;> nlinarith [hab k, ht.1]
    have hgrad_cont : ContinuousAt (PDE.spatialGrad w) (γ 0) := by
      have hγ0 : γ 0 = x := by simp [γ]
      rw [hγ0]
      exact (continuousOn_spatialGrad_of_contDiffOn hw hU
        (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).continuousOn.continuousAt
        (hU.mem_nhds (hsub hx_box))
    have hcont : ContinuousAt (PDE.spatialGrad w ∘ γ) 0 :=
      ContinuousAt.comp (g := PDE.spatialGrad w) (f := γ) hgrad_cont hγ_cont.continuousAt
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (PDE.spatialGrad w ∘ γ) t = 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hγ_grad t ht
    have hzero : Tendsto (PDE.spatialGrad w ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ ht ↦ ht.symm)
    simpa only [Function.comp_apply, γ, sub_zero, one_smul, zero_smul, add_zero] using
      tendsto_nhds_unique hcont.continuousWithinAt.tendsto hzero
  exact PDE.eq_zero_on_euclideanBox_of_isBiharmonicOn_clamped hd hab hU hsub hw hbih
    hbdy_w hbdy_grad

/-- **Uniqueness of classical solutions to the biharmonic Dirichlet BVP on a rectangular box**:
if `0 < d`, `a i < b i` for all `i`, and `u, v` are `C⁴` on an open neighborhood `U ⊇ box`
solving `SolvesBiharmonicDirichlet (interior (euclideanBox a b)) (boxOuterNormal a b) f g h`,
then `u = v` on `euclideanBox a b`. -/
theorem biharmonicDirichlet_unique_on_euclideanBox (hd : 0 < d)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hsub : PDE.euclideanBox a b ⊆ U) {f g h u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiffOn ℝ 4 u U) (hv_cd : ContDiffOn ℝ 4 v U)
    (hu : SolvesBiharmonicDirichlet (interior (PDE.euclideanBox a b))
      (boxOuterNormal a b) f g h u)
    (hv : SolvesBiharmonicDirichlet (interior (PDE.euclideanBox a b))
      (boxOuterNormal a b) f g h v) :
    ∀ x ∈ PDE.euclideanBox a b, u x = v x := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - v x
  have hw_cd : ContDiffOn ℝ 4 w U := hu_cd.sub hv_cd
  have hbih : PDE.IsBiharmonicOn w (interior (PDE.euclideanBox a b)) := by
    intro x hx
    have hxU : x ∈ U := hsub (interior_subset hx)
    rw [biharmonic_sub_at (hu_cd.contDiffAt (hU.mem_nhds hxU))
      (hv_cd.contDiffAt (hU.mem_nhds hxU)), hu.1 x hx, hv.1 x hx, sub_self]
  have hfr : frontier (PDE.euclideanBox a b) =
      frontier (interior (PDE.euclideanBox a b)) :=
    (frontier_interior_euclideanBox hab).symm
  have hbdy_w : ∀ x ∈ frontier (PDE.euclideanBox a b), w x = 0 := by
    intro x hx
    have hx' : x ∈ frontier (interior (PDE.euclideanBox a b)) := hfr ▸ hx
    rw [show w x = u x - v x from rfl, (hu.2 x hx').1, (hv.2 x hx').1, sub_self]
  have hbdy_n : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      (x i = b i ∨ x i = a i) → (∀ j ≠ i, a j < x j ∧ x j < b j) →
      normalDeriv w (boxOuterNormal a b) x = 0 := by
    intro i x hx_face hx_int
    obtain ⟨hx_box, hx_fr_box⟩ := mem_box_and_frontier_of_face hab hx_face hx_int
    have hx_fr : x ∈ frontier (interior (PDE.euclideanBox a b)) := hfr ▸ hx_fr_box
    have hdu := (hu_cd.contDiffAt (hU.mem_nhds (hsub hx_box))).differentiableAt (by norm_num)
    have hdv := (hv_cd.contDiffAt (hU.mem_nhds (hsub hx_box))).differentiableAt (by norm_num)
    rw [normalDeriv_sub (boxOuterNormal a b) hdu hdv, (hu.2 x hx_fr).2, (hv.2 x hx_fr).2, sub_self]
  have hw_zero := eq_zero_on_euclideanBox_of_isBiharmonicOn_normalDeriv hd hab hU hsub hw_cd
    hbih hbdy_w hbdy_n
  exact fun x hx ↦ sub_eq_zero.mp (hw_zero x hx)

/-- **Harmonic uniqueness on a rectangular box**: if `0 < d`, `a i < b i` for all `i`, `w` is
`C²` on an open neighborhood `U` of `euclideanBox a b`, `Δ w = 0` on `interior (euclideanBox a b)`,
and `w = 0` on `frontier (euclideanBox a b)`, then `w = 0` on `euclideanBox a b`. -/
theorem eq_zero_on_euclideanBox_of_laplacian_eq_zero (hd : 0 < d)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hsub : PDE.euclideanBox a b ⊆ U) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hΔ : ∀ x ∈ interior (PDE.euclideanBox a b), Δ w x = 0)
    (hbdy : ∀ x ∈ frontier (PDE.euclideanBox a b), w x = 0) :
    ∀ x ∈ PDE.euclideanBox a b, w x = 0 := by
  have hΔ_box : ∀ x ∈ PDE.euclideanBox a b, Δ w x = 0 := by
    intro x hx
    rw [← PDE.closure_interior_euclideanBox hab] at hx
    have hcl : IsClosed (PDE.euclideanBox a b ∩ (Δ w) ⁻¹' {0}) :=
      ((hw.continuousOn_laplacian hU).mono hsub).preimage_isClosed_of_isClosed
        (PDE.isClosed_euclideanBox a b) (isClosed_singleton (x := (0 : ℝ)))
    exact (closure_minimal (fun y hy ↦ Set.mem_inter (interior_subset hy) (hΔ y hy)) hcl hx).2
  have hgrad_cd : ContDiffOn ℝ 1 (PDE.spatialGrad w) U :=
    continuousOn_spatialGrad_of_contDiffOn hw hU (by norm_num)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ w x • PDE.spatialGrad w x
  have hφ_cd : ContDiffOn ℝ 1 φ U := (hw.of_le (by norm_num)).smul hgrad_cd
  have hdiv_cd : ContDiffOn ℝ 0 (PDE.spatialDiv φ) U := by
    rw [show PDE.spatialDiv φ =
        fun x ↦ ∑ i : Fin d, PDE.partialDeriv i (fun y ↦ φ y i) x from
          funext (PDE.spatialDiv_apply φ)]
    exact ContDiffOn.sum fun i _ ↦ PDE.ContDiffOn.partialDeriv
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hφ_cd (mapsTo_univ _ _))
      hU (m := 0) (by norm_num) i
  have hdiv_zero := PDE.integral_spatialDiv_euclideanBox_eq_zero_of_eq_zero_frontier
    (fun i ↦ (hab i).le) (hφ_cd.continuousOn.mono hsub)
    ((hφ_cd.differentiableOn one_ne_zero).mono (interior_subset.trans hsub))
    ((hdiv_cd.continuousOn.mono hsub).integrableOn_compact
      (PDE.isCompact_euclideanBox a b))
    (fun x hx ↦ by simp [φ, hbdy x hx])
  have hdiv_pt : ∀ x ∈ PDE.euclideanBox a b,
      PDE.spatialDiv φ x = ‖PDE.spatialGrad w x‖ ^ 2 := fun x hx ↦ by
    have hw_x := hw.contDiffAt (hU.mem_nhds (hsub hx))
    have hgrad_x := hgrad_cd.contDiffAt (hU.mem_nhds (hsub hx))
    rw [PDE.spatialDiv_smul (hw_x.differentiableAt (by norm_num))
      (hgrad_x.differentiableAt one_ne_zero), PDE.spatialDiv_spatialGrad hw_x,
      hΔ_box x hx, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hgrad_sq_zero : ∫ x in PDE.euclideanBox a b,
      ‖PDE.spatialGrad w x‖ ^ 2 = 0 := by
    rwa [← setIntegral_congr_fun (PDE.isClosed_euclideanBox a b).measurableSet hdiv_pt]
  have hgrad_int : IntegrableOn (fun x ↦ ‖PDE.spatialGrad w x‖ ^ 2)
      (PDE.euclideanBox a b) volume :=
    ((hgrad_cd.continuousOn.mono hsub).norm.pow 2).integrableOn_compact
      (PDE.isCompact_euclideanBox a b)
  have hgrad_int_zero : ∫ x in interior (PDE.euclideanBox a b),
      ‖PDE.spatialGrad w x‖ ^ 2 = 0 := by
    have hle := setIntegral_mono_set hgrad_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ interior_subset hx)
    have hnn : 0 ≤ ∫ x in interior (PDE.euclideanBox a b),
        ‖PDE.spatialGrad w x‖ ^ 2 :=
      setIntegral_nonneg isOpen_interior.measurableSet fun _ _ ↦ sq_nonneg _
    linarith
  have hae : ∀ᵐ y ∂(volume.restrict (interior (PDE.euclideanBox a b))),
      ‖PDE.spatialGrad w y‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' isOpen_interior.measurableSet).mpr
      (Eventually.of_forall fun _ _ ↦ sq_nonneg _))
      (hgrad_int.mono_set interior_subset)).mp hgrad_int_zero
  have hgrad_zero_int : ∀ x ∈ interior (PDE.euclideanBox a b),
      PDE.spatialGrad w x = 0 := by
    intro x hx; by_contra hne
    have hbox_nhds : PDE.euclideanBox a b ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      ((((hgrad_cd.continuousOn.mono hsub).norm.pow 2).continuousAt
        hbox_nhds).preimage_mem_nhds
          (Ioi_mem_nhds (sq_pos_of_pos (norm_pos_iff.mpr hne))))
      (isOpen_interior.mem_nhds hx)
    have hnull : volume ({y | ‖PDE.spatialGrad w y‖ ^ 2 ≠ 0} ∩
        interior (PDE.euclideanBox a b)) = 0 := by
      have hle : volume ({y | ‖PDE.spatialGrad w y‖ ^ 2 ≠ 0} ∩
            interior (PDE.euclideanBox a b)) ≤
          volume.restrict (interior (PDE.euclideanBox a b))
            {y | ‖PDE.spatialGrad w y‖ ^ 2 ≠ 0} := by
        rw [Measure.restrict_apply' isOpen_interior.measurableSet]
      exact le_antisymm (hle.trans (ae_iff.mp hae).le) bot_le
    exact (measure_ball_pos volume x hr).ne'
      (measure_mono_null (fun y hy ↦ Set.mem_inter (hball hy).1.ne' (hball hy).2) hnull)
  have hw_int : ∀ x ∈ interior (PDE.euclideanBox a b), w x = 0 := by
    intro x hx
    let i₀ : Fin d := ⟨0, hd⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + (t - x i₀) • e₀
    have hxi : a i₀ < x i₀ ∧ x i₀ < b i₀ := (PDE.interior_euclideanBox a b ▸ hx) i₀
    have hγ_box : ∀ t ∈ Icc (x i₀) (b i₀), γ t ∈ PDE.euclideanBox a b := fun t ht ↦ by
      rw [PDE.mem_euclideanBox_iff]; intro j
      by_cases hj : j = i₀
      · subst hj; simpa [γ, e₀] using ⟨hxi.1.le.trans ht.1, ht.2⟩
      · simpa [γ, e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hj] using
          (PDE.mem_euclideanBox_iff.mp (interior_subset hx)) j
    have hγ_fr : γ (b i₀) ∈ frontier (PDE.euclideanBox a b) := by
      refine ⟨subset_closure (hγ_box (b i₀) ⟨hxi.2.le, le_rfl⟩), ?_⟩
      rw [PDE.interior_euclideanBox, Set.mem_ofPred_eq, not_forall]
      exact ⟨i₀, by simp [γ, e₀]⟩
    have hγ_int : ∀ t ∈ Ioo (x i₀) (b i₀), γ t ∈ interior (PDE.euclideanBox a b) :=
      fun t ht ↦ by
        rw [PDE.interior_euclideanBox]; intro j
        by_cases hj : j = i₀
        · subst hj; simpa [γ, e₀] using ⟨hxi.1.trans ht.1, ht.2⟩
        · simpa [γ, e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hj] using
            (PDE.interior_euclideanBox a b ▸ hx) j
    have hg_cont : ContinuousOn (w ∘ γ) (Icc (x i₀) (b i₀)) :=
      (hw.continuousOn.mono hsub).comp
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
          ).continuousOn (fun t ht ↦ hγ_box t ht)
    have hg_deriv : ∀ t ∈ Ioo (x i₀) (b i₀), HasDerivAt (w ∘ γ) 0 t := fun t ht ↦ by
      have hγt := hγ_int t ht
      have hwd : DifferentiableAt ℝ w (γ t) :=
        (hw.contDiffAt (hU.mem_nhds (hsub (interior_subset hγt)))).differentiableAt (by norm_num)
      have hγd : HasDerivAt γ e₀ t := by
        simpa only [one_smul, id_eq] using
          (((hasDerivAt_id t).sub_const (x i₀)).smul_const e₀).const_add x
      have hcomp := hwd.hasFDerivAt.comp_hasDerivAt t hγd
      have hzero : fderiv ℝ w (γ t) e₀ = 0 := by
        rw [← PDE.partialDeriv_apply, ← PDE.spatialGrad_apply,
          hgrad_zero_int (γ t) hγt, PiLp.zero_apply]
      rwa [hzero] at hcomp
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (w ∘ γ) (fun _ ↦ 0) hxi.2 hg_cont hg_deriv
    rw [eq_comm, div_eq_zero_iff] at hslope
    have hconst : w (γ (x i₀)) = w (γ (b i₀)) :=
      (sub_eq_zero.mp (hslope.resolve_right (sub_pos.mpr hxi.2).ne')).symm
    simpa [γ, hbdy (γ (b i₀)) hγ_fr] using hconst
  intro x hx
  by_cases hxint : x ∈ interior (PDE.euclideanBox a b)
  · exact hw_int x hxint
  · exact hbdy x ⟨subset_closure hx, hxint⟩

/-- **Uniqueness of classical solutions to the biharmonic Navier BVP on a rectangular box**:
if `0 < d`, `a i < b i` for all `i`, and `u, v` are `C⁴` on an open neighborhood `U ⊇ box`
solving `SolvesBiharmonicNavier (interior (euclideanBox a b)) f g k`, then `u = v` on
`euclideanBox a b`. -/
theorem biharmonicNavier_unique_on_euclideanBox (hd : 0 < d)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hsub : PDE.euclideanBox a b ⊆ U) {f g k u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiffOn ℝ 4 u U) (hv_cd : ContDiffOn ℝ 4 v U)
    (hu : SolvesBiharmonicNavier (interior (PDE.euclideanBox a b)) f g k u)
    (hv : SolvesBiharmonicNavier (interior (PDE.euclideanBox a b)) f g k v) :
    ∀ x ∈ PDE.euclideanBox a b, u x = v x := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x - v x
  have hw_cd : ContDiffOn ℝ 4 w U := hu_cd.sub hv_cd
  have hΔw_cd : ContDiffOn ℝ 2 (Δ w) U := hw_cd.laplacian hU (by norm_num)
  have hfr : frontier (PDE.euclideanBox a b) =
      frontier (interior (PDE.euclideanBox a b)) :=
    (frontier_interior_euclideanBox hab).symm
  have hΔΔw : ∀ x ∈ interior (PDE.euclideanBox a b), Δ (Δ w) x = 0 := by
    intro x hx
    have hxU : x ∈ U := hsub (interior_subset hx)
    rw [← PDE.biharmonic_apply,
      biharmonic_sub_at (hu_cd.contDiffAt (hU.mem_nhds hxU))
        (hv_cd.contDiffAt (hU.mem_nhds hxU)),
      hu.1 x hx, hv.1 x hx, sub_self]
  have hbdy_Δw : ∀ x ∈ frontier (PDE.euclideanBox a b), Δ w x = 0 := by
    intro x hx
    have hx' : x ∈ frontier (interior (PDE.euclideanBox a b)) := hfr ▸ hx
    have hxU : x ∈ U := hsub (by
      simpa only [(PDE.isClosed_euclideanBox a b).closure_eq] using hx.1)
    rw [show w = fun y ↦ u y - v y from rfl,
      laplacian_sub_at ((hu_cd.contDiffAt (hU.mem_nhds hxU)).of_le (by norm_num))
        ((hv_cd.contDiffAt (hU.mem_nhds hxU)).of_le (by norm_num)),
      (hu.2 x hx').2, (hv.2 x hx').2, sub_self]
  have hΔw_zero : ∀ x ∈ PDE.euclideanBox a b, Δ w x = 0 :=
    eq_zero_on_euclideanBox_of_laplacian_eq_zero hd hab hU hsub hΔw_cd hΔΔw hbdy_Δw
  have hbdy_w : ∀ x ∈ frontier (PDE.euclideanBox a b), w x = 0 := by
    intro x hx
    have hx' : x ∈ frontier (interior (PDE.euclideanBox a b)) := hfr ▸ hx
    rw [show w x = u x - v x from rfl, (hu.2 x hx').1, (hv.2 x hx').1, sub_self]
  have hw_zero := eq_zero_on_euclideanBox_of_laplacian_eq_zero hd hab hU hsub
    (hw_cd.of_le (by norm_num)) (fun x hx ↦ hΔw_zero x (interior_subset hx)) hbdy_w
  exact fun x hx ↦ sub_eq_zero.mp (hw_zero x hx)

end BoundaryValueProblems

/-! ### 4. Relative L² Error Metric (`REL`) and Intended-Domain Witnesses -/

section RelL2Error

/-- Discrete relative $L^2$ error metric `REL` over `N'` collocation/test points:
`√(∑ i, |uApprox i - uExact i|^2 / ∑ i, |uExact i|^2)`. -/
def relL2Error {N' : ℕ} (uApprox uExact : Fin N' → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin N', |uApprox i - uExact i| ^ 2) / ∑ i : Fin N', |uExact i| ^ 2)

theorem relL2Error_def {N' : ℕ} (uApprox uExact : Fin N' → ℝ) :
    relL2Error uApprox uExact =
      Real.sqrt ((∑ i : Fin N', |uApprox i - uExact i| ^ 2) / ∑ i : Fin N', |uExact i| ^ 2) :=
  rfl

theorem relL2Error_eq_sqrt_sq {N' : ℕ} (uApprox uExact : Fin N' → ℝ) :
    relL2Error uApprox uExact =
      Real.sqrt ((∑ i : Fin N', (uApprox i - uExact i) ^ 2) / ∑ i : Fin N', (uExact i) ^ 2) := by
  simp only [relL2Error_def, sq_abs]

private lemma sqrt_sum_sq_eq_norm {N' : ℕ} (v : Fin N' → ℝ) :
    Real.sqrt (∑ i : Fin N', |v i| ^ 2) = ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs]

theorem relL2Error_eq_norm_div {N' : ℕ} (uApprox uExact : Fin N' → ℝ) :
    relL2Error uApprox uExact =
      ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm uApprox - (WithLp.equiv 2 (Fin N' → ℝ)).symm uExact‖ /
        ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm uExact‖ := by
  have hnum : 0 ≤ ∑ i : Fin N', |uApprox i - uExact i| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [relL2Error_def, Real.sqrt_div hnum, sqrt_sum_sq_eq_norm (fun i ↦ uApprox i - uExact i),
    sqrt_sum_sq_eq_norm uExact]
  rfl

theorem relL2Error_nonneg {N' : ℕ} (uApprox uExact : Fin N' → ℝ) :
    0 ≤ relL2Error uApprox uExact :=
  Real.sqrt_nonneg _

@[simp]
theorem relL2Error_self {N' : ℕ} (u : Fin N' → ℝ) : relL2Error u u = 0 := by
  simp [relL2Error_def]

theorem relL2Error_eq_zero_iff {N' : ℕ} {uApprox uExact : Fin N' → ℝ}
    (hpos : 0 < ∑ i : Fin N', |uExact i| ^ 2) :
    relL2Error uApprox uExact = 0 ↔ uApprox = uExact := by
  have hnum_nn : 0 ≤ ∑ i : Fin N', |uApprox i - uExact i| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [relL2Error_def, Real.sqrt_eq_zero (div_nonneg hnum_nn hpos.le),
    div_eq_zero_iff, or_iff_left hpos.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, abs_eq_zero, sub_eq_zero] at hi
    exact hi
  · rintro rfl i _
    simp

theorem relL2Error_const_mul {N' : ℕ} {c : ℝ} (hc : c ≠ 0) (uApprox uExact : Fin N' → ℝ) :
    relL2Error (fun i ↦ c * uApprox i) (fun i ↦ c * uExact i) = relL2Error uApprox uExact := by
  rw [relL2Error_def, relL2Error_def]
  have hnum : (∑ i : Fin N', |c * uApprox i - c * uExact i| ^ 2) =
      c ^ 2 * ∑ i : Fin N', |uApprox i - uExact i| ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, abs_mul, mul_pow, sq_abs]
  have hden : (∑ i : Fin N', |c * uExact i| ^ 2) = c ^ 2 * ∑ i : Fin N', |uExact i| ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_mul, mul_pow, sq_abs]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem relL2Error_triangle_left {N' : ℕ} (u₁ u₂ uExact : Fin N' → ℝ) :
    relL2Error u₁ uExact ≤
      relL2Error u₂ uExact +
        Real.sqrt ((∑ i : Fin N', |u₁ i - u₂ i| ^ 2) / ∑ i : Fin N', |uExact i| ^ 2) := by
  rw [relL2Error_eq_norm_div, relL2Error_eq_norm_div]
  have hnum : 0 ≤ ∑ i : Fin N', |u₁ i - u₂ i| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt : Real.sqrt ((∑ i : Fin N', |u₁ i - u₂ i| ^ 2) / ∑ i : Fin N', |uExact i| ^ 2) =
      ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm u₁ - (WithLp.equiv 2 (Fin N' → ℝ)).symm u₂‖ /
        ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm uExact‖ := by
    rw [Real.sqrt_div hnum, sqrt_sum_sq_eq_norm (fun i ↦ u₁ i - u₂ i), sqrt_sum_sq_eq_norm uExact]
    rfl
  rw [hsqrt, ← add_div]
  gcongr
  calc
    ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm u₁ - (WithLp.equiv 2 (Fin N' → ℝ)).symm uExact‖
        = ‖((WithLp.equiv 2 (Fin N' → ℝ)).symm u₂ - (WithLp.equiv 2 (Fin N' → ℝ)).symm uExact) +
            ((WithLp.equiv 2 (Fin N' → ℝ)).symm u₁ -
              (WithLp.equiv 2 (Fin N' → ℝ)).symm u₂)‖ := by congr 1; abel
    _ ≤ ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm u₂ - (WithLp.equiv 2 (Fin N' → ℝ)).symm uExact‖ +
          ‖(WithLp.equiv 2 (Fin N' → ℝ)).symm u₁ - (WithLp.equiv 2 (Fin N' → ℝ)).symm u₂‖ :=
        norm_add_le _ _

theorem relL2Error_le_of_pointwise_mul {N' : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {uApprox uExact : Fin N' → ℝ} (hbound : ∀ i : Fin N', |uApprox i - uExact i| ≤ c * |uExact i|) :
    relL2Error uApprox uExact ≤ c := by
  by_cases hden : ∑ i : Fin N', |uExact i| ^ 2 = 0
  · rw [relL2Error_def, hden, div_zero, Real.sqrt_zero]
    exact hc
  · have hden_pos : 0 < ∑ i : Fin N', |uExact i| ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hden)
    have hnum_le : ∑ i : Fin N', |uApprox i - uExact i| ^ 2 ≤
        c ^ 2 * ∑ i : Fin N', |uExact i| ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : |uApprox i - uExact i| ^ 2 ≤ (c * |uExact i|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2
      simpa only [mul_pow] using hsq
    rw [relL2Error_def, Real.sqrt_le_iff]
    refine ⟨hc, (div_le_iff₀ hden_pos).mpr (by linarith)⟩

end RelL2Error

section Witnesses

private lemma deriv_sq_sub_one_sq (t : ℝ) :
    deriv (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) t = 4 * t ^ 3 - 4 * t := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) (2 * (t ^ 2 - 1) * (2 * t)) t := by
    simpa using (((hasDerivAt_pow 2 t).sub_const 1).fun_pow 2)
  rw [hd.deriv]
  ring

private lemma iteratedDeriv2_sq_sub_one_sq (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) t = 12 * t ^ 2 - 4 := by
  have hf1 : deriv (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) = fun s ↦ 4 * s ^ 3 - 4 * s :=
    funext deriv_sq_sub_one_sq
  have hd : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 - 4 * s) (4 * (3 * t ^ 2) - 4) t := by
    simpa using (((hasDerivAt_pow 3 t).const_mul 4).fun_sub ((hasDerivAt_id t).const_mul 4))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hf1, hd.deriv]
  ring

private lemma iteratedDeriv2_twelve_sq_sub_four (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ 12 * s ^ 2 - 4) t = 24 := by
  have hf1 : deriv (fun s : ℝ ↦ 12 * s ^ 2 - 4) = fun s ↦ 24 * s := by
    funext s
    have hd : HasDerivAt (fun u : ℝ ↦ 12 * u ^ 2 - 4) (12 * (2 * s)) s := by
      simpa using (((hasDerivAt_pow 2 s).const_mul 12).sub_const 4)
    rw [hd.deriv]
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ 24 * s) 24 t := by
    simpa using (hasDerivAt_id t).const_mul 24
  rw [iteratedDeriv_succ, iteratedDeriv_one, hf1, hd2.deriv]

private lemma laplacian_coord_factor (i : Fin 2) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y i)) x = iteratedDeriv 2 φ (x i) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y i)) =
      fun y ↦ φ (⟪EuclideanSpace.single i 1, y⟫_ℝ + 0) := by
    funext y; simp [EuclideanSpace.inner_single_left]
  have hnorm : (∑ j : Fin 2, ((EuclideanSpace.single i (1 : ℝ)) j) ^ 2) = 1 := by
    fin_cases i <;> simp
  rw [hfun, laplacian_ridgeAtom hφ.contDiffAt, hnorm, one_mul]
  simp [EuclideanSpace.inner_single_left]

private lemma partialDeriv_coord_factor (i j : Fin 2) (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    PDE.partialDeriv j (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y i)) x =
      if j = i then deriv φ (x i) else 0 := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y i)) =
      fun y ↦ φ (⟪EuclideanSpace.single i 1, y⟫_ℝ + 0) := by
    funext y; simp [EuclideanSpace.inner_single_left]
  rw [hfun, partialDeriv_ridgeAtom j (hφ _)]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]

/-- Nontrivial intended-domain witness on `(-1, 1) × (-1, 1)`:
`u(x₁, x₂) = (x₁² - 1)² (x₂² - 1)²` simultaneously solves the homogeneous clamped Dirichlet
biharmonic BVP (`g = 0`, `h = 0`) and the inhomogeneous Navier biharmonic BVP (`g = 0`,
`k = Δu`) with nonzero forcing `f = Δ² u` (`f 0 = 80`). -/
theorem witness_dirichlet_and_navier :
    let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(-1 : ℝ), -1]
    let b : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ), 1]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ((x 0) ^ 2 - 1) ^ 2 * ((x 1) ^ 2 - 1) ^ 2
    let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (12 * (x 0) ^ 2 - 4) * ((x 1) ^ 2 - 1) ^ 2 + ((x 0) ^ 2 - 1) ^ 2 * (12 * (x 1) ^ 2 - 4)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      24 * ((x 1) ^ 2 - 1) ^ 2 + 2 * (12 * (x 0) ^ 2 - 4) * (12 * (x 1) ^ 2 - 4) +
        24 * ((x 0) ^ 2 - 1) ^ 2
    SolvesBiharmonicDirichlet (interior (PDE.euclideanBox a b))
        (boxOuterNormal a b) f 0 0 u ∧
      SolvesBiharmonicNavier (interior (PDE.euclideanBox a b)) f 0 k u ∧
      u 0 = 1 ∧ f 0 = 80 ∧ k ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(1 : ℝ), 0]) = 8 := by
  intro a b u k f
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  have hfr : frontier (interior (PDE.euclideanBox a b)) =
      frontier (PDE.euclideanBox a b) := frontier_interior_euclideanBox hab
  let φ : ℝ → ℝ := fun t ↦ (t ^ 2 - 1) ^ 2
  let ψ : ℝ → ℝ := fun t ↦ 12 * t ^ 2 - 4
  have hφ_cd : ContDiff ℝ 4 φ := by fun_prop
  have hψ_cd : ContDiff ℝ 2 ψ := by fun_prop
  have hcoord_cd : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hgrad0 : ∀ (g₀ g₁ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ g₀ → Differentiable ℝ g₁ →
      ⟪PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₀ (y 0)) x,
        PDE.spatialGrad (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₁ (y 1)) x⟫_ℝ = 0 :=
    fun g₀ g₁ x hg₀ hg₁ ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, PDE.spatialGrad_apply, Fin.sum_univ_two,
        partialDeriv_coord_factor 0 _ g₀ hg₀ x, partialDeriv_coord_factor 1 _ g₁ hg₁ x]
      norm_num
  have hΔ_prod : ∀ (g₀ g₁ : ℝ → ℝ) (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁)
      (x : EuclideanSpace ℝ (Fin 2)),
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₀ (y 0) * g₁ (y 1)) x =
        g₀ (x 0) * iteratedDeriv 2 g₁ (x 1) + g₁ (x 1) * iteratedDeriv 2 g₀ (x 0) := by
    intro g₀ g₁ hg₀ hg₁ x
    have h0_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₀ (y 0)) x :=
      (hg₀.comp ((hcoord_cd 0).of_le le_top)).contDiffAt
    have h1_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ g₁ (y 1)) x :=
      (hg₁.comp ((hcoord_cd 1).of_le le_top)).contDiffAt
    rw [h0_cd.laplacian_fun_mul h1_cd,
      ← PDE.spatialGrad_eq_gradient, ← PDE.spatialGrad_eq_gradient,
      hgrad0 g₀ g₁ x (hg₀.differentiable (by norm_num)) (hg₁.differentiable (by norm_num)),
      laplacian_coord_factor 0 g₀ hg₀ x, laplacian_coord_factor 1 g₁ hg₁ x]
    ring
  have hΔu : ∀ x : EuclideanSpace ℝ (Fin 2), Δ u x = k x := fun x ↦ by
    rw [show u = fun y ↦ φ (y 0) * φ (y 1) from rfl,
      hΔ_prod φ φ (hφ_cd.of_le (by norm_num)) (hφ_cd.of_le (by norm_num)) x,
      iteratedDeriv2_sq_sub_one_sq, iteratedDeriv2_sq_sub_one_sq]
    simp only [φ, k]
    ring
  have hΔΔu : ∀ x : EuclideanSpace ℝ (Fin 2), PDE.biharmonic u x = f x := fun x ↦ by
    rw [PDE.biharmonic_apply, show Δ u = k from funext hΔu]
    have hq₀ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 0) * φ (y 1)) x :=
      ((hψ_cd.comp ((hcoord_cd 0).of_le le_top)).mul
        ((hφ_cd.of_le (by norm_num)).comp ((hcoord_cd 1).of_le le_top))).contDiffAt
    have hq₁ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 0) * ψ (y 1)) x :=
      (((hφ_cd.of_le (by norm_num)).comp ((hcoord_cd 0).of_le le_top)).mul
        (hψ_cd.comp ((hcoord_cd 1).of_le le_top))).contDiffAt
    rw [show k = fun y ↦ ψ (y 0) * φ (y 1) + φ (y 0) * ψ (y 1) from rfl,
      laplacian_add_at hq₀ hq₁,
      hΔ_prod ψ φ hψ_cd (hφ_cd.of_le (by norm_num)) x,
      hΔ_prod φ ψ (hφ_cd.of_le (by norm_num)) hψ_cd x,
      iteratedDeriv2_sq_sub_one_sq, iteratedDeriv2_sq_sub_one_sq,
      iteratedDeriv2_twelve_sq_sub_four, iteratedDeriv2_twelve_sq_sub_four]
    simp only [φ, ψ, f]
    ring
  have hbdy_u : ∀ x ∈ frontier (PDE.euclideanBox a b), u x = 0 := by
    intro x hx
    obtain ⟨i, hcase⟩ := boxOuterNormal_mem_frontier_cases hx
    rcases hcase with ⟨hb, _⟩ | ⟨ha, _⟩
    · fin_cases i
      · dsimp at hb; simp [u, b, hb]
      · dsimp at hb; simp [u, b, hb]
    · fin_cases i
      · dsimp at ha; simp [u, a, ha]
      · dsimp at ha; simp [u, a, ha]
  have hbdy_grad_u : ∀ x ∈ frontier (PDE.euclideanBox a b),
      PDE.spatialGrad u x = 0 := by
    intro x hx
    ext j
    have hdiff0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 0)) x :=
      ((hφ_cd.comp ((hcoord_cd 0).of_le le_top)).differentiable (by norm_num) x)
    have hdiff1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 1)) x :=
      ((hφ_cd.comp ((hcoord_cd 1).of_le le_top)).differentiable (by norm_num) x)
    rw [PDE.spatialGrad_apply, PiLp.zero_apply,
      show u = fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 0) * φ (y 1) from rfl,
      PDE.partialDeriv_fun_mul j hdiff0 hdiff1,
      partialDeriv_coord_factor 0 j φ (hφ_cd.differentiable (by norm_num)) x,
      partialDeriv_coord_factor 1 j φ (hφ_cd.differentiable (by norm_num)) x,
      deriv_sq_sub_one_sq, deriv_sq_sub_one_sq]
    obtain ⟨i, hcase⟩ := boxOuterNormal_mem_frontier_cases hx
    rcases hcase with ⟨hb, _⟩ | ⟨ha, _⟩
    · fin_cases i <;> fin_cases j <;> dsimp at hb <;> simp [φ, b, hb]
    · fin_cases i <;> fin_cases j <;> dsimp at ha <;> simp [φ, a, ha] <;> norm_num
  refine ⟨⟨fun x _ ↦ hΔΔu x, fun x hx ↦ ?_⟩, ⟨fun x _ ↦ hΔΔu x, fun x hx ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hx' : x ∈ frontier (PDE.euclideanBox a b) := hfr ▸ hx
    refine ⟨hbdy_u x hx', ?_⟩
    rw [normalDeriv_apply, hbdy_grad_u x hx', inner_zero_left, Pi.zero_apply]
  · exact ⟨hbdy_u x (hfr ▸ hx), hΔu x⟩
  · simp [u]
  · norm_num [f]
  · norm_num [k]

end Witnesses

end Papers.arxiv_2310_13947
