module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuangdai Leng, Mallikarjun Shankar, Jeyan
   Thiyagalingam, "Zero Coordinate Shift: Whetted Automatic Differentiation for Physics-informed
   Operator Learning", arXiv:2311.00860 (v3), https://arxiv.org/abs/2311.00860v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00860.Defs
public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Zero Coordinate Shift: Multi-Dimensional PDEs, Algorithm 1, and Structured Grids

Formalization under standard Lean axioms of the two-dimensional PDE differentiation identities
(termwise and collected nonlinear forms), Algorithm 1 equivalence against the
loop-based Laplacian baseline, the canonical bridge from `ℝ × ℝ` partial derivatives and Laplacian
to `TauCeti.PDE.partialDeriv` and `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)`, and the
bidirectional structured-grid translation invariance and interior padded-stencil results of
Section 4.

## Main declarations

* `Papers.arxiv_2311_00860.zcs2D_partialX`, `zcs2D_partialY`, `zcs2D_partialXX`,
  `zcs2D_partialYY`, `zcs2D_partialXY`: 2D partial derivatives extracted from `zcsOmega2D`.
* `Papers.arxiv_2311_00860.exampleNonlinearPDE2D`,
  `Papers.arxiv_2311_00860.zcs2D_exampleNonlinearPDE_termwise`,
  `Papers.arxiv_2311_00860.zcs2D_exampleNonlinearPDE_collected`: termwise and collected
  ZCS evaluations for `u_x + u_y + u_{xy} + u_x u_y + u_{xx} u_{yy}`.
* `Papers.arxiv_2311_00860.loopLaplacianAlgorithm_eq_laplacian`,
  `Papers.arxiv_2311_00860.zcsLaplacianAlgorithm_eq_laplacian`,
  `Papers.arxiv_2311_00860.zcsLaplacianAlgorithm_eq_loopLaplacianAlgorithm`: correctness
  and equivalence of Algorithm 1.
* `Papers.arxiv_2311_00860.toEuclid2`, `Papers.arxiv_2311_00860.ofEuclid2`,
  `Papers.arxiv_2311_00860.partialX_eq_tauCeti_partialDeriv`,
  `Papers.arxiv_2311_00860.partialY_eq_tauCeti_partialDeriv`,
  `Papers.arxiv_2311_00860.laplacian2D_eq_tauCeti_laplacian`: canonical bridge to
  `TauCeti.PDE.partialDeriv` and `Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2311_00860.IsGridTranslationInvariantOn`,
  `Papers.arxiv_2311_00860.IsGridTranslationInvariantOnBox`,
  `Papers.arxiv_2311_00860.uniformGrid_isGridTranslationInvariantOn_zcs_partials`,
  `Papers.arxiv_2311_00860.zcs_partials_eq_implies_gridTranslationInvariant`,
  `Papers.arxiv_2311_00860.not_zcs_shift_eq_of_not_gridTranslationInvariant`,
  `Papers.arxiv_2311_00860.paddedStencilOp`,
  `Papers.arxiv_2311_00860.paddedStencil_isGridTranslationInvariantOnBox`,
  `Papers.arxiv_2311_00860.paddedStencil_zcs_partials_interior`: bidirectional structured-grid
  translation invariance and interior padded-stencil derivative recovery.

## Source correspondence

* Section 2.3 (eqs. at lines 292–316; line 315 has a harmless typographical subscript `z_t = 0`
  in place of `z_y = 0`), `main.tex` lines 292–316.
* Section 2.4, `main.tex` lines 329–365.
* Section 4, `main.tex` lines 543–559.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00860

open scoped Laplacian

section TwoDimZCS

variable {ιp ιx : Type*} {P F : Type*}

private lemma contDiff_sliceX [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ n u) (x₀ y₀ : ℝ) :
    ContDiff ℝ n (fun ξ : ℝ ↦ u (x₀ + ξ, y₀)) :=
  hu.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)

private lemma contDiff_sliceY [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ n u) (x₀ y₀ : ℝ) :
    ContDiff ℝ n (fun η : ℝ ↦ u (x₀, y₀ + η)) :=
  hu.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))

private lemma partialY_eq_fderiv [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : Differentiable ℝ u) (x y : ℝ) :
    partialY u x y = fderiv ℝ u (x, y) (0, 1) := by
  rw [partialY_apply]
  exact ((hu (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv

private lemma contDiff_one_partialX [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) (y : ℝ) :
    ContDiff ℝ 1 (fun ξ : ℝ ↦ partialX u ξ y) := by
  have hd := hu.differentiable (by norm_num)
  rw [show (fun ξ ↦ partialX u ξ y) = fun ξ ↦ fderiv ℝ u (ξ, y) (1, 0) from funext fun ξ ↦ by
    rw [partialX_apply]
    exact ((hd (ξ, y)).hasFDerivAt.comp_hasDerivAt ξ
      ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ y))).deriv]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_one_partialY [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) (y : ℝ) :
    ContDiff ℝ 1 (fun ξ : ℝ ↦ partialY u ξ y) := by
  have hd := hu.differentiable (by norm_num)
  rw [show (fun ξ ↦ partialY u ξ y) = fun ξ ↦ fderiv ℝ u (ξ, y) (0, 1) from
    funext fun ξ ↦ partialY_eq_fderiv hd ξ y]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_one_partialY_y [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    ContDiff ℝ 1 (fun η : ℝ ↦ partialY u x η) := by
  have hd := hu.differentiable (by norm_num)
  rw [show (fun η ↦ partialY u x η) = fun η ↦ fderiv ℝ u (x, η) (0, 1) from
    funext fun η ↦ partialY_eq_fderiv hd x η]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const).comp (contDiff_const.prodMk contDiff_id)

private lemma deriv_zcs_sum {ι : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ι → ℝ) (g : ι → ℝ → F) (hg : ∀ k, DifferentiableAt ℝ (g k) 0) :
    deriv (fun ξ : ℝ ↦ ∑ k : ι, a k • g k ξ) 0 = ∑ k : ι, a k • deriv (g k) 0 := by
  rw [deriv_fun_sum]
  · exact Finset.sum_congr rfl fun k _ ↦ ((hg k).hasDerivAt.fun_const_smul (a k)).deriv
  · exact fun k _ ↦ (hg k).const_smul (a k)

private lemma iteratedDeriv_zcs_sum {ι : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) (a : ι → ℝ) (g : ι → ℝ → F) (hg : ∀ k, ContDiffAt ℝ n (g k) 0) :
    iteratedDeriv n (fun ξ : ℝ ↦ ∑ k : ι, a k • g k ξ) 0 =
      ∑ k : ι, a k • iteratedDeriv n (g k) 0 := by
  rw [iteratedDeriv_fun_sum]
  · exact Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_fun_const_smul (hg k) (a k)
  · exact fun k _ ↦ (hg k).const_smul (a k)

private lemma partialX_zcsOmega2D [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 1 (f (p i'))) :
    partialX (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialX (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialX_apply]; simp_rw [zcsOmega2D_apply, add_zero]; rw [deriv_zcs_sum]
  · exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [deriv_comp_const_add (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2) 0,
        add_zero, partialX_apply]
  · exact fun ij ↦ (contDiff_sliceX (hdiff ij.1) (x ij.2) (y ij.2)).differentiable one_ne_zero 0

private lemma partialY_zcsOmega2D [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 1 (f (p i'))) :
    partialY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialY (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialY_apply]; simp_rw [zcsOmega2D_apply, add_zero]; rw [deriv_zcs_sum]
  · exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [deriv_comp_const_add (fun η ↦ f (p ij.1) (x ij.2, η)) (y ij.2) 0,
        add_zero, partialY_apply]
  · exact fun ij ↦ (contDiff_sliceY (hdiff ij.1) (x ij.2) (y ij.2)).differentiable one_ne_zero 0

private lemma partialXX_zcsOmega2D [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    partialXX (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialXX (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialXX_apply]; simp_rw [zcsOmega2D_apply, add_zero]; rw [iteratedDeriv_zcs_sum]
  · exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [congrFun (iteratedDeriv_comp_const_add 2 (fun ξ ↦ f (p ij.1) (ξ, y ij.2)) (x ij.2)) 0,
        add_zero, partialXX_apply]
  · exact fun ij ↦ (contDiff_sliceX (hdiff ij.1) (x ij.2) (y ij.2)).contDiffAt

private lemma partialYY_zcsOmega2D [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    partialYY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialYY (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialYY_apply]; simp_rw [zcsOmega2D_apply, add_zero]; rw [iteratedDeriv_zcs_sum]
  · exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [congrFun (iteratedDeriv_comp_const_add 2 (fun η ↦ f (p ij.1) (x ij.2, η)) (y ij.2)) 0,
        add_zero, partialYY_apply]
  · exact fun ij ↦ (contDiff_sliceY (hdiff ij.1) (x ij.2) (y ij.2)).contDiffAt

private lemma partialXY_zcsOmega2D [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ)
    (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    partialXY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 =
      ∑ ij : ιp × ιx, a ij • partialXY (f (p ij.1)) (x ij.2) (y ij.2) := by
  rw [partialXY_apply]
  have hinner (ξ : ℝ) : deriv (fun η : ℝ ↦ zcsOmega2D f p x y a ξ η) 0 =
      ∑ ij : ιp × ιx, a ij • partialY (f (p ij.1)) (x ij.2 + ξ) (y ij.2) := by
    simp_rw [zcsOmega2D_apply]; rw [deriv_zcs_sum]
    · exact Finset.sum_congr rfl fun ij _ ↦ by
        rw [deriv_comp_const_add (fun η ↦ f (p ij.1) (x ij.2 + ξ, η)) (y ij.2) 0,
          add_zero, partialY_apply]
    · exact fun ij ↦ (contDiff_sliceY ((hdiff ij.1).of_le one_le_two) (x ij.2 + ξ)
        (y ij.2)).differentiable one_ne_zero 0
  simp_rw [hinner]; rw [deriv_zcs_sum]
  · exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [deriv_comp_const_add (fun ξ ↦ partialY (f (p ij.1)) ξ (y ij.2)) (x ij.2) 0,
        add_zero, partialXY_apply]; simp_rw [partialY_apply]
  · exact fun ij ↦ ((contDiff_one_partialY (hdiff ij.1) (y ij.2)).comp
      (contDiff_const.add contDiff_id)).differentiable one_ne_zero 0

private lemma update_sum_eq [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [AddCommGroup F] [Module ℝ F] (a : ιp × ιx → ℝ) (D : ιp × ιx → F)
    (i : ιp) (j : ιx) (t : ℝ) :
    ∑ k : ιp × ιx, Function.update a (i, j) t k • D k =
      t • D (i, j) + (∑ k : ιp × ιx, a k • D k - a (i, j) • D (i, j)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)), Function.update_self]
  have hrest :
      ∑ k ∈ Finset.univ.erase (i, j), Function.update a (i, j) t k • D k =
      ∑ k ∈ Finset.univ.erase (i, j), a k • D k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j))]; abel

private lemma zcs2D_op_hasDerivAt [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (L : (ℝ × ℝ → F) → F) (D : (ℝ × ℝ → F) → ℝ → ℝ → F)
    (hL : ∀ a', L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a' z.1 z.2) =
      ∑ k : ιp × ιx, a' k • D (f (p k.1)) (x k.2) (y k.2)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) z.1 z.2))
      (D (f (p i)) (x j) (y j)) t := by
  let Dk : ιp × ιx → F := fun k ↦ D (f (p k.1)) (x k.2) (y k.2)
  have hfun : (fun s : ℝ ↦
      L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) z.1 z.2)) =
      fun s : ℝ ↦ s • Dk (i, j) + (∑ k, a k • Dk k - a (i, j) • Dk (i, j)) :=
    funext fun s ↦ (hL _).trans (update_sum_eq a Dk i j s)
  rw [hfun]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Dk (i, j))).add_const _

private lemma zcs2D_op_contDiff [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ) (a : ιp × ιx → ℝ) (i : ιp) (j : ιx)
    (L : (ℝ × ℝ → ℝ) → ℝ) (D : (ℝ × ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hL : ∀ a', L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a' z.1 z.2) =
      ∑ k : ιp × ιx, a' k • D (f (p k.1)) (x k.2) (y k.2)) :
    ContDiff ℝ 2 (fun s : ℝ ↦
      L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) z.1 z.2)) := by
  have hfun : (fun s : ℝ ↦
      L (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y (Function.update a (i, j) s) z.1 z.2)) =
      fun s : ℝ ↦ s * D (f (p i)) (x j) (y j) +
        (∑ k, a k * D (f (p k.1)) (x k.2) (y k.2) - a (i, j) * D (f (p i)) (x j) (y j)) :=
    funext fun s ↦ (hL _).trans (update_sum_eq a (fun k ↦ D (f (p k.1)) (x k.2) (y k.2)) i j s)
  rw [hfun]; exact (contDiff_id.mul contDiff_const).add contDiff_const

/-- ZCS recovery of `∂u_{ij}/∂x_j` from `zcsOmega2D`. -/
theorem zcs2D_partialX [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 1 (f (p i'))) :
    deriv (fun t ↦ partialX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) =
      partialX (f (p i)) (x j) (y j) :=
  (zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialX u 0 0) partialX
    (fun a' ↦ partialX_zcsOmega2D f p x y a' hdiff) _).deriv

/-- ZCS recovery of `∂u_{ij}/∂y_j` from `zcsOmega2D`. -/
theorem zcs2D_partialY [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 1 (f (p i'))) :
    deriv (fun t ↦ partialY (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) =
      partialY (f (p i)) (x j) (y j) :=
  (zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialY u 0 0) partialY
    (fun a' ↦ partialY_zcsOmega2D f p x y a' hdiff) _).deriv

/-- ZCS recovery of `∂²u_{ij}/∂x_j²` from `zcsOmega2D`. -/
theorem zcs2D_partialXX [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    deriv (fun t ↦ partialXX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) =
      partialXX (f (p i)) (x j) (y j) :=
  (zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialXX u 0 0) partialXX
    (fun a' ↦ partialXX_zcsOmega2D f p x y a' hdiff) _).deriv

/-- ZCS recovery of `∂²u_{ij}/∂y_j²` from `zcsOmega2D`. -/
theorem zcs2D_partialYY [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    deriv (fun t ↦ partialYY (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) =
      partialYY (f (p i)) (x j) (y j) :=
  (zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialYY u 0 0) partialYY
    (fun a' ↦ partialYY_zcsOmega2D f p x y a' hdiff) _).deriv

/-- ZCS recovery of `∂²u_{ij}/(∂x_j ∂y_j)` from `zcsOmega2D`. -/
theorem zcs2D_partialXY [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    deriv (fun t ↦ partialXY (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) =
      partialXY (f (p i)) (x j) (y j) :=
  (zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialXY u 0 0) partialXY
    (fun a' ↦ partialXY_zcsOmega2D f p x y a' hdiff) _).deriv

/-- The paper's 2D nonlinear PDE residual `u_x + u_y + u_{xy} + u_x u_y + u_{xx} u_{yy}`
(Section 2.3). -/
noncomputable def exampleNonlinearPDE2D (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialX u x y + partialY u x y + partialXY u x y +
    partialX u x y * partialY u x y + partialXX u x y * partialYY u x y

@[simp]
lemma exampleNonlinearPDE2D_apply (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    exampleNonlinearPDE2D u x y =
      partialX u x y + partialY u x y + partialXY u x y +
        partialX u x y * partialY u x y + partialXX u x y * partialYY u x y := by rfl

/-- Term-by-term ZCS evaluation of `exampleNonlinearPDE2D` at `(z_x, z_y) = (0, 0)`
(Section 2.3). -/
theorem zcs2D_exampleNonlinearPDE_termwise [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    deriv (fun t ↦ partialX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) +
      deriv (fun t ↦ partialY (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) +
      deriv (fun t ↦ partialXY (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) +
      deriv (fun t ↦ partialX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) *
      deriv (fun t ↦ partialY (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) +
      deriv (fun t ↦ partialXX (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) *
      deriv (fun t ↦ partialYY (fun z : ℝ × ℝ ↦
        zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) =
      exampleNonlinearPDE2D (f (p i)) (x j) (y j) := by
  have h1 : ∀ i', ContDiff ℝ 1 (f (p i')) := fun i' ↦ (hdiff i').of_le one_le_two
  rw [zcs2D_partialX f p x y a i j h1, zcs2D_partialY f p x y a i j h1,
    zcs2D_partialXY f p x y a i j hdiff, zcs2D_partialXX f p x y a i j hdiff,
    zcs2D_partialYY f p x y a i j hdiff, exampleNonlinearPDE2D_apply]

private lemma iteratedDeriv_two_mul_constDeriv {A B : ℝ → ℝ} {a' b' t₀ : ℝ}
    (hA : ∀ t, HasDerivAt A a' t) (hB : ∀ t, HasDerivAt B b' t) :
    iteratedDeriv (2 : ℕ) (fun t ↦ A t * B t) t₀ = 2 * (a' * b') := by
  have hd1 : deriv (fun t ↦ A t * B t) = fun t ↦ a' * B t + A t * b' :=
    funext fun t ↦ ((hA t).mul (hB t)).deriv
  have hd2 : HasDerivAt (fun t ↦ a' * B t + A t * b') (a' * b' + a' * b') t₀ :=
    ((hB t₀).const_mul a').add ((hA t₀).mul_const b')
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]; ring

/-- Collected linear + quadratic ZCS evaluation of `exampleNonlinearPDE2D` at `(z_x, z_y) = (0, 0)`
(Section 2.3; matches the paper's intended `z_y = 0` evaluation). -/
theorem zcs2D_exampleNonlinearPDE_collected [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] (f : P → ℝ × ℝ → ℝ) (p : ιp → P) (x y : ιx → ℝ)
    (a : ιp × ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    deriv (fun t ↦ partialX (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
        partialY (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
        partialXY (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) +
      (1 / 2 : ℝ) * iteratedDeriv (2 : ℕ) (fun t ↦ partialX (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0 *
        partialY (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
        partialXX (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0 *
        partialYY (fun z : ℝ × ℝ ↦
          zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0) (a (i, j)) =
      exampleNonlinearPDE2D (f (p i)) (x j) (y j) := by
  have h1 : ∀ i', ContDiff ℝ 1 (f (p i')) := fun i' ↦ (hdiff i').of_le one_le_two
  have hX := zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialX u 0 0) partialX
    (fun a' ↦ partialX_zcsOmega2D f p x y a' h1)
  have hY := zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialY u 0 0) partialY
    (fun a' ↦ partialY_zcsOmega2D f p x y a' h1)
  have hXX := zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialXX u 0 0) partialXX
    (fun a' ↦ partialXX_zcsOmega2D f p x y a' hdiff)
  have hYY := zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialYY u 0 0) partialYY
    (fun a' ↦ partialYY_zcsOmega2D f p x y a' hdiff)
  have hXY := zcs2D_op_hasDerivAt f p x y a i j (fun u ↦ partialXY u 0 0) partialXY
    (fun a' ↦ partialXY_zcsOmega2D f p x y a' hdiff)
  have hlin : deriv (fun t ↦
      partialX (fun z ↦ zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
      partialY (fun z ↦ zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0 +
      partialXY (fun z ↦ zcsOmega2D f p x y (Function.update a (i, j) t) z.1 z.2) 0 0)
      (a (i, j)) = partialX (f (p i)) (x j) (y j) + partialY (f (p i)) (x j) (y j) +
        partialXY (f (p i)) (x j) (y j) :=
    (((hX (a (i, j))).fun_add (hY (a (i, j)))).fun_add (hXY (a (i, j)))).deriv
  rw [hlin, iteratedDeriv_fun_add]
  · rw [iteratedDeriv_two_mul_constDeriv hX hY, iteratedDeriv_two_mul_constDeriv hXX hYY,
      exampleNonlinearPDE2D_apply]; ring
  · exact ((zcs2D_op_contDiff f p x y a i j (fun u ↦ partialX u 0 0) partialX
      (fun a' ↦ partialX_zcsOmega2D f p x y a' h1)).mul (zcs2D_op_contDiff f p x y a i j
      (fun u ↦ partialY u 0 0) partialY (fun a' ↦ partialY_zcsOmega2D f p x y a' h1))).contDiffAt
  · exact ((zcs2D_op_contDiff f p x y a i j (fun u ↦ partialXX u 0 0) partialXX
      (fun a' ↦ partialXX_zcsOmega2D f p x y a' hdiff)).mul (zcs2D_op_contDiff f p x y a i j
      (fun u ↦ partialYY u 0 0) partialYY
      (fun a' ↦ partialYY_zcsOmega2D f p x y a' hdiff))).contDiffAt

end TwoDimZCS

section Algorithm1

variable {ιp ιx : Type*} {P F : Type*}

private lemma deriv_sum_update_eval [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ιx → ℝ → F) (x : ιx → ℝ) (k : ιx)
    (hd : DifferentiableAt ℝ (h k) (x k)) :
    deriv (fun ξ : ℝ ↦ ∑ m : ιx, h m (Function.update x k ξ m)) (x k) = deriv (h k) (x k) := by
  rw [deriv_fun_sum]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk : deriv (fun ξ ↦ h k (Function.update x k ξ k)) (x k) = deriv (h k) (x k) := by
      simp_rw [Function.update_self]
    have hrest : ∑ m ∈ Finset.univ.erase k,
        deriv (fun ξ ↦ h m (Function.update x k ξ m)) (x k) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hconst : (fun ξ ↦ h m (Function.update x k ξ m)) = fun _ ↦ h m (x m) :=
        funext fun ξ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hconst, deriv_const]
    rw [hk, hrest, add_zero]
  · intro m _; by_cases hmk : m = k
    · subst hmk; simpa only [Function.update_self] using hd
    · have hconst : (fun ξ ↦ h m (Function.update x k ξ m)) = fun _ ↦ h m (x m) :=
        funext fun ξ ↦ by rw [Function.update_of_ne hmk]
      rw [hconst]; exact differentiableAt_const _

private lemma loopGradX_eq_partialX [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P)
    (x y : ιx → ℝ) (i : ιp) (k : ιx) (hdiff : ContDiff ℝ 1 (f (p i))) :
    loopGradX f p x y i k = partialX (f (p i)) (x k) (y k) := by
  rw [loopGradX_apply, partialX_apply]
  exact deriv_sum_update_eval (fun m ξ ↦ f (p i) (ξ, y m)) x k
    ((hdiff.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero (x k))

private lemma loopGradY_eq_partialY [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P)
    (x y : ιx → ℝ) (i : ιp) (k : ιx) (hdiff : ContDiff ℝ 1 (f (p i))) :
    loopGradY f p x y i k = partialY (f (p i)) (x k) (y k) := by
  rw [loopGradY_apply, partialY_apply]
  exact deriv_sum_update_eval (fun m η ↦ f (p i) (x m, η)) y k
    ((hdiff.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero (y k))

/-- Correctness of the loop-based baseline Laplacian in Algorithm 1. -/
theorem loopLaplacianAlgorithm_eq_laplacian [Fintype ιx] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → ℝ × ℝ → F) (p : ιp → P)
    (x y : ιx → ℝ) (i : ιp) (j : ιx) (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    loopLaplacianAlgorithm f p x y i j =
      partialXX (f (p i)) (x j) (y j) + partialYY (f (p i)) (x j) (y j) := by
  have hdiffi : ContDiff ℝ 2 (f (p i)) := hdiff i
  have hdiffi1 : ContDiff ℝ 1 (f (p i)) := hdiffi.of_le one_le_two
  rw [loopLaplacianAlgorithm_def]
  have hXfun : ∀ ξ, ∑ k : ιx, loopGradX f p (Function.update x j ξ) y i k =
      ∑ k : ιx, partialX (f (p i)) (Function.update x j ξ k) (y k) := fun ξ ↦
    Finset.sum_congr rfl fun k _ ↦ loopGradX_eq_partialX f p _ y i k hdiffi1
  have hYfun : ∀ η, ∑ k : ιx, loopGradY f p x (Function.update y j η) i k =
      ∑ k : ιx, partialY (f (p i)) (x k) (Function.update y j η k) := fun η ↦
    Finset.sum_congr rfl fun k _ ↦ loopGradY_eq_partialY f p x _ i k hdiffi1
  simp_rw [hXfun, hYfun]
  have hs := deriv_sum_update_eval (fun k ξ ↦ partialX (f (p i)) ξ (y k)) x j
    ((contDiff_one_partialX hdiffi (y j)).differentiable one_ne_zero (x j))
  have ht := deriv_sum_update_eval (fun k η ↦ partialY (f (p i)) (x k) η) y j
    ((contDiff_one_partialY_y hdiffi (x j)).differentiable one_ne_zero (y j))
  rw [hs, ht]; simp_rw [partialX_apply, partialY_apply]
  rw [partialXX_apply, partialYY_apply, show (2 : ℕ) = 1 + 1 from rfl,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]

/-- Correctness of the ZCS Laplacian in Algorithm 1. -/
theorem zcsLaplacianAlgorithm_eq_laplacian [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (j : ιx)
    (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    zcsLaplacianAlgorithm f p x y i j =
      partialXX (f (p i)) (x j) (y j) + partialYY (f (p i)) (x j) (y j) := by
  rw [zcsLaplacianAlgorithm_def]
  have hsEq : ∀ (a : ιp × ιx → ℝ),
      deriv (fun ξ : ℝ ↦ deriv (fun ξ' : ℝ ↦ zcsOmega2D f p x y a ξ' 0) ξ) 0 =
        partialXX (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 := fun _ ↦ by
    rw [partialXX_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have htEq : ∀ (a : ιp × ιx → ℝ),
      deriv (fun η : ℝ ↦ deriv (fun η' : ℝ ↦ zcsOmega2D f p x y a 0 η') η) 0 =
        partialYY (fun z : ℝ × ℝ ↦ zcsOmega2D f p x y a z.1 z.2) 0 0 := fun _ ↦ by
    rw [partialYY_apply, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simp_rw [hsEq, htEq]
  let a0 : ιp × ιx → ℝ := fun _ ↦ 1
  have hXX := zcs2D_op_hasDerivAt f p x y a0 i j (fun u ↦ partialXX u 0 0) partialXX
    (fun a' ↦ partialXX_zcsOmega2D f p x y a' hdiff) (a0 (i, j))
  have hYY := zcs2D_op_hasDerivAt f p x y a0 i j (fun u ↦ partialYY u 0 0) partialYY
    (fun a' ↦ partialYY_zcsOmega2D f p x y a' hdiff) (a0 (i, j))
  exact (hXX.fun_add hYY).deriv

/-- Equivalence between ZCS Algorithm 1 and the loop-based baseline. -/
theorem zcsLaplacianAlgorithm_eq_loopLaplacianAlgorithm [Fintype ιp] [Fintype ιx]
    [DecidableEq ιp] [DecidableEq ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ × ℝ → F) (p : ιp → P) (x y : ιx → ℝ) (i : ιp) (j : ιx)
    (hdiff : ∀ i', ContDiff ℝ 2 (f (p i'))) :
    zcsLaplacianAlgorithm f p x y i j = loopLaplacianAlgorithm f p x y i j := by
  rw [zcsLaplacianAlgorithm_eq_laplacian f p x y i j hdiff,
    loopLaplacianAlgorithm_eq_laplacian f p x y i j hdiff]

end Algorithm1

section TauCetiPDEBridge

variable {F : Type*}

/-- Canonical embedding of `ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
def toEuclid2 (xy : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![xy.1, xy.2]

@[simp]
lemma toEuclid2_apply (x y : ℝ) :
    toEuclid2 (x, y) = WithLp.toLp 2 ![x, y] := by rfl

/-- Canonical projection from `EuclideanSpace ℝ (Fin 2)` onto `ℝ × ℝ`. -/
def ofEuclid2 (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (v 0, v 1)

@[simp]
lemma ofEuclid2_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ofEuclid2 v = (v 0, v 1) := by rfl

lemma ofEuclid2_toEuclid2 (xy : ℝ × ℝ) :
    ofEuclid2 (toEuclid2 xy) = xy := by
  cases xy; rfl

lemma toEuclid2_ofEuclid2 (v : EuclideanSpace ℝ (Fin 2)) :
    toEuclid2 (ofEuclid2 v) = v := by
  ext i; fin_cases i <;> rfl

private noncomputable def ofEuclid2CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) 0) (EuclideanSpace.proj (𝕜 := ℝ) 1)

private lemma ofEuclid2CLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    ofEuclid2CLM v = (v 0, v 1) := by rfl

private lemma ofEuclid2CLM_toLp (x y : ℝ) :
    ofEuclid2CLM (WithLp.toLp 2 ![x, y]) = (x, y) := by
  simp [ofEuclid2CLM_apply]

private lemma ofEuclid2CLM_single_zero :
    ofEuclid2CLM (EuclideanSpace.single 0 (1 : ℝ)) = (1, 0) := by
  simp [ofEuclid2CLM_apply]

private lemma ofEuclid2CLM_single_one :
    ofEuclid2CLM (EuclideanSpace.single 1 (1 : ℝ)) = (0, 1) := by
  simp [ofEuclid2CLM_apply]

private lemma differentiable_partialX_uncurry [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ partialX u p.1 p.2) := by
  have hd := hu.differentiable (by norm_num)
  have hfun : (fun p : ℝ × ℝ ↦ partialX u p.1 p.2) = fun p ↦ fderiv ℝ u p (1, 0) :=
    funext fun p ↦ by
      rw [partialX_apply]
      exact ((hd p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  rw [hfun]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const).differentiable one_ne_zero

private lemma differentiable_partialY_uncurry [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ partialY u p.1 p.2) := by
  have hd := hu.differentiable (by norm_num)
  have hfun : (fun p : ℝ × ℝ ↦ partialY u p.1 p.2) = fun p ↦ fderiv ℝ u p (0, 1) :=
    funext fun p ↦ partialY_eq_fderiv hd p.1 p.2
  rw [hfun]
  exact ((hu.fderiv_right le_rfl).clm_apply contDiff_const).differentiable one_ne_zero

/-- Agreement of `partialX` on `ℝ × ℝ` with coordinate `0` of `TauCeti.PDE.partialDeriv` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem partialX_eq_tauCeti_partialDeriv [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : Differentiable ℝ u) (x y : ℝ) :
    partialX u x y =
      PaperLib.Analysis.PDE.partialDeriv 0 (fun v ↦ u (v 0, v 1)) (WithLp.toLp 2 ![x, y]) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have hcomp : HasFDerivAt (fun v ↦ u (v 0, v 1))
      ((fderiv ℝ u (x, y)).comp ofEuclid2CLM) v₀ := by
    have h1 : HasFDerivAt u (fderiv ℝ u (ofEuclid2CLM v₀)) (ofEuclid2CLM v₀) :=
      (hu (ofEuclid2CLM v₀)).hasFDerivAt
    rw [ofEuclid2CLM_toLp] at h1
    exact h1.comp v₀ ofEuclid2CLM.hasFDerivAt
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ofEuclid2CLM_single_zero, partialX_apply]
  exact ((hu (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv

/-- Agreement of `partialY` on `ℝ × ℝ` with coordinate `1` of `TauCeti.PDE.partialDeriv` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem partialY_eq_tauCeti_partialDeriv [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : Differentiable ℝ u) (x y : ℝ) :
    partialY u x y =
      PaperLib.Analysis.PDE.partialDeriv 1 (fun v ↦ u (v 0, v 1)) (WithLp.toLp 2 ![x, y]) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have hcomp : HasFDerivAt (fun v ↦ u (v 0, v 1))
      ((fderiv ℝ u (x, y)).comp ofEuclid2CLM) v₀ := by
    have h1 : HasFDerivAt u (fderiv ℝ u (ofEuclid2CLM v₀)) (ofEuclid2CLM v₀) :=
      (hu (ofEuclid2CLM v₀)).hasFDerivAt
    rw [ofEuclid2CLM_toLp] at h1
    exact h1.comp v₀ ofEuclid2CLM.hasFDerivAt
  rw [PaperLib.Analysis.PDE.partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ofEuclid2CLM_single_one, partialY_eq_fderiv hu x y]

/-- Agreement of the 2D coordinate Laplacian `partialXX u x y + partialYY u x y` on `ℝ × ℝ` with
`Laplacian.laplacian` on `EuclideanSpace ℝ (Fin 2)` via
`TauCeti.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt`. -/
theorem laplacian2D_eq_tauCeti_laplacian [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    partialXX u x y + partialYY u x y =
      Δ (fun v : EuclideanSpace ℝ (Fin 2) ↦ u (v 0, v 1)) (WithLp.toLp 2 ![x, y]) := by
  let uE : EuclideanSpace ℝ (Fin 2) → F := fun v ↦ u (v 0, v 1)
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have huE : ContDiff ℝ 2 uE := hu.comp ofEuclid2CLM.contDiff
  rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt huE.contDiffAt,
    Fin.sum_univ_two]
  have hp0 : PaperLib.Analysis.PDE.partialDeriv 0 uE = fun v ↦ partialX u (v 0) (v 1) := by
    ext v
    have hv : WithLp.toLp 2 ![v 0, v 1] = v := toEuclid2_ofEuclid2 v
    calc PaperLib.Analysis.PDE.partialDeriv 0 uE v
        = PaperLib.Analysis.PDE.partialDeriv 0 uE (WithLp.toLp 2 ![v 0, v 1]) := by rw [hv]
      _ = partialX u (v 0) (v 1) :=
          (partialX_eq_tauCeti_partialDeriv (hu.differentiable (by norm_num)) (v 0) (v 1)).symm
  have hp1 : PaperLib.Analysis.PDE.partialDeriv 1 uE = fun v ↦ partialY u (v 0) (v 1) := by
    ext v
    have hv : WithLp.toLp 2 ![v 0, v 1] = v := toEuclid2_ofEuclid2 v
    calc PaperLib.Analysis.PDE.partialDeriv 1 uE v
        = PaperLib.Analysis.PDE.partialDeriv 1 uE (WithLp.toLp 2 ![v 0, v 1]) := by rw [hv]
      _ = partialY u (v 0) (v 1) :=
          (partialY_eq_tauCeti_partialDeriv (hu.differentiable (by norm_num)) (v 0) (v 1)).symm
  rw [hp0, hp1,
    ← partialX_eq_tauCeti_partialDeriv (differentiable_partialX_uncurry hu) x y,
    ← partialY_eq_tauCeti_partialDeriv (differentiable_partialY_uncurry hu) x y]
  have hxx : partialX (fun p : ℝ × ℝ ↦ partialX u p.1 p.2) x y = partialXX u x y := by
    rw [partialX_apply, partialXX_apply, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one]
    simp_rw [partialX_apply]
  have hyy : partialY (fun p : ℝ × ℝ ↦ partialY u p.1 p.2) x y = partialYY u x y := by
    rw [partialY_apply, partialYY_apply, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one]
    simp_rw [partialY_apply]
  rw [hxx, hyy]

end TauCetiPDEBridge

section StructuredGrid

variable {F : Type*}

/-- Uniform 2D `x`-coordinate grid `x_{I,J} = x₀ + I * Δx`. -/
def uniformGridX (x₀ Δx : ℝ) (idx : ℤ × ℤ) : ℝ := x₀ + (idx.1 : ℝ) * Δx

@[simp]
lemma uniformGridX_apply (x₀ Δx : ℝ) (I J : ℤ) :
    uniformGridX x₀ Δx (I, J) = x₀ + (I : ℝ) * Δx := by rfl

/-- Uniform 2D `y`-coordinate grid `y_{I,J} = y₀ + J * Δy`. -/
def uniformGridY (y₀ Δy : ℝ) (idx : ℤ × ℤ) : ℝ := y₀ + (idx.2 : ℝ) * Δy

@[simp]
lemma uniformGridY_apply (y₀ Δy : ℝ) (I J : ℤ) :
    uniformGridY y₀ Δy (I, J) = y₀ + (J : ℝ) * Δy := by rfl

private lemma uniformGridX_add (x₀ Δx z : ℝ) :
    (fun idx ↦ uniformGridX x₀ Δx idx + z) = uniformGridX (x₀ + z) Δx :=
  funext fun ⟨_, _⟩ ↦ by simp only [uniformGridX_apply]; ring

private lemma uniformGridY_add (y₀ Δy z : ℝ) :
    (fun idx ↦ uniformGridY y₀ Δy idx + z) = uniformGridY (y₀ + z) Δy :=
  funext fun ⟨_, _⟩ ↦ by simp only [uniformGridY_apply]; ring

/-- Translation invariance of a 2D grid operator evaluated on a fixed pair of coordinate grids
(Section 4). -/
def IsGridTranslationInvariantOn (Δx Δy : ℝ)
    (U : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) → ℤ × ℤ → F) (xGrid yGrid : ℤ × ℤ → ℝ) : Prop :=
  ∀ (I J : ℤ),
    U xGrid yGrid (I + 1, J) = U (fun idx ↦ xGrid idx + Δx) yGrid (I, J) ∧
    U xGrid yGrid (I, J + 1) = U xGrid (fun idx ↦ yGrid idx + Δy) (I, J)

lemma isGridTranslationInvariantOn_def (Δx Δy : ℝ)
    (U : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) → ℤ × ℤ → F) (xGrid yGrid : ℤ × ℤ → ℝ) :
    IsGridTranslationInvariantOn Δx Δy U xGrid yGrid ↔
      ∀ (I J : ℤ),
        U xGrid yGrid (I + 1, J) = U (fun idx ↦ xGrid idx + Δx) yGrid (I, J) ∧
        U xGrid yGrid (I, J + 1) = U xGrid (fun idx ↦ yGrid idx + Δy) (I, J) := Iff.rfl

/-- Translation invariance of a 2D grid operator restricted to an interior pixel box
`[Imin, Imax] × [Jmin, Jmax]` (Section 4). -/
def IsGridTranslationInvariantOnBox (Imin Imax Jmin Jmax : ℤ) (Δx Δy : ℝ)
    (U : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) → ℤ × ℤ → F) (xGrid yGrid : ℤ × ℤ → ℝ) : Prop :=
  ∀ I J : ℤ, Imin ≤ I → I ≤ Imax → Jmin ≤ J → J ≤ Jmax →
    U xGrid yGrid (I + 1, J) = U (fun idx ↦ xGrid idx + Δx) yGrid (I, J) ∧
    U xGrid yGrid (I, J + 1) = U xGrid (fun idx ↦ yGrid idx + Δy) (I, J)

lemma isGridTranslationInvariantOnBox_def (Imin Imax Jmin Jmax : ℤ) (Δx Δy : ℝ)
    (U : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) → ℤ × ℤ → F) (xGrid yGrid : ℤ × ℤ → ℝ) :
    IsGridTranslationInvariantOnBox Imin Imax Jmin Jmax Δx Δy U xGrid yGrid ↔
      ∀ I J : ℤ, Imin ≤ I → I ≤ Imax → Jmin ≤ J → J ≤ Jmax →
        U xGrid yGrid (I + 1, J) = U (fun idx ↦ xGrid idx + Δx) yGrid (I, J) ∧
        U xGrid yGrid (I, J + 1) = U xGrid (fun idx ↦ yGrid idx + Δy) (I, J) := Iff.rfl

/-- Every pointwise operator `U(x, y)_{I,J} = g(x_{I,J}, y_{I,J})` satisfies grid translation
invariance on any uniform grid. -/
theorem pointwise_isGridTranslationInvariantOn (g : ℝ × ℝ → F) (x₀ y₀ Δx Δy : ℝ) :
    IsGridTranslationInvariantOn Δx Δy (fun xGrid yGrid idx ↦ g (xGrid idx, yGrid idx))
      (uniformGridX x₀ Δx) (uniformGridY y₀ Δy) := fun _ _ ↦ ⟨
  by simp only [uniformGridX_apply, uniformGridY_apply, Int.cast_add, Int.cast_one]; ring_nf,
  by simp only [uniformGridX_apply, uniformGridY_apply, Int.cast_add, Int.cast_one]; ring_nf⟩

/-- Every finite-stencil convolution operator without boundary padding satisfies grid translation
invariance on any uniform grid. -/
theorem stencil_isGridTranslationInvariantOn {ι : Type*} (S : Finset ι) (s : ι → ℤ × ℤ)
    (w : ι → ℝ) (g : ℝ × ℝ → F) [AddCommMonoid F] [Module ℝ F] (x₀ y₀ Δx Δy : ℝ) :
    IsGridTranslationInvariantOn Δx Δy
      (fun xGrid yGrid idx ↦ ∑ k ∈ S, w k • g (xGrid (idx.1 + (s k).1, idx.2 + (s k).2),
        yGrid (idx.1 + (s k).1, idx.2 + (s k).2)))
      (uniformGridX x₀ Δx) (uniformGridY y₀ Δy) := fun _ _ ↦
  ⟨Finset.sum_congr rfl fun k _ ↦ by
      simp only [uniformGridX_apply, uniformGridY_apply, Int.cast_add, Int.cast_one]; ring_nf,
   Finset.sum_congr rfl fun k _ ↦ by
      simp only [uniformGridX_apply, uniformGridY_apply, Int.cast_add, Int.cast_one]; ring_nf⟩

/-- Zero-padding at boundary pixels (`I < 0`) breaks translation invariance (Section 4). -/
theorem not_isGridTranslationInvariantOn_padded :
    ¬ IsGridTranslationInvariantOn (1 : ℝ) (1 : ℝ)
      (fun xGrid _ idx ↦ if 0 ≤ idx.1 then xGrid idx + 1 else (0 : ℝ))
      (uniformGridX 0 1) (uniformGridY 0 1) := by
  intro h; have h0 := (h (-1) 0).1; simp at h0

private lemma partials_shift_eq [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ × ℝ → F) (a b : ℝ) :
    let uShift : ℝ × ℝ → F := fun z ↦ u (a + z.1, b + z.2)
    partialX uShift 0 0 = partialX u a b ∧ partialY uShift 0 0 = partialY u a b ∧
    partialXX uShift 0 0 = partialXX u a b ∧ partialYY uShift 0 0 = partialYY u a b ∧
    partialXY uShift 0 0 = partialXY u a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [partialX_apply, partialX_apply]; simp only [add_zero]
    rw [deriv_comp_const_add (fun ξ ↦ u (ξ, b)) a 0, add_zero]
  · rw [partialY_apply, partialY_apply]; simp only [add_zero]
    rw [deriv_comp_const_add (fun η ↦ u (a, η)) b 0, add_zero]
  · rw [partialXX_apply, partialXX_apply]
    simp only [add_zero, congrFun (iteratedDeriv_comp_const_add 2 (fun ξ ↦ u (ξ, b)) a) 0]
  · rw [partialYY_apply, partialYY_apply]
    simp only [add_zero, congrFun (iteratedDeriv_comp_const_add 2 (fun η ↦ u (a, η)) b) 0]
  · rw [partialXY_apply, partialXY_apply]
    have hinner (ξ : ℝ) :
        deriv (fun η ↦ u (a + ξ, b + η)) 0 = deriv (fun η ↦ u (a + ξ, η)) b := by
      rw [deriv_comp_const_add (fun η ↦ u (a + ξ, η)) b 0, add_zero]
    simp_rw [hinner]; rw [deriv_comp_const_add (fun ξ ↦ deriv (fun η ↦ u (ξ, η)) b) a 0, add_zero]

private lemma uniformGrid_shift_induction {P : ℝ → ℤ → F} {step : ℝ}
    (hstep : ∀ a k, P a (k + 1) = P (a + step) k) (a : ℝ) (k : ℤ) :
    P a k = P (a + (k : ℝ) * step) 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [hstep, ih]; congr 1; push_cast; ring
  | pred k ih =>
    have hprev := hstep (a - step) (-↑k - 1)
    rw [show ((-↑k - 1 : ℤ) + 1) = -↑k by ring, show a - step + step = a by ring] at hprev
    rw [← hprev, ih]; congr 1; push_cast; ring

/-- Forward direction ("if", Section 4): for any operator translation-invariant on all uniform
grids, ZCS scalar shifts compute the exact partial derivatives of the induced continuum field
`uField(x, y) = U(uniformGridX x Δx, uniformGridY y Δy)_{0,0}`. -/
theorem uniformGrid_isGridTranslationInvariantOn_zcs_partials [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Δx Δy : ℝ) {U : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) → ℤ × ℤ → F}
    (hU : ∀ x₀ y₀ : ℝ,
      IsGridTranslationInvariantOn Δx Δy U (uniformGridX x₀ Δx) (uniformGridY y₀ Δy))
    (x₀ y₀ : ℝ) (I J : ℤ) :
    let uField : ℝ × ℝ → F := fun p ↦ U (uniformGridX p.1 Δx) (uniformGridY p.2 Δy) (0, 0)
    let uGrid : ℝ × ℝ → F := fun z ↦
      U (fun idx ↦ uniformGridX x₀ Δx idx + z.1) (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (I, J)
    partialX uGrid 0 0 = partialX uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialY uGrid 0 0 = partialY uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialXX uGrid 0 0 = partialXX uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialYY uGrid 0 0 = partialYY uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialXY uGrid 0 0 = partialXY uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) := by
  intro uField uGrid
  have hxStep (a b k) : U (uniformGridX a Δx) (uniformGridY b Δy) (k + 1, J) =
      U (uniformGridX (a + Δx) Δx) (uniformGridY b Δy) (k, J) := by
    simpa only [uniformGridX_add] using (hU a b k J).1
  have hyStep (a b k) : U (uniformGridX a Δx) (uniformGridY b Δy) (0, k + 1) =
      U (uniformGridX a Δx) (uniformGridY (b + Δy) Δy) (0, k) := by
    simpa only [uniformGridY_add] using (hU a b 0 k).2
  have hfun : uGrid = fun z : ℝ × ℝ ↦
      uField (x₀ + (I : ℝ) * Δx + z.1, y₀ + (J : ℝ) * Δy + z.2) := by
    ext z
    change U (fun idx ↦ uniformGridX x₀ Δx idx + z.1)
      (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (I, J) =
      U (uniformGridX (x₀ + (I : ℝ) * Δx + z.1) Δx)
        (uniformGridY (y₀ + (J : ℝ) * Δy + z.2) Δy) (0, 0)
    rw [uniformGridX_add, uniformGridY_add,
      uniformGrid_shift_induction (P := fun a k ↦
        U (uniformGridX a Δx) (uniformGridY (y₀ + z.2) Δy) (k, J))
        (fun a k ↦ hxStep a (y₀ + z.2) k) (x₀ + z.1) I,
      uniformGrid_shift_induction (P := fun b k ↦
        U (uniformGridX (x₀ + z.1 + (I : ℝ) * Δx) Δx) (uniformGridY b Δy) (0, k))
        (fun b k ↦ hyStep (x₀ + z.1 + (I : ℝ) * Δx) b k) (y₀ + z.2) J,
      add_right_comm x₀ z.1 _, add_right_comm y₀ z.2 _]
  rw [hfun]; exact partials_shift_eq uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy)

/-- Converse direction ("only if", Section 4): if a grid operator `U` agrees with an underlying
continuum field `uField` under uniform coordinate shifts `(z_x, z_y)`, then `U` satisfies grid
translation invariance on every uniform grid `(uniformGridX x₀ Δx, uniformGridY y₀ Δy)`. -/
theorem zcs_partials_eq_implies_gridTranslationInvariant (Δx Δy : ℝ)
    {U : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) → ℤ × ℤ → F} {uField : ℝ × ℝ → F}
    (hagree : ∀ (x₀ y₀ : ℝ) (I J : ℤ) (zx zy : ℝ),
      U (fun idx ↦ uniformGridX x₀ Δx idx + zx) (fun idx ↦ uniformGridY y₀ Δy idx + zy) (I, J) =
        uField (x₀ + (I : ℝ) * Δx + zx, y₀ + (J : ℝ) * Δy + zy))
    (x₀ y₀ : ℝ) :
    IsGridTranslationInvariantOn Δx Δy U (uniformGridX x₀ Δx) (uniformGridY y₀ Δy) := by
  intro I J
  refine ⟨?_, ?_⟩
  · have h1 := hagree x₀ y₀ (I + 1) J 0 0
    have h2 := hagree x₀ y₀ I J Δx 0
    simp only [add_zero] at h1 h2
    rw [h1, h2]; congr 1; refine Prod.ext ?_ ?_ <;> (push_cast; ring)
  · have h1 := hagree x₀ y₀ I (J + 1) 0 0
    have h2 := hagree x₀ y₀ I J 0 Δy
    simp only [add_zero] at h1 h2
    rw [h1, h2]; congr 1; refine Prod.ext ?_ ?_ <;> (push_cast; ring)

/-- Converse obstruction (Section 4): if grid translation invariance fails on a uniform grid
`(uniformGridX x₀ Δx, uniformGridY y₀ Δy)`, then there exists a pixel `(I, J)` where the ZCS
shifted grid evaluation cannot match the `(0, 0)` reference evaluation at `z = (0, 0)`. -/
theorem not_zcs_shift_eq_of_not_gridTranslationInvariant (Δx Δy : ℝ)
    (U : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) → ℤ × ℤ → F) (x₀ y₀ : ℝ)
    (hnot : ¬ IsGridTranslationInvariantOn Δx Δy U
      (uniformGridX x₀ Δx) (uniformGridY y₀ Δy)) :
    ∃ I J : ℤ,
      (¬ ((fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX x₀ Δx idx + z.1)
            (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (I + 1, J)) (0, 0) =
          (fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX (x₀ + ((I + 1 : ℤ) : ℝ) * Δx) Δx idx + z.1)
            (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (0, 0)) (0, 0)) ∨
       ¬ ((fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX (x₀ + Δx) Δx idx + z.1)
            (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (I, J)) (0, 0) =
          (fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX (x₀ + ((I + 1 : ℤ) : ℝ) * Δx) Δx idx + z.1)
            (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (0, 0)) (0, 0))) ∨
      (¬ ((fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX x₀ Δx idx + z.1)
            (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (I, J + 1)) (0, 0) =
          (fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX x₀ Δx idx + z.1)
            (fun idx ↦ uniformGridY (y₀ + ((J + 1 : ℤ) : ℝ) * Δy) Δy idx + z.2)
            (0, 0)) (0, 0)) ∨
       ¬ ((fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX x₀ Δx idx + z.1)
            (fun idx ↦ uniformGridY (y₀ + Δy) Δy idx + z.2) (I, J)) (0, 0) =
          (fun z : ℝ × ℝ ↦ U (fun idx ↦ uniformGridX x₀ Δx idx + z.1)
            (fun idx ↦ uniformGridY (y₀ + ((J + 1 : ℤ) : ℝ) * Δy) Δy idx + z.2)
            (0, 0)) (0, 0))) := by
  by_contra hall
  push Not at hall
  apply hnot
  intro I J
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hall I J
  simp only [add_zero] at hx1 hx2 hy1 hy2
  refine ⟨?_, ?_⟩
  · rw [uniformGridX_add]; exact hx1.trans hx2.symm
  · rw [uniformGridY_add]; exact hy1.trans hy2.symm

/-- Zero-padded finite-stencil CNN/grid operator on the pixel rectangle `[Ilo, Ihi] × [Jlo, Jhi]`
(Section 4). -/
def paddedStencilOp {ι : Type*} (S : Finset ι) (s : ι → ℤ × ℤ) (w : ι → ℝ) (g : ℝ × ℝ → ℝ)
    (Ilo Ihi Jlo Jhi : ℤ) (xGrid yGrid : ℤ × ℤ → ℝ) (idx : ℤ × ℤ) : ℝ :=
  ∑ k ∈ S, w k * (if Ilo ≤ idx.1 + (s k).1 ∧ idx.1 + (s k).1 ≤ Ihi ∧
      Jlo ≤ idx.2 + (s k).2 ∧ idx.2 + (s k).2 ≤ Jhi then
    g (xGrid (idx.1 + (s k).1, idx.2 + (s k).2),
       yGrid (idx.1 + (s k).1, idx.2 + (s k).2)) else 0)

@[simp]
lemma paddedStencilOp_apply {ι : Type*} (S : Finset ι) (s : ι → ℤ × ℤ) (w : ι → ℝ)
    (g : ℝ × ℝ → ℝ) (Ilo Ihi Jlo Jhi : ℤ) (xGrid yGrid : ℤ × ℤ → ℝ) (idx : ℤ × ℤ) :
    paddedStencilOp S s w g Ilo Ihi Jlo Jhi xGrid yGrid idx =
      ∑ k ∈ S, w k * (if Ilo ≤ idx.1 + (s k).1 ∧ idx.1 + (s k).1 ≤ Ihi ∧
          Jlo ≤ idx.2 + (s k).2 ∧ idx.2 + (s k).2 ≤ Jhi then
        g (xGrid (idx.1 + (s k).1, idx.2 + (s k).2),
           yGrid (idx.1 + (s k).1, idx.2 + (s k).2)) else 0) := by rfl

/-- Continuum unpadded stencil field associated with a finite stencil `(S, s, w)` on a uniform
grid of spacing `(Δx, Δy)` (Section 4). -/
def unpaddedStencilField {ι : Type*} (S : Finset ι) (s : ι → ℤ × ℤ) (w : ι → ℝ)
    (g : ℝ × ℝ → ℝ) (Δx Δy : ℝ) (xy : ℝ × ℝ) : ℝ :=
  ∑ k ∈ S, w k * g (xy.1 + ((s k).1 : ℝ) * Δx, xy.2 + ((s k).2 : ℝ) * Δy)

@[simp]
lemma unpaddedStencilField_apply {ι : Type*} (S : Finset ι) (s : ι → ℤ × ℤ) (w : ι → ℝ)
    (g : ℝ × ℝ → ℝ) (Δx Δy : ℝ) (xy : ℝ × ℝ) :
    unpaddedStencilField S s w g Δx Δy xy =
      ∑ k ∈ S, w k * g (xy.1 + ((s k).1 : ℝ) * Δx, xy.2 + ((s k).2 : ℝ) * Δy) := by rfl

private lemma paddedStencilOp_eq_unpaddedStencilField_of_mem_box {ι : Type*} (S : Finset ι)
    (s : ι → ℤ × ℤ) (w : ι → ℝ) (g : ℝ × ℝ → ℝ) (Ilo Ihi Jlo Jhi R I J : ℤ)
    (hR : ∀ k ∈ S, |(s k).1| ≤ R ∧ |(s k).2| ≤ R)
    (hIlo : Ilo + R ≤ I) (hIhi : I ≤ Ihi - R) (hJlo : Jlo + R ≤ J) (hJhi : J ≤ Jhi - R)
    (x₀ y₀ Δx Δy zx zy : ℝ) :
    paddedStencilOp S s w g Ilo Ihi Jlo Jhi
      (fun idx ↦ uniformGridX x₀ Δx idx + zx) (fun idx ↦ uniformGridY y₀ Δy idx + zy) (I, J) =
      unpaddedStencilField S s w g Δx Δy
        (x₀ + (I : ℝ) * Δx + zx, y₀ + (J : ℝ) * Δy + zy) := by
  rw [paddedStencilOp_apply, unpaddedStencilField_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hx1, hx2⟩ := abs_le.mp (hR k hk).1
  obtain ⟨hy1, hy2⟩ := abs_le.mp (hR k hk).2
  have hcond : Ilo ≤ I + (s k).1 ∧ I + (s k).1 ≤ Ihi ∧
      Jlo ≤ J + (s k).2 ∧ J + (s k).2 ≤ Jhi := ⟨by omega, by omega, by omega, by omega⟩
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot]
  congr 2; ext <;> simp only [uniformGridX_apply, uniformGridY_apply, Int.cast_add] <;> ring

/-- Away from boundary-padded pixels (`Ilo + R ≤ I`, `I + 1 + R ≤ Ihi`, `Jlo + R ≤ J`,
`J + 1 + R ≤ Jhi`), any zero-padded CNN/stencil operator of radius `R` satisfies grid translation
invariance on the interior box (Section 4). -/
theorem paddedStencil_isGridTranslationInvariantOnBox {ι : Type*} (S : Finset ι)
    (s : ι → ℤ × ℤ) (w : ι → ℝ) (g : ℝ × ℝ → ℝ) (Ilo Ihi Jlo Jhi R : ℤ)
    (hR : ∀ k ∈ S, |(s k).1| ≤ R ∧ |(s k).2| ≤ R) (x₀ y₀ Δx Δy : ℝ) :
    IsGridTranslationInvariantOnBox (Ilo + R) (Ihi - R - 1) (Jlo + R) (Jhi - R - 1) Δx Δy
      (paddedStencilOp S s w g Ilo Ihi Jlo Jhi)
      (uniformGridX x₀ Δx) (uniformGridY y₀ Δy) := by
  intro I J hIlo hIhi hJlo hJhi
  refine ⟨?_, ?_⟩
  · have h1 := paddedStencilOp_eq_unpaddedStencilField_of_mem_box S s w g
      Ilo Ihi Jlo Jhi R (I + 1) J hR (by omega) (by omega) hJlo (by omega) x₀ y₀ Δx Δy 0 0
    have h2 := paddedStencilOp_eq_unpaddedStencilField_of_mem_box S s w g
      Ilo Ihi Jlo Jhi R I J hR hIlo (by omega) hJlo (by omega) x₀ y₀ Δx Δy Δx 0
    simp only [add_zero] at h1 h2
    rw [h1, h2]; congr 1; refine Prod.ext ?_ ?_ <;> (push_cast; ring)
  · have h1 := paddedStencilOp_eq_unpaddedStencilField_of_mem_box S s w g
      Ilo Ihi Jlo Jhi R I (J + 1) hR hIlo (by omega) (by omega) (by omega) x₀ y₀ Δx Δy 0 0
    have h2 := paddedStencilOp_eq_unpaddedStencilField_of_mem_box S s w g
      Ilo Ihi Jlo Jhi R I J hR hIlo (by omega) hJlo (by omega) x₀ y₀ Δx Δy 0 Δy
    simp only [add_zero] at h1 h2
    rw [h1, h2]; congr 1; refine Prod.ext ?_ ?_ <;> (push_cast; ring)

/-- At every interior pixel `(I, J)` separated by at least the stencil radius `R` from the padded
edges (`Ilo + R ≤ I ≤ Ihi - R` and `Jlo + R ≤ J ≤ Jhi - R`), ZCS scalar shifts `(z_x, z_y)` on
`paddedStencilOp` compute the exact first- and second-order partial derivatives of the unpadded
continuum stencil field (Section 4). -/
theorem paddedStencil_zcs_partials_interior {ι : Type*} (S : Finset ι) (s : ι → ℤ × ℤ)
    (w : ι → ℝ) (g : ℝ × ℝ → ℝ) (Ilo Ihi Jlo Jhi R I J : ℤ)
    (hR : ∀ k ∈ S, |(s k).1| ≤ R ∧ |(s k).2| ≤ R)
    (hIlo : Ilo + R ≤ I) (hIhi : I ≤ Ihi - R) (hJlo : Jlo + R ≤ J) (hJhi : J ≤ Jhi - R)
    (x₀ y₀ Δx Δy : ℝ) :
    let uField : ℝ × ℝ → ℝ := unpaddedStencilField S s w g Δx Δy
    let uGrid : ℝ × ℝ → ℝ := fun z ↦ paddedStencilOp S s w g Ilo Ihi Jlo Jhi
      (fun idx ↦ uniformGridX x₀ Δx idx + z.1) (fun idx ↦ uniformGridY y₀ Δy idx + z.2) (I, J)
    partialX uGrid 0 0 = partialX uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialY uGrid 0 0 = partialY uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialXX uGrid 0 0 = partialXX uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialYY uGrid 0 0 = partialYY uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) ∧
    partialXY uGrid 0 0 = partialXY uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy) := by
  intro uField uGrid
  have hfun : uGrid = fun z : ℝ × ℝ ↦
      uField (x₀ + (I : ℝ) * Δx + z.1, y₀ + (J : ℝ) * Δy + z.2) :=
    funext fun z ↦ paddedStencilOp_eq_unpaddedStencilField_of_mem_box S s w g
      Ilo Ihi Jlo Jhi R I J hR hIlo hIhi hJlo hJhi x₀ y₀ Δx Δy z.1 z.2
  rw [hfun]; exact partials_shift_eq uField (x₀ + (I : ℝ) * Δx) (y₀ + (J : ℝ) * Δy)

end StructuredGrid

end Papers.arxiv_2311_00860

end
