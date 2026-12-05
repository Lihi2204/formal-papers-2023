module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.BarycentricGeometry
public import Papers.arxiv_2308_15201.CalculusChainRules
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Shape Functions, First-Order Germs, and Basic Triangular Interpolation

Canonical Hermite shape functions `PhiShape` and `ThetaShape`, admissible shape-function pairs
`IsAdmissibleShapePair`, first-order function germs `FirstOrderGerm`, the basic triangular
interpolant `basicTriInterp` with its extended Fréchet derivative `basicTriInterpDeriv`, vertex
interpolation characterization, and edge restriction formulas, together with bridges between the
barycentric and multivariate $C^1$ domain APIs.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Simplex and orthant bridges: `closedSimplex_subset_closure_interior`,
  `point_mem_closedSimplex`, `unitSimplex_eq_unitSimplex3`, `mem_unitSimplex_iff_unitSimplex3`,
  `unitSimplexOpen_eq_unitSimplex3Interior`, `unitSimplexEdge_eq_unitSimplex3Edge`,
  `baryTriple_mem_unitSimplex3_iff`, `baryTriple_mem_unitSimplex3Interior_iff`,
  `baryTriple_mem_nonnegOrthant_of_mem_closedSimplex`,
  `baryTriple_mem_posOrthant_of_mem_openSimplex`,
  `baryTriple_mem_interior_nonnegOrthant_of_mem_interior`, `sum_fin3_eq_of_distinct`.
- Shape functions and admissibility: `PhiShape`, `ThetaShape`, `isC1OnReal_PhiShape`,
  `extDerivReal_PhiShape`, `PhiShape_add_one_sub`, `extDerivReal_PhiShape_one_sub`,
  `isC1OnReal_ThetaShape`, `extDerivReal_ThetaShape`, `IsAdmissibleShapePair`,
  `isAdmissibleShapePair_phi_theta`, `isAdmissibleShapePair_phi_phi`,
  `exists_isAdmissibleShapePair_deriv_right_one`.
- First-order function germs: `FirstOrderGerm`, `FirstOrderGerm.ofC1On`,
  `FirstOrderGerm.ofFunction`, `FirstOrderGerm.constGerm`, `FirstOrderGerm.affineGerm`,
  `FirstOrderGerm.ofC1On_congr`.
- Basic triangular interpolation: `basicTriInterp`, `basicTriInterpDeriv`,
  `basicTriInterp_isC1On`, `c1FDeriv_basicTriInterp`,
  `hasFDerivAt_basicTriInterp_of_mem_openSimplex`, `grad_sub_point_eq_sum_baryWeight`,
  `basicTriInterp_vertex`, `c1FDeriv_basicTriInterp_vertex`,
  `isAdmissibleShapePair_iff_hermite_interp`, `basicTriInterp_edgePoint`,
  `basicTriInterpDeriv_edgePoint`, `c1FDeriv_basicTriInterp_edgePoint`.

## Source correspondence & errata

- `main.tex` (Section 1, lines `237–242`; Section 2, lines
  `499–646`):
  - `PhiShape`, `ThetaShape`: equation `(1.2)`, line `240`.
  - `IsAdmissibleShapePair`: admissibility conditions `(2.1)`, lines `507–510`, and
    Definition `2.6`, lines `575–580`.
  - `FirstOrderGerm`: Definition `2.6`, lines `581–584`.
  - `basicTriInterp`, `basicTriInterpDeriv`, `basicTriInterp_isC1On`, `c1FDeriv_basicTriInterp`:
    equations `(2.2)` and `(2.3)`, lines `518–541`.
  - Remark `2.4`(a, b, c) and `(2.5)`: `exists_isAdmissibleShapePair_deriv_right_one`,
    `isAdmissibleShapePair_iff_hermite_interp`, `grad_sub_point_eq_sum_baryWeight`,
    lines `548–569`.
  - Lemma `2.8` and `(2.9)`–`(2.10)`: `basicTriInterp_edgePoint`,
    `c1FDeriv_basicTriInterp_edgePoint`, lines `608–643`.
- Source discrepancies: None for this module.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. Simplex and Orthant Bridges -/

section SimplexBridges

/-- Every closed planar triangle is contained in the closure of its interior. -/
theorem closedSimplex_subset_closure_interior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.closedSimplex ⊆ closure (interior T.closedSimplex) := by
  rw [← T.openSimplex_def, T.closure_openSimplex]

/-- Every vertex of a planar triangle lies in its closed simplex. -/
theorem point_mem_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    T.points i ∈ T.closedSimplex := by
  rw [mem_closedSimplex_iff_baryWeight_nonneg]
  intro k
  rw [baryWeight_vertex]
  split_ifs <;> norm_num

/-- Membership equivalence between `unitSimplex` and `unitSimplex3`. -/
theorem mem_unitSimplex_iff_unitSimplex3 (t : EuclideanSpace ℝ (Fin 3)) :
    t ∈ unitSimplex ↔ t ∈ unitSimplex3 := by
  rw [mem_unitSimplex_iff, mem_unitSimplex3_iff, Fin.sum_univ_three]

/-- `unitSimplex` coincides with `unitSimplex3`. -/
theorem unitSimplex_eq_unitSimplex3 : unitSimplex = unitSimplex3 :=
  Set.ext mem_unitSimplex_iff_unitSimplex3

/-- `unitSimplexOpen` coincides with `unitSimplex3Interior`. -/
theorem unitSimplexOpen_eq_unitSimplex3Interior : unitSimplexOpen = unitSimplex3Interior := by
  ext t
  rw [mem_unitSimplexOpen_iff, mem_unitSimplex3Interior_iff, mem_unitSimplex3_iff,
    Fin.sum_univ_three]
  exact ⟨fun ⟨hp, hs⟩ ↦ ⟨⟨fun k ↦ (hp k).le, hs⟩, hp⟩, fun ⟨⟨_, hs⟩, hp⟩ ↦ ⟨hp, hs⟩⟩

/-- `unitSimplexEdge k` coincides with `unitSimplex3Edge k`. -/
theorem unitSimplexEdge_eq_unitSimplex3Edge (k : Fin 3) :
    unitSimplexEdge k = unitSimplex3Edge k := by
  ext t
  rw [mem_unitSimplexEdge_iff, mem_unitSimplex3Edge_iff, mem_unitSimplex_iff_unitSimplex3]

/-- `baryTriple T x` lies in `unitSimplex3` iff `x` lies in `T.closedSimplex`. -/
@[grind =]
theorem baryTriple_mem_unitSimplex3_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    baryTriple T x ∈ unitSimplex3 ↔ x ∈ T.closedSimplex :=
  (mem_unitSimplex_iff_unitSimplex3 _).symm.trans (baryTriple_mem_unitSimplex_iff T x)

/-- `baryTriple T x` lies in `unitSimplex3Interior` iff `x` lies in `T.openSimplex`. -/
@[grind =]
theorem baryTriple_mem_unitSimplex3Interior_iff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    baryTriple T x ∈ unitSimplex3Interior ↔ x ∈ T.openSimplex := by
  rw [← unitSimplexOpen_eq_unitSimplex3Interior, baryTriple_mem_open_iff]

/-- For `x ∈ T.closedSimplex`, `baryTriple T x` lies in `nonnegOrthant 3`. -/
theorem baryTriple_mem_nonnegOrthant_of_mem_closedSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.closedSimplex) : baryTriple T x ∈ nonnegOrthant 3 := by
  rw [mem_nonnegOrthant_iff]
  intro k
  rw [baryTriple_apply]
  exact (mem_closedSimplex_iff_baryWeight_nonneg T x).mp hx k

/-- For `x ∈ T.openSimplex`, `baryTriple T x` lies in `posOrthant 3`. -/
theorem baryTriple_mem_posOrthant_of_mem_openSimplex
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ T.openSimplex) : baryTriple T x ∈ posOrthant 3 := by
  rw [mem_posOrthant_iff]
  intro k
  rw [baryTriple_apply]
  exact (mem_openSimplex_iff_baryWeight_pos T x).mp hx k

/-- For `x ∈ interior T.closedSimplex`, `baryTriple T x` lies in `interior (nonnegOrthant 3)`. -/
theorem baryTriple_mem_interior_nonnegOrthant_of_mem_interior
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior T.closedSimplex) :
    baryTriple T x ∈ interior (nonnegOrthant 3) := by
  rw [interior_nonnegOrthant_eq_posOrthant]
  exact baryTriple_mem_posOrthant_of_mem_openSimplex T (T.openSimplex_def.symm ▸ hx)

/-- Decomposition of a sum over `Fin 3` along three pairwise distinct indices `i, j, k`. -/
theorem sum_fin3_eq_of_distinct {M : Type*} [AddCommMonoid M] (F : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∑ m : Fin 3, F m = F i + F j + F k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | (exfalso; exact hij rfl) | (exfalso; exact hjk rfl) | (exfalso; exact hik rfl)
    | ac_rfl

end SimplexBridges

/-! ### 2. Shape Functions and Admissibility -/

section ShapeFunctions

/-- The canonical quintic Hermite shape polynomial $\Phi(t) = t^3 (10 - 15t + 6t^2)$. -/
def PhiShape (t : ℝ) : ℝ := t ^ 3 * (10 - 15 * t + 6 * t ^ 2)

/-- The canonical quartic Hermite shape polynomial $\Theta(t) = t^3 (4 - 3t)$. -/
def ThetaShape (t : ℝ) : ℝ := t ^ 3 * (4 - 3 * t)

/-- Definitional unfolding of `PhiShape`. -/
theorem PhiShape_def (t : ℝ) : PhiShape t = t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := rfl

/-- Definitional unfolding of `ThetaShape`. -/
theorem ThetaShape_def (t : ℝ) : ThetaShape t = t ^ 3 * (4 - 3 * t) := rfl

@[simp] theorem PhiShape_zero : PhiShape 0 = 0 := by norm_num [PhiShape_def]
@[simp] theorem PhiShape_one : PhiShape 1 = 1 := by norm_num [PhiShape_def]
@[simp] theorem ThetaShape_zero : ThetaShape 0 = 0 := by norm_num [ThetaShape_def]
@[simp] theorem ThetaShape_one : ThetaShape 1 = 1 := by norm_num [ThetaShape_def]

/-- Exact derivative formula $\Phi'(t) = 30 t^2 (1 - t)^2$. -/
theorem hasDerivAt_PhiShape (t : ℝ) :
    HasDerivAt PhiShape (30 * t ^ 2 * (1 - t) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
  have hq : HasDerivAt (fun s : ℝ ↦ 10 - 15 * s + 6 * s ^ 2)
      (-15 + 6 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    HasDerivAt.congr_deriv
      (((hasDerivAt_const t (10 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 15)).fun_add
        ((hasDerivAt_pow 2 t).const_mul 6)) (by ring)
  exact HasDerivAt.congr_deriv (h1.fun_mul hq) (by norm_num; ring)

/-- Everywhere derivative value of `PhiShape`. -/
theorem deriv_PhiShape (t : ℝ) : deriv PhiShape t = 30 * t ^ 2 * (1 - t) ^ 2 :=
  (hasDerivAt_PhiShape t).deriv

/-- `PhiShape` is smooth (`ContDiff ℝ n`) on $\mathbb{R}$. -/
theorem contDiff_PhiShape {n : WithTop ℕ∞} : ContDiff ℝ n PhiShape := by
  change ContDiff ℝ n (fun t : ℝ ↦ t ^ 3 * (10 - 15 * t + 6 * t ^ 2))
  exact (contDiff_id.pow 3).mul
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2)))

/-- `PhiShape` belongs to $C^1([0, 1])$. -/
theorem isC1OnReal_PhiShape : IsC1OnReal (Set.Icc 0 1) PhiShape :=
  IsC1OnReal.of_contDiff unitInterval_subset_closure_interior contDiff_PhiShape

/-- Extended derivative of `PhiShape` on $[0, 1]$. -/
theorem extDerivReal_PhiShape {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extDerivReal (Set.Icc 0 1) PhiShape t = 30 * t ^ 2 * (1 - t) ^ 2 := by
  rw [extDerivReal_eq_deriv_of_contDiff unitInterval_subset_closure_interior contDiff_PhiShape ht,
    deriv_PhiShape]

@[simp] theorem extDerivReal_PhiShape_zero :
    extDerivReal (Set.Icc 0 1) PhiShape 0 = 0 := by
  rw [extDerivReal_PhiShape ⟨le_rfl, zero_le_one⟩]; norm_num

@[simp] theorem extDerivReal_PhiShape_one :
    extDerivReal (Set.Icc 0 1) PhiShape 1 = 0 := by
  rw [extDerivReal_PhiShape ⟨zero_le_one, le_rfl⟩]; norm_num

/-- Symmetry identity $\Phi(t) + \Phi(1 - t) = 1$. -/
theorem PhiShape_add_one_sub (t : ℝ) : PhiShape t + PhiShape (1 - t) = 1 := by
  simp only [PhiShape_def]; ring

/-- Symmetry identity $\Phi'(1 - t) = \Phi'(t)$ on $[0, 1]$. -/
theorem extDerivReal_PhiShape_one_sub {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extDerivReal (Set.Icc 0 1) PhiShape (1 - t) = extDerivReal (Set.Icc 0 1) PhiShape t := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  rw [extDerivReal_PhiShape ht', extDerivReal_PhiShape ht]
  ring

/-- Exact derivative formula $\Theta'(t) = 12 t^2 (1 - t)$. -/
theorem hasDerivAt_ThetaShape (t : ℝ) :
    HasDerivAt ThetaShape (12 * t ^ 2 * (1 - t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3) ((3 : ℕ) * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
  have hq : HasDerivAt (fun s : ℝ ↦ 4 - 3 * s) (-3) t :=
    HasDerivAt.congr_deriv
      ((hasDerivAt_const t (4 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 3)) (by ring)
  exact HasDerivAt.congr_deriv (h1.fun_mul hq) (by norm_num; ring)

/-- Everywhere derivative value of `ThetaShape`. -/
theorem deriv_ThetaShape (t : ℝ) : deriv ThetaShape t = 12 * t ^ 2 * (1 - t) :=
  (hasDerivAt_ThetaShape t).deriv

/-- `ThetaShape` is smooth (`ContDiff ℝ n`) on $\mathbb{R}$. -/
theorem contDiff_ThetaShape {n : WithTop ℕ∞} : ContDiff ℝ n ThetaShape := by
  change ContDiff ℝ n (fun t : ℝ ↦ t ^ 3 * (4 - 3 * t))
  exact (contDiff_id.pow 3).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- `ThetaShape` belongs to $C^1([0, 1])$. -/
theorem isC1OnReal_ThetaShape : IsC1OnReal (Set.Icc 0 1) ThetaShape :=
  IsC1OnReal.of_contDiff unitInterval_subset_closure_interior contDiff_ThetaShape

/-- Extended derivative of `ThetaShape` on $[0, 1]$. -/
theorem extDerivReal_ThetaShape {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extDerivReal (Set.Icc 0 1) ThetaShape t = 12 * t ^ 2 * (1 - t) := by
  rw [extDerivReal_eq_deriv_of_contDiff unitInterval_subset_closure_interior contDiff_ThetaShape ht,
    deriv_ThetaShape]

@[simp] theorem extDerivReal_ThetaShape_zero :
    extDerivReal (Set.Icc 0 1) ThetaShape 0 = 0 := by
  rw [extDerivReal_ThetaShape ⟨le_rfl, zero_le_one⟩]; norm_num

@[simp] theorem extDerivReal_ThetaShape_one :
    extDerivReal (Set.Icc 0 1) ThetaShape 1 = 0 := by
  rw [extDerivReal_ThetaShape ⟨zero_le_one, le_rfl⟩]; norm_num

/-- A pair of univariate functions $(\Psi_0, \Psi_1)$ is an admissible shape pair if both lie in
$C^1([0, 1])$ and satisfy $\Psi_0(0) = \Psi_0'(0) = \Psi_1(0) = \Psi_1'(0) = \Psi_0'(1) = 0$
and $\Psi_0(1) = \Psi_1(1) = 1$. -/
def IsAdmissibleShapePair (ψ₀ ψ₁ : ℝ → ℝ) : Prop :=
  IsC1OnReal (Set.Icc 0 1) ψ₀ ∧ IsC1OnReal (Set.Icc 0 1) ψ₁ ∧
    ψ₀ 0 = 0 ∧ extDerivReal (Set.Icc 0 1) ψ₀ 0 = 0 ∧
    ψ₁ 0 = 0 ∧ extDerivReal (Set.Icc 0 1) ψ₁ 0 = 0 ∧
    extDerivReal (Set.Icc 0 1) ψ₀ 1 = 0 ∧ ψ₀ 1 = 1 ∧ ψ₁ 1 = 1

/-- Definitional unfolding of `IsAdmissibleShapePair`. -/
theorem isAdmissibleShapePair_def (ψ₀ ψ₁ : ℝ → ℝ) :
    IsAdmissibleShapePair ψ₀ ψ₁ =
      (IsC1OnReal (Set.Icc 0 1) ψ₀ ∧ IsC1OnReal (Set.Icc 0 1) ψ₁ ∧
        ψ₀ 0 = 0 ∧ extDerivReal (Set.Icc 0 1) ψ₀ 0 = 0 ∧
        ψ₁ 0 = 0 ∧ extDerivReal (Set.Icc 0 1) ψ₁ 0 = 0 ∧
        extDerivReal (Set.Icc 0 1) ψ₀ 1 = 0 ∧ ψ₀ 1 = 1 ∧ ψ₁ 1 = 1) := rfl

/-- Equivalence characterization of `IsAdmissibleShapePair`. -/
theorem isAdmissibleShapePair_iff (ψ₀ ψ₁ : ℝ → ℝ) :
    IsAdmissibleShapePair ψ₀ ψ₁ ↔
      IsC1OnReal (Set.Icc 0 1) ψ₀ ∧ IsC1OnReal (Set.Icc 0 1) ψ₁ ∧
        ψ₀ 0 = 0 ∧ extDerivReal (Set.Icc 0 1) ψ₀ 0 = 0 ∧
        ψ₁ 0 = 0 ∧ extDerivReal (Set.Icc 0 1) ψ₁ 0 = 0 ∧
        extDerivReal (Set.Icc 0 1) ψ₀ 1 = 0 ∧ ψ₀ 1 = 1 ∧ ψ₁ 1 = 1 := Iff.rfl

theorem IsAdmissibleShapePair.isC1OnReal_left {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : IsC1OnReal (Set.Icc 0 1) ψ₀ := h.1

theorem IsAdmissibleShapePair.isC1OnReal_right {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : IsC1OnReal (Set.Icc 0 1) ψ₁ := h.2.1

theorem IsAdmissibleShapePair.left_zero {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : ψ₀ 0 = 0 := h.2.2.1

theorem IsAdmissibleShapePair.deriv_left_zero {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : extDerivReal (Set.Icc 0 1) ψ₀ 0 = 0 := h.2.2.2.1

theorem IsAdmissibleShapePair.right_zero {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : ψ₁ 0 = 0 := h.2.2.2.2.1

theorem IsAdmissibleShapePair.deriv_right_zero {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : extDerivReal (Set.Icc 0 1) ψ₁ 0 = 0 := h.2.2.2.2.2.1

theorem IsAdmissibleShapePair.deriv_left_one {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : extDerivReal (Set.Icc 0 1) ψ₀ 1 = 0 := h.2.2.2.2.2.2.1

theorem IsAdmissibleShapePair.left_one {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : ψ₀ 1 = 1 := h.2.2.2.2.2.2.2.1

theorem IsAdmissibleShapePair.right_one {ψ₀ ψ₁ : ℝ → ℝ}
    (h : IsAdmissibleShapePair ψ₀ ψ₁) : ψ₁ 1 = 1 := h.2.2.2.2.2.2.2.2

/-- The pair `(PhiShape, ThetaShape)` is an admissible pair of shape functions. -/
theorem isAdmissibleShapePair_phi_theta : IsAdmissibleShapePair PhiShape ThetaShape :=
  ⟨isC1OnReal_PhiShape, isC1OnReal_ThetaShape, PhiShape_zero, extDerivReal_PhiShape_zero,
    ThetaShape_zero, extDerivReal_ThetaShape_zero, extDerivReal_PhiShape_one, PhiShape_one,
    ThetaShape_one⟩

/-- The pair `(PhiShape, PhiShape)` is an admissible pair of shape functions. -/
theorem isAdmissibleShapePair_phi_phi : IsAdmissibleShapePair PhiShape PhiShape :=
  ⟨isC1OnReal_PhiShape, isC1OnReal_PhiShape, PhiShape_zero, extDerivReal_PhiShape_zero,
    PhiShape_zero, extDerivReal_PhiShape_zero, extDerivReal_PhiShape_one, PhiShape_one,
    PhiShape_one⟩

/-- The admissibility conditions impose no restriction on the value $\Psi_1'(1)$: for every
real number `c`, there exists an admissible shape pair `(ψ₀, ψ₁)` with `ψ₁'(1) = c`. -/
theorem exists_isAdmissibleShapePair_deriv_right_one (c : ℝ) :
    ∃ ψ₀ ψ₁ : ℝ → ℝ, IsAdmissibleShapePair ψ₀ ψ₁ ∧ extDerivReal (Set.Icc 0 1) ψ₁ 1 = c := by
  let ψ₁ : ℝ → ℝ := fun t ↦ t ^ 2 * (3 - 2 * t) + c * t ^ 2 * (t - 1)
  have hsmooth : ContDiff ℝ 1 ψ₁ :=
    ((contDiff_id.pow 2).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
      ((contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_id.sub contDiff_const))
  have hc1 : IsC1OnReal (Set.Icc 0 1) ψ₁ :=
    IsC1OnReal.of_contDiff unitInterval_subset_closure_interior hsmooth
  have hderiv : ∀ t : ℝ, HasDerivAt ψ₁ (2 * (3 - c) * t + 3 * (c - 2) * t ^ 2) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have hq1 : HasDerivAt (fun s : ℝ ↦ 3 - 2 * s) (-2) t :=
      HasDerivAt.congr_deriv
        ((hasDerivAt_const t (3 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 2)) (by ring)
    have hq2 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
    exact HasDerivAt.congr_deriv
      ((h2.fun_mul hq1).fun_add ((h2.const_mul c).fun_mul hq2)) (by norm_num; ring)
  have hext0 : extDerivReal (Set.Icc 0 1) ψ₁ 0 = 0 := by
    rw [extDerivReal_eq_deriv_of_contDiff unitInterval_subset_closure_interior hsmooth
      ⟨le_rfl, zero_le_one⟩, (hderiv 0).deriv]
    norm_num
  have hext1 : extDerivReal (Set.Icc 0 1) ψ₁ 1 = c := by
    rw [extDerivReal_eq_deriv_of_contDiff unitInterval_subset_closure_interior hsmooth
      ⟨zero_le_one, le_rfl⟩, (hderiv 1).deriv]
    ring
  refine ⟨PhiShape, ψ₁, ⟨isC1OnReal_PhiShape, hc1, PhiShape_zero, extDerivReal_PhiShape_zero,
    ?_, hext0, extDerivReal_PhiShape_one, PhiShape_one, ?_⟩, hext1⟩
  · dsimp [ψ₁]; norm_num
  · dsimp [ψ₁]; ring

end ShapeFunctions

/-! ### 3. First-Order Function Germs -/

section FirstOrderGerms

/-- A first-order function germ on a nondegenerate planar triangle: vertex locations `tri.points`,
vertex values `val : Fin 3 → ℝ`, and vertex gradient functionals `grad : Fin 3 → (ℝ² →L[ℝ] ℝ)`. -/
@[ext]
structure FirstOrderGerm where
  /-- Underlying nondegenerate planar triangle. -/
  tri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  /-- Vertex function values `(f₀, f₁, f₂)`. -/
  val : Fin 3 → ℝ
  /-- Vertex gradient linear functionals `(A₀, A₁, A₂)`. -/
  grad : Fin 3 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- Canonical first-order function germ extracted from a $C^1(\Omega)$ function via `c1FDeriv`. -/
noncomputable def FirstOrderGerm.ofC1On
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : FirstOrderGerm where
  tri := T
  val k := f (T.points k)
  grad k := c1FDeriv Ω f (T.points k)

/-- Canonical first-order function germ extracted from a globally differentiable function via
`fderiv`. -/
noncomputable def FirstOrderGerm.ofFunction
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : FirstOrderGerm where
  tri := T
  val k := f (T.points k)
  grad k := fderiv ℝ f (T.points k)

/-- Constant first-order germ with value `c` and zero gradients on `T`. -/
noncomputable def FirstOrderGerm.constGerm
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ) : FirstOrderGerm where
  tri := T
  val _ := c
  grad _ := 0

/-- Affine first-order germ extracted from an affine functional `A : ℝ² →ᵃ[ℝ] ℝ`. -/
noncomputable def FirstOrderGerm.affineGerm
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) : FirstOrderGerm where
  tri := T
  val k := A (T.points k)
  grad _ := A.linear.toContinuousLinearMap

theorem FirstOrderGerm.ofC1On_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    FirstOrderGerm.ofC1On T Ω f =
      ⟨T, fun k ↦ f (T.points k), fun k ↦ c1FDeriv Ω f (T.points k)⟩ := rfl

theorem FirstOrderGerm.ofFunction_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    FirstOrderGerm.ofFunction T f =
      ⟨T, fun k ↦ f (T.points k), fun k ↦ fderiv ℝ f (T.points k)⟩ := rfl

theorem FirstOrderGerm.constGerm_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) : FirstOrderGerm.constGerm T c = ⟨T, fun _ ↦ c, fun _ ↦ 0⟩ := rfl

theorem FirstOrderGerm.affineGerm_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    FirstOrderGerm.affineGerm T A =
      ⟨T, fun k ↦ A (T.points k), fun _ ↦ A.linear.toContinuousLinearMap⟩ := rfl

@[simp] theorem FirstOrderGerm.ofC1On_tri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (FirstOrderGerm.ofC1On T Ω f).tri = T := rfl

@[simp] theorem FirstOrderGerm.ofC1On_val (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3) :
    (FirstOrderGerm.ofC1On T Ω f).val k = f (T.points k) := rfl

@[simp] theorem FirstOrderGerm.ofC1On_grad (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3) :
    (FirstOrderGerm.ofC1On T Ω f).grad k = c1FDeriv Ω f (T.points k) := rfl

@[simp] theorem FirstOrderGerm.ofFunction_tri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : (FirstOrderGerm.ofFunction T f).tri = T := rfl

@[simp] theorem FirstOrderGerm.ofFunction_val (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3) :
    (FirstOrderGerm.ofFunction T f).val k = f (T.points k) := rfl

@[simp] theorem FirstOrderGerm.ofFunction_grad (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3) :
    (FirstOrderGerm.ofFunction T f).grad k = fderiv ℝ f (T.points k) := rfl

@[simp] theorem FirstOrderGerm.constGerm_tri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) : (FirstOrderGerm.constGerm T c).tri = T := rfl

@[simp] theorem FirstOrderGerm.constGerm_val (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (k : Fin 3) : (FirstOrderGerm.constGerm T c).val k = c := rfl

@[simp] theorem FirstOrderGerm.constGerm_grad (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : ℝ) (k : Fin 3) : (FirstOrderGerm.constGerm T c).grad k = 0 := rfl

@[simp] theorem FirstOrderGerm.affineGerm_tri (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) : (FirstOrderGerm.affineGerm T A).tri = T := rfl

@[simp] theorem FirstOrderGerm.affineGerm_val (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (k : Fin 3) :
    (FirstOrderGerm.affineGerm T A).val k = A (T.points k) := rfl

@[simp] theorem FirstOrderGerm.affineGerm_grad (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (k : Fin 3) :
    (FirstOrderGerm.affineGerm T A).grad k = A.linear.toContinuousLinearMap := rfl

private theorem affineReal_hasFDerivAt (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt A A.linear.toContinuousLinearMap x := by
  have heq : (A : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ A.linear.toContinuousLinearMap y + A 0 := funext fun y ↦ by
    change A y = A.linear y + A 0
    simpa only [vadd_eq_add, add_zero] using A.map_vadd 0 y
  rw [heq]
  exact A.linear.toContinuousLinearMap.hasFDerivAt.add_const (A 0)

private theorem affineReal_contDiff (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    ContDiff ℝ 1 A := by
  have heq : (A : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ A.linear.toContinuousLinearMap y + A 0 := funext fun y ↦ by
    change A y = A.linear y + A 0
    simpa only [vadd_eq_add, add_zero] using A.map_vadd 0 y
  rw [heq]
  exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const

/-- Restricting a $C^1(\Omega_2)$ function to a smaller domain $\Omega_1 \supseteq \Delta(T)$
with dense interior yields the same first-order germ. -/
theorem FirstOrderGerm.ofC1On_mono (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT : T.closedSimplex ⊆ Ω₁) (hsub : Ω₁ ⊆ Ω₂) (hf : IsC1On Ω₂ f)
    (hdense : Ω₁ ⊆ closure (interior Ω₁)) :
    FirstOrderGerm.ofC1On T Ω₁ f = FirstOrderGerm.ofC1On T Ω₂ f :=
  FirstOrderGerm.ext rfl rfl (funext fun k ↦
    c1FDeriv_mono hsub hf hdense (hT (point_mem_closedSimplex T k)))

/-- Functions agreeing on `Ω ⊇ T.closedSimplex` define the same `ofC1On` germ. -/
theorem FirstOrderGerm.ofC1On_congr (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT : T.closedSimplex ⊆ Ω) (heq : EqOn f₁ f₂ Ω) :
    FirstOrderGerm.ofC1On T Ω f₁ = FirstOrderGerm.ofC1On T Ω f₂ :=
  FirstOrderGerm.ext rfl
    (funext fun k ↦ heq (hT (point_mem_closedSimplex T k)))
    (funext fun k ↦ c1FDeriv_congr heq (T.points k))

/-- On any domain `Ω` with dense interior containing `T.closedSimplex`, `ofC1On` and `ofFunction`
agree for every `ContDiff ℝ 1` function `f`. -/
theorem FirstOrderGerm.ofC1On_eq_ofFunction_of_contDiff
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hdense : Ω ⊆ closure (interior Ω))
    (hT : T.closedSimplex ⊆ Ω) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    FirstOrderGerm.ofC1On T Ω f = FirstOrderGerm.ofFunction T f :=
  FirstOrderGerm.ext rfl rfl (funext fun k ↦
    c1FDeriv_eq_fderiv_of_contDiff hdense hf (hT (point_mem_closedSimplex T k)))

/-- `ofFunction` of a constant function is `constGerm`. -/
@[simp] theorem FirstOrderGerm.ofFunction_const
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (c : ℝ) :
    FirstOrderGerm.ofFunction T (fun _ ↦ c) = FirstOrderGerm.constGerm T c := by
  ext k <;> simp

/-- `ofC1On` of a constant function on `Ω ⊇ T.closedSimplex` is `constGerm`. -/
theorem FirstOrderGerm.ofC1On_const (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hdense : Ω ⊆ closure (interior Ω))
    (hT : T.closedSimplex ⊆ Ω) (c : ℝ) :
    FirstOrderGerm.ofC1On T Ω (fun _ ↦ c) = FirstOrderGerm.constGerm T c := by
  rw [FirstOrderGerm.ofC1On_eq_ofFunction_of_contDiff T hdense hT contDiff_const,
    FirstOrderGerm.ofFunction_const]

/-- `ofFunction` of an affine functional is `affineGerm`. -/
@[simp] theorem FirstOrderGerm.ofFunction_affine
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    FirstOrderGerm.ofFunction T A = FirstOrderGerm.affineGerm T A :=
  FirstOrderGerm.ext rfl rfl (funext fun k ↦ (affineReal_hasFDerivAt A (T.points k)).fderiv)

/-- `ofC1On` of an affine functional on `Ω ⊇ T.closedSimplex` is `affineGerm`. -/
theorem FirstOrderGerm.ofC1On_affine (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hdense : Ω ⊆ closure (interior Ω))
    (hT : T.closedSimplex ⊆ Ω) (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    FirstOrderGerm.ofC1On T Ω A = FirstOrderGerm.affineGerm T A := by
  rw [FirstOrderGerm.ofC1On_eq_ofFunction_of_contDiff T hdense hT (affineReal_contDiff A),
    FirstOrderGerm.ofFunction_affine]

end FirstOrderGerms

/-! ### 4. Basic Triangular Interpolation and Derivative Formulas -/

section BasicTriangularInterp

/-- Basic first-order triangular interpolation operator associated to shape functions `ψ₀, ψ₁`
and a first-order germ `g`. -/
noncomputable def basicTriInterp (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin 3,
    (ψ₀ (baryWeight g.tri k x) * g.val k +
      ψ₁ (baryWeight g.tri k x) * g.grad k (x - g.tri.points k))

/-- Definitional unfolding of `basicTriInterp`. -/
theorem basicTriInterp_def (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    (x : EuclideanSpace ℝ (Fin 2)) :
    basicTriInterp ψ₀ ψ₁ g x =
      ∑ k : Fin 3,
        (ψ₀ (baryWeight g.tri k x) * g.val k +
          ψ₁ (baryWeight g.tri k x) * g.grad k (x - g.tri.points k)) := rfl

/-- Formal Fréchet derivative of `basicTriInterp ψ₀ ψ₁ g` at `x`. -/
noncomputable def basicTriInterpDeriv (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ∑ k : Fin 3,
    ((extDerivReal (Set.Icc 0 1) ψ₀ (baryWeight g.tri k x) * g.val k +
        extDerivReal (Set.Icc 0 1) ψ₁ (baryWeight g.tri k x) *
          g.grad k (x - g.tri.points k)) • derivWeight g.tri k +
      ψ₁ (baryWeight g.tri k x) • g.grad k)

/-- Definitional unfolding of `basicTriInterpDeriv`. -/
theorem basicTriInterpDeriv_def (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    (x : EuclideanSpace ℝ (Fin 2)) :
    basicTriInterpDeriv ψ₀ ψ₁ g x =
      ∑ k : Fin 3,
        ((extDerivReal (Set.Icc 0 1) ψ₀ (baryWeight g.tri k x) * g.val k +
            extDerivReal (Set.Icc 0 1) ψ₁ (baryWeight g.tri k x) *
              g.grad k (x - g.tri.points k)) • derivWeight g.tri k +
          ψ₁ (baryWeight g.tri k x) • g.grad k) := rfl

/-- Pointwise evaluation of `basicTriInterpDeriv`. -/
@[simp, grind =]
theorem basicTriInterpDeriv_apply (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm)
    (x u : EuclideanSpace ℝ (Fin 2)) :
    basicTriInterpDeriv ψ₀ ψ₁ g x u =
      ∑ k : Fin 3,
        ((extDerivReal (Set.Icc 0 1) ψ₀ (baryWeight g.tri k x) * g.val k +
            extDerivReal (Set.Icc 0 1) ψ₁ (baryWeight g.tri k x) *
              g.grad k (x - g.tri.points k)) * derivWeight g.tri k u +
          ψ₁ (baryWeight g.tri k x) * g.grad k u) := by
  simp [basicTriInterpDeriv_def]

/-- Every barycentric weight `baryWeight T k` is $C^1$ on `T.closedSimplex`. -/
theorem baryWeight_isC1On (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    IsC1On T.closedSimplex (baryWeight T k) :=
  isC1On_of_continuousOn_hasFDerivAt (closedSimplex_subset_closure_interior T)
    (continuous_baryWeight T k).continuousOn continuousOn_const
    fun x _ ↦ hasFDerivAt_baryWeight T k x

/-- On `T.closedSimplex`, `c1FDeriv` of `baryWeight T k` equals `derivWeight T k`. -/
@[simp]
theorem c1FDeriv_baryWeight (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    c1FDeriv T.closedSimplex (baryWeight T k) x = derivWeight T k :=
  c1FDeriv_eq_of_continuousOn_hasFDerivAt (closedSimplex_subset_closure_interior T)
    (continuous_baryWeight T k).continuousOn continuousOn_const
    (fun y _ ↦ hasFDerivAt_baryWeight T k y) hx

private theorem clmSubPoint_hasFDerivAt (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 3) (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ A (y - T.points k)) A x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ A (y - T.points k)) =
      fun y ↦ A y - A (T.points k) := funext fun y ↦ map_sub A y (T.points k)
  rw [heq]
  exact A.hasFDerivAt.sub_const (A (T.points k))

private theorem clmSubPoint_isC1On (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 3) (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    IsC1On T.closedSimplex (fun x ↦ A (x - T.points k)) :=
  isC1On_of_continuousOn_hasFDerivAt (closedSimplex_subset_closure_interior T)
    (A.continuous.comp (continuous_id.sub continuous_const)).continuousOn
    (continuousOn_const (c := A)) fun x _ ↦ clmSubPoint_hasFDerivAt T k A x

private theorem c1FDeriv_clmSubPoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 3) (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    c1FDeriv T.closedSimplex (fun y ↦ A (y - T.points k)) x = A :=
  c1FDeriv_eq_of_continuousOn_hasFDerivAt (closedSimplex_subset_closure_interior T)
    (A.continuous.comp (continuous_id.sub continuous_const)).continuousOn
    (continuousOn_const (c := A)) (fun y _ ↦ clmSubPoint_hasFDerivAt T k A y) hx

private theorem basicTriInterp_eq_sum (ψ₀ ψ₁ : ℝ → ℝ) (g : FirstOrderGerm) :
    basicTriInterp ψ₀ ψ₁ g =
      ∑ k : Fin 3, (g.val k • (ψ₀ ∘ baryWeight g.tri k) +
        (ψ₁ ∘ baryWeight g.tri k) * (fun x ↦ g.grad k (x - g.tri.points k))) := by
  ext x
  simp only [basicTriInterp_def, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.mul_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Regularity of `basicTriInterp`: if `ψ₀, ψ₁ ∈ C^1([0, 1])`, then `basicTriInterp ψ₀ ψ₁ g`
belongs to `C^1(T)` on `g.tri.closedSimplex`. -/
theorem basicTriInterp_isC1On {ψ₀ ψ₁ : ℝ → ℝ}
    (h₀ : IsC1OnReal (Set.Icc 0 1) ψ₀) (h₁ : IsC1OnReal (Set.Icc 0 1) ψ₁)
    (g : FirstOrderGerm) :
    IsC1On g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g) := by
  rw [basicTriInterp_eq_sum]
  refine IsC1On.sum Finset.univ (closedSimplex_subset_closure_interior g.tri) _ fun k _ ↦ ?_
  have hmap : MapsTo (baryWeight g.tri k) g.tri.closedSimplex (Set.Icc 0 1) :=
    fun _ hx ↦ baryWeight_mem_Icc_of_mem_closedSimplex g.tri hx k
  have hc0 : IsC1On g.tri.closedSimplex (ψ₀ ∘ baryWeight g.tri k) :=
    h₀.comp_isC1On_of_convex (convex_Icc 0 1) (baryWeight_isC1On g.tri k) hmap
  have hc1 : IsC1On g.tri.closedSimplex (ψ₁ ∘ baryWeight g.tri k) :=
    h₁.comp_isC1On_of_convex (convex_Icc 0 1) (baryWeight_isC1On g.tri k) hmap
  exact (hc0.smul (g.val k)).add (hc1.mul (clmSubPoint_isC1On g.tri k (g.grad k)))

/-- Extended Fréchet derivative formula for `basicTriInterp` on `g.tri.closedSimplex`. -/
theorem c1FDeriv_basicTriInterp {ψ₀ ψ₁ : ℝ → ℝ}
    (h₀ : IsC1OnReal (Set.Icc 0 1) ψ₀) (h₁ : IsC1OnReal (Set.Icc 0 1) ψ₁)
    (g : FirstOrderGerm) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.closedSimplex) :
    c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g) x = basicTriInterpDeriv ψ₀ ψ₁ g x := by
  rw [basicTriInterp_eq_sum, basicTriInterpDeriv_def]
  have hmap : ∀ k : Fin 3, MapsTo (baryWeight g.tri k) g.tri.closedSimplex (Set.Icc 0 1) :=
    fun k _ hx ↦ baryWeight_mem_Icc_of_mem_closedSimplex g.tri hx k
  have hc0 : ∀ k : Fin 3, IsC1On g.tri.closedSimplex (ψ₀ ∘ baryWeight g.tri k) := fun k ↦
    h₀.comp_isC1On_of_convex (convex_Icc 0 1) (baryWeight_isC1On g.tri k) (hmap k)
  have hc1 : ∀ k : Fin 3, IsC1On g.tri.closedSimplex (ψ₁ ∘ baryWeight g.tri k) := fun k ↦
    h₁.comp_isC1On_of_convex (convex_Icc 0 1) (baryWeight_isC1On g.tri k) (hmap k)
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      IsC1On g.tri.closedSimplex (g.val k • (ψ₀ ∘ baryWeight g.tri k) +
        (ψ₁ ∘ baryWeight g.tri k) * (fun y ↦ g.grad k (y - g.tri.points k))) := fun k _ ↦
    ((hc0 k).smul (g.val k)).add ((hc1 k).mul (clmSubPoint_isC1On g.tri k (g.grad k)))
  rw [c1FDeriv_sum Finset.univ (closedSimplex_subset_closure_interior g.tri) _ hterm hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub := clmSubPoint_isC1On g.tri k (g.grad k)
  rw [c1FDeriv_add ((hc0 k).smul (g.val k)) ((hc1 k).mul hsub) hx,
    c1FDeriv_smul (g.val k) (hc0 k) hx, c1FDeriv_mul (hc1 k) hsub hx,
    c1FDeriv_comp_isC1On_of_convex (convex_Icc 0 1) h₀ (baryWeight_isC1On g.tri k) (hmap k) hx,
    c1FDeriv_comp_isC1On_of_convex (convex_Icc 0 1) h₁ (baryWeight_isC1On g.tri k) (hmap k) hx,
    c1FDeriv_baryWeight g.tri k hx, c1FDeriv_clmSubPoint g.tri k (g.grad k) hx]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

/-- Interior Fréchet differentiability of `basicTriInterp` on `g.tri.openSimplex`. -/
theorem hasFDerivAt_basicTriInterp_of_mem_openSimplex {ψ₀ ψ₁ : ℝ → ℝ}
    (h₀ : IsC1OnReal (Set.Icc 0 1) ψ₀) (h₁ : IsC1OnReal (Set.Icc 0 1) ψ₁)
    (g : FirstOrderGerm) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.openSimplex) :
    HasFDerivAt (basicTriInterp ψ₀ ψ₁ g) (basicTriInterpDeriv ψ₀ ψ₁ g x) x := by
  have hcl : x ∈ g.tri.closedSimplex := g.tri.openSimplex_subset_closedSimplex hx
  rw [← c1FDeriv_basicTriInterp h₀ h₁ g hcl]
  exact hasFDerivAt_c1FDeriv_of_isC1On_interior (basicTriInterp_isC1On h₀ h₁ g)
    (g.tri.openSimplex_def ▸ hx)

/-- Expansion of a linear functional evaluated on `x - T.points k` in terms of barycentric
weights. -/
theorem clm_sub_point_eq_sum_baryWeight
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (k : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    A (x - T.points k) = ∑ i : Fin 3, A (T.points i - T.points k) * baryWeight T i x := by
  conv_lhs => rw [sub_point_eq_sum_baryWeight_smul T k x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Expansion of `g.grad k (x - g.tri.points k)` in terms of barycentric weights. -/
theorem grad_sub_point_eq_sum_baryWeight (g : FirstOrderGerm) (k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    g.grad k (x - g.tri.points k) =
      ∑ i : Fin 3, g.grad k (g.tri.points i - g.tri.points k) * baryWeight g.tri i x :=
  clm_sub_point_eq_sum_baryWeight g.tri (g.grad k) k x

/-- Vertex value interpolation property of `basicTriInterp` for any admissible shape pair. -/
theorem basicTriInterp_vertex {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) (i : Fin 3) :
    basicTriInterp ψ₀ ψ₁ g (g.tri.points i) = g.val i := by
  rw [basicTriInterp_def]
  trans ∑ k : Fin 3, if k = i then g.val i else 0
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [baryWeight_vertex]
    by_cases hki : k = i
    · subst hki; simp [hψ.left_one, hψ.right_one]
    · simp [hki, hψ.left_zero, hψ.right_zero]
  · simp

/-- Vertex formal derivative interpolation property of `basicTriInterpDeriv` for any admissible
shape pair. -/
theorem basicTriInterpDeriv_vertex {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) (i : Fin 3) :
    basicTriInterpDeriv ψ₀ ψ₁ g (g.tri.points i) = g.grad i := by
  rw [basicTriInterpDeriv_def]
  trans ∑ k : Fin 3, if k = i then g.grad i else 0
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [baryWeight_vertex]
    by_cases hki : k = i
    · subst hki
      simp [hψ.deriv_left_one, hψ.right_one]
    · simp [hki, hψ.deriv_left_zero, hψ.deriv_right_zero, hψ.right_zero]
  · simp

/-- Vertex Fréchet derivative interpolation property `c1FDeriv` for any admissible shape pair. -/
theorem c1FDeriv_basicTriInterp_vertex {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) (i : Fin 3) :
    c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g) (g.tri.points i) = g.grad i := by
  rw [c1FDeriv_basicTriInterp hψ.isC1OnReal_left hψ.isC1OnReal_right g
    (point_mem_closedSimplex g.tri i), basicTriInterpDeriv_vertex hψ g i]

/-- Necessity of the admissibility conditions: if `ψ₀, ψ₁ ∈ C^1([0, 1])` interpolate arbitrary
first-order vertex values and gradients at vertex `0` of a single nondegenerate triangle `T`,
then `(ψ₀, ψ₁)` is an admissible shape pair. -/
theorem isAdmissibleShapePair_of_hermite_interp_on
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : IsC1OnReal (Set.Icc 0 1) ψ₀) (h₁ : IsC1OnReal (Set.Icc 0 1) ψ₁)
    (hinterp : ∀ g : FirstOrderGerm, g.tri = T →
      basicTriInterp ψ₀ ψ₁ g (T.points 0) = g.val 0 ∧
      c1FDeriv T.closedSimplex (basicTriInterp ψ₀ ψ₁ g) (T.points 0) = g.grad 0) :
    IsAdmissibleShapePair ψ₀ ψ₁ := by
  have hp0 := point_mem_closedSimplex T 0
  have hb0 : baryWeight T 0 (T.points 0) = 1 := by simp
  have hb1 : baryWeight T 1 (T.points 0) = 0 := by
    rw [baryWeight_vertex, ite_eq_right_iff]; intro h; exact absurd h (by decide)
  have hb2 : baryWeight T 2 (T.points 0) = 0 := by
    rw [baryWeight_vertex, ite_eq_right_iff]; intro h; exact absurd h (by decide)
  let v := T.points 1 - T.points 0
  have hv0 : derivWeight T 0 v = -1 := by
    dsimp [v]; rw [derivWeight_sub_vertex]; norm_num
  have hv1 : derivWeight T 1 v = 1 := by
    dsimp [v]; rw [derivWeight_sub_vertex]; norm_num
  have hv2 : derivWeight T 2 v = 0 := by
    dsimp [v]; rw [derivWeight_sub_vertex]; norm_num
  have hv1_rev : derivWeight T 1 (T.points 0 - T.points 1) = -1 := by
    rw [derivWeight_sub_vertex]; norm_num
  let g₁ : FirstOrderGerm := ⟨T, ![1, 0, 0], 0⟩
  have hg₁ := hinterp g₁ rfl
  have hval_left_one : ψ₀ 1 = 1 := by
    have h := hg₁.1
    rw [basicTriInterp_def, Fin.sum_univ_three] at h
    simpa [g₁, hb0, hb1, hb2] using h
  have hderiv_left_one : extDerivReal (Set.Icc 0 1) ψ₀ 1 = 0 := by
    have h := congrArg (fun L ↦ L v) hg₁.2
    rw [c1FDeriv_basicTriInterp h₀ h₁ g₁ hp0, basicTriInterpDeriv_apply, Fin.sum_univ_three] at h
    simp only [g₁, hb0, hb1, hb2, hv0, hv1, hv2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, zero_apply, mul_one, mul_zero, add_zero] at h
    linarith
  let g₂ : FirstOrderGerm := ⟨T, ![0, 1, 0], 0⟩
  have hg₂ := hinterp g₂ rfl
  have hval_left_zero : ψ₀ 0 = 0 := by
    have h := hg₂.1
    rw [basicTriInterp_def, Fin.sum_univ_three] at h
    simpa [g₂, hb0, hb1, hb2] using h
  have hderiv_left_zero : extDerivReal (Set.Icc 0 1) ψ₀ 0 = 0 := by
    have h := congrArg (fun L ↦ L v) hg₂.2
    rw [c1FDeriv_basicTriInterp h₀ h₁ g₂ hp0, basicTriInterpDeriv_apply, Fin.sum_univ_three] at h
    simp only [g₂, hb0, hb1, hb2, hv0, hv1, hv2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, zero_apply, mul_zero, zero_mul, mul_one, add_zero,
      zero_add] at h
    exact h
  let g₃ : FirstOrderGerm := ⟨T, 0, ![0, derivWeight T 1, 0]⟩
  have hg₃ := hinterp g₃ rfl
  have hval_right_zero : ψ₁ 0 = 0 := by
    have h := hg₃.1
    rw [basicTriInterp_def, Fin.sum_univ_three] at h
    simp only [g₃, hb0, hb1, hb2, hv1_rev, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_apply, mul_zero, zero_add, add_zero] at h
    linarith
  have hderiv_right_zero : extDerivReal (Set.Icc 0 1) ψ₁ 0 = 0 := by
    have h := congrArg (fun L ↦ L v) hg₃.2
    rw [c1FDeriv_basicTriInterp h₀ h₁ g₃ hp0, basicTriInterpDeriv_apply, Fin.sum_univ_three] at h
    simp only [g₃, hb0, hb1, hb2, hv0, hv1, hv2, hv1_rev, hval_right_zero, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_apply, mul_zero, zero_add,
      add_zero] at h
    linarith
  let g₄ : FirstOrderGerm := ⟨T, 0, ![derivWeight T 1, 0, 0]⟩
  have hg₄ := hinterp g₄ rfl
  have hval_right_one : ψ₁ 1 = 1 := by
    have h := congrArg (fun L ↦ L v) hg₄.2
    rw [c1FDeriv_basicTriInterp h₀ h₁ g₄ hp0, basicTriInterpDeriv_apply, Fin.sum_univ_three] at h
    simp only [g₄, hb0, hb1, hb2, hv0, hv1, hv2, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_apply, sub_self, map_zero, mul_zero, zero_mul,
      add_zero, zero_add, mul_one] at h
    exact h
  exact ⟨h₀, h₁, hval_left_zero, hderiv_left_zero, hval_right_zero, hderiv_right_zero,
    hderiv_left_one, hval_left_one, hval_right_one⟩

/-- Sufficiency and necessity of `IsAdmissibleShapePair` for first-order Hermite vertex
interpolation on arbitrary germs. -/
theorem isAdmissibleShapePair_iff_hermite_interp {ψ₀ ψ₁ : ℝ → ℝ}
    (h₀ : IsC1OnReal (Set.Icc 0 1) ψ₀) (h₁ : IsC1OnReal (Set.Icc 0 1) ψ₁) :
    IsAdmissibleShapePair ψ₀ ψ₁ ↔
      ∀ g : FirstOrderGerm, ∀ i : Fin 3,
        basicTriInterp ψ₀ ψ₁ g (g.tri.points i) = g.val i ∧
        c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g) (g.tri.points i) = g.grad i :=
  ⟨fun hψ g i ↦ ⟨basicTriInterp_vertex hψ g i, c1FDeriv_basicTriInterp_vertex hψ g i⟩,
   fun h ↦ isAdmissibleShapePair_of_hermite_interp_on stdPlanarTriangle h₀ h₁
     fun g hg ↦ hg ▸ h g 0⟩

/-- Edge restriction formula for `basicTriInterp` along `edgePoint g.tri i j t`. -/
theorem basicTriInterp_edgePoint {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (t : ℝ) :
    basicTriInterp ψ₀ ψ₁ g (edgePoint g.tri i j t) =
      ψ₀ t * g.val i + ψ₁ t * (1 - t) * g.grad i (g.tri.points j - g.tri.points i) +
        ψ₀ (1 - t) * g.val j +
        ψ₁ (1 - t) * t * g.grad j (g.tri.points i - g.tri.points j) := by
  rw [basicTriInterp_def, sum_fin3_eq_of_distinct _ hij hjk hik,
    baryWeight_edgePoint_left g.tri hij t, baryWeight_edgePoint_right g.tri hij t,
    baryWeight_edgePoint_third g.tri hik hjk t, edgePoint_sub_left, edgePoint_sub_right,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψ.left_zero, hψ.right_zero]
  ring

/-- Edge restriction formula for `basicTriInterpDeriv` along `edgePoint g.tri i j t`. -/
theorem basicTriInterpDeriv_edgePoint {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (t : ℝ) :
    basicTriInterpDeriv ψ₀ ψ₁ g (edgePoint g.tri i j t) =
      ((extDerivReal (Set.Icc 0 1) ψ₀ t * g.val i +
          extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) *
            g.grad i (g.tri.points j - g.tri.points i)) • derivWeight g.tri i +
        ψ₁ t • g.grad i) +
      ((extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) * g.val j +
          extDerivReal (Set.Icc 0 1) ψ₁ (1 - t) * t *
            g.grad j (g.tri.points i - g.tri.points j)) • derivWeight g.tri j +
        ψ₁ (1 - t) • g.grad j) := by
  rw [basicTriInterpDeriv_def, sum_fin3_eq_of_distinct _ hij hjk hik,
    baryWeight_edgePoint_left g.tri hij t, baryWeight_edgePoint_right g.tri hij t,
    baryWeight_edgePoint_third g.tri hik hjk t, edgePoint_sub_left, edgePoint_sub_right,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψ.deriv_left_zero, hψ.deriv_right_zero,
    hψ.right_zero]
  simp only [zero_mul, add_zero, zero_smul, mul_assoc]

/-- Edge restriction formula for `c1FDeriv` of `basicTriInterp` along `edgePoint g.tri i j t`
for `t ∈ [0, 1]`. -/
theorem c1FDeriv_basicTriInterp_edgePoint {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g) (edgePoint g.tri i j t) =
      ((extDerivReal (Set.Icc 0 1) ψ₀ t * g.val i +
          extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) *
            g.grad i (g.tri.points j - g.tri.points i)) • derivWeight g.tri i +
        ψ₁ t • g.grad i) +
      ((extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) * g.val j +
          extDerivReal (Set.Icc 0 1) ψ₁ (1 - t) * t *
            g.grad j (g.tri.points i - g.tri.points j)) • derivWeight g.tri j +
        ψ₁ (1 - t) • g.grad j) := by
  rw [c1FDeriv_basicTriInterp hψ.isC1OnReal_left hψ.isC1OnReal_right g
      (edgePoint_mem_closedSimplex g.tri i j ht),
    basicTriInterpDeriv_edgePoint hψ g hij hjk hik t]

/-- Directional derivative evaluation of `c1FDeriv` of `basicTriInterp` along `edgePoint` for
`t ∈ [0, 1]`. -/
theorem c1FDeriv_basicTriInterp_edgePoint_apply {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ : IsAdmissibleShapePair ψ₀ ψ₁) (g : FirstOrderGerm) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    c1FDeriv g.tri.closedSimplex (basicTriInterp ψ₀ ψ₁ g) (edgePoint g.tri i j t) u =
      (extDerivReal (Set.Icc 0 1) ψ₀ t * g.val i +
        extDerivReal (Set.Icc 0 1) ψ₁ t * (1 - t) *
          g.grad i (g.tri.points j - g.tri.points i)) * derivWeight g.tri i u +
        ψ₁ t * g.grad i u +
      (extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) * g.val j +
        extDerivReal (Set.Icc 0 1) ψ₁ (1 - t) * t *
          g.grad j (g.tri.points i - g.tri.points j)) * derivWeight g.tri j u +
        ψ₁ (1 - t) * g.grad j u := by
  rw [c1FDeriv_basicTriInterp_edgePoint hψ g hij hjk hik ht]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma exists_third_fin3 {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, j ≠ k ∧ i ≠ k := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact absurd rfl hij

/-- Along any edge `[p_{i₁}, p_{j₁}] = [p_{i₂}, p_{j₂}]` of two triangles with matching vertex
values and gradients, `basicTriInterp` agrees pointwise on the edge. -/
theorem basicTriInterp_edgePoint_congr {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g₁ g₂ : FirstOrderGerm) {i₁ j₁ i₂ j₂ : Fin 3} (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂)
    (hpi : g₁.tri.points i₁ = g₂.tri.points i₂)
    (hpj : g₁.tri.points j₁ = g₂.tri.points j₂)
    (hvi : g₁.val i₁ = g₂.val i₂) (hvj : g₁.val j₁ = g₂.val j₂)
    (hgi : g₁.grad i₁ = g₂.grad i₂) (hgj : g₁.grad j₁ = g₂.grad j₂) (t : ℝ) :
    basicTriInterp ψ₀ ψ₁ g₁ (edgePoint g₁.tri i₁ j₁ t) =
      basicTriInterp ψ₀ ψ₁ g₂ (edgePoint g₂.tri i₂ j₂ t) := by
  obtain ⟨k₁, hjk₁, hik₁⟩ := exists_third_fin3 hij₁
  obtain ⟨k₂, hjk₂, hik₂⟩ := exists_third_fin3 hij₂
  rw [basicTriInterp_edgePoint hψ g₁ hij₁ hjk₁ hik₁ t,
    basicTriInterp_edgePoint hψ g₂ hij₂ hjk₂ hik₂ t, hpi, hpj, hvi, hvj, hgi, hgj]

/-- `basicTriInterp` vanishes along `edgePoint g.tri i j t` whenever the vertex values and edge
directional derivatives at `i, j` vanish. -/
theorem basicTriInterp_edgePoint_eq_zero {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) {i j : Fin 3} (hij : i ≠ j)
    (hvi : g.val i = 0) (hvj : g.val j = 0)
    (hgi : g.grad i (g.tri.points j - g.tri.points i) = 0)
    (hgj : g.grad j (g.tri.points i - g.tri.points j) = 0) (t : ℝ) :
    basicTriInterp ψ₀ ψ₁ g (edgePoint g.tri i j t) = 0 := by
  obtain ⟨k, hjk, hik⟩ := exists_third_fin3 hij
  rw [basicTriInterp_edgePoint hψ g hij hjk hik t, hvi, hvj, hgi, hgj]
  ring

/-- `basicTriInterp` vanishes on the entire edge `g.tri.faceSet {i, j}` (`i ≠ j`) whenever the
vertex values and edge directional derivatives at `i, j` vanish. -/
theorem basicTriInterp_edge_eq_zero {ψ₀ ψ₁ : ℝ → ℝ} (hψ : IsAdmissibleShapePair ψ₀ ψ₁)
    (g : FirstOrderGerm) {i j : Fin 3} (hij : i ≠ j)
    (hvi : g.val i = 0) (hvj : g.val j = 0)
    (hgi : g.grad i (g.tri.points j - g.tri.points i) = 0)
    (hgj : g.grad j (g.tri.points i - g.tri.points j) = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ g.tri.faceSet {i, j}) :
    basicTriInterp ψ₀ ψ₁ g x = 0 := by
  obtain ⟨t, -, rfl⟩ := (mem_faceSet_pair_iff_exists_edgePoint g.tri i j x).mp hx
  exact basicTriInterp_edgePoint_eq_zero hψ g hij hvi hvj hgi hgj t

end BasicTriangularInterp

end Papers.arxiv_2308_15201
