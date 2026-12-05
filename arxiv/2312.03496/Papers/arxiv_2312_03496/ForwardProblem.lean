module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kent-Andre Mardal, Jarle Sogn, Marius
   Zeinhofer, "Variational Formulations of the Strong Formulation -- Forward and Inverse
   Modeling using Isogeometric Analysis and Physics-Informed Networks", arXiv:2312.03496,
   https://arxiv.org/abs/2312.03496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2312_03496.Spaces
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Forward Least-Squares PINN Formulation and Green's Identity (`arXiv:2312.03496`, §2)

This module formalizes Sections 1–3 of the forward Poisson least-squares analysis in Section 2
(Theorem 1) of Mardal–Sogn–Zeinhofer (`arXiv:2312.03496`) on the intersection Hilbert space
`V_α = α L²(∂Ω) ∩ H²(Ω)` (`WeightedBoundaryH2Space Ω μb α`) under standard Lean axioms (see
`Papers.arxiv_2312_03496.ForwardConverse` for the full boundary converse and Euclidean ball
witness):

1. **Forward least-squares functional**:
   `forwardFunctional Ω μb α f g v = ‖-Δ_w v - f‖_{L²(Ω)}² + α² ‖v|_{∂Ω} - g‖_{L²(∂Ω)}²`.
2. **Variational formulation & well-posedness (`\label{L1var}`, Theorem 1)**:
   - Quadratic expansion `forwardFunctional_add` and global minimizer characterization
     `isMinOn_forwardFunctional_iff_variational`.
   - Existence and uniqueness (`existsUnique_forwardVariational`,
     `existsUnique_isMinOn_forwardFunctional`), the solution operator `forwardSolution`, and the
     a priori stability estimate `‖forwardSolution Ω μb α f g‖ ≤ ‖f‖ + α * ‖g‖`.
3. **Strong fourth-order biharmonic boundary value problem (`\label{L1strong1Alt}`–
   `\label{L1strong3Alt}`, Theorem 1)**:
   - Perimeter boundary measure `boundaryPerimeterMeasure`, Green's second identity
     `green_second_identity_perimeter`, and the integration-by-parts decomposition
     `forward_green_identity` relating `(-Δ u - f, -Δ v)_Ω + α² (u - g, v)_{∂*Ω}` to the interior
     biharmonic residual `Δ² u + Δ f = 0` and the two natural boundary conditions `-Δ u = f` and
     `α² u - ∂_n Δ u = α² g + ∂_n f` on the reduced boundary `∂*Ω`.
   - Strong-to-variational direction (`isForwardVariational_of_strong`, `isMinOn_of_strong`).
   - Variational-to-strong interior biharmonic converse
     (`integral_biharmonic_sub_laplacian_mul_testFunction_eq_zero`,
     `isForwardStrong_biharmonic_of_variational`).

## Main declarations

- `forwardFunctional`, `forwardFunctional_def`, `forwardFunctional_apply`,
  `forwardFunctional_nonneg`.
- `IsForwardVariationalSolution`, `isForwardVariationalSolution_iff_inner`,
  `forwardFunctional_add`, `isMinOn_forwardFunctional_iff_variational`.
- `forwardRhsL`, `existsUnique_forwardVariational`, `existsUnique_isMinOn_forwardFunctional`,
  `forwardSolution`, `isForwardVariationalSolution_forwardSolution`, `isMinOn_forwardSolution`,
  `eq_forwardSolution_of_variational`, `norm_forwardSolution_le`.
- `biharmonic`, `normalDeriv`, `normalDeriv_neg`, `normalDeriv_sub`,
  `boundaryPerimeterMeasure`, `ae_mem_reducedBoundary_boundaryPerimeterMeasure`,
  `isFiniteMeasure_boundaryPerimeterMeasure`, `boundaryPerimeterMeasure_ball_pos`,
  `integrable_mul_normalDeriv_boundaryPerimeter`, `contDiffOn_laplacian_two'`,
  `contDiffOn_gradient_one'`, `green_second_identity_perimeter`,
  `IsForwardStrongSolution`, `forward_green_identity`,
  `memLp_boundaryPerimeter_of_continuousOn`, `memLp_laplacian_of_contDiffOn`,
  `isForwardVariational_of_strong`, `isMinOn_of_strong`, `variational_green_eq_zero`,
  `integral_biharmonic_sub_laplacian_mul_testFunction_eq_zero`,
  `isForwardStrong_biharmonic_of_variational`.

## Source correspondence

- `main.tex` (Section 1, line 114; Section 2, lines 70–75,
  123–164, Theorem 1):
  - Least-squares objective `L_1(v; f, g)`: `forwardFunctional`.
  - Variational formulation: `IsForwardVariationalSolution`.
  - Outward normal derivative `∂_n = n · ∇` (line 114): `normalDeriv`.
  - Strong biharmonic system (`\label{L1strong1Alt}`–`\label{L1strong3Alt}`):
    `IsForwardStrongSolution`.
  - Theorem 1 (well-posedness, Green's identity, strong-to-variational direction, and interior
    biharmonic converse): `isMinOn_forwardFunctional_iff_variational`,
    `existsUnique_forwardVariational`, `existsUnique_isMinOn_forwardFunctional`,
    `forward_green_identity`, `isForwardVariational_of_strong`,
    `isForwardStrong_biharmonic_of_variational`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2312_03496

/-! ### 1. Forward Least-Squares Functional and Variational Equivalence -/

section VariationalForward

variable {d : ℕ}

/-- Forward PINN least-squares functional `L_1(v; f, g) = ‖-Δ_w v - f‖_{L²(Ω)}² +
α² ‖v|_{∂Ω} - g‖_{L²(∂Ω)}²` (`\label{L1}`, `main.tex`, line 73). -/
@[expose]
def forwardFunctional (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) (v : WeightedBoundaryH2Space Ω μb α) : ℝ :=
  ‖-WeightedBoundaryH2Space.weakLaplacianL v - f‖ ^ 2 +
    α ^ 2 * ‖WeightedBoundaryH2Space.boundaryTraceL v - g‖ ^ 2

theorem forwardFunctional_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) :
    forwardFunctional Ω μb α f g = fun v ↦
      ‖-WeightedBoundaryH2Space.weakLaplacianL v - f‖ ^ 2 +
        α ^ 2 * ‖WeightedBoundaryH2Space.boundaryTraceL v - g‖ ^ 2 :=
  rfl

@[simp]
theorem forwardFunctional_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) (v : WeightedBoundaryH2Space Ω μb α) :
    forwardFunctional Ω μb α f g v =
      ‖-WeightedBoundaryH2Space.weakLaplacianL v - f‖ ^ 2 +
        α ^ 2 * ‖WeightedBoundaryH2Space.boundaryTraceL v - g‖ ^ 2 :=
  rfl

theorem forwardFunctional_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) (v : WeightedBoundaryH2Space Ω μb α) :
    0 ≤ forwardFunctional Ω μb α f g v :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg α) (sq_nonneg _))

/-- Variational formulation of the forward problem (`\label{L1var}`, `main.tex`, lines 127–132):
`⟪Δ_w u, Δ_w v⟫_{L²(Ω)} + α² ⟪u|_{∂Ω}, v|_{∂Ω}⟫_{L²(∂Ω)} =
⟪f, -Δ_w v⟫_{L²(Ω)} + α² ⟪g, v|_{∂Ω}⟫_{L²(∂Ω)}` for all `v ∈ V_α`. -/
@[expose]
def IsForwardVariationalSolution (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) (u : WeightedBoundaryH2Space Ω μb α) : Prop :=
  ∀ v : WeightedBoundaryH2Space Ω μb α,
    ⟪WeightedBoundaryH2Space.weakLaplacianL u,
        WeightedBoundaryH2Space.weakLaplacianL v⟫_ℝ +
      α ^ 2 *
        ⟪WeightedBoundaryH2Space.boundaryTraceL u,
          WeightedBoundaryH2Space.boundaryTraceL v⟫_ℝ =
      ⟪f, -WeightedBoundaryH2Space.weakLaplacianL v⟫_ℝ +
        α ^ 2 * ⟪g, WeightedBoundaryH2Space.boundaryTraceL v⟫_ℝ

/-- Rewriting `IsForwardVariationalSolution` in terms of the inner product on `V_α`. -/
theorem isForwardVariationalSolution_iff_inner
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {μb : Measure (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} [Fact (0 < α)]
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {g : Lp ℝ 2 μb} {u : WeightedBoundaryH2Space Ω μb α} :
    IsForwardVariationalSolution Ω μb α f g u ↔
      ∀ v : WeightedBoundaryH2Space Ω μb α,
        ⟪u, v⟫_ℝ =
          ⟪f, -WeightedBoundaryH2Space.weakLaplacianL v⟫_ℝ +
            α ^ 2 * ⟪g, WeightedBoundaryH2Space.boundaryTraceL v⟫_ℝ :=
  forall_congr' fun v ↦ by rw [WeightedBoundaryH2Space.inner_eq, add_comm]

private lemma norm_sub_add_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) :
    ‖(a - b) + c‖ ^ 2 = ‖a - b‖ ^ 2 + 2 * (⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ) + ‖c‖ ^ 2 := by
  rw [norm_add_sq_real, inner_sub_left]

private lemma hilbert_quad_step {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (α : ℝ) (uL wL f : H₁) (uT wT g : H₂) :
    ‖(-uL - f) + (-wL)‖ ^ 2 + α ^ 2 * ‖(uT - g) + wT‖ ^ 2 =
      (‖-uL - f‖ ^ 2 + α ^ 2 * ‖uT - g‖ ^ 2) +
        2 * ((α ^ 2 * ⟪uT, wT⟫_ℝ + ⟪uL, wL⟫_ℝ) -
          (⟪f, -wL⟫_ℝ + α ^ 2 * ⟪g, wT⟫_ℝ)) +
        (α ^ 2 * ‖wT‖ ^ 2 + ‖wL‖ ^ 2) := by
  rw [norm_sub_add_sq, norm_sub_add_sq, inner_neg_left uL (-wL), inner_neg_right uL wL,
    neg_neg, norm_neg]
  ring

/-- Quadratic expansion of `forwardFunctional` along perturbations `u + w` in `V_α`. -/
theorem forwardFunctional_add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {μb : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) (u w : WeightedBoundaryH2Space Ω μb α) :
    forwardFunctional Ω μb α f g (u + w) =
      forwardFunctional Ω μb α f g u +
        2 *
          (⟪u, w⟫_ℝ -
            (⟪f, -WeightedBoundaryH2Space.weakLaplacianL w⟫_ℝ +
              α ^ 2 * ⟪g, WeightedBoundaryH2Space.boundaryTraceL w⟫_ℝ)) +
        ‖w‖ ^ 2 := by
  have hL : -WeightedBoundaryH2Space.weakLaplacianL (u + w) - f =
      (-WeightedBoundaryH2Space.weakLaplacianL u - f) +
        (-WeightedBoundaryH2Space.weakLaplacianL w) := by
    rw [map_add]; abel
  have hT : WeightedBoundaryH2Space.boundaryTraceL (u + w) - g =
      (WeightedBoundaryH2Space.boundaryTraceL u - g) +
        WeightedBoundaryH2Space.boundaryTraceL w := by
    rw [map_add]; abel
  rw [forwardFunctional_apply, forwardFunctional_apply, hL, hT,
    WeightedBoundaryH2Space.inner_eq u w, WeightedBoundaryH2Space.norm_sq_eq w]
  exact hilbert_quad_step α
    (WeightedBoundaryH2Space.weakLaplacianL u) (WeightedBoundaryH2Space.weakLaplacianL w) f
    (WeightedBoundaryH2Space.boundaryTraceL u) (WeightedBoundaryH2Space.boundaryTraceL w) g

/-- Global minimization of `forwardFunctional` over `V_α` is equivalent to solving the
variational equation `IsForwardVariationalSolution` (`\label{L1}`, Theorem 1). -/
theorem isMinOn_forwardFunctional_iff_variational
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {μb : Measure (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) (u : WeightedBoundaryH2Space Ω μb α) :
    IsMinOn (forwardFunctional Ω μb α f g) Set.univ u ↔
      IsForwardVariationalSolution Ω μb α f g u := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, mem_univ,
    forall_true_left, isForwardVariationalSolution_iff_inner]
  refine ⟨fun hmin w ↦ sub_eq_zero.mp ?_, fun hvar v ↦ ?_⟩
  · let R : ℝ := ⟪u, w⟫_ℝ -
      (⟪f, -WeightedBoundaryH2Space.weakLaplacianL w⟫_ℝ +
        α ^ 2 * ⟪g, WeightedBoundaryH2Space.boundaryTraceL w⟫_ℝ)
    by_contra hne
    let t : ℝ := -R / (‖w‖ ^ 2 + 1)
    have hden : 0 < ‖w‖ ^ 2 + 1 := by positivity
    have hle := hmin (u + t • w)
    rw [forwardFunctional_add] at hle
    have hlin : ⟪u, t • w⟫_ℝ -
        (⟪f, -WeightedBoundaryH2Space.weakLaplacianL (t • w)⟫_ℝ +
          α ^ 2 * ⟪g, WeightedBoundaryH2Space.boundaryTraceL (t • w)⟫_ℝ) = t * R := by
      simp only [map_smul, ← smul_neg, inner_smul_right]
      dsimp only [R]; ring
    rw [hlin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    have hquad : 2 * (t * R) + t ^ 2 * ‖w‖ ^ 2 < 0 := by
      have heq : 2 * (t * R) + t ^ 2 * ‖w‖ ^ 2 =
          -(R ^ 2 * (‖w‖ ^ 2 + 2)) / (‖w‖ ^ 2 + 1) ^ 2 := by
        dsimp only [t]; field_simp [hden.ne']; ring
      rw [heq]
      exact div_neg_of_neg_of_pos
        (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hne) (by positivity))) (sq_pos_of_pos hden)
    linarith
  · rw [(add_sub_cancel u v).symm, forwardFunctional_add, hvar (v - u), sub_self, mul_zero,
      add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-! ### 2. Well-Posedness of the Forward Variational Problem (`Theorem 1`) -/

/-- Continuous linear right-hand side functional
`v ↦ ⟪f, -Δ_w v⟫_{L²(Ω)} + α² ⟪g, v|_{∂Ω}⟫_{L²(∂Ω)}` lying in `StrongDual ℝ V_α`
(`main.tex`, line 160). -/
@[expose]
def forwardRhsL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) : StrongDual ℝ (WeightedBoundaryH2Space Ω μb α) :=
  (InnerProductSpace.toDual ℝ _ f).comp (-WeightedBoundaryH2Space.weakLaplacianL) +
    (α ^ 2) • ((InnerProductSpace.toDual ℝ _ g).comp WeightedBoundaryH2Space.boundaryTraceL)

@[simp]
theorem forwardRhsL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) (v : WeightedBoundaryH2Space Ω μb α) :
    forwardRhsL Ω μb α f g v =
      ⟪f, -WeightedBoundaryH2Space.weakLaplacianL v⟫_ℝ +
        α ^ 2 * ⟪g, WeightedBoundaryH2Space.boundaryTraceL v⟫_ℝ := by
  simp [forwardRhsL, smul_eq_mul]

/-- Coercivity of the inner-product bilinear form on `V_α = α L²(∂Ω) ∩ H²(Ω)`. -/
theorem isCoercive_innerSL_weightedBoundaryH2
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)] :
    IsCoercive
      (innerSL ℝ :
        WeightedBoundaryH2Space Ω μb α →L[ℝ] WeightedBoundaryH2Space Ω μb α →L[ℝ] ℝ) :=
  ⟨1, zero_lt_one, fun v ↦ by rw [one_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq]⟩

/-- Unique solvability of the forward variational problem `\label{L1var}` in `V_α` (`Theorem 1`). -/
theorem existsUnique_forwardVariational (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) :
    ∃! u : WeightedBoundaryH2Space Ω μb α,
      IsForwardVariationalSolution Ω μb α f g u := by
  simpa only [isForwardVariationalSolution_iff_inner, ← forwardRhsL_apply, innerSL_apply_apply ℝ]
    using IsCoercive.existsUnique_forall_eq (isCoercive_innerSL_weightedBoundaryH2 Ω μb α)
      (forwardRhsL Ω μb α f g)

/-- Unique global minimizer of `forwardFunctional` in `V_α` (`\label{L1}`, `Theorem 1`). -/
theorem existsUnique_isMinOn_forwardFunctional (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) :
    ∃! u : WeightedBoundaryH2Space Ω μb α,
      IsMinOn (forwardFunctional Ω μb α f g) Set.univ u := by
  simpa only [isMinOn_forwardFunctional_iff_variational] using
    existsUnique_forwardVariational Ω μb α f g

/-- Unique variational solution / least-squares minimizer `u ∈ V_α` for data `(f, g)`. -/
@[expose]
def forwardSolution (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) : WeightedBoundaryH2Space Ω μb α :=
  IsCoercive.solutionOfFunctional (isCoercive_innerSL_weightedBoundaryH2 Ω μb α)
    (forwardRhsL Ω μb α f g)

theorem isForwardVariationalSolution_forwardSolution
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) :
    IsForwardVariationalSolution Ω μb α f g (forwardSolution Ω μb α f g) := by
  rw [isForwardVariationalSolution_iff_inner]
  intro v
  rw [← forwardRhsL_apply, ← innerSL_apply_apply ℝ]
  exact IsCoercive.apply_solutionOfFunctional_eq (isCoercive_innerSL_weightedBoundaryH2 Ω μb α)
    (forwardRhsL Ω μb α f g) v

theorem isMinOn_forwardSolution (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) :
    IsMinOn (forwardFunctional Ω μb α f g) Set.univ (forwardSolution Ω μb α f g) :=
  (isMinOn_forwardFunctional_iff_variational f g _).mpr
    (isForwardVariationalSolution_forwardSolution Ω μb α f g)

theorem eq_forwardSolution_of_variational {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {μb : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} [Fact (0 < α)]
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {g : Lp ℝ 2 μb} {u : WeightedBoundaryH2Space Ω μb α}
    (hu : IsForwardVariationalSolution Ω μb α f g u) :
    u = forwardSolution Ω μb α f g := by
  refine IsCoercive.eq_solutionOfFunctional
    (isCoercive_innerSL_weightedBoundaryH2 Ω μb α) fun v ↦ ?_
  rw [innerSL_apply_apply ℝ, forwardRhsL_apply]
  exact isForwardVariationalSolution_iff_inner.mp hu v

/-- A priori stability estimate `‖u‖_{V_α} ≤ ‖f‖_{L²(Ω)} + α ‖g‖_{L²(∂Ω)}` for the forward
solution. -/
theorem norm_forwardSolution_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (μb : Measure (EuclideanSpace ℝ (Fin d))) (α : ℝ) [hα : Fact (0 < α)]
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Lp ℝ 2 μb) :
    ‖forwardSolution Ω μb α f g‖ ≤ ‖f‖ + α * ‖g‖ := by
  have hα_pos : 0 < α := hα.out
  let u := forwardSolution Ω μb α f g
  have hvar := isForwardVariationalSolution_iff_inner.mp
    (isForwardVariationalSolution_forwardSolution Ω μb α f g) u
  have hsq : ‖u‖ ^ 2 = α ^ 2 * ‖WeightedBoundaryH2Space.boundaryTraceL u‖ ^ 2 +
      ‖WeightedBoundaryH2Space.weakLaplacianL u‖ ^ 2 := WeightedBoundaryH2Space.norm_sq_eq u
  have hlap_le : ‖WeightedBoundaryH2Space.weakLaplacianL u‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
      (by have := mul_nonneg (sq_nonneg α) (sq_nonneg ‖WeightedBoundaryH2Space.boundaryTraceL u‖)
          linarith)
  have htr_le : α * ‖WeightedBoundaryH2Space.boundaryTraceL u‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (mul_nonneg hα_pos.le (norm_nonneg _)) (norm_nonneg u)).mp
      (by have : (α * ‖WeightedBoundaryH2Space.boundaryTraceL u‖) ^ 2 =
              α ^ 2 * ‖WeightedBoundaryH2Space.boundaryTraceL u‖ ^ 2 := by ring
          have := sq_nonneg ‖WeightedBoundaryH2Space.weakLaplacianL u‖
          linarith)
  have hinner_bound : ‖u‖ ^ 2 ≤ (‖f‖ + α * ‖g‖) * ‖u‖ := by
    rw [← real_inner_self_eq_norm_sq, hvar]
    calc ⟪f, -WeightedBoundaryH2Space.weakLaplacianL u⟫_ℝ +
            α ^ 2 * ⟪g, WeightedBoundaryH2Space.boundaryTraceL u⟫_ℝ
        ≤ ‖f‖ * ‖-WeightedBoundaryH2Space.weakLaplacianL u‖ +
            α ^ 2 * (‖g‖ * ‖WeightedBoundaryH2Space.boundaryTraceL u‖) := by
          gcongr
          · exact real_inner_le_norm _ _
          · exact real_inner_le_norm _ _
      _ = ‖f‖ * ‖WeightedBoundaryH2Space.weakLaplacianL u‖ +
            (α * ‖g‖) * (α * ‖WeightedBoundaryH2Space.boundaryTraceL u‖) := by rw [norm_neg]; ring
      _ ≤ ‖f‖ * ‖u‖ + (α * ‖g‖) * ‖u‖ := by gcongr
      _ = (‖f‖ + α * ‖g‖) * ‖u‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · rw [← hu0]; positivity
  · nlinarith

/-! ### 3. Strong Fourth-Order Biharmonic Formulation and Green's Identity (`Theorem 1`) -/

section StrongCorrespondence

/-- Classical biharmonic operator `Δ² u = Δ (Δ u)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def biharmonic (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ (Δ u) x

theorem biharmonic_def (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    biharmonic u = Δ (Δ u) :=
  rfl

@[simp]
theorem biharmonic_apply (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    biharmonic u x = Δ (Δ u) x :=
  rfl

/-- Outward normal derivative `∂_n φ = ⟪∇ φ, n⟫` on the reduced boundary of `s`
(`main.tex`, line 114). -/
@[expose]
def normalDeriv (s : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradient φ y, outerNormal volume ⊤ s y⟫_ℝ

theorem normalDeriv_def (s : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    normalDeriv s φ = fun y ↦ ⟪gradient φ y, outerNormal volume ⊤ s y⟫_ℝ :=
  rfl

@[simp]
theorem normalDeriv_apply (s : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    normalDeriv s φ y = ⟪gradient φ y, outerNormal volume ⊤ s y⟫_ℝ :=
  rfl

/-- Outward normal derivative of a negated function: `∂_n (-φ) = -∂_n φ`. -/
theorem normalDeriv_neg (s : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    normalDeriv s (fun z ↦ -φ z) y = -normalDeriv s φ y := by
  change ⟪gradient (-φ) y, outerNormal volume ⊤ s y⟫_ℝ = -normalDeriv s φ y
  rw [TauCeti.gradient_neg, inner_neg_left, normalDeriv_apply]

/-- Linearity of the outward normal derivative under subtraction of differentiable functions. -/
theorem normalDeriv_sub (s : Set (EuclideanSpace ℝ (Fin d)))
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) :
    normalDeriv s (fun z ↦ φ z - ψ z) y = normalDeriv s φ y - normalDeriv s ψ y := by
  change ⟪gradient (φ - ψ) y, outerNormal volume ⊤ s y⟫_ℝ = normalDeriv s φ y - normalDeriv s ψ y
  rw [TauCeti.gradient_sub hφ hψ, inner_sub_left, normalDeriv_apply, normalDeriv_apply]

/-- Canonical perimeter boundary measure `|D χ_s|` pushed forward from `(⊤ : Opens ℝ^d)` to
`ℝ^d`. By De Giorgi's structure theorem this coincides with `ℋ^{d-1} ⌞ ∂* s` and satisfies the
Gauss–Green divergence formula against `outerNormal volume ⊤ s`. -/
@[expose]
def boundaryPerimeterMeasure (s : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (s.indicator 1))

theorem boundaryPerimeterMeasure_def (s : Set (EuclideanSpace ℝ (Fin d))) :
    boundaryPerimeterMeasure s =
      Measure.map ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
        (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (s.indicator 1)) :=
  rfl

/-- Almost every point with respect to `boundaryPerimeterMeasure s` lies in the reduced boundary
`reducedBoundary volume ⊤ s`. -/
theorem ae_mem_reducedBoundary_boundaryPerimeterMeasure
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ y ∂(boundaryPerimeterMeasure s), y ∈ reducedBoundary volume ⊤ s := by
  exact (ae_map_iff measurable_subtype_coe.aemeasurable
    TauCeti.measurableSet_reducedBoundary).mpr TauCeti.ae_mem_reducedBoundary

/-- The perimeter boundary measure of a bounded set of locally finite perimeter is finite. -/
theorem isFiniteMeasure_boundaryPerimeterMeasure
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s) :
    IsFiniteMeasure (boundaryPerimeterMeasure s) := by
  refine ⟨?_⟩
  obtain ⟨U, hKU, hUfin⟩ :=
    hs.exists_opens_totalVariationOn_ne_top hs_bdd.isCompact_closure (subset_univ _)
  have hcompl0 : boundaryPerimeterMeasure s (U : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 :=
    measure_mono_null
      (t := {y | ¬y ∈ reducedBoundary volume ⊤ s})
      (fun _ hy hm ↦ hy (hKU (TauCeti.reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤) hm).1))
      (ae_iff.mp (ae_mem_reducedBoundary_boundaryPerimeterMeasure s))
  rw [← measure_add_measure_compl U.isOpen.measurableSet, hcompl0, add_zero,
    boundaryPerimeterMeasure, Measure.map_apply measurable_subtype_coe U.isOpen.measurableSet,
    TauCeti.variationMeasure_preimage_coe hs.locallyIntegrableOn
      (fun _ hK hKΩ ↦ hs.exists_opens_totalVariationOn_ne_top hK hKΩ) le_top]
  exact lt_top_iff_ne_top.mpr hUfin

/-- Every open ball centered at a reduced-boundary point has strictly positive perimeter measure. -/
theorem boundaryPerimeterMeasure_ball_pos
    {s : Set (EuclideanSpace ℝ (Fin d))} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : y₀ ∈ reducedBoundary volume ⊤ s) {ε : ℝ} (hε : 0 < ε) :
    0 < boundaryPerimeterMeasure s (Metric.ball y₀ ε) := by
  have hne : boundaryPerimeterMeasure s (closedBall y₀ (ε / 2)) ≠ 0 := by
    rw [boundaryPerimeterMeasure,
      Measure.map_apply measurable_subtype_coe measurableSet_closedBall]
    exact TauCeti.variationMeasure_preimage_closedBall_ne_zero hy₀ (half_pos hε)
  exact (pos_iff_ne_zero.mpr hne).trans_le (measure_mono (closedBall_subset_ball (by linarith)))

private lemma aestronglyMeasurable_boundaryPerimeter_of_continuousOn
    {E' : Type*} [NormedAddCommGroup E'] [SecondCountableTopology E']
    {s : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → E'} (hφ : ContinuousOn φ (closure s)) :
    AEStronglyMeasurable φ (boundaryPerimeterMeasure s) := by
  have h1 : AEStronglyMeasurable φ
      ((boundaryPerimeterMeasure s).restrict (reducedBoundary volume ⊤ s)) :=
    (hφ.mono fun _ hy ↦
      (TauCeti.reducedBoundary_subset_frontier (μ := volume) (Ω := ⊤) hy).1).aestronglyMeasurable
      TauCeti.measurableSet_reducedBoundary
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_reducedBoundary_boundaryPerimeterMeasure s)] at h1

/-- Product of a continuous function and the outward normal derivative of a `C¹` function is
integrable with respect to `boundaryPerimeterMeasure s`. -/
theorem integrable_mul_normalDeriv_boundaryPerimeter
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    {a b : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : ContinuousOn a (closure s)) (hgb : ContinuousOn (gradient b) (closure s)) :
    Integrable (fun y ↦ a y * normalDeriv s b y) (boundaryPerimeterMeasure s) := by
  have : IsFiniteMeasure (boundaryPerimeterMeasure s) :=
    isFiniteMeasure_boundaryPerimeterMeasure hs hs_bdd
  obtain ⟨Ca, hCa⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn ha
  obtain ⟨Cb, hCb⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn hgb
  refine Integrable.of_bound
    ((aestronglyMeasurable_boundaryPerimeter_of_continuousOn ha).mul
      ((aestronglyMeasurable_boundaryPerimeter_of_continuousOn hgb).inner
        TauCeti.stronglyMeasurable_outerNormal.aestronglyMeasurable)) (Ca * Cb) ?_
  filter_upwards [ae_mem_reducedBoundary_boundaryPerimeterMeasure s] with y hy
  have hycl : y ∈ closure s := (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).1
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |normalDeriv s b y| ≤ Cb :=
    (abs_real_inner_le_norm _ _).trans <| by
      simpa only [mul_one] using mul_le_mul (hCb y hycl) (TauCeti.norm_outerNormal hy).le
        (norm_nonneg _) ((norm_nonneg _).trans (hCb y hycl))
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hCa y hycl) h1
    (abs_nonneg _) ((norm_nonneg _).trans (hCa y hycl))

private lemma contDiffAt_laplacian_two' {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 4 f x) :
    ContDiffAt ℝ 2 (Δ f) x := by
  rw [show Δ f = fun y ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ f) y) from
    funext (TauCeti.laplacian_eq_traceL f)]
  exact (TauCeti.traceL.contDiff.contDiffAt).comp x
    ((hf.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num))

/-- The Laplacian of a `C⁴` function on an open set `U` is `C²` on `U`. -/
theorem contDiffOn_laplacian_two' {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ 4 f U) (hU : IsOpen U) :
    ContDiffOn ℝ 2 (Δ f) U :=
  fun _ hx ↦ (contDiffAt_laplacian_two' (hf.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

/-- The gradient of a `C²` function on an open set `U` is `C¹` on `U`. -/
theorem contDiffOn_gradient_one' {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ 2 f U) (hU : IsOpen U) :
    ContDiffOn ℝ 1 (gradient f) U :=
  fun _ hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).gradient_right (m :=
    1) (by norm_num)).contDiffWithinAt

private lemma laplacian_neg_sub_at {u f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 4 u x) (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun z ↦ -Δ u z - f z) x = -biharmonic u x - Δ f x := by
  have hneg : ContDiffAt ℝ 2 (-Δ u) x := (contDiffAt_laplacian_two' hu).neg
  change Δ ((-Δ u) - f) x = -Δ (Δ u) x - Δ f x
  rw [hneg.laplacian_sub hf, InnerProductSpace.laplacian_neg, Pi.neg_apply]

private lemma trace_fderiv_gradient_eq_laplacian
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hv : ContDiffAt ℝ 2 v x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (gradient v) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = Δ v x := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  rw [LinearMap.trace_eq_sum_inner _ b, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  have hgrad_eq : gradient v =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ v := TauCeti.gradient_eq_toDual_symm_comp_fderiv v
  have hdf : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd : fderiv ℝ (gradient v) x =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ v) x) := by
    rw [hgrad_eq]
    exact (((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap).hasFDerivAt.comp x
        hdf.hasFDerivAt).fderiv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, hfd, ContinuousLinearMap.comp_apply]
  change ⟪b i, (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fderiv ℝ v) x (b i))⟫_ℝ = _
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

private lemma trace_fderiv_green_field
    {w v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffAt ℝ 2 w x) (hv : ContDiffAt ℝ 2 v x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fun y ↦ w y • gradient v y - v y • gradient w y) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      w x * Δ v x - v x * Δ w x := by
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by norm_num)
  have hvd : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hgwd : DifferentiableAt ℝ (gradient w) x :=
    (hw.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgvd : DifferentiableAt ℝ (gradient v) x :=
    (hv.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_fun_sub (hwd.fun_smul hgvd) (hvd.fun_smul hgwd), ContinuousLinearMap.toLinearMap_sub,
    map_sub, TauCeti.trace_fderiv_smul hwd hgvd, TauCeti.trace_fderiv_smul hvd hgwd,
    trace_fderiv_gradient_eq_laplacian hv, trace_fderiv_gradient_eq_laplacian hw]
  have h1 : fderiv ℝ w x (gradient v x) = ⟪gradient w x, gradient v x⟫_ℝ := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv w, Function.comp_apply,
      InnerProductSpace.toDual_symm_apply]
  have h2 : fderiv ℝ v x (gradient w x) = ⟪gradient v x, gradient w x⟫_ℝ := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv v, Function.comp_apply,
      InnerProductSpace.toDual_symm_apply]
  rw [h1, h2, real_inner_comm (gradient v x) (gradient w x)]
  ring

/-- **Green's second identity on bounded sets of locally finite perimeter**:
`∫_s (w Δv - v Δw) = ∫ (w ∂_n v - v ∂_n w) ∂(boundaryPerimeterMeasure s)`. -/
theorem green_second_identity_perimeter {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {w v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hv : ContDiffOn ℝ 2 v U) :
    (∫ x in s, w x * Δ v x) - (∫ x in s, v x * Δ w x) =
      (∫ y, w y * normalDeriv s v y ∂(boundaryPerimeterMeasure s)) -
        (∫ y, v y * normalDeriv s w y ∂(boundaryPerimeterMeasure s)) := by
  obtain ⟨η, hη_cd, _, hη_one, hη_cpt, hη_supp⟩ :=
    hs_bdd.isCompact_closure.exists_contDiff_cutoff hU hsub
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ w y • gradient v y - v y • gradient w y
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ η y • F y
  have hF_cd : ContDiffOn ℝ 1 F U :=
    ((hw.of_le (by norm_num)).smul (contDiffOn_gradient_one' hv hU)).sub
      ((hv.of_le (by norm_num)).smul (contDiffOn_gradient_one' hw hU))
  have hφ_cd : ContDiff ℝ 1 φ :=
    hF_cd.contDiff_smul_of_tsupport_subset hU
      (hη_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn hη_supp
  have hGG := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hs.locallyIntegrableOn (fun _ hK hKΩ ↦ hs.exists_opens_totalVariationOn_ne_top hK hKΩ)
    hφ_cd hη_cpt.smul_right (subset_univ _)
  have hsm : NullMeasurableSet s volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hs.nullMeasurableSet_restrict
  have hLHS :
      (∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
          s.indicator 1 x) =
        ∫ x in s, (w x * Δ v x - v x * Δ w x) := by
    have hmul : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
          s.indicator 1 x) =
        s.indicator (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [hmul, integral_indicator₀ hsm]
    refine setIntegral_congr_fun₀ hsm fun x hx ↦ ?_
    have hxcl : x ∈ closure s := subset_closure hx
    have hφ_eq : φ =ᶠ[𝓝 x] F := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hη_one hxcl)] with y hy
      have hηy : η y = 1 := hy
      simp [φ, hηy]
    rw [hφ_eq.fderiv_eq]
    exact trace_fderiv_green_field (hw.contDiffAt (hU.mem_nhds (hsub hxcl)))
      (hv.contDiffAt (hU.mem_nhds (hsub hxcl)))
  have hIntB1 := integrable_mul_normalDeriv_boundaryPerimeter hs hs_bdd
    (hw.continuousOn.mono hsub) ((contDiffOn_gradient_one' hv hU).continuousOn.mono hsub)
  have hIntB2 := integrable_mul_normalDeriv_boundaryPerimeter hs hs_bdd
    (hv.continuousOn.mono hsub) ((contDiffOn_gradient_one' hw hU).continuousOn.mono hsub)
  have hRHS :
      (∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))),
          ⟪φ y, outerNormal volume ⊤ s y⟫_ℝ
          ∂(TauCeti.variationMeasure volume ⊤ (s.indicator 1))) =
        ∫ y, (w y * normalDeriv s v y - v y * normalDeriv s w y)
          ∂(boundaryPerimeterMeasure s) := by
    have hIntSub : AEStronglyMeasurable
        (fun y ↦ w y * normalDeriv s v y - v y * normalDeriv s w y)
        (boundaryPerimeterMeasure s) := (hIntB1.sub hIntB2).aestronglyMeasurable
    rw [boundaryPerimeterMeasure,
      integral_map measurable_subtype_coe.aemeasurable hIntSub]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
    have hη1 : η y = 1 :=
      interior_subset (hη_one (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).1)
    simp only [φ, F, hη1, one_smul, inner_sub_left, real_inner_smul_left, normalDeriv_apply]
  have hint_wΔv : IntegrableOn (fun x ↦ w x * Δ v x) s volume :=
    ((hw.continuousOn.mono hsub).mul ((hv.continuousOn_laplacian hU).mono hsub)
      |>.integrableOn_compact hs_bdd.isCompact_closure).mono_set subset_closure
  have hint_vΔw : IntegrableOn (fun x ↦ v x * Δ w x) s volume :=
    ((hv.continuousOn.mono hsub).mul ((hw.continuousOn_laplacian hU).mono hsub)
      |>.integrableOn_compact hs_bdd.isCompact_closure).mono_set subset_closure
  rw [← integral_sub hint_wΔv hint_vΔw, ← hLHS, hGG, hRHS, integral_sub hIntB1 hIntB2]

/-- Strong biharmonic boundary value problem corresponding to the forward least-squares
problem (`\label{L1strong1Alt}`–`\label{L1strong3Alt}`, `main.tex`, lines 135–142):
1. `Δ² u = -Δ f` in `Ω`,
2. `α² u - ∂_n Δ u = α² g + ∂_n f` on `∂* Ω`,
3. `-Δ u = f` on `∂* Ω`. -/
@[expose]
def IsForwardStrongSolution (Ω : Opens (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), biharmonic u x = -Δ f x) ∧
    (∀ y ∈ reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      α ^ 2 * u y - normalDeriv Ω (Δ u) y = α ^ 2 * g y + normalDeriv Ω f y) ∧
    (∀ y ∈ reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      -Δ u y = f y)

/-- **Green's lemma decomposition for the forward functional** (`main.tex`, lines 151–159):
for `u ∈ C⁴(U)` and `f, v ∈ C²(U)` on an open neighborhood `U ⊇ closure s` of a bounded set `s`
of locally finite perimeter,
`(-Δ u - f, -Δ v)_s + α² (u - g, v)_{∂*s} = -(-Δ² u - Δ f, v)_s - (-Δ u - f, ∂_n v)_{∂*s} +
(∂_n (-Δ u - f) + α² (u - g), v)_{∂*s}`. -/
theorem forward_green_identity {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U) (α : ℝ)
    {u f g v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U) (hv : ContDiffOn ℝ 2 v U)
    (hg : Integrable g (boundaryPerimeterMeasure s)) :
    (∫ x in s, (-Δ u x - f x) * (-Δ v x)) +
        α ^ 2 * (∫ y, (u y - g y) * v y ∂(boundaryPerimeterMeasure s)) =
      -(∫ x in s, (-biharmonic u x - Δ f x) * v x) -
        (∫ y, (-Δ u y - f y) * normalDeriv s v y ∂(boundaryPerimeterMeasure s)) +
        (∫ y, (normalDeriv s (fun z ↦ -Δ u z - f z) y + α ^ 2 * (u y - g y)) *
            v y ∂(boundaryPerimeterMeasure s)) := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -Δ u z - f z
  have hw : ContDiffOn ℝ 2 w U := (contDiffOn_laplacian_two' hu hU).neg.sub hf
  have hG2 := green_second_identity_perimeter hs hs_bdd hU hsub hw hv
  have hsm : NullMeasurableSet s volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hs.nullMeasurableSet_restrict
  have hint1 : (∫ x in s, (-Δ u x - f x) * (-Δ v x)) = -(∫ x in s, w x * Δ v x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun₀ hsm fun _ _ ↦ by dsimp only [w]; ring
  have hint2 : (∫ x in s, v x * Δ w x) =
      ∫ x in s, (-biharmonic u x - Δ f x) * v x := by
    refine setIntegral_congr_fun₀ hsm fun x hx ↦ ?_
    have hxU : x ∈ U := hsub (subset_closure hx)
    rw [laplacian_neg_sub_at (hu.contDiffAt (hU.mem_nhds hxU)) (hf.contDiffAt (hU.mem_nhds hxU)),
      mul_comm]
  have hbdy_comm :
      (∫ y, v y * normalDeriv s w y ∂(boundaryPerimeterMeasure s)) =
        ∫ y, normalDeriv s w y * v y ∂(boundaryPerimeterMeasure s) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hv_cont : ContinuousOn v (closure s) := hv.continuousOn.mono hsub
  have hu_cont : ContinuousOn u (closure s) :=
    (hu.of_le (m := 2) (by norm_num)).continuousOn.mono hsub
  have : IsFiniteMeasure (boundaryPerimeterMeasure s) :=
    isFiniteMeasure_boundaryPerimeterMeasure hs hs_bdd
  have hint_nw_v : Integrable (fun y ↦ normalDeriv s w y * v y) (boundaryPerimeterMeasure s) :=
    (integrable_mul_normalDeriv_boundaryPerimeter hs hs_bdd hv_cont
      ((contDiffOn_gradient_one' hw hU).continuousOn.mono hsub)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint_ug_v : Integrable (fun y ↦ (u y - g y) * v y) (boundaryPerimeterMeasure s) := by
    obtain ⟨Cu, hCu⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn hu_cont
    obtain ⟨Cv, hCv⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn hv_cont
    have hu_int : Integrable u (boundaryPerimeterMeasure s) :=
      Integrable.of_bound (aestronglyMeasurable_boundaryPerimeter_of_continuousOn hu_cont) Cu <|
        (ae_mem_reducedBoundary_boundaryPerimeterMeasure s).mono fun y hy ↦
          hCu y (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).1
    have hv_ae : ∀ᵐ y ∂(boundaryPerimeterMeasure s), ‖v y‖ ≤ Cv :=
      (ae_mem_reducedBoundary_boundaryPerimeterMeasure s).mono fun y hy ↦
        hCv y (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).1
    exact ((hu_int.sub hg).bdd_mul
      (aestronglyMeasurable_boundaryPerimeter_of_continuousOn hv_cont) hv_ae).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hbdy_add :
      (∫ y, (normalDeriv s w y + α ^ 2 * (u y - g y)) * v y ∂(boundaryPerimeterMeasure s)) =
        (∫ y, normalDeriv s w y * v y ∂(boundaryPerimeterMeasure s)) +
          α ^ 2 * (∫ y, (u y - g y) * v y ∂(boundaryPerimeterMeasure s)) := by
    have hfun : (fun y ↦ (normalDeriv s w y + α ^ 2 * (u y - g y)) * v y) =
        fun y ↦ normalDeriv s w y * v y + α ^ 2 * ((u y - g y) * v y) := funext fun _ ↦ by ring
    rw [hfun, integral_add hint_nw_v (hint_ug_v.const_mul (α ^ 2)), integral_const_mul]
  have hG2' : (∫ x in s, w x * Δ v x) - (∫ x in s, (-biharmonic u x - Δ f x) * v x) =
      (∫ y, w y * normalDeriv s v y ∂(boundaryPerimeterMeasure s)) -
        (∫ y, normalDeriv s w y * v y ∂(boundaryPerimeterMeasure s)) := by
    rw [← hint2, ← hbdy_comm]; exact hG2
  dsimp only [w] at hbdy_add hG2'
  linarith

/-- Helper: a continuous function on `closure s` belongs to `L²` with respect to
`boundaryPerimeterMeasure s`. -/
theorem memLp_boundaryPerimeter_of_continuousOn
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContinuousOn φ (closure s)) :
    MemLp φ 2 (boundaryPerimeterMeasure s) := by
  have : IsFiniteMeasure (boundaryPerimeterMeasure s) :=
    isFiniteMeasure_boundaryPerimeterMeasure hs hs_bdd
  obtain ⟨C, hC⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn hφ
  exact MemLp.of_bound (aestronglyMeasurable_boundaryPerimeter_of_continuousOn hφ) C <|
    (ae_mem_reducedBoundary_boundaryPerimeterMeasure s).mono fun y hy ↦
      hC y (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).1

/-- Helper: the Laplacian of a `C²` function on `U ⊇ closure s` belongs to `L²(s)`. -/
theorem memLp_laplacian_of_contDiffOn
    {s U : Set (EuclideanSpace ℝ (Fin d))} (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) :
    MemLp (Δ φ) 2 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_bdd.measure_lt_top⟩
  have hΔ_cont : ContinuousOn (Δ φ) (closure s) := (hφ.continuousOn_laplacian hU).mono hsub
  obtain ⟨C, hC⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn hΔ_cont
  refine MemLp.of_bound
    ((hΔ_cont.aestronglyMeasurable isClosed_closure.measurableSet).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)) C ?_
  rw [(Measure.restrict_restrict_of_subset subset_closure).symm]
  exact ae_restrict_of_ae <|
    (ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx ↦ hC x hx

private lemma lp_inner_eq_integral_mul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {φ ψ : E → ℝ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma lp_neg_toLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {φ : E → ℝ} (hφ : MemLp φ 2 μ) :
    -hφ.toLp φ = hφ.neg.toLp (fun x ↦ -φ x) := by
  ext1
  filter_upwards [hφ.neg.coeFn_toLp, Lp.coeFn_neg (hφ.toLp φ), hφ.coeFn_toLp] with x hx1 hx2 hx3
  dsimp only [Pi.neg_apply] at hx1 hx2; rw [hx2, hx3]; exact hx1.symm

private lemma lp_neg_sub_toLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {φ ψ : E → ℝ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    -hφ.toLp φ - hψ.toLp ψ = (hφ.neg.sub hψ).toLp (fun x ↦ -φ x - ψ x) := by
  ext1
  filter_upwards [(hφ.neg.sub hψ).coeFn_toLp, Lp.coeFn_sub (-hφ.toLp φ) (hψ.toLp ψ),
    Lp.coeFn_neg (hφ.toLp φ), hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx1 hx2 hx3 hx4 hx5
  dsimp only [Pi.sub_apply, Pi.neg_apply] at hx1 hx2 hx3; rw [hx2, hx3, hx4, hx5]; exact hx1.symm

private lemma lp_sub_toLp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {φ ψ : E → ℝ} (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    hφ.toLp φ - hψ.toLp ψ = (hφ.sub hψ).toLp (fun x ↦ φ x - ψ x) := by
  ext1
  filter_upwards [(hφ.sub hψ).coeFn_toLp, Lp.coeFn_sub (hφ.toLp φ) (hψ.toLp ψ),
    hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx1 hx2 hx3 hx4
  dsimp only [Pi.sub_apply] at hx1 hx2; rw [hx2, hx3, hx4]; exact hx1.symm

/-- **Strong-to-variational direction of Theorem 1**: every sufficiently smooth solution `u` of
the strong biharmonic problem `\label{L1strong1Alt}`–`\label{L1strong3Alt}` solves the
variational equation `\label{L1var}` in `V_α = α L²(∂Ω) ∩ H²(Ω)`. -/
theorem isForwardVariational_of_strong
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hstrong : IsForwardStrongSolution Ω α f g u) :
    IsForwardVariationalSolution Ω (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu) := by
  let μb := boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μb := isFiniteMeasure_boundaryPerimeterMeasure hs hs_bdd
  let u₀ : WeightedBoundaryH2Space Ω μb α :=
    WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu
  let Φ : StrongDual ℝ (WeightedBoundaryH2Space Ω μb α : Type _) :=
    (InnerProductSpace.toDual ℝ _ (-WeightedBoundaryH2Space.weakLaplacianL u₀ - hbf.toLp f)).comp
        (-WeightedBoundaryH2Space.weakLaplacianL) +
      (α ^ 2) •
        ((InnerProductSpace.toDual ℝ _
          (WeightedBoundaryH2Space.boundaryTraceL u₀ - hbg.toLp g)).comp
          WeightedBoundaryH2Space.boundaryTraceL)
  suffices hΦ : ∀ v : WeightedBoundaryH2Space Ω μb α, Φ v = 0 by
    intro v
    have hv := hΦ v
    simp only [Φ, add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul] at hv
    rw [sub_eq_add_neg, inner_add_left, inner_neg_left, inner_neg_right, inner_neg_left,
      inner_sub_left] at hv
    linarith
  have hΦ_graph : ∀ v (hv : v ∈ smoothTraceLaplacianGraph Ω μb α),
      Φ ⟨v, Submodule.le_topologicalClosure _ hv⟩ = 0 := by
    rintro _ ⟨φ, hφ_cd, hφ_b, hφ_l, rfl⟩
    let v₀ : WeightedBoundaryH2Space Ω μb α :=
      WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) φ hφ_cd hφ_b hφ_l
    change Φ v₀ = 0
    simp only [Φ, add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, u₀, v₀,
      WeightedBoundaryH2Space.weakLaplacianL_ofContDiff,
      WeightedBoundaryH2Space.boundaryTraceL_ofContDiff]
    rw [lp_neg_sub_toLp hlu hbf, lp_neg_toLp hφ_l, lp_inner_eq_integral_mul,
      lp_sub_toLp hbu hbg, lp_inner_eq_integral_mul,
      forward_green_identity hs hs_bdd hU hsub α hu hf hφ_cd.contDiffOn
        (hbg.integrable one_le_two)]
    have hi1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (-biharmonic u x - Δ f x) * φ x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hstrong.1 x hx]; ring
    have hi2 : (∫ y, (-Δ u y - f y) *
        normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) φ y ∂μb) = 0 :=
      integral_eq_zero_of_ae <|
        (ae_mem_reducedBoundary_boundaryPerimeterMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).mono fun y hy ↦ by
            dsimp only [Pi.zero_apply]; rw [hstrong.2.2 y hy, sub_self, zero_mul]
    have hi3 : (∫ y, (normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ -Δ u z - f z) y + α ^ 2 * (u y - g y)) * φ y ∂μb) = 0 :=
      integral_eq_zero_of_ae <|
        (ae_mem_reducedBoundary_boundaryPerimeterMeasure
          (Ω : Set (EuclideanSpace ℝ (Fin d)))).mono fun y hy ↦ by
            dsimp only [Pi.zero_apply]
            have hyU : y ∈ U := hsub (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).1
            have hneg_diff : DifferentiableAt ℝ (fun z ↦ -Δ u z) y :=
              (((contDiffOn_laplacian_two' hu hU).contDiffAt (hU.mem_nhds hyU)).differentiableAt
                (by norm_num)).neg
            have hf_diff : DifferentiableAt ℝ f y :=
              (hf.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)
            rw [normalDeriv_sub (Ω : Set (EuclideanSpace ℝ (Fin d))) hneg_diff hf_diff,
              normalDeriv_neg]
            have h2' := hstrong.2.1 y hy
            have : (-normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) (Δ u) y -
                normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) f y +
                α ^ 2 * (u y - g y)) = 0 := by linarith
            rw [this, zero_mul]
    rw [hi1, hi2, hi3]; ring
  intro v
  have hcl : (fun w : WeightedBoundaryH2Space Ω μb α ↦ Φ w) = fun _ ↦ 0 := by
    refine Continuous.ext_on
      (s := { w : WeightedBoundaryH2Space Ω μb α |
        (w : WeightedTraceLaplacianProd Ω μb α) ∈ smoothTraceLaplacianGraph Ω μb α })
      ?_ Φ.continuous continuous_const fun w hw ↦ hΦ_graph _ hw
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro w
    have hw_mem : (w : WeightedTraceLaplacianProd Ω μb α) ∈
        closure (smoothTraceLaplacianGraph Ω μb α : Set _) := w.2
    rw [mem_closure_iff_nhds] at hw_mem ⊢
    intro N hN
    rw [mem_nhds_induced Subtype.val] at hN
    obtain ⟨M, hM_nhds, hMN⟩ := hN
    obtain ⟨p, hpM, hpG⟩ := hw_mem M hM_nhds
    exact ⟨⟨p, Submodule.le_topologicalClosure _ hpG⟩, hMN hpM, hpG⟩
  exact congrFun hcl v

/-- Smooth strong solutions of `\label{L1strong1Alt}`–`\label{L1strong3Alt}` also uniquely
minimize `forwardFunctional` over `V_α`. -/
theorem isMinOn_of_strong
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hstrong : IsForwardStrongSolution Ω α f g u) :
    IsMinOn (forwardFunctional Ω
      (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)) Set.univ
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu) :=
  (isMinOn_forwardFunctional_iff_variational (hbf.toLp f) (hbg.toLp g) _).mpr
    (isForwardVariational_of_strong hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hstrong)

/-- Testing a smooth variational solution against any global `C²` function `v` vanishes in the
Green's-identity decomposition. -/
theorem variational_green_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hvar : IsForwardVariationalSolution Ω
      (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu))
    (hv_cd : ContDiff ℝ 2 v) :
    -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-biharmonic u x - Δ f x) * v x) -
      (∫ y, (-Δ u y - f y) * normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) v y
        ∂(boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) +
      (∫ y, (normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) (fun z ↦ -Δ u z - f z) y +
          α ^ 2 * (u y - g y)) * v y
        ∂(boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) = 0 := by
  let μb := boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μb := isFiniteMeasure_boundaryPerimeterMeasure hs hs_bdd
  have hv_b : MemLp v 2 μb :=
    memLp_boundaryPerimeter_of_continuousOn hs hs_bdd hv_cd.continuous.continuousOn
  have hv_l : MemLp (Δ v) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_laplacian_of_contDiffOn hs_bdd hU hsub hv_cd.contDiffOn
  have hv := hvar (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) v hv_cd hv_b hv_l)
  simp only [WeightedBoundaryH2Space.weakLaplacianL_ofContDiff,
    WeightedBoundaryH2Space.boundaryTraceL_ofContDiff] at hv
  rw [lp_neg_toLp hv_l, lp_inner_eq_integral_mul, lp_inner_eq_integral_mul,
    lp_inner_eq_integral_mul, lp_inner_eq_integral_mul] at hv
  have hiL1 : Integrable (fun x ↦ Δ u x * Δ v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hlu.integrable_mul hv_l
  have hiL2 : Integrable (fun x ↦ f x * (-Δ v x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hbf.integrable_mul hv_l.neg
  have hL_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-Δ u x - f x) * (-Δ v x)) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), Δ u x * Δ v x) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * (-Δ v x)) := by
    rw [← integral_sub hiL1 hiL2]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by ring
  have hiB1 : Integrable (fun y ↦ u y * v y) μb := hbu.integrable_mul hv_b
  have hiB2 : Integrable (fun y ↦ g y * v y) μb := hbg.integrable_mul hv_b
  have hB_eq :
      (∫ y, (u y - g y) * v y ∂μb) =
        (∫ y, u y * v y ∂μb) - (∫ y, g y * v y ∂μb) := by
    rw [← integral_sub hiB1 hiB2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hsum0 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-Δ u x - f x) * (-Δ v x)) +
        α ^ 2 * (∫ y, (u y - g y) * v y ∂μb) = 0 := by
    rw [hL_eq, hB_eq]; linarith
  rwa [forward_green_identity hs hs_bdd hU hsub α hu hf hv_cd.contDiffOn
    (hbg.integrable one_le_two)] at hsum0

/-- Testing a smooth variational solution against a compactly supported test function
`φ ∈ 𝓓(Ω, ℝ)` extended by zero yields `∫_Ω (-Δ² u - Δ f) φ = 0`. -/
theorem integral_biharmonic_sub_laplacian_mul_testFunction_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hvar : IsForwardVariationalSolution Ω
      (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu))
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (-biharmonic u x - Δ f x) * φ x = 0 := by
  have hsum0 := variational_green_eq_zero hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hvar
    (φ.contDiff.of_le (by simp))
  have hφ_zero_bdy :
      ∀ y ∈ reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 y] 0 := by
    intro y hy
    have hnot : y ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      have h := (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).2
      rwa [Ω.isOpen.interior_eq] at h
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
      (fun hmem ↦ hnot (φ.tsupport_subset hmem))] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  have hb1 :
      (∫ y, (-Δ u y - f y) *
          normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : _ → ℝ) y
        ∂(boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) = 0 :=
    integral_eq_zero_of_ae <|
      (ae_mem_reducedBoundary_boundaryPerimeterMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin d)))).mono fun y hy ↦ by
          dsimp only [Pi.zero_apply]
          have hgrad0 : gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := by
            rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply,
              (hφ_zero_bdy y hy).fderiv_eq]; simp
          simp [normalDeriv_apply, hgrad0]
  have hb2 :
      (∫ y, (normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) (fun z ↦ -Δ u z - f z) y +
            α ^ 2 * (u y - g y)) * φ y
        ∂(boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) = 0 :=
    integral_eq_zero_of_ae <|
      (ae_mem_reducedBoundary_boundaryPerimeterMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin d)))).mono fun y hy ↦ by
          dsimp only [Pi.zero_apply]; simp [(hφ_zero_bdy y hy).self_of_nhds]
  rw [hb1, hb2] at hsum0; linarith

/-- **Variational-to-strong interior converse (Theorem 1)**: if a `C⁴` function `u` solves the
variational equation `\label{L1var}` in `V_α`, then `Δ² u = -Δ f` pointwise everywhere in `Ω`. -/
theorem isForwardStrong_biharmonic_of_variational
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hvar : IsForwardVariationalSolution Ω
      (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu)) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), biharmonic u x = -Δ f x := by
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -biharmonic u x - Δ f x
  have hr_cont : ContinuousOn r U :=
    ((contDiffOn_laplacian_two' hu hU).continuousOn_laplacian hU).neg.sub
      (hf.continuousOn_laplacian hU)
  intro x₀ hx₀
  by_contra hne
  let c : ℝ := r x₀
  have hc_ne : c ≠ 0 := fun h0 ↦ hne (by dsimp only [c, r] at h0; linarith)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c * r x
  have hq_cont : ContinuousOn q U := continuousOn_const.mul hr_cont
  have hq_pos : 0 < q x₀ := mul_self_pos.mpr hc_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem
      ((hq_cont.continuousAt (hU.mem_nhds (hsub (subset_closure hx₀)))).preimage_mem_nhds
        (Ioi_mem_nhds hq_pos))
      (Ω.isOpen.mem_nhds hx₀)
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_cpt, hψ_supp⟩ :=
    (isCompact_closedBall x₀ (δ / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (ε₁ := δ / 2) (ε₂ := δ) (by linarith))
  let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ_cd, hψ_cpt, hψ_supp.trans fun _ hy ↦ (hball hy).2⟩
  have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), q x * φ x = 0 := by
    have h1 := integral_biharmonic_sub_laplacian_mul_testFunction_eq_zero
      hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hvar φ
    rw [show (fun x ↦ q x * φ x) = fun x ↦ c * (r x * φ x) from funext fun _ ↦ by
      dsimp only [q, r]; ring, integral_const_mul, h1, mul_zero]
  have hnn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x * φ x := by
    intro x _
    by_cases hxB : x ∈ ball x₀ δ
    · exact mul_nonneg (hball hxB).1.le (hψ_rng (mem_range_self x)).1
    · change 0 ≤ q x * ψ x
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hxB (hψ_supp hm)), mul_zero]
  have hae0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), q x * φ x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr (Eventually.of_forall hnn))
      (((hq_cont.mono hsub).mul φ.continuous.continuousOn).integrableOn_compact
        hs_bdd.isCompact_closure |>.mono_set subset_closure)).mp hint0
  have hprod_cont : ContinuousOn (fun x ↦ q x * φ x) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (hq_cont.mono (subset_closure.trans hsub)).mul φ.continuous.continuousOn
  have hx₀_pos : 0 < q x₀ * φ x₀ := by
    have hψx₀ : φ x₀ = 1 := interior_subset (hψ_one (mem_closedBall_self (by positivity)))
    rw [hψx₀, mul_one]; exact hq_pos
  obtain ⟨ε, hε, hball2⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem
      ((hprod_cont.continuousAt (Ω.isOpen.mem_nhds hx₀)).preimage_mem_nhds
        (Ioi_mem_nhds hx₀_pos))
      (Ω.isOpen.mem_nhds hx₀)
  have hnull' : volume ({x | q x * φ x ≠ 0} ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    have hle : volume ({x | q x * φ x ≠ 0} ∩ (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) {x | q x * φ x ≠ 0} := by
      rw [Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact le_antisymm (hle.trans (ae_iff.mp hae0).le) bot_le
  exact (measure_ball_pos volume x₀ hε).ne'
    (measure_mono_null
      (show ball x₀ ε ⊆ {x | q x * φ x ≠ 0} ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))) from
        fun _ hy ↦ ⟨(hball2 hy).1.ne', (hball2 hy).2⟩) hnull')

end StrongCorrespondence

end VariationalForward

end Papers.arxiv_2312_03496

end
