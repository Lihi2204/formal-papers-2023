module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Weak Operator Setup for Preconditioned Second-Order Differential Operators

This module formalizes the functional-analytic setting of Section 2.1 of
Ivana Pultarova, *Generalized spectrum of second order differential operators: 3D problems*
(`arXiv:2306.10604`).

Given a bounded open domain `Ω ⊆ ℝ³` (`EuclideanSpace ℝ (Fin 3)`) and a measurable, essentially
bounded diagonal conductivity `K(x) = diag(κ 0 x, κ 1 x, κ 2 x)`, we define:
* `H01 Ω`, a structure wrapper around `TauCeti.W1p0 MeasureTheory.volume Ω 2` representing the
  homogeneous Sobolev space `H₀¹(Ω)` with its canonical `H¹` Hilbert-space structure;
* `laplacianOp Ω : H01 Ω →L[ℝ] H01 Ω →L[ℝ] ℝ`, the weak Dirichlet Laplacian
  `⟨ℒ u, v⟩ = ∫_Ω ∇v · ∇u`;
* `invLaplacianOp Ω hΩ : (H01 Ω →L[ℝ] ℝ) →L[ℝ] H01 Ω`, its continuous linear inverse via
  Lax–Milgram on the bounded domain `Ω`;
* `weightedOp Ω hκ : H01 Ω →L[ℝ] H01 Ω →L[ℝ] ℝ`, the weak operator
  `⟨𝒜 u, v⟩ = ∫_Ω ∇v · K ∇u`;
* `preconditionedOp Ω hΩ hκ : H01 Ω →L[ℝ] H01 Ω` (`ℒ⁻¹ 𝒜`) and its Hilbert-space
  complexification `preconditionedOpC Ω hΩ hκ`, whose complex spectrum `spectrum ℂ (...)`
  captures `sp(ℒ⁻¹ 𝒜) ⊆ ℂ`.

## Main declarations

* `Papers.«arxiv-2306.10604».H01`: the Sobolev space `H₀¹(Ω)` on
  `Ω : Opens (EuclideanSpace ℝ (Fin 3))`.
* `Papers.«arxiv-2306.10604».IsEssBoundedDiagCoeff`: essential boundedness of `κ : Fin 3 → _ → ℝ`
  on `Ω`.
* `Papers.«arxiv-2306.10604».laplacianOp`, `Papers.«arxiv-2306.10604».invLaplacianOp`,
  `Papers.«arxiv-2306.10604».weightedOp`, `Papers.«arxiv-2306.10604».preconditionedOp`,
  `Papers.«arxiv-2306.10604».preconditionedOpC`: the weak operators and preconditioned operator.
* `Papers.«arxiv-2306.10604».mem_spectrum_preconditionedOpC_of_approx_eigenseq`: approximate
  eigenvalue criterion for membership in `spectrum ℂ (preconditionedOpC Ω hΩ hκ)`.
* `Papers.«arxiv-2306.10604».ofLipschitzCompactSupport`: embedding compactly supported Lipschitz
  functions into `H01 Ω`.

## Source correspondence

* `main.tex` lines 149–193 (`\subsection{Notation}`, `\label{p1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)

/-- The homogeneous Sobolev space `H₀¹(Ω)` on an open set `Ω ⊆ ℝ³`, wrapping
`TauCeti.W1p0 MeasureTheory.volume Ω 2`. -/
@[ext]
structure H01 (Ω : Opens Euclid3) where
  /-- Underlying element of `TauCeti.W1p0 volume Ω 2`. -/
  toW1p0 : TauCeti.W1p0 volume Ω 2

/-- Underlying `W^{1,2}(Ω)` element of `u : H01 Ω`. -/
def H01.toW1p {Ω : Opens Euclid3} (u : H01 Ω) : TauCeti.W1p volume Ω 2 :=
  u.toW1p0.1

theorem H01.toW1p_mem {Ω : Opens Euclid3} (u : H01 Ω) :
    u.toW1p ∈ TauCeti.w1p0Submodule volume Ω 2 :=
  u.toW1p0.2

instance (Ω : Opens Euclid3) : AddCommGroup (H01 Ω) where
  add u v := ⟨u.toW1p0 + v.toW1p0⟩
  add_assoc u v w := H01.ext (add_assoc u.toW1p0 v.toW1p0 w.toW1p0)
  zero := ⟨0⟩
  zero_add u := H01.ext (zero_add u.toW1p0)
  add_zero u := H01.ext (add_zero u.toW1p0)
  nsmul n u := ⟨n • u.toW1p0⟩
  nsmul_zero u := H01.ext (zero_nsmul u.toW1p0)
  nsmul_succ n u := H01.ext (succ_nsmul u.toW1p0 n)
  neg u := ⟨-u.toW1p0⟩
  sub u v := ⟨u.toW1p0 - v.toW1p0⟩
  sub_eq_add_neg u v := H01.ext (sub_eq_add_neg u.toW1p0 v.toW1p0)
  zsmul n u := ⟨n • u.toW1p0⟩
  zsmul_zero' u := H01.ext (zero_zsmul u.toW1p0)
  zsmul_succ' n u := H01.ext (SubNegMonoid.zsmul_succ' n u.toW1p0)
  zsmul_neg' n u := H01.ext (SubNegMonoid.zsmul_neg' n u.toW1p0)
  neg_add_cancel u := H01.ext (neg_add_cancel u.toW1p0)
  add_comm u v := H01.ext (add_comm u.toW1p0 v.toW1p0)

instance (Ω : Opens Euclid3) : Module ℝ (H01 Ω) where
  smul c u := ⟨c • u.toW1p0⟩
  one_smul u := H01.ext (one_smul ℝ u.toW1p0)
  mul_smul c d u := H01.ext (mul_smul c d u.toW1p0)
  smul_zero c := H01.ext (smul_zero c)
  smul_add c u v := H01.ext (smul_add c u.toW1p0 v.toW1p0)
  add_smul c d u := H01.ext (add_smul c d u.toW1p0)
  zero_smul u := H01.ext (zero_smul ℝ u.toW1p0)

/-- Inner product space core on `H01 Ω` inherited from `TauCeti.W1p0 volume Ω 2`. -/
@[instance_reducible]
def h01Core (Ω : Opens Euclid3) : InnerProductSpace.Core ℝ (H01 Ω) where
  inner u v := ⟪u.toW1p0, v.toW1p0⟫_ℝ
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact real_inner_comm u.toW1p0 v.toW1p0
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact real_inner_self_nonneg
  add_left u v w := inner_add_left u.toW1p0 v.toW1p0 w.toW1p0
  smul_left u v r := by
    simp only [RCLike.conj_to_real]
    exact inner_smul_left u.toW1p0 v.toW1p0 r
  definite u h := H01.ext (inner_self_eq_zero.mp h)

instance (Ω : Opens Euclid3) : NormedAddCommGroup (H01 Ω) :=
  (h01Core Ω).toNormedAddCommGroup

instance (Ω : Opens Euclid3) : InnerProductSpace ℝ (H01 Ω) :=
  InnerProductSpace.ofCore (h01Core Ω).toCore

/-- Linear isometric equivalence between `H01 Ω` and `TauCeti.W1p0 volume Ω 2`. -/
def H01.equivW1p0 (Ω : Opens Euclid3) : H01 Ω ≃ₗᵢ[ℝ] TauCeti.W1p0 volume Ω 2 where
  toFun := H01.toW1p0
  invFun := H01.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    change ‖u.toW1p0‖ = ‖u‖
    have hinner : ⟪u, u⟫_ℝ = ⟪u.toW1p0, u.toW1p0⟫_ℝ := rfl
    have hsq : ‖u.toW1p0‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
    nlinarith [norm_nonneg u.toW1p0, norm_nonneg u]

instance (Ω : Opens Euclid3) : CompleteSpace (H01 Ω) where
  complete {f} hf := by
    have : f.NeBot := hf.1
    obtain ⟨y, hy⟩ := cauchy_iff_exists_le_nhds.mp
      (hf.map (H01.equivW1p0 Ω).isometry.uniformContinuous)
    refine ⟨(H01.equivW1p0 Ω).symm y, ?_⟩
    have hcont : Filter.Tendsto (H01.equivW1p0 Ω).symm (nhds y)
        (nhds ((H01.equivW1p0 Ω).symm y)) :=
      (H01.equivW1p0 Ω).symm.continuous.continuousAt
    have hcomp : Filter.Tendsto (fun x : H01 Ω ↦ (H01.equivW1p0 Ω).symm ((H01.equivW1p0 Ω) x)) f
        (nhds ((H01.equivW1p0 Ω).symm y)) := hcont.comp hy
    simpa [Filter.Tendsto] using hcomp

@[simp]
theorem H01.toW1p_add {Ω : Opens Euclid3} (u v : H01 Ω) :
    (u + v).toW1p = u.toW1p + v.toW1p := by
  unfold H01.toW1p
  rfl

@[simp]
theorem H01.toW1p_sub {Ω : Opens Euclid3} (u v : H01 Ω) :
    (u - v).toW1p = u.toW1p - v.toW1p := by
  unfold H01.toW1p
  rfl

@[simp]
theorem H01.toW1p_smul {Ω : Opens Euclid3} (c : ℝ) (u : H01 Ω) :
    (c • u).toW1p = c • u.toW1p := by
  unfold H01.toW1p
  rfl

theorem H01.norm_eq {Ω : Opens Euclid3} (u : H01 Ω) :
    ‖u‖ = ‖u.toW1p‖ := by
  have h1 : ‖(H01.equivW1p0 Ω) u‖ = ‖u‖ := (H01.equivW1p0 Ω).norm_map u
  rw [← h1]
  unfold H01.equivW1p0 H01.toW1p
  rfl

/-- A diagonal conductivity `K(x) = diag(κ 0 x, κ 1 x, κ 2 x)` is essentially bounded on `Ω` when
each diagonal entry `κ i` belongs to `L^∞(Ω)`. -/
def IsEssBoundedDiagCoeff (Ω : Opens Euclid3) (κ : Fin 3 → Euclid3 → ℝ) : Prop :=
  ∀ i : Fin 3, MemLp (κ i) ∞ (volume.restrict (Ω : Set Euclid3))

@[simp]
theorem isEssBoundedDiagCoeff_iff (Ω : Opens Euclid3) (κ : Fin 3 → Euclid3 → ℝ) :
    IsEssBoundedDiagCoeff Ω κ ↔ ∀ i : Fin 3, MemLp (κ i) ∞ (volume.restrict (Ω : Set Euclid3)) :=
  Iff.rfl

/-- Diagonal matrix `diag(κ 0 x, κ 1 x, κ 2 x)` associated to `κ : Fin 3 → Euclid3 → ℝ`. -/
def diagMatrix (κ : Fin 3 → Euclid3 → ℝ) (x : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i ↦ κ i x)

@[simp]
theorem diagMatrix_apply (κ : Fin 3 → Euclid3 → ℝ) (x : Euclid3) (i j : Fin 3) :
    diagMatrix κ x i j = if i = j then κ i x else 0 := by
  simp [diagMatrix, Matrix.diagonal_apply]

theorem diagMatrix_isSymm (κ : Fin 3 → Euclid3 → ℝ) (x : Euclid3) :
    (diagMatrix κ x).IsSymm :=
  Matrix.isSymm_diagonal _

theorem dotProduct_diagMatrix_mulVec (κ : Fin 3 → Euclid3 → ℝ) (x : Euclid3) (η ξ : Euclid3) :
    η ⬝ᵥ (diagMatrix κ x *ᵥ ξ) = ∑ i : Fin 3, κ i x * (ξ i * η i) := by
  simp only [dotProduct, diagMatrix, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private def gradCLM (Ω : Opens Euclid3) :
    H01 Ω →L[ℝ] Lp Euclid3 2 (volume.restrict (Ω : Set Euclid3)) :=
  (TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL).comp
    (H01.equivW1p0 Ω).toContinuousLinearEquiv.toContinuousLinearMap

private theorem gradCLM_apply (Ω : Opens Euclid3) (u : H01 Ω) :
    gradCLM Ω u = TauCeti.W1p.gradient u.toW1p := by
  unfold gradCLM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply]
  rfl

/-- The weak Dirichlet Laplacian `ℒ : H₀¹(Ω) → H⁻¹(Ω)`, defined by
`⟨ℒ u, v⟩ = ∫_Ω ∇v · ∇u`. -/
def laplacianOp (Ω : Opens Euclid3) : H01 Ω →L[ℝ] H01 Ω →L[ℝ] ℝ :=
  (innerSL ℝ (E := Lp Euclid3 2 (volume.restrict (Ω : Set Euclid3)))).bilinearComp
    (gradCLM Ω) (gradCLM Ω)

/-- The energy inner product `⟨u, v⟩_ℒ = ⟨ℒ u, v⟩ = ∫_Ω ∇u · ∇v` on `H₀¹(Ω)`. -/
def dirichletInner (Ω : Opens Euclid3) (u v : H01 Ω) : ℝ :=
  laplacianOp Ω u v

/-- The energy norm `‖u‖_ℒ = √⟨ℒ u, u⟩ = ‖∇u‖_{L²(Ω)}` on `H₀¹(Ω)`. -/
def dirichletNorm (Ω : Opens Euclid3) (u : H01 Ω) : ℝ :=
  Real.sqrt (dirichletInner Ω u u)

theorem dirichletInner_def (Ω : Opens Euclid3) (u v : H01 Ω) :
    dirichletInner Ω u v = laplacianOp Ω u v := by
  unfold dirichletInner
  rfl

theorem dirichletInner_eq_inner_gradient (Ω : Opens Euclid3) (u v : H01 Ω) :
    dirichletInner Ω u v =
      ⟪TauCeti.W1p.gradient u.toW1p, TauCeti.W1p.gradient v.toW1p⟫_ℝ := by
  unfold dirichletInner laplacianOp
  rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, gradCLM_apply, gradCLM_apply]

theorem laplacianOp_apply (Ω : Opens Euclid3) (u v : H01 Ω) :
    laplacianOp Ω u v =
      ∫ x in (Ω : Set Euclid3),
        ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ := by
  rw [← dirichletInner_def, dirichletInner_eq_inner_gradient, L2.inner_def]

theorem dirichletInner_comm (Ω : Opens Euclid3) (u v : H01 Ω) :
    dirichletInner Ω u v = dirichletInner Ω v u := by
  rw [dirichletInner_eq_inner_gradient, dirichletInner_eq_inner_gradient, real_inner_comm]

theorem dirichletInner_self_eq_norm_gradient_sq (Ω : Opens Euclid3) (u : H01 Ω) :
    dirichletInner Ω u u = ‖TauCeti.W1p.gradient u.toW1p‖ ^ 2 := by
  rw [dirichletInner_eq_inner_gradient, real_inner_self_eq_norm_sq]

theorem dirichletInner_self_nonneg (Ω : Opens Euclid3) (u : H01 Ω) :
    0 ≤ dirichletInner Ω u u := by
  rw [dirichletInner_self_eq_norm_gradient_sq]
  exact sq_nonneg _

theorem dirichletNorm_eq_norm_gradient (Ω : Opens Euclid3) (u : H01 Ω) :
    dirichletNorm Ω u = ‖TauCeti.W1p.gradient u.toW1p‖ := by
  rw [dirichletNorm, dirichletInner_self_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)]

theorem dirichletNorm_nonneg (Ω : Opens Euclid3) (u : H01 Ω) :
    0 ≤ dirichletNorm Ω u :=
  Real.sqrt_nonneg _

theorem dirichletNorm_sq (Ω : Opens Euclid3) (u : H01 Ω) :
    dirichletNorm Ω u ^ 2 = dirichletInner Ω u u :=
  Real.sq_sqrt (dirichletInner_self_nonneg Ω u)

theorem abs_dirichletInner_le (Ω : Opens Euclid3) (u v : H01 Ω) :
    |dirichletInner Ω u v| ≤ dirichletNorm Ω u * dirichletNorm Ω v := by
  rw [dirichletInner_eq_inner_gradient, dirichletNorm_eq_norm_gradient,
    dirichletNorm_eq_norm_gradient]
  exact abs_real_inner_le_norm _ _

theorem dirichletInner_add_left (Ω : Opens Euclid3) (u₁ u₂ v : H01 Ω) :
    dirichletInner Ω (u₁ + u₂) v = dirichletInner Ω u₁ v + dirichletInner Ω u₂ v := by
  simp [dirichletInner_def]

theorem dirichletInner_sub_left (Ω : Opens Euclid3) (u₁ u₂ v : H01 Ω) :
    dirichletInner Ω (u₁ - u₂) v = dirichletInner Ω u₁ v - dirichletInner Ω u₂ v := by
  simp [dirichletInner_def]

theorem dirichletInner_smul_left (Ω : Opens Euclid3) (c : ℝ) (u v : H01 Ω) :
    dirichletInner Ω (c • u) v = c * dirichletInner Ω u v := by
  simp [dirichletInner_def]

/-- Poincaré equivalence on a bounded open set `Ω ⊆ ℝ³`: the full `H¹` norm is controlled by
the `ℒ`-energy norm. -/
theorem norm_le_mul_dirichletNorm_of_isBounded {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H01 Ω, ‖u‖ ≤ C * dirichletNorm Ω u := by
  obtain ⟨R, -, hball⟩ := hΩ.subset_ball_lt 0 0
  let C : ℝ := Real.sqrt ((2 * R) ^ 2 + 1)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (p := 2) (Omega := Ω) hball (u := u.toW1p) u.toW1p_mem
  have hsq : ‖u‖ ^ 2 ≤ ((2 * R) ^ 2 + 1) * dirichletNorm Ω u ^ 2 := by
    rw [H01.norm_eq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      dirichletNorm_eq_norm_gradient]
    have hval_sq : ‖TauCeti.W1p.value u.toW1p‖ ^ 2 ≤
        (2 * R) ^ 2 * ‖TauCeti.W1p.gradient u.toW1p‖ ^ 2 := by
      have h0 : 0 ≤ ‖TauCeti.W1p.value u.toW1p‖ := norm_nonneg _
      nlinarith
    linarith
  have hsq' : ‖u‖ ^ 2 ≤ (C * dirichletNorm Ω u) ^ 2 := by
    dsimp [C]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq
  by_contra hlt
  push Not at hlt
  have hnonneg : 0 ≤ C * dirichletNorm Ω u := mul_nonneg hC.le (dirichletNorm_nonneg Ω u)
  nlinarith

/-- Coercivity of the weak Dirichlet Laplacian on a bounded open domain `Ω ⊆ ℝ³`. -/
theorem isCoercive_laplacianOp {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    IsCoercive (laplacianOp Ω) := by
  obtain ⟨C, hC, hpoinc⟩ := norm_le_mul_dirichletNorm_of_isBounded hΩ
  refine ⟨1 / C ^ 2, by positivity, fun u ↦ ?_⟩
  have h1 : ‖u‖ ^ 2 ≤ C ^ 2 * dirichletNorm Ω u ^ 2 := by
    have h0 : 0 ≤ ‖u‖ := norm_nonneg u
    have h2 : 0 ≤ C * dirichletNorm Ω u := mul_nonneg hC.le (dirichletNorm_nonneg Ω u)
    have hmul : ‖u‖ * ‖u‖ ≤ (C * dirichletNorm Ω u) * (C * dirichletNorm Ω u) :=
      mul_le_mul (hpoinc u) (hpoinc u) h0 h2
    linarith [sq ‖u‖, sq C, sq (dirichletNorm Ω u)]
  rw [dirichletNorm_sq, dirichletInner_def] at h1
  have hpos : 0 < C ^ 2 := by positivity
  calc
    1 / C ^ 2 * ‖u‖ * ‖u‖ = ‖u‖ ^ 2 / C ^ 2 := by ring
    _ ≤ (C ^ 2 * laplacianOp Ω u u) / C ^ 2 := div_le_div_of_nonneg_right h1 hpos.le
    _ = laplacianOp Ω u u := mul_div_cancel_left₀ _ hpos.ne'

/-- The continuous linear inverse `ℒ⁻¹ : H⁻¹(Ω) → H₀¹(Ω)` via Lax–Milgram. -/
def invLaplacianOp (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) :
    (H01 Ω →L[ℝ] ℝ) →L[ℝ] H01 Ω :=
  (isCoercive_laplacianOp hΩ).solutionOfFunctional

@[simp]
theorem laplacianOp_invLaplacianOp_apply {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) (ℓ : H01 Ω →L[ℝ] ℝ) (v : H01 Ω) :
    laplacianOp Ω (invLaplacianOp Ω hΩ ℓ) v = ℓ v :=
  (isCoercive_laplacianOp hΩ).apply_solutionOfFunctional_eq ℓ v

@[simp]
theorem invLaplacianOp_laplacianOp {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) (u : H01 Ω) :
    invLaplacianOp Ω hΩ (laplacianOp Ω u) = u :=
  ((isCoercive_laplacianOp hΩ).eq_solutionOfFunctional (fun _ ↦ rfl)).symm

private theorem memLp_gradient_coord {Ω : Opens Euclid3} (u : H01 Ω) (i : Fin 3) :
    MemLp (fun x ↦ TauCeti.W1p.gradient u.toW1p x i) 2 (volume.restrict (Ω : Set Euclid3)) := by
  have hgu := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.gradient u.toW1p x i)
      (volume.restrict (Ω : Set Euclid3)) :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable
  exact hgu.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) i)

private theorem integrable_weighted_term {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) (i : Fin 3) :
    Integrable
      (fun x ↦ κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i))
      (volume.restrict (Ω : Set Euclid3)) := by
  have huv_int : Integrable
      (fun x ↦ TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)
      (volume.restrict (Ω : Set Euclid3)) :=
    (memLp_gradient_coord u i).integrable_mul (memLp_gradient_coord v i)
  exact (hκ i).integrable_mul (memLp_one_iff_integrable.mpr huv_int)

private theorem integrable_weighted_sum {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) :
    Integrable
      (fun x ↦ ∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i))
      (volume.restrict (Ω : Set Euclid3)) := by
  simp_rw [Fin.sum_univ_three]
  exact ((integrable_weighted_term hκ u v 0).add (integrable_weighted_term hκ u v 1)).add
    (integrable_weighted_term hκ u v 2)

private def weightedRawForm (Ω : Opens Euclid3) (κ : Fin 3 → Euclid3 → ℝ)
    (u v : H01 Ω) : ℝ :=
  ∫ x in (Ω : Set Euclid3), ∑ i : Fin 3,
    κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)

private theorem abs_weightedRawForm_le {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) :
    |weightedRawForm Ω κ u v| ≤
      (∑ i : Fin 3, (eLpNorm (κ i) ∞ (volume.restrict (Ω : Set Euclid3))).toReal) *
        ‖u‖ * ‖v‖ := by
  let B : Fin 3 → ℝ := fun i ↦ (eLpNorm (κ i) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), ∀ i : Fin 3, |κ i x| ≤ B i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ae_le_eLpNormEssSup (f := κ i) (μ := volume.restrict (Ω : Set Euclid3))]
      with x hx
    have hx' : ENNReal.ofReal |κ i x| ≤ eLpNorm (κ i) ∞ (volume.restrict (Ω : Set Euclid3)) := by
      rw [eLpNorm_exponent_top (hκ i).aestronglyMeasurable, ← Real.eNorm_eq_ofReal_abs]
      exact hx
    exact (ENNReal.ofReal_le_iff_le_toReal (hκ i).eLpNorm_ne_top).mp hx'
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
      ‖∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)‖ ≤
      (∑ i : Fin 3, B i) *
        (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs]
    calc
      |∑ i : Fin 3,
          κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)|
        ≤ ∑ i : Fin 3,
            |κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 3,
            |κ i x| *
              (|TauCeti.W1p.gradient u.toW1p x i| * |TauCeti.W1p.gradient v.toW1p x i|) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_mul]
      _ ≤ ∑ i : Fin 3,
            B i * (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hui : |TauCeti.W1p.gradient u.toW1p x i| ≤ ‖TauCeti.W1p.gradient u.toW1p x‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) i
          have hvi : |TauCeti.W1p.gradient v.toW1p x i| ≤ ‖TauCeti.W1p.gradient v.toW1p x‖ := by
            simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (TauCeti.W1p.gradient v.toW1p x) i
          exact mul_le_mul (hx i) (mul_le_mul hui hvi (abs_nonneg _) (norm_nonneg _))
            (by positivity) ENNReal.toReal_nonneg
      _ = (∑ i : Fin 3, B i) *
            (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) := by
          rw [← Finset.sum_mul]
  have hgu_lp := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hgv_lp := Lp.memLp (TauCeti.W1p.gradient v.toW1p)
  have hprod_int : Integrable
      (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖)
      (volume.restrict (Ω : Set Euclid3)) :=
    hgu_lp.norm.integrable_mul hgv_lp.norm
  have hB_nonneg : 0 ≤ ∑ i : Fin 3, B i := Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg
  have hcs : ∫ x in (Ω : Set Euclid3),
      ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖ ≤
      ‖TauCeti.W1p.gradient u.toW1p‖ * ‖TauCeti.W1p.gradient v.toW1p‖ := by
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have hgu2 : MemLp (TauCeti.W1p.gradient u.toW1p) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set Euclid3)) := by
      convert hgu_lp
      norm_num
    have hgv2 : MemLp (TauCeti.W1p.gradient v.toW1p) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set Euclid3)) := by
      convert hgv_lp
      norm_num
    have hmul := integral_mul_norm_le_Lp_mul_Lq hconj hgu2 hgv2
    have hnu : (∫ a in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient u.toW1p a‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = ‖TauCeti.W1p.gradient u.toW1p‖ := by
      simp_rw [Real.rpow_two]
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have hnv : (∫ a in (Ω : Set Euclid3), ‖TauCeti.W1p.gradient v.toW1p a‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = ‖TauCeti.W1p.gradient v.toW1p‖ := by
      simp_rw [Real.rpow_two]
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rwa [hnu, hnv] at hmul
  calc
    |weightedRawForm Ω κ u v|
      = ‖weightedRawForm Ω κ u v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in (Ω : Set Euclid3),
          ‖∑ i : Fin 3,
            κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Ω : Set Euclid3), (∑ i : Fin 3, B i) *
          (‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖) :=
      integral_mono_ae (integrable_weighted_sum hκ u v).norm (hprod_int.const_mul _) hpoint
    _ = (∑ i : Fin 3, B i) * ∫ x in (Ω : Set Euclid3),
          ‖TauCeti.W1p.gradient u.toW1p x‖ * ‖TauCeti.W1p.gradient v.toW1p x‖ :=
      integral_const_mul _ _
    _ ≤ (∑ i : Fin 3, B i) *
          (‖TauCeti.W1p.gradient u.toW1p‖ * ‖TauCeti.W1p.gradient v.toW1p‖) :=
      mul_le_mul_of_nonneg_left hcs hB_nonneg
    _ ≤ (∑ i : Fin 3, B i) * (‖u‖ * ‖v‖) := by
      refine mul_le_mul_of_nonneg_left ?_ hB_nonneg
      rw [H01.norm_eq u, H01.norm_eq v]
      exact mul_le_mul
        (TauCeti.W1p.norm_gradient_le u.toW1p) (TauCeti.W1p.norm_gradient_le v.toW1p)
        (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i : Fin 3, B i) * ‖u‖ * ‖v‖ := by ring

private theorem weightedRawForm_add_right {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v₁ v₂ : H01 Ω) :
    weightedRawForm Ω κ u (v₁ + v₂) = weightedRawForm Ω κ u v₁ + weightedRawForm Ω κ u v₂ := by
  simp only [weightedRawForm]
  have hv12 := TauCeti.W1p.gradient_add v₁.toW1p v₂.toW1p
  have hcongr : (fun x ↦ ∑ i : Fin 3,
      κ i x * (TauCeti.W1p.gradient u.toW1p x i *
        TauCeti.W1p.gradient (v₁ + v₂).toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ (∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v₁.toW1p x i)) +
      (∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v₂.toW1p x i))) := by
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient v₁.toW1p)
      (TauCeti.W1p.gradient v₂.toW1p)] with x hx
    rw [H01.toW1p_add, hv12, hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change κ i x * (TauCeti.W1p.gradient u.toW1p x i *
      (TauCeti.W1p.gradient v₁.toW1p x i + TauCeti.W1p.gradient v₂.toW1p x i)) = _
    ring
  rw [integral_congr_ae hcongr,
    integral_add (integrable_weighted_sum hκ u v₁) (integrable_weighted_sum hκ u v₂)]

private theorem weightedRawForm_smul_right {Ω : Opens Euclid3} (κ : Fin 3 → Euclid3 → ℝ)
    (u : H01 Ω) (c : ℝ) (v : H01 Ω) :
    weightedRawForm Ω κ u (c • v) = c * weightedRawForm Ω κ u v := by
  simp only [weightedRawForm]
  have hsmul : TauCeti.W1p.gradient (c • v).toW1p = c • TauCeti.W1p.gradient v.toW1p := by
    rw [← gradCLM_apply, map_smul, gradCLM_apply]
  have hcongr : (fun x ↦ ∑ i : Fin 3,
      κ i x * (TauCeti.W1p.gradient u.toW1p x i *
        TauCeti.W1p.gradient (c • v).toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ c * ∑ i : Fin 3,
      κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)) := by
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient v.toW1p)] with x hx
    rw [hsmul, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change κ i x * (TauCeti.W1p.gradient u.toW1p x i * (c * TauCeti.W1p.gradient v.toW1p x i)) = _
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

private theorem weightedRawForm_add_left {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u₁ u₂ v : H01 Ω) :
    weightedRawForm Ω κ (u₁ + u₂) v = weightedRawForm Ω κ u₁ v + weightedRawForm Ω κ u₂ v := by
  simp only [weightedRawForm]
  have hu12 := TauCeti.W1p.gradient_add u₁.toW1p u₂.toW1p
  have hcongr : (fun x ↦ ∑ i : Fin 3,
      κ i x * (TauCeti.W1p.gradient (u₁ + u₂).toW1p x i *
        TauCeti.W1p.gradient v.toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ (∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u₁.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)) +
      (∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u₂.toW1p x i * TauCeti.W1p.gradient v.toW1p x i))) := by
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u₁.toW1p)
      (TauCeti.W1p.gradient u₂.toW1p)] with x hx
    rw [H01.toW1p_add, hu12, hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change κ i x * ((TauCeti.W1p.gradient u₁.toW1p x i + TauCeti.W1p.gradient u₂.toW1p x i) *
      TauCeti.W1p.gradient v.toW1p x i) = _
    ring
  rw [integral_congr_ae hcongr,
    integral_add (integrable_weighted_sum hκ u₁ v) (integrable_weighted_sum hκ u₂ v)]

private theorem weightedRawForm_smul_left {Ω : Opens Euclid3} (κ : Fin 3 → Euclid3 → ℝ)
    (c : ℝ) (u v : H01 Ω) :
    weightedRawForm Ω κ (c • u) v = c * weightedRawForm Ω κ u v := by
  simp only [weightedRawForm]
  have hsmul : TauCeti.W1p.gradient (c • u).toW1p = c • TauCeti.W1p.gradient u.toW1p := by
    rw [← gradCLM_apply, map_smul, gradCLM_apply]
  have hcongr : (fun x ↦ ∑ i : Fin 3,
      κ i x * (TauCeti.W1p.gradient (c • u).toW1p x i *
        TauCeti.W1p.gradient v.toW1p x i))
    =ᵐ[volume.restrict (Ω : Set Euclid3)]
    (fun x ↦ c * ∑ i : Fin 3,
      κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)) := by
    filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient u.toW1p)] with x hx
    rw [hsmul, hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change κ i x * ((c * TauCeti.W1p.gradient u.toW1p x i) * TauCeti.W1p.gradient v.toW1p x i) = _
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]

private def weightedBilinMap (Ω : Opens Euclid3) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) : H01 Ω →ₗ[ℝ] H01 Ω →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := weightedRawForm Ω κ u
      map_add' := fun v₁ v₂ ↦ weightedRawForm_add_right hκ u v₁ v₂
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact weightedRawForm_smul_right κ u c v }
  map_add' u₁ u₂ := by
    ext v
    exact weightedRawForm_add_left hκ u₁ u₂ v
  map_smul' c u := by
    ext v
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact weightedRawForm_smul_left κ c u v

/-- The conductivity-weighted weak operator `𝒜 : H₀¹(Ω) → H⁻¹(Ω)`, defined by
`⟨𝒜 u, v⟩ = ∫_Ω ∇v · K ∇u`. -/
def weightedOp (Ω : Opens Euclid3) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) : H01 Ω →L[ℝ] H01 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (weightedBilinMap Ω hκ)
    (∑ i : Fin 3, (eLpNorm (κ i) ∞ (volume.restrict (Ω : Set Euclid3))).toReal)
    (fun u v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact abs_weightedRawForm_le hκ u v)

theorem weightedOp_apply {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) :
    weightedOp Ω hκ u v =
      ∫ x in (Ω : Set Euclid3), ∑ i : Fin 3,
        κ i x * (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i) := by
  unfold weightedOp
  rw [LinearMap.mkContinuous₂_apply]
  rfl

theorem weightedOp_comm {Ω : Opens Euclid3} {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) :
    weightedOp Ω hκ u v = weightedOp Ω hκ v u := by
  rw [weightedOp_apply, weightedOp_apply]
  refine integral_congr_ae ?_
  filter_upwards with x
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The preconditioned operator `ℒ⁻¹ 𝒜 : H₀¹(Ω) → H₀¹(Ω)`. -/
def preconditionedOp (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ) :
    H01 Ω →L[ℝ] H01 Ω :=
  (invLaplacianOp Ω hΩ).comp (weightedOp Ω hκ)

/-- The complexification of `ℒ⁻¹ 𝒜` on `WithLp 2 (Complexification (H01 Ω))`, whose complex
spectrum `spectrum ℂ (preconditionedOpC Ω hΩ hκ)` is `sp(ℒ⁻¹ 𝒜) ⊆ ℂ`. -/
abbrev preconditionedOpC (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ) :
    WithLp 2 (TauCeti.Complexification (H01 Ω)) →L[ℂ]
      WithLp 2 (TauCeti.Complexification (H01 Ω)) :=
  (preconditionedOp Ω hΩ hκ).complexifyL2

theorem dirichletInner_preconditionedOp_eq {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) :
    dirichletInner Ω (preconditionedOp Ω hΩ hκ u) v = weightedOp Ω hκ u v :=
  laplacianOp_invLaplacianOp_apply hΩ (weightedOp Ω hκ u) v

theorem dirichletInner_preconditionedOp_symm {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (u v : H01 Ω) :
    dirichletInner Ω (preconditionedOp Ω hΩ hκ u) v =
      dirichletInner Ω u (preconditionedOp Ω hΩ hκ v) := by
  rw [dirichletInner_preconditionedOp_eq, weightedOp_comm, dirichletInner_comm,
    dirichletInner_preconditionedOp_eq]

/-- Dual-pairing bound for the residual `(r • 1 - ℒ⁻¹ 𝒜) u` in the `ℒ`-energy norm. -/
theorem dirichletNorm_sub_smul_preconditionedOp_le {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (r : ℝ) (u : H01 Ω) {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ v : H01 Ω,
      |r * dirichletInner Ω u v - weightedOp Ω hκ u v| ≤ M * dirichletNorm Ω v) :
    dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) u) ≤ M := by
  set w := (r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) u
  have hsq : dirichletNorm Ω w ^ 2 ≤ M * dirichletNorm Ω w := by
    rw [dirichletNorm_sq]
    have hid : dirichletInner Ω w w = r * dirichletInner Ω u w - weightedOp Ω hκ u w := by
      have hw : w = r • u - preconditionedOp Ω hΩ hκ u := rfl
      rw [hw, dirichletInner_sub_left, dirichletInner_smul_left, dirichletInner_preconditionedOp_eq]
    rw [hid]
    exact le_trans (le_abs_self _) (hpair w)
  by_cases hw : dirichletNorm Ω w = 0
  · rw [hw]; exact hM
  · have hw_pos : 0 < dirichletNorm Ω w := lt_of_le_of_ne (dirichletNorm_nonneg Ω w) (Ne.symm hw)
    nlinarith

/-- Approximate eigenvalue criterion: if a sequence `u_n ∈ H₀¹(Ω)` has uniformly positive
`ℒ`-norm while `‖(r • 1 - ℒ⁻¹ 𝒜) u_n‖_ℒ → 0`, then `r ∈ sp(ℒ⁻¹ 𝒜)`. -/
theorem mem_spectrum_preconditionedOpC_of_approx_eigenseq {Ω : Opens Euclid3}
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (r : ℝ) (u : ℕ → H01 Ω)
    {c : ℝ} (hc : 0 < c) (hnorm : ∀ n : ℕ, c ≤ dirichletNorm Ω (u n))
    (hlim : Filter.Tendsto
      (fun n ↦ dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) (u n)))
      Filter.atTop (nhds 0)) :
    algebraMap ℝ ℂ r ∈ spectrum ℂ (preconditionedOpC Ω hΩ hκ) := by
  intro hunit
  rw [resolventSet, Set.mem_ofPred_eq, isUnit_iff_exists] at hunit
  obtain ⟨S, _, hS_left⟩ := hunit
  obtain ⟨C, hC, hpoinc⟩ := norm_le_mul_dirichletNorm_of_isBounded hΩ
  let Iℂ : WithLp 2 (TauCeti.Complexification (H01 Ω)) →L[ℂ]
      WithLp 2 (TauCeti.Complexification (H01 Ω)) := 1
  have hbound : ∀ n : ℕ,
      c ≤ C * ‖S‖ *
        dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) (u n)) := by
    intro n
    set w := (r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) (u n)
    have h1 : dirichletNorm Ω (u n) ≤ ‖u n‖ := by
      rw [dirichletNorm_eq_norm_gradient, H01.norm_eq]
      exact TauCeti.W1p.norm_gradient_le (u n).toW1p
    have hreal : WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n)) =
        S ((algebraMap ℝ ℂ r • Iℂ - preconditionedOpC Ω hΩ hκ)
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n)))) := by
      have hmul := congrArg (fun A ↦ A (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n))))
        hS_left
      simpa [Iℂ] using hmul.symm
    have harg : (algebraMap ℝ ℂ r • Iℂ - preconditionedOpC Ω hΩ hκ)
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal (u n))) =
        WithLp.toLp 2 (TauCeti.Complexification.ofReal w) := by
      refine congrArg (WithLp.toLp 2) (TauCeti.Complexification.ext ?_ ?_)
      · simp [Iℂ, w, preconditionedOpC, TauCeti.Complexification.ofReal_re]
      · simp [Iℂ, w, preconditionedOpC, TauCeti.Complexification.ofReal_im]
    have hnorm_u : ‖u n‖ ≤ ‖S‖ * ‖w‖ := by
      rw [← WithLp.complexification_norm_toLp_ofReal (u n), hreal, harg]
      calc
        ‖S (WithLp.toLp 2 (TauCeti.Complexification.ofReal w))‖ ≤
            ‖S‖ * ‖WithLp.toLp 2 (TauCeti.Complexification.ofReal w)‖ := S.le_opNorm _
        _ = ‖S‖ * ‖w‖ := by rw [WithLp.complexification_norm_toLp_ofReal]
    have hw_poinc : ‖w‖ ≤ C * dirichletNorm Ω w := hpoinc w
    calc
      c ≤ dirichletNorm Ω (u n) := hnorm n
      _ ≤ ‖u n‖ := h1
      _ ≤ ‖S‖ * ‖w‖ := hnorm_u
      _ ≤ ‖S‖ * (C * dirichletNorm Ω w) := mul_le_mul_of_nonneg_left hw_poinc (norm_nonneg S)
      _ = C * ‖S‖ * dirichletNorm Ω w := by ring
  have hlim_rhs : Filter.Tendsto
      (fun n ↦ C * ‖S‖ *
        dirichletNorm Ω ((r • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) (u n)))
      Filter.atTop (nhds 0) := by
    simpa using hlim.const_mul (C * ‖S‖)
  have hle0 : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall hbound)
  linarith

private theorem memLp_of_continuous_compactSupport (Ω : Opens Euclid3) (f : Euclid3 → ℝ)
    (hf : Continuous f) {K : Set Euclid3} (hK : IsCompact K) (hsupp : ∀ x ∉ K, f x = 0) :
    MemLp f 2 (volume.restrict (Ω : Set Euclid3)) := by
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hbound : ∀ x, ‖f x‖ ≤ max Cf 0 := by
    intro x
    by_cases hx : x ∈ K
    · exact (hCf x hx).trans (le_max_left _ _)
    · simp [hsupp x hx]
  have hfin : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  have hmem_K : MemLp f 2 (volume.restrict K) :=
    MemLp.of_bound hf.aestronglyMeasurable.restrict (max Cf 0) (Filter.Eventually.of_forall hbound)
  have hind : K.indicator f = f := by
    ext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hsupp x hx]
  have hmem_vol : MemLp f 2 volume := by
    rw [← hind]
    exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hmem_K
  exact hmem_vol.restrict _

private theorem memLp_gradient_of_lipschitz_compactSupport (Ω : Opens Euclid3) (f : Euclid3 → ℝ)
    {Lip : ℝ≥0} (hf : LipschitzWith Lip f) {K : Set Euclid3} (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, f x = 0) :
    MemLp (_root_.gradient f) 2 (volume.restrict (Ω : Set Euclid3)) := by
  have hfd_meas : AEStronglyMeasurable (fderiv ℝ f) volume :=
    (measurable_fderiv (𝕜 := ℝ) (f := f)).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (_root_.gradient f) volume :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_aestronglyMeasurable hfd_meas
  have hsupp_g : ∀ x ∉ K, _root_.gradient f x = 0 := by
    intro x hx
    have hev : f =ᶠ[nhds x] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hsupp y hy
    have hfd : fderiv ℝ f x = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      simp
    change (InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ f x) = 0
    rw [hfd, map_zero]
  have hbound : ∀ x, ‖_root_.gradient f x‖ ≤ (Lip : ℝ) := by
    intro x
    change ‖(InnerProductSpace.toDual ℝ Euclid3).symm (fderiv ℝ f x)‖ ≤ (Lip : ℝ)
    rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hf
  have hfin : Fact (volume K < ⊤) := ⟨hK.measure_lt_top⟩
  have hmem_K : MemLp (_root_.gradient f) 2 (volume.restrict K) :=
    MemLp.of_bound hmeas.restrict (Lip : ℝ) (Filter.Eventually.of_forall hbound)
  have hind : K.indicator (_root_.gradient f) = _root_.gradient f := by
    ext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hsupp_g x hx]
  have hmem_vol : MemLp (_root_.gradient f) 2 volume := by
    rw [← hind]
    exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hmem_K
  exact hmem_vol.restrict _

private theorem exists_w1p_of_lipschitz_compactSupport (Ω : Opens Euclid3) (f : Euclid3 → ℝ)
    {Lip : ℝ≥0} (hf : LipschitzWith Lip f) {K : Set Euclid3} (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, f x = 0) :
    ∃ w : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ω : Set Euclid3)] f ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ω : Set Euclid3)] _root_.gradient f := by
  have hf_lp := memLp_of_continuous_compactSupport Ω f hf.continuous hK hsupp
  have hg_lp := memLp_gradient_of_lipschitz_compactSupport Ω f hf hK hsupp
  have hfd_lp : MemLp (fderiv ℝ f) 2 (volume.restrict (Ω : Set Euclid3)) := by
    have heq : fderiv ℝ f =
        fun x ↦ (InnerProductSpace.toDual ℝ Euclid3) (_root_.gradient f x) := by
      ext x
      simp [gradient]
    rw [heq]
    have hmeas : AEStronglyMeasurable
        (fun x ↦ (InnerProductSpace.toDual ℝ Euclid3) (_root_.gradient f x))
        (volume.restrict (Ω : Set Euclid3)) :=
      (InnerProductSpace.toDual ℝ Euclid3).continuous.comp_aestronglyMeasurable
        hg_lp.aestronglyMeasurable
    exact hg_lp.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
      rw [LinearIsometryEquiv.norm_map])
  obtain ⟨w, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hf_lp hfd_lp hf.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  refine ⟨w, hval, ?_⟩
  filter_upwards [hgrad] with x hx
  exact hx

/-- Embed a globally Lipschitz function `f : ℝ³ → ℝ` supported inside a compact subset `K ⊆ Ω`
into `H₀¹(Ω)`, with value `f` and weak gradient `∇f` a.e. on `Ω`. -/
def ofLipschitzCompactSupport (Ω : Opens Euclid3) (f : Euclid3 → ℝ) {Lip : ℝ≥0}
    (hf : LipschitzWith Lip f) {K : Set Euclid3} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set Euclid3))
    (hsupp : ∀ x ∉ K, f x = 0) : H01 Ω :=
  ⟨⟨(exists_w1p_of_lipschitz_compactSupport Ω f hf hK hsupp).choose, by
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hK hKΩ ?_
    have hval := (exists_w1p_of_lipschitz_compactSupport Ω f hf hK hsupp).choose_spec.1
    filter_upwards [hval] with x hx hxK
    rw [hx, hsupp x hxK]⟩⟩

theorem value_ofLipschitzCompactSupport_ae (Ω : Opens Euclid3) (f : Euclid3 → ℝ) {Lip : ℝ≥0}
    (hf : LipschitzWith Lip f) {K : Set Euclid3} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set Euclid3))
    (hsupp : ∀ x ∉ K, f x = 0) :
    TauCeti.W1p.value (ofLipschitzCompactSupport Ω f hf hK hKΩ hsupp).toW1p
      =ᵐ[volume.restrict (Ω : Set Euclid3)] f :=
  (exists_w1p_of_lipschitz_compactSupport Ω f hf hK hsupp).choose_spec.1

theorem gradient_ofLipschitzCompactSupport_ae (Ω : Opens Euclid3) (f : Euclid3 → ℝ) {Lip : ℝ≥0}
    (hf : LipschitzWith Lip f) {K : Set Euclid3} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set Euclid3))
    (hsupp : ∀ x ∉ K, f x = 0) :
    TauCeti.W1p.gradient (ofLipschitzCompactSupport Ω f hf hK hKΩ hsupp).toW1p
      =ᵐ[volume.restrict (Ω : Set Euclid3)] _root_.gradient f :=
  (exists_w1p_of_lipschitz_compactSupport Ω f hf hK hsupp).choose_spec.2

end Papers.arxiv_2306_10604

end
