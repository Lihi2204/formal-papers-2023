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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2312_03496.Spaces

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Numerical Examples: Manufactured Solutions, Polynomials, and Shallow `tanh` Networks

This module formalizes Section 4 (Examples 1, 2, and 3) of Mardal–Sogn–Zeinhofer
(`arXiv:2312.03496`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Domains (`(0, 1)²` and `Γ = (1/4, 3/4)²`)**: `unitSquareBox`, `unitSquareOpens`,
   `obsSubdomainBox`, `obsSubdomainOpens`, `obsSubdomainBox_subset_interior_unitSquareBox`,
   `obsSubdomainOpens_subset_unitSquareOpens`, and `isBounded_unitSquareOpens`.
2. **Coordinate partial derivatives and biharmonic operator**: `coordPartialDeriv`,
   `biharmonicOp`, and `laplacian_eq_sum_coordPartialDeriv`.
3. **Example 1 (`\label{ex1}`, Forward Cosine Manufactured Solution)**: `ex1Sol`, `ex1Source`,
   smoothness (`contDiff_ex1Sol`), Laplacian/biharmonic eigenfunction identities
   (`laplacian_ex1Sol`, `biharmonic_ex1Sol`), homogeneous Neumann boundary derivatives on
   `∂((0, 1)²)` (`ex1Sol_neumann_boundary`), and strong-form / zero-residual identities for `L_1`
   (`ex1Sol_strong_form_and_zero_objective`).
4. **Example 2 (`\label{prob:2DInverse3by3Lim}`, Inverse Sine Manufactured Solution)**:
   `ex2Sol`, `ex2Prior`, homogeneous Dirichlet boundary condition on `∂((0, 1)²)`
   (`ex2Sol_dirichlet_boundary`, `ex2Sol_eq_zero_on_frontier`), `H²(Ω) ∩ H₀¹(Ω)` membership
   (`exists_ex2Sol_mem_h2ZeroTraceSubmodule`) together with non-vanishing boundary normal
   derivative (`ex2Sol_nonzero_normal_deriv`), PDE identity `-Δ (ex2Sol k) x = ex2Prior k x`
   (`neg_laplacian_ex2Sol`), exact vanishing of `L_2` and variational / saddle-point optimality
   (`ex2_exact_optimality`), and tensor-product polynomial Laplacian containment
   (`tensorPolySpace`, `polynomial_laplacian_containment`,
   `polynomial_laplacian_containment_oneD`).
5. **Example 3 (`\label{ex3}`, Shallow `tanh` Networks and `tanh''` Compatibility)**:
   `tanhSecondDeriv`, `shallowNet`, `shallowTanhNet`, derivatives of `Real.tanh`
   (`hasDerivAt_tanh`, `hasDerivAt_tanh_deriv`), and exact representation of `-Δ u_θ` as a
   width-`n` shallow network with activation `tanh'' = 2 tanh³ - 2 tanh`
   (`laplacian_shallowTanhNet`, `neg_laplacian_shallowTanhNet_eq_shallowNet`).

## Main declarations

- `unitSquareBox`, `unitSquareOpens`, `obsSubdomainBox`, `obsSubdomainOpens`,
  `obsSubdomainBox_subset_interior_unitSquareBox`, `obsSubdomainOpens_subset_unitSquareOpens`,
  `isBounded_unitSquareOpens`.
- `coordPartialDeriv`, `biharmonicOp`, `laplacian_eq_sum_coordPartialDeriv`.
- `ex1Sol`, `ex1Source`, `contDiff_ex1Sol`, `laplacian_ex1Sol`, `biharmonic_ex1Sol`,
  `ex1Sol_neumann_boundary`, `ex1Sol_strong_form_and_zero_objective`.
- `ex2Sol`, `ex2Prior`, `contDiff_ex2Sol`, `ex2Sol_dirichlet_boundary`,
  `ex2Sol_eq_zero_on_frontier`, `exists_ex2Sol_mem_h2ZeroTraceSubmodule`,
  `ex2Sol_nonzero_normal_deriv`, `neg_laplacian_ex2Sol`, `ex2_exact_optimality`,
  `coordMonomial`, `tensorPolySpace`, `polynomial_laplacian_containment`,
  `polynomial_laplacian_containment_oneD`.
- `tanhSecondDeriv`, `shallowNet`, `shallowTanhNet`, `hasDerivAt_tanh`,
  `hasDerivAt_tanh_deriv`, `contDiff_shallowTanhNet`, `laplacian_tanh_neuron`,
  `laplacian_shallowTanhNet`, `neg_laplacian_shallowTanhNet_eq_shallowNet`.

## Source correspondence

- `main.tex` (Section 4, lines 353–536):
  - Example 1 (`\label{ex1}`, lines 367–380): `ex1Sol`, `ex1Source`, `contDiff_ex1Sol`,
    `laplacian_ex1Sol`, `biharmonic_ex1Sol`, `ex1Sol_neumann_boundary`,
    `ex1Sol_strong_form_and_zero_objective`.
  - Example 2 (`\label{prob:2DInverse3by3Lim}`, lines 450–464): `obsSubdomainBox`,
    `obsSubdomainOpens`, `ex2Sol`, `ex2Prior`, `ex2Sol_dirichlet_boundary`,
    `exists_ex2Sol_mem_h2ZeroTraceSubmodule`, `ex2Sol_nonzero_normal_deriv`,
    `neg_laplacian_ex2Sol`, `ex2_exact_optimality`, `tensorPolySpace`,
    `polynomial_laplacian_containment`.
  - Example 3 (`\label{ex3}`, lines 502–509 and Table 5 caption line 525): `tanhSecondDeriv`,
    `shallowNet`, `shallowTanhNet`, `hasDerivAt_tanh`, `hasDerivAt_tanh_deriv`,
    `laplacian_shallowTanhNet`, `neg_laplacian_shallowTanhNet_eq_shallowNet`.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Laplacian RealInnerProductSpace Topology

namespace Papers.arxiv_2312_03496

/-! ### 1. Rectangular Domains `(0, 1)²` and `Γ = (1/4, 3/4)²` -/

section Domains

/-- Closed unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)` (`main.tex`, lines 369, 452). -/
@[expose]
def unitSquareBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1}

theorem unitSquareBox_def :
    unitSquareBox = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1} :=
  rfl

@[simp]
theorem mem_unitSquareBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareBox ↔ ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The closed unit square `[0, 1]²` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitSquareBox : IsClosed unitSquareBox := by
  have heq : unitSquareBox =
      ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Icc 0 1 := by
    ext x
    simp [mem_unitSquareBox_iff, mem_Icc]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- The closed unit square `[0, 1]²` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitSquareBox : Bornology.IsBounded unitSquareBox := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 := mem_unitSquareBox_iff.mp hx 0
    have h1 := mem_unitSquareBox_iff.mp hx 1
    have ha0 : ‖x 0‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0.1]; exact h0.2
    have ha1 : ‖x 1‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h1.1]; exact h1.2
    nlinarith [sq_nonneg (‖x 0‖ - 1), sq_nonneg (‖x 1‖ - 1), norm_nonneg (x 0), norm_nonneg (x 1)]
  exact (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp hsq

/-- The interior of `unitSquareBox` is the open unit square `(0, 1)²`. -/
theorem interior_unitSquareBox_eq :
    interior unitSquareBox = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i ∧ x i < 1} := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    intro i
    have hsingle_norm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      rw [← EuclideanSpace.basisFun_apply (Fin 2) ℝ i]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i
    have hv_norm : ‖(ε / 2) • EuclideanSpace.single i (1 : ℝ)‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hsingle_norm, mul_one]
      linarith
    have hplus : x + (ε / 2) • EuclideanSpace.single i (1 : ℝ) ∈ unitSquareBox := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv_norm
    have hminus : x - (ε / 2) • EuclideanSpace.single i (1 : ℝ) ∈ unitSquareBox := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hv_norm
    have h1 := (mem_unitSquareBox_iff.mp hplus i).2
    have h0 := (mem_unitSquareBox_iff.mp hminus i).1
    have hself : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
      change Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) i = 1
      simp
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hself,
      mul_one] at h0 h1
    constructor <;> linarith
  · refine interior_maximal (fun x hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩) ?_
    have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i ∧ x i < 1} =
        ⋂ i : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Ioo 0 1 := by
      ext x
      simp [mem_Ioo]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Every point of `frontier unitSquareBox` lies on one of the four edges of `[0, 1]²`. -/
theorem mem_frontier_unitSquareBox_imp {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier unitSquareBox) :
    x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
  have hxcl : x ∈ closure unitSquareBox := hx.1
  rw [isClosed_unitSquareBox.closure_eq] at hxcl
  have hnotint : x ∉ interior unitSquareBox := hx.2
  rw [interior_unitSquareBox_eq, Set.mem_ofPred_eq, Fin.forall_fin_two, not_and_or, not_and_or,
    not_and_or] at hnotint
  have h0 := mem_unitSquareBox_iff.mp hxcl 0
  have h1 := mem_unitSquareBox_iff.mp hxcl 1
  rcases hnotint with (h | h) | (h | h)
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith

/-- Open unit square `Ω = (0, 1)²` as an element of `Opens (EuclideanSpace ℝ (Fin 2))`. -/
@[expose]
def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨interior unitSquareBox, isOpen_interior⟩

theorem unitSquareOpens_coe :
    (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) = interior unitSquareBox :=
  rfl

/-- The open unit square `(0, 1)²` is bounded. -/
theorem isBounded_unitSquareOpens :
    Bornology.IsBounded (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBounded_unitSquareBox.subset interior_subset

/-- The topological frontier of `(0, 1)²` is contained in `frontier [0, 1]²`. -/
theorem frontier_unitSquareOpens_subset :
    frontier (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆ frontier unitSquareBox :=
  fun _ ⟨h1, h2⟩ ↦
    ⟨closure_mono interior_subset h1, by rwa [unitSquareOpens_coe, interior_interior] at h2⟩

/-- Closed observation box `[1/4, 3/4]²` (`Γ = (0.25, 0.75)²`, `main.tex`, line 452). -/
@[expose]
def obsSubdomainBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, 1 / 4 ≤ x i ∧ x i ≤ 3 / 4}

theorem obsSubdomainBox_def :
    obsSubdomainBox = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 1 / 4 ≤ x i ∧ x i ≤ 3 / 4} :=
  rfl

@[simp]
theorem mem_obsSubdomainBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ obsSubdomainBox ↔ ∀ i : Fin 2, 1 / 4 ≤ x i ∧ x i ≤ 3 / 4 := Iff.rfl

/-- The observation subdomain `Γ` lies strictly inside `Ω = (0, 1)²`. -/
theorem obsSubdomainBox_subset_interior_unitSquareBox :
    obsSubdomainBox ⊆ interior unitSquareBox := by
  intro x hx
  rw [interior_unitSquareBox_eq]
  intro i
  obtain ⟨hlo, hhi⟩ := mem_obsSubdomainBox_iff.mp hx i
  constructor <;> linarith

/-- Open observation subdomain `Γ = (1/4, 3/4)²` as an element of
`Opens (EuclideanSpace ℝ (Fin 2))` (`main.tex`, line 452). -/
@[expose]
def obsSubdomainOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨interior obsSubdomainBox, isOpen_interior⟩

theorem obsSubdomainOpens_coe :
    (obsSubdomainOpens : Set (EuclideanSpace ℝ (Fin 2))) = interior obsSubdomainBox :=
  rfl

/-- The open observation subdomain `Γ` is contained in `Ω = (0, 1)²`. -/
theorem obsSubdomainOpens_subset_unitSquareOpens :
    (obsSubdomainOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquareOpens :=
  interior_subset.trans obsSubdomainBox_subset_interior_unitSquareBox

end Domains

/-! ### 2. Coordinate Partial Derivatives, Biharmonic Operator, and Calculus Helpers -/

section SharedCalculus

/-- Coordinate partial derivative `∂_i f(x) = D f(x)(e_i)` along the `i`-th standard basis
vector of `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def coordPartialDeriv {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem coordPartialDeriv_def {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordPartialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
  rfl

@[simp]
theorem coordPartialDeriv_apply {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) :=
  rfl

/-- Pointwise biharmonic operator `Δ² f = Δ (Δ f)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def biharmonicOp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Δ (Δ f)

theorem biharmonicOp_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    biharmonicOp f = Δ (Δ f) :=
  rfl

@[simp]
theorem biharmonicOp_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    biharmonicOp f x = Δ (Δ f) x :=
  rfl

/-- For a `C²` function at `x`, the Laplacian equals the sum of pure second coordinate partial
derivatives `∑ i, ∂_i (∂_i f) x`. -/
theorem laplacian_eq_sum_coordPartialDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin d, coordPartialDeriv i (coordPartialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply, coordPartialDeriv_def]

private lemma coordPartialDeriv_const {d : ℕ} (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (fun _ ↦ c) x = 0 := by
  rw [coordPartialDeriv_apply, (hasFDerivAt_const c x).fderiv]
  rfl

private lemma coordPartialDeriv_clm {d : ℕ} (i : Fin d) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i L x = L (EuclideanSpace.single i 1) := by
  rw [coordPartialDeriv_apply, L.fderiv]

private lemma coordPartialDeriv_neg {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (fun y ↦ -f y) x = -coordPartialDeriv i f x := by
  rw [coordPartialDeriv_apply, fderiv_fun_neg, neg_apply, coordPartialDeriv_apply]

private lemma coordPartialDeriv_add {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y + g y) x =
      coordPartialDeriv i f x + coordPartialDeriv i g x := by
  rw [coordPartialDeriv_apply, fderiv_fun_add hf hg, add_apply,
    coordPartialDeriv_apply, coordPartialDeriv_apply]

private lemma coordPartialDeriv_const_smul {d : ℕ} (i : Fin d) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    coordPartialDeriv i (fun y ↦ c • f y) x = c • coordPartialDeriv i f x := by
  change fderiv ℝ (c • f) x (EuclideanSpace.single i 1) = c • coordPartialDeriv i f x
  rw [(hf.hasFDerivAt.const_smul c).fderiv, smul_apply, coordPartialDeriv_apply]

private lemma coordPartialDeriv_fun_mul {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y * g y) x =
      coordPartialDeriv i f x * g x + f x * coordPartialDeriv i g x := by
  rw [coordPartialDeriv_apply, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    coordPartialDeriv_apply, coordPartialDeriv_apply]
  ring

private lemma coordPartialDeriv_congr_nhds {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    coordPartialDeriv i f x = coordPartialDeriv i g x := by
  rw [coordPartialDeriv_apply, coordPartialDeriv_apply, h.fderiv_eq]

private lemma differentiableAt_coordPartialDeriv {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (coordPartialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp x hfd

private lemma contDiff_coord_linear (c : ℝ) (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x i) :=
  contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma partialDeriv_coord_mul_apply (c : ℝ) (i j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) x =
      if i = j then c else 0 := by
  have hlin : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) =
      fun y ↦ (c • EuclideanSpace.proj (𝕜 := ℝ) j) y := by ext y; simp [smul_eq_mul]
  rw [hlin, coordPartialDeriv_clm]
  change c * (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j) = _
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma partialDeriv_cos_coord (c : ℝ) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y j)) x =
      if i = j then -c * Real.sin (c * x j) else 0 := by
  have hlin : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) x :=
    (contDiff_coord_linear c j).differentiable (by simp) x
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y j))
      ((-Real.sin (c * x j)) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) x) x :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt x hlin.hasFDerivAt
  rw [coordPartialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul]
  change -Real.sin (c * x j) *
      coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) x = _
  rw [partialDeriv_coord_mul_apply c i j x]
  split_ifs <;> ring

private lemma partialDeriv_sin_coord (c : ℝ) (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * y j)) x =
      if i = j then c * Real.cos (c * x j) else 0 := by
  have hlin : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) x :=
    (contDiff_coord_linear c j).differentiable (by simp) x
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * y j))
      ((Real.cos (c * x j)) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) x) x :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt x hlin.hasFDerivAt
  rw [coordPartialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul]
  change Real.cos (c * x j) *
      coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * y j) x = _
  rw [partialDeriv_coord_mul_apply c i j x]
  split_ifs <;> ring

private lemma laplacian_const_smul_apply {d : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y ↦ c * f y) x = c * Δ f x := by
  have hcf : ContDiffAt ℝ 2 (fun y ↦ c * f y) x := contDiffAt_const.mul hf
  rw [laplacian_eq_sum_coordPartialDeriv hcf, laplacian_eq_sum_coordPartialDeriv hf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : coordPartialDeriv i (fun y ↦ c * f y) =ᶠ[𝓝 x]
      fun y ↦ c • coordPartialDeriv i f y := by
    filter_upwards [hf.eventually (by simp)] with y hy
    simpa only [smul_eq_mul] using
      coordPartialDeriv_const_smul i c (hy.differentiableAt (by norm_num))
  rw [coordPartialDeriv_congr_nhds i h1,
    coordPartialDeriv_const_smul i c (differentiableAt_coordPartialDeriv i hf),
    smul_eq_mul]

private lemma laplacian_separable_product {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf1 : ∀ x, coordPartialDeriv 1 f x = 0)
    (hg0 : ∀ x, coordPartialDeriv 0 g x = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y ↦ f y * g y) x =
      coordPartialDeriv 0 (coordPartialDeriv 0 f) x * g x +
        f x * coordPartialDeriv 1 (coordPartialDeriv 1 g) x := by
  have hfg : ContDiffAt ℝ 2 (fun y ↦ f y * g y) x := (hf.mul hg).contDiffAt
  have h0 : coordPartialDeriv 0 (fun y ↦ f y * g y) =
      fun y ↦ coordPartialDeriv 0 f y * g y := by
    funext y
    rw [coordPartialDeriv_fun_mul 0 (hf.differentiable (by norm_num) y)
      (hg.differentiable (by norm_num) y), hg0 y, mul_zero, add_zero]
  have h1 : coordPartialDeriv 1 (fun y ↦ f y * g y) =
      fun y ↦ f y * coordPartialDeriv 1 g y := by
    funext y
    rw [coordPartialDeriv_fun_mul 1 (hf.differentiable (by norm_num) y)
      (hg.differentiable (by norm_num) y), hf1 y, zero_mul, zero_add]
  have hdf0 : DifferentiableAt ℝ (coordPartialDeriv 0 f) x :=
    differentiableAt_coordPartialDeriv 0 hf.contDiffAt
  have hdg1 : DifferentiableAt ℝ (coordPartialDeriv 1 g) x :=
    differentiableAt_coordPartialDeriv 1 hg.contDiffAt
  rw [laplacian_eq_sum_coordPartialDeriv hfg, Fin.sum_univ_two, h0, h1,
    coordPartialDeriv_fun_mul 0 hdf0 (hg.differentiable (by norm_num) x),
    coordPartialDeriv_fun_mul 1 (hf.differentiable (by norm_num) x) hdg1,
    hg0 x, hf1 x]
  ring

end SharedCalculus

/-! ### 3. Example 1: Forward Problem Manufactured Cosine Solution -/

section Example1

/-- Manufactured solution `u(x, y) = cos(k π x) cos(k π y)` in Example 1
(`main.tex`, line 372). -/
@[expose]
def ex1Sol (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi * x 0) * Real.cos ((k : ℝ) * Real.pi * x 1)

theorem ex1Sol_def (k : ℕ) :
    ex1Sol k = fun x ↦
      Real.cos ((k : ℝ) * Real.pi * x 0) * Real.cos ((k : ℝ) * Real.pi * x 1) := rfl

@[simp]
theorem ex1Sol_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Sol k x = Real.cos ((k : ℝ) * Real.pi * x 0) * Real.cos ((k : ℝ) * Real.pi * x 1) := rfl

/-- Manufactured Laplacian field `f(x, y) = Δ u(x, y) = -2 k² π² cos(k π x) cos(k π y)`
(`main.tex`, line 372). -/
@[expose]
def ex1Source (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * ex1Sol k x

theorem ex1Source_def (k : ℕ) :
    ex1Source k = fun x ↦ -2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * ex1Sol k x := rfl

@[simp]
theorem ex1Source_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Source k x = -2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * ex1Sol k x := rfl

/-- `ex1Sol k` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_ex1Sol (k : ℕ) : ContDiff ℝ ⊤ (ex1Sol k) := by
  rw [ex1Sol_def]
  exact (Real.contDiff_cos.comp (contDiff_coord_linear ((k : ℝ) * Real.pi) 0)).mul
    (Real.contDiff_cos.comp (contDiff_coord_linear ((k : ℝ) * Real.pi) 1))

/-- `ex1Source k` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_ex1Source (k : ℕ) : ContDiff ℝ ⊤ (ex1Source k) := by
  rw [ex1Source_def]; exact contDiff_const.mul (contDiff_ex1Sol k)

/-- First coordinate partial derivative `∂₀ (ex1Sol k) x`. -/
theorem partialDeriv_zero_ex1Sol (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialDeriv 0 (ex1Sol k) x =
      -((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * x 0) *
        Real.cos ((k : ℝ) * Real.pi * x 1) := by
  let c := (k : ℝ) * Real.pi
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y 0)) x :=
    (Real.contDiff_cos.comp (contDiff_coord_linear c 0)).differentiable (by simp) x
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y 1)) x :=
    (Real.contDiff_cos.comp (contDiff_coord_linear c 1)).differentiable (by simp) x
  rw [ex1Sol_def, coordPartialDeriv_fun_mul 0 hd0 hd1,
    partialDeriv_cos_coord c 0 0 x, partialDeriv_cos_coord c 0 1 x]
  simp [c]

/-- Second coordinate partial derivative `∂₁ (ex1Sol k) x`. -/
theorem partialDeriv_one_ex1Sol (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialDeriv 1 (ex1Sol k) x =
      -((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi * x 0) *
        Real.sin ((k : ℝ) * Real.pi * x 1) := by
  let c := (k : ℝ) * Real.pi
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y 0)) x :=
    (Real.contDiff_cos.comp (contDiff_coord_linear c 0)).differentiable (by simp) x
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y 1)) x :=
    (Real.contDiff_cos.comp (contDiff_coord_linear c 1)).differentiable (by simp) x
  rw [ex1Sol_def, coordPartialDeriv_fun_mul 1 hd0 hd1,
    partialDeriv_cos_coord c 1 0 x, partialDeriv_cos_coord c 1 1 x]
  simp [c]; ring

/-- Pointwise Laplacian `Δ (ex1Sol k) x = -2 k² π² ex1Sol k x`. -/
theorem laplacian_ex1Sol_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (ex1Sol k) x = -2 * (k : ℝ) ^ 2 * Real.pi ^ 2 * ex1Sol k x := by
  let c := (k : ℝ) * Real.pi
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.cos (c * y 0)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.cos (c * y 1)
  have hf : ContDiff ℝ 2 f := (Real.contDiff_cos.comp (contDiff_coord_linear c 0)).of_le (by simp)
  have hg : ContDiff ℝ 2 g := (Real.contDiff_cos.comp (contDiff_coord_linear c 1)).of_le (by simp)
  have hf1 : ∀ y, coordPartialDeriv 1 f y = 0 := fun y ↦ by
    rw [partialDeriv_cos_coord c 1 0 y]; simp
  have hg0 : ∀ y, coordPartialDeriv 0 g y = 0 := fun y ↦ by
    rw [partialDeriv_cos_coord c 0 1 y]; simp
  have hf0_fn : coordPartialDeriv 0 f = fun y ↦ (-c) • Real.sin (c * y 0) := by
    funext y; rw [partialDeriv_cos_coord c 0 0 y]; simp [smul_eq_mul]
  have hg1_fn : coordPartialDeriv 1 g = fun y ↦ (-c) • Real.sin (c * y 1) := by
    funext y; rw [partialDeriv_cos_coord c 1 1 y]; simp [smul_eq_mul]
  have hds0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * y 0)) x :=
    (Real.contDiff_sin.comp (contDiff_coord_linear c 0)).differentiable (by simp) x
  have hds1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * y 1)) x :=
    (Real.contDiff_sin.comp (contDiff_coord_linear c 1)).differentiable (by simp) x
  rw [ex1Sol_def, laplacian_separable_product hf hg hf1 hg0 x, hf0_fn, hg1_fn,
    coordPartialDeriv_const_smul 0 (-c) hds0,
    coordPartialDeriv_const_smul 1 (-c) hds1,
    partialDeriv_sin_coord c 0 0 x, partialDeriv_sin_coord c 1 1 x]
  simp only [ite_true, smul_eq_mul]
  dsimp only [f, g, c]
  ring

/-- Functional Laplacian eigenfunction identity `Δ (ex1Sol k) = ex1Source k`
(`main.tex`, line 372). -/
theorem laplacian_ex1Sol (k : ℕ) : Δ (ex1Sol k) = ex1Source k := by
  funext x; rw [laplacian_ex1Sol_apply, ex1Source_apply]

/-- Pointwise biharmonic eigenfunction identity `Δ² (ex1Sol k) x = 4 k⁴ π⁴ ex1Sol k x`. -/
theorem biharmonic_ex1Sol_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonicOp (ex1Sol k) x = 4 * (k : ℝ) ^ 4 * Real.pi ^ 4 * ex1Sol k x := by
  have hcd : ContDiffAt ℝ 2 (ex1Sol k) x := ((contDiff_ex1Sol k).of_le (by simp)).contDiffAt
  rw [biharmonicOp_apply, laplacian_ex1Sol, ex1Source_def,
    laplacian_const_smul_apply (-2 * (k : ℝ) ^ 2 * Real.pi ^ 2) hcd, laplacian_ex1Sol_apply]
  ring

/-- Biharmonic strong-form identity `Δ² (ex1Sol k) = Δ (ex1Source k)` (`main.tex`, line 137). -/
theorem biharmonic_ex1Sol (k : ℕ) : biharmonicOp (ex1Sol k) = Δ (ex1Source k) := by
  rw [biharmonicOp_def, laplacian_ex1Sol]

/-- Homogeneous Neumann boundary conditions for `ex1Sol k` on all four edges of `(0, 1)²`. -/
theorem ex1Sol_neumann_boundary (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ((x 0 = 0 ∨ x 0 = 1) → coordPartialDeriv 0 (ex1Sol k) x = 0) ∧
      ((x 1 = 0 ∨ x 1 = 1) → coordPartialDeriv 1 (ex1Sol k) x = 0) := by
  refine ⟨?_, ?_⟩
  · rintro (hx0 | hx0)
    · rw [partialDeriv_zero_ex1Sol, hx0]; simp
    · rw [partialDeriv_zero_ex1Sol, hx0, mul_one, Real.sin_nat_mul_pi]; simp
  · rintro (hx1 | hx1)
    · rw [partialDeriv_one_ex1Sol, hx1]; simp
    · rw [partialDeriv_one_ex1Sol, hx1, mul_one, Real.sin_nat_mul_pi]; simp

/-- Strong-form biharmonic system (`\eqref{L1strong1Alt}`–`\eqref{L1strong3Alt}`) and pointwise
zero least-squares objective `L_1(ex1Sol k; -ex1Source k, ex1Sol k) = 0` for every `α : ℝ`. -/
theorem ex1Sol_strong_form_and_zero_objective (k : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (ex1Sol k) x = -ex1Source k x ∧
      biharmonicOp (ex1Sol k) x = -Δ (-ex1Source k) x ∧
      (((x 0 = 0 ∨ x 0 = 1) →
          α ^ 2 * ex1Sol k x - coordPartialDeriv 0 (Δ (ex1Sol k)) x =
            α ^ 2 * ex1Sol k x + coordPartialDeriv 0 (-ex1Source k) x) ∧
        ((x 1 = 0 ∨ x 1 = 1) →
          α ^ 2 * ex1Sol k x - coordPartialDeriv 1 (Δ (ex1Sol k)) x =
            α ^ 2 * ex1Sol k x + coordPartialDeriv 1 (-ex1Source k) x)) ∧
      (-Δ (ex1Sol k) x - (-ex1Source k x)) ^ 2 + α ^ 2 * (ex1Sol k x - ex1Sol k x) ^ 2 = 0 := by
  have hlap : -Δ (ex1Sol k) x = -ex1Source k x := by rw [laplacian_ex1Sol]
  have hbih : biharmonicOp (ex1Sol k) x = -Δ (-ex1Source k) x := by
    have hcd : ContDiffAt ℝ 2 (ex1Source k) x :=
      ((contDiff_ex1Source k).of_le (by simp)).contDiffAt
    have hneg : (-ex1Source k) = fun y ↦ (-1 : ℝ) * ex1Source k y := by funext y; simp
    rw [biharmonic_ex1Sol, hneg, laplacian_const_smul_apply (-1) hcd]; ring
  have hneu := ex1Sol_neumann_boundary k x
  have hdiff : DifferentiableAt ℝ (ex1Sol k) x := (contDiff_ex1Sol k).differentiable (by simp) x
  have hd_lap : ∀ i : Fin 2, coordPartialDeriv i (Δ (ex1Sol k)) x =
      (-2 * (k : ℝ) ^ 2 * Real.pi ^ 2) * coordPartialDeriv i (ex1Sol k) x := fun i ↦ by
    rw [laplacian_ex1Sol]
    have hsmul : ex1Source k = fun y ↦ (-2 * (k : ℝ) ^ 2 * Real.pi ^ 2) • ex1Sol k y := by
      funext y; simp [smul_eq_mul]
    rw [hsmul, coordPartialDeriv_const_smul i _ hdiff, smul_eq_mul]
  have hd_neg : ∀ i : Fin 2, coordPartialDeriv i (-ex1Source k) x =
      -coordPartialDeriv i (Δ (ex1Sol k)) x := fun i ↦ by
    have hneg : (-ex1Source k) = fun y ↦ -ex1Source k y := rfl
    rw [laplacian_ex1Sol, hneg, coordPartialDeriv_neg]
  refine ⟨hlap, hbih, ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩, ?_⟩
  · rw [hd_neg 0, hd_lap 0, hneu.1 hx0]; ring
  · rw [hd_neg 1, hd_lap 1, hneu.2 hx1]; ring
  · rw [hlap]; ring

end Example1

/-! ### 4. Example 2: Inverse Manufactured Sine Solution & Polynomial Compatibility -/

section Example2

/-- Manufactured exact state `u_d(x, y) = sin(π k x) sin(π k y)` (`main.tex`, line 452). -/
@[expose]
def ex2Sol (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) * x 0) * Real.sin (Real.pi * (k : ℝ) * x 1)

theorem ex2Sol_def (k : ℕ) :
    ex2Sol k = fun x ↦
      Real.sin (Real.pi * (k : ℝ) * x 0) * Real.sin (Real.pi * (k : ℝ) * x 1) := rfl

@[simp]
theorem ex2Sol_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Sol k x = Real.sin (Real.pi * (k : ℝ) * x 0) * Real.sin (Real.pi * (k : ℝ) * x 1) := rfl

/-- Exact prior source `f_p(x, y) = 2 π² k² sin(π k x) sin(π k y) = -Δ u_d(x, y)`
(`main.tex`, line 452). -/
@[expose]
def ex2Prior (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ex2Sol k x

theorem ex2Prior_def (k : ℕ) :
    ex2Prior k = fun x ↦ 2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ex2Sol k x := rfl

@[simp]
theorem ex2Prior_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Prior k x = 2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ex2Sol k x := rfl

/-- `ex2Sol k` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_ex2Sol (k : ℕ) : ContDiff ℝ ⊤ (ex2Sol k) := by
  rw [ex2Sol_def]
  exact (Real.contDiff_sin.comp (contDiff_coord_linear (Real.pi * (k : ℝ)) 0)).mul
    (Real.contDiff_sin.comp (contDiff_coord_linear (Real.pi * (k : ℝ)) 1))

/-- Homogeneous Dirichlet boundary condition `ex2Sol k x = 0` on all four edges of `(0, 1)²`. -/
theorem ex2Sol_dirichlet_boundary (k : ℕ) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) :
    ex2Sol k x = 0 := by
  rcases hx with hx0 | hx0 | hx1 | hx1
  · rw [ex2Sol_apply, hx0]; simp
  · rw [ex2Sol_apply, hx0, mul_one, mul_comm Real.pi (k : ℝ), Real.sin_nat_mul_pi]; simp
  · rw [ex2Sol_apply, hx1]; simp
  · rw [ex2Sol_apply, hx1, mul_one, mul_comm Real.pi (k : ℝ), Real.sin_nat_mul_pi]; simp

/-- Homogeneous Dirichlet boundary condition on `frontier unitSquareBox`. -/
theorem ex2Sol_eq_zero_on_frontier (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier unitSquareBox) : ex2Sol k x = 0 :=
  ex2Sol_dirichlet_boundary k x (mem_frontier_unitSquareBox_imp hx)

/-- The manufactured Example 2 solution `u_d(x, y) = sin(π k x) sin(π k y)` represents an element
of the trace-zero Sobolev space `H2ZeroTraceSpace unitSquareOpens = H²((0, 1)²) ∩ H₀¹((0, 1)²)`
(`main.tex`, lines 115, 209, 452). -/
theorem exists_ex2Sol_mem_h2ZeroTraceSubmodule (k : ℕ) :
    ∃ u : H2ZeroTraceSpace unitSquareOpens,
      (TauCeti.Wkp.value 2 (u : TauCeti.Wkp volume unitSquareOpens 2 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))] ex2Sol k :=
  exists_mem_h2ZeroTraceSubmodule_of_contDiffOn_closure
    isBounded_unitSquareOpens isOpen_univ (subset_univ _)
    ((contDiff_ex2Sol k).of_le (by simp)).contDiffOn
    fun _ hx ↦ ex2Sol_eq_zero_on_frontier k (frontier_unitSquareOpens_subset hx)

/-- First coordinate partial derivative `∂₀ (ex2Sol k) x`. -/
theorem partialDeriv_zero_ex2Sol (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordPartialDeriv 0 (ex2Sol k) x =
      Real.pi * (k : ℝ) * Real.cos (Real.pi * (k : ℝ) * x 0) *
        Real.sin (Real.pi * (k : ℝ) * x 1) := by
  let c := Real.pi * (k : ℝ)
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * y 0)) x :=
    (Real.contDiff_sin.comp (contDiff_coord_linear c 0)).differentiable (by simp) x
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (c * y 1)) x :=
    (Real.contDiff_sin.comp (contDiff_coord_linear c 1)).differentiable (by simp) x
  rw [ex2Sol_def, coordPartialDeriv_fun_mul 0 hd0 hd1,
    partialDeriv_sin_coord c 0 0 x, partialDeriv_sin_coord c 0 1 x]
  simp [c]

/-- For every `k ≥ 1`, `ex2Sol k` has a non-vanishing normal derivative `∂₀ (ex2Sol k) ≠ 0` at
the boundary point `(0, 1 / (2 k)) ∈ ∂((0, 1)²)`, witnessing that `ex2Sol k` lies in
`H²(Ω) ∩ H₀¹(Ω)` rather than the clamped space `W₀^{2,2}(Ω)`. -/
theorem ex2Sol_nonzero_normal_deriv {k : ℕ} (hk : 1 ≤ k) :
    ∃ x ∈ frontier (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))),
      x 0 = 0 ∧ x 1 = 1 / (2 * (k : ℝ)) ∧ coordPartialDeriv 0 (ex2Sol k) x ≠ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let x : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1 / (2 * (k : ℝ))]
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 1 / (2 * (k : ℝ)) := rfl
  have hx1_pos : 0 < x 1 := by rw [hx1]; positivity
  have hx1_lt : x 1 < 1 := by
    rw [hx1, div_lt_one (by positivity)]
    linarith
  have hx_cl : x ∈ closure (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have he0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by
      change Pi.single (M := fun _ ↦ ℝ) (0 : Fin 2) (1 : ℝ) 0 = 1
      simp
    have he1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by
      change Pi.single (M := fun _ ↦ ℝ) (0 : Fin 2) (1 : ℝ) 1 = 0
      simp
    have hsingle_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      rw [← EuclideanSpace.basisFun_apply (Fin 2) ℝ 0]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    refine ⟨x + δ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_, ?_⟩
    · rw [unitSquareOpens_coe, interior_unitSquareBox_eq]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_one,
          hx0, zero_add]
        exact ⟨hδ_pos, hδ_lt_one⟩
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1, mul_zero,
          add_zero]
        exact ⟨hx1_pos, hx1_lt⟩
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le,
        hsingle_norm, mul_one]
      exact hδ_lt_ε
  have hx_not_int : x ∉ interior (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareOpens_coe, interior_interior, interior_unitSquareBox_eq]
    intro hxint
    have h0 := (hxint 0).1
    rw [hx0] at h0
    exact lt_irrefl 0 h0
  refine ⟨x, ⟨hx_cl, hx_not_int⟩, hx0, hx1, ?_⟩
  rw [partialDeriv_zero_ex2Sol, hx0, hx1, mul_zero, Real.cos_zero, mul_one]
  have harg : Real.pi * (k : ℝ) * (1 / (2 * (k : ℝ))) = Real.pi / 2 := by
    field_simp [hkpos.ne']
  rw [harg, Real.sin_pi_div_two, mul_one]
  exact (mul_pos Real.pi_pos hkpos).ne'

/-- Pointwise Laplacian `Δ (ex2Sol k) x = -2 π² k² ex2Sol k x`. -/
theorem laplacian_ex2Sol_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (ex2Sol k) x = -2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ex2Sol k x := by
  let c := Real.pi * (k : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (c * y 0)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (c * y 1)
  have hf : ContDiff ℝ 2 f := (Real.contDiff_sin.comp (contDiff_coord_linear c 0)).of_le (by simp)
  have hg : ContDiff ℝ 2 g := (Real.contDiff_sin.comp (contDiff_coord_linear c 1)).of_le (by simp)
  have hf1 : ∀ y, coordPartialDeriv 1 f y = 0 := fun y ↦ by
    rw [partialDeriv_sin_coord c 1 0 y]; simp
  have hg0 : ∀ y, coordPartialDeriv 0 g y = 0 := fun y ↦ by
    rw [partialDeriv_sin_coord c 0 1 y]; simp
  have hf0_fn : coordPartialDeriv 0 f = fun y ↦ c • Real.cos (c * y 0) := by
    funext y; rw [partialDeriv_sin_coord c 0 0 y]; simp [smul_eq_mul]
  have hg1_fn : coordPartialDeriv 1 g = fun y ↦ c • Real.cos (c * y 1) := by
    funext y; rw [partialDeriv_sin_coord c 1 1 y]; simp [smul_eq_mul]
  have hdc0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y 0)) x :=
    (Real.contDiff_cos.comp (contDiff_coord_linear c 0)).differentiable (by simp) x
  have hdc1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (c * y 1)) x :=
    (Real.contDiff_cos.comp (contDiff_coord_linear c 1)).differentiable (by simp) x
  rw [ex2Sol_def, laplacian_separable_product hf hg hf1 hg0 x, hf0_fn, hg1_fn,
    coordPartialDeriv_const_smul 0 c hdc0,
    coordPartialDeriv_const_smul 1 c hdc1,
    partialDeriv_cos_coord c 0 0 x, partialDeriv_cos_coord c 1 1 x]
  simp only [ite_true, smul_eq_mul]
  dsimp only [f, g, c]
  ring

/-- Exact PDE identity `-Δ (ex2Sol k) x = ex2Prior k x` (`main.tex`, line 452). -/
theorem neg_laplacian_ex2Sol (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (ex2Sol k) x = ex2Prior k x := by
  rw [laplacian_ex2Sol_apply, ex2Prior_apply]; ring

/-- Exact inverse-crime optimality in Example 2 (`main.tex`, lines 84, 217–219, 228–232,
361–364, 452): `(ex2Sol k, ex2Prior k, 0)` annihilates every pointwise residual of `L_2` and
satisfies both the variational (`\eqref{L2var1}`–`\eqref{L2var2}`) and saddle-point
(`\eqref{L2var1Lag}`–`\eqref{L2var3Lag}`) optimality equations for all `β, γ : ℝ`. -/
theorem ex2_exact_optimality (k : ℕ) (β γ : ℝ) (v g μ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (γ ^ 2 * (-Δ (ex2Sol k) x - ex2Prior k x) ^ 2 +
        (ex2Sol k x - ex2Sol k x) ^ 2 +
        β ^ 2 * (ex2Prior k x - ex2Prior k x) ^ 2 = 0) ∧
      (ex2Sol k x * v x + γ ^ 2 * (-Δ (ex2Sol k) x - ex2Prior k x) * (-Δ v x) =
        ex2Sol k x * v x) ∧
      (γ ^ 2 * (-Δ (ex2Sol k) x) * (-g x) + (β ^ 2 + γ ^ 2) * ex2Prior k x * g x =
        β ^ 2 * ex2Prior k x * g x) ∧
      ((ex2Sol k x * v x + (0 : ℝ) * (-Δ v x) = ex2Sol k x * v x) ∧
        (β ^ 2 * ex2Prior k x * g x + (0 : ℝ) * (-g x) = β ^ 2 * ex2Prior k x * g x) ∧
        ((-Δ (ex2Sol k) x - ex2Prior k x) * μ x - (1 / γ ^ 2) * (0 : ℝ) * μ x = 0)) := by
  have hpde := neg_laplacian_ex2Sol k x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpde]; ring
  · rw [hpde]; ring
  · rw [hpde]; ring
  · ring
  · ring
  · rw [hpde]; ring

/-- Coordinate monomial `x ↦ ∏ i, (x i) ^ (α i)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def coordMonomial {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (x i) ^ (α i)

theorem coordMonomial_def {d : ℕ} (α : Fin d → ℕ) :
    coordMonomial α = fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (x i) ^ (α i) := rfl

@[simp]
theorem coordMonomial_apply {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    coordMonomial α x = ∏ i : Fin d, (x i) ^ (α i) := rfl

/-- Tensor-product polynomial space `Q_p(ℝ^d)` of multivariate polynomials of coordinate degree
at most `p` in each variable (`main.tex`, line 452). -/
@[expose]
def tensorPolySpace (d p : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin d → ℕ, (∀ i, α i ≤ p) ∧ f = coordMonomial α}

theorem tensorPolySpace_def (d p : ℕ) :
    tensorPolySpace d p =
      Submodule.span ℝ {f | ∃ α : Fin d → ℕ, (∀ i, α i ≤ p) ∧ f = coordMonomial α} := rfl

/-- Monotonicity of tensor-product polynomial spaces in the coordinate degree bound `p`. -/
theorem tensorPolySpace_mono {d p q : ℕ} (hpq : p ≤ q) :
    tensorPolySpace d p ≤ tensorPolySpace d q := by
  rw [tensorPolySpace_def, tensorPolySpace_def]
  exact Submodule.span_mono fun _ ⟨α, hα, h⟩ ↦ ⟨α, fun i ↦ (hα i).trans hpq, h⟩

private lemma contDiff_coord_pow {d : ℕ} (i : Fin d) (n : ℕ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ n ih => simp only [pow_succ]; exact ih.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_coordMonomial {d : ℕ} (α : Fin d → ℕ) :
    ContDiff ℝ ⊤ (coordMonomial α) := by
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (x i) ^ (α i)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]; exact (contDiff_coord_pow j (α j)).mul ih
  exact hprod Finset.univ

/-- Every polynomial in `tensorPolySpace d p` is smooth (`C^∞`). -/
theorem contDiff_of_mem_tensorPolySpace {d p : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ tensorPolySpace d p) : ContDiff ℝ ⊤ u := by
  rw [tensorPolySpace_def] at hu
  refine Submodule.span_induction ?_ contDiff_const
    (fun _ _ _ _ hf hg ↦ hf.add hg) (fun c _ _ hf ↦ hf.const_smul c) hu
  rintro _ ⟨α, _, rfl⟩; exact contDiff_coordMonomial α

private lemma hasFDerivAt_coord_pow_gen {d : ℕ} (n : ℕ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j) ^ n)
      (((n : ℝ) * (x j) ^ (n - 1)) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, zero_smul]; exact hasFDerivAt_const 1 x
  | succ n ih =>
    have hmul := ih.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j) ^ (n + 1)) =
        fun y ↦ (y j) ^ n * y j := funext fun y ↦ pow_succ (y j) n
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_sub_cancel]
    change (x j) ^ n * (EuclideanSpace.proj (𝕜 := ℝ) j v) +
        x j * ((n : ℝ) * (x j) ^ (n - 1) * (EuclideanSpace.proj (𝕜 := ℝ) j v)) =
      (((n + 1 : ℕ) : ℝ) * (x j) ^ n) * (EuclideanSpace.proj (𝕜 := ℝ) j v)
    cases n with
    | zero => simp
    | succ m => simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring

private lemma partialDeriv_coord_pow_gen {d : ℕ} (n : ℕ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j) ^ n) x =
      if i = j then (n : ℝ) * (x j) ^ (n - 1) else 0 := by
  rw [coordPartialDeriv_apply, (hasFDerivAt_coord_pow_gen n j x).fderiv, smul_apply, smul_eq_mul]
  change (n : ℝ) * (x j) ^ (n - 1) * (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j) = _
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma differentiableAt_finset_coord_pow {d : ℕ} (α : Fin d → ℕ) (s : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ s, (y j) ^ (α j)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const 1
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact ((contDiff_coord_pow j (α j)).differentiable (by simp) x).fun_mul ih

private lemma partialDeriv_finset_coord_pow_of_not_mem {d : ℕ} (α : Fin d → ℕ)
    {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ s, (y j) ^ (α j)) x =
      0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, coordPartialDeriv_const]
  | @insert j s hj ih =>
    have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j s)
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    simp_rw [Finset.prod_insert hj]
    rw [coordPartialDeriv_fun_mul i
        ((contDiff_coord_pow j (α j)).differentiable (by simp) x)
        (differentiableAt_finset_coord_pow α s x),
      partialDeriv_coord_pow_gen (α j) i j x, ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
      ih his]
    ring

private lemma partialDeriv_coordMonomial {d : ℕ} (i : Fin d) (α : Fin d → ℕ) :
    coordPartialDeriv i (coordMonomial α) =
      (α i : ℝ) • coordMonomial (Function.update α i (α i - 1)) := by
  funext x
  have hsplit : coordMonomial α =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        (y i) ^ (α i) * ∏ j ∈ Finset.univ.erase i, (y j) ^ (α j) := by
    funext y; rw [coordMonomial_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [hsplit, coordPartialDeriv_fun_mul i
      ((contDiff_coord_pow i (α i)).differentiable (by simp) x)
      (differentiableAt_finset_coord_pow α (Finset.univ.erase i) x),
    partialDeriv_coord_pow_gen (α i) i i x,
    partialDeriv_finset_coord_pow_of_not_mem α (Finset.notMem_erase i Finset.univ) x]
  simp only [ite_true, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, coordMonomial_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hprod_eq : ∏ j ∈ Finset.univ.erase i, (x j) ^ (Function.update α i (α i - 1) j) =
      ∏ j ∈ Finset.univ.erase i, (x j) ^ (α j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod_eq]; ring

private lemma laplacian_coordMonomial {d : ℕ} (α : Fin d → ℕ) :
    Δ (coordMonomial α) =
      ∑ i : Fin d, ((α i : ℝ) * ((α i - 1 : ℕ) : ℝ)) •
        coordMonomial (Function.update α i (α i - 2)) := by
  funext x
  have hcd : ContDiffAt ℝ 2 (coordMonomial α) x :=
    ((contDiff_coordMonomial α).of_le (by simp)).contDiffAt
  rw [laplacian_eq_sum_coordPartialDeriv hcd, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_coordMonomial i α]
  change coordPartialDeriv i
      (fun y ↦ (α i : ℝ) • coordMonomial (Function.update α i (α i - 1)) y) x = _
  rw [coordPartialDeriv_const_smul i (α i : ℝ)
      ((contDiff_coordMonomial _).differentiable (by simp) x),
    partialDeriv_coordMonomial i (Function.update α i (α i - 1)),
    Function.update_self, Function.update_idem, Nat.sub_sub]
  simp [smul_eq_mul, mul_assoc]

private lemma laplacian_mem_tensorPolySpace_of_update {d p q : ℕ}
    (hupd : ∀ (α : Fin d → ℕ), (∀ j, α j ≤ p) → ∀ i j, Function.update α i (α i - 2) j ≤ q)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ tensorPolySpace d p) :
    Δ u ∈ tensorPolySpace d q ∧ -Δ u ∈ tensorPolySpace d q := by
  suffices h : Δ u ∈ tensorPolySpace d q from ⟨h, (tensorPolySpace d q).neg_mem h⟩
  rw [tensorPolySpace_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨α, hα, rfl⟩
    rw [laplacian_coordMonomial]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Function.update α i (α i - 2), hupd α hα i, rfl⟩)
  · have h0 : Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := laplacian_const
    rw [h0]; exact (tensorPolySpace d q).zero_mem
  · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂
    have hcd₁ : ContDiff ℝ 2 u₁ := (contDiff_of_mem_tensorPolySpace hu₁).of_le (by simp)
    have hcd₂ : ContDiff ℝ 2 u₂ := (contDiff_of_mem_tensorPolySpace hu₂).of_le (by simp)
    have hadd : Δ (u₁ + u₂) = Δ u₁ + Δ u₂ :=
      funext fun x ↦ ContDiffAt.laplacian_add hcd₁.contDiffAt hcd₂.contDiffAt
    rw [hadd]; exact (tensorPolySpace d q).add_mem ih₁ ih₂
  · intro c u₁ hu₁ ih₁
    have hcd₁ : ContDiff ℝ 2 u₁ := (contDiff_of_mem_tensorPolySpace hu₁).of_le (by simp)
    have hsmul : Δ (c • u₁) = c • Δ u₁ :=
      funext fun x ↦ laplacian_const_smul_apply c hcd₁.contDiffAt
    rw [hsmul]; exact (tensorPolySpace d q).smul_mem c ih₁

/-- Discrete Laplacian containment `-Δ Q_p(ℝ^d) ⊆ Q_p(ℝ^d)` (`main.tex`, line 452). -/
theorem polynomial_laplacian_containment {d p : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ tensorPolySpace d p) :
    Δ u ∈ tensorPolySpace d p ∧ -Δ u ∈ tensorPolySpace d p :=
  laplacian_mem_tensorPolySpace_of_update (fun α hα i j ↦ by
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; exact (Nat.sub_le _ 2).trans (hα j)
    · rw [Function.update_of_ne hji]; exact hα j) hu

/-- In one dimension (`d = 1`), `Δ` maps degree `≤ p` into degree `≤ p - 2`
(`main.tex`, line 452). -/
theorem polynomial_laplacian_containment_oneD {p : ℕ} {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : u ∈ tensorPolySpace 1 p) :
    Δ u ∈ tensorPolySpace 1 (p - 2) ∧ -Δ u ∈ tensorPolySpace 1 (p - 2) :=
  laplacian_mem_tensorPolySpace_of_update (fun α hα i j ↦ by
    fin_cases i; fin_cases j; rw [Function.update_self]; exact Nat.sub_le_sub_right (hα 0) 2) hu

end Example2

/-! ### 5. Example 3: Shallow `tanh` Neural Networks and `tanh''` Compatibility -/

section Example3

/-- Second derivative activation function `tanh''(t) = 2 tanh(t)³ - 2 tanh(t)`
(`main.tex`, Table 5 caption, line 525). -/
@[expose]
def tanhSecondDeriv (t : ℝ) : ℝ := 2 * Real.tanh t ^ 3 - 2 * Real.tanh t

theorem tanhSecondDeriv_def :
    tanhSecondDeriv = fun t ↦ 2 * Real.tanh t ^ 3 - 2 * Real.tanh t := rfl

@[simp]
theorem tanhSecondDeriv_apply (t : ℝ) :
    tanhSecondDeriv t = 2 * Real.tanh t ^ 3 - 2 * Real.tanh t := rfl

/-- Shallow single-hidden-layer neural network of width `n` with general activation `σ : ℝ → ℝ`
(`main.tex`, lines 506, 525). -/
@[expose]
def shallowNet {d n : ℕ} (σ : ℝ → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, a i * σ (⟪w i, x⟫_ℝ + b i)) + c

theorem shallowNet_def {d n : ℕ} (σ : ℝ → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ) :
    shallowNet σ a w b c = fun x ↦ (∑ i : Fin n, a i * σ (⟪w i, x⟫_ℝ + b i)) + c := rfl

@[simp]
theorem shallowNet_apply {d n : ℕ} (σ : ℝ → ℝ) (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    shallowNet σ a w b c x = (∑ i : Fin n, a i * σ (⟪w i, x⟫_ℝ + b i)) + c := rfl

/-- Shallow `tanh` neural network `u_θ(x) = ∑_{i=1}^n a_i tanh(w_i · x + b_i) + c`
(`main.tex`, line 506). -/
@[expose]
def shallowTanhNet {d n : ℕ} (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, a i * Real.tanh (⟪w i, x⟫_ℝ + b i)) + c

theorem shallowTanhNet_def {d n : ℕ} (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ) :
    shallowTanhNet a w b c = fun x ↦ (∑ i : Fin n, a i * Real.tanh (⟪w i, x⟫_ℝ + b i)) + c := rfl

@[simp]
theorem shallowTanhNet_apply {d n : ℕ} (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    shallowTanhNet a w b c x = (∑ i : Fin n, a i * Real.tanh (⟪w i, x⟫_ℝ + b i)) + c := rfl

/-- `shallowTanhNet` is `shallowNet Real.tanh`. -/
theorem shallowTanhNet_eq_shallowNet {d n : ℕ} (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ) :
    shallowTanhNet a w b c = shallowNet Real.tanh a w b c := rfl

/-- First derivative of `Real.tanh`: `(d/dt) tanh(t) = 1 - tanh(t)²`. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [Real.tanh_eq_sinh_div_cosh, hfun]
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh_ne using 1
  have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  field_simp [hcosh_ne]

/-- Second derivative of `Real.tanh`: `(d/dt)(1 - tanh(t)²) = 2 tanh(t)³ - 2 tanh(t)`
(`main.tex`, line 525). -/
theorem hasDerivAt_tanh_deriv (t : ℝ) :
    HasDerivAt (fun s ↦ 1 - Real.tanh s ^ 2) (tanhSecondDeriv t) t := by
  have hsq : HasDerivAt (fun s ↦ Real.tanh s ^ 2)
      ((1 - Real.tanh t ^ 2) * Real.tanh t + Real.tanh t * (1 - Real.tanh t ^ 2)) t := by
    simpa only [sq] using (hasDerivAt_tanh t).fun_mul (hasDerivAt_tanh t)
  convert (hasDerivAt_const t (1 : ℝ)).sub hsq using 1
  rw [tanhSecondDeriv_apply]; ring

/-- `Real.tanh` is smooth (`C^∞`). -/
theorem contDiff_tanh : ContDiff ℝ ⊤ Real.tanh := by
  have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]; exact Real.contDiff_sinh.div Real.contDiff_cosh fun s ↦ (Real.cosh_pos s).ne'

private lemma contDiff_affine_inner {d : ℕ} (w₀ : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w₀, x⟫_ℝ + b₀) :=
  ((innerSL ℝ w₀).contDiff).add contDiff_const

/-- Every shallow `tanh` neural network is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_shallowTanhNet {d n : ℕ} (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ) :
    ContDiff ℝ ⊤ (shallowTanhNet a w b c) := by
  rw [shallowTanhNet_def]
  exact (ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_tanh.comp (contDiff_affine_inner (w i) (b i)))).add
    contDiff_const

private lemma partialDeriv_affine_inner {d : ℕ} (w₀ : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w₀, y⟫_ℝ + b₀) x =
      w₀ i := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w₀, y⟫_ℝ + b₀) =
      fun y ↦ (innerSL ℝ w₀) y + b₀ := rfl
  rw [hfun,
    coordPartialDeriv_add i (innerSL ℝ w₀).differentiableAt (differentiableAt_const b₀),
    coordPartialDeriv_clm, coordPartialDeriv_const, add_zero, innerSL_apply_apply]
  simpa only [conj_trivial, one_mul] using
    EuclideanSpace.inner_single_right (𝕜 := ℝ) (ι := Fin d) i (1 : ℝ) w₀

/-- Laplacian of a single `tanh` ridge neuron:
`Δ (fun y ↦ tanh(⟪w₀, y⟫ + b₀)) x = ‖w₀‖² tanh''(⟪w₀, x⟫ + b₀)`. -/
theorem laplacian_tanh_neuron {d : ℕ} (w₀ : EuclideanSpace ℝ (Fin d)) (b₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.tanh (⟪w₀, y⟫_ℝ + b₀)) x =
      ‖w₀‖ ^ 2 * tanhSecondDeriv (⟪w₀, x⟫_ℝ + b₀) := by
  let z : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ⟪w₀, y⟫_ℝ + b₀
  have hz_cd : ContDiff ℝ ⊤ z := contDiff_affine_inner w₀ b₀
  have hneuron_cd : ContDiff ℝ ⊤ (fun y ↦ Real.tanh (z y)) := contDiff_tanh.comp hz_cd
  have h1 : ∀ i : Fin d,
      coordPartialDeriv i (fun y ↦ Real.tanh (z y)) =
        fun y ↦ (w₀ i) • (1 - Real.tanh (z y) ^ 2) := fun i ↦ funext fun y ↦ by
    have hcomp : HasFDerivAt (fun s ↦ Real.tanh (z s))
        ((1 - Real.tanh (z y) ^ 2) • fderiv ℝ z y) y :=
      (hasDerivAt_tanh (z y)).comp_hasFDerivAt y (hz_cd.differentiable (by simp) y).hasFDerivAt
    rw [coordPartialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul]
    change (1 - Real.tanh (z y) ^ 2) * coordPartialDeriv i z y = _
    rw [partialDeriv_affine_inner w₀ b₀ i y, smul_eq_mul, mul_comm]
  have hsec_fderiv : HasFDerivAt (fun y ↦ 1 - Real.tanh (z y) ^ 2)
      (tanhSecondDeriv (z x) • fderiv ℝ z x) x :=
    (hasDerivAt_tanh_deriv (z x)).comp_hasFDerivAt x
      (hz_cd.differentiable (by simp) x).hasFDerivAt
  rw [laplacian_eq_sum_coordPartialDeriv (hneuron_cd.of_le (by simp)).contDiffAt]
  have hterm : ∀ i : Fin d,
      coordPartialDeriv i (coordPartialDeriv i (fun y ↦ Real.tanh (z y))) x =
        (w₀ i) ^ 2 * tanhSecondDeriv (z x) := fun i ↦ by
    rw [h1 i, coordPartialDeriv_const_smul i (w₀ i) hsec_fderiv.differentiableAt,
      coordPartialDeriv_apply, hsec_fderiv.fderiv, smul_apply, smul_eq_mul, smul_eq_mul]
    change w₀ i * (tanhSecondDeriv (z x) * coordPartialDeriv i z x) = _
    rw [partialDeriv_affine_inner w₀ b₀ i x]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Exact Laplacian formula for a width-`n` shallow `tanh` neural network (`main.tex`,
lines 506–508, 525). -/
theorem laplacian_shallowTanhNet {d n : ℕ} (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (shallowTanhNet a w b c) x =
      ∑ i : Fin n, (a i * ‖w i‖ ^ 2) * tanhSecondDeriv (⟪w i, x⟫_ℝ + b i) := by
  have hneuron_cd : ∀ i : Fin n,
      ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.tanh (⟪w i, y⟫_ℝ + b i)) := fun i ↦
    (contDiff_tanh.comp (contDiff_affine_inner (w i) (b i))).of_le (by simp)
  have hterm_cd : ∀ i : Fin n,
      ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ a i * Real.tanh (⟪w i, y⟫_ℝ + b i)) :=
    fun i ↦ contDiff_const.mul (hneuron_cd i)
  have hsum_cd : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin n, a i * Real.tanh (⟪w i, y⟫_ℝ + b i)) :=
    ContDiff.sum fun i _ ↦ hterm_cd i
  have hadd : Δ (shallowTanhNet a w b c) x =
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin n, a i * Real.tanh (⟪w i, y⟫_ℝ + b i)) x +
        Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x :=
    ContDiffAt.laplacian_add hsum_cd.contDiffAt contDiff_const.contDiffAt
  have hconst : Δ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by rw [laplacian_const]; rfl
  rw [hadd, hconst, add_zero]
  have hsum_lap : ∀ (s : Finset (Fin n)),
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, a i * Real.tanh (⟪w i, y⟫_ℝ + b i)) x =
        ∑ i ∈ s, Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ a i * Real.tanh (⟪w i, y⟫_ℝ + b i)) x := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rw [laplacian_const]; rfl
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      have hs_cd : ContDiffAt ℝ 2
          (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, a i * Real.tanh (⟪w i, y⟫_ℝ + b i)) x :=
        (ContDiff.sum fun i _ ↦ hterm_cd i).contDiffAt
      change Δ ((fun y : EuclideanSpace ℝ (Fin d) ↦ a j * Real.tanh (⟪w j, y⟫_ℝ + b j)) +
          fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, a i * Real.tanh (⟪w i, y⟫_ℝ + b i)) x = _
      rw [ContDiffAt.laplacian_add (hterm_cd j).contDiffAt hs_cd, ih]
  rw [hsum_lap Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [laplacian_const_smul_apply (a i) (hneuron_cd i).contDiffAt,
    laplacian_tanh_neuron (w i) (b i) x]
  ring

/-- Exact neural-network representation `-Δ u_θ ∈ G_{β,h}` (`main.tex`, lines 359, 508, 525):
`-Δ (shallowTanhNet a w b c)` is realized as a width-`n` shallow network with activation
`tanh'' = 2 tanh³ - 2 tanh`. -/
theorem neg_laplacian_shallowTanhNet_eq_shallowNet {d n : ℕ} (a : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (c : ℝ) :
    (fun x ↦ -Δ (shallowTanhNet a w b c) x) =
      shallowNet tanhSecondDeriv (fun i ↦ -(a i * ‖w i‖ ^ 2)) w b 0 := by
  funext x
  rw [laplacian_shallowTanhNet, shallowNet_apply, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Example3

end Papers.arxiv_2312_03496

end
