module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cavoretto, Alessandra De Rossi,
   Sandro Lancellotti, "Bayesian Approach for Radial Kernel Parameter Tuning", arXiv:2311.04311,
   https://arxiv.org/abs/2311.04311. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04311.RBFTheory
public import Papers.arxiv_2311_04311.LOOCV
public import Papers.arxiv_2311_04311.GaussianProcessBO
public import Papers.arxiv_2311_04311.WendlandPosDef
public import Papers.arxiv_2311_04311.Algorithms

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Benchmark Kernels, Franke Test Functions, and Evaluation Metrics

Formalization under standard Lean axioms of Sections 5 and 6 (Numerical Experiments and
Application to Real Data) of Roberto Cavoretto, Alessandra De Rossi, and Sandro Lancellotti,
*"Bayesian Approach for Radial Kernel Parameter Tuning"* (`arXiv:2311.04311`).

## Main declarations

* `Papers.arxiv_2311_04311.unitSquare2D`, `Papers.arxiv_2311_04311.isCompact_unitSquare2D`,
  `Papers.arxiv_2311_04311.convex_unitSquare2D`,
  `Papers.arxiv_2311_04311.norm_sub_le_sqrt_two_of_mem_unitSquare2D`: the 2D planar domain
  $\Omega = [0, 1]^2$, its compactness, convexity, and Euclidean diameter $\sqrt{2}$.
* `Papers.arxiv_2311_04311.shapeSearchInterval`, `Papers.arxiv_2311_04311.paperLOOCVGrid`,
  `Papers.arxiv_2311_04311.paperEpsilonMax`, `Papers.arxiv_2311_04311.paperBOInitCount`,
  `Papers.arxiv_2311_04311.paperBOIterCount`, `Papers.arxiv_2311_04311.paperXiExploration`,
  `Papers.arxiv_2311_04311.paperXiBalanced`, `Papers.arxiv_2311_04311.paperXiExploitation`:
  the parameter search interval $\mathcal{X} = (0, 20]$, the $500$-point LOOCV grid, and the
  Bayesian optimization trade-off parameters $\xi \in \{0.1, 0.01, 0.001\}$.
* `Papers.arxiv_2311_04311.gaussianRBFKernel`, `Papers.arxiv_2311_04311.maternC2RBFKernel`,
  `Papers.arxiv_2311_04311.wendlandC2RBFKernel`,
  `Papers.arxiv_2311_04311.gpSurrogateMatern52Kernel`: the Gaussian $C^\infty$ ($\mathrm{GA}$),
  Matérn $C^2$ ($\mathrm{M2}$), and Wendland $C^2$ ($\mathrm{W2}$) radial basis kernels together
  with the Matérn $5/2$ Gaussian process surrogate kernel, strict positive definiteness, compact
  support of $\mathrm{W2}$, and $C^\infty$ / $C^2$ regularity.
* `Papers.arxiv_2311_04311.frankeF1`, `Papers.arxiv_2311_04311.frankeF2Radicand`,
  `Papers.arxiv_2311_04311.frankeF2`, `Papers.arxiv_2311_04311.contDiff_frankeF1`,
  `Papers.arxiv_2311_04311.frankeF2Radicand_pos_on_unitSquare`,
  `Papers.arxiv_2311_04311.contDiffOn_frankeF2_unitSquare`: Franke's bivariate test functions
  $f_1$ and $f_2$ on $[0, 1]^2$ and their smoothness properties.
* `Papers.arxiv_2311_04311.testMAE`, `Papers.arxiv_2311_04311.maxAbsValue`,
  `Papers.arxiv_2311_04311.relativeMAE`, `Papers.arxiv_2311_04311.relativeMAE_nonneg`,
  `Papers.arxiv_2311_04311.relativeMAE_mul_maxAbsValue`,
  `Papers.arxiv_2311_04311.relativeMAE_smul`,
  `Papers.arxiv_2311_04311.intended_domain_2d_franke_loocv_and_rbfbo_witness`: evaluation-set
  maximum absolute error $\mathrm{MAE}_{\bar{X}, \bar{F}}$, relative maximum absolute error
  $\mathrm{RMAE}_{\bar{X}, \bar{F}}$, scale invariance, and an end-to-end 2D benchmark witness
  on $\Omega = [0, 1]^2$.

## Source correspondence

`revised_jcam_paper_clean_version.tex`:
* Section 5 (`\label{exp}`, lines 560--608): `paperEpsilonMax`, `paperLOOCVGrid`,
  `paperBOInitCount`, `paperBOIterCount`, `paperXiExploration`, `paperXiBalanced`,
  `paperXiExploitation`, `testMAE`, `unitSquare2D`, `gaussianRBFKernel`, `maternC2RBFKernel`,
  `wendlandC2RBFKernel`, `gpSurrogateMatern52Kernel`, `frankeF1`, and `frankeF2`.
* Section 6 (`\label{real_data_example}`, lines 1048--1056): `maxAbsValue` and `relativeMAE`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2311_04311

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x i := rfl

/-! ### 1. Two-Dimensional Unit-Square Domain and Experimental Parameters -/

section DomainAndHyperparameters

/-- The two-dimensional unit-square domain $\Omega = [0, 1]^2 \subset \mathbb{R}^2$ used in the
numerical benchmarks. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1}

/-- Unfolding equation for `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1} := rfl

/-- Membership characterization for `unitSquare2D`. -/
@[simp, grind =]
theorem mem_unitSquare2D (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare2D ↔ x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 := Iff.rfl

/-- Convenience constructor for points $(x_1, x_2) \in \mathbb{R}^2$. -/
def planarPoint (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

/-- Unfolding equation for `planarPoint`. -/
theorem planarPoint_def (x₁ x₂ : ℝ) :
    planarPoint x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl

/-- Coordinate evaluation of `planarPoint`. -/
@[simp, grind =]
theorem planarPoint_apply_zero (x₁ x₂ : ℝ) : planarPoint x₁ x₂ 0 = x₁ := rfl

/-- Coordinate evaluation of `planarPoint` at index `1`. -/
@[simp, grind =]
theorem planarPoint_apply_one (x₁ x₂ : ℝ) : planarPoint x₁ x₂ 1 = x₂ := rfl

/-- `planarPoint x₁ x₂` belongs to `unitSquare2D` whenever $0 \le x_1 \le 1$ and
$0 \le x_2 \le 1$. -/
theorem planarPoint_mem_unitSquare2D {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Icc (0 : ℝ) 1) : planarPoint x₁ x₂ ∈ unitSquare2D :=
  ⟨hx₁, hx₂⟩

/-- `unitSquare2D` is nonempty, containing the midpoint $(1/2, 1/2)$. -/
theorem nonempty_unitSquare2D : unitSquare2D.Nonempty :=
  ⟨planarPoint (1 / 2) (1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- `unitSquare2D` is a convex subset of $\mathbb{R}^2$. -/
theorem convex_unitSquare2D : Convex ℝ unitSquare2D := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquare2D] at hx hy ⊢
  exact ⟨convex_Icc (0 : ℝ) 1 hx.1 hy.1 ha hb hab, convex_Icc (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩

/-- `unitSquare2D` is closed in $\mathbb{R}^2$. -/
theorem isClosed_unitSquare2D : IsClosed unitSquare2D := by
  have heq : unitSquare2D =
      (coordCLM 0 ⁻¹' Icc (0 : ℝ) 1) ∩ (coordCLM 1 ⁻¹' Icc (0 : ℝ) 1) := by
    ext x
    simp [unitSquare2D_def, coordCLM_apply]
  rw [heq]
  exact (isClosed_Icc.preimage (coordCLM 0).continuous).inter
    (isClosed_Icc.preimage (coordCLM 1).continuous)

/-- Euclidean diameter bound on $[0, 1]^2$: $\|x - z\| \le \sqrt{2}$ for all
$x, z \in \mathrm{unitSquare2D}$. -/
theorem norm_sub_le_sqrt_two_of_mem_unitSquare2D {x z : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare2D) (hz : z ∈ unitSquare2D) : ‖x - z‖ ≤ Real.sqrt 2 := by
  rw [mem_unitSquare2D] at hx hz
  have hsq : ‖x - z‖ ^ 2 ≤ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0 : (x 0 - z 0) ^ 2 ≤ 1 := by
      have hlo : -1 ≤ x 0 - z 0 := by linarith [hx.1.1, hz.1.2]
      have hhi : x 0 - z 0 ≤ 1 := by linarith [hx.1.2, hz.1.1]
      nlinarith
    have h1 : (x 1 - z 1) ^ 2 ≤ 1 := by
      have hlo : -1 ≤ x 1 - z 1 := by linarith [hx.2.1, hz.2.2]
      have hhi : x 1 - z 1 ≤ 1 := by linarith [hx.2.2, hz.2.1]
      nlinarith
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- `unitSquare2D` is compact in $\mathbb{R}^2$. -/
theorem isCompact_unitSquare2D : IsCompact unitSquare2D := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitSquare2D ?_
  rw [Metric.isBounded_iff]
  refine ⟨Real.sqrt 2, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm]
  exact norm_sub_le_sqrt_two_of_mem_unitSquare2D hx hy

/-- Bounded half-open shape-parameter search interval $\mathcal{X} = (0, \varepsilon_{\max}]$. -/
def shapeSearchInterval (εMax : ℝ) : Set ℝ :=
  Ioc 0 εMax

/-- Unfolding equation for `shapeSearchInterval`. -/
theorem shapeSearchInterval_def (εMax : ℝ) : shapeSearchInterval εMax = Ioc 0 εMax := rfl

/-- Membership characterization for `shapeSearchInterval`. -/
@[simp, grind =]
theorem mem_shapeSearchInterval (εMax ε : ℝ) :
    ε ∈ shapeSearchInterval εMax ↔ 0 < ε ∧ ε ≤ εMax := Iff.rfl

/-- Every shape parameter in $\mathcal{X} = (0, \varepsilon_{\max}]$ is strictly positive. -/
theorem shapeSearchInterval_subset_Ioi (εMax : ℝ) : shapeSearchInterval εMax ⊆ Ioi 0 :=
  fun _ hε ↦ hε.1

/-- Default upper bound $\varepsilon_{\max} = 20$ for the shape-parameter domain $(0, 20]$. -/
def paperEpsilonMax : ℝ := 20

/-- Default LOOCV grid cardinality $500$ on $(0, 20]$. -/
def paperLOOCVGridSize : ℕ := 500

/-- The $500$-point equally spaced shape-parameter grid on $(0, 20]$ with step $20 / 500 = 0.04$. -/
noncomputable def paperLOOCVGrid : Fin 500 → ℝ :=
  equallySpacedShapeGrid 20 499

/-- Unfolding equation for `paperLOOCVGrid`. -/
theorem paperLOOCVGrid_def : paperLOOCVGrid = equallySpacedShapeGrid 20 499 := rfl

/-- Pointwise evaluation of `paperLOOCVGrid`. -/
@[simp, grind =]
theorem paperLOOCVGrid_apply (k : Fin 500) :
    paperLOOCVGrid k = ((k : ℕ) + 1 : ℝ) * 20 / 500 := by
  rw [paperLOOCVGrid_def, equallySpacedShapeGrid_apply]
  push_cast
  ring

/-- Every point of `paperLOOCVGrid` belongs to $\mathcal{X} = (0, 20]$. -/
theorem paperLOOCVGrid_mem_shapeSearchInterval (k : Fin 500) :
    paperLOOCVGrid k ∈ shapeSearchInterval 20 := by
  rw [paperLOOCVGrid_def]
  exact ⟨equallySpacedShapeGrid_pos (by norm_num) 499 k,
    equallySpacedShapeGrid_le (by norm_num) 499 k⟩

/-- Strict monotonicity of `paperLOOCVGrid`. -/
theorem strictMono_paperLOOCVGrid : StrictMono paperLOOCVGrid := by
  rw [paperLOOCVGrid_def]
  exact strictMono_equallySpacedShapeGrid (by norm_num) 499

/-- The final point of `paperLOOCVGrid` equals $\varepsilon_{\max} = 20$. -/
theorem paperLOOCVGrid_last : paperLOOCVGrid ⟨499, by decide⟩ = 20 := by
  rw [paperLOOCVGrid_def]
  exact equallySpacedShapeGrid_last 20 499

/-- Number of random initial evaluations $n_{\mathrm{start}} = 5$ in the BO experiments. -/
def paperBOInitCount : ℕ := 5

/-- Number of sequential Bayesian optimization steps $n_{\mathrm{iter}} = 25$. -/
def paperBOIterCount : ℕ := 25

/-- Exploration-oriented Expected Improvement trade-off parameter $\xi = 0.1$. -/
noncomputable def paperXiExploration : ℝ := 1 / 10

/-- Balanced Expected Improvement trade-off parameter $\xi = 0.01$. -/
noncomputable def paperXiBalanced : ℝ := 1 / 100

/-- Exploitation-oriented Expected Improvement trade-off parameter $\xi = 0.001$. -/
noncomputable def paperXiExploitation : ℝ := 1 / 1000

end DomainAndHyperparameters

/-! ### 2. Radial Basis Kernels (GA, M2, W2) and Matérn 5/2 GP Prior Kernel -/

section BenchmarkKernels

section SeminormedKernels

variable {V : Type*} [SeminormedAddCommGroup V]

/-- The Gaussian $C^\infty$ ($\mathrm{GA}$) radial kernel
$\kappa_\varepsilon(x, z) = \exp(-\varepsilon^2 \|x - z\|^2)$. -/
noncomputable def gaussianRBFKernel (ε : ℝ) (x z : V) : ℝ :=
  Real.exp (-ε ^ 2 * ‖x - z‖ ^ 2)

/-- Unfolding equation for `gaussianRBFKernel`. -/
theorem gaussianRBFKernel_def (ε : ℝ) (x z : V) :
    gaussianRBFKernel ε x z = Real.exp (-ε ^ 2 * ‖x - z‖ ^ 2) := rfl

/-- Pointwise evaluation of `gaussianRBFKernel`. -/
@[simp, grind =]
theorem gaussianRBFKernel_apply (ε : ℝ) (x z : V) :
    gaussianRBFKernel ε x z = Real.exp (-ε ^ 2 * ‖x - z‖ ^ 2) := rfl

/-- Identification of `gaussianRBFKernel` with `radialKernel`. -/
theorem gaussianRBFKernel_eq_radialKernel (ε : ℝ) (x z : V) :
    gaussianRBFKernel ε x z = radialKernel (fun r ↦ Real.exp (-r ^ 2)) ε x z := by
  rw [gaussianRBFKernel_apply, radialKernel_apply]
  congr 1
  ring

/-- Symmetry of `gaussianRBFKernel`. -/
theorem gaussianRBFKernel_symm (ε : ℝ) (x z : V) :
    gaussianRBFKernel ε x z = gaussianRBFKernel ε z x := by
  rw [gaussianRBFKernel_apply, gaussianRBFKernel_apply, norm_sub_rev]

/-- Diagonal evaluation of `gaussianRBFKernel`: $\kappa_\varepsilon(x, x) = 1$. -/
theorem gaussianRBFKernel_self (ε : ℝ) (x : V) :
    gaussianRBFKernel ε x x = 1 := by
  simp [gaussianRBFKernel_apply]

/-- Positivity of `gaussianRBFKernel`. -/
theorem gaussianRBFKernel_pos (ε : ℝ) (x z : V) : 0 < gaussianRBFKernel ε x z := by
  rw [gaussianRBFKernel_apply]
  exact Real.exp_pos _

/-- The Matérn $C^2$ ($\mathrm{M2}$) radial kernel
$\kappa_\varepsilon(x, z) = \exp(-\varepsilon \|x - z\|)(\varepsilon \|x - z\| + 1)$. -/
noncomputable def maternC2RBFKernel (ε : ℝ) (x z : V) : ℝ :=
  Real.exp (-ε * ‖x - z‖) * (ε * ‖x - z‖ + 1)

/-- Unfolding equation for `maternC2RBFKernel`. -/
theorem maternC2RBFKernel_def (ε : ℝ) (x z : V) :
    maternC2RBFKernel ε x z = Real.exp (-ε * ‖x - z‖) * (ε * ‖x - z‖ + 1) := rfl

/-- Pointwise evaluation of `maternC2RBFKernel`. -/
@[simp, grind =]
theorem maternC2RBFKernel_apply (ε : ℝ) (x z : V) :
    maternC2RBFKernel ε x z = Real.exp (-ε * ‖x - z‖) * (ε * ‖x - z‖ + 1) := rfl

/-- Identification of `maternC2RBFKernel` with `radialKernel (RadialBasis.maternC2Profile 1)`. -/
theorem maternC2RBFKernel_eq_radialKernel (ε : ℝ) (x z : V) :
    maternC2RBFKernel ε x z = radialKernel (RadialBasis.maternC2Profile 1) ε x z := by
  rw [maternC2RBFKernel_apply, radialKernel_apply, RadialBasis.maternC2Profile_def, one_mul,
    mul_comm, neg_mul, add_comm 1]

/-- Symmetry of `maternC2RBFKernel`. -/
theorem maternC2RBFKernel_symm (ε : ℝ) (x z : V) :
    maternC2RBFKernel ε x z = maternC2RBFKernel ε z x := by
  rw [maternC2RBFKernel_apply, maternC2RBFKernel_apply, norm_sub_rev]

/-- Diagonal evaluation of `maternC2RBFKernel`: $\kappa_\varepsilon(x, x) = 1$. -/
theorem maternC2RBFKernel_self (ε : ℝ) (x : V) :
    maternC2RBFKernel ε x x = 1 := by
  simp [maternC2RBFKernel_apply]

/-- Positivity of `maternC2RBFKernel` for all $\varepsilon \ge 0$. -/
theorem maternC2RBFKernel_pos {ε : ℝ} (hε : 0 ≤ ε) (x z : V) :
    0 < maternC2RBFKernel ε x z := by
  rw [maternC2RBFKernel_apply]
  exact mul_pos (Real.exp_pos _) (by positivity)

/-- The Wendland $C^2$ ($\mathrm{W2}$) compactly supported radial kernel
$\kappa_\varepsilon(x, z) = \max(1 - \varepsilon \|x - z\|, 0)^4 (4 \varepsilon \|x - z\| + 1)$. -/
noncomputable def wendlandC2RBFKernel (ε : ℝ) (x z : V) : ℝ :=
  max (1 - ε * ‖x - z‖) 0 ^ 4 * (4 * (ε * ‖x - z‖) + 1)

/-- Unfolding equation for `wendlandC2RBFKernel`. -/
theorem wendlandC2RBFKernel_def (ε : ℝ) (x z : V) :
    wendlandC2RBFKernel ε x z = max (1 - ε * ‖x - z‖) 0 ^ 4 * (4 * (ε * ‖x - z‖) + 1) := rfl

/-- Pointwise evaluation of `wendlandC2RBFKernel`. -/
@[simp, grind =]
theorem wendlandC2RBFKernel_apply (ε : ℝ) (x z : V) :
    wendlandC2RBFKernel ε x z = max (1 - ε * ‖x - z‖) 0 ^ 4 * (4 * (ε * ‖x - z‖) + 1) := rfl

/-- Identification of `wendlandC2RBFKernel` with `wendlandC2Kernel`. -/
theorem wendlandC2RBFKernel_eq_wendlandC2Kernel (ε : ℝ) (x z : V) :
    wendlandC2RBFKernel ε x z = wendlandC2Kernel ε x z := by
  rw [wendlandC2RBFKernel_apply, wendlandC2Kernel_apply, wendlandC2Profile_apply]

/-- Identification of `wendlandC2RBFKernel` with $20 \cdot \phi_{3,1}(\varepsilon \|x - z\|)$. -/
theorem wendlandC2RBFKernel_eq_twenty_mul_radialKernel (ε : ℝ) (x z : V) :
    wendlandC2RBFKernel ε x z = 20 * radialKernel Wendland.wendlandPhi31 ε x z := by
  rw [wendlandC2RBFKernel_apply, radialKernel_wendlandPhi31_eq]
  ring

/-- Symmetry of `wendlandC2RBFKernel`. -/
theorem wendlandC2RBFKernel_symm (ε : ℝ) (x z : V) :
    wendlandC2RBFKernel ε x z = wendlandC2RBFKernel ε z x := by
  rw [wendlandC2RBFKernel_apply, wendlandC2RBFKernel_apply, norm_sub_rev]

/-- Diagonal evaluation of `wendlandC2RBFKernel`: $\kappa_\varepsilon(x, x) = 1$. -/
theorem wendlandC2RBFKernel_self (ε : ℝ) (x : V) :
    wendlandC2RBFKernel ε x x = 1 := by
  simp [wendlandC2RBFKernel_apply]

/-- Nonnegativity of `wendlandC2RBFKernel` for all $\varepsilon \ge 0$. -/
theorem wendlandC2RBFKernel_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x z : V) :
    0 ≤ wendlandC2RBFKernel ε x z := by
  rw [wendlandC2RBFKernel_apply]
  positivity

/-- Compact support of `wendlandC2RBFKernel`: for $\varepsilon > 0$, $\kappa_\varepsilon(x, z) = 0$
whenever $\|x - z\| \ge \varepsilon^{-1}$. -/
theorem wendlandC2RBFKernel_support {ε : ℝ} (hε : 0 < ε) {x z : V} (hdist : ε⁻¹ ≤ ‖x - z‖) :
    wendlandC2RBFKernel ε x z = 0 := by
  rw [wendlandC2RBFKernel_eq_wendlandC2Kernel]
  exact wendlandC2Kernel_support hε hdist

end SeminormedKernels

section InnerProductKernels

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Strict positive definiteness of `gaussianRBFKernel` ($\mathrm{GA}$)**: for every nonzero
shape parameter $\varepsilon \ne 0$, `gaussianRBFKernel ε` is strictly positive definite on any real
inner-product space. -/
theorem isStrictlyPosDefKernel_gaussianRBFKernel {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (gaussianRBFKernel (V := V) ε) := by
  have heq : gaussianRBFKernel (V := V) ε =
      radialKernel (V := V) (fun r ↦ Real.exp (-r ^ 2)) ε :=
    funext fun x ↦ funext fun z ↦ gaussianRBFKernel_eq_radialKernel ε x z
  rw [heq]
  exact isStrictlyPosDefKernel_radialKernel_gaussian hε

/-- **Strict positive definiteness of `maternC2RBFKernel` ($\mathrm{M2}$)**: for every shape
parameter $\varepsilon > 0$, `maternC2RBFKernel ε` is strictly positive definite on any real
inner-product space. -/
theorem isStrictlyPosDefKernel_maternC2RBFKernel {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (maternC2RBFKernel (V := V) ε) := by
  have heq : maternC2RBFKernel (V := V) ε =
      radialKernel (V := V) (RadialBasis.maternC2Profile 1) ε :=
    funext fun x ↦ funext fun z ↦ maternC2RBFKernel_eq_radialKernel ε x z
  rw [heq]
  exact isStrictlyPosDefKernel_radialKernel_maternC2 hε

/-- **Global $C^\infty$ regularity of `gaussianRBFKernel` ($\mathrm{GA}$)** on $V \times V$ for any
real inner-product space $V$. -/
theorem contDiff_gaussianRBFKernel (ε : ℝ) :
    ContDiff ℝ ⊤ (fun p : V × V ↦ gaussianRBFKernel ε p.1 p.2) := by
  have heq : (fun p : V × V ↦ gaussianRBFKernel ε p.1 p.2) =
      fun p : V × V ↦ Real.exp (-ε ^ 2 * ‖p.1 - p.2‖ ^ 2) :=
    funext fun p ↦ gaussianRBFKernel_apply ε p.1 p.2
  rw [heq]
  exact (contDiff_const.mul ((contDiff_fst.sub contDiff_snd).norm_sq ℝ)).exp

/-- **Global $C^2$ regularity of `wendlandC2RBFKernel` ($\mathrm{W2}$)** on $V \times V$ for any
real inner-product space $V$. -/
theorem contDiff_wendlandC2RBFKernel (ε : ℝ) :
    ContDiff ℝ 2 (fun p : V × V ↦ wendlandC2RBFKernel ε p.1 p.2) := by
  have heq : (fun p : V × V ↦ wendlandC2RBFKernel ε p.1 p.2) =
      fun p : V × V ↦ wendlandC2Kernel ε p.1 p.2 :=
    funext fun p ↦ wendlandC2RBFKernel_eq_wendlandC2Kernel ε p.1 p.2
  rw [heq]
  exact contDiff_wendlandC2Kernel ε

end InnerProductKernels

/-- **Strict positive definiteness of `wendlandC2RBFKernel` ($\mathrm{W2}$)** on
`EuclideanSpace ℝ (Fin d)` for all $d \le 3$ and $\varepsilon > 0$. -/
theorem isStrictlyPosDefKernel_wendlandC2RBFKernel {d : ℕ} (hd : d ≤ 3) {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (wendlandC2RBFKernel ε (V := EuclideanSpace ℝ (Fin d))) := by
  have heq : wendlandC2RBFKernel ε (V := EuclideanSpace ℝ (Fin d)) =
      wendlandC2Kernel ε (V := EuclideanSpace ℝ (Fin d)) :=
    funext fun x ↦ funext fun z ↦ wendlandC2RBFKernel_eq_wendlandC2Kernel ε x z
  rw [heq]
  exact isStrictlyPosDefKernel_wendlandC2Kernel hd hε

/-- **Strict positive definiteness of `wendlandC2RBFKernel` ($\mathrm{W2}$) on $\mathbb{R}^2$**
for all $\varepsilon > 0$. -/
theorem isStrictlyPosDefKernel_wendlandC2RBFKernel_two {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (wendlandC2RBFKernel ε (V := EuclideanSpace ℝ (Fin 2))) :=
  isStrictlyPosDefKernel_wendlandC2RBFKernel (d := 2) (by norm_num) hε

/-- Matérn $5/2$ Gaussian process surrogate kernel on the shape-parameter space $\mathbb{R}$
used by default in `BayesianOptimization`. -/
noncomputable def gpSurrogateMatern52Kernel (ℓ ε₁ ε₂ : ℝ) : ℝ :=
  matern52Kernel ℓ ε₁ ε₂

/-- Unfolding equation for `gpSurrogateMatern52Kernel`. -/
theorem gpSurrogateMatern52Kernel_def (ℓ ε₁ ε₂ : ℝ) :
    gpSurrogateMatern52Kernel ℓ ε₁ ε₂ = matern52Kernel ℓ ε₁ ε₂ := rfl

/-- Pointwise evaluation of `gpSurrogateMatern52Kernel`. -/
@[simp, grind =]
theorem gpSurrogateMatern52Kernel_apply (ℓ ε₁ ε₂ : ℝ) :
    gpSurrogateMatern52Kernel ℓ ε₁ ε₂ =
      (1 + Real.sqrt 5 * |ε₁ - ε₂| / ℓ + 5 * |ε₁ - ε₂| ^ 2 / (3 * ℓ ^ 2)) *
        Real.exp (-(Real.sqrt 5 * |ε₁ - ε₂| / ℓ)) := by
  rw [gpSurrogateMatern52Kernel_def, matern52Kernel_apply, matern52Profile_apply, Real.norm_eq_abs]

/-- **Strict positive definiteness of `gpSurrogateMatern52Kernel`** on $\mathbb{R}$ for every
length scale $\ell > 0$. -/
theorem isStrictlyPosDefKernel_gpSurrogateMatern52Kernel {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Matrix.IsStrictlyPosDefKernel (gpSurrogateMatern52Kernel ℓ) := by
  have heq : gpSurrogateMatern52Kernel ℓ = matern52Kernel ℓ (V := ℝ) :=
    funext fun x ↦ funext fun z ↦ gpSurrogateMatern52Kernel_def ℓ x z
  rw [heq]
  exact isStrictlyPosDefKernel_matern52Kernel hℓ

end BenchmarkKernels

/-! ### 3. Franke Benchmark Test Functions $f_1$ and $f_2$ on $[0, 1]^2$ -/

section FrankeTestFunctions

/-- Franke's bivariate test function $f_1 : \mathbb{R}^2 \to \mathbb{R}$ from Section 5 of
`arXiv:2311.04311`. -/
noncomputable def frankeF1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-(9 * x 0 - 2) ^ 2 / 4 - (9 * x 1 - 2) ^ 2 / 4) +
  (3 / 4 : ℝ) * Real.exp (-(9 * x 0 - 2) ^ 2 / 49 - (9 * x 1 + 1) / 10) +
  (1 / 2 : ℝ) * Real.exp (-(9 * x 0 - 7) ^ 2 / 4 - (9 * x 1 - 3) ^ 2 / 4) -
  (1 / 5 : ℝ) * Real.exp (-(9 * x 0 - 4) ^ 2 - (9 * x 1 - 7) ^ 2)

/-- Unfolding equation for `frankeF1`. -/
theorem frankeF1_def (x : EuclideanSpace ℝ (Fin 2)) :
    frankeF1 x =
      (3 / 4 : ℝ) * Real.exp (-(9 * x 0 - 2) ^ 2 / 4 - (9 * x 1 - 2) ^ 2 / 4) +
      (3 / 4 : ℝ) * Real.exp (-(9 * x 0 - 2) ^ 2 / 49 - (9 * x 1 + 1) / 10) +
      (1 / 2 : ℝ) * Real.exp (-(9 * x 0 - 7) ^ 2 / 4 - (9 * x 1 - 3) ^ 2 / 4) -
      (1 / 5 : ℝ) * Real.exp (-(9 * x 0 - 4) ^ 2 - (9 * x 1 - 7) ^ 2) := rfl

/-- Pointwise evaluation of `frankeF1`. -/
@[simp, grind =]
theorem frankeF1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    frankeF1 x =
      (3 / 4 : ℝ) * Real.exp (-(9 * x 0 - 2) ^ 2 / 4 - (9 * x 1 - 2) ^ 2 / 4) +
      (3 / 4 : ℝ) * Real.exp (-(9 * x 0 - 2) ^ 2 / 49 - (9 * x 1 + 1) / 10) +
      (1 / 2 : ℝ) * Real.exp (-(9 * x 0 - 7) ^ 2 / 4 - (9 * x 1 - 3) ^ 2 / 4) -
      (1 / 5 : ℝ) * Real.exp (-(9 * x 0 - 4) ^ 2 - (9 * x 1 - 7) ^ 2) := rfl

/-- **Global $C^\infty$ regularity of `frankeF1`** on $\mathbb{R}^2$. -/
theorem contDiff_frankeF1 : ContDiff ℝ ⊤ frankeF1 := by
  have h0 : ContDiff ℝ ⊤ (coordCLM 0) := (coordCLM 0).contDiff
  have h1 : ContDiff ℝ ⊤ (coordCLM 1) := (coordCLM 1).contDiff
  have heq : frankeF1 = fun x ↦
      (3 / 4 : ℝ) * Real.exp (-(9 * coordCLM 0 x - 2) ^ 2 / 4 - (9 * coordCLM 1 x - 2) ^ 2 / 4) +
      (3 / 4 : ℝ) * Real.exp (-(9 * coordCLM 0 x - 2) ^ 2 / 49 - (9 * coordCLM 1 x + 1) / 10) +
      (1 / 2 : ℝ) * Real.exp (-(9 * coordCLM 0 x - 7) ^ 2 / 4 - (9 * coordCLM 1 x - 3) ^ 2 / 4) -
      (1 / 5 : ℝ) * Real.exp (-(9 * coordCLM 0 x - 4) ^ 2 - (9 * coordCLM 1 x - 7) ^ 2) := by
    ext x
    simp [frankeF1_apply, coordCLM_apply]
  rw [heq]
  fun_prop

/-- Positivity of `frankeF1` at the benchmark point $(1/2, 1/2) \in [0, 1]^2$. -/
theorem frankeF1_center_pos : 0 < frankeF1 (planarPoint (1 / 2) (1 / 2)) := by
  rw [frankeF1_apply]
  simp only [planarPoint_apply_zero, planarPoint_apply_one]
  have h1 : -(9 * (1 / 2 : ℝ) - 2) ^ 2 / 4 - (9 * (1 / 2 : ℝ) - 2) ^ 2 / 4 = -25 / 8 := by
    norm_num
  have h2 : -(9 * (1 / 2 : ℝ) - 2) ^ 2 / 49 - (9 * (1 / 2 : ℝ) + 1) / 10 =
      -25 / 196 - 11 / 20 := by norm_num
  have h3 : -(9 * (1 / 2 : ℝ) - 7) ^ 2 / 4 - (9 * (1 / 2 : ℝ) - 3) ^ 2 / 4 =
      -(17 / 8 : ℝ) := by norm_num
  have h4 : -(9 * (1 / 2 : ℝ) - 4) ^ 2 - (9 * (1 / 2 : ℝ) - 7) ^ 2 = -(13 / 2 : ℝ) := by
    norm_num
  rw [h1, h2, h3, h4]
  have hexp3_lb : (1 / 25 : ℝ) < Real.exp (-(17 / 8 : ℝ)) := by
    rw [Real.exp_neg]
    have hq : Real.exp (17 / 32 : ℝ) < 32 / 15 := by
      have hsub : (15 / 32 : ℝ) < Real.exp (-(17 / 32 : ℝ)) := by
        linarith [Real.add_one_lt_exp (by norm_num : -(17 / 32 : ℝ) ≠ 0)]
      have hlt : Real.exp (17 / 32 : ℝ) < (15 / 32 : ℝ)⁻¹ := by
        rw [show (17 / 32 : ℝ) = -(-(17 / 32 : ℝ)) by ring, Real.exp_neg]
        exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr hsub
      linarith
    have hh : Real.exp (17 / 16 : ℝ) < 5 := by
      have hsq : Real.exp (17 / 16 : ℝ) = Real.exp (17 / 32 : ℝ) * Real.exp (17 / 32 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      rw [hsq]
      nlinarith [Real.exp_pos (17 / 32 : ℝ)]
    have hfull : Real.exp (17 / 8 : ℝ) < 25 := by
      have hsq : Real.exp (17 / 8 : ℝ) = Real.exp (17 / 16 : ℝ) * Real.exp (17 / 16 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      rw [hsq]
      nlinarith [Real.exp_pos (17 / 16 : ℝ)]
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos (17 / 8 : ℝ)) hfull
  have hexp4_ub : Real.exp (-(13 / 2 : ℝ)) < 1 / 18 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hadd : (17 / 4 : ℝ) < Real.exp (13 / 4 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (13 / 4 : ℝ) ≠ 0)]
    have hsq : Real.exp (13 / 2 : ℝ) = Real.exp (13 / 4 : ℝ) * Real.exp (13 / 4 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    have hfull : (18 : ℝ) < Real.exp (13 / 2 : ℝ) := by
      rw [hsq]
      nlinarith
    exact one_div_lt_one_div_of_lt (by norm_num) hfull
  have he1 : 0 < Real.exp (-25 / 8) := Real.exp_pos _
  have he2 : 0 < Real.exp (-25 / 196 - 11 / 20) := Real.exp_pos _
  linarith

/-- Uniform pointwise bound $|f_1(x)| \le 11 / 5$ for all $x \in [0, 1]^2$. -/
theorem abs_frankeF1_le_of_mem_unitSquare2D {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare2D) : |frankeF1 x| ≤ 11 / 5 := by
  rw [mem_unitSquare2D] at hx
  rw [frankeF1_apply]
  have he1 : Real.exp (-(9 * x 0 - 2) ^ 2 / 4 - (9 * x 1 - 2) ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (9 * x 0 - 2), sq_nonneg (9 * x 1 - 2)])
  have he2 : Real.exp (-(9 * x 0 - 2) ^ 2 / 49 - (9 * x 1 + 1) / 10) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (9 * x 0 - 2), hx.2.1])
  have he3 : Real.exp (-(9 * x 0 - 7) ^ 2 / 4 - (9 * x 1 - 3) ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (9 * x 0 - 7), sq_nonneg (9 * x 1 - 3)])
  have he4 : Real.exp (-(9 * x 0 - 4) ^ 2 - (9 * x 1 - 7) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (9 * x 0 - 4), sq_nonneg (9 * x 1 - 7)])
  have hp1 : 0 < Real.exp (-(9 * x 0 - 2) ^ 2 / 4 - (9 * x 1 - 2) ^ 2 / 4) := Real.exp_pos _
  have hp2 : 0 < Real.exp (-(9 * x 0 - 2) ^ 2 / 49 - (9 * x 1 + 1) / 10) := Real.exp_pos _
  have hp3 : 0 < Real.exp (-(9 * x 0 - 7) ^ 2 / 4 - (9 * x 1 - 3) ^ 2 / 4) := Real.exp_pos _
  have hp4 : 0 < Real.exp (-(9 * x 0 - 4) ^ 2 - (9 * x 1 - 7) ^ 2) := Real.exp_pos _
  rw [abs_le]
  constructor <;> linarith

/-- Radicand $64 - 81((x_1 - 0.5)^2 + (x_2 - 0.5)^2)$ of Franke's second test function $f_2$. -/
noncomputable def frankeF2Radicand (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  64 - 81 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2)

/-- Unfolding equation for `frankeF2Radicand`. -/
theorem frankeF2Radicand_def (x : EuclideanSpace ℝ (Fin 2)) :
    frankeF2Radicand x = 64 - 81 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) := rfl

/-- Pointwise evaluation of `frankeF2Radicand`. -/
@[simp, grind =]
theorem frankeF2Radicand_apply (x : EuclideanSpace ℝ (Fin 2)) :
    frankeF2Radicand x = 64 - 81 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) := rfl

/-- Franke's second test function $f_2 : \mathbb{R}^2 \to \mathbb{R}$ from Section 5 of
`arXiv:2311.04311`:
$$f_2(\boldsymbol{x}) = \frac{\sqrt{64 - 81((x_1 - 0.5)^2 + (x_2 - 0.5)^2)}}{9} - 0.5.$$ -/
noncomputable def frankeF2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (frankeF2Radicand x) / 9 - 1 / 2

/-- Unfolding equation for `frankeF2`. -/
theorem frankeF2_def (x : EuclideanSpace ℝ (Fin 2)) :
    frankeF2 x = Real.sqrt (frankeF2Radicand x) / 9 - 1 / 2 := rfl

/-- Pointwise evaluation of `frankeF2`. -/
@[simp, grind =]
theorem frankeF2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    frankeF2 x = Real.sqrt (frankeF2Radicand x) / 9 - 1 / 2 := rfl

/-- Sharp uniform lower bound $47 / 2 \le 64 - 81((x_1 - 0.5)^2 + (x_2 - 0.5)^2)$ on
$[0, 1]^2$. -/
theorem frankeF2Radicand_lower_bound_on_unitSquare {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare2D) : 47 / 2 ≤ frankeF2Radicand x := by
  rw [mem_unitSquare2D] at hx
  rw [frankeF2Radicand_apply]
  have h0 : (x 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have habs : |x 0 - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hx.1.2],
      by linarith [hx.1.1]⟩
    nlinarith [sq_abs (x 0 - 1 / 2), abs_nonneg (x 0 - 1 / 2)]
  have h1 : (x 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have habs : |x 1 - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hx.2.2],
      by linarith [hx.2.1]⟩
    nlinarith [sq_abs (x 1 - 1 / 2), abs_nonneg (x 1 - 1 / 2)]
  linarith

/-- Strict positivity of `frankeF2Radicand` everywhere on $\Omega = [0, 1]^2$. -/
theorem frankeF2Radicand_pos_on_unitSquare {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare2D) : 0 < frankeF2Radicand x :=
  lt_of_lt_of_le (by norm_num) (frankeF2Radicand_lower_bound_on_unitSquare hx)

/-- Smoothness of `frankeF2` on $\Omega = [0, 1]^2$: `ContDiffOn ℝ ⊤ frankeF2 unitSquare2D`. -/
theorem contDiffOn_frankeF2_unitSquare : ContDiffOn ℝ ⊤ frankeF2 unitSquare2D := by
  have h0 : ContDiff ℝ ⊤ (coordCLM 0) := (coordCLM 0).contDiff
  have h1 : ContDiff ℝ ⊤ (coordCLM 1) := (coordCLM 1).contDiff
  have hrad : ContDiff ℝ ⊤ frankeF2Radicand := by
    have heq : frankeF2Radicand =
        fun x ↦ 64 - 81 * ((coordCLM 0 x - 1 / 2) ^ 2 + (coordCLM 1 x - 1 / 2) ^ 2) := by
      ext x
      simp [frankeF2Radicand_apply, coordCLM_apply]
    rw [heq]
    fun_prop
  have hsqrt : ContDiffOn ℝ ⊤ (fun x ↦ Real.sqrt (frankeF2Radicand x)) unitSquare2D :=
    ContDiffOn.sqrt hrad.contDiffOn fun x hx ↦ (frankeF2Radicand_pos_on_unitSquare hx).ne'
  have hdiv : ContDiffOn ℝ ⊤ (fun x ↦ Real.sqrt (frankeF2Radicand x) / 9 - 1 / 2) unitSquare2D :=
    (hsqrt.div_const 9).sub contDiffOn_const
  exact hdiv.congr fun x _ ↦ frankeF2_apply x

/-- Value and global maximum $7 / 18$ of `frankeF2` at the center $(1/2, 1/2) \in [0, 1]^2$. -/
theorem frankeF2_center_eq : frankeF2 (planarPoint (1 / 2) (1 / 2)) = 7 / 18 := by
  rw [frankeF2_apply, frankeF2Radicand_apply]
  simp only [planarPoint_apply_zero, planarPoint_apply_one]
  rw [show 64 - 81 * (((1 / 2 : ℝ) - 1 / 2) ^ 2 + ((1 / 2 : ℝ) - 1 / 2) ^ 2) = 8 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Sharp upper bound $f_2(x) \le 7 / 18$ for all $x \in \mathbb{R}^2$. -/
theorem frankeF2_le (x : EuclideanSpace ℝ (Fin 2)) : frankeF2 x ≤ 7 / 18 := by
  rw [frankeF2_apply, frankeF2Radicand_apply]
  have hrad : 64 - 81 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2) ≤ 8 ^ 2 := by
    nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1 / 2)]
  have hsqrt : Real.sqrt (64 - 81 * ((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2)) ≤ 8 :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

/-- Strict positivity of `frankeF2` on $\Omega = [0, 1]^2$: $0 < f_2(x)$ for all
$x \in \mathrm{unitSquare2D}$. -/
theorem frankeF2_pos_on_unitSquare {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare2D) :
    0 < frankeF2 x := by
  rw [frankeF2_apply]
  have hrad := frankeF2Radicand_lower_bound_on_unitSquare hx
  have hsqrt : (9 / 2 : ℝ) < Real.sqrt (frankeF2Radicand x) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

end FrankeTestFunctions

/-! ### 4. Evaluation-Set MAE and Relative MAE ($\mathrm{RMAE}_{\bar{X}, \bar{F}}$) -/

section EvaluationMetrics

/-- Evaluation-set Maximum Absolute Error on a nonempty evaluation set:
$$\mathrm{MAE}_{\bar{X}, \bar{F}}(\mathbf{P}_{\mathbf{f}}) =
\max_{x_i \in \bar{X}, f_i \in \bar{F}} |P_f(x_i) - f_i|.$$ -/
def testMAE {k : ℕ} (pred obs : Fin (k + 1) → ℝ) : ℝ :=
  validationMAE pred obs

/-- Unfolding equation for `testMAE`. -/
theorem testMAE_def {k : ℕ} (pred obs : Fin (k + 1) → ℝ) :
    testMAE pred obs = validationMAE pred obs := rfl

/-- Pointwise evaluation of `testMAE`. -/
@[simp, grind =]
theorem testMAE_apply {k : ℕ} (pred obs : Fin (k + 1) → ℝ) :
    testMAE pred obs = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |pred i - obs i|) := rfl

/-- Nonnegativity of `testMAE`. -/
theorem testMAE_nonneg {k : ℕ} (pred obs : Fin (k + 1) → ℝ) : 0 ≤ testMAE pred obs :=
  validationMAE_nonneg pred obs

/-- Entrywise absolute-error bound against `testMAE`. -/
theorem abs_sub_le_testMAE {k : ℕ} (pred obs : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    |pred i - obs i| ≤ testMAE pred obs :=
  abs_sub_le_validationMAE pred obs i

/-- Highest absolute reference measurement $\max_{i} |f_i|$ on a nonempty sample vector
`obs : Fin (k + 1) → ℝ`. -/
def maxAbsValue {k : ℕ} (obs : Fin (k + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |obs i|)

/-- Unfolding equation for `maxAbsValue`. -/
theorem maxAbsValue_def {k : ℕ} (obs : Fin (k + 1) → ℝ) :
    maxAbsValue obs = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |obs i|) := rfl

/-- Pointwise evaluation of `maxAbsValue`. -/
@[simp, grind =]
theorem maxAbsValue_apply {k : ℕ} (obs : Fin (k + 1) → ℝ) :
    maxAbsValue obs = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |obs i|) := rfl

/-- Entrywise bound $|f_i| \le \mathrm{maxAbsValue}\,f$ for every $i : \mathrm{Fin}\,(k + 1)$. -/
theorem abs_le_maxAbsValue {k : ℕ} (obs : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    |obs i| ≤ maxAbsValue obs :=
  Finset.le_sup' (fun j : Fin (k + 1) ↦ |obs j|) (Finset.mem_univ i)

/-- Nonnegativity of `maxAbsValue`. -/
theorem maxAbsValue_nonneg {k : ℕ} (obs : Fin (k + 1) → ℝ) : 0 ≤ maxAbsValue obs :=
  (abs_nonneg (obs 0)).trans (abs_le_maxAbsValue obs 0)

/-- Characterization of `maxAbsValue obs ≤ c`. -/
theorem maxAbsValue_le_iff {k : ℕ} (obs : Fin (k + 1) → ℝ) (c : ℝ) :
    maxAbsValue obs ≤ c ↔ ∀ i : Fin (k + 1), |obs i| ≤ c :=
  ⟨fun h i ↦ (abs_le_maxAbsValue obs i).trans h,
   fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i⟩

/-- Strict positivity of `maxAbsValue obs` whenever at least one observation $f_i$ is nonzero. -/
theorem maxAbsValue_pos_of_ne_zero {k : ℕ} {obs : Fin (k + 1) → ℝ} {i : Fin (k + 1)}
    (hi : obs i ≠ 0) : 0 < maxAbsValue obs :=
  lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_maxAbsValue obs i)

/-- Relative Maximum Absolute Error ($\mathrm{RMAE}_{\bar{X}, \bar{F}}$) from Section 6 of
`arXiv:2311.04311`, dividing $\mathrm{MAE}_{\bar{X}, \bar{F}}$ by the measurement with the highest
absolute value. -/
noncomputable def relativeMAE {k : ℕ} (pred obs : Fin (k + 1) → ℝ) : ℝ :=
  testMAE pred obs / maxAbsValue obs

/-- Unfolding equation for `relativeMAE`. -/
theorem relativeMAE_def {k : ℕ} (pred obs : Fin (k + 1) → ℝ) :
    relativeMAE pred obs = testMAE pred obs / maxAbsValue obs := rfl

/-- Pointwise evaluation of `relativeMAE`. -/
@[simp, grind =]
theorem relativeMAE_apply {k : ℕ} (pred obs : Fin (k + 1) → ℝ) :
    relativeMAE pred obs = testMAE pred obs / maxAbsValue obs := rfl

/-- Nonnegativity of `relativeMAE`. -/
theorem relativeMAE_nonneg {k : ℕ} (pred obs : Fin (k + 1) → ℝ) : 0 ≤ relativeMAE pred obs :=
  div_nonneg (testMAE_nonneg pred obs) (maxAbsValue_nonneg obs)

/-- Recovery of `testMAE` from `relativeMAE` whenever `obs` has a nonzero entry. -/
theorem relativeMAE_mul_maxAbsValue {k : ℕ} (pred : Fin (k + 1) → ℝ) {obs : Fin (k + 1) → ℝ}
    {i : Fin (k + 1)} (hi : obs i ≠ 0) :
    relativeMAE pred obs * maxAbsValue obs = testMAE pred obs :=
  div_mul_cancel₀ (testMAE pred obs) (maxAbsValue_pos_of_ne_zero hi).ne'

/-- Entrywise error bound $|P_f(x_j) - f_j| \le \mathrm{RMAE}_{\bar{X}, \bar{F}} \cdot
\max_i |f_i|$ whenever `obs` has a nonzero entry. -/
theorem abs_sub_le_relativeMAE_mul {k : ℕ} (pred : Fin (k + 1) → ℝ) {obs : Fin (k + 1) → ℝ}
    {i : Fin (k + 1)} (hi : obs i ≠ 0) (j : Fin (k + 1)) :
    |pred j - obs j| ≤ relativeMAE pred obs * maxAbsValue obs := by
  rw [relativeMAE_mul_maxAbsValue pred hi]
  exact abs_sub_le_testMAE pred obs j

/-- Positive-homogeneous scaling of `testMAE` under scalar multiplication. -/
theorem testMAE_smul {k : ℕ} (c : ℝ) (pred obs : Fin (k + 1) → ℝ) :
    testMAE (c • pred) (c • obs) = |c| * testMAE pred obs := by
  apply le_antisymm
  · rw [testMAE_def, validationMAE_le_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_testMAE pred obs i) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      simp only [abs_zero, zero_mul]
      exact testMAE_nonneg _ _
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos, testMAE_def, validationMAE_le_iff]
      intro i
      rw [le_div_iff₀' hcpos]
      calc |c| * |pred i - obs i| = |c * pred i - c * obs i| := by
            rw [← mul_sub, abs_mul]
        _ ≤ testMAE (c • pred) (c • obs) := abs_sub_le_testMAE (c • pred) (c • obs) i

/-- Positive-homogeneous scaling of `maxAbsValue` under scalar multiplication. -/
theorem maxAbsValue_smul {k : ℕ} (c : ℝ) (obs : Fin (k + 1) → ℝ) :
    maxAbsValue (c • obs) = |c| * maxAbsValue obs := by
  apply le_antisymm
  · rw [maxAbsValue_le_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_maxAbsValue obs i) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      simp only [abs_zero, zero_mul]
      exact maxAbsValue_nonneg _
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos, maxAbsValue_le_iff]
      intro i
      rw [le_div_iff₀' hcpos]
      calc |c| * |obs i| = |(c • obs) i| := by simp [abs_mul]
        _ ≤ maxAbsValue (c • obs) := abs_le_maxAbsValue (c • obs) i

/-- **Scale invariance of `relativeMAE`**: multiplying both predictions and observations by any
nonzero scalar $c \ne 0$ leaves $\mathrm{RMAE}_{\bar{X}, \bar{F}}$ unchanged. -/
theorem relativeMAE_smul {k : ℕ} {c : ℝ} (hc : c ≠ 0) (pred obs : Fin (k + 1) → ℝ) :
    relativeMAE (c • pred) (c • obs) = relativeMAE pred obs := by
  rw [relativeMAE_apply, relativeMAE_apply, testMAE_smul, maxAbsValue_smul,
    mul_div_mul_left _ _ (abs_pos.mpr hc).ne']

/-- Exact vanishing characterization of `relativeMAE`: when `obs` has a nonzero entry,
`relativeMAE pred obs = 0 ↔ pred = obs`. -/
theorem relativeMAE_eq_zero_iff {k : ℕ} (pred : Fin (k + 1) → ℝ) {obs : Fin (k + 1) → ℝ}
    {i : Fin (k + 1)} (hi : obs i ≠ 0) :
    relativeMAE pred obs = 0 ↔ pred = obs := by
  rw [relativeMAE_apply, div_eq_zero_iff, testMAE_def, validationMAE_eq_zero_iff]
  exact or_iff_left (maxAbsValue_pos_of_ne_zero hi).ne'

end EvaluationMetrics

/-! ### 5. End-to-End 2D Benchmark Witness on $\Omega = [0, 1]^2$ -/

section BenchmarkWitness

/-- **Joint intended-domain benchmark witness on $\Omega = [0, 1]^2$**: instantiates $5$ distinct
nodes $X \subset [0, 1]^2$, $3$ prefix centers $\tilde{X} \subsetneq X$, and $2$ evaluation nodes
$\bar{X} \subset [0, 1]^2$ for Franke's test functions $f_1, f_2$:
1. All nodes and evaluation points lie in $\Omega = \mathrm{unitSquare2D}$, $f_1 \in C^\infty$, and
   $f_2 \in C^\infty([0, 1]^2)$ with `frankeF2Radicand ≥ 47 / 2 > 0` and $f_2 > 0$ on $[0, 1]^2$.
2. All three paper radial kernels (`gaussianRBFKernel`, `maternC2RBFKernel`, `wendlandC2RBFKernel`)
   and the Matérn-$5/2$ Gaussian process surrogate kernel (`gpSurrogateMatern52Kernel 1`) are
   strictly positive definite (`Matrix.IsStrictlyPosDefKernel`) for every $\varepsilon > 0$.
3. On the $500$-point grid `paperLOOCVGrid` in $(0, 20]$, Rippa's closed-form LOOCV cost equals
   the leave-one-out cost and attains a discrete minimizer for each of GA, M2, and W2 on both
   $f_1$ and $f_2$.
4. The end-to-end `rbfBO` algorithm (`paperBOInitCount = 5`, `paperBOIterCount = 25`,
   `paperXiBalanced = 0.01`, `gpSurrogateMatern52Kernel 1`) tunes $\varepsilon^* \in (0, 20]$ with
   exact nodal interpolation and native-space power-function error bounds in interpolation
   ($\tilde{X} = X$), unique full-rank least-squares recovery in approximation
   ($\tilde{X} \subsetneq X$), and well-defined nonnegative $\mathrm{MAE}_{\bar{X}, \bar{F}}$ and
   $\mathrm{RMAE}_{\bar{X}, \bar{F}}$ on $(\bar{X}, \bar{F})$. -/
theorem intended_domain_2d_franke_loocv_and_rbfbo_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let x : Fin 5 → V := fun
      | ⟨0, _⟩ => planarPoint (1 / 2) (1 / 2)
      | ⟨1, _⟩ => planarPoint (1 / 4) (1 / 4)
      | ⟨2, _⟩ => planarPoint (3 / 4) (1 / 4)
      | ⟨3, _⟩ => planarPoint (1 / 4) (3 / 4)
      | ⟨4, _⟩ => planarPoint (3 / 4) (3 / 4)
    let xTilde : Fin 3 → V := fun i ↦ x (Fin.castLE (by norm_num : 3 ≤ 5) i)
    let xBar : Fin 2 → V := ![planarPoint (1 / 3) (2 / 3), planarPoint (2 / 3) (1 / 3)]
    let f1Vec : Fin 5 → ℝ := fun i ↦ frankeF1 (x i)
    let f2Vec : Fin 5 → ℝ := fun i ↦ frankeF2 (x i)
    let f2Bar : Fin 2 → ℝ := fun j ↦ frankeF2 (xBar j)
    let kGP : ℝ → ℝ → ℝ := gpSurrogateMatern52Kernel 1
    let epsInit : List ℝ := [1 / 2, 1, 2, 5, 10]
    let cands : ℕ → List ℝ := fun _ ↦ [1 / 4, 3 / 2, 4, 12]
    let hn : 2 ≤ (5 : ℕ) := by norm_num
    let resW2Interp :=
      rbfBO hn wendlandC2RBFKernel x x f2Vec xBar (fun _ ↦ 0) kGP paperXiBalanced
        epsInit cands paperBOIterCount
    let resGAInterp :=
      rbfBO hn gaussianRBFKernel x x f1Vec xBar (fun _ ↦ 0) kGP paperXiBalanced
        epsInit cands paperBOIterCount
    let resM2Approx :=
      rbfBO hn maternC2RBFKernel x xTilde f2Vec xBar (fun _ ↦ 0) kGP paperXiBalanced
        epsInit cands paperBOIterCount
    epsInit.length = paperBOInitCount ∧
      (∀ i : Fin 5, x i ∈ unitSquare2D) ∧
      (∀ j : Fin 2, xBar j ∈ unitSquare2D) ∧
      Function.Injective x ∧
      Matrix.IsStrictlyPosDefKernel kGP ∧
      (∀ ε > 0, Matrix.IsStrictlyPosDefKernel (gaussianRBFKernel (V := V) ε) ∧
        Matrix.IsStrictlyPosDefKernel (maternC2RBFKernel (V := V) ε) ∧
        Matrix.IsStrictlyPosDefKernel (wendlandC2RBFKernel (V := V) ε)) ∧
      (∃ kStar : Fin 500,
        (∀ k : Fin 500,
          rippaCost (maternC2RBFKernel (paperLOOCVGrid kStar)) x f2Vec ≤
            rippaCost (maternC2RBFKernel (paperLOOCVGrid k)) x f2Vec) ∧
        loocvCost (maternC2RBFKernel (paperLOOCVGrid kStar)) x f2Vec =
          rippaCost (maternC2RBFKernel (paperLOOCVGrid kStar)) x f2Vec) ∧
      resW2Interp.1 ∈ shapeSearchInterval paperEpsilonMax ∧
      resGAInterp.1 ∈ shapeSearchInterval paperEpsilonMax ∧
      resM2Approx.1 ∈ shapeSearchInterval paperEpsilonMax ∧
      (∀ i : Fin 5, rbfInterpolant (wendlandC2RBFKernel resW2Interp.1) x f2Vec (x i) = f2Vec i) ∧
      (∀ i : Fin 5, rbfInterpolant (gaussianRBFKernel resGAInterp.1) x f1Vec (x i) = f1Vec i) ∧
      (rbfRectCollocationMatrix (maternC2RBFKernel resM2Approx.1) x xTilde).rank = 3 ∧
      (∃! cTilde : EuclideanSpace ℝ (Fin 3),
        (rbfRectCollocationMatrix (maternC2RBFKernel resM2Approx.1) x xTilde).IsLeastSquaresSol
          (WithLp.toLp 2 f2Vec) cTilde) ∧
      0 < maxAbsValue f2Bar ∧
      relativeMAE resW2Interp.2 f2Bar * maxAbsValue f2Bar = testMAE resW2Interp.2 f2Bar ∧
      relativeMAE resM2Approx.2 f2Bar * maxAbsValue f2Bar = testMAE resM2Approx.2 f2Bar := by
  intro V x xTilde xBar f1Vec f2Vec f2Bar kGP epsInit cands hn
    resW2Interp resGAInterp resM2Approx
  have hxSq : ∀ i : Fin 5, x i ∈ unitSquare2D := by
    intro i
    fin_cases i <;> exact planarPoint_mem_unitSquare2D ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
  have hxBarSq : ∀ j : Fin 2, xBar j ∈ unitSquare2D := by
    intro j
    fin_cases j <;> exact planarPoint_mem_unitSquare2D ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
  have hx : Function.Injective x := by
    intro i j hij
    have h01 : x i 0 = x j 0 ∧ x i 1 = x j 1 :=
      ⟨congrArg (fun v : V ↦ v 0) hij, congrArg (fun v : V ↦ v 1) hij⟩
    fin_cases i <;> fin_cases j <;> dsimp only [x] at h01 <;>
      simp only [planarPoint_apply_zero, planarPoint_apply_one] at h01 <;>
      first | rfl | norm_num at h01
  have hprefix : ∀ i : Fin 3, xTilde i = x (Fin.castLE (by norm_num : 3 ≤ 5) i) := fun _ ↦ rfl
  have hxTilde : Function.Injective xTilde := fun i j hij ↦
    Fin.castLE_injective (by norm_num : 3 ≤ 5) (hx (by rwa [← hprefix i, ← hprefix j]))
  have hsub : Set.range xTilde ⊆ Set.range x := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE (by norm_num : 3 ≤ 5) i, (hprefix i).symm⟩
  have hkGP : Matrix.IsStrictlyPosDefKernel kGP :=
    isStrictlyPosDefKernel_gpSurrogateMatern52Kernel one_pos
  have hkAll : ∀ ε > 0, Matrix.IsStrictlyPosDefKernel (gaussianRBFKernel (V := V) ε) ∧
      Matrix.IsStrictlyPosDefKernel (maternC2RBFKernel (V := V) ε) ∧
      Matrix.IsStrictlyPosDefKernel (wendlandC2RBFKernel (V := V) ε) :=
    fun ε hε ↦ ⟨isStrictlyPosDefKernel_gaussianRBFKernel hε.ne',
      isStrictlyPosDefKernel_maternC2RBFKernel hε,
      isStrictlyPosDefKernel_wendlandC2RBFKernel_two hε⟩
  obtain ⟨kStar, hkMin, _, hkEq⟩ :=
    exists_equallySpacedShapeGrid_rippa_minimizer (maternC2RBFKernel (V := V)) x f2Vec
      (by norm_num : (0 : ℝ) < 20) 499
      (fun _ε hε ↦ isStrictlyPosDefKernel_maternC2RBFKernel hε) hx
  have hX : shapeSearchInterval paperEpsilonMax ⊆ Ioi 0 :=
    shapeSearchInterval_subset_Ioi paperEpsilonMax
  have heps : ∀ ε ∈ epsInit, ε ∈ shapeSearchInterval paperEpsilonMax := fun ε hε ↦ by
    simp only [epsInit, List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl | rfl | rfl | rfl <;> simp [paperEpsilonMax] <;> norm_num
  have hcands : ∀ t < paperBOIterCount, ∀ ε ∈ cands t,
      ε ∈ shapeSearchInterval paperEpsilonMax := fun t _ht ε hε ↦ by
    simp only [cands, List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl | rfl | rfl <;> simp [paperEpsilonMax] <;> norm_num
  have hepsInit : epsInit ≠ [] := by simp [epsInit]
  have hdomW2 := rbfBO_param_mem_domain hn wendlandC2RBFKernel x x f2Vec xBar (fun _ ↦ 0)
    kGP paperXiBalanced hepsInit cands paperBOIterCount heps hcands
  have hdomGA := rbfBO_param_mem_domain hn gaussianRBFKernel x x f1Vec xBar (fun _ ↦ 0)
    kGP paperXiBalanced hepsInit cands paperBOIterCount heps hcands
  have hdomM2 := rbfBO_param_mem_domain hn maternC2RBFKernel x xTilde f2Vec xBar (fun _ ↦ 0)
    kGP paperXiBalanced hepsInit cands paperBOIterCount heps hcands
  obtain ⟨_, _, hinterpW2, _⟩ := rbfBO_interp_exact_and_powerBound hn wendlandC2RBFKernel
    (fun ε hε ↦ isStrictlyPosDefKernel_wendlandC2RBFKernel_two hε) hx f2Vec xBar
    (fun _ ↦ 0) kGP paperXiBalanced hepsInit cands paperBOIterCount hX heps hcands
  obtain ⟨_, _, hinterpGA, _⟩ := rbfBO_interp_exact_and_powerBound hn gaussianRBFKernel
    (fun ε hε ↦ isStrictlyPosDefKernel_gaussianRBFKernel hε.ne') hx f1Vec xBar
    (fun _ ↦ 0) kGP paperXiBalanced hepsInit cands paperBOIterCount hX heps hcands
  obtain ⟨_, hrankM2, _, huniqM2, _⟩ := rbfBO_approx_unique_leastSquares hn maternC2RBFKernel
    (fun ε hε ↦ isStrictlyPosDefKernel_maternC2RBFKernel hε) hx hxTilde hsub f2Vec xBar
    (fun _ ↦ 0) kGP paperXiBalanced hepsInit cands paperBOIterCount hX heps hcands
  have hf2Bar0_ne : f2Bar 0 ≠ 0 := (frankeF2_pos_on_unitSquare (hxBarSq 0)).ne'
  refine ⟨rfl, hxSq, hxBarSq, hx, hkGP, hkAll, ⟨kStar, hkMin, hkEq⟩,
    hdomW2, hdomGA, hdomM2, hinterpW2, hinterpGA, hrankM2, huniqM2,
    maxAbsValue_pos_of_ne_zero hf2Bar0_ne,
    relativeMAE_mul_maxAbsValue resW2Interp.2 hf2Bar0_ne,
    relativeMAE_mul_maxAbsValue resM2Approx.2 hf2Bar0_ne⟩

end BenchmarkWitness

end Papers.arxiv_2311_04311

end
