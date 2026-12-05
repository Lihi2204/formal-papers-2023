module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Davide Evangelista, Stefano
   Aleotti, Marco Donatelli, Elena Loli Piccolomini, Wenbin Li, "A Data-Dependent Regularization
   Method Based on the Graph Laplacian", arXiv:2312.16936v2 (arXiv:2312.16936),
   https://arxiv.org/abs/2312.16936, DOI: https://doi.org/10.1137/23m162750x, SIAM Journal on
   Scientific Computing. Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.VariationalTikhonov
public import PaperLib.Combinatorics.WeightedGraph.MeasureLaplacian

/-!
# Model Setting, Induced Graph Laplacians, and Standing Hypotheses for `graphLa+Ψ`

This module formalizes the mathematical setting, distance- and intensity-induced weighted graph
Laplacians, image-to-graph constructions, the data-dependent `graphLa+Ψ` variational objective,
graph-minimizing solutions, and standing hypotheses of Davide Bianchi, Davide Evangelista, Stefano
Aleotti, Marco Donatelli, Elena Loli Piccolomini, and Wenbin Li, *A Data-Dependent Regularization
Method Based on the Graph Laplacian*, `arXiv:2312.16936v2` (`arXiv:2312.16936`), under standard Lean
axioms.

## Main declarations

- **Model equation and weighted graph Laplacians (Section 2)**:
  `ExistenceHypothesis`, `IsPosNodeMeasure`, `graphLaplacianL1`, `graphLaplacianLp`,
  `inducedWeight`, `IsInducedNodeMeasure`, `inducedLaplacianL1`, `inducedLaplacianLp`.
- **Image-to-graph kernels and multi-channel weights (Section 2.2 & Figure 2)**:
  `gaussianIntensity`, `imageGridL1Weight`, `imageGridL1Weight_fig2_pos_iff`,
  `imageGridL1Weight_fig2_mem_Ioc`, `imageGridL1Weight_fig2_eq_one_iff`,
  `vectorInducedWeight`, `isGraphWeight_vectorInducedWeight`.
- **Reconstructors, `graphLa+Ψ` objective, and standing hypotheses (Section 3)**:
  `reconstructorAt`, `PsiConvergence`, `psiConvergence_iff_seq`, `PsiStability`,
  `graphLaRegTerm`, `graphLaFunctional`, `graphLaFunctionalLp`, `IsGraphMinimizingSol`,
  `NullStability`, `UniformNullStability`, `invariantNullSpace`, `lem_null_stability`,
  `lem_null_stability_uniform`, `NullIntersection`, `KernelMeasureLipschitz`.

## Source correspondence

From `arXiv:2312.16936` (`revised2_graphLa+.tex`, `arXiv:2312.16936v2`):
- `\label{eq:Model_Equation}`, `\label{hypothesis:existence}`
  (`SECTION_the_model_setting.tex:4-6`): `ExistenceHypothesis`.
- `\label{def:graph}` (`SECTION_the_model_setting.tex:24-34`): `WeightedGraph.IsGraphWeight`,
  `IsPosNodeMeasure`.
- `\label{def:graph_Laplacian}` (`SECTION_the_model_setting.tex:45-51`): `graphLaplacianL1`,
  `graphLaplacianLp`, `WeightedGraph.measureLaplacian`.
- `\label{sssec:building_a_graph}`, `\label{def:induced_mu}`
  (`SECTION_the_model_setting.tex:70-90`): `WeightedGraph.distanceWeight`, `inducedWeight`,
  `IsInducedNodeMeasure`, `inducedLaplacianL1`.
- `\label{ssec:images_and_graphs}`, `\label{fig:example_image2graph}`
  (`SECTION_the_model_setting.tex:96-145`, `pic2graph1.tex`–`pic2graph4.tex`):
  `gaussianIntensity`, `imageGridL1Weight`, `imageGridL1Weight_fig2_pos_iff`,
  `imageGridL1Weight_fig2_mem_Ioc`, `imageGridL1Weight_fig2_eq_one_iff`, `vectorInducedWeight`.
- `\label{hypothesis:Psi_convergence}` (`SECTION_regularization.tex:7-12`): `PsiConvergence`,
  `psiConvergence_iff_seq`.
- `\label{hyp:stability}` (`SECTION_regularization.tex:14-19`): `PsiStability`.
- `\label{graphModel}` (`SECTION_regularization.tex:40-42`) & `\label{def:GammaFunctional}`
  (`SECTION_appendix.tex:19-21`): `graphLaRegTerm`, `graphLaFunctional`, `graphLaFunctionalLp`.
- `\label{def:graph-minimizing_solution}` (`SECTION_regularization.tex:86-91`):
  `IsGraphMinimizingSol`.
- `\label{hypothesis:null_stability}` (`SECTION_regularization.tex:99-101`): `NullStability`,
  `UniformNullStability`.
- `\label{lem:null_stability}` (`SECTION_regularization.tex:103-105`, proof
  `SECTION_appendix.tex:9-11`): `invariantNullSpace`, `lem_null_stability`,
  `lem_null_stability_uniform`.
- `\label{hypothesis:null_intersection}` (`SECTION_regularization.tex:112-114`): `NullIntersection`.
- `\label{hypothesis:differentiability}` (`SECTION_regularization.tex:120-122`):
  `KernelMeasureLipschitz`.
-/

public section

namespace Papers.arxiv_2312_16936

open Filter Set Topology WeightedGraph
open scoped ENNReal NNReal

/-! ### 1. Model Equation and Measure-Weighted Graph Laplacians -/

section ModelAndGraph

variable {P Y : Type*}

/-- Exact solvability of the unperturbed model equation $K x_{\mathrm{gt}} = y$, asserting the
existence of a ground-truth signal $x_{\mathrm{gt}}$ mapping to the noise-free datum $y$. -/
def ExistenceHypothesis [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (y : Y) : Prop :=
  ∃ x_gt : EuclideanSpace ℝ P, K x_gt = y

theorem existenceHypothesis_def [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (y : Y) :
    ExistenceHypothesis K y ↔ ∃ x_gt : EuclideanSpace ℝ P, K x_gt = y := by
  rfl

@[simp, grind =]
theorem existenceHypothesis_iff [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (y : Y) :
    ExistenceHypothesis K y ↔ ∃ x_gt : EuclideanSpace ℝ P, K x_gt = y := by
  rfl

/-- Strict positivity of a vertex measure $\mu : P \to (0, \infty)$ on every node $p \in P$. -/
def IsPosNodeMeasure (μ : P → ℝ) : Prop :=
  ∀ p : P, 0 < μ p

theorem isPosNodeMeasure_def (μ : P → ℝ) :
    IsPosNodeMeasure μ ↔ ∀ p : P, 0 < μ p := by
  rfl

@[simp, grind =]
theorem isPosNodeMeasure_iff (μ : P → ℝ) :
    IsPosNodeMeasure μ ↔ ∀ p : P, 0 < μ p := by
  rfl

/-- Continuous linear realization $\Delta : \ell^2(P) \to \ell^1(P)$ of the measure-weighted graph
Laplacian $(\Delta x)(p) = \mu(p)^{-1} \sum_{q \in P} w(p, q)\,(x(p) - x(q))$. -/
noncomputable def graphLaplacianL1 [Fintype P] (w : P → P → ℝ) (μ : P → ℝ) :
    EuclideanSpace ℝ P →L[ℝ] PiLp 1 (fun _ : P ↦ ℝ) :=
  measureLaplacianToL1 w μ

theorem graphLaplacianL1_def [Fintype P] (w : P → P → ℝ) (μ : P → ℝ) :
    graphLaplacianL1 w μ = measureLaplacianToL1 w μ := by
  rfl

@[simp, grind =]
theorem graphLaplacianL1_apply [Fintype P] (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) (p : P) :
    graphLaplacianL1 w μ x p = measureLaplacian w μ (WithLp.ofLp x) p := by
  rfl

theorem graphLaplacianL1_apply_eq_sum [Fintype P] (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) (p : P) :
    graphLaplacianL1 w μ x p = (μ p)⁻¹ * ∑ q : P, w p q * (x p - x q) := by
  rw [graphLaplacianL1_apply, measureLaplacian_eq_inv_mul_sum]

@[simp]
theorem norm_graphLaplacianL1_apply [Fintype P] (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) :
    ‖graphLaplacianL1 w μ x‖ = ∑ p : P, |measureLaplacian w μ (WithLp.ofLp x) p| := by
  rw [graphLaplacianL1_def, norm_measureLaplacianToL1_apply]

theorem mem_ker_graphLaplacianL1_iff [Fintype P] (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) :
    x ∈ LinearMap.ker (graphLaplacianL1 w μ).toLinearMap ↔
      measureLaplacian w μ (WithLp.ofLp x) = 0 := by
  rw [graphLaplacianL1_def, mem_ker_measureLaplacianToL1_iff]

/-- Continuous linear realization $\Delta : \ell^2(P) \to \ell^r(P)$ ($1 \le r \le \infty$) of the
measure-weighted graph Laplacian on a finite vertex set $P$. -/
noncomputable def graphLaplacianLp [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (w : P → P → ℝ) (μ : P → ℝ) :
    EuclideanSpace ℝ P →L[ℝ] PiLp r (fun _ : P ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp r (measureLaplacian w μ (WithLp.ofLp x))
      map_add' x y := by
        ext p
        exact measureLaplacian_add_of_finite w μ (WithLp.ofLp x) (WithLp.ofLp y) p
      map_smul' c x := by
        ext p
        exact measureLaplacian_smul w μ c (WithLp.ofLp x) p }

theorem graphLaplacianLp_def [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (w : P → P → ℝ) (μ : P → ℝ) (x : EuclideanSpace ℝ P) :
    graphLaplacianLp r w μ x = WithLp.toLp r (measureLaplacian w μ (WithLp.ofLp x)) := by
  rfl

@[simp, grind =]
theorem graphLaplacianLp_apply [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (w : P → P → ℝ) (μ : P → ℝ) (x : EuclideanSpace ℝ P) (p : P) :
    graphLaplacianLp r w μ x p = measureLaplacian w μ (WithLp.ofLp x) p := by
  rfl

theorem ker_graphLaplacianLp_eq_ker_graphLaplacianL1 [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (w : P → P → ℝ) (μ : P → ℝ) :
    LinearMap.ker (graphLaplacianLp r w μ).toLinearMap =
      LinearMap.ker (graphLaplacianL1 w μ).toLinearMap := by
  ext x
  rw [LinearMap.mem_ker, mem_ker_graphLaplacianL1_iff]
  constructor
  · intro hx
    rw [ContinuousLinearMap.coe_coe] at hx
    ext p
    have hp := congrArg (fun v : PiLp r (fun _ : P ↦ ℝ) ↦ v p) hx
    simpa only [graphLaplacianLp_apply, PiLp.zero_apply, Pi.zero_apply] using hp
  · intro hx
    rw [ContinuousLinearMap.coe_coe]
    ext p
    simp [hx]

end ModelAndGraph

/-! ### 2. Signal-Induced Graph Weights, Node Measures, and Image Graphs -/

section InducedGraphs

variable {P : Type*}

/-- Signal-induced edge-weight function $w_x(p, q) = w_{\mathrm{d}}(p, q)\,h_{\mathrm{i}}(|x(p) -
x(q)|)$ combining a geometric weight $w_{\mathrm{d}}$ and intensity kernel $h_{\mathrm{i}}$. -/
def inducedWeight (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : EuclideanSpace ℝ P) : P → P → ℝ :=
  intensityWeight wd hi (WithLp.ofLp x)

theorem inducedWeight_def (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : EuclideanSpace ℝ P) :
    inducedWeight wd hi x = intensityWeight wd hi (WithLp.ofLp x) := by
  rfl

@[simp, grind =]
theorem inducedWeight_apply (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : EuclideanSpace ℝ P) (p q : P) :
    inducedWeight wd hi x p q = wd p q * hi |x p - x q| := by
  rfl

/-- Modulating a graph weight $w_{\mathrm{d}}$ on a finite node set by a nonnegative intensity
kernel $h_{\mathrm{i}} \ge 0$ yields a valid symmetric loop-free graph weight. -/
theorem isGraphWeight_inducedWeight [Finite P] {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) (x : EuclideanSpace ℝ P) :
    IsGraphWeight (inducedWeight wd hi x) := by
  rw [inducedWeight_def]
  exact isGraphWeight_intensityWeight hwd hhi (WithLp.ofLp x)

theorem inducedWeight_pos_iff_of_pos {wd : P → P → ℝ} {hi : ℝ → ℝ} (hhi : ∀ t, 0 < hi t)
    (x : EuclideanSpace ℝ P) (p q : P) :
    0 < inducedWeight wd hi x p q ↔ 0 < wd p q := by
  rw [inducedWeight_def]
  exact intensityWeight_pos_iff_of_pos hhi (WithLp.ofLp x) p q

/-- Pointwise positivity $\mu_x(p) > 0$ of a signal-dependent node measure $\mu_x$ for all signals
$x \in \ell^2(P)$ and all nodes $p \in P$. -/
def IsInducedNodeMeasure (μ : EuclideanSpace ℝ P → P → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ P) (p : P), 0 < μ x p

theorem isInducedNodeMeasure_def (μ : EuclideanSpace ℝ P → P → ℝ) :
    IsInducedNodeMeasure μ ↔ ∀ (x : EuclideanSpace ℝ P) (p : P), 0 < μ x p := by
  rfl

@[simp, grind =]
theorem isInducedNodeMeasure_iff (μ : EuclideanSpace ℝ P → P → ℝ) :
    IsInducedNodeMeasure μ ↔ ∀ (x : EuclideanSpace ℝ P) (p : P), 0 < μ x p := by
  rfl

theorem IsInducedNodeMeasure.at_signal {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) (x : EuclideanSpace ℝ P) :
    IsPosNodeMeasure (μ x) := by
  rw [isPosNodeMeasure_def]
  exact isInducedNodeMeasure_def μ |>.mp hμ x

/-- Signal-induced $\ell^2(P) \to \ell^1(P)$ graph Laplacian $\Delta_x$ associated with the graph
$G_x = (w_x, \mu_x)$ induced by $x \in \ell^2(P)$. -/
noncomputable def inducedLaplacianL1 [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P →L[ℝ] PiLp 1 (fun _ : P ↦ ℝ) :=
  graphLaplacianL1 (inducedWeight wd hi x) (μ x)

theorem inducedLaplacianL1_def [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x : EuclideanSpace ℝ P) :
    inducedLaplacianL1 wd hi μ x = graphLaplacianL1 (inducedWeight wd hi x) (μ x) := by
  rfl

@[simp, grind =]
theorem inducedLaplacianL1_apply [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z u : EuclideanSpace ℝ P) (p : P) :
    inducedLaplacianL1 wd hi μ z u p =
      measureLaplacian (inducedWeight wd hi z) (μ z) (WithLp.ofLp u) p := by
  rfl

theorem inducedLaplacianL1_apply_eq_sum [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z u : EuclideanSpace ℝ P) (p : P) :
    inducedLaplacianL1 wd hi μ z u p =
      (μ z p)⁻¹ * ∑ q : P, inducedWeight wd hi z p q * (u p - u q) := by
  rw [inducedLaplacianL1_def, graphLaplacianL1_apply_eq_sum]

@[simp]
theorem norm_inducedLaplacianL1_apply [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z u : EuclideanSpace ℝ P) :
    ‖inducedLaplacianL1 wd hi μ z u‖ =
      ∑ p : P, |measureLaplacian (inducedWeight wd hi z) (μ z) (WithLp.ofLp u) p| := by
  rw [inducedLaplacianL1_def, norm_graphLaplacianL1_apply]

/-- Signal-induced $\ell^2(P) \to \ell^r(P)$ graph Laplacian $\Delta_x$ for $1 \le r \le \infty$. -/
noncomputable def inducedLaplacianLp [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ) (x : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P →L[ℝ] PiLp r (fun _ : P ↦ ℝ) :=
  graphLaplacianLp r (inducedWeight wd hi x) (μ x)

theorem inducedLaplacianLp_def [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ) (x : EuclideanSpace ℝ P) :
    inducedLaplacianLp r wd hi μ x = graphLaplacianLp r (inducedWeight wd hi x) (μ x) := by
  rfl

@[simp, grind =]
theorem inducedLaplacianLp_apply [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ)
    (z u : EuclideanSpace ℝ P) (p : P) :
    inducedLaplacianLp r wd hi μ z u p =
      measureLaplacian (inducedWeight wd hi z) (μ z) (WithLp.ofLp u) p := by
  rfl

/-- Gaussian photometric intensity kernel $h_{\mathrm{i}}(t) = \exp(-t^2 / \sigma^2)$. -/
noncomputable def gaussianIntensity (σ t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2 / σ ^ 2))

theorem gaussianIntensity_def (σ : ℝ) :
    gaussianIntensity σ = fun t ↦ Real.exp (-(t ^ 2 / σ ^ 2)) := by
  rfl

@[simp, grind =]
theorem gaussianIntensity_apply (σ t : ℝ) :
    gaussianIntensity σ t = Real.exp (-(t ^ 2 / σ ^ 2)) := by
  rfl

theorem gaussianIntensity_pos (σ t : ℝ) : 0 < gaussianIntensity σ t := by
  rw [gaussianIntensity_apply]
  exact Real.exp_pos _

theorem gaussianIntensity_nonneg (σ t : ℝ) : 0 ≤ gaussianIntensity σ t :=
  (gaussianIntensity_pos σ t).le

theorem gaussianIntensity_zero (σ : ℝ) : gaussianIntensity σ 0 = 1 := by
  simp

theorem gaussianIntensity_neg (σ t : ℝ) : gaussianIntensity σ (-t) = gaussianIntensity σ t := by
  simp

theorem gaussianIntensity_le_one (σ t : ℝ) : gaussianIntensity σ t ≤ 1 := by
  rw [gaussianIntensity_apply, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (sq_nonneg t) (sq_nonneg σ)

theorem gaussianIntensity_eq_one_iff {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    gaussianIntensity σ t = 1 ↔ t = 0 := by
  rw [gaussianIntensity_apply, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff, sq_eq_zero_iff,
    sq_eq_zero_iff]
  exact or_iff_left hσ

/-- Gray-scale 2D image-grid edge-weight function
$w_x(p, q) = \mathbf{1}_{(0, R]}(\|p - q\|_1)\,\exp(-|x(p) - x(q)|^2 / \sigma^2)$ on an
$H \times W$ pixel grid. -/
noncomputable def imageGridL1Weight (H W : ℕ) (R σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) : (Fin H × Fin W) → (Fin H × Fin W) → ℝ :=
  inducedWeight (indicatorIocWeight gridL1Dist R) (gaussianIntensity σ) x

theorem imageGridL1Weight_def (H W : ℕ) (R σ : ℝ) (x : EuclideanSpace ℝ (Fin H × Fin W)) :
    imageGridL1Weight H W R σ x =
      inducedWeight (indicatorIocWeight gridL1Dist R) (gaussianIntensity σ) x := by
  rfl

@[simp, grind =]
theorem imageGridL1Weight_apply (H W : ℕ) (R σ : ℝ) (x : EuclideanSpace ℝ (Fin H × Fin W))
    (p q : Fin H × Fin W) :
    imageGridL1Weight H W R σ x p q =
      indicatorIocWeight gridL1Dist R p q * gaussianIntensity σ |x p - x q| := by
  rfl

theorem isGraphWeight_imageGridL1Weight (H W : ℕ) (R σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) :
    IsGraphWeight (imageGridL1Weight H W R σ x) := by
  rw [imageGridL1Weight_def]
  exact isGraphWeight_inducedWeight (isGraphWeight_indicatorIocWeight_gridL1 H W R)
    (gaussianIntensity_nonneg σ) x

private lemma abs_natCast_sub_eq_natCast (a b : ℕ) :
    ∃ k : ℕ, |(a : ℝ) - (b : ℝ)| = (k : ℝ) := by
  rcases le_total a b with hab | hba
  · refine ⟨b - a, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)), Nat.cast_sub hab]
  · refine ⟨a - b, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba)), Nat.cast_sub hba]

private lemma gridL1Dist_eq_natCast {H W : ℕ} (p q : Fin H × Fin W) :
    ∃ k : ℕ, gridL1Dist p q = (k : ℝ) := by
  obtain ⟨k₁, hk₁⟩ := abs_natCast_sub_eq_natCast p.1.val q.1.val
  obtain ⟨k₂, hk₂⟩ := abs_natCast_sub_eq_natCast p.2.val q.2.val
  refine ⟨k₁ + k₂, ?_⟩
  rw [gridL1Dist_apply, hk₁, hk₂, Nat.cast_add]

/-- On the $7 \times 7$ pixel grid with unit $\ell^1$ threshold $R = 1$, two pixels have a positive
edge weight if and only if they are nearest grid neighbors ($\|p - q\|_1 = 1$). -/
theorem imageGridL1Weight_fig2_pos_iff (σ : ℝ) (x : EuclideanSpace ℝ (Fin 7 × Fin 7))
    (p q : Fin 7 × Fin 7) :
    0 < imageGridL1Weight 7 7 1 σ x p q ↔ gridL1Dist p q = 1 := by
  rw [imageGridL1Weight_def, inducedWeight_pos_iff_of_pos (gaussianIntensity_pos σ),
    indicatorIocWeight_pos_iff]
  constructor
  · rintro ⟨hpos, hle⟩
    obtain ⟨k, hk⟩ := gridL1Dist_eq_natCast p q
    rw [hk] at hpos hle ⊢
    have hk_pos : 0 < k := Nat.cast_pos.mp hpos
    have hk_le : k ≤ 1 := by exact_mod_cast hle
    have hk1 : k = 1 := Nat.le_antisymm hk_le hk_pos
    simp [hk1]
  · intro h1
    rw [h1]
    exact ⟨zero_lt_one, le_rfl⟩

/-- On the $7 \times 7$ pixel grid with $R = 1$, every nearest-neighbor edge has Gaussian weight in
$(0, 1]$. -/
theorem imageGridL1Weight_fig2_mem_Ioc (σ : ℝ) (x : EuclideanSpace ℝ (Fin 7 × Fin 7))
    {p q : Fin 7 × Fin 7} (hpq : gridL1Dist p q = 1) :
    imageGridL1Weight 7 7 1 σ x p q ∈ Set.Ioc 0 1 := by
  have hind : indicatorIocWeight gridL1Dist 1 p q = 1 :=
    indicatorIocWeight_eq_one_of_mem (by linarith) (by linarith)
  rw [imageGridL1Weight_apply, hind, one_mul]
  exact ⟨gaussianIntensity_pos σ _, gaussianIntensity_le_one σ _⟩

/-- On the $7 \times 7$ pixel grid with $R = 1$ and $\sigma \ne 0$, an edge attains the maximum
weight $1$ if and only if the two pixels are nearest grid neighbors with identical intensity. -/
theorem imageGridL1Weight_fig2_eq_one_iff {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 7 × Fin 7)) (p q : Fin 7 × Fin 7) :
    imageGridL1Weight 7 7 1 σ x p q = 1 ↔ gridL1Dist p q = 1 ∧ x p = x q := by
  constructor
  · intro h1
    have hpos : 0 < imageGridL1Weight 7 7 1 σ x p q := by linarith
    have hadj : gridL1Dist p q = 1 := (imageGridL1Weight_fig2_pos_iff σ x p q).mp hpos
    refine ⟨hadj, ?_⟩
    have hind : indicatorIocWeight gridL1Dist 1 p q = 1 :=
      indicatorIocWeight_eq_one_of_mem (by linarith) (by linarith)
    rw [imageGridL1Weight_apply, hind, one_mul, gaussianIntensity_eq_one_iff hσ,
      abs_eq_zero, sub_eq_zero] at h1
    exact h1
  · rintro ⟨hadj, hxeq⟩
    have hind : indicatorIocWeight gridL1Dist 1 p q = 1 :=
      indicatorIocWeight_eq_one_of_mem (by linarith) (by linarith)
    rw [imageGridL1Weight_apply, hind, one_mul, hxeq, sub_self, abs_zero, gaussianIntensity_zero]

/-- Multi-channel vector-valued signal edge-weight function
$w_x(p, q) = w_{\mathrm{d}}(p, q)\,h_{\mathrm{i}}(\|x(p) - x(q)\|)$ for vector-valued signals
$x : P \to E$ (such as RGB images $E = \mathbb{R}^3$). -/
def vectorInducedWeight {E : Type*} [SeminormedAddCommGroup E]
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : P → E) (p q : P) : ℝ :=
  wd p q * hi ‖x p - x q‖

theorem vectorInducedWeight_def {E : Type*} [SeminormedAddCommGroup E]
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : P → E) :
    vectorInducedWeight wd hi x = fun p q ↦ wd p q * hi ‖x p - x q‖ := by
  rfl

@[simp, grind =]
theorem vectorInducedWeight_apply {E : Type*} [SeminormedAddCommGroup E]
    (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : P → E) (p q : P) :
    vectorInducedWeight wd hi x p q = wd p q * hi ‖x p - x q‖ := by
  rfl

/-- On a finite node set, `vectorInducedWeight` defines a valid symmetric loop-free graph weight
whenever $w_{\mathrm{d}}$ is a graph weight and $h_{\mathrm{i}} \ge 0$. -/
theorem isGraphWeight_vectorInducedWeight [Finite P] {E : Type*} [SeminormedAddCommGroup E]
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) (x : P → E) :
    IsGraphWeight (vectorInducedWeight wd hi x) := by
  rw [isGraphWeight_iff]
  refine ⟨fun p q ↦ ?_, fun p q ↦ ?_, fun p ↦ ?_, fun _ ↦ Summable.of_finite⟩
  · rw [vectorInducedWeight_apply]
    exact mul_nonneg (hwd.nonneg p q) (hhi _)
  · rw [vectorInducedWeight_apply, vectorInducedWeight_apply, hwd.symm p q,
      norm_sub_rev (x p) (x q)]
  · rw [vectorInducedWeight_apply, hwd.diag p, zero_mul]

end InducedGraphs

/-! ### 3. Reconstructors, `graphLa+Ψ` Variational Method, and Standing Hypotheses -/

section RegularizationSetup

variable {Θ_space P Y X : Type*}

/-- Preliminary reconstruction $\Psi^\delta_\Theta = \Psi_{\Theta(\delta, y^\delta)}(y^\delta)$
evaluated at noise level $\delta$ and observed datum $y^\delta$. -/
def reconstructorAt (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (δ : ℝ) (y_δ : Y) : X :=
  Ψ (Θ_rule δ y_δ) y_δ

theorem reconstructorAt_def (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) :
    reconstructorAt Ψ Θ_rule = fun δ y_δ ↦ Ψ (Θ_rule δ y_δ) y_δ := by
  rfl

@[simp, grind =]
theorem reconstructorAt_apply (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (δ : ℝ) (y_δ : Y) :
    reconstructorAt Ψ Θ_rule δ y_δ = Ψ (Θ_rule δ y_δ) y_δ := by
  rfl

/-- Convergence hypothesis on the preliminary reconstructor family $(\Psi_\Theta, \Theta)$: as the
noise level $\delta \to 0^+$, $\Psi_{\Theta(\delta, y^\delta)}(y^\delta) \to x_0$ uniformly over
observations $y^\delta$ satisfying $\|y^\delta - y\| \le \delta$. -/
def PsiConvergence [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X]
    (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (y : Y) (x₀ : X) : Prop :=
  ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ y_δ : Y, ‖y_δ - y‖ ≤ δ →
    ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖ < ε

theorem psiConvergence_def [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X]
    (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (y : Y) (x₀ : X) :
    PsiConvergence Ψ Θ_rule y x₀ ↔
      ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ y_δ : Y, ‖y_δ - y‖ ≤ δ →
        ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖ < ε := by
  rfl

@[simp, grind =]
theorem psiConvergence_iff [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X]
    (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (y : Y) (x₀ : X) :
    PsiConvergence Ψ Θ_rule y x₀ ↔
      ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ y_δ : Y, ‖y_δ - y‖ ≤ δ →
        ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖ < ε := by
  rfl

/-- Under `PsiConvergence`, any noisy sequence $(y^{\delta_k})$ with $\delta_k > 0$,
$\delta_k \to 0$, and $\|y^{\delta_k} - y\| \le \delta_k$ satisfies
$\Psi_{\Theta(\delta_k, y^{\delta_k})}(y^{\delta_k}) \to x_0$. -/
theorem PsiConvergence.tendsto_seq [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X]
    {Ψ : Θ_space → Y → X} {Θ_rule : ℝ → Y → Θ_space} {y : Y} {x₀ : X}
    (hconv : PsiConvergence Ψ Θ_rule y x₀) {δ_seq : ℕ → ℝ} {y_seq : ℕ → Y}
    (hδ_pos : ∀ k, 0 < δ_seq k) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    (hnoise : ∀ k, ‖y_seq k - y‖ ≤ δ_seq k) :
    Tendsto (fun k ↦ reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) atTop (𝓝 x₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hbound⟩ := (psiConvergence_def Ψ Θ_rule y x₀).mp hconv ε hε
  have hev : ∀ᶠ k in atTop, δ_seq k < δ₀ :=
    hδ_lim.eventually (gt_mem_nhds hδ₀_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  exact hbound (δ_seq k) (hδ_pos k) (hN k hk).le (y_seq k) (hnoise k)

/-- Equivalence between the uniform $\delta \to 0^+$ formulation of `PsiConvergence` and sequential
convergence along all positive zero-noise sequences $\delta_k \to 0$ with $\|y^{\delta_k} - y\| \le
\delta_k$. -/
theorem psiConvergence_iff_seq [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X]
    (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (y : Y) (x₀ : X) :
    PsiConvergence Ψ Θ_rule y x₀ ↔
      ∀ (δ_seq : ℕ → ℝ) (y_seq : ℕ → Y), (∀ k, 0 < δ_seq k) →
        Tendsto δ_seq atTop (𝓝 0) → (∀ k, ‖y_seq k - y‖ ≤ δ_seq k) →
        Tendsto (fun k ↦ reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) atTop (𝓝 x₀) := by
  constructor
  · intro hconv δ_seq y_seq hpos hlim hnoise
    exact hconv.tendsto_seq hpos hlim hnoise
  · intro hseq
    by_contra hnot
    rw [psiConvergence_def] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hex : ∀ k : ℕ, ∃ p : ℝ × Y,
        0 < p.1 ∧ p.1 ≤ 1 / ((k : ℝ) + 1) ∧ ‖p.2 - y‖ ≤ p.1 ∧
          ε ≤ ‖reconstructorAt Ψ Θ_rule p.1 p.2 - x₀‖ := by
      intro k
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ_pos, hδ_le, y_δ, hy_δ, hge⟩ := hbad (1 / ((k : ℝ) + 1)) hkpos
      exact ⟨(δ, y_δ), hδ_pos, hδ_le, hy_δ, hge⟩
    choose p hp_pos hp_le hp_noise hp_ge using hex
    have hlim : Tendsto (fun k ↦ (p k).1) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (hp_pos k).le) hp_le
        tendsto_one_div_add_atTop_nhds_zero_nat
    have htend := hseq (fun k ↦ (p k).1) (fun k ↦ (p k).2) hp_pos hlim hp_noise
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend ε hε
    have hlt := hN N le_rfl
    rw [dist_eq_norm] at hlt
    linarith [hp_ge N]

/-- Sequential stability hypothesis on $(\Psi_\Theta, \Theta)$ at fixed $(\delta, y^\delta)$:
for any sequences $\delta_k \to \delta$ and $y^{\delta_k} \to y^\delta$, both
$\Theta(\delta_k, y^{\delta_k}) \to \Theta(\delta, y^\delta)$ and
$\Psi_{\Theta(\delta_k, y^{\delta_k})}(y^{\delta_k}) \to \Psi_{\Theta(\delta, y^\delta)}(y^\delta)$.
-/
def PsiStability [TopologicalSpace Θ_space] [TopologicalSpace Y] [TopologicalSpace X]
    (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (δ : ℝ) (y_δ : Y) : Prop :=
  ∀ (δ_seq : ℕ → ℝ) (y_seq : ℕ → Y),
    Tendsto δ_seq atTop (𝓝 δ) → Tendsto y_seq atTop (𝓝 y_δ) →
    Tendsto (fun k ↦ Θ_rule (δ_seq k) (y_seq k)) atTop (𝓝 (Θ_rule δ y_δ)) ∧
      Tendsto (fun k ↦ reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) atTop
        (𝓝 (reconstructorAt Ψ Θ_rule δ y_δ))

theorem psiStability_def [TopologicalSpace Θ_space] [TopologicalSpace Y] [TopologicalSpace X]
    (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (δ : ℝ) (y_δ : Y) :
    PsiStability Ψ Θ_rule δ y_δ ↔
      ∀ (δ_seq : ℕ → ℝ) (y_seq : ℕ → Y),
        Tendsto δ_seq atTop (𝓝 δ) → Tendsto y_seq atTop (𝓝 y_δ) →
        Tendsto (fun k ↦ Θ_rule (δ_seq k) (y_seq k)) atTop (𝓝 (Θ_rule δ y_δ)) ∧
          Tendsto (fun k ↦ reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) atTop
            (𝓝 (reconstructorAt Ψ Θ_rule δ y_δ)) := by
  rfl

@[simp, grind =]
theorem psiStability_iff [TopologicalSpace Θ_space] [TopologicalSpace Y] [TopologicalSpace X]
    (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space) (δ : ℝ) (y_δ : Y) :
    PsiStability Ψ Θ_rule δ y_δ ↔
      ∀ (δ_seq : ℕ → ℝ) (y_seq : ℕ → Y),
        Tendsto δ_seq atTop (𝓝 δ) → Tendsto y_seq atTop (𝓝 y_δ) →
        Tendsto (fun k ↦ Θ_rule (δ_seq k) (y_seq k)) atTop (𝓝 (Θ_rule δ y_δ)) ∧
          Tendsto (fun k ↦ reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) atTop
            (𝓝 (reconstructorAt Ψ Θ_rule δ y_δ)) := by
  rfl

/-- Data-dependent graph-Laplacian $\ell^1$ regularization penalty
$\mathcal{R}(x; z) = \|\Delta_z x\|_1$ evaluated at reference reconstruction $z \in \ell^2(P)$. -/
noncomputable def graphLaRegTerm [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z x : EuclideanSpace ℝ P) : ℝ :=
  ‖inducedLaplacianL1 wd hi μ z x‖

theorem graphLaRegTerm_def [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) :
    graphLaRegTerm wd hi μ z = fun x ↦ ‖inducedLaplacianL1 wd hi μ z x‖ := by
  rfl

@[simp, grind =]
theorem graphLaRegTerm_apply [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z x : EuclideanSpace ℝ P) :
    graphLaRegTerm wd hi μ z x = ‖inducedLaplacianL1 wd hi μ z x‖ := by
  rfl

/-- The `graphLa+Ψ` variational Tikhonov objective functional
$\Gamma(x) = \frac{1}{2}\|K x - y^\delta\|_2^2 + \alpha \|\Delta_z x\|_1$ with graph Laplacian
induced by $z \in \ell^2(P)$ (typically $z = \Psi^\delta_\Theta$ or $z = x_0$). -/
noncomputable def graphLaFunctional [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y) (α : ℝ)
    (x : EuclideanSpace ℝ P) : ℝ :=
  K.variationalTikhonovObj (inducedLaplacianL1 wd hi μ z) y_δ α x

theorem graphLaFunctional_def [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y) (α : ℝ) :
    graphLaFunctional K wd hi μ z y_δ α =
      K.variationalTikhonovObj (inducedLaplacianL1 wd hi μ z) y_δ α := by
  rfl

@[simp, grind =]
theorem graphLaFunctional_apply [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y) (α : ℝ)
    (x : EuclideanSpace ℝ P) :
    graphLaFunctional K wd hi μ z y_δ α x =
      (1 / 2 : ℝ) * ‖K x - y_δ‖ ^ 2 + α * ‖inducedLaplacianL1 wd hi μ z x‖ := by
  rw [graphLaFunctional_def, K.variationalTikhonovObj_def]

theorem graphLaFunctional_nonneg [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y)
    {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ P) :
    0 ≤ graphLaFunctional K wd hi μ z y_δ α x := by
  rw [graphLaFunctional_def]
  exact K.variationalTikhonovObj_nonneg (inducedLaplacianL1 wd hi μ z) y_δ hα x

theorem continuous_graphLaFunctional [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y) (α : ℝ) :
    Continuous (graphLaFunctional K wd hi μ z y_δ α) := by
  rw [graphLaFunctional_def]
  exact K.continuous_variationalTikhonovObj (inducedLaplacianL1 wd hi μ z) y_δ α

theorem convexOn_graphLaFunctional [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y)
    {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (graphLaFunctional K wd hi μ z y_δ α) := by
  rw [graphLaFunctional_def]
  exact K.convexOn_variationalTikhonovObj (inducedLaplacianL1 wd hi μ z) y_δ hα

/-- Generalized $\ell^r$-regularized `graphLa+Ψ` objective functional
$\frac{1}{2}\|K x - y^\delta\|_2^2 + \alpha \|\Delta_z x\|_r$ for $1 \le r \le \infty$. -/
noncomputable def graphLaFunctionalLp [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y) (α : ℝ)
    (x : EuclideanSpace ℝ P) : ℝ :=
  K.variationalTikhonovObj (inducedLaplacianLp r wd hi μ z) y_δ α x

theorem graphLaFunctionalLp_def [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y) (α : ℝ) :
    graphLaFunctionalLp r K wd hi μ z y_δ α =
      K.variationalTikhonovObj (inducedLaplacianLp r wd hi μ z) y_δ α := by
  rfl

@[simp, grind =]
theorem graphLaFunctionalLp_apply [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (z : EuclideanSpace ℝ P) (y_δ : Y) (α : ℝ)
    (x : EuclideanSpace ℝ P) :
    graphLaFunctionalLp r K wd hi μ z y_δ α x =
      (1 / 2 : ℝ) * ‖K x - y_δ‖ ^ 2 + α * ‖inducedLaplacianLp r wd hi μ z x‖ := by
  rw [graphLaFunctionalLp_def, K.variationalTikhonovObj_def]

/-- Graph-minimizing solution $x_{\mathrm{sol}}$ of $K x = y$ with respect to the limit signal
$x_0$, satisfying $K x_{\mathrm{sol}} = y$ and
$\|\Delta_{x_0} x_{\mathrm{sol}}\|_1 = \min \{ \|\Delta_{x_0} x\|_1 \mid K x = y \}$. -/
def IsGraphMinimizingSol [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) (y : Y)
    (x_sol : EuclideanSpace ℝ P) : Prop :=
  K.IsPenaltyMinSol (inducedLaplacianL1 wd hi μ x₀) y x_sol

theorem isGraphMinimizingSol_def [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) (y : Y)
    (x_sol : EuclideanSpace ℝ P) :
    IsGraphMinimizingSol K wd hi μ x₀ y x_sol ↔
      K.IsPenaltyMinSol (inducedLaplacianL1 wd hi μ x₀) y x_sol := by
  rfl

@[simp, grind =]
theorem isGraphMinimizingSol_iff [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) (y : Y)
    (x_sol : EuclideanSpace ℝ P) :
    IsGraphMinimizingSol K wd hi μ x₀ y x_sol ↔
      K x_sol = y ∧ ∀ x : EuclideanSpace ℝ P, K x = y →
        ‖inducedLaplacianL1 wd hi μ x₀ x_sol‖ ≤ ‖inducedLaplacianL1 wd hi μ x₀ x‖ := by
  rw [isGraphMinimizingSol_def, K.isPenaltyMinSol_iff]

theorem isGraphMinimizingSol_iff_eq_sInf [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) (y : Y)
    (x_sol : EuclideanSpace ℝ P) :
    IsGraphMinimizingSol K wd hi μ x₀ y x_sol ↔
      K x_sol = y ∧ ‖inducedLaplacianL1 wd hi μ x₀ x_sol‖ =
        sInf ((fun x : EuclideanSpace ℝ P ↦ ‖inducedLaplacianL1 wd hi μ x₀ x‖) ''
          {x : EuclideanSpace ℝ P | K x = y}) := by
  rw [isGraphMinimizingSol_def, K.isPenaltyMinSol_iff_eq_sInf]

/-- Support-positivity equivalence $w_z(p, q) > 0 \iff w_{x_0}(p, q) > 0$ between the edge weights
induced by $z$ and by $x_0$. -/
def NullStability (wd : P → P → ℝ) (hi : ℝ → ℝ) (z x₀ : EuclideanSpace ℝ P) : Prop :=
  ∀ p q : P, 0 < inducedWeight wd hi z p q ↔ 0 < inducedWeight wd hi x₀ p q

theorem nullStability_def (wd : P → P → ℝ) (hi : ℝ → ℝ) (z x₀ : EuclideanSpace ℝ P) :
    NullStability wd hi z x₀ ↔
      ∀ p q : P, 0 < inducedWeight wd hi z p q ↔ 0 < inducedWeight wd hi x₀ p q := by
  rfl

@[simp, grind =]
theorem nullStability_iff (wd : P → P → ℝ) (hi : ℝ → ℝ) (z x₀ : EuclideanSpace ℝ P) :
    NullStability wd hi z x₀ ↔
      ∀ p q : P, 0 < inducedWeight wd hi z p q ↔ 0 < inducedWeight wd hi x₀ p q := by
  rfl

/-- Uniform support-positivity equivalence $w_{\Psi^\delta_\Theta}(p, q) > 0 \iff w_{x_0}(p, q) > 0$
across all positive noise levels $\delta > 0$ and noisy observations $y^\delta \in Y$. -/
def UniformNullStability (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (Ψ : Θ_space → Y → EuclideanSpace ℝ P) (Θ_rule : ℝ → Y → Θ_space)
    (x₀ : EuclideanSpace ℝ P) : Prop :=
  ∀ δ > 0, ∀ y_δ : Y, NullStability wd hi (reconstructorAt Ψ Θ_rule δ y_δ) x₀

theorem uniformNullStability_def (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (Ψ : Θ_space → Y → EuclideanSpace ℝ P) (Θ_rule : ℝ → Y → Θ_space)
    (x₀ : EuclideanSpace ℝ P) :
    UniformNullStability wd hi Ψ Θ_rule x₀ ↔
      ∀ δ > 0, ∀ y_δ : Y, NullStability wd hi (reconstructorAt Ψ Θ_rule δ y_δ) x₀ := by
  rfl

@[simp, grind =]
theorem uniformNullStability_iff (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (Ψ : Θ_space → Y → EuclideanSpace ℝ P) (Θ_rule : ℝ → Y → Θ_space)
    (x₀ : EuclideanSpace ℝ P) :
    UniformNullStability wd hi Ψ Θ_rule x₀ ↔
      ∀ δ > 0, ∀ y_δ : Y, NullStability wd hi (reconstructorAt Ψ Θ_rule δ y_δ) x₀ := by
  rfl

/-- The reference null space $V = \ker(\Delta_{x_0}) \subseteq \ell^2(P)$ of the limit graph
Laplacian. -/
noncomputable def invariantNullSpace [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) :
    Submodule ℝ (EuclideanSpace ℝ P) :=
  LinearMap.ker (inducedLaplacianL1 wd hi μ x₀).toLinearMap

theorem invariantNullSpace_def [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) :
    invariantNullSpace wd hi μ x₀ = LinearMap.ker (inducedLaplacianL1 wd hi μ x₀).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_invariantNullSpace_iff [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ u : EuclideanSpace ℝ P) :
    u ∈ invariantNullSpace wd hi μ x₀ ↔ inducedLaplacianL1 wd hi μ x₀ u = 0 := by
  rw [invariantNullSpace_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- **Kernel invariance of the signal-induced graph Laplacian**: whenever $w_z$ and $w_{x_0}$ have
identical positivity sets and $\mu_z, \mu_{x_0} > 0$, the null space of $\Delta_z$ coincides with
the invariant subspace $V = \ker(\Delta_{x_0})$ (characterized by constancy on the connected
components of the support graph). -/
theorem lem_null_stability [Fintype P] {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) {z x₀ : EuclideanSpace ℝ P}
    (hnull : NullStability wd hi z x₀) :
    LinearMap.ker (inducedLaplacianL1 wd hi μ z).toLinearMap =
      invariantNullSpace wd hi μ x₀ := by
  rw [invariantNullSpace_def, inducedLaplacianL1_def, inducedLaplacianL1_def,
    graphLaplacianL1_def, graphLaplacianL1_def]
  exact ker_measureLaplacianToL1_eq_of_pos_iff
    (isGraphWeight_inducedWeight hwd hhi z) (isGraphWeight_inducedWeight hwd hhi x₀)
    (isInducedNodeMeasure_def μ |>.mp hμ z) (isInducedNodeMeasure_def μ |>.mp hμ x₀)
    ((nullStability_def wd hi z x₀).mp hnull)

/-- Uniform form of kernel invariance across all preliminary reconstructions $\Psi^\delta_\Theta$
($\delta > 0$, $y^\delta \in Y$): there exists an invariant subspace $V \subseteq \ell^2(P)$ such
that $\ker(\Delta_{\Psi^\delta_\Theta}) = \ker(\Delta_{x_0}) = V$ for every $\delta > 0$ and
$y^\delta \in Y$. -/
theorem lem_null_stability_uniform [Fintype P] {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) {μ : EuclideanSpace ℝ P → P → ℝ}
    (hμ : IsInducedNodeMeasure μ) {Ψ : Θ_space → Y → EuclideanSpace ℝ P}
    {Θ_rule : ℝ → Y → Θ_space} {x₀ : EuclideanSpace ℝ P}
    (hnull : UniformNullStability wd hi Ψ Θ_rule x₀) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ P),
      LinearMap.ker (inducedLaplacianL1 wd hi μ x₀).toLinearMap = V ∧
      ∀ δ > 0, ∀ y_δ : Y,
        LinearMap.ker (inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ)).toLinearMap =
          V :=
  ⟨invariantNullSpace wd hi μ x₀, (invariantNullSpace_def wd hi μ x₀).symm, fun δ hδ y_δ ↦
    lem_null_stability hwd hhi hμ ((uniformNullStability_def wd hi Ψ Θ_rule x₀).mp hnull δ hδ y_δ)⟩

theorem ker_inducedLaplacianLp_eq_invariantNullSpace [Fintype P] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {wd : P → P → ℝ} (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t)
    {μ : EuclideanSpace ℝ P → P → ℝ} (hμ : IsInducedNodeMeasure μ)
    {z x₀ : EuclideanSpace ℝ P} (hnull : NullStability wd hi z x₀) :
    LinearMap.ker (inducedLaplacianLp r wd hi μ z).toLinearMap =
      invariantNullSpace wd hi μ x₀ := by
  rw [inducedLaplacianLp_def, ker_graphLaplacianLp_eq_ker_graphLaplacianL1,
    ← inducedLaplacianL1_def, lem_null_stability hwd hhi hμ hnull]

/-- Trivial intersection condition $\ker(K) \cap V = \{0\}$ between the forward operator kernel and
the invariant graph-Laplacian null space $V = \ker(\Delta_{x_0})$. -/
def NullIntersection [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) : Prop :=
  LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓ invariantNullSpace wd hi μ x₀ = ⊥

theorem nullIntersection_def [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) :
    NullIntersection K wd hi μ x₀ ↔
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓ invariantNullSpace wd hi μ x₀ = ⊥ := by
  rfl

@[simp, grind =]
theorem nullIntersection_iff [Fintype P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : EuclideanSpace ℝ P →L[ℝ] Y) (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) (x₀ : EuclideanSpace ℝ P) :
    NullIntersection K wd hi μ x₀ ↔
      LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) ⊓ invariantNullSpace wd hi μ x₀ = ⊥ := by
  rfl

/-- Global Lipschitz regularity of the photometric intensity kernel $h_{\mathrm{i}} : \mathbb{R} \to
\mathbb{R}$ and of each node-measure coordinate map $x \mapsto \mu_x(p)$ ($p \in P$). -/
def KernelMeasureLipschitz [Fintype P] (hi : ℝ → ℝ) (μ : EuclideanSpace ℝ P → P → ℝ) : Prop :=
  (∃ L' : ℝ≥0, LipschitzWith L' hi) ∧
    (∀ p : P, ∃ L'' : ℝ≥0, LipschitzWith L'' (fun x : EuclideanSpace ℝ P ↦ μ x p))

theorem kernelMeasureLipschitz_def [Fintype P] (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) :
    KernelMeasureLipschitz hi μ ↔
      (∃ L' : ℝ≥0, LipschitzWith L' hi) ∧
        (∀ p : P, ∃ L'' : ℝ≥0, LipschitzWith L'' (fun x : EuclideanSpace ℝ P ↦ μ x p)) := by
  rfl

@[simp, grind =]
theorem kernelMeasureLipschitz_iff [Fintype P] (hi : ℝ → ℝ)
    (μ : EuclideanSpace ℝ P → P → ℝ) :
    KernelMeasureLipschitz hi μ ↔
      (∃ L' : ℝ≥0, LipschitzWith L' hi) ∧
        (∀ p : P, ∃ L'' : ℝ≥0, LipschitzWith L'' (fun x : EuclideanSpace ℝ P ↦ μ x p)) := by
  rfl

end RegularizationSetup

end Papers.arxiv_2312_16936
