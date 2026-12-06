module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Ciszewski, Jakob Söhl, Ton Leenen,
   Bart van Trigt, Geurt Jongbloed, "Testing for no effect in regression problems: a permutation
   approach", arXiv:2305.02685 (v1), https://arxiv.org/abs/2305.02685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import Papers.arxiv_2305_02685.PermutationInvariance

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Linear Regression and Feedforward Neural Network Function Classes

Formalizes the regression hypothesis classes $\mathcal{F}_{\mathrm{LR}}$ and
$\mathcal{F}_{\mathrm{NN}}(d_1, \dots, d_k)$ of Section 2.2 (`lines 342–345`), Section 3.1, and
Appendix A (`lines 518–812`) of Ciszewski, Söhl, Leenen, van Trigt, and Jongbloed
(`arXiv:2305.02685v1`) on canonical `NeuralNetwork.ANN` architectures:

- **Linear regression classes $\mathcal{F}_{\mathrm{LR}}$**: Affine predictors
  $x \mapsto \langle \beta, x \rangle + \alpha$ (`linearRegressionClass`) and homogeneous linear
  predictors $x \mapsto \langle \beta, x \rangle$ (`homogeneousLinearRegressionClass`) on
  `EuclideanSpace ℝ (Fin d)`, Borel measurability (`measurable_of_mem_linearRegressionClass`),
  constant-containment (`const_mem_linearRegressionClass`), guaranteed nonnegativity
  $0 \le R^2 \le 1$ (`linearRegression_sampleRSquared_nonneg`), and existence of an exact
  least-squares minimizer via orthogonal projection
  (`exists_linearRegression_empiricalRiskMinimizer`).
- **Feedforward neural network classes $\mathcal{F}_{\mathrm{NN}}(d_1, \dots, d_k)$**:
  Coordinate-space (`feedforwardNetClass`) and Euclidean-space (`feedforwardNetEuclidClass`)
  scalar-output network classes built on `NeuralNetwork.ANN`, exact bridge theorems
  `feedforwardNetClass_relu_eq_reluArchClass` and
  `feedforwardNetEuclidClass_relu_eq_reluEuclidArchClass` connecting ReLU networks to
  `NeuralNetwork.reluArchClass` and `NeuralNetwork.reluEuclidArchClass`, Borel measurability,
  universal constant-containment (`const_mem_feedforwardNetClass`), guaranteed $0 \le R^2$
  (`feedforwardNet_sampleRSquared_nonneg`), and exact representation of coordinate projections by
  ReLU networks with hidden widths $\ge 2$ (`coord_mem_feedforwardNetClass_relu`, covering
  $\mathcal{F}_{\mathrm{NN}}(30, 30, 30)$ and $\mathcal{F}_{\mathrm{NN}}(300, 300, 300)$).
- **Bias-free networks (`Section 2.2`, `lines 342–345`)**: `noBiasFeedforwardNetClass` and the
  explicit counterexample `exists_noBiasFeedforwardNet_sampleRSquared_neg` showing $R^2 < 0$ for an
  empirical quadratic risk minimizer when bias units are omitted.

## Main declarations

- `Papers.arxiv_2305_02685.linearRegressionClass`,
  `Papers.arxiv_2305_02685.homogeneousLinearRegressionClass`,
  `Papers.arxiv_2305_02685.measurable_of_mem_linearRegressionClass`,
  `Papers.arxiv_2305_02685.const_mem_linearRegressionClass`,
  `Papers.arxiv_2305_02685.linearRegression_sampleRSquared_nonneg`,
  `Papers.arxiv_2305_02685.exists_linearRegression_empiricalRiskMinimizer`.
- `Papers.arxiv_2305_02685.feedforwardNetClass`,
  `Papers.arxiv_2305_02685.feedforwardNetEuclidClass`,
  `Papers.arxiv_2305_02685.feedforwardNetClass_relu_eq_reluArchClass`,
  `Papers.arxiv_2305_02685.feedforwardNetEuclidClass_relu_eq_reluEuclidArchClass`,
  `Papers.arxiv_2305_02685.measurable_of_mem_feedforwardNetClass`,
  `Papers.arxiv_2305_02685.const_mem_feedforwardNetClass`,
  `Papers.arxiv_2305_02685.feedforwardNet_sampleRSquared_nonneg`,
  `Papers.arxiv_2305_02685.coord_mem_feedforwardNetClass_relu`.
- `Papers.arxiv_2305_02685.noBiasFeedforwardNetClass`,
  `Papers.arxiv_2305_02685.exists_noBiasFeedforwardNet_sampleRSquared_neg`.

## Source correspondence

- `main.tex` (`arXiv:2305.02685v1`):
  - Section 2.2 (`lines 342–345`), Section 3.1, and Appendix A (`lines 518–812`):
    `linearRegressionClass`, `homogeneousLinearRegressionClass`,
    `exists_linearRegression_empiricalRiskMinimizer`, `feedforwardNetClass`,
    `feedforwardNetEuclidClass`, `feedforwardNetClass_relu_eq_reluArchClass`,
    `const_mem_feedforwardNetClass`, `coord_mem_feedforwardNetClass_relu`,
    `noBiasFeedforwardNetClass`, `exists_noBiasFeedforwardNet_sampleRSquared_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_02685

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped RealInnerProductSpace

/-! ### 1. Linear Regression Class $\mathcal{F}_{\mathrm{LR}}$ -/

section LinearRegressionClass

/-- Linear regression function class $\mathcal{F}_{\mathrm{LR}}$ on $\mathbb{R}^d$ with
intercept: $\{x \mapsto \langle \beta, x \rangle + \alpha : \beta \in \mathbb{R}^d, \alpha \in
\mathbb{R}\}$ (Section 2.2 & Appendix A of `arXiv:2305.02685v1`). -/
@[expose, nolint defsWithUnderscore]
def linearRegressionClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (β : EuclideanSpace ℝ (Fin d)) (α : ℝ), f = fun x ↦ ⟪β, x⟫ + α}

lemma linearRegressionClass_def (d : ℕ) :
    linearRegressionClass d =
      {f | ∃ (β : EuclideanSpace ℝ (Fin d)) (α : ℝ), f = fun x ↦ ⟪β, x⟫ + α} :=
  rfl

@[simp, grind =]
lemma mem_linearRegressionClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ linearRegressionClass d ↔
      ∃ (β : EuclideanSpace ℝ (Fin d)) (α : ℝ), f = fun x ↦ ⟪β, x⟫ + α :=
  Iff.rfl

/-- Homogeneous linear regression class without intercept: $\{x \mapsto \langle \beta, x \rangle :
\beta \in \mathbb{R}^d\}$. -/
@[expose, nolint defsWithUnderscore]
def homogeneousLinearRegressionClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ β : EuclideanSpace ℝ (Fin d), f = fun x ↦ ⟪β, x⟫}

lemma homogeneousLinearRegressionClass_def (d : ℕ) :
    homogeneousLinearRegressionClass d =
      {f | ∃ β : EuclideanSpace ℝ (Fin d), f = fun x ↦ ⟪β, x⟫} :=
  rfl

@[simp, grind =]
lemma mem_homogeneousLinearRegressionClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ homogeneousLinearRegressionClass d ↔
      ∃ β : EuclideanSpace ℝ (Fin d), f = fun x ↦ ⟪β, x⟫ :=
  Iff.rfl

/-- Every function in `linearRegressionClass d` is continuous and hence Borel measurable. -/
theorem measurable_of_mem_linearRegressionClass {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ linearRegressionClass d) :
    Measurable f := by
  rcases hf with ⟨β, α, rfl⟩
  exact ((continuous_const.inner continuous_id).add continuous_const).measurable

/-- `linearRegressionClass d` contains every constant function $x \mapsto c$ (taking
$\beta = 0, \alpha = c$). -/
theorem const_mem_linearRegressionClass (d : ℕ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ linearRegressionClass d :=
  ⟨0, c, by ext x; simp⟩

/-- For any empirical quadratic risk minimizer $\hat{f}$ in `linearRegressionClass d`, the
resulting $R^2$ is nonnegative ($0 \le R^2 \le 1$, Section 2.2 of `arXiv:2305.02685v1`). -/
theorem linearRegression_sampleRSquared_nonneg {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {fHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmin : IsEmpiricalRiskMinimizer (linearRegressionClass d) quadraticLoss x y fHat) :
    0 ≤ sampleRSquared fHat x y :=
  sampleRSquared_nonneg_of_const_mem (const_mem_linearRegressionClass d) hmin

/-- Existence of an exact empirical quadratic risk minimizer $\hat{f} \in \mathcal{F}_{\mathrm{LR}}$
for every dataset $(x_1, y_1), \dots, (x_n, y_n)$ via orthogonal projection onto the design
subspace in $\mathbb{R}^n$. -/
theorem exists_linearRegression_empiricalRiskMinimizer (d n : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) :
    ∃ fHat, IsEmpiricalRiskMinimizer (linearRegressionClass d) quadraticLoss x y fHat := by
  let designMap : (EuclideanSpace ℝ (Fin d) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ ⟪p.1, x i⟫ + p.2
      map_add' := fun p q ↦ by
        ext i
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, inner_add_left,
          WithLp.equiv_symm_apply, WithLp.ofLp_toLp]
        ring
      map_smul' := fun c p ↦ by
        ext i
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
          inner_smul_left, RCLike.conj_to_real, WithLp.equiv_symm_apply, WithLp.ofLp_toLp]
        ring }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range designMap
  let yVec : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm y
  let yProj := W.starProjection yVec
  obtain ⟨⟨β, α⟩, hβα⟩ := Submodule.starProjection_apply_mem W yVec
  refine ⟨fun u ↦ ⟪β, u⟫ + α, ⟨β, α, rfl⟩, ?_⟩
  rintro _ ⟨β', α', rfl⟩
  have hw_mem : yProj - designMap (β', α') ∈ W :=
    W.sub_mem (W.starProjection_apply_mem yVec) (LinearMap.mem_range_self designMap (β', α'))
  have horth : ⟪yVec - yProj, yProj - designMap (β', α')⟫ = 0 :=
    W.starProjection_inner_eq_zero yVec _ hw_mem
  have hdecomp : yVec - designMap (β', α') = (yVec - yProj) + (yProj - designMap (β', α')) :=
    (sub_add_sub_cancel yVec yProj (designMap (β', α'))).symm
  have hsq : ‖yVec - yProj‖ ^ 2 ≤ ‖yVec - designMap (β', α')‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖yProj - designMap (β', α')‖]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simp only [empiricalRisk_def, quadraticLoss_def]
  refine le_trans ?_ (hsq.trans ?_)
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : (yProj : EuclideanSpace ℝ (Fin n)) i = ⟪β, x i⟫ + α := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hβα
      simpa [designMap] using this.symm
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hi]
    rfl
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rfl

end LinearRegressionClass

/-! ### 2. Multi-Layer Feedforward Neural Network Class $\mathcal{F}_{\mathrm{NN}}$ -/

section FeedforwardNeuralNetworkClass

/-- Scalar-output feedforward neural network class $\mathcal{F}_{\mathrm{NN}}(d_1, \dots, d_k)$ on
coordinate space `Fin dIn → ℝ` realized by `NeuralNetwork.ANN` networks with activation `σ` and
hidden layer widths `hiddenWidths` (Section 3.1 & Appendix A of `arXiv:2305.02685v1`). -/
@[expose, nolint defsWithUnderscore]
def feedforwardNetClass (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) :
    Set ((Fin dIn → ℝ) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
    Φ.hiddenDim = hiddenWidths ∧ f = fun x ↦ Φ.realizeAt σ hin hout x 0}

lemma feedforwardNetClass_def (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) :
    feedforwardNetClass σ dIn hiddenWidths =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
        Φ.hiddenDim = hiddenWidths ∧ f = fun x ↦ Φ.realizeAt σ hin hout x 0} :=
  rfl

@[simp, grind =]
lemma mem_feedforwardNetClass_iff {σ : ℝ → ℝ} {dIn : ℕ} {hiddenWidths : List ℕ}
    {f : (Fin dIn → ℝ) → ℝ} :
    f ∈ feedforwardNetClass σ dIn hiddenWidths ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
        Φ.hiddenDim = hiddenWidths ∧ f = fun x ↦ Φ.realizeAt σ hin hout x 0 :=
  Iff.rfl

/-- Euclidean-space scalar-output feedforward neural network class
$\mathcal{F}_{\mathrm{NN}}(d_1, \dots, d_k)$ on `EuclideanSpace ℝ (Fin dIn)`. -/
@[expose, nolint defsWithUnderscore]
def feedforwardNetEuclidClass (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) :
    Set (EuclideanSpace ℝ (Fin dIn) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
    Φ.hiddenDim = hiddenWidths ∧ f = Φ.realizeEuclidScalar σ hin hout}

lemma feedforwardNetEuclidClass_def (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) :
    feedforwardNetEuclidClass σ dIn hiddenWidths =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
        Φ.hiddenDim = hiddenWidths ∧ f = Φ.realizeEuclidScalar σ hin hout} :=
  rfl

@[simp, grind =]
lemma mem_feedforwardNetEuclidClass_iff {σ : ℝ → ℝ} {dIn : ℕ} {hiddenWidths : List ℕ}
    {f : EuclideanSpace ℝ (Fin dIn) → ℝ} :
    f ∈ feedforwardNetEuclidClass σ dIn hiddenWidths ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
        Φ.hiddenDim = hiddenWidths ∧ f = Φ.realizeEuclidScalar σ hin hout :=
  Iff.rfl

private lemma ann_dims_eq_cons_hiddenDim_append (Φ : ANN) :
    Φ.dims = Φ.inDim :: Φ.hiddenDim ++ [Φ.outDim] := by
  rcases Φ with ⟨m, n, c⟩
  cases c with
  | single _ => rfl
  | cons _ tail =>
    change m :: tail.dims = m :: tail.dims.dropLast ++ [n]
    rw [List.cons_append]
    congr 1
    have hlast : tail.dims.getLast tail.dims_ne_nil = n := tail.getLast_dims
    conv_lhs => rw [← List.dropLast_append_getLast tail.dims_ne_nil]
    rw [hlast]

private lemma ann_spec_iff_dims_eq (Φ : ANN) (dIn : ℕ) (hiddenWidths : List ℕ) :
    (Φ.inDim = dIn ∧ Φ.outDim = 1 ∧ Φ.hiddenDim = hiddenWidths) ↔
      Φ.dims = dIn :: hiddenWidths ++ [1] := by
  constructor
  · rintro ⟨hin, hout, hhid⟩
    rw [ann_dims_eq_cons_hiddenDim_append, hin, hout, hhid]
  · intro hdims
    rw [ann_dims_eq_cons_hiddenDim_append] at hdims
    have hcons := List.cons.inj hdims
    have happ := List.append_inj' hcons.2 rfl
    exact ⟨hcons.1, List.singleton_inj.mp happ.2, happ.1⟩

/-- Exact identification of the ReLU feedforward neural network class
`feedforwardNetClass relu dIn hiddenWidths` with the canonical architecture class
`NeuralNetwork.reluArchClass dIn (dIn :: hiddenWidths ++ [1])`. -/
theorem feedforwardNetClass_relu_eq_reluArchClass (dIn : ℕ) (hiddenWidths : List ℕ) :
    feedforwardNetClass relu dIn hiddenWidths =
      reluArchClass dIn (dIn :: hiddenWidths ++ [1]) := by
  ext f
  simp only [mem_feedforwardNetClass_iff, mem_reluArchClass_iff]
  constructor
  · rintro ⟨Φ, hin, hout, hhid, rfl⟩
    exact ⟨Φ, hin, hout, (ann_spec_iff_dims_eq Φ dIn hiddenWidths).mp ⟨hin, hout, hhid⟩, rfl⟩
  · rintro ⟨Φ, hin, hout, hdims, rfl⟩
    obtain ⟨_, _, hhid⟩ := (ann_spec_iff_dims_eq Φ dIn hiddenWidths).mpr hdims
    exact ⟨Φ, hin, hout, hhid, rfl⟩

/-- Exact identification of the Euclidean ReLU feedforward neural network class
`feedforwardNetEuclidClass relu dIn hiddenWidths` with
`NeuralNetwork.reluEuclidArchClass dIn (dIn :: hiddenWidths ++ [1])`. -/
theorem feedforwardNetEuclidClass_relu_eq_reluEuclidArchClass (dIn : ℕ) (hiddenWidths : List ℕ) :
    feedforwardNetEuclidClass relu dIn hiddenWidths =
      reluEuclidArchClass dIn (dIn :: hiddenWidths ++ [1]) := by
  ext f
  simp only [mem_feedforwardNetEuclidClass_iff, mem_reluEuclidArchClass_iff]
  constructor
  · rintro ⟨Φ, hin, hout, hhid, rfl⟩
    exact ⟨Φ, hin, hout, (ann_spec_iff_dims_eq Φ dIn hiddenWidths).mp ⟨hin, hout, hhid⟩, rfl⟩
  · rintro ⟨Φ, hin, hout, hdims, rfl⟩
    obtain ⟨_, _, hhid⟩ := (ann_spec_iff_dims_eq Φ dIn hiddenWidths).mpr hdims
    exact ⟨Φ, hin, hout, hhid, rfl⟩

/-- Every function in `feedforwardNetClass σ dIn hiddenWidths` is continuous and hence Borel
measurable whenever the activation $\sigma$ is continuous. -/
theorem measurable_of_mem_feedforwardNetClass {σ : ℝ → ℝ} (hσ : Continuous σ) {dIn : ℕ}
    {hiddenWidths : List ℕ} {f : (Fin dIn → ℝ) → ℝ}
    (hf : f ∈ feedforwardNetClass σ dIn hiddenWidths) :
    Measurable f := by
  rcases hf with ⟨Φ, hin, hout, -, rfl⟩
  exact ((continuous_apply (0 : Fin 1)).comp (Φ.continuous_realizeAt hσ hin hout)).measurable

/-- Every function in `feedforwardNetEuclidClass σ dIn hiddenWidths` is Borel measurable whenever
$\sigma$ is continuous. -/
theorem measurable_of_mem_feedforwardNetEuclidClass {σ : ℝ → ℝ} (hσ : Continuous σ) {dIn : ℕ}
    {hiddenWidths : List ℕ} {f : EuclideanSpace ℝ (Fin dIn) → ℝ}
    (hf : f ∈ feedforwardNetEuclidClass σ dIn hiddenWidths) :
    Measurable f := by
  rcases hf with ⟨Φ, hin, hout, -, rfl⟩
  exact (Φ.continuous_realizeEuclidScalar hσ hin hout).measurable

private def constANNChain (c : ℝ) : (dIn : ℕ) → (hiddenWidths : List ℕ) → ANNChain dIn 1
  | _, [] => ANNChain.single ⟨0, fun _ ↦ c⟩
  | _, w :: rest => ANNChain.cons ⟨0, 0⟩ (constANNChain c w rest)

private lemma hiddenDim_constANNChain (c : ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) :
    (constANNChain c dIn hiddenWidths).hiddenDim = hiddenWidths := by
  induction hiddenWidths generalizing dIn with
  | nil => rfl
  | cons w rest ih =>
    have hdims : (constANNChain c w rest).dims = w :: rest ++ [1] := by
      have h := ann_dims_eq_cons_hiddenDim_append ⟨w, 1, constANNChain c w rest⟩
      simpa [ih] using h
    change (constANNChain c w rest).dims.dropLast = w :: rest
    rw [hdims, List.dropLast_append_of_ne_nil (by simp)]
    simp

private lemma realize_constANNChain (σ : ℝ → ℝ) (c : ℝ) (dIn : ℕ) (hiddenWidths : List ℕ)
    (x : Fin dIn → ℝ) :
    (constANNChain c dIn hiddenWidths).realize σ x 0 = c := by
  induction hiddenWidths generalizing dIn with
  | nil => simp [constANNChain]
  | cons w rest ih => exact ih w _

/-- Universal constant-containment: for any activation $\sigma$, input dimension `dIn`, hidden
layer widths `hiddenWidths` (such as `[30, 30, 30]` or `[300, 300, 300]`), and constant
$c \in \mathbb{R}$, the constant function $x \mapsto c$ belongs to
`feedforwardNetClass σ dIn hiddenWidths`. -/
theorem const_mem_feedforwardNetClass (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) (c : ℝ) :
    (fun _ : Fin dIn → ℝ ↦ c) ∈ feedforwardNetClass σ dIn hiddenWidths := by
  refine ⟨⟨dIn, 1, constANNChain c dIn hiddenWidths⟩, rfl, rfl,
    hiddenDim_constANNChain c dIn hiddenWidths, funext fun x ↦ ?_⟩
  simpa using (realize_constANNChain σ c dIn hiddenWidths x).symm

/-- Universal constant-containment for Euclidean-space feedforward networks. -/
theorem const_mem_feedforwardNetEuclidClass (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ)
    (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin dIn) ↦ c) ∈ feedforwardNetEuclidClass σ dIn hiddenWidths := by
  refine ⟨⟨dIn, 1, constANNChain c dIn hiddenWidths⟩, rfl, rfl,
    hiddenDim_constANNChain c dIn hiddenWidths, funext fun x ↦ ?_⟩
  simpa [ANN.realizeEuclidScalar_def] using (realize_constANNChain σ c dIn hiddenWidths x.ofLp).symm

/-- With an output bias unit, any empirical quadratic risk minimizer in
`feedforwardNetClass σ dIn hiddenWidths` satisfies $0 \le R^2 \le 1$. -/
theorem feedforwardNet_sampleRSquared_nonneg (σ : ℝ → ℝ) {dIn n : ℕ} {hiddenWidths : List ℕ}
    {x : Fin n → (Fin dIn → ℝ)} {y : Fin n → ℝ} {fHat : (Fin dIn → ℝ) → ℝ}
    (hmin :
      IsEmpiricalRiskMinimizer (feedforwardNetClass σ dIn hiddenWidths) quadraticLoss x y fHat) :
    0 ≤ sampleRSquared fHat x y :=
  sampleRSquared_nonneg_of_const_mem (const_mem_feedforwardNetClass σ dIn hiddenWidths) hmin

private def reluTailANNChain :
    (rest : List ℕ) → (∀ w ∈ rest, 2 ≤ w) → (d : ℕ) → 2 ≤ d → ANNChain d 1
  | [], _, d, _ =>
      ANNChain.single
        ⟨Matrix.of fun _ (i : Fin d) ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0,
          0⟩
  | dNext :: rest, hrest, d, _ =>
      let W : Matrix (Fin dNext) (Fin d) ℝ := Matrix.of fun i k ↦
        if (i : ℕ) = 0 ∧ (k : ℕ) = 0 then 1
        else if (i : ℕ) = 1 ∧ (k : ℕ) = 1 then 1
        else 0
      ANNChain.cons ⟨W, 0⟩
        (reluTailANNChain rest (fun w hw ↦ hrest w (List.mem_cons_of_mem dNext hw)) dNext
          (hrest dNext List.mem_cons_self))

private lemma hiddenDim_reluTailANNChain :
    ∀ (rest : List ℕ) (hrest : ∀ w ∈ rest, 2 ≤ w) (d : ℕ) (hd : 2 ≤ d),
      (reluTailANNChain rest hrest d hd).hiddenDim = rest
  | [], _, _, _ => rfl
  | dNext :: rest, hrest, d, _ => by
      have ih := hiddenDim_reluTailANNChain rest
        (fun w hw ↦ hrest w (List.mem_cons_of_mem dNext hw)) dNext
        (hrest dNext List.mem_cons_self)
      have hdims :
          (reluTailANNChain rest (fun w hw ↦ hrest w (List.mem_cons_of_mem dNext hw)) dNext
            (hrest dNext List.mem_cons_self)).dims = dNext :: rest ++ [1] := by
        have h := ann_dims_eq_cons_hiddenDim_append
          ⟨dNext, 1, reluTailANNChain rest
            (fun w hw ↦ hrest w (List.mem_cons_of_mem dNext hw)) dNext
            (hrest dNext List.mem_cons_self)⟩
        simpa [ih] using h
      change (reluTailANNChain rest _ dNext _).dims.dropLast = dNext :: rest
      rw [hdims, List.dropLast_append_of_ne_nil (by simp)]
      simp

private lemma realize_reluTailANNChain :
    ∀ (rest : List ℕ) (hrest : ∀ w ∈ rest, 2 ≤ w) (d : ℕ) (hd : 2 ≤ d)
      (z : Fin d → ℝ), 0 ≤ z ⟨0, by omega⟩ → 0 ≤ z ⟨1, by omega⟩ →
      (reluTailANNChain rest hrest d hd).realize relu z 0 =
        z ⟨0, by omega⟩ - z ⟨1, by omega⟩
  | [], _, d, hd, z, _, _ => by
      simp only [reluTailANNChain, ANNChain.realize_single, AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero]
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, by omega⟩
      have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
      have hrest_zero :
          ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
            (if (k : ℕ) = 0 then (1 : ℝ) else if (k : ℕ) = 1 then -1 else 0) * z k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk0' : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hk1' : (k : ℕ) ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        simp [hk0', hk1']
      rw [hrest_zero, add_zero]
      simp [i₀, i₁]
      ring
  | dNext :: rest, hrest, d, hd, z, hz0, hz1 => by
      have hdNext : 2 ≤ dNext := hrest dNext List.mem_cons_self
      let W : Matrix (Fin dNext) (Fin d) ℝ := Matrix.of fun i k ↦
        if (i : ℕ) = 0 ∧ (k : ℕ) = 0 then 1
        else if (i : ℕ) = 1 ∧ (k : ℕ) = 1 then 1
        else 0
      let z' : Fin dNext → ℝ := multidimAct relu (AffineLayer.eval ⟨W, 0⟩ z)
      have hz'0 : z' ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by
        have hsum : (∑ j : Fin d, W ⟨0, by omega⟩ j * z j) = z ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [W]
          · intro k _ hk
            have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
            simp [W, hk0]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        simp only [z', multidimAct_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Pi.zero_apply, add_zero, hsum, relu_def]
        exact max_eq_left hz0
      have hz'1 : z' ⟨1, by omega⟩ = z ⟨1, by omega⟩ := by
        have hsum : (∑ j : Fin d, W ⟨1, by omega⟩ j * z j) = z ⟨1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · simp [W]
          · intro k _ hk
            have hk1 : (k : ℕ) ≠ 1 := fun h ↦ hk (Fin.ext h)
            simp [W, hk1]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        simp only [z', multidimAct_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          Pi.zero_apply, add_zero, hsum, relu_def]
        exact max_eq_left hz1
      change (reluTailANNChain rest
        (fun w hw ↦ hrest w (List.mem_cons_of_mem dNext hw)) dNext hdNext).realize relu z' 0 =
        z ⟨0, by omega⟩ - z ⟨1, by omega⟩
      rw [realize_reluTailANNChain rest _ dNext hdNext z' (hz'0 ▸ hz0) (hz'1 ▸ hz1), hz'0, hz'1]

/-- Coordinate projections $x \mapsto x_j$ belong to the ReLU neural network class
`feedforwardNetClass relu dIn hiddenWidths` whenever every hidden layer has at least $2$ units
(in particular for $\mathcal{F}_{\mathrm{NN}}(30, 30, 30)$ and
$\mathcal{F}_{\mathrm{NN}}(300, 300, 300)$). -/
theorem coord_mem_feedforwardNetClass_relu (dIn : ℕ) (hiddenWidths : List ℕ)
    (hwidths : ∀ w ∈ hiddenWidths, 2 ≤ w) (j : Fin dIn) :
    (fun x : Fin dIn → ℝ ↦ x j) ∈ feedforwardNetClass relu dIn hiddenWidths := by
  cases hiddenWidths with
  | nil =>
      let L : AffineLayer dIn 1 :=
        ⟨Matrix.of fun _ (k : Fin dIn) ↦ if k = j then 1 else 0, 0⟩
      refine ⟨ANN.single L, rfl, rfl, rfl, funext fun x ↦ ?_⟩
      change x j = (L.weight.mulVec x + L.bias) 0
      simp [L, Matrix.mulVec, dotProduct]
  | cons d₁ rest =>
      have hd₁ : 2 ≤ d₁ := hwidths d₁ List.mem_cons_self
      have hrest : ∀ w ∈ rest, 2 ≤ w := fun w hw ↦ hwidths w (List.mem_cons_of_mem d₁ hw)
      let W₁ : Matrix (Fin d₁) (Fin dIn) ℝ := Matrix.of fun i k ↦
        if (i : ℕ) = 0 then (if k = j then 1 else 0)
        else if (i : ℕ) = 1 then (if k = j then -1 else 0)
        else 0
      let c : ANNChain dIn 1 := ANNChain.cons ⟨W₁, 0⟩ (reluTailANNChain rest hrest d₁ hd₁)
      have hhid : c.hiddenDim = d₁ :: rest := by
        have hdims : (reluTailANNChain rest hrest d₁ hd₁).dims = d₁ :: rest ++ [1] := by
          have h := ann_dims_eq_cons_hiddenDim_append
            ⟨d₁, 1, reluTailANNChain rest hrest d₁ hd₁⟩
          simpa [hiddenDim_reluTailANNChain rest hrest d₁ hd₁] using h
        change (reluTailANNChain rest hrest d₁ hd₁).dims.dropLast = d₁ :: rest
        rw [hdims, List.dropLast_append_of_ne_nil (by simp)]
        simp
      refine ⟨⟨dIn, 1, c⟩, rfl, rfl, hhid, funext fun x ↦ ?_⟩
      let z : Fin d₁ → ℝ := multidimAct relu (AffineLayer.eval ⟨W₁, 0⟩ x)
      have hz0 : z ⟨0, by omega⟩ = max (x j) 0 := by
        simp [z, W₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, relu_def]
      have hz1 : z ⟨1, by omega⟩ = max (-x j) 0 := by
        simp [z, W₁, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, relu_def]
      symm
      change (reluTailANNChain rest hrest d₁ hd₁).realize relu z 0 = x j
      rw [realize_reluTailANNChain rest hrest d₁ hd₁ z (hz0 ▸ le_max_right _ 0)
        (hz1 ▸ le_max_right _ 0), hz0, hz1]
      exact relu_sub_relu_neg (x j)

end FeedforwardNeuralNetworkClass

/-! ### 3. Bias-Free Feedforward Neural Networks (Section 2.2) -/

section NoBiasFeedforwardNetClass

/-- Function class of bias-free feedforward neural networks (`(Φ.layerAt k).bias = 0` at every
layer `k < Φ.length`), where $R^2$ can become strictly negative (Section 2.2, `lines 342–345` of
`arXiv:2305.02685v1`). -/
@[expose, nolint defsWithUnderscore]
def noBiasFeedforwardNetClass (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) :
    Set ((Fin dIn → ℝ) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
    Φ.hiddenDim = hiddenWidths ∧
    (∀ k < Φ.length, (Φ.layerAt k).bias = 0) ∧
    f = fun x ↦ Φ.realizeAt σ hin hout x 0}

lemma noBiasFeedforwardNetClass_def (σ : ℝ → ℝ) (dIn : ℕ) (hiddenWidths : List ℕ) :
    noBiasFeedforwardNetClass σ dIn hiddenWidths =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
        Φ.hiddenDim = hiddenWidths ∧
        (∀ k < Φ.length, (Φ.layerAt k).bias = 0) ∧
        f = fun x ↦ Φ.realizeAt σ hin hout x 0} :=
  rfl

@[simp, grind =]
lemma mem_noBiasFeedforwardNetClass_iff {σ : ℝ → ℝ} {dIn : ℕ} {hiddenWidths : List ℕ}
    {f : (Fin dIn → ℝ) → ℝ} :
    f ∈ noBiasFeedforwardNetClass σ dIn hiddenWidths ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = dIn) (hout : Φ.outDim = 1),
        Φ.hiddenDim = hiddenWidths ∧
        (∀ k < Φ.length, (Φ.layerAt k).bias = 0) ∧
        f = fun x ↦ Φ.realizeAt σ hin hout x 0 :=
  Iff.rfl

/-- Witness showing that for bias-free neural networks (specifically the single-unit ReLU network
`noBiasFeedforwardNetClass relu 1 [1]`), the empirical quadratic risk minimizer can achieve
strictly negative $R^2$ (Section 2.2, `lines 342–345`, and Figure 1 (`example.jpg`) of
`arXiv:2305.02685v1`). -/
theorem exists_noBiasFeedforwardNet_sampleRSquared_neg :
    ∃ (x : Fin 2 → (Fin 1 → ℝ)) (y : Fin 2 → ℝ) (fHat : (Fin 1 → ℝ) → ℝ),
      IsEmpiricalRiskMinimizer (noBiasFeedforwardNetClass relu 1 [1]) quadraticLoss x y fHat ∧
      sampleRSquared fHat x y < 0 := by
  let x : Fin 2 → (Fin 1 → ℝ) := fun i _ ↦ if i = 0 then 1 else 2
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let L₁Hat : AffineLayer 1 1 := ⟨1, 0⟩
  let L₂Hat : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ (4 / 5 : ℝ), 0⟩
  let ΦHat : ANN := ⟨1, 1, ANNChain.cons L₁Hat (ANNChain.single L₂Hat)⟩
  have hbiasHat : ∀ k < ΦHat.length, (ΦHat.layerAt k).bias = 0 := by
    intro k hk
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => simp [ΦHat] at hk
  refine ⟨x, y, fun u ↦ ΦHat.realizeAt relu rfl rfl u 0,
    ⟨⟨ΦHat, rfl, rfl, rfl, hbiasHat, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨m, n, c⟩, hin, hout, hhid, hbias, rfl⟩
    dsimp only at hin hout hhid hbias
    subst hin; subst hout
    cases c with
    | single _ => simp at hhid
    | @cons _ k _ head tail =>
      cases tail with
      | single L₂ =>
        have hk : k = 1 := by
          have h := congrArg (fun l : List ℕ ↦ l.headD 0) hhid
          simpa using h
        subst hk
        have hb0 : head.bias = 0 := hbias 0 (by simp)
        have hb1 : L₂.bias = 0 := hbias 1 (by simp)
        let w₁ : ℝ := head.weight 0 0
        let w₂ : ℝ := L₂.weight 0 0
        have h2 : max (w₁ * 2) 0 = 2 * max w₁ 0 := by
          rw [mul_max_of_nonneg w₁ 0 (by norm_num : (0 : ℝ) ≤ 2), mul_comm 2 w₁, mul_zero]
        simp only [empiricalRisk_def, quadraticLoss_def, ANN.realizeAt_rfl, ANN.realize_mk,
          ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, x, y, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, ΦHat, L₁Hat, L₂Hat, Matrix.one_apply, Matrix.of_apply, hb0, hb1,
          Pi.zero_apply, add_zero, one_mul, mul_one, multidimAct_apply, relu_def]
        change (2 - 4 / 5 * max 1 0) ^ 2 + (1 - 4 / 5 * max 2 0) ^ 2 ≤
          (2 - w₂ * max w₁ 0) ^ 2 + (1 - w₂ * max (w₁ * 2) 0) ^ 2
        rw [h2, show max (1 : ℝ) 0 = 1 by norm_num, show max (2 : ℝ) 0 = 2 by norm_num]
        nlinarith [sq_nonneg (w₂ * max w₁ 0 - 4 / 5)]
      | cons _ tail' =>
        have hlen := congrArg List.length hhid
        have hpos := tail'.one_le_length
        simp only [ANN.hiddenDim_mk, ANNChain.hiddenDim_cons, ANNChain.dims_cons,
          List.dropLast_cons_of_ne_nil (ANNChain.dims_ne_nil tail'), List.length_cons,
          List.length_nil, List.length_dropLast, ANNChain.length_dims] at hlen
        omega
  · rw [sampleRSquared_def, Statistics.sampleMean_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, x, y, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ΦHat, L₁Hat, L₂Hat, ANN.realizeAt_rfl, ANN.realize_mk,
      ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct, Matrix.one_apply, Matrix.of_apply, Pi.zero_apply, add_zero, one_mul,
      multidimAct_apply, relu_def, Fintype.card_fin, Nat.cast_ofNat]
    norm_num

end NoBiasFeedforwardNetClass

end Papers.arxiv_2305_02685
