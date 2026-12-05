module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Yang Li, Dongzhu Liu, Richeng
   Jin, Guangxu Zhu, Caijun Zhong, Tony Q. S. Quek, "Joint Compression and Deadline Optimization
   for Wireless Federated Learning", arXiv:2305.03969 (v2), https://arxiv.org/abs/2305.03969.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import Papers.arxiv_2305_03969.SystemModel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Independence.Integration

/-!
# Per-Round Convergence Analysis for Wireless FEEL with Compression and Outage

Per-round convergence analysis for wireless federated edge learning (FEEL) with conditionally
unbiased local SGD, conditionally unbiased gradient compression, and Bernoulli outages from Zhang
et al., *Joint Compression and Deadline Optimization for Wireless Federated Learning*
(`arXiv:2305.03969v2`, Section 3.2, Appendix B Lemma 5, and Appendix F). Multi-round convergence
rates live in `ConvergenceRate.lean`. All results hold under standard Lean axioms.

## Main declarations

- `maxRange`, `hasLipschitzGrad_weightedSum`, `strongConvexOn_weightedSum`,
  `deterministic_gd_step_le`: horizon maxima and deterministic smooth strongly convex contraction.
- `wBar`, `wTilde`, `perRoundNoise`, `StochasticFEELProcess`, `expected_sq_dist_decomp`,
  `outage_error_eq`, `outage_error_bound`, `compression_error_bound`, `sgd_error_bound`,
  `lemma5_per_round_improvement`: conditional-expectation FEEL process, derived orthogonality
  identities (`comp_ortho_*`, `sgd_ortho_*`), and per-round improvement bounds.

## Source correspondence & formalization notes

- `JCDO_formal_paper_final.tex` (`arXiv:2305.03969v2`):
  - Section 3.2: Assumptions 1–4 (lines 662–675), Proposition 1
    (`\label{prop: convergence analysis}`, lines 679–695), and Remark 2
    (`\label{remark: convergence analysis}`, lines 696–716).
  - Appendix B: Lemma 5 (`\label{eq: per round improvement}`, lines 1465–1477).
  - Appendix F: proof of Lemma 5 (`\label{proof of lemma 5}`, lines 1553–1638), including
    `\label{eq: decompose of gap}` (line 1563), `\label{eq: effect of outage}` (line 1576),
    `\label{eq:effect of compression}` (line 1590), and `\label{eq:effect of SGD}` (line 1604).
- Formalization notes: None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2305_03969

/-! ### 1. Horizon Maxima and Deterministic Smooth Strongly Convex Step -/

/-- Finite-horizon maximum of `f : ℕ → ℝ` over `n ∈ {t, t + 1, ..., t + l}`. -/
def maxRange (t l : ℕ) (f : ℕ → ℝ) : ℝ :=
  (Finset.Icc t (t + l)).sup' (Finset.nonempty_Icc.mpr (Nat.le_add_right t l)) f

/-- Definitional equality for `maxRange`. -/
theorem maxRange_def (t l : ℕ) (f : ℕ → ℝ) : maxRange t l f =
    (Finset.Icc t (t + l)).sup' (Finset.nonempty_Icc.mpr (Nat.le_add_right t l)) f := by rfl

/-- Zero-horizon evaluation `maxRange t 0 f = f t`. -/
@[simp] theorem maxRange_zero (t : ℕ) (f : ℕ → ℝ) : maxRange t 0 f = f t := by simp [maxRange_def]

/-- Pointwise upper bound `f n ≤ maxRange t l f` for `t ≤ n ≤ t + l`. -/
theorem le_maxRange {t l n : ℕ} (htn : t ≤ n) (hnl : n ≤ t + l) (f : ℕ → ℝ) :
    f n ≤ maxRange t l f := by
  rw [maxRange_def]; exact Finset.le_sup' f (Finset.mem_Icc.mpr ⟨htn, hnl⟩)

/-- Universal upper bound `maxRange t l f ≤ c` from pointwise bounds on `t ≤ n ≤ t + l`. -/
theorem maxRange_le {t l : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ n, t ≤ n → n ≤ t + l → f n ≤ c) : maxRange t l f ≤ c := by
  rw [maxRange_def]
  exact Finset.sup'_le _ _ fun n hn ↦ h n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2

/-- Constant-sequence identity `maxRange t l (fun _ ↦ c) = c`. -/
@[simp] theorem maxRange_const (t l : ℕ) (c : ℝ) : maxRange t l (fun _ ↦ c) = c := by
  rw [maxRange_def]; exact Finset.sup'_const _ c

/-- Convex combination of `ℓ`-smooth local losses is `ℓ`-smooth with the weighted gradient. -/
theorem hasLipschitzGrad_weightedSum {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {localL : Fin M → E → ℝ} {gradLocalL : Fin M → E → E}
    {globalL : E → ℝ} {gradGlobalL : E → E} {weight : Fin M → ℝ} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hw0 : ∀ m, 0 ≤ weight m) (hw1 : ∑ m : Fin M, weight m = 1)
    (hL : ∀ w, globalL w = ∑ m : Fin M, weight m * localL m w)
    (hg : ∀ w, gradGlobalL w = ∑ m : Fin M, weight m • gradLocalL m w)
    (hsmooth : ∀ m, TauCeti.HasLipschitzGrad ℓ (localL m) (gradLocalL m)) :
    TauCeti.HasLipschitzGrad ℓ globalL gradGlobalL := by
  refine ⟨hℓ, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ m : Fin M, weight m * localL m z)
        (∑ m : Fin M, weight m • innerSL ℝ (gradLocalL m x)) x :=
      HasFDerivAt.fun_sum fun m _ ↦ ((hsmooth m).hasFDerivAt x).const_mul (weight m)
    rw [funext hL]; exact hsum.congr_fderiv (by ext v; simp [hg x])
  · rw [hg x, hg y, ← Finset.sum_sub_distrib]
    calc ‖∑ m : Fin M, (weight m • gradLocalL m x - weight m • gradLocalL m y)‖
        ≤ ∑ m : Fin M, ‖weight m • gradLocalL m x - weight m • gradLocalL m y‖ := norm_sum_le _ _
      _ = ∑ m : Fin M, weight m * ‖gradLocalL m x - gradLocalL m y‖ :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 m)]
      _ ≤ ∑ m : Fin M, weight m * (ℓ * ‖x - y‖) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ((hsmooth m).lipschitz x y) (hw0 m)
      _ = ℓ * ‖x - y‖ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Convex combination of `μ`-strongly convex local losses is `μ`-strongly convex. -/
theorem strongConvexOn_weightedSum {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {localL : Fin M → E → ℝ} {globalL : E → ℝ} {weight : Fin M → ℝ} {μ : ℝ}
    (hw0 : ∀ m, 0 ≤ weight m) (hw1 : ∑ m : Fin M, weight m = 1)
    (hL : ∀ w, globalL w = ∑ m : Fin M, weight m * localL m w)
    (hconv : ∀ m, StrongConvexOn Set.univ μ (localL m)) :
    StrongConvexOn Set.univ μ globalL := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [hL (a • x + b • y), hL x, hL y]; simp only [smul_eq_mul]
  calc ∑ m : Fin M, weight m * localL m (a • x + b • y)
      ≤ ∑ m : Fin M, weight m * (a * localL m x + b * localL m y -
          a * b * (μ / 2 * ‖x - y‖ ^ 2)) := Finset.sum_le_sum fun m _ ↦ by
        have hm := (hconv m).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
        simp only [smul_eq_mul] at hm; exact mul_le_mul_of_nonneg_left hm (hw0 m)
    _ = a * (∑ m, weight m * localL m x) + b * (∑ m, weight m * localL m y) -
          a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
        congr 1; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- One-step deterministic gradient descent contraction for an `ℓ`-smooth, `μ`-strongly convex
objective with stepsize `0 ≤ η ≤ 1 / (2 * ℓ)`. -/
theorem deterministic_gd_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {globalL : E → ℝ} {gradGlobalL : E → E} {ℓ μ : ℝ}
    (hℓ : 0 < ℓ) (hsmooth : TauCeti.HasLipschitzGrad ℓ globalL gradGlobalL)
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ globalL)
    {wStar : E} (hmin : IsMinOn globalL Set.univ wStar)
    (w : E) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * ℓ)) :
    ‖w - η • gradGlobalL w - wStar‖ ^ 2 ≤ (1 - (3 / 2) * μ * η) * ‖w - wStar‖ ^ 2 := by
  have hexp : ‖w - η • gradGlobalL w - wStar‖ ^ 2 =
      ‖w - wStar‖ ^ 2 - 2 * η * ⟪w - wStar, gradGlobalL w⟫ + η ^ 2 * ‖gradGlobalL w‖ ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hη0, mul_pow]; ring
  have hstrong := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt w) wStar
  rw [show ⟪gradGlobalL w, wStar - w⟫ = -⟪w - wStar, gradGlobalL w⟫ by
    rw [real_inner_comm, show wStar - w = -(w - wStar) by abel, inner_neg_left],
    norm_sub_rev wStar w] at hstrong
  have h1 := mul_le_mul_of_nonneg_left
    (by linarith : -⟪w - wStar, gradGlobalL w⟫ ≤ -(globalL w - globalL wStar) -
      μ / 2 * ‖w - wStar‖ ^ 2) (by positivity : 0 ≤ 2 * η)
  have h2 := mul_le_mul_of_nonneg_left
    (hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin w) (sq_nonneg η)
  have hdiv : ℓ * (1 / (2 * ℓ)) = 1 / 2 := by field_simp [hℓ.ne']
  have hℓη : ℓ * η ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_left hη hℓ.le]
  have h3 := mul_le_mul_of_nonneg_left (hconv.half_mul_norm_sub_sq_le_of_isMin hmin w)
    (mul_nonneg (by positivity : 0 ≤ 2 * η) (by linarith : 0 ≤ 1 - ℓ * η))
  have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - ℓ * η)
    (by positivity : 0 ≤ μ * η * ‖w - wStar‖ ^ 2)
  linarith

/-! ### 2. Stochastic FEEL Trajectory with Conditional-Expectation Unbiasedness -/

/-- Compression-only intermediate global iterate `w n ω - η n • ∑ m, weight m • compG n m ω`. -/
def wBar {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {Ω : Type*}
    (w : ℕ → Ω → E) (compG : ℕ → Fin M → Ω → E) (η : ℕ → ℝ) (weight : Fin M → ℝ)
    (n : ℕ) (ω : Ω) : E := w n ω - η n • ∑ m : Fin M, weight m • compG n m ω

/-- Definitional equality for `wBar`. -/
@[simp] theorem wBar_def {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {Ω : Type*}
    (w : ℕ → Ω → E) (compG : ℕ → Fin M → Ω → E) (η : ℕ → ℝ) (weight : Fin M → ℝ)
    (n : ℕ) (ω : Ω) :
    wBar w compG η weight n ω = w n ω - η n • ∑ m : Fin M, weight m • compG n m ω := by rfl

/-- Uncompressed local-SGD intermediate global iterate `w n ω - η n • ∑ m, weight m • g n m ω`. -/
def wTilde {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {Ω : Type*}
    (w : ℕ → Ω → E) (g : ℕ → Fin M → Ω → E) (η : ℕ → ℝ) (weight : Fin M → ℝ)
    (n : ℕ) (ω : Ω) : E := w n ω - η n • ∑ m : Fin M, weight m • g n m ω

/-- Definitional equality for `wTilde`. -/
@[simp] theorem wTilde_def {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {Ω : Type*}
    (w : ℕ → Ω → E) (g : ℕ → Fin M → Ω → E) (η : ℕ → ℝ) (weight : Fin M → ℝ)
    (n : ℕ) (ω : Ω) :
    wTilde w g η weight n ω = w n ω - η n • ∑ m : Fin M, weight m • g n m ω := by rfl

/-- Per-round effective noise variance combining outage, compression, and local SGD variance. -/
def perRoundNoise {M : ℕ} (G σ : ℝ) (weight : Fin M → ℝ) (δ q : ℕ → Fin M → ℝ) (n : ℕ) : ℝ :=
  G * ∑ m : Fin M, (weight m) ^ 2 * ((1 + δ n m) / q n m - 1) + ∑ m : Fin M, (weight m) ^ 2 * σ ^ 2

/-- Definitional equality for `perRoundNoise`. -/
theorem perRoundNoise_def {M : ℕ} (G σ : ℝ) (weight : Fin M → ℝ) (δ q : ℕ → Fin M → ℝ) (n : ℕ) :
    perRoundNoise G σ weight δ q n = G * ∑ m : Fin M, (weight m) ^ 2 * ((1 + δ n m) / q n m - 1) +
      ∑ m : Fin M, (weight m) ^ 2 * σ ^ 2 := by rfl

/-- Nonnegativity of `perRoundNoise` under `0 ≤ G`, `0 ≤ δ n m`, and `0 < q n m ≤ 1`. -/
theorem perRoundNoise_nonneg {M : ℕ} {G σ : ℝ} (hG : 0 ≤ G) (weight : Fin M → ℝ)
    {δ q : ℕ → Fin M → ℝ} (hδ : ∀ n m, 0 ≤ δ n m) (hq0 : ∀ n m, 0 < q n m)
    (hq1 : ∀ n m, q n m ≤ 1) (n : ℕ) : 0 ≤ perRoundNoise G σ weight δ q n := by
  rw [perRoundNoise_def]
  refine add_nonneg (mul_nonneg hG (Finset.sum_nonneg fun m _ ↦ ?_))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr ((one_le_div (hq0 n m)).mpr (by linarith [hq1 n m, hδ n m])))

/-- Stochastic FEEL trajectory over `M` edge devices on `EuclideanSpace ℝ (Fin S)` and a
probability space `(Ω, ℙ)`, formulating local SGD, stochastic gradient compression, and Bernoulli
transmission outages via genuine sub-σ-algebras and conditional expectations (`condExp`). -/
structure StochasticFEELProcess (M S : ℕ) (Ω : Type*)
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] where
  /-- Local loss functions `L_m`. -/ localL : Fin M → EuclideanSpace ℝ (Fin S) → ℝ
  /-- Local grads. -/ gradLocalL : Fin M → EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S)
  /-- Global loss `L(w)`. -/ globalL : EuclideanSpace ℝ (Fin S) → ℝ
  /-- Global grad `∇L(w)`. -/ gradGlobalL : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℝ (Fin S)
  /-- Aggregation weights `weight m = d_m / d`. -/ weight : Fin M → ℝ
  /-- Nonnegativity of weights. -/ weight_nonneg : ∀ m, 0 ≤ weight m
  /-- Unit sum of weights. -/ sum_weight_eq_one : ∑ m : Fin M, weight m = 1
  /-- Global loss sum. -/ globalL_eq : ∀ w, globalL w = ∑ m : Fin M, weight m * localL m w
  /-- Global grad. -/ gradGlobalL_eq : ∀ w, gradGlobalL w = ∑ m : Fin M, weight m • gradLocalL m w
  /-- Global minimizer `wStar`. -/ wStar : EuclideanSpace ℝ (Fin S)
  /-- Global optimality of `wStar`. -/ isMin_wStar : IsMinOn globalL Set.univ wStar
  /-- Smoothness constant `ℓ > 0`. -/ ℓ : ℝ
  /-- Strict positivity of `ℓ`. -/ ℓ_pos : 0 < ℓ
  /-- Smoothness. -/ smooth_globalL : TauCeti.HasLipschitzGrad ℓ globalL gradGlobalL
  /-- Strong convexity constant `μ > 0`. -/ μ : ℝ
  /-- Strict positivity of `μ`. -/ μ_pos : 0 < μ
  /-- `μ`-strong convexity. -/ strongConvex_globalL : StrongConvexOn Set.univ μ globalL
  /-- Model trajectory `w n ω`. -/ w : ℕ → Ω → EuclideanSpace ℝ (Fin S)
  /-- Local stochastic gradients `g n m ω`. -/ g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin S)
  /-- Compressed gradients `compG n m ω`. -/ compG : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin S)
  /-- Binary upload indicators `rx n m ω`. -/ rx : ℕ → Fin M → Ω → ℝ
  /-- Upload success probabilities `q n m`. -/ q : ℕ → Fin M → ℝ
  /-- Strict positivity of `q n m`. -/ q_pos : ∀ n m, 0 < q n m
  /-- Upper bound `q n m ≤ 1`. -/ q_le_one : ∀ n m, q n m ≤ 1
  /-- Compression variance factors `δ n m`. -/ δ : ℕ → Fin M → ℝ
  /-- Nonnegativity of `δ n m`. -/ δ_nonneg : ∀ n m, 0 ≤ δ n m
  /-- Local SGD variance bound `σ ≥ 0`. -/ σ : ℝ
  /-- Nonnegativity of `σ`. -/ σ_nonneg : 0 ≤ σ
  /-- Gradient second-moment bound `G ≥ 0`. -/ G : ℝ
  /-- Nonnegativity of `G`. -/ G_nonneg : 0 ≤ G
  /-- Learning-rate schedule `η n ≥ 0`. -/ η : ℕ → ℝ
  /-- Nonnegativity of `η n`. -/ η_nonneg : ∀ n, 0 ≤ η n
  /-- Unbiased aggregation update rule. -/
  update_eq : ∀ n ω,
    w (n + 1) ω = w n ω - η n • ∑ m : Fin M, (weight m / q n m) • (rx n m ω • compG n m ω)
  /-- Sub-σ-algebra `mW n` generated up to iterate `w n`. -/ mW : ℕ → MeasurableSpace Ω
  /-- Ambient inclusion of `mW n`. -/ mW_le : ∀ n, mW n ≤ MeasureSpace.toMeasurableSpace
  /-- Measurability of `w n`. -/ stronglyMeasurable_w_mW : ∀ n, StronglyMeasurable[mW n] (w n)
  /-- Sub-σ-algebra `mWG n` generated up to `(w n, g n)`. -/ mWG : ℕ → MeasurableSpace Ω
  /-- Ambient inclusion of `mWG n`. -/ mWG_le : ∀ n, mWG n ≤ MeasureSpace.toMeasurableSpace
  /-- Nested inclusion `mW n ≤ mWG n`. -/ mW_le_mWG : ∀ n, mW n ≤ mWG n
  /-- Measurability of `g`. -/ stronglyMeasurable_g_mWG : ∀ n m, StronglyMeasurable[mWG n] (g n m)
  /-- Measurable `compG`. -/ stronglyMeasurable_compG : ∀ n m, StronglyMeasurable (compG n m)
  /-- Measurability of `rx n m`. -/ measurable_rx : ∀ n m, Measurable (rx n m)
  /-- Square-integrability of `w n`. -/ memLp_w : ∀ n, MemLp (w n) 2 ℙ
  /-- Square-integrability of `g n m`. -/ memLp_g : ∀ n m, MemLp (g n m) 2 ℙ
  /-- `L²` `compG`. -/ memLp_compG : ∀ n m, MemLp (compG n m) 2 ℙ
  /-- `L²` `∇L_m(w)`. -/ memLp_gradLocalL : ∀ n m, MemLp (fun ω ↦ gradLocalL m (w n ω)) 2 ℙ
  /-- `{0, 1}` support. -/ rx_zero_or_one : ∀ n m, ∀ᵐ ω ∂ℙ, rx n m ω = 0 ∨ rx n m ω = 1
  /-- Upload prob. -/ rx_prob_one : ∀ n m, (ℙ : Measure Ω).real {ω | rx n m ω = 1} = q n m
  /-- Indep `rx`. -/ rx_pairwise_indep : ∀ n, Pairwise fun m₁ m₂ ↦ IndepFun (rx n m₁) (rx n m₂) ℙ
  /-- Independence of `rx n` from `(w n, g n, compG n)`. -/
  rx_indep_state : ∀ n, IndepFun (fun ω m ↦ rx n m ω)
    (fun ω ↦ (w n ω, fun m ↦ g n m ω, fun m ↦ compG n m ω)) ℙ
  /-- SGD unbiased. -/ sgd_condExp : ∀ n m, ℙ[g n m | mW n] =ᵐ[ℙ] fun ω ↦ gradLocalL m (w n ω)
  /-- Conditional SGD unbiasedness given `mW n` and another device's `g n m₂`. -/
  sgd_condExp_other : ∀ n, Pairwise fun m₁ m₂ ↦
    ℙ[g n m₁ | mW n ⊔ MeasurableSpace.comap (g n m₂) inferInstance] =ᵐ[ℙ]
      fun ω ↦ gradLocalL m₁ (w n ω)
  /-- SGD var. -/ sgd_var_le : ∀ n m, ∫ ω, ‖g n m ω - gradLocalL m (w n ω)‖ ^ 2 ∂ℙ ≤ σ ^ 2
  /-- Comp unbiased. -/ comp_condExp : ∀ n m, ℙ[compG n m | mWG n] =ᵐ[ℙ] g n m
  /-- Conditional compression unbiasedness given `mWG n` and another device's `compG n m₂`. -/
  comp_condExp_other : ∀ n, Pairwise fun m₁ m₂ ↦
    ℙ[compG n m₁ | mWG n ⊔ MeasurableSpace.comap (compG n m₂) inferInstance] =ᵐ[ℙ] g n m₁
  /-- Compression variance bound `𝔼[‖compG n m - g n m‖²] ≤ δ n m * 𝔼[‖g n m‖²]`. -/
  comp_var_le : ∀ n m, ∫ ω, ‖compG n m ω - g n m ω‖ ^ 2 ∂ℙ ≤ δ n m * ∫ ω, ‖g n m ω‖ ^ 2 ∂ℙ
  /-- Second moment. -/ grad_second_moment_le : ∀ n m, ∫ ω, ‖g n m ω‖ ^ 2 ∂ℙ ≤ G

/-! ### 3. Conditional-Expectation Orthogonality and L2 Helpers -/

section L2Helpers
variable {E Ω : Type*} [NormedAddCommGroup E] [MeasureSpace Ω]

private lemma integrable_norm_sq_of_memLp {f : Ω → E} (hf : MemLp f 2 ℙ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) ℙ := by simpa using hf.integrable_norm_pow (by norm_num)

private lemma memLp_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 ℙ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω
      from funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable [InnerProductSpace ℝ E]

private lemma memLp_smul_of_ae_bound [IsProbabilityMeasure (ℙ : Measure Ω)] {u : Ω → ℝ}
    {f : Ω → E} (hu : Measurable u) {C : ℝ} (hbound : ∀ᵐ ω ∂ℙ, |u ω| ≤ C) (hf : MemLp f 2 ℙ) :
    MemLp (fun ω ↦ u ω • f ω) 2 ℙ := by
  obtain ⟨_, hω₀⟩ := hbound.exists
  have hC : 0 ≤ C := (abs_nonneg _).trans hω₀
  refine (hf.const_smul C).of_le (hu.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [hbound] with ω hω
  change ‖u ω • f ω‖ ≤ ‖C • f ω‖
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

private lemma integrable_inner_of_memLp {f g : Ω → E} (hf : MemLp f 2 ℙ) (hg : MemLp g 2 ℙ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) ℙ := by
  have hdom : Integrable (fun ω ↦ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2) ℙ :=
    ((integrable_norm_sq_of_memLp hf).add (integrable_norm_sq_of_memLp hg)).div_const 2
  refine Integrable.mono' hdom (Continuous.comp_aestronglyMeasurable₂ continuous_inner
    hf.aestronglyMeasurable hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (f ω) (g ω)).trans (by nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)])

private lemma integral_norm_sq_add_of_integral_inner_eq_zero {f g : Ω → E}
    (hf : MemLp f 2 ℙ) (hg : MemLp g 2 ℙ) (hortho : ∫ ω, ⟪f ω, g ω⟫ ∂ℙ = 0) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂ℙ = ∫ ω, ‖f ω‖ ^ 2 ∂ℙ + ∫ ω, ‖g ω‖ ^ 2 ∂ℙ := by
  have hf2 := integrable_norm_sq_of_memLp hf
  have hg2 := integrable_norm_sq_of_memLp hg
  have hfg := (integrable_inner_of_memLp hf hg).const_mul 2
  have h12 : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + 2 * ⟪f ω, g ω⟫) ℙ := hf2.add hfg
  rw [show (fun ω ↦ ‖f ω + g ω‖ ^ 2) = fun ω ↦ (‖f ω‖ ^ 2 + 2 * ⟪f ω, g ω⟫) + ‖g ω‖ ^ 2
    from funext fun ω ↦ norm_add_sq_real (f ω) (g ω), integral_add h12 hg2,
    integral_add hf2 hfg, integral_const_mul, hortho]; ring

private lemma integral_inner_smul_sum_eq_zero {M : ℕ} (c : ℝ) (a : Fin M → ℝ)
    (X : Fin M → Ω → E) (Y : Ω → E) (hX : ∀ m, MemLp (X m) 2 (ℙ : Measure Ω))
    (hY : MemLp Y 2 (ℙ : Measure Ω)) (h0 : ∀ m, ∫ ω, ⟪X m ω, Y ω⟫ ∂(ℙ : Measure Ω) = 0) :
    ∫ ω, ⟪c • ∑ m : Fin M, a m • X m ω, Y ω⟫ ∂(ℙ : Measure Ω) = 0 := by
  have hfn : (fun ω ↦ ⟪c • ∑ m : Fin M, a m • X m ω, Y ω⟫) =
      fun ω ↦ c * ∑ m : Fin M, a m * ⟪X m ω, Y ω⟫ := by
    ext ω; rw [real_inner_smul_left, sum_inner]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_left _ _ _
  rw [hfn, integral_const_mul, integral_finsetSum Finset.univ
    (fun m _ ↦ (integrable_inner_of_memLp (hX m) hY).const_mul (a m)),
    Finset.sum_eq_zero fun m _ ↦ by rw [integral_const_mul, h0 m, mul_zero], mul_zero]

private lemma integral_norm_sq_smul_sum_eq {M : ℕ} (η : ℝ) (c : Fin M → ℝ)
    (Z : Fin M → Ω → E) (hZ : ∀ m, MemLp (Z m) 2 (ℙ : Measure Ω))
    (hortho : Pairwise fun m₁ m₂ ↦ ∫ ω, ⟪Z m₁ ω, Z m₂ ω⟫ ∂(ℙ : Measure Ω) = 0) :
    ∫ ω, ‖η • ∑ m : Fin M, c m • Z m ω‖ ^ 2 ∂(ℙ : Measure Ω) =
      η ^ 2 * ∑ m : Fin M, (c m) ^ 2 * ∫ ω, ‖Z m ω‖ ^ 2 ∂(ℙ : Measure Ω) := by
  have hexpand : (fun ω ↦ ‖η • ∑ m : Fin M, c m • Z m ω‖ ^ 2) =
      fun ω ↦ η ^ 2 * ∑ m₁ : Fin M, ∑ m₂ : Fin M, (c m₁ * c m₂) * ⟪Z m₁ ω, Z m₂ ω⟫ := by
    ext ω; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]; congr 1; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hexpand, integral_const_mul, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦
      (integrable_inner_of_memLp (hZ m₁) (hZ m₂)).const_mul (c m₁ * c m₂)]
  congr 1; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m₂ _ ↦
    (integrable_inner_of_memLp (hZ m₁) (hZ m₂)).const_mul (c m₁ * c m₂)]
  have hcollapse : ∑ m₂ : Fin M, ∫ ω, (c m₁ * c m₂) * ⟪Z m₁ ω, Z m₂ ω⟫ ∂(ℙ : Measure Ω) =
      ∑ m₂ : Fin M, if m₂ = m₁ then (c m₁) ^ 2 * ∫ ω, ‖Z m₁ ω‖ ^ 2 ∂(ℙ : Measure Ω) else 0 :=
    Finset.sum_congr rfl fun m₂ _ ↦ by
      rw [integral_const_mul]; split_ifs with h12
      · subst h12; simp_rw [real_inner_self_eq_norm_sq]; ring
      · rw [hortho (Ne.symm h12), mul_zero]
  rw [hcollapse, Finset.sum_ite_eq' Finset.univ m₁]; simp

private lemma integral_norm_sq_smul_sum_le {M : ℕ} (η : ℝ) (c B : Fin M → ℝ)
    (Z : Fin M → Ω → E) (hZ : ∀ m, MemLp (Z m) 2 (ℙ : Measure Ω))
    (hortho : Pairwise fun m₁ m₂ ↦ ∫ ω, ⟪Z m₁ ω, Z m₂ ω⟫ ∂(ℙ : Measure Ω) = 0)
    (hB : ∀ m, ∫ ω, ‖Z m ω‖ ^ 2 ∂(ℙ : Measure Ω) ≤ B m) :
    ∫ ω, ‖η • ∑ m : Fin M, c m • Z m ω‖ ^ 2 ∂(ℙ : Measure Ω) ≤
      η ^ 2 * ∑ m : Fin M, (c m) ^ 2 * B m := by
  rw [integral_norm_sq_smul_sum_eq η c Z hZ hortho]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hB m) (sq_nonneg _)) (sq_nonneg _)

end L2Helpers

private lemma sm_finset_fun_sum {ι E Ω : Type*} [NormedAddCommGroup E] (mΩ : MeasurableSpace Ω)
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, StronglyMeasurable[mΩ] (f i)) :
    StronglyMeasurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (stronglyMeasurable_const : StronglyMeasurable[mΩ] (fun _ : Ω ↦ (0 : E)))
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω
      from funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_inner_sub_eq_zero_of_condExp {S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {mF : MeasurableSpace Ω}
    (hm : mF ≤ MeasureSpace.toMeasurableSpace) {u v b : Ω → EuclideanSpace ℝ (Fin S)}
    (hu : MemLp u 2 ℙ) (hv : MemLp v 2 ℙ) (hb : MemLp b 2 ℙ) (hu_sm : StronglyMeasurable[mF] u)
    (hcond : ℙ[v | mF] =ᵐ[ℙ] b) : ∫ ω, ⟪u ω, v ω - b ω⟫ ∂ℙ = 0 := by
  have hfin : IsFiniteMeasure ((ℙ).trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; exact measure_lt_top _ _⟩
  let pr : Fin S → EuclideanSpace ℝ (Fin S) →L[ℝ] ℝ := EuclideanSpace.proj
  have hcoord : ∀ i : Fin S, Integrable (fun ω ↦ u ω i * (v ω i - b ω i)) ℙ := fun i ↦
    ((pr i).comp_memLp' hu).integrable_mul (((pr i).comp_memLp' hv).sub ((pr i).comp_memLp' hb))
  rw [show (fun ω ↦ ⟪u ω, v ω - b ω⟫) = fun ω ↦ ∑ i : Fin S, u ω i * (v ω i - b ω i) by
      ext ω; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
    integral_finsetSum Finset.univ fun i _ ↦ hcoord i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have huv : Integrable (fun ω ↦ u ω i * v ω i) ℙ :=
    ((pr i).comp_memLp' hu).integrable_mul ((pr i).comp_memLp' hv)
  have hub : Integrable (fun ω ↦ u ω i * b ω i) ℙ :=
    ((pr i).comp_memLp' hu).integrable_mul ((pr i).comp_memLp' hb)
  have hcond_i : ℙ[fun ω ↦ v ω i | mF] =ᵐ[ℙ] fun ω ↦ b ω i :=
    ((pr i).comp_condExp_comm (hv.integrable one_le_two)).symm.trans (hcond.fun_comp (pr i))
  have hpull : ℙ[(fun ω ↦ u ω i) * (fun ω ↦ v ω i) | mF] =ᵐ[ℙ]
      (fun ω ↦ u ω i) * ℙ[fun ω ↦ v ω i | mF] :=
    condExp_mul_of_stronglyMeasurable_left ((pr i).continuous.comp_stronglyMeasurable hu_sm) huv
      (((pr i).comp_memLp' hv).integrable one_le_two)
  have hmul_ae : ℙ[fun ω ↦ u ω i * v ω i | mF] =ᵐ[ℙ] fun ω ↦ u ω i * b ω i := by
    filter_upwards [hpull, hcond_i] with ω h1 h2; exact h1.trans (by simp [h2])
  rw [show (fun ω ↦ u ω i * (v ω i - b ω i)) = fun ω ↦ u ω i * v ω i - u ω i * b ω i
    from funext fun _ ↦ mul_sub _ _ _, integral_sub huv hub, ← integral_condExp hm,
    integral_congr_ae hmul_ae, sub_self]

private lemma integral_inner_sub_left_eq_zero_of_condExp {S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {mF : MeasurableSpace Ω}
    (hm : mF ≤ MeasureSpace.toMeasurableSpace) {u v b : Ω → EuclideanSpace ℝ (Fin S)}
    (hu : MemLp u 2 ℙ) (hv : MemLp v 2 ℙ) (hb : MemLp b 2 ℙ) (hu_sm : StronglyMeasurable[mF] u)
    (hcond : ℙ[v | mF] =ᵐ[ℙ] b) : ∫ ω, ⟪v ω - b ω, u ω⟫ ∂ℙ = 0 := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)]
  exact integral_inner_sub_eq_zero_of_condExp hm hu hv hb hu_sm hcond

/-! ### 4. Derived Orthogonality Relations and Per-Round Error Bounds -/

section ProcessLemmas
variable {M S : ℕ} {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]

/-- Integrability of the squared iterate distance `‖P.w n ω - P.wStar‖ ^ 2`. -/
theorem StochasticFEELProcess.integrable_norm_w_sub_wStar_sq
    (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    Integrable (fun ω ↦ ‖P.w n ω - P.wStar‖ ^ 2) (ℙ : Measure Ω) :=
  integrable_norm_sq_of_memLp ((P.memLp_w n).sub (memLp_const P.wStar))

/-- Integrability of the objective suboptimality `P.globalL (P.w n ω) - P.globalL P.wStar`. -/
theorem StochasticFEELProcess.integrable_globalL_sub_wStar
    (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    Integrable (fun ω ↦ P.globalL (P.w n ω) - P.globalL P.wStar) (ℙ : Measure Ω) := by
  refine Integrable.mono' ((P.integrable_norm_w_sub_wStar_sq n).const_mul (P.ℓ / 2))
    (((P.smooth_globalL.continuous.comp_stronglyMeasurable
      ((P.stronglyMeasurable_w_mW n).mono (P.mW_le n))).sub
      stronglyMeasurable_const).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (P.isMin_wStar (Set.mem_univ (P.w n ω))))]
  exact P.smooth_globalL.sub_le_half_mul_norm_sub_sq_of_isMin P.isMin_wStar (P.w n ω)

private lemma memLp_wBar (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    MemLp (wBar P.w P.compG P.η P.weight n) 2 ℙ :=
  (P.memLp_w n).sub ((memLp_finset_sum' Finset.univ fun m _ ↦
    (P.memLp_compG n m).const_smul (P.weight m)).const_smul (P.η n))

private lemma memLp_wTilde (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    MemLp (wTilde P.w P.g P.η P.weight n) 2 ℙ :=
  (P.memLp_w n).sub ((memLp_finset_sum' Finset.univ fun m _ ↦
    (P.memLp_g n m).const_smul (P.weight m)).const_smul (P.η n))

private lemma memLp_gradGlobalL_w (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    MemLp (fun ω ↦ P.gradGlobalL (P.w n ω)) 2 ℙ := by
  rw [funext fun ω ↦ P.gradGlobalL_eq (P.w n ω)]
  exact memLp_finset_sum' Finset.univ fun k _ ↦ (P.memLp_gradLocalL n k).const_smul (P.weight k)

/-- Orthogonality of compression error `compG n m - g n m` to `wTilde n - wStar`. -/
theorem StochasticFEELProcess.comp_ortho_wTilde
    (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    ∫ ω, ⟪P.compG n m ω - P.g n m ω,
      wTilde P.w P.g P.η P.weight n ω - P.wStar⟫ ∂(ℙ : Measure Ω) = 0 :=
  integral_inner_sub_left_eq_zero_of_condExp (P.mWG_le n)
    ((memLp_wTilde P n).sub (memLp_const P.wStar)) (P.memLp_compG n m) (P.memLp_g n m)
    ((((P.stronglyMeasurable_w_mW n).mono (P.mW_le_mWG n)).sub
      ((sm_finset_fun_sum (P.mWG n) Finset.univ fun k _ ↦
        (P.stronglyMeasurable_g_mWG n k).const_smul (P.weight k)).const_smul
        (P.η n))).sub stronglyMeasurable_const)
    (P.comp_condExp n m)

/-- Orthogonality of compression error `compG n m - g n m` to `g n m`. -/
theorem StochasticFEELProcess.comp_ortho_grad
    (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    ∫ ω, ⟪P.compG n m ω - P.g n m ω, P.g n m ω⟫ ∂(ℙ : Measure Ω) = 0 :=
  integral_inner_sub_left_eq_zero_of_condExp (P.mWG_le n) (P.memLp_g n m) (P.memLp_compG n m)
    (P.memLp_g n m) (P.stronglyMeasurable_g_mWG n m) (P.comp_condExp n m)

/-- Pairwise orthogonality of compression errors across distinct devices. -/
theorem StochasticFEELProcess.comp_pairwise_ortho (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    Pairwise fun m₁ m₂ ↦ ∫ ω, ⟪P.compG n m₁ ω - P.g n m₁ ω,
      P.compG n m₂ ω - P.g n m₂ ω⟫ ∂(ℙ : Measure Ω) = 0 := by
  intro m₁ m₂ hm₁₂
  let mF : MeasurableSpace Ω := P.mWG n ⊔ MeasurableSpace.comap (P.compG n m₂) inferInstance
  have hm₂ : Measurable[mF] (P.compG n m₂) :=
    (measurable_iff_comap_le.2 le_rfl).mono le_sup_right le_rfl
  exact integral_inner_sub_left_eq_zero_of_condExp
    (sup_le (P.mWG_le n) (P.stronglyMeasurable_compG n m₂).measurable.comap_le)
    ((P.memLp_compG n m₂).sub (P.memLp_g n m₂)) (P.memLp_compG n m₁) (P.memLp_g n m₁)
    (hm₂.stronglyMeasurable.sub ((P.stronglyMeasurable_g_mWG n m₂).mono le_sup_left))
    (P.comp_condExp_other n hm₁₂)

/-- Orthogonality of local SGD noise `g n m - ∇L_m(w n)` to `w n - η n • ∇L(w n) - wStar`. -/
theorem StochasticFEELProcess.sgd_ortho_gd (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    ∫ ω, ⟪P.w n ω - P.η n • P.gradGlobalL (P.w n ω) - P.wStar,
      P.g n m ω - P.gradLocalL m (P.w n ω)⟫ ∂(ℙ : Measure Ω) = 0 :=
  integral_inner_sub_eq_zero_of_condExp (P.mW_le n)
    (((P.memLp_w n).sub ((memLp_gradGlobalL_w P n).const_smul (P.η n))).sub (memLp_const P.wStar))
    (P.memLp_g n m) (P.memLp_gradLocalL n m)
    (((P.stronglyMeasurable_w_mW n).sub
      ((P.smooth_globalL.continuous_grad.comp_stronglyMeasurable
        (P.stronglyMeasurable_w_mW n)).const_smul (P.η n))).sub stronglyMeasurable_const)
    (P.sgd_condExp n m)

/-- Pairwise orthogonality of local SGD noises across distinct devices. -/
theorem StochasticFEELProcess.sgd_pairwise_ortho (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    Pairwise fun m₁ m₂ ↦ ∫ ω, ⟪P.g n m₁ ω - P.gradLocalL m₁ (P.w n ω),
      P.g n m₂ ω - P.gradLocalL m₂ (P.w n ω)⟫ ∂(ℙ : Measure Ω) = 0 := by
  intro m₁ m₂ hm₁₂
  let mF : MeasurableSpace Ω := P.mW n ⊔ MeasurableSpace.comap (P.g n m₂) inferInstance
  have hmF : mF ≤ MeasureSpace.toMeasurableSpace :=
    sup_le (P.mW_le n) ((P.stronglyMeasurable_g_mWG n m₂).mono (P.mWG_le n)).measurable.comap_le
  have hm₂ : Measurable[mF] (P.g n m₂) :=
    (measurable_iff_comap_le.2 le_rfl).mono le_sup_right le_rfl
  let u' : Ω → EuclideanSpace ℝ (Fin S) := fun ω ↦ P.g n m₂ ω - ℙ[P.g n m₂ | P.mW n] ω
  have hu'_ae : (fun ω ↦ P.g n m₂ ω - P.gradLocalL m₂ (P.w n ω)) =ᵐ[ℙ] u' :=
    (Filter.EventuallyEq.refl _ _).sub (P.sgd_condExp n m₂).symm
  rw [show ∫ ω, ⟪P.g n m₁ ω - P.gradLocalL m₁ (P.w n ω),
      P.g n m₂ ω - P.gradLocalL m₂ (P.w n ω)⟫ ∂ℙ =
      ∫ ω, ⟪P.g n m₁ ω - P.gradLocalL m₁ (P.w n ω), u' ω⟫ ∂ℙ by
    refine integral_congr_ae ?_; filter_upwards [hu'_ae] with ω hω; rw [hω]]
  exact integral_inner_sub_left_eq_zero_of_condExp hmF
    (((P.memLp_g n m₂).sub (P.memLp_gradLocalL n m₂)).ae_eq hu'_ae)
    (P.memLp_g n m₁) (P.memLp_gradLocalL n m₁)
    (hm₂.stronglyMeasurable.sub (stronglyMeasurable_condExp.mono le_sup_left))
    (P.sgd_condExp_other n hm₁₂)

private lemma rx_ae_eq_indicator (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    P.rx n m =ᵐ[ℙ] {ω | P.rx n m ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [P.rx_zero_or_one n m] with ω hω
  by_cases h1 : P.rx n m ω = 1 <;> [simp [h1]; simp [hω.resolve_right h1]]

private lemma integrable_rx (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    Integrable (P.rx n m) ℙ :=
  ((integrable_const (1 : ℝ)).indicator
    ((P.measurable_rx n m) (measurableSet_singleton 1))).congr (rx_ae_eq_indicator P n m).symm

private lemma integral_rx_eq (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    ∫ ω, P.rx n m ω ∂ℙ = P.q n m := by
  have hA : MeasurableSet {ω | P.rx n m ω = 1} := (P.measurable_rx n m) (measurableSet_singleton 1)
  rw [integral_congr_ae (rx_ae_eq_indicator P n m), integral_indicator hA, setIntegral_const,
    smul_eq_mul, mul_one, P.rx_prob_one n m]

private lemma integral_rx_div_sub_one_eq_zero (P : StochasticFEELProcess M S Ω) (n : ℕ)
    (m : Fin M) : ∫ ω, (P.rx n m ω / P.q n m - 1) ∂ℙ = 0 := by
  rw [integral_sub ((integrable_rx P n m).div_const (P.q n m)) (integrable_const 1),
    integral_div, integral_rx_eq P n m, integral_const, smul_eq_mul, mul_one,
    div_self (P.q_pos n m).ne']; simp [Measure.real]

private lemma integral_rx_div_sub_one_sq (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    ∫ ω, (P.rx n m ω / P.q n m - 1) ^ 2 ∂ℙ = 1 / P.q n m - 1 := by
  have hae : (fun ω ↦ (P.rx n m ω / P.q n m - 1) ^ 2) =ᵐ[ℙ]
      fun ω ↦ ((1 - 2 * P.q n m) / (P.q n m) ^ 2) * P.rx n m ω + 1 := by
    filter_upwards [P.rx_zero_or_one n m] with ω hω
    have hq : P.q n m ≠ 0 := (P.q_pos n m).ne'
    rcases hω with h0 | h1 <;> [simp [h0]; (rw [h1]; field_simp [hq]; ring)]
  rw [integral_congr_ae hae,
    integral_add ((integrable_rx P n m).const_mul _) (integrable_const 1),
    integral_const_mul, integral_rx_eq P n m, integral_const, smul_eq_mul, mul_one,
    show (ℙ : Measure Ω).real Set.univ = 1 by simp [Measure.real]]
  have hq : P.q n m ≠ 0 := (P.q_pos n m).ne'
  field_simp [hq]; ring

private lemma w_succ_sub_wBar_eq (P : StochasticFEELProcess M S Ω) (n : ℕ) (ω : Ω) :
    P.w (n + 1) ω - wBar P.w P.compG P.η P.weight n ω =
      -P.η n • ∑ m : Fin M, P.weight m • ((P.rx n m ω / P.q n m - 1) • P.compG n m ω) := by
  rw [P.update_eq n ω, wBar_def]
  have hsub :
      (P.w n ω - P.η n • ∑ m : Fin M, (P.weight m / P.q n m) • (P.rx n m ω • P.compG n m ω)) -
        (P.w n ω - P.η n • ∑ m : Fin M, P.weight m • P.compG n m ω) =
      -P.η n • ∑ m : Fin M, ((P.weight m / P.q n m) • (P.rx n m ω • P.compG n m ω) -
        P.weight m • P.compG n m ω) := by rw [neg_smul, Finset.sum_sub_distrib, smul_sub]; abel
  rw [hsub]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul]; congr 1; ring

private lemma wBar_sub_wTilde_eq (P : StochasticFEELProcess M S Ω) (n : ℕ) (ω : Ω) :
    wBar P.w P.compG P.η P.weight n ω - wTilde P.w P.g P.η P.weight n ω =
      -P.η n • ∑ m : Fin M, P.weight m • (P.compG n m ω - P.g n m ω) := by
  rw [wBar_def, wTilde_def]
  have hsum : (∑ m : Fin M, P.weight m • P.compG n m ω) - (∑ m : Fin M, P.weight m • P.g n m ω) =
      ∑ m : Fin M, P.weight m • (P.compG n m ω - P.g n m ω) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  rw [← hsum, neg_smul, smul_sub]; abel

private lemma memLp_rx_factor_smul_compG (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    MemLp (fun ω ↦ (P.rx n m ω / P.q n m - 1) • P.compG n m ω) 2 ℙ := by
  refine memLp_smul_of_ae_bound (((P.measurable_rx n m).div_const (P.q n m)).sub measurable_const)
    (C := 1 / P.q n m + 1) ?_ (P.memLp_compG n m)
  filter_upwards [P.rx_zero_or_one n m] with ω hω
  have hq0 := one_div_pos.mpr (P.q_pos n m)
  rcases hω with h0 | h1
  · rw [h0, zero_div, zero_sub, abs_neg, abs_one]; linarith
  · rw [h1, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

private lemma integral_rx_state_mul (P : StochasticFEELProcess M S Ω) (n : ℕ)
    {φ : (Fin M → ℝ) → ℝ} (hφ : Continuous φ)
    {ψ : EuclideanSpace ℝ (Fin S) × (Fin M → EuclideanSpace ℝ (Fin S)) ×
      (Fin M → EuclideanSpace ℝ (Fin S)) → ℝ} (hψ : Continuous ψ) :
    ∫ ω, φ (fun m ↦ P.rx n m ω) *
      ψ (P.w n ω, fun m ↦ P.g n m ω, fun m ↦ P.compG n m ω) ∂ℙ =
    (∫ ω, φ (fun m ↦ P.rx n m ω) ∂ℙ) *
      ∫ ω, ψ (P.w n ω, fun m ↦ P.g n m ω, fun m ↦ P.compG n m ω) ∂ℙ := by
  have hrx : Measurable (fun ω m ↦ P.rx n m ω) := measurable_pi_iff.2 (P.measurable_rx n)
  have hst : Measurable (fun ω ↦ (P.w n ω, fun m ↦ P.g n m ω, fun m ↦ P.compG n m ω)) :=
    ((P.stronglyMeasurable_w_mW n).mono (P.mW_le n)).measurable.prodMk
      ((measurable_pi_iff.2 fun m ↦
        ((P.stronglyMeasurable_g_mWG n m).mono (P.mWG_le n)).measurable).prodMk
        (measurable_pi_iff.2 fun m ↦ (P.stronglyMeasurable_compG n m).measurable))
  exact ((P.rx_indep_state n).comp hφ.measurable hψ.measurable).integral_fun_mul_eq_mul_integral
    (hφ.measurable.comp hrx).aestronglyMeasurable (hψ.measurable.comp hst).aestronglyMeasurable

private lemma integral_rx_factor_mul_wBar_sub_wStar
    (P : StochasticFEELProcess M S Ω) (n : ℕ) (m : Fin M) :
    ∫ ω, (P.rx n m ω / P.q n m - 1) *
      ⟪P.compG n m ω, wBar P.w P.compG P.η P.weight n ω - P.wStar⟫ ∂ℙ = 0 := by
  have h := integral_rx_state_mul P n (φ := fun r ↦ r m / P.q n m - 1) (by fun_prop)
    (ψ := fun s ↦ ⟪s.2.2 m, (s.1 - P.η n • ∑ k : Fin M, P.weight k • s.2.2 k) - P.wStar⟫)
    (by fun_prop)
  dsimp only at h
  simp_rw [wBar_def]; rw [h, integral_rx_div_sub_one_eq_zero P n m, zero_mul]

/-- Orthogonal three-term decomposition of expected squared distance to `wStar`. -/
theorem expected_sq_dist_decomp (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    ∫ ω, ‖P.w (n + 1) ω - P.wStar‖ ^ 2 ∂(ℙ : Measure Ω) =
      ∫ ω, ‖P.w (n + 1) ω - wBar P.w P.compG P.η P.weight n ω‖ ^ 2 ∂(ℙ : Measure Ω) +
        ∫ ω, ‖wBar P.w P.compG P.η P.weight n ω - wTilde P.w P.g P.η P.weight n ω‖ ^ 2
          ∂(ℙ : Measure Ω) +
        ∫ ω, ‖wTilde P.w P.g P.η P.weight n ω - P.wStar‖ ^ 2 ∂(ℙ : Measure Ω) := by
  let A := fun ω ↦ P.w (n + 1) ω - wBar P.w P.compG P.η P.weight n ω
  let B := fun ω ↦ wBar P.w P.compG P.η P.weight n ω - wTilde P.w P.g P.η P.weight n ω
  let C := fun ω ↦ wTilde P.w P.g P.η P.weight n ω - P.wStar
  let BC := fun ω ↦ wBar P.w P.compG P.η P.weight n ω - P.wStar
  have hmemA : MemLp A 2 ℙ := (P.memLp_w (n + 1)).sub (memLp_wBar P n)
  have hmemB : MemLp B 2 ℙ := (memLp_wBar P n).sub (memLp_wTilde P n)
  have hmemC : MemLp C 2 ℙ := (memLp_wTilde P n).sub (memLp_const P.wStar)
  have hmemBC : MemLp BC 2 ℙ := (memLp_wBar P n).sub (memLp_const P.wStar)
  have hortho1 : ∫ ω, ⟪A ω, BC ω⟫ ∂ℙ = 0 := by
    simp_rw [show ∀ ω, A ω = _ from w_succ_sub_wBar_eq P n]
    refine integral_inner_smul_sum_eq_zero (-P.η n) P.weight _ BC
      (memLp_rx_factor_smul_compG P n) hmemBC fun m ↦ ?_
    simp_rw [real_inner_smul_left]; exact integral_rx_factor_mul_wBar_sub_wStar P n m
  have hortho2 : ∫ ω, ⟪B ω, C ω⟫ ∂ℙ = 0 := by
    simp_rw [show ∀ ω, B ω = _ from wBar_sub_wTilde_eq P n]
    exact integral_inner_smul_sum_eq_zero (-P.η n) P.weight _ C
      (fun m ↦ (P.memLp_compG n m).sub (P.memLp_g n m)) hmemC (P.comp_ortho_wTilde n)
  simp_rw [show ∀ ω, P.w (n + 1) ω - P.wStar = A ω + BC ω from fun _ ↦ by dsimp [A, BC]; abel]
  rw [integral_norm_sq_add_of_integral_inner_eq_zero hmemA hmemBC hortho1]
  simp_rw [show ∀ ω, BC ω = B ω + C ω from fun _ ↦ by dsimp [B, C, BC]; abel]
  rw [integral_norm_sq_add_of_integral_inner_eq_zero hmemB hmemC hortho2, add_assoc]

/-- Exact outage error variance identity at round `n`. -/
theorem outage_error_eq (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    ∫ ω, ‖P.w (n + 1) ω - wBar P.w P.compG P.η P.weight n ω‖ ^ 2 ∂(ℙ : Measure Ω) =
      (P.η n) ^ 2 * ∑ m : Fin M, (P.weight m) ^ 2 * (1 / P.q n m - 1) *
        ∫ ω, ‖P.compG n m ω‖ ^ 2 ∂(ℙ : Measure Ω) := by
  let U : Fin M → Ω → ℝ := fun m ω ↦ P.rx n m ω / P.q n m - 1
  let Z : Fin M → Ω → EuclideanSpace ℝ (Fin S) := fun m ω ↦ U m ω • P.compG n m ω
  have hfact : ∀ m₁ m₂, ∫ ω, ⟪Z m₁ ω, Z m₂ ω⟫ ∂ℙ =
      (∫ ω, U m₁ ω * U m₂ ω ∂ℙ) * ∫ ω, ⟪P.compG n m₁ ω, P.compG n m₂ ω⟫ ∂ℙ := fun m₁ m₂ ↦ by
    have h := integral_rx_state_mul P n
      (φ := fun r ↦ (r m₁ / P.q n m₁ - 1) * (r m₂ / P.q n m₂ - 1)) (by fun_prop)
      (ψ := fun s ↦ ⟪s.2.2 m₁, s.2.2 m₂⟫) (by fun_prop)
    dsimp only at h
    rw [show (fun ω ↦ ⟪Z m₁ ω, Z m₂ ω⟫) =
        fun ω ↦ (U m₁ ω * U m₂ ω) * ⟪P.compG n m₁ ω, P.compG n m₂ ω⟫
      from funext fun _ ↦ by dsimp [Z]; rw [real_inner_smul_left, real_inner_smul_right]; ring]
    exact h
  have hortho : Pairwise fun m₁ m₂ ↦ ∫ ω, ⟪Z m₁ ω, Z m₂ ω⟫ ∂ℙ = 0 := by
    intro m₁ m₂ hm₁₂; rw [hfact m₁ m₂]
    have haeU : ∀ k, AEStronglyMeasurable (U k) ℙ := fun k ↦
      (((P.measurable_rx n k).div_const (P.q n k)).sub measurable_const).aestronglyMeasurable
    have hindU : IndepFun (U m₁) (U m₂) ℙ := (P.rx_pairwise_indep n hm₁₂).comp
      (by fun_prop : Measurable fun x : ℝ ↦ x / P.q n m₁ - 1)
      (by fun_prop : Measurable fun x : ℝ ↦ x / P.q n m₂ - 1)
    rw [hindU.integral_fun_mul_eq_mul_integral (haeU m₁) (haeU m₂),
      integral_rx_div_sub_one_eq_zero P n m₁, zero_mul, zero_mul]
  simp_rw [w_succ_sub_wBar_eq P n]
  rw [show (-P.η n) = -(P.η n) from rfl, integral_norm_sq_smul_sum_eq (-(P.η n)) P.weight Z
    (memLp_rx_factor_smul_compG P n) hortho, neg_sq]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [hfact m m, show (fun ω ↦ U m ω * U m ω) = fun ω ↦ (P.rx n m ω / P.q n m - 1) ^ 2
    from funext fun _ ↦ by dsimp [U]; ring, integral_rx_div_sub_one_sq P n m, mul_assoc]

/-- Outage error variance bound at round `n`. -/
theorem outage_error_bound (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    ∫ ω, ‖P.w (n + 1) ω - wBar P.w P.compG P.η P.weight n ω‖ ^ 2 ∂(ℙ : Measure Ω) ≤
      (P.η n) ^ 2 * ∑ m : Fin M, (P.weight m) ^ 2 * (1 / P.q n m - 1) * (1 + P.δ n m) *
        ∫ ω, ‖P.g n m ω‖ ^ 2 ∂(ℙ : Measure Ω) := by
  rw [outage_error_eq P n]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (sq_nonneg _)
  have hcomp_decomp : ∫ ω, ‖P.compG n m ω‖ ^ 2 ∂ℙ =
      ∫ ω, ‖P.compG n m ω - P.g n m ω‖ ^ 2 ∂ℙ + ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ := by
    rw [show (fun ω ↦ ‖P.compG n m ω‖ ^ 2) =
      fun ω ↦ ‖(P.compG n m ω - P.g n m ω) + P.g n m ω‖ ^ 2 from funext fun _ ↦ by
        congr 1; abel_nf]
    exact integral_norm_sq_add_of_integral_inner_eq_zero
      ((P.memLp_compG n m).sub (P.memLp_g n m)) (P.memLp_g n m) (P.comp_ortho_grad n m)
  have hle1 : (1 : ℝ) ≤ 1 / P.q n m := (one_le_div (P.q_pos n m)).mpr (P.q_le_one n m)
  have hm := mul_le_mul_of_nonneg_left
    (by linarith [P.comp_var_le n m] :
      ∫ ω, ‖P.compG n m ω‖ ^ 2 ∂ℙ ≤ (1 + P.δ n m) * ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ)
    (mul_nonneg (sq_nonneg (P.weight m)) (sub_nonneg.mpr hle1))
  linarith

/-- Gradient compression error bound at round `n`. -/
theorem compression_error_bound (P : StochasticFEELProcess M S Ω) (n : ℕ) :
    ∫ ω, ‖wBar P.w P.compG P.η P.weight n ω - wTilde P.w P.g P.η P.weight n ω‖ ^ 2
        ∂(ℙ : Measure Ω) ≤
      (P.η n) ^ 2 * ∑ m : Fin M, (P.weight m) ^ 2 * P.δ n m *
        ∫ ω, ‖P.g n m ω‖ ^ 2 ∂(ℙ : Measure Ω) := by
  simp_rw [wBar_sub_wTilde_eq P n, mul_assoc]
  simpa using integral_norm_sq_smul_sum_le (-P.η n) P.weight
    (fun m ↦ P.δ n m * ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ) (fun m ω ↦ P.compG n m ω - P.g n m ω)
    (fun m ↦ (P.memLp_compG n m).sub (P.memLp_g n m)) (P.comp_pairwise_ortho n) (P.comp_var_le n)

/-- Local SGD error bound at round `n` for stepsize `η n ≤ 1 / (2 * ℓ)`. -/
theorem sgd_error_bound (P : StochasticFEELProcess M S Ω) {n : ℕ}
    (hη : P.η n ≤ 1 / (2 * P.ℓ)) :
    ∫ ω, ‖wTilde P.w P.g P.η P.weight n ω - P.wStar‖ ^ 2 ∂(ℙ : Measure Ω) ≤
      (1 - (3 / 2) * P.μ * P.η n) * ∫ ω, ‖P.w n ω - P.wStar‖ ^ 2 ∂(ℙ : Measure Ω) +
        (P.η n) ^ 2 * ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^ 2 := by
  let A := fun ω ↦ P.w n ω - P.η n • P.gradGlobalL (P.w n ω) - P.wStar
  let B := fun ω ↦ (-P.η n) • ∑ m : Fin M, P.weight m • (P.g n m ω - P.gradLocalL m (P.w n ω))
  have hsplit : ∀ ω, wTilde P.w P.g P.η P.weight n ω - P.wStar = A ω + B ω := fun ω ↦ by
    dsimp only [A, B]; rw [wTilde_def, P.gradGlobalL_eq (P.w n ω), neg_smul]
    rw [show (∑ m : Fin M, P.weight m • (P.g n m ω - P.gradLocalL m (P.w n ω))) =
        (∑ m : Fin M, P.weight m • P.g n m ω) - ∑ m : Fin M, P.weight m • P.gradLocalL m (P.w n ω)
      by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ smul_sub _ _ _,
      smul_sub]; abel
  have hmemA : MemLp A 2 ℙ :=
    ((P.memLp_w n).sub ((memLp_gradGlobalL_w P n).const_smul (P.η n))).sub (memLp_const P.wStar)
  have hmemB : MemLp B 2 ℙ :=
    (memLp_finset_sum' Finset.univ fun m _ ↦
      ((P.memLp_g n m).sub (P.memLp_gradLocalL n m)).const_smul (P.weight m)).const_smul (-P.η n)
  have hortho : ∫ ω, ⟪A ω, B ω⟫ ∂ℙ = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)]
    refine integral_inner_smul_sum_eq_zero (-P.η n) P.weight _ A
      (fun m ↦ (P.memLp_g n m).sub (P.memLp_gradLocalL n m)) hmemA fun m ↦ ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)]
    exact P.sgd_ortho_gd n m
  have hA_bound : ∫ ω, ‖A ω‖ ^ 2 ∂ℙ ≤
      (1 - (3 / 2) * P.μ * P.η n) * ∫ ω, ‖P.w n ω - P.wStar‖ ^ 2 ∂ℙ := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_norm_sq_of_memLp hmemA)
      ((P.integrable_norm_w_sub_wStar_sq n).const_mul _) fun ω ↦
      deterministic_gd_step_le P.ℓ_pos P.smooth_globalL P.μ_pos P.strongConvex_globalL
        P.isMin_wStar (P.w n ω) (P.η_nonneg n) hη
  have hB_bound : ∫ ω, ‖B ω‖ ^ 2 ∂ℙ ≤ (P.η n) ^ 2 * ∑ m : Fin M, (P.weight m) ^ 2 * P.σ ^ 2 := by
    simpa [B] using integral_norm_sq_smul_sum_le (-P.η n) P.weight (fun _ ↦ P.σ ^ 2)
      (fun m ω ↦ P.g n m ω - P.gradLocalL m (P.w n ω))
      (fun m ↦ (P.memLp_g n m).sub (P.memLp_gradLocalL n m)) (P.sgd_pairwise_ortho n)
      (P.sgd_var_le n)
  simp_rw [hsplit]; rw [integral_norm_sq_add_of_integral_inner_eq_zero hmemA hmemB hortho]
  exact add_le_add hA_bound hB_bound

/-- One-step expected squared-distance improvement for stepsize `η n ≤ 1 / (2 * ℓ)`. -/
theorem lemma5_per_round_improvement (P : StochasticFEELProcess M S Ω) {n : ℕ}
    (hη : P.η n ≤ 1 / (2 * P.ℓ)) :
    ∫ ω, ‖P.w (n + 1) ω - P.wStar‖ ^ 2 ∂(ℙ : Measure Ω) ≤
      (1 - (3 / 2) * P.μ * P.η n) * ∫ ω, ‖P.w n ω - P.wStar‖ ^ 2 ∂(ℙ : Measure Ω) +
        (P.η n) ^ 2 * perRoundNoise P.G P.σ P.weight P.δ P.q n := by
  have hdecomp := expected_sq_dist_decomp P n
  have hout := outage_error_bound P n
  have hcomp := compression_error_bound P n
  have hsgd := sgd_error_bound P hη
  have hsum : (P.η n) ^ 2 * ∑ m : Fin M, (P.weight m) ^ 2 * (1 / P.q n m - 1) * (1 + P.δ n m) *
        ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ +
      (P.η n) ^ 2 * ∑ m : Fin M, (P.weight m) ^ 2 * P.δ n m * ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ ≤
      (P.η n) ^ 2 * (P.G * ∑ m : Fin M, (P.weight m) ^ 2 * ((1 + P.δ n m) / P.q n m - 1)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have hq : P.q n m ≠ 0 := (P.q_pos n m).ne'
    have hid : (P.weight m) ^ 2 * (1 / P.q n m - 1) * (1 + P.δ n m) * ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ +
        (P.weight m) ^ 2 * P.δ n m * ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ =
        (P.weight m) ^ 2 * ((1 + P.δ n m) / P.q n m - 1) * ∫ ω, ‖P.g n m ω‖ ^ 2 ∂ℙ := by
      field_simp [hq]; ring
    have hle1 : (1 : ℝ) ≤ (1 + P.δ n m) / P.q n m :=
      (one_le_div (P.q_pos n m)).mpr (by linarith [P.q_le_one n m, P.δ_nonneg n m])
    have hm := mul_le_mul_of_nonneg_left (P.grad_second_moment_le n m)
      (mul_nonneg (sq_nonneg (P.weight m)) (sub_nonneg.mpr hle1))
    linarith
  rw [perRoundNoise_def]; linarith

end ProcessLemmas

end Papers.arxiv_2305_03969

end
