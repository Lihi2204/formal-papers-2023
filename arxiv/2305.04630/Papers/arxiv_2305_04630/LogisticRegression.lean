module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halil Yigit Oksuz, Fabio Molinari, Henning
   Sprekeler, Jörg Raisch, "Federated Learning in Wireless Networks via Over-the-Air
   Computations", arXiv:2305.04630 (v1), https://arxiv.org/abs/2305.04630v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04630.Convergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Federated Logistic Regression Application and Non-Vacuity Instantiation

Formalization of the regularized binary logistic regression model from Section IV of
Halil Yigit Oksuz, Fabio Molinari, Henning Sprekeler, and Jörg Raisch,
*Federated Learning in Wireless Networks via Over-the-Air Computations* (`arXiv:2305.04630v1`),
together with verification that the regularized cross-entropy local costs and Euclidean ball
constraint set satisfy all hypotheses of the main convergence theorem.

## Main declarations

- `Papers.arxiv_2305_04630.sigmoid`: Logistic sigmoid function `S(x) = (1 + e^{-x})^{-1}`,
  with positivity, range `(0, 1)`, derivative `S'(x) = S(x)(1 - S(x))`, and `(1/4)`-Lipschitz
  continuity.
- `Papers.arxiv_2305_04630.binaryLogisticSampleLoss`,
  `Papers.arxiv_2305_04630.logisticCrossEntropyLoss`,
  `Papers.arxiv_2305_04630.globalLogisticCrossEntropyLoss`: Local and global regularized binary
  cross-entropy objective functions ( and ).
- `Papers.arxiv_2305_04630.contDiff_logisticCrossEntropyLoss`,
  `Papers.arxiv_2305_04630.gradient_logisticCrossEntropyLoss`,
  `Papers.arxiv_2305_04630.strongConvexOn_logisticCrossEntropyLoss`,
  `Papers.arxiv_2305_04630.lipschitz_gradient_logisticCrossEntropyLoss`: Proof that
  `logisticCrossEntropyLoss` is `C^1`, `(2 λ)`-strongly convex, and has Lipschitz-continuous
  gradient.
- `Papers.arxiv_2305_04630.fedCota_logistic_regression_converges`,
  `Papers.arxiv_2305_04630.fedCota_canonical_nonvacuity_witness`,
  `Papers.arxiv_2305_04630.fedCota_section4_simulation_converges`: Concrete instantiation of
  Theorem 1 on the regularized logistic regression problem over a
  closed Euclidean ball `Metric.closedBall 0 R`, including the exact Section IV simulation
  parameters (`N = 10`, `|D_i| = 100`, `m = 3`, `R = 15`, `λ = 0.0001`, `η(k) = 1 / √(k + 1)`).

## Source correspondence

- : `sigmoid`, `binaryLogisticSampleLoss`, `logisticCrossEntropyLoss`,
  `contDiff_logisticCrossEntropyLoss`, `gradient_logisticCrossEntropyLoss`,
  `strongConvexOn_logisticCrossEntropyLoss`, `lipschitz_gradient_logisticCrossEntropyLoss`.
- : `globalLogisticCrossEntropyLoss`.
- : `fedCota_logistic_regression_converges`,
  `fedCota_canonical_nonvacuity_witness`, `fedCota_section4_simulation_converges`.

## Formalization Notes

- In  (`main.tex:580`), the constraint set is written with a slight notational
  abuse as `Θ = {θ ∈ ℝ^3 | ‖θ(k)‖ ≤ 15, ∀ k ≥ 0}` rather than `{θ ∈ ℝ^3 | ‖θ‖ ≤ 15}`; the
  formalization uses the exact Euclidean closed ball `Metric.closedBall 0 R`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2305_04630

section SigmoidAndLogisticLoss

/-- Logistic sigmoid function `S(x) = 1 / (1 + exp (-x))` from Section IV. -/
noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Definitional unfolding of `sigmoid`. -/
theorem sigmoid_def (x : ℝ) :
    sigmoid x = (1 + Real.exp (-x))⁻¹ :=
  rfl

/-- Strict positivity `0 < S(x)` for all `x : ℝ`. -/
theorem sigmoid_pos (x : ℝ) :
    0 < sigmoid x := by
  rw [sigmoid_def]
  positivity

/-- Strict upper bound `S(x) < 1` for all `x : ℝ`. -/
theorem sigmoid_lt_one (x : ℝ) :
    sigmoid x < 1 := by
  rw [sigmoid_def, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-x)]

/-- Complement identity `1 - S(x) = exp (-x) / (1 + exp (-x))` (hence `0 < 1 - S(x)`). -/
theorem one_sub_sigmoid (x : ℝ) :
    1 - sigmoid x = Real.exp (-x) * (1 + Real.exp (-x))⁻¹ := by
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  rw [sigmoid_def]
  field_simp [hden]
  ring

/-- Derivative of the sigmoid function: `S'(x) = S(x) * (1 - S(x))`. -/
theorem hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
  have hinv := hexp.inv hden
  have heq : -(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2 = sigmoid x * (1 - sigmoid x) := by
    rw [one_sub_sigmoid, sigmoid_def]
    field_simp [hden]
  rwa [heq] at hinv

/-- Smoothness (`ContDiff ℝ ⊤`) of `sigmoid`. -/
theorem contDiff_sigmoid :
    ContDiff ℝ ⊤ sigmoid := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹)
  refine ContDiff.inv (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)) fun x ↦ ?_
  positivity

/-- Global `(1/4)`-Lipschitz continuity of the sigmoid function. -/
theorem norm_sigmoid_sub_le (x y : ℝ) :
    ‖sigmoid x - sigmoid y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := sigmoid) (f' := fun t ↦ sigmoid t * (1 - sigmoid t)) (C := 1 / 4)
    (fun t _ ↦ (hasDerivAt_sigmoid t).hasDerivWithinAt) (fun t _ ↦ ?_) convex_univ trivial trivial
  have hs0 : 0 ≤ sigmoid t := (sigmoid_pos t).le
  have hs1 : 0 ≤ 1 - sigmoid t := sub_nonneg.mpr (sigmoid_lt_one t).le
  rw [Real.norm_of_nonneg (mul_nonneg hs0 hs1)]
  nlinarith [sq_nonneg (sigmoid t - 1 / 2)]

/-- Single-sample binary cross-entropy loss
`-(z * log(S(⟪θ, u⟫)) + (1 - z) * log(1 - S(⟪θ, u⟫)))` from . -/
noncomputable def binaryLogisticSampleLoss {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(z * Real.log (sigmoid (inner ℝ θ u)) +
    (1 - z) * Real.log (1 - sigmoid (inner ℝ θ u)))

/-- Definitional unfolding of `binaryLogisticSampleLoss`. -/
theorem binaryLogisticSampleLoss_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    binaryLogisticSampleLoss u z θ =
      -(z * Real.log (sigmoid (inner ℝ θ u)) +
        (1 - z) * Real.log (1 - sigmoid (inner ℝ θ u))) :=
  rfl

/-- Algebraic simplification of `binaryLogisticSampleLoss` to the smooth log-sum-exp form
`log (1 + exp (-⟪θ, u⟫)) + (1 - z) * ⟪θ, u⟫`. -/
theorem binaryLogisticSampleLoss_eq_log_one_add_exp {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    binaryLogisticSampleLoss u z θ =
      Real.log (1 + Real.exp (-inner ℝ θ u)) + (1 - z) * inner ℝ θ u := by
  set s : ℝ := inner ℝ θ u
  have hden : 0 < 1 + Real.exp (-s) := by positivity
  have hlog1 : Real.log (sigmoid s) = -Real.log (1 + Real.exp (-s)) := by
    rw [sigmoid_def, Real.log_inv]
  have hlog2 : Real.log (1 - sigmoid s) = -s - Real.log (1 + Real.exp (-s)) := by
    rw [one_sub_sigmoid, Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero hden.ne'),
      Real.log_exp, Real.log_inv]
    ring
  rw [binaryLogisticSampleLoss_def]
  change -(z * Real.log (sigmoid s) + (1 - z) * Real.log (1 - sigmoid s)) =
    Real.log (1 + Real.exp (-s)) + (1 - z) * s
  rw [hlog1, hlog2]
  ring

private lemma hasDerivAt_log_one_add_exp (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) (sigmoid s - 1) s := by
  have hden : 1 + Real.exp (-s) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_add 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)))
      ((1 + Real.exp (-s))⁻¹ * -Real.exp (-s)) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hden).comp s hexp
  have heq : (1 + Real.exp (-s))⁻¹ * -Real.exp (-s) = sigmoid s - 1 := by
    rw [sigmoid_def]
    field_simp [hden]
    ring
  rwa [heq] at hlog

private lemma contDiff_log_one_add_exp :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) :=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log fun x ↦
    (by positivity : 0 < 1 + Real.exp (-x)).ne'

private lemma convexOn_log_one_add_exp :
    ConvexOn ℝ univ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) := by
  have hsc : StrongConvexOn univ (0 : ℝ) (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) := by
    refine strongConvexOn_of_deriv2_ge convex_univ
      (fun x _ ↦ hasDerivAt_log_one_add_exp x)
      (fun x _ ↦ (hasDerivAt_sigmoid x).sub_const 1) fun x _ ↦ ?_
    exact mul_nonneg (sigmoid_pos x).le (sub_nonneg.mpr (sigmoid_lt_one x).le)
  exact strongConvexOn_zero.mp hsc

private lemma hasGradientAt_eq_gradient {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {f' θ : EuclideanSpace ℝ (Fin m)} (h : HasGradientAt (𝕜 := ℝ) f f' θ) :
    gradient f θ = f' := by
  rw [gradient, h.hasFDerivAt.fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma hasGradientAt_add {m : ℕ} {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    {f' g' θ : EuclideanSpace ℝ (Fin m)}
    (hf : HasGradientAt (𝕜 := ℝ) f f' θ) (hg : HasGradientAt (𝕜 := ℝ) g g' θ) :
    HasGradientAt (𝕜 := ℝ) (fun x ↦ f x + g x) (f' + g') θ := by
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ), map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_const_mul {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {f' θ : EuclideanSpace ℝ (Fin m)} (c : ℝ) (hf : HasGradientAt (𝕜 := ℝ) f f' θ) :
    HasGradientAt (𝕜 := ℝ) (fun x ↦ c * f x) (c • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ), map_smul]
  exact hf.hasFDerivAt.const_smul c

private lemma hasDerivAt_comp_hasGradientAt {m : ℕ} {g : ℝ → ℝ} {g' : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {f' θ : EuclideanSpace ℝ (Fin m)}
    (hg : HasDerivAt g g' (f θ)) (hf : HasGradientAt (𝕜 := ℝ) f f' θ) :
    HasGradientAt (𝕜 := ℝ) (fun x ↦ g (f x)) (g' • f') θ := by
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ), map_smul]
  exact hg.comp_hasFDerivAt θ hf.hasFDerivAt

private lemma hasGradientAt_inner_right {m : ℕ} (u θ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin m) ↦ inner ℝ x u) u θ := by
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)]
  have hcomm : (fun x : EuclideanSpace ℝ (Fin m) ↦ inner ℝ x u) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u) := by
    funext x
    exact real_inner_comm u x
  rw [hcomm]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).hasFDerivAt

/-- Continuous differentiability of `binaryLogisticSampleLoss u z`. -/
theorem contDiff_binaryLogisticSampleLoss {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    ContDiff ℝ 1 (binaryLogisticSampleLoss u z) := by
  have heq : binaryLogisticSampleLoss u z =
      fun θ ↦ Real.log (1 + Real.exp (-inner ℝ θ u)) + (1 - z) * inner ℝ θ u := by
    funext θ
    exact binaryLogisticSampleLoss_eq_log_one_add_exp u z θ
  rw [heq]
  have hcomm : (fun θ : EuclideanSpace ℝ (Fin m) ↦ inner ℝ θ u) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u) := by
    funext θ
    exact real_inner_comm u θ
  have hlin : ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin m) ↦ inner ℝ θ u) := by
    rw [hcomm]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) u).contDiff.of_le le_top
  exact (contDiff_log_one_add_exp.of_le le_top |>.comp hlin).add (contDiff_const.mul hlin)

/-- Gradient of `binaryLogisticSampleLoss u z` at `θ`:
`∇_θ l(u, z; θ) = (S(⟪θ, u⟫) - z) • u`. -/
theorem gradient_binaryLogisticSampleLoss {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    gradient (binaryLogisticSampleLoss u z) θ = (sigmoid (inner ℝ θ u) - z) • u := by
  have hlin := hasGradientAt_inner_right u θ
  have h1 := hasDerivAt_comp_hasGradientAt (f := fun x ↦ inner ℝ x u)
    (hasDerivAt_log_one_add_exp (inner ℝ θ u)) hlin
  have h2 := hasGradientAt_const_mul (1 - z) hlin
  have hsum := hasGradientAt_add h1 h2
  have heq : binaryLogisticSampleLoss u z =
      fun x ↦ Real.log (1 + Real.exp (-inner ℝ x u)) + (1 - z) * inner ℝ x u := by
    funext x
    exact binaryLogisticSampleLoss_eq_log_one_add_exp u z x
  have hvec : (sigmoid (inner ℝ θ u) - 1) • u + (1 - z) • u =
      (sigmoid (inner ℝ θ u) - z) • u := by
    rw [← add_smul]
    congr 1
    ring
  rw [← heq, hvec] at hsum
  exact hasGradientAt_eq_gradient hsum

/-- Convexity of `binaryLogisticSampleLoss u z` on `univ`. -/
theorem convexOn_binaryLogisticSampleLoss {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (z : ℝ) :
    ConvexOn ℝ univ (binaryLogisticSampleLoss u z) := by
  have heq : binaryLogisticSampleLoss u z =
      fun θ ↦ Real.log (1 + Real.exp (-inner ℝ θ u)) + (1 - z) * inner ℝ θ u := by
    funext θ
    exact binaryLogisticSampleLoss_eq_log_one_add_exp u z θ
  rw [heq]
  have h1 : ConvexOn ℝ univ (fun θ : EuclideanSpace ℝ (Fin m) ↦
      Real.log (1 + Real.exp (-inner ℝ θ u))) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hinner : inner ℝ (a • x + b • y) u = a * inner ℝ x u + b * inner ℝ y u := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
        starRingEnd_apply, star_trivial]
    rw [hinner]
    exact convexOn_log_one_add_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have h2 : ConvexOn ℝ univ (fun θ : EuclideanSpace ℝ (Fin m) ↦ (1 - z) * inner ℝ θ u) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    dsimp only
    have hinner : inner ℝ (a • x + b • y) u = a * inner ℝ x u + b * inner ℝ y u := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
        starRingEnd_apply, star_trivial]
    rw [hinner]
    exact le_of_eq (by ring)
  exact h1.add h2

/-- Local regularized logistic regression cost function:
`f_i(θ, D_i) = λ ‖θ‖^2 - (1 / |D_i|) ∑_{n} (z_i^n log S(θ^T u_i^n)
  + (1 - z_i^n) log (1 - S(θ^T u_i^n)))`. -/
noncomputable def logisticCrossEntropyLoss {m nSamples : ℕ} (reg : ℝ)
    (D : Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  reg * ‖θ‖ ^ 2 +
    empiricalLocalCost D (fun d x ↦ binaryLogisticSampleLoss d.1 d.2 x) θ

/-- Definitional unfolding of `logisticCrossEntropyLoss`. -/
theorem logisticCrossEntropyLoss_def {m nSamples : ℕ} (reg : ℝ)
    (D : Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    logisticCrossEntropyLoss reg D θ =
      reg * ‖θ‖ ^ 2 +
        empiricalLocalCost D (fun d x ↦ binaryLogisticSampleLoss d.1 d.2 x) θ :=
  rfl

/-- Global regularized logistic regression cost function. -/
noncomputable def globalLogisticCrossEntropyLoss {m N nSamples : ℕ} (reg : ℝ)
    (D : Fin N → Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  globalCost (fun i ↦ logisticCrossEntropyLoss reg (D i)) θ

/-- Definitional unfolding of `globalLogisticCrossEntropyLoss`. -/
theorem globalLogisticCrossEntropyLoss_def {m N nSamples : ℕ} (reg : ℝ)
    (D : Fin N → Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ) :
    globalLogisticCrossEntropyLoss reg D =
      globalCost (fun i ↦ logisticCrossEntropyLoss reg (D i)) :=
  rfl

private lemma inner_self_eq_sum_proj {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x x =
      ∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i x * EuclideanSpace.proj (𝕜 := ℝ) i x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  rfl

private lemma hasGradientAt_norm_sq {m : ℕ} (θ : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2) ((2 : ℝ) • θ) θ := by
  have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i x * EuclideanSpace.proj (𝕜 := ℝ) i x := by
    funext x
    rw [← real_inner_self_eq_norm_sq, inner_self_eq_sum_proj]
  rw [heq, hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)]
  have hterm : ∀ i : Fin m,
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin m) ↦
          EuclideanSpace.proj (𝕜 := ℝ) i x * EuclideanSpace.proj (𝕜 := ℝ) i x)
        (θ i • (EuclideanSpace.proj (𝕜 := ℝ) i) +
          θ i • (EuclideanSpace.proj (𝕜 := ℝ) i)) θ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  convert hsum using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum, add_apply, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, PiLp.smul_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v i * (2 * θ i) = θ i * v i + θ i * v i
  ring

/-- Continuous differentiability of `logisticCrossEntropyLoss reg D`. -/
theorem contDiff_logisticCrossEntropyLoss {m nSamples : ℕ} (reg : ℝ)
    (D : Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ) :
    ContDiff ℝ 1 (logisticCrossEntropyLoss reg D) := by
  have heq : logisticCrossEntropyLoss reg D =
      fun θ ↦ reg *
          (∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) i θ * EuclideanSpace.proj (𝕜 := ℝ) i θ) +
        (1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, binaryLogisticSampleLoss (D n).1 (D n).2 θ := by
    funext θ
    rw [logisticCrossEntropyLoss_def, empiricalLocalCost_def, ← real_inner_self_eq_norm_sq,
      inner_self_eq_sum_proj]
  rw [heq]
  have hsum_proj :
      ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin m) ↦
        ∑ i ∈ (Finset.univ : Finset (Fin m)),
          EuclideanSpace.proj (𝕜 := ℝ) i θ * EuclideanSpace.proj (𝕜 := ℝ) i θ) := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert i s _ ih =>
        simp only [Finset.sum_insert ‹i ∉ s›]
        have hi : ContDiff ℝ 1
            (fun θ : EuclideanSpace ℝ (Fin m) ↦ EuclideanSpace.proj (𝕜 := ℝ) i θ) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le le_top
        exact (hi.mul hi).add ih
  refine (contDiff_const.mul hsum_proj).add (contDiff_const.mul ?_)
  induction (Finset.univ : Finset (Fin nSamples)) using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s _ ih =>
      simp only [Finset.sum_insert ‹a ∉ s›]
      exact (contDiff_binaryLogisticSampleLoss (D a).1 (D a).2).add ih

/-- Explicit gradient of `logisticCrossEntropyLoss reg D` at `θ`:
`∇ f_i(θ) = (2 λ) • θ + (1 / |D_i|) • ∑_{n} (S(⟪θ, u_i^n⟫) - z_i^n) • u_i^n`. -/
theorem gradient_logisticCrossEntropyLoss {m nSamples : ℕ} (reg : ℝ)
    (D : Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    gradient (logisticCrossEntropyLoss reg D) θ =
      (2 * reg) • θ +
        (1 / (nSamples : ℝ)) •
          ∑ n : Fin nSamples, (sigmoid (inner ℝ θ (D n).1) - (D n).2) • (D n).1 := by
  have hquad_grad :
      HasGradientAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin m) ↦ reg * ‖x‖ ^ 2)
        ((2 * reg) • θ) θ := by
    convert hasGradientAt_const_mul reg (hasGradientAt_norm_sq θ) using 1
    rw [smul_smul, mul_comm]
  have hemp_grad :
      HasGradientAt (𝕜 := ℝ) (empiricalLocalCost D (fun d x ↦ binaryLogisticSampleLoss d.1 d.2 x))
        ((1 / (nSamples : ℝ)) •
          ∑ n : Fin nSamples, (sigmoid (inner ℝ θ (D n).1) - (D n).2) • (D n).1) θ := by
    have hsum :
        HasGradientAt (𝕜 := ℝ)
          (fun x : EuclideanSpace ℝ (Fin m) ↦
            ∑ n ∈ (Finset.univ : Finset (Fin nSamples)),
              binaryLogisticSampleLoss (D n).1 (D n).2 x)
          (∑ n ∈ (Finset.univ : Finset (Fin nSamples)),
            (sigmoid (inner ℝ θ (D n).1) - (D n).2) • (D n).1) θ := by
      induction (Finset.univ : Finset (Fin nSamples)) using Finset.induction_on with
      | empty =>
          simpa using (hasGradientAt_const (𝕜 := ℝ) θ (0 : ℝ))
      | @insert a s _ ih =>
          simp only [Finset.sum_insert ‹a ∉ s›]
          have ha : HasGradientAt (𝕜 := ℝ) (binaryLogisticSampleLoss (D a).1 (D a).2)
              ((sigmoid (inner ℝ θ (D a).1) - (D a).2) • (D a).1) θ := by
            rw [← gradient_binaryLogisticSampleLoss (D a).1 (D a).2 θ]
            exact ((contDiff_binaryLogisticSampleLoss (D a).1 (D a).2).differentiable
              one_ne_zero θ).hasGradientAt
          exact hasGradientAt_add ha ih
    exact hasGradientAt_const_mul (1 / (nSamples : ℝ)) hsum
  exact hasGradientAt_eq_gradient (hasGradientAt_add hquad_grad hemp_grad)

/-- Strong convexity of `logisticCrossEntropyLoss reg D` with parameter `2 * reg` on `univ`
(strictly strongly convex for `0 < reg`). -/
theorem strongConvexOn_logisticCrossEntropyLoss {m nSamples : ℕ} (reg : ℝ)
    (D : Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ) :
    StrongConvexOn univ (2 * reg) (logisticCrossEntropyLoss reg D) := by
  rw [strongConvexOn_iff_convex]
  have heq :
      (fun θ : EuclideanSpace ℝ (Fin m) ↦
        logisticCrossEntropyLoss reg D θ - (2 * reg) / 2 * ‖θ‖ ^ 2) =
      fun θ ↦ (1 / (nSamples : ℝ)) *
        ∑ n : Fin nSamples, binaryLogisticSampleLoss (D n).1 (D n).2 θ := by
    funext θ
    rw [logisticCrossEntropyLoss_def, empiricalLocalCost_def]
    ring
  rw [heq]
  have hsum_conv :
      ConvexOn ℝ univ (fun θ : EuclideanSpace ℝ (Fin m) ↦
        ∑ n ∈ (Finset.univ : Finset (Fin nSamples)),
          binaryLogisticSampleLoss (D n).1 (D n).2 θ) := by
    induction (Finset.univ : Finset (Fin nSamples)) using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | @insert a s _ ih =>
        simp only [Finset.sum_insert ‹a ∉ s›]
        exact (convexOn_binaryLogisticSampleLoss (D a).1 (D a).2).add ih
  exact hsum_conv.smul (by positivity)

/-- Lipschitz continuity of `gradient (logisticCrossEntropyLoss reg D)` on `univ` with explicit
constant `L_i = 2 * |reg| + (1 / |D_i|) ∑_{n} (1 / 4) ‖u_i^n‖^2`. -/
theorem lipschitz_gradient_logisticCrossEntropyLoss {m nSamples : ℕ} (reg : ℝ)
    (D : Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin m)) :
    ‖gradient (logisticCrossEntropyLoss reg D) θ₁ -
        gradient (logisticCrossEntropyLoss reg D) θ₂‖ ≤
      (2 * |reg| + (1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, (1 / 4 : ℝ) * ‖(D n).1‖ ^ 2) *
        ‖θ₁ - θ₂‖ := by
  rw [gradient_logisticCrossEntropyLoss reg D θ₁, gradient_logisticCrossEntropyLoss reg D θ₂]
  have hsplit :
      ((2 * reg) • θ₁ + (1 / (nSamples : ℝ)) •
        ∑ n : Fin nSamples, (sigmoid (inner ℝ θ₁ (D n).1) - (D n).2) • (D n).1) -
      ((2 * reg) • θ₂ + (1 / (nSamples : ℝ)) •
        ∑ n : Fin nSamples, (sigmoid (inner ℝ θ₂ (D n).1) - (D n).2) • (D n).1) =
      (2 * reg) • (θ₁ - θ₂) + (1 / (nSamples : ℝ)) •
        ∑ n : Fin nSamples,
          (sigmoid (inner ℝ θ₁ (D n).1) - sigmoid (inner ℝ θ₂ (D n).1)) • (D n).1 := by
    rw [← sub_add_sub_comm, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    simp only [← sub_smul, sub_sub_sub_cancel_right]
  rw [hsplit]
  have h1 : ‖(2 * reg) • (θ₁ - θ₂)‖ = (2 * |reg|) * ‖θ₁ - θ₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  have h2 :
      ‖(1 / (nSamples : ℝ)) • ∑ n : Fin nSamples,
        (sigmoid (inner ℝ θ₁ (D n).1) - sigmoid (inner ℝ θ₂ (D n).1)) • (D n).1‖ ≤
      ((1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, (1 / 4 : ℝ) * ‖(D n).1‖ ^ 2) *
        ‖θ₁ - θ₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 / (nSamples : ℝ)) *
          ‖∑ n : Fin nSamples,
            (sigmoid (inner ℝ θ₁ (D n).1) - sigmoid (inner ℝ θ₂ (D n).1)) • (D n).1‖
        ≤ (1 / (nSamples : ℝ)) *
            ∑ n : Fin nSamples,
              ‖(sigmoid (inner ℝ θ₁ (D n).1) - sigmoid (inner ℝ θ₂ (D n).1)) • (D n).1‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (1 / (nSamples : ℝ)) *
            ∑ n : Fin nSamples, ((1 / 4 : ℝ) * ‖(D n).1‖ ^ 2) * ‖θ₁ - θ₂‖ := by
          gcongr with n _
          rw [norm_smul]
          have hsig := norm_sigmoid_sub_le (inner ℝ θ₁ (D n).1) (inner ℝ θ₂ (D n).1)
          have hinner : ‖inner ℝ θ₁ (D n).1 - inner ℝ θ₂ (D n).1‖ ≤ ‖θ₁ - θ₂‖ * ‖(D n).1‖ := by
            rw [← inner_sub_left, Real.norm_eq_abs]
            exact abs_real_inner_le_norm _ _
          calc ‖sigmoid (inner ℝ θ₁ (D n).1) - sigmoid (inner ℝ θ₂ (D n).1)‖ * ‖(D n).1‖
              ≤ ((1 / 4 : ℝ) * (‖θ₁ - θ₂‖ * ‖(D n).1‖)) * ‖(D n).1‖ := by
                gcongr
                exact hsig.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
            _ = ((1 / 4 : ℝ) * ‖(D n).1‖ ^ 2) * ‖θ₁ - θ₂‖ := by ring
      _ = ((1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, (1 / 4 : ℝ) * ‖(D n).1‖ ^ 2) *
            ‖θ₁ - θ₂‖ := by
          rw [← Finset.sum_mul, mul_assoc]
  calc ‖(2 * reg) • (θ₁ - θ₂) + (1 / (nSamples : ℝ)) • ∑ n : Fin nSamples,
        (sigmoid (inner ℝ θ₁ (D n).1) - sigmoid (inner ℝ θ₂ (D n).1)) • (D n).1‖
      ≤ ‖(2 * reg) • (θ₁ - θ₂)‖ +
          ‖(1 / (nSamples : ℝ)) • ∑ n : Fin nSamples,
            (sigmoid (inner ℝ θ₁ (D n).1) - sigmoid (inner ℝ θ₂ (D n).1)) • (D n).1‖ :=
        norm_add_le _ _
    _ ≤ (2 * |reg| + (1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, (1 / 4 : ℝ) * ‖(D n).1‖ ^ 2) *
          ‖θ₁ - θ₂‖ := by linarith

/-- Mean-square convergence of FedCOTA on the regularized binary logistic regression problem
over any closed Euclidean
ball `Metric.closedBall 0 R` (`R > 0`, e.g. `m = 3, R = 15`). -/
theorem fedCota_logistic_regression_converges {m N nSamples : ℕ} [NeZero N]
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    {R reg : ℝ} (hR : 0 < R) (hreg : 0 < reg)
    (D : Fin N → Fin nSamples → EuclideanSpace ℝ (Fin m) × ℝ)
    {η_c : ℝ} (hη_pos : 0 < η_c)
    (hη_le : η_c ≤ 1 / ((1 / (N : ℝ)) * ∑ i : Fin N,
      (2 * reg + (1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2)))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℕ → Fin N → Ω → ℝ}
    (hpos : ∀ t : ℕ, ∀ i : Fin N, ∀ ω : Ω, 0 < α t i ω)
    (hindep : iIndepFun (fun p : ℕ × Fin N ↦ α p.1 p.2) P)
    (hident : ∀ t : ℕ, ∀ i j : Fin N, IdentDistrib (α t i) (α t j) P P)
    (hmeas : ∀ t : ℕ, ∀ i : Fin N, Measurable (α t i))
    {θ_0 : EuclideanSpace ℝ (Fin m)}
    (hθ₀ : θ_0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :
    ∃ θ_star ∈ optimalSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
        (fun i ↦ logisticCrossEntropyLoss reg (D i)),
      Tendsto (fun k : ℕ ↦
        ∫ ω, ‖fedCotaIterate (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
          ⟨0, Metric.mem_closedBall_self hR.le⟩
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).isComplete
          (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
          (fun i ↦ logisticCrossEntropyLoss reg (D i)) η_c α θ_0 k ω - θ_star‖ ^ 2 ∂P)
        atTop (nhds 0) := by
  let L : Fin N → ℝ := fun i ↦
    2 * reg + (1 / (nSamples : ℝ)) * ∑ n : Fin nSamples, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2
  have hL_pos : ∀ i : Fin N, 0 < L i := by
    intro i
    have hsum_nonneg : 0 ≤ ∑ n : Fin nSamples, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2 :=
      Finset.sum_nonneg fun n _ ↦ by positivity
    dsimp only [L]
    positivity
  have hlip : ∀ i : Fin N,
      ∀ θ₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      ∀ θ₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
        ‖gradient (logisticCrossEntropyLoss reg (D i)) θ₁ -
          gradient (logisticCrossEntropyLoss reg (D i)) θ₂‖ ≤ L i * ‖θ₁ - θ₂‖ := by
    intro i θ₁ _ θ₂ _
    have h := lipschitz_gradient_logisticCrossEntropyLoss reg (D i) θ₁ θ₂
    rwa [abs_of_pos hreg] at h
  exact tendsto_integral_norm_fedCotaIterate_sub_sq_zero
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
    ⟨0, Metric.mem_closedBall_self hR.le⟩
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) R)
    (fun i ↦ contDiff_logisticCrossEntropyLoss reg (D i))
    (fun _ ↦ by positivity)
    (fun i ↦ strongConvexOn_iff_convex.mpr
      ((strongConvexOn_iff_convex.mp (strongConvexOn_logisticCrossEntropyLoss reg (D i))).subset
        (subset_univ _) (convex_closedBall _ _)))
    hL_pos hlip hη_pos hη_le hpos hindep hident hmeas hθ₀

/-- Intended-domain joint non-vacuity witness for Theorem 1:
verifies on `ℝ^{m+1}` (including `m + 1 = 3` as in ), `N = 2` agents, `R = 15`,
`reg = 1 / 10000`, and a nontrivial positive channel process over the Dirac probability measure on
`Unit` that all hypotheses of `tendsto_integral_norm_fedCotaIterate_sub_sq_zero` are jointly
satisfied and the iterates converge in mean square to a constrained minimizer. -/
theorem fedCota_canonical_nonvacuity_witness {m : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin (m + 1)))]
    [BorelSpace (EuclideanSpace ℝ (Fin (m + 1)))] :
    let Θ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 15
    let D : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin (m + 1)) × ℝ := fun i _ ↦
      (EuclideanSpace.single 0 (if i = 0 then (1 : ℝ) else -1), if i = 0 then 1 else 0)
    let f : Fin 2 → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun i ↦
      logisticCrossEntropyLoss (1 / 10000) (D i)
    let α : ℕ → Fin 2 → Unit → ℝ := fun _ _ _ ↦ 1
    ∃ θ_star ∈ optimalSet Θ f,
      Tendsto (fun k : ℕ ↦
        ∫ ω, ‖fedCotaIterate Θ ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 15).isComplete
          (convex_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 15)
          f (1 / 2) α 0 k ω - θ_star‖ ^ 2 ∂(Measure.dirac ()))
        atTop (nhds 0) := by
  intro Θ D f α
  have hη_le : (1 / 2 : ℝ) ≤ 1 / ((1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2,
      (2 * (1 / 10000 : ℝ) + (1 / ((1 : ℕ) : ℝ)) *
        ∑ n : Fin 1, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2)) := by
    have hnorm0 : ‖(D 0 0).1‖ ^ 2 = 1 := by
      simp [D, PiLp.norm_single]
    have hnorm1 : ‖(D 1 0).1‖ ^ 2 = 1 := by
      simp [D, PiLp.norm_single]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hnorm0, hnorm1, Nat.cast_ofNat, Nat.cast_one]
    norm_num
  have hindep : iIndepFun (fun p : ℕ × Fin 2 ↦ α p.1 p.2) (Measure.dirac ()) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h1 : ∀ p ∈ S, (1 : ℝ) ∈ sets p
    · have hpre : (⋂ p ∈ S, α p.1 p.2 ⁻¹' sets p) = univ := by
        ext u
        simp only [mem_iInter, mem_preimage, α, mem_univ, iff_true]
        exact fun p hp ↦ h1 p hp
      have hprod : ∏ p ∈ S, (Measure.dirac ()) (α p.1 p.2 ⁻¹' sets p) = 1 := by
        refine Finset.prod_eq_one fun p hp ↦ ?_
        have hp_eq : α p.1 p.2 ⁻¹' sets p = univ := by
          ext u
          simp only [mem_preimage, α, mem_univ, iff_true]
          exact h1 p hp
        simp [hp_eq]
      rw [hpre, hprod]
      simp
    · push Not at h1
      obtain ⟨p₀, hp₀, hnot⟩ := h1
      have hpre : (⋂ p ∈ S, α p.1 p.2 ⁻¹' sets p) = ∅ := by
        ext u
        simp only [mem_iInter, mem_preimage, α, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨p₀, hp₀, hnot⟩
      have hprod : ∏ p ∈ S, (Measure.dirac ()) (α p.1 p.2 ⁻¹' sets p) = 0 := by
        refine Finset.prod_eq_zero hp₀ ?_
        have hp_eq : α p₀.1 p₀.2 ⁻¹' sets p₀ = ∅ := by
          ext u
          simp only [mem_preimage, α, mem_empty_iff_false, iff_false]
          exact hnot
        simp [hp_eq]
      rw [hpre, hprod]
      simp
  exact fedCota_logistic_regression_converges (by norm_num) (by norm_num) D (by norm_num) hη_le
    (fun _ _ _ ↦ zero_lt_one) hindep (fun _ _ _ ↦ IdentDistrib.refl measurable_const.aemeasurable)
    (fun _ _ ↦ measurable_const) (Metric.mem_closedBall_self (by norm_num))

/-- Exact Section IV numerical simulation convergence theorem: instantiates
`fedCota_logistic_regression_converges` with `N = 10` agents, `nSamples = 100` samples per agent,
`m = 3` parameters, constraint set `Θ = Metric.closedBall 0 15`, regularization `reg = 1 / 10000`
(`λ = 0.0001`), and step-size constant `η_c = 1` (`η(k) = 1 / √(k + 1)`). -/
theorem fedCota_section4_simulation_converges
    (D : Fin 10 → Fin 100 → EuclideanSpace ℝ (Fin 3) × ℝ)
    (hL_le : (1 / (10 : ℝ)) * ∑ i : Fin 10,
      (2 * (1 / 10000 : ℝ) + (1 / (100 : ℝ)) *
        ∑ n : Fin 100, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2) ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℕ → Fin 10 → Ω → ℝ}
    (hpos : ∀ t : ℕ, ∀ i : Fin 10, ∀ ω : Ω, 0 < α t i ω)
    (hindep : iIndepFun (fun p : ℕ × Fin 10 ↦ α p.1 p.2) P)
    (hident : ∀ t : ℕ, ∀ i j : Fin 10, IdentDistrib (α t i) (α t j) P P)
    (hmeas : ∀ t : ℕ, ∀ i : Fin 10, Measurable (α t i))
    {θ_0 : EuclideanSpace ℝ (Fin 3)}
    (hθ₀ : θ_0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 15) :
    ∃ θ_star ∈ optimalSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 15)
        (fun i ↦ logisticCrossEntropyLoss (1 / 10000) (D i)),
      Tendsto (fun k : ℕ ↦
        ∫ ω, ‖fedCotaIterate (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 15)
          ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 15).isComplete
          (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 15)
          (fun i ↦ logisticCrossEntropyLoss (1 / 10000) (D i)) 1 α θ_0 k ω - θ_star‖ ^ 2 ∂P)
        atTop (nhds 0) := by
  have hL_pos : 0 < (1 / ((10 : ℕ) : ℝ)) * ∑ i : Fin 10,
      (2 * (1 / 10000 : ℝ) + (1 / ((100 : ℕ) : ℝ)) *
        ∑ n : Fin 100, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2) := by
    have hterm : ∀ i : Fin 10, 0 < 2 * (1 / 10000 : ℝ) +
        (1 / ((100 : ℕ) : ℝ)) * ∑ n : Fin 100, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2 := by
      intro i
      have hsum : 0 ≤ ∑ n : Fin 100, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2 :=
        Finset.sum_nonneg fun n _ ↦ by positivity
      positivity
    have hsum_i : 0 < ∑ i : Fin 10,
        (2 * (1 / 10000 : ℝ) + (1 / ((100 : ℕ) : ℝ)) *
          ∑ n : Fin 100, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2) :=
      Finset.sum_pos (fun i _ ↦ hterm i) Finset.univ_nonempty
    positivity
  have hη_le : (1 : ℝ) ≤ 1 / ((1 / ((10 : ℕ) : ℝ)) * ∑ i : Fin 10,
      (2 * (1 / 10000 : ℝ) + (1 / ((100 : ℕ) : ℝ)) *
        ∑ n : Fin 100, (1 / 4 : ℝ) * ‖(D i n).1‖ ^ 2)) := by
    rw [le_div_iff₀ hL_pos, one_mul]
    norm_num at hL_le ⊢
    exact hL_le
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
  exact fedCota_logistic_regression_converges (by norm_num) (by norm_num) D
    zero_lt_one hη_le hpos hindep hident hmeas hθ₀

/-- Counterexample witness for Remark `\ref{rem:L}` (`main.tex:347`) on a singleton constraint
set `Θ = {0}`: `f(θ) = (1/2) ‖θ‖^2` is `2`-strongly convex on `{0}` and has `1`-Lipschitz
gradient everywhere, yet `¬ (2 ≤ 1)`. Thus `μ ≤ L` requires `Θ` to contain at least two
distinct points (`strongConvex_le_lipschitz_gradient`). -/
theorem errata_remark_L_singleton_counterexample {m : ℕ} :
    let Θ : Set (EuclideanSpace ℝ (Fin m)) := {0}
    let f : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    Nonempty Θ ∧ IsCompact Θ ∧ Convex ℝ Θ ∧
      StrongConvexOn Θ 2 f ∧
      (∀ x y : EuclideanSpace ℝ (Fin m), ‖gradient f x - gradient f y‖ ≤ 1 * ‖x - y‖) ∧
      ¬ ((2 : ℝ) ≤ 1) := by
  intro Θ f
  refine ⟨⟨0, mem_singleton 0⟩, isCompact_singleton, convex_singleton 0, ?_, ?_, by norm_num⟩
  · refine ⟨convex_singleton 0, fun x hx y hy a b _ _ _ ↦ ?_⟩
    rw [mem_singleton_iff] at hx hy
    subst hx hy
    simp [f]
  · intro x y
    have hgrad : ∀ z : EuclideanSpace ℝ (Fin m), gradient f z = z := by
      intro z
      have h := hasGradientAt_const_mul (1 / 2 : ℝ) (hasGradientAt_norm_sq z)
      have hvec : ((1 / 2 : ℝ) • ((2 : ℝ) • z)) = z := by
        rw [smul_smul]
        norm_num
      rw [hvec] at h
      exact hasGradientAt_eq_gradient h
    rw [hgrad x, hgrad y, one_mul]

/-- Counterexample witness for the step-size bound in the Appendix (`main.tex:631, 667`):
for any `η_c > 0`, `η(3)^2 < η(2)^2`, so bounding `η(t)^2 ≤ η(k)^2` for `t ≤ k - 1` reverses
the strict monotonicity of `polyakStepSize`. -/
theorem errata_appendix_stepSize_monotonicity_counterexample {η_c : ℝ} (hη : 0 < η_c) :
    polyakStepSize η_c 3 ^ 2 < polyakStepSize η_c 2 ^ 2 := by
  have hlt : polyakStepSize η_c 3 < polyakStepSize η_c 2 :=
    polyakStepSize_strictAnti hη (by decide : 2 < 3)
  have hnonneg : 0 ≤ polyakStepSize η_c 3 := by
    rw [polyakStepSize_def]
    positivity
  exact sq_lt_sq.mpr (by
    rw [abs_of_nonneg hnonneg, abs_of_pos (hnonneg.trans_lt hlt)]
    exact hlt)

end SigmoidAndLogisticLoss

end Papers.arxiv_2305_04630
