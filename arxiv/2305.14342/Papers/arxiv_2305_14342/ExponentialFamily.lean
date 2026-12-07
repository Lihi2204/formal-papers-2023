module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Zhiyuan Li, David Hall, Percy
   Liang, Tengyu Ma, "Sophia: A Scalable Stochastic Second-order Optimizer for Language Model
   Pre-training", arXiv:2305.14342 (v4), https://arxiv.org/abs/2305.14342v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14342.Defs
public import Mathlib.Probability.Moments.Tilted

import Papers.arxiv_2305_14342.Estimators
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# GNB Descent Properties, Natural Exponential-Family Identities, and Evaluation Speedup

Formalizes the non-negativity and preconditioned descent-direction guarantees of the
Gauss–Newton–Bartlett (GNB) estimator, observation-independent Hessians, Bartlett's first and
second identities, and unconditional GNB unbiasedness for natural exponential families constructed
via `MeasureTheory.Measure.tilted` (both on arbitrary measurable spaces via
`ProbabilityTheory.cgf` and on multivariate natural parameter spaces `EuclideanSpace ℝ (Fin V)`),
together with the runtime-budget evaluation speedup criterion and checkpoint-freezing reduction
from `arXiv:2305.14342v4`, under standard Lean axioms.

## Main declarations

* `gnbEstSingle_nonneg`, `gnbEstBatch_nonneg`, `sophiaAlgStep_descent_inner_nonneg`,
  `sophiaAlgStep_descent_inner_pos`: GNB non-negativity and preconditioned descent direction.
* `oneParamExpNLL`, `deriv_oneParamExpNLL`, `iteratedDeriv_two_oneParamExpNLL`,
  `bartlett_first_identity_oneParamTilted`, `bartlett_second_identity_oneParamTilted`,
  `gnb_oneParamTilted_unbiased`: univariate exponential-family NLL, observation-independent second
  derivative, Bartlett identities, and GNB unbiasedness on arbitrary measurable spaces `(Ω, μ)`
  via `ProbabilityTheory.cgf` and `Measure.tilted`.
* `expFamilyNLL`, `gradient_expFamilyNLL`, `hessianMat_expFamilyNLL`, `expFamilyLogPartition`,
  `expFamilyMeasure`, `isProbabilityMeasure_expFamilyMeasure`, `contDiff_expFamilyLogPartition`,
  `gradient_expFamilyLogPartition`, `hessianMat_expFamilyLogPartition`,
  `bartlett_first_identity_tilted`, `bartlett_second_identity_tilted`,
  `gnb_expFamilyMeasure_unbiased`: multivariate natural exponential-family log-partition,
  `Measure.tilted` law, Bartlett identities, and GNB Gauss–Newton unbiasedness.
* `eval_speedup_imp_sInf_le`, `freezeAfterSteps`, `freezeAfterSteps_speedup`: optimizer evaluation
  speedup implication and checkpoint-freezing reduction.

## Source correspondence

* `method.tex` (`\label{sec:method}`, lines 97 and 135–148):
  `gnbEstSingle_nonneg`, `gnbEstBatch_nonneg`, `sophiaAlgStep_descent_inner_nonneg`,
  `sophiaAlgStep_descent_inner_pos`, `oneParamExpNLL`, `deriv_oneParamExpNLL`,
  `iteratedDeriv_two_oneParamExpNLL`, `bartlett_first_identity_oneParamTilted`,
  `bartlett_second_identity_oneParamTilted`, `gnb_oneParamTilted_unbiased`, `expFamilyNLL`,
  `gradient_expFamilyNLL`, `hessianMat_expFamilyNLL`, `expFamilyLogPartition`,
  `expFamilyMeasure`, `isProbabilityMeasure_expFamilyMeasure`, `contDiff_expFamilyLogPartition`,
  `gradient_expFamilyLogPartition`, `hessianMat_expFamilyLogPartition`,
  `bartlett_first_identity_tilted`, `bartlett_second_identity_tilted`,
  `gnb_expFamilyMeasure_unbiased`.
* `experiment.tex` (`\label{sec:evaluation}`,
  lines 36–51): `eval_speedup_imp_sInf_le`, `freezeAfterSteps`, `freezeAfterSteps_speedup`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff Matrix.Norms.Elementwise NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_14342

/-! ### GNB Non-Negativity and Preconditioned Descent Direction -/

section GNBDescent

/-- Every coordinate of the single-example Gauss–Newton–Bartlett estimator `gnbEstSingle` is
non-negative. -/
theorem gnbEstSingle_nonneg {d V : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin V) (i : Fin d) :
    0 ≤ (gnbEstSingle f θ y).ofLp i := by
  rw [gnbEstSingle_apply]; exact sq_nonneg _

/-- Every coordinate of the mini-batch Gauss–Newton–Bartlett estimator `gnbEstBatch` is
non-negative. -/
theorem gnbEstBatch_nonneg {d V B : ℕ}
    (f : Fin B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V))
    (θ : EuclideanSpace ℝ (Fin d)) (y : Fin B → Fin V) (i : Fin d) :
    0 ≤ (gnbEstBatch f θ y).ofLp i := by
  rw [gnbEstBatch_apply]; exact mul_nonneg (Nat.cast_nonneg B) (sq_nonneg _)

private lemma mul_clipScalar_div_pos_eq {g d : ℝ} (hd : 0 < d) :
    g * clipScalar (g / d) 1 = |g| * min (|g| / d) 1 := by
  have h1 : g * clipScalar (g / d) 1 = d * ((g / d) * clipScalar (g / d) 1) := by
    field_simp [hd.ne']
  rw [h1, mul_clipScalar_eq zero_le_one, abs_div, abs_of_pos hd, ← mul_assoc,
    mul_div_cancel₀ _ hd.ne']

private lemma sophiaAlgStep_coord_descent_nonneg {ι : Type*} {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (γ : ℝ) (θ m h : EuclideanSpace ℝ ι) (i : ι) :
    0 ≤ (θ - sophiaAlgStep η γ ε θ m h).ofLp i * m.ofLp i := by
  rw [mul_comm, PiLp.sub_apply, sophiaAlgStep_apply, sub_sub_cancel]
  have hd : 0 < max (γ * h.ofLp i) ε := lt_of_lt_of_le hε (le_max_right _ _)
  rw [mul_left_comm, mul_clipScalar_div_pos_eq hd]
  exact mul_nonneg hη
    (mul_nonneg (abs_nonneg _) (le_min (div_nonneg (abs_nonneg _) hd.le) zero_le_one))

/-- When `0 ≤ η` and `0 < ε`, the preconditioned update `θ - sophiaAlgStep η γ ε θ (gradient L θ) h`
has non-negative inner product with `gradient L θ`. -/
theorem sophiaAlgStep_descent_inner_nonneg {ι : Type*} [Fintype ι] {η ε : ℝ} (hη : 0 ≤ η)
    (hε : 0 < ε) (γ : ℝ) (L : EuclideanSpace ℝ ι → ℝ) (θ h : EuclideanSpace ℝ ι) :
    0 ≤ ⟪gradient L θ, θ - sophiaAlgStep η γ ε θ (gradient L θ) h⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ sophiaAlgStep_coord_descent_nonneg hη hε γ θ _ h i

/-- When `0 < η`, `0 < ε`, and `gradient L θ ≠ 0`, the preconditioned update
`θ - sophiaAlgStep η γ ε θ (gradient L θ) h` forms a strict descent direction with strictly
positive inner product against `gradient L θ`. -/
theorem sophiaAlgStep_descent_inner_pos {ι : Type*} [Fintype ι] {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (γ : ℝ) (L : EuclideanSpace ℝ ι → ℝ) (θ h : EuclideanSpace ℝ ι) (hg : gradient L θ ≠ 0) :
    0 < ⟪gradient L θ, θ - sophiaAlgStep η γ ε θ (gradient L θ) h⟫_ℝ := by
  have hex : ∃ i₀ : ι, (gradient L θ).ofLp i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg (by ext i; exact hall i)
  rcases hex with ⟨i₀, hi₀⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_pos' (fun i _ ↦ sophiaAlgStep_coord_descent_nonneg hη.le hε γ θ _ h i)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [mul_comm, PiLp.sub_apply, sophiaAlgStep_apply, sub_sub_cancel]
  have hd : 0 < max (γ * h.ofLp i₀) ε := lt_of_lt_of_le hε (le_max_right _ _)
  rw [mul_left_comm, mul_clipScalar_div_pos_eq hd]
  have habs : 0 < |(gradient L θ).ofLp i₀| := abs_pos.mpr hi₀
  exact mul_pos hη (mul_pos habs (lt_min (div_pos habs hd) one_pos))

end GNBDescent

/-! ### Univariate Natural Exponential Family on Arbitrary Measure Spaces -/

section OneParamTiltedExpFamily

/-- Negative log-likelihood `cgf X μ t - t * X y - b y` of the univariate natural exponential
family `μ.tilted (t * X ·)` with sufficient statistic `X`, base measure `μ`, and base log-density
`b` on an arbitrary measurable space `Ω`. -/
def oneParamExpNLL {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) (b : Ω → ℝ)
    (t : ℝ) (y : Ω) : ℝ :=
  ProbabilityTheory.cgf X μ t - t * X y - b y

/-- Definitional unfolding of `oneParamExpNLL`. -/
theorem oneParamExpNLL_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) (b : Ω → ℝ)
    (t : ℝ) (y : Ω) :
    oneParamExpNLL X μ b t y = ProbabilityTheory.cgf X μ t - t * X y - b y := by rfl

@[simp]
theorem oneParamExpNLL_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] (b : Ω → ℝ) (y : Ω) :
    oneParamExpNLL X μ b 0 y = -b y := by
  simp [oneParamExpNLL_def, ProbabilityTheory.cgf_zero]

private lemma hasDerivAt_oneParamExpNLL {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    (b : Ω → ℝ) {t : ℝ} (ht : t ∈ interior (ProbabilityTheory.integrableExpSet X μ)) (y : Ω) :
    HasDerivAt (fun s ↦ oneParamExpNLL X μ b s y)
      (deriv (ProbabilityTheory.cgf X μ) t - X y) t := by
  have hcgf : HasDerivAt (ProbabilityTheory.cgf X μ) (deriv (ProbabilityTheory.cgf X μ) t) t :=
    (ProbabilityTheory.analyticAt_cgf ht).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ s * X y) (X y) t := by
    simpa using (hasDerivAt_id t).mul_const (X y)
  have hd := (hcgf.fun_sub hlin).sub_const (b y)
  rwa [show (fun s ↦ ProbabilityTheory.cgf X μ s - s * X y - b y) =
    fun s ↦ oneParamExpNLL X μ b s y from funext fun s ↦ (oneParamExpNLL_def X μ b s y).symm] at hd

/-- Natural-parameter derivative of `oneParamExpNLL` inside `interior (integrableExpSet X μ)`. -/
theorem deriv_oneParamExpNLL {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    (b : Ω → ℝ) {t : ℝ} (ht : t ∈ interior (ProbabilityTheory.integrableExpSet X μ)) (y : Ω) :
    deriv (fun s ↦ oneParamExpNLL X μ b s y) t = deriv (ProbabilityTheory.cgf X μ) t - X y :=
  (hasDerivAt_oneParamExpNLL b ht y).deriv

/-- Second natural-parameter derivative of `oneParamExpNLL` inside
`interior (integrableExpSet X μ)`: `∂²_t ℓ(t, y) = cgf''(t)` is independent of `y`. -/
theorem iteratedDeriv_two_oneParamExpNLL {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} (b : Ω → ℝ) {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet X μ)) (y : Ω) :
    iteratedDeriv 2 (fun s ↦ oneParamExpNLL X μ b s y) t =
      iteratedDeriv 2 (ProbabilityTheory.cgf X μ) t := by
  have hev : deriv (fun s ↦ oneParamExpNLL X μ b s y) =ᶠ[𝓝 t]
      fun s ↦ deriv (ProbabilityTheory.cgf X μ) s - X y := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact deriv_oneParamExpNLL b hs y
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_sub_const, iteratedDeriv_succ, iteratedDeriv_one]

/-- Bartlett's first identity for the tilted exponential family `μ.tilted (t * X ·)` on any
nonzero measure space `(Ω, μ)`: the score is integrable and has mean zero. -/
theorem bartlett_first_identity_oneParamTilted {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [NeZero μ] (b : Ω → ℝ) {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Integrable (fun y ↦ deriv (fun s ↦ oneParamExpNLL X μ b s y) t) (μ.tilted (t * X ·)) ∧
      ∫ y, deriv (fun s ↦ oneParamExpNLL X μ b s y) t ∂(μ.tilted (t * X ·)) = 0 := by
  have : IsProbabilityMeasure (μ.tilted (t * X ·)) :=
    isProbabilityMeasure_tilted (interior_subset ht)
  have hX_int : Integrable X (μ.tilted (t * X ·)) :=
    (ProbabilityTheory.memLp_tilted_mul ht 2).integrable one_le_two
  have heq : (fun y ↦ deriv (fun s ↦ oneParamExpNLL X μ b s y) t) =
      fun y ↦ deriv (ProbabilityTheory.cgf X μ) t - X y :=
    funext fun y ↦ deriv_oneParamExpNLL b ht y
  rw [heq]
  refine ⟨(integrable_const _).sub hX_int, ?_⟩
  rw [integral_sub (integrable_const _) hX_int, integral_const, probReal_univ, smul_eq_mul,
    one_mul, ProbabilityTheory.integral_tilted_mul_self ht, sub_self]

/-- Bartlett's second identity for the tilted exponential family `μ.tilted (t * X ·)` on any
nonzero measure space `(Ω, μ)`: the squared score is integrable and its expectation equals the
`y₀`-independent second derivative of `oneParamExpNLL`. -/
theorem bartlett_second_identity_oneParamTilted {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [NeZero μ] (b : Ω → ℝ) {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet X μ)) (y₀ : Ω) :
    Integrable (fun y ↦ (deriv (fun s ↦ oneParamExpNLL X μ b s y) t) ^ 2) (μ.tilted (t * X ·)) ∧
      ∫ y, (deriv (fun s ↦ oneParamExpNLL X μ b s y) t) ^ 2 ∂(μ.tilted (t * X ·)) =
        iteratedDeriv 2 (fun s ↦ oneParamExpNLL X μ b s y₀) t := by
  have : IsProbabilityMeasure (μ.tilted (t * X ·)) :=
    isProbabilityMeasure_tilted (interior_subset ht)
  have hmem : MemLp X 2 (μ.tilted (t * X ·)) := ProbabilityTheory.memLp_tilted_mul ht 2
  have hscore_lp : MemLp (fun y ↦ deriv (fun s ↦ oneParamExpNLL X μ b s y) t) 2
      (μ.tilted (t * X ·)) := by
    rw [show (fun y ↦ deriv (fun s ↦ oneParamExpNLL X μ b s y) t) =
      fun y ↦ deriv (ProbabilityTheory.cgf X μ) t - X y from
      funext fun y ↦ deriv_oneParamExpNLL b ht y]
    exact (memLp_const _).sub hmem
  have hint : Integrable (fun y ↦ (deriv (fun s ↦ oneParamExpNLL X μ b s y) t) ^ 2)
      (μ.tilted (t * X ·)) := hscore_lp.integrable_sq
  refine ⟨hint, ?_⟩
  have hvar := ProbabilityTheory.variance_tilted_mul ht
  rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable,
    ProbabilityTheory.integral_tilted_mul_self ht] at hvar
  have hsq : (fun y ↦ (deriv (fun s ↦ oneParamExpNLL X μ b s y) t) ^ 2) =
      fun y ↦ (X y - deriv (ProbabilityTheory.cgf X μ) t) ^ 2 := funext fun y ↦ by
    rw [deriv_oneParamExpNLL b ht y]; ring
  rw [hsq, hvar, iteratedDeriv_two_oneParamExpNLL b ht y₀]

/-- Unconditional GNB Gauss–Newton unbiasedness for a scalar predictor `f : ℝ^d → ℝ` feeding into
the natural exponential family `μ.tilted (f θ * X ·)` on an arbitrary nonzero measure space
`(Ω, μ)`. -/
theorem gnb_oneParamTilted_unbiased {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure Ω} [NeZero μ] (b : Ω → ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f θ)
    (ht : f θ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) (y₀ : Ω) (i : Fin d) :
    ∫ y, ((gradient (fun z ↦ oneParamExpNLL X μ b (f z) y) θ).ofLp i) ^ 2
        ∂(μ.tilted (f θ * X ·)) =
      iteratedDeriv 2 (fun s ↦ oneParamExpNLL X μ b s y₀) (f θ) * ((gradient f θ).ofLp i) ^ 2 := by
  have hgrad : ∀ y : Ω, gradient (fun z ↦ oneParamExpNLL X μ b (f z) y) θ =
      (deriv (fun s ↦ oneParamExpNLL X μ b s y) (f θ)) • gradient f θ := fun y ↦ by
    have hd := hasDerivAt_oneParamExpNLL b ht y
    have hfg := hd.comp_hasFDerivAt θ hf.hasGradientAt.hasFDerivAt
    have hgr : HasGradientAt (fun z ↦ oneParamExpNLL X μ b (f z) y)
        ((deriv (ProbabilityTheory.cgf X μ) (f θ) - X y) • gradient f θ) θ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfg.congr_fderiv ?_; ext w; simp
    rw [deriv_oneParamExpNLL b ht y]; exact hgr.gradient
  have hsq : ∀ y : Ω, ((gradient (fun z ↦ oneParamExpNLL X μ b (f z) y) θ).ofLp i) ^ 2 =
      (deriv (fun s ↦ oneParamExpNLL X μ b s y) (f θ)) ^ 2 * ((gradient f θ).ofLp i) ^ 2 :=
    fun y ↦ by rw [hgrad y, PiLp.smul_apply, smul_eq_mul, mul_pow]
  simp_rw [hsq, integral_mul_const]
  rw [(bartlett_second_identity_oneParamTilted b ht y₀).2]

end OneParamTiltedExpFamily

/-! ### Multivariate Natural Exponential Family via `Measure.tilted` -/

section MultivariateTiltedExpFamily

/-- Negative log-likelihood `ℓ(t, y) = A(t) - ⟪t, T(y)⟫_ℝ - b(y)` of a multivariate natural
exponential family with log-partition `A`, sufficient statistic `T`, and base log-density `b`. -/
def expFamilyNLL {V : ℕ} {Y : Type*} (A : EuclideanSpace ℝ (Fin V) → ℝ)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) (y : Y) : ℝ :=
  A t - ⟪t, T y⟫_ℝ - b y

/-- Definitional unfolding of `expFamilyNLL`. -/
theorem expFamilyNLL_def {V : ℕ} {Y : Type*} (A : EuclideanSpace ℝ (Fin V) → ℝ)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) (y : Y) :
    expFamilyNLL A T b t y = A t - ⟪t, T y⟫_ℝ - b y := by rfl

@[simp]
theorem expFamilyNLL_zero_param {V : ℕ} {Y : Type*} (A : EuclideanSpace ℝ (Fin V) → ℝ)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (y : Y) :
    expFamilyNLL A T b 0 y = A 0 - b y := by simp [expFamilyNLL_def]

private lemma hasFDerivAt_expFamilyNLL {V : ℕ} {Y : Type*}
    {A : EuclideanSpace ℝ (Fin V) → ℝ} {L : EuclideanSpace ℝ (Fin V) →L[ℝ] ℝ}
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) {t : EuclideanSpace ℝ (Fin V)}
    (hA : HasFDerivAt A L t) (y : Y) :
    HasFDerivAt (fun s ↦ expFamilyNLL A T b s y)
      (L - toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)) t := by
  have hlin : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin V) ↦ ⟪s, T y⟫_ℝ)
      (toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)) t := by
    rw [show (fun s : EuclideanSpace ℝ (Fin V) ↦ ⟪s, T y⟫_ℝ) =
        toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y) from by ext s; simp [real_inner_comm]]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)).hasFDerivAt
  have hsub := (hA.fun_sub hlin).sub_const (b y)
  rwa [show (fun s ↦ A s - ⟪s, T y⟫_ℝ - b y) = fun s ↦ expFamilyNLL A T b s y from
    funext fun s ↦ (expFamilyNLL_def A T b s y).symm] at hsub

/-- Gradient of `expFamilyNLL` with respect to the natural parameter `t`:
`∇_t ℓ(t, y) = ∇ A(t) - T(y)`. -/
theorem gradient_expFamilyNLL {V : ℕ} {Y : Type*} {A : EuclideanSpace ℝ (Fin V) → ℝ}
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) {t : EuclideanSpace ℝ (Fin V)}
    (hA : DifferentiableAt ℝ A t) (y : Y) :
    gradient (fun s ↦ expFamilyNLL A T b s y) t = gradient A t - T y := by
  refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hasFDerivAt_expFamilyNLL T b hA.hasGradientAt.hasFDerivAt y

/-- Hessian of `expFamilyNLL` with respect to the natural parameter `t`: for `C²` log-partition
`A`, `∇²_t ℓ(t, y) = ∇² A(t)` is completely independent of the observation `y`. -/
theorem hessianMat_expFamilyNLL {V : ℕ} {Y : Type*} {A : EuclideanSpace ℝ (Fin V) → ℝ}
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (hA : ContDiff ℝ 2 A)
    (t : EuclideanSpace ℝ (Fin V)) (y : Y) :
    Optimization.hessianMat (fun s ↦ expFamilyNLL A T b s y) t = Optimization.hessianMat A t := by
  have hf1 : fderiv ℝ (fun s ↦ expFamilyNLL A T b s y) =
      fun s ↦ fderiv ℝ A s - toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y) :=
    funext fun s ↦ (hasFDerivAt_expFamilyNLL T b
      (hA.differentiable (by norm_num) s).hasFDerivAt y).fderiv
  have hd2 : HasFDerivAt (fun s ↦ fderiv ℝ A s - toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y))
      (fderiv ℝ (fderiv ℝ A) t) t :=
    ((hA.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      t).hasFDerivAt.sub_const _
  ext i j; rw [Optimization.hessianMat_apply, Optimization.hessianMat_apply, hf1, hd2.fderiv]

/-- Canonical log-partition function `log ∫ y, exp(⟪t, T(y)⟫_ℝ + b(y)) ∂ν` of a natural exponential
family with base measure `ν`, sufficient statistic `T`, and base log-density `b`. -/
def expFamilyLogPartition {V : ℕ} {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) : ℝ :=
  Real.log (∫ y, Real.exp (⟪t, T y⟫_ℝ + b y) ∂ν)

/-- Definitional unfolding of `expFamilyLogPartition`. -/
theorem expFamilyLogPartition_def {V : ℕ} {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    expFamilyLogPartition ν T b t = Real.log (∫ y, Real.exp (⟪t, T y⟫_ℝ + b y) ∂ν) := by rfl

/-- Canonical probability measure `ν.tilted (fun y ↦ ⟪t, T(y)⟫_ℝ + b(y))` of the natural
exponential family at natural parameter `t`. -/
def expFamilyMeasure {V : ℕ} {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) : Measure Y :=
  ν.tilted (fun y ↦ ⟪t, T y⟫_ℝ + b y)

/-- Definitional unfolding of `expFamilyMeasure`. -/
theorem expFamilyMeasure_def {V : ℕ} {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    expFamilyMeasure ν T b t = ν.tilted (fun y ↦ ⟪t, T y⟫_ℝ + b y) := by rfl

/-- On a finite sample space with nonzero finite base measure `ν`, `expFamilyMeasure ν T b t` is a
probability measure for every natural parameter `t`. -/
theorem isProbabilityMeasure_expFamilyMeasure {V : ℕ} {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    IsProbabilityMeasure (expFamilyMeasure ν T b t) := by
  rw [expFamilyMeasure_def]
  exact isProbabilityMeasure_tilted Integrable.of_finite

private def expPartSum {V : ℕ} {Y : Type*} [Fintype Y] [MeasurableSpace Y] (ν : Measure Y)
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) : ℝ :=
  ∑ y : Y, ν.real {y} * Real.exp (⟪t, T y⟫_ℝ + b y)

private lemma integral_exp_eq_expPartSum {V : ℕ} {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    (∫ y, Real.exp (⟪t, T y⟫_ℝ + b y) ∂ν) = expPartSum ν T b t := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  simp [expPartSum, smul_eq_mul]

private lemma expPartSum_pos {V : ℕ} {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    0 < expPartSum ν T b t := by
  have hex : ∃ y₀ : Y, 0 < ν.real {y₀} := by
    by_contra hall; push Not at hall
    have hzero : ∀ y : Y, ν {y} = 0 := fun y ↦ by
      have hr : ν.real {y} = 0 := le_antisymm (hall y) measureReal_nonneg
      exact (measureReal_eq_zero_iff (s := {y})).mp hr
    have huniv : ν Set.univ = 0 := by
      rw [← Set.iUnion_of_singleton Y]
      exact measure_iUnion_null hzero
    exact NeZero.ne ν (Measure.measure_univ_eq_zero.mp huniv)
  rcases hex with ⟨y₀, hy₀⟩
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (Real.exp_pos _)⟩

private lemma hasFDerivAt_inner_add_const {V : ℕ} (v : EuclideanSpace ℝ (Fin V)) (c : ℝ)
    (t : EuclideanSpace ℝ (Fin V)) :
    HasFDerivAt (fun s : EuclideanSpace ℝ (Fin V) ↦ ⟪s, v⟫_ℝ + c)
      (toDual ℝ (EuclideanSpace ℝ (Fin V)) v) t := by
  have hlin : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin V) ↦ ⟪s, v⟫_ℝ)
      (toDual ℝ (EuclideanSpace ℝ (Fin V)) v) t := by
    rw [show (fun s : EuclideanSpace ℝ (Fin V) ↦ ⟪s, v⟫_ℝ) =
      toDual ℝ (EuclideanSpace ℝ (Fin V)) v from by ext s; simp [real_inner_comm]]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin V)) v).hasFDerivAt
  exact hlin.add_const c

private lemma hasFDerivAt_expPartSum {V : ℕ} {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    (ν : Measure Y) (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ)
    (t : EuclideanSpace ℝ (Fin V)) :
    HasFDerivAt (expPartSum ν T b)
      (∑ y : Y, (ν.real {y} * Real.exp (⟪t, T y⟫_ℝ + b y)) •
        toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)) t := by
  unfold expPartSum
  refine HasFDerivAt.fun_sum fun y _ ↦ ?_
  simpa only [smul_eq_mul, mul_smul] using
    ((hasFDerivAt_inner_add_const (T y) (b y) t).exp).const_mul (ν.real {y})

private lemma integral_expFamilyMeasure_eq {V : ℕ} {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Y → E) :
    ∫ y, g y ∂(expFamilyMeasure ν T b t) =
      ∑ y : Y, ((ν.real {y} * Real.exp (⟪t, T y⟫_ℝ + b y)) / expPartSum ν T b t) • g y := by
  rw [expFamilyMeasure_def, MeasureTheory.integral_tilted,
    MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_exp_eq_expPartSum, smul_smul, mul_div_assoc]

private lemma sum_weights_expFamily {V : ℕ} {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    ∑ y : Y, (ν.real {y} * Real.exp (⟪t, T y⟫_ℝ + b y)) / expPartSum ν T b t = 1 := by
  rw [← Finset.sum_div]
  exact div_self (expPartSum_pos ν T b t).ne'

/-- Smoothness (`C²`) of `expFamilyLogPartition ν T b`. -/
theorem contDiff_expFamilyLogPartition {V : ℕ} {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) :
    ContDiff ℝ 2 (expFamilyLogPartition ν T b) := by
  cases nonempty_fintype Y
  rw [show expFamilyLogPartition ν T b = fun t ↦ Real.log (expPartSum ν T b t) from
    funext fun t ↦ by rw [expFamilyLogPartition_def, integral_exp_eq_expPartSum]]
  rw [contDiff_iff_contDiffAt]; intro t
  have hsum : ContDiff ℝ 2 (expPartSum ν T b) := by
    unfold expPartSum
    refine ContDiff.sum fun y _ ↦ contDiff_const.mul (Real.contDiff_exp.comp ?_)
    rw [show (fun s : EuclideanSpace ℝ (Fin V) ↦ ⟪s, T y⟫_ℝ + b y) =
      fun s ↦ (toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)) s + b y from
      funext fun s ↦ by simp [real_inner_comm]]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)).contDiff.add contDiff_const
  exact (Real.contDiffAt_log.mpr (expPartSum_pos ν T b t).ne').comp t hsum.contDiffAt

/-- The gradient of `expFamilyLogPartition ν T b` at `t` equals the mean sufficient statistic
`∫ y, T(y) ∂(expFamilyMeasure ν T b t)`. -/
theorem gradient_expFamilyLogPartition {V : ℕ} {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    gradient (expFamilyLogPartition ν T b) t = ∫ y, T y ∂(expFamilyMeasure ν T b t) := by
  cases nonempty_fintype Y
  have hZ : 0 < expPartSum ν T b t := expPartSum_pos ν T b t
  have hfd : HasFDerivAt (expFamilyLogPartition ν T b)
      ((expPartSum ν T b t)⁻¹ • ∑ y : Y, (ν.real {y} * Real.exp (⟪t, T y⟫_ℝ + b y)) •
        toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)) t := by
    rw [show expFamilyLogPartition ν T b = fun s ↦ Real.log (expPartSum ν T b s) from
      funext fun s ↦ by rw [expFamilyLogPartition_def, integral_exp_eq_expPartSum]]
    exact (hasFDerivAt_expPartSum ν T b t).log hZ.ne'
  rw [integral_expFamilyMeasure_eq]
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]; refine hfd.congr_fderiv ?_; ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, toDual_apply_apply]
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [real_inner_smul_left, div_eq_mul_inv]; ring

private lemma fderiv_coord_hessianMat {V : ℕ} {φ : EuclideanSpace ℝ (Fin V) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (t : EuclideanSpace ℝ (Fin V)) (i j : Fin V) :
    Optimization.hessianMat φ t i j =
      fderiv ℝ (fun s ↦ (gradient φ s).ofLp j) t (EuclideanSpace.single i 1) := by
  have hgrad_eq : (fun s ↦ (gradient φ s).ofLp j) =
      fun s ↦ fderiv ℝ φ s (EuclideanSpace.single j 1) := funext fun s ↦ by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [hgrad_eq]
  have hcd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) t
  rw [(hcd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) t)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply, Optimization.hessianMat_apply]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

/-- The Hessian matrix of `expFamilyLogPartition ν T b` at `t` equals the covariance matrix of `T`
under `expFamilyMeasure ν T b t`. -/
theorem hessianMat_expFamilyLogPartition {V : ℕ} {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    Optimization.hessianMat (expFamilyLogPartition ν T b) t =
      ∫ y, Matrix.vecMulVec (T y - gradient (expFamilyLogPartition ν T b) t).ofLp
        (T y - gradient (expFamilyLogPartition ν T b) t).ofLp ∂(expFamilyMeasure ν T b t) := by
  cases nonempty_fintype Y
  let Z := expPartSum ν T b
  have hZ : 0 < Z t := expPartSum_pos ν T b t
  let w : EuclideanSpace ℝ (Fin V) → Y → ℝ := fun s y ↦ ν.real {y} * Real.exp (⟪s, T y⟫_ℝ + b y)
  let p : Y → ℝ := fun y ↦ w t y / Z t
  have hp_sum : ∑ y : Y, p y = 1 := sum_weights_expFamily ν T b t
  let μVec := gradient (expFamilyLogPartition ν T b) t
  have hμ_coord : ∀ k : Fin V, μVec.ofLp k = ∑ y : Y, p y * (T y).ofLp k := fun k ↦ by
    dsimp only [μVec]
    rw [gradient_expFamilyLogPartition, integral_expFamilyMeasure_eq, WithLp.ofLp_sum,
      Finset.sum_apply]
    rfl
  ext i j
  rw [fderiv_coord_hessianMat (contDiff_expFamilyLogPartition ν T b) t i j]
  have hgrad_s : (fun s ↦ (gradient (expFamilyLogPartition ν T b) s).ofLp j) =
      fun s ↦ (∑ y : Y, w s y * (T y).ofLp j) * (Z s)⁻¹ := funext fun s ↦ by
    rw [gradient_expFamilyLogPartition, integral_expFamilyMeasure_eq, WithLp.ofLp_sum,
      Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w, Z, div_eq_mul_inv]; ring
  rw [hgrad_s]
  have hnum : HasFDerivAt (fun s ↦ ∑ y : Y, w s y * (T y).ofLp j)
      (∑ y : Y, (w t y * (T y).ofLp j) • toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)) t := by
    refine HasFDerivAt.fun_sum fun y _ ↦ ?_
    have hw : HasFDerivAt (fun s ↦ w s y)
        (w t y • toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y)) t := by
      simpa only [w, smul_eq_mul, mul_smul] using
        ((hasFDerivAt_inner_add_const (T y) (b y) t).exp).const_mul (ν.real {y})
    simpa only [mul_comm _ ((T y).ofLp j), mul_smul] using hw.mul_const ((T y).ofLp j)
  have hinv : HasFDerivAt (fun s ↦ (Z s)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (Z t)⁻¹ (Z t)⁻¹).comp
        (∑ y : Y, w t y • toDual ℝ (EuclideanSpace ℝ (Fin V)) (T y))) t :=
    (hasFDerivAt_inv' hZ.ne').comp t (hasFDerivAt_expPartSum ν T b t)
  rw [(hnum.fun_mul hinv).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [integral_expFamilyMeasure_eq, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, PiLp.sub_apply]
  change (∑ y : Y, w t y * (T y).ofLp j) *
        (-((Z t)⁻¹ * (∑ y : Y, w t y * (T y).ofLp i) * (Z t)⁻¹)) +
      (Z t)⁻¹ * ∑ y : Y, w t y * (T y).ofLp j * (T y).ofLp i =
    ∑ y : Y, p y * (((T y).ofLp i - μVec.ofLp i) * ((T y).ofLp j - μVec.ofLp j))
  have hrhs : ∑ y : Y, p y * (((T y).ofLp i - μVec.ofLp i) * ((T y).ofLp j - μVec.ofLp j)) =
      (∑ y : Y, p y * ((T y).ofLp i * (T y).ofLp j)) -
        μVec.ofLp j * (∑ y : Y, p y * (T y).ofLp i) -
        μVec.ofLp i * (∑ y : Y, p y * (T y).ofLp j) +
        (∑ y : Y, p y) * (μVec.ofLp i * μVec.ofLp j) := by
    have hexp : ∀ y : Y, p y * (((T y).ofLp i - μVec.ofLp i) * ((T y).ofLp j - μVec.ofLp j)) =
        p y * ((T y).ofLp i * (T y).ofLp j) - μVec.ofLp j * (p y * (T y).ofLp i) -
          μVec.ofLp i * (p y * (T y).ofLp j) + p y * (μVec.ofLp i * μVec.ofLp j) :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [hrhs, hp_sum, ← hμ_coord i, ← hμ_coord j, hμ_coord i, hμ_coord j]
  have h1 : (Z t)⁻¹ * ∑ y : Y, w t y * (T y).ofLp j * (T y).ofLp i =
      ∑ y : Y, p y * ((T y).ofLp i * (T y).ofLp j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [p]; field_simp [hZ.ne']
  have h2 : (∑ y : Y, w t y * (T y).ofLp i) * (Z t)⁻¹ = ∑ y : Y, p y * (T y).ofLp i := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [p]; field_simp [hZ.ne']
  have h3 : (∑ y : Y, w t y * (T y).ofLp j) * (Z t)⁻¹ = ∑ y : Y, p y * (T y).ofLp j := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp [p]; field_simp [hZ.ne']
  rw [h1]; linear_combination
    -((∑ y : Y, w t y * (T y).ofLp j) * (Z t)⁻¹) * h2 -
      (∑ y : Y, p y * (T y).ofLp i) * h3

/-- Unconditional first Bartlett identity for the multivariate natural exponential family
`expFamilyMeasure ν T b t`: the natural-parameter score has expectation `0`. -/
theorem bartlett_first_identity_tilted {V : ℕ} {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) :
    ∫ y, gradient (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y) t
      ∂(expFamilyMeasure ν T b t) = 0 := by
  have : IsProbabilityMeasure (expFamilyMeasure ν T b t) :=
    isProbabilityMeasure_expFamilyMeasure ν T b t
  have hdA := (contDiff_expFamilyLogPartition ν T b).differentiable (by norm_num) t
  rw [show (fun y ↦ gradient (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y) t) =
      fun y ↦ gradient (expFamilyLogPartition ν T b) t - T y from
    funext fun y ↦ gradient_expFamilyNLL T b hdA y]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, gradient_expFamilyLogPartition, sub_self]

/-- Unconditional second Bartlett identity for the multivariate natural exponential family
`expFamilyMeasure ν T b t`: the expected outer product of the natural-parameter score equals the
`y₀`-independent Hessian of `expFamilyNLL`. -/
theorem bartlett_second_identity_tilted {V : ℕ} {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ) (t : EuclideanSpace ℝ (Fin V)) (y₀ : Y) :
    ∫ y, Matrix.vecMulVec
        (gradient (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y) t).ofLp
        (gradient (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y) t).ofLp
        ∂(expFamilyMeasure ν T b t) =
      Optimization.hessianMat
        (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y₀) t := by
  have hA := contDiff_expFamilyLogPartition ν T b
  have hdA := hA.differentiable (by norm_num) t
  have hsymm : (fun y ↦ Matrix.vecMulVec
      (gradient (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y) t).ofLp
      (gradient (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y) t).ofLp) =
      fun y ↦ Matrix.vecMulVec (T y - gradient (expFamilyLogPartition ν T b) t).ofLp
        (T y - gradient (expFamilyLogPartition ν T b) t).ofLp := by
    ext y i j
    simp only [gradient_expFamilyNLL T b hdA y, Matrix.vecMulVec_apply, PiLp.sub_apply]; ring
  rw [hsymm, ← hessianMat_expFamilyLogPartition ν T b t, hessianMat_expFamilyNLL T b hA t y₀]

/-- Unconditional GNB Gauss–Newton unbiasedness for any multivariate natural exponential family
`expFamilyMeasure ν T b (f θ)` with differentiable natural-parameter predictor
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)`. -/
theorem gnb_expFamilyMeasure_unbiased {d V : ℕ} {Y : Type*} [Finite Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ν : Measure Y) [IsFiniteMeasure ν] [NeZero ν]
    (T : Y → EuclideanSpace ℝ (Fin V)) (b : Y → ℝ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin V)} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f θ) (y₀ : Y) :
    ∫ y, hadamard
        (gradient (fun z ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b (f z) y) θ)
        (gradient (fun z ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b (f z) y) θ)
        ∂(expFamilyMeasure ν T b (f θ)) =
      WithLp.toLp 2 (fun i ↦
        gaussNewtonMatrix f (Optimization.hessianMat
          (fun s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y₀) (f θ)) θ i i) := by
  cases nonempty_fintype Y
  have : IsProbabilityMeasure (expFamilyMeasure ν T b (f θ)) :=
    isProbabilityMeasure_expFamilyMeasure ν T b (f θ)
  let ℓ : Y → EuclideanSpace ℝ (Fin V) → ℝ :=
    fun y s ↦ expFamilyNLL (expFamilyLogPartition ν T b) T b s y
  have hA := contDiff_expFamilyLogPartition ν T b
  have hℓ_diff : ∀ y : Y, DifferentiableAt ℝ (ℓ y) (f θ) := fun y ↦ by
    have hdA := hA.differentiable (by norm_num) (f θ)
    exact (hasFDerivAt_expFamilyNLL T b hdA.hasFDerivAt y).differentiableAt
  have hcomp : ∀ y : Y, (gradient (fun z ↦ ℓ y (f z)) θ).ofLp =
      paramJacobian f θ *ᵥ (gradient (ℓ y) (f θ)).ofLp := fun y ↦ by
    rw [gradient_comp_eq_paramJacobian_mulVec (hℓ_diff y) hf, WithLp.ofLp_toLp]
  have houter : ∀ v : Fin V → ℝ,
      Matrix.vecMulVec (paramJacobian f θ *ᵥ v) (paramJacobian f θ *ᵥ v) =
        paramJacobian f θ * Matrix.vecMulVec v v * (paramJacobian f θ)ᵀ := fun v ↦ by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hmat : ∫ y, Matrix.vecMulVec (gradient (fun z ↦ ℓ y (f z)) θ).ofLp
      (gradient (fun z ↦ ℓ y (f z)) θ).ofLp ∂(expFamilyMeasure ν T b (f θ)) =
      gaussNewtonMatrix f (Optimization.hessianMat (ℓ y₀) (f θ)) θ := by
    simp_rw [hcomp, houter]
    rw [integral_expFamilyMeasure_eq, gaussNewtonMatrix_def,
      ← bartlett_second_identity_tilted ν T b (f θ) y₀, integral_expFamilyMeasure_eq]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  ext i
  have hproj := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
    (Integrable.of_finite : Integrable (fun y ↦ hadamard (gradient (fun z ↦ ℓ y (f z)) θ)
      (gradient (fun z ↦ ℓ y (f z)) θ)) (expFamilyMeasure ν T b (f θ)))).symm
  simp only [EuclideanSpace.coe_proj] at hproj
  change (∫ y, hadamard (gradient (fun z ↦ ℓ y (f z)) θ) (gradient (fun z ↦ ℓ y (f z)) θ)
      ∂(expFamilyMeasure ν T b (f θ))).ofLp i = _
  rw [hproj, WithLp.ofLp_toLp, ← hmat, integral_expFamilyMeasure_eq, integral_expFamilyMeasure_eq,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [hadamard_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

end MultivariateTiltedExpFamily

/-! ### Optimizer Speedup Evaluation Criterion and Checkpoint-Freezing Reduction -/

section EvaluationSpeedup

/-- If a baseline evaluation family `eval₁ T₁` over a nonempty hyperparameter domain `α₁` is
matched or improved upon by a single hyperparameter `H₂ : α₂` of `eval₂ T₂` (so `eval₁ T₁` is
automatically bounded below), and `eval₂ T₂` is bounded below across `α₂`, then the optimal loss
`sInf (range (eval₂ T₂))` is at most `sInf (range (eval₁ T₁))`. -/
theorem eval_speedup_imp_sInf_le {τ₁ τ₂ α₁ α₂ : Type*} [Nonempty α₁]
    (eval₁ : τ₁ → α₁ → ℝ) (T₁ : τ₁) (eval₂ : τ₂ → α₂ → ℝ) (T₂ : τ₂)
    (hbdd₂ : BddBelow (Set.range (eval₂ T₂)))
    (hcmp : ∃ H₂ : α₂, ∀ H₁ : α₁, eval₂ T₂ H₂ ≤ eval₁ T₁ H₁) :
    BddBelow (Set.range (eval₁ T₁)) ∧
      sInf (Set.range (eval₂ T₂)) ≤ sInf (Set.range (eval₁ T₁)) := by
  rcases hcmp with ⟨H₂, hH₂⟩
  refine ⟨⟨eval₂ T₂ H₂, by rintro _ ⟨H₁, rfl⟩; exact hH₂ H₁⟩, ?_⟩
  refine le_csInf (Set.range_nonempty (eval₁ T₁)) ?_
  rintro _ ⟨H₁, rfl⟩
  exact (csInf_le hbdd₂ ⟨H₂, rfl⟩).trans (hH₂ H₁)

/-- Trajectory wrapper that runs `traj` for the first `K` steps and freezes at `traj K` for all
subsequent steps `t ≥ K`. -/
def freezeAfterSteps {X : Type*} (traj : ℕ → X) (K t : ℕ) : X :=
  traj (min t K)

/-- Definitional unfolding of `freezeAfterSteps`. -/
theorem freezeAfterSteps_def {X : Type*} (traj : ℕ → X) (K t : ℕ) :
    freezeAfterSteps traj K t = traj (min t K) := by rfl

@[simp]
theorem freezeAfterSteps_of_le {X : Type*} (traj : ℕ → X) {K t : ℕ} (ht : t ≤ K) :
    freezeAfterSteps traj K t = traj t := by
  rw [freezeAfterSteps_def, Nat.min_eq_left ht]

@[simp]
theorem freezeAfterSteps_of_ge {X : Type*} (traj : ℕ → X) {K t : ℕ} (ht : K ≤ t) :
    freezeAfterSteps traj K t = traj K := by
  rw [freezeAfterSteps_def, Nat.min_eq_right ht]

/-- Checkpoint-freezing reduction: if optimizer family `traj₂` at step budget `K ≤ T` achieves at
most the step-`T` loss of `traj₁` across all hyperparameters `H₁ : α₁`, then running
`freezeAfterSteps (traj₂ H₂) K` for `T` steps preserves both the `K`-th checkpoint and the final
step-`T` speedup guarantee. -/
theorem freezeAfterSteps_speedup {X α₁ α₂ : Type*} (loss : X → ℝ)
    (traj₁ : α₁ → ℕ → X) (traj₂ : α₂ → ℕ → X) {K T : ℕ} (hKT : K ≤ T)
    (hcmp : ∃ H₂ : α₂, ∀ H₁ : α₁, loss (traj₂ H₂ K) ≤ loss (traj₁ H₁ T)) :
    ∃ H₂ : α₂, freezeAfterSteps (traj₂ H₂) K K = traj₂ H₂ K ∧
      freezeAfterSteps (traj₂ H₂) K T = traj₂ H₂ K ∧
      ∀ H₁ : α₁, loss (freezeAfterSteps (traj₂ H₂) K T) ≤ loss (traj₁ H₁ T) := by
  rcases hcmp with ⟨H₂, hH₂⟩
  refine ⟨H₂, freezeAfterSteps_of_le _ le_rfl, freezeAfterSteps_of_ge _ hKT, fun H₁ ↦ ?_⟩
  rw [freezeAfterSteps_of_ge _ hKT]
  exact hH₂ H₁

end EvaluationSpeedup

end Papers.arxiv_2305_14342
