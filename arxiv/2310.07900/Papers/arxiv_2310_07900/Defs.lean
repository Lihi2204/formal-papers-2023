module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruchira Ray, Marco Avella Medina, Cynthia
   Rush, "Asymptotics for power posterior mean estimation", arXiv:2310.07900 (v2),
   https://arxiv.org/abs/2310.07900, DOI: https://doi.org/10.1109/Allerton58177.2023.10313460.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Core Definitions and Assumptions for Power Posterior Asymptotics

Formalizes the definitions, density normalizations, tensor moment norms, likelihood-ratio
deviation functions, Bayes estimator, and regularity assumptions `(A0)`–`(A3)` of Ruchira Ray,
Marco Avella Medina, and Cynthia Rush, *Asymptotics for power posterior mean estimation*
(`arXiv:2310.07900v2`, Section II).

## Main declarations

* `Papers.arxiv_2310_07900.posPart`, `Papers.arxiv_2310_07900.negPart`: positive and negative
  part functions $\{x\}^+ = \max\{0, x\}$ and $\{x\}^- = \max\{0, -x\}$ and their elementary
  monotone scaling inequalities.
* `Papers.arxiv_2310_07900.tensorOneNorm`: the $1$-norm $\|h^{\otimes k}\|_1$ of the $k$-th
  tensor power of $h \in \mathbb{R}^p$, its factorization as $\|h\|_1^k$, and the Euclidean bound
  $\|h^{\otimes k}\|_1 \le p^{k/2} \|h\|_2^k$.
* `Papers.arxiv_2310_07900.powerPosteriorNormConst`,
  `Papers.arxiv_2310_07900.powerPosteriorDensity`,
  `Papers.arxiv_2310_07900.scaledPowerPosteriorDensity`,
  `Papers.arxiv_2310_07900.scaledLimitingGaussianDensity`: the $\alpha$-posterior density
  $\pi_{n,\alpha}(\theta \mid X^n)$, its LAN-scaled density $\pi_{n,\alpha}^{LAN}(h \mid X^n)$,
  the limiting Gaussian density $\phi_n(h)$, and unit-integral properties (Remark 1).
* `Papers.arxiv_2310_07900.bayesEstimator`: the $\alpha$-posterior mean point estimator
  $\hat{\theta}^B = \int \theta\,\pi_{n,\alpha}(\theta \mid X^n)\,d\theta$ and its LAN centering
  identity.
* `Papers.arxiv_2310_07900.lrRatioPos`, `Papers.arxiv_2310_07900.lrRatioNeg`: the
  likelihood-ratio discrepancy functions $f_n^+(g, h)$ and $f_n^-(g, h)$ and their swap symmetry.
* `Papers.arxiv_2310_07900.IsRegularStatisticalModel`,
  `Papers.arxiv_2310_07900.AssumptionA0`, `Papers.arxiv_2310_07900.AssumptionA1`,
  `Papers.arxiv_2310_07900.AssumptionA2`, `Papers.arxiv_2310_07900.AssumptionA3`: the model
  regularity and asymptotic assumptions `(A0)`–`(A3)`.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07900v2`, Section II):

* Eq. (1) (line 87): `powerPosteriorNormConst`, `powerPosteriorDensity`.
* Section II-B (lines 91–110): `IsRegularStatisticalModel`, `AssumptionA0`,
  `AssumptionA1`, `AssumptionA2`, `AssumptionA3`.
* Eq. (5) (line 142) and Eq. (8) (line 213):
  `tensorOneNorm`, `tensorOneNorm_eq_pow_sum_abs`, `tensorOneNorm_le_card_rpow_mul_norm_pow`.
* Eq. (6) (line 146) and Remark 1 (line 155): `scaledPowerPosteriorDensity`,
  `scaledLimitingGaussianDensity`, `integral_scaled_eq_integral`,
  `integral_scaledPowerPosteriorDensity_eq_one`,
  `integral_scaledLimitingGaussianDensity_eq_one`.
* Section II-D (lines 183–196) and Eq. (23) (line 450):
  `bayesEstimator`, `integrable_powerPosteriorDensity`, `bayesEstimator_eq_add_scaled_integral`.
* Eqs. (10)–(11) (line 227) and Eqs. (21)–(22) (lines 405, 414):
  `lrRatioPos`, `lrRatioNeg`, `lrRatioNeg_eq_lrRatioPos_swap`,
  `sSup_lrRatioNeg_eq_sSup_lrRatioPos`.

## Formalization notes

1. In Eq. (6) (line 149), $\phi_n(h)$ is written with an extra
   factor $n^{-p/2}$ before
   $\phi(h \mid \sqrt{n}(\hat{\theta}^{ML} - \theta^*), V_{\theta^*}^{-1}/\alpha)$.
   Because $\phi(\cdot \mid \sqrt{n}(\hat{\theta}^{ML} - \theta^*), V_{\theta^*}^{-1}/\alpha)$ is
   already on the $h$-scale, `scaledLimitingGaussianDensity` omits that extraneous $n^{-p/2}$
   factor so that $\int \phi_n(h)\,dh = 1$ as stated in Remark 1.
2. Source Assumption `(A3)` (lines 105–109) writes only pointwise finiteness for each $n$, whereas
   the proof of Theorem 1 (lines 275–278, 390) and posterior concentration (lines 117–124) invoke
   a uniform-in-$n$ bound; `AssumptionA3` makes this uniform bound `≤ M` explicit.
3. `AssumptionA2` encodes strict likelihood positivity on $\{\theta^*\} \cup (\theta^* +
   n^{-1/2} K)$ and boundedness of $|R_n|$ on compact $K$ as holding with $P_{0,n}$-probability
   tending to $1$ (matching line 232) to guard `Real.log` and `sSup`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_07900

/-! ### 1. Positive and Negative Parts -/

section PosNegPart

/-- The positive part $\{x\}^+ = \max\{0, x\}$ of a real number. -/
@[nolint defsWithUnderscore]
def posPart (x : ℝ) : ℝ := max 0 x

/-- Unfolding equation for `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max 0 x := by unfold posPart; rfl

/-- Pointwise evaluation of `posPart`. -/
@[simp, grind =]
lemma posPart_apply (x : ℝ) : posPart x = max 0 x := by unfold posPart; rfl

/-- The negative part $\{x\}^- = \max\{0, -x\}$ of a real number. -/
@[nolint defsWithUnderscore]
def negPart (x : ℝ) : ℝ := max 0 (-x)

/-- Unfolding equation for `negPart`. -/
lemma negPart_def (x : ℝ) : negPart x = max 0 (-x) := by unfold negPart; rfl

/-- Pointwise evaluation of `negPart`. -/
@[simp, grind =]
lemma negPart_apply (x : ℝ) : negPart x = max 0 (-x) := by unfold negPart; rfl

/-- Nonnegativity of `posPart`. -/
lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

/-- Nonnegativity of `negPart`. -/
lemma negPart_nonneg (x : ℝ) : 0 ≤ negPart x := le_max_left 0 (-x)

/-- Decomposition $|x| = \{x\}^+ + \{x\}^-$. -/
lemma posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  rcases le_total 0 x with hx | hx
  · simp [posPart_apply, negPart_apply, abs_of_nonneg hx, hx]
  · simp [posPart_apply, negPart_apply, abs_of_nonpos hx, hx]

/-- Symmetry identity $\{1 - x\}^+ = \{x - 1\}^-$. -/
lemma posPart_one_sub (x : ℝ) : posPart (1 - x) = negPart (x - 1) := by
  simp [posPart_apply, negPart_apply]

/-- Scaling monotonicity $\{1 - c x\}^+ \le \{1 - x\}^+$ for $c \ge 1$ and $x \ge 0$. -/
lemma posPart_one_sub_mul_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    posPart (1 - c * x) ≤ posPart (1 - x) := by
  simp only [posPart_apply, max_le_iff, le_max_left, true_and]
  exact le_trans (by nlinarith) (le_max_right 0 (1 - x))

/-- Scaling monotonicity $\{c x - 1\}^- \le \{x - 1\}^-$ for $c \ge 1$ and $x \ge 0$. -/
lemma negPart_mul_sub_one_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    negPart (c * x - 1) ≤ negPart (x - 1) := by
  have h1 : negPart (c * x - 1) = posPart (1 - c * x) := by
    simp [posPart_apply, negPart_apply]
  have h2 : negPart (x - 1) = posPart (1 - x) := by
    simp [posPart_apply, negPart_apply]
  rw [h1, h2]
  exact posPart_one_sub_mul_le hc hx

/-- Upper bound $\{x\}^+ \le |x|$. -/
lemma posPart_le_abs (x : ℝ) : posPart x ≤ |x| := by
  rw [← posPart_add_negPart]
  exact le_add_of_nonneg_right (negPart_nonneg x)

/-- Upper bound $\{x\}^- \le |x|$. -/
lemma negPart_le_abs (x : ℝ) : negPart x ≤ |x| := by
  rw [← posPart_add_negPart]
  exact le_add_of_nonneg_left (posPart_nonneg x)

end PosNegPart

/-! ### 2. Tensor Power 1-Norm -/

section TensorOneNorm

variable {ι : Type*} [Fintype ι]

/-- The $1$-norm $\|h^{\otimes k}\|_1 = \sum_{i_1,\dots,i_k} |h_{i_1}\cdots h_{i_k}|$ of the
$k$-th tensor power of $h \in \mathbb{R}^\iota$ (Eq. 5). -/
@[nolint defsWithUnderscore]
def tensorOneNorm (k : ℕ) (h : EuclideanSpace ℝ ι) : ℝ :=
  ∑ idx : Fin k → ι, ∏ j : Fin k, |h.ofLp (idx j)|

/-- Unfolding equation for `tensorOneNorm`. -/
lemma tensorOneNorm_def (k : ℕ) (h : EuclideanSpace ℝ ι) :
    tensorOneNorm k h = ∑ idx : Fin k → ι, ∏ j : Fin k, |h.ofLp (idx j)| := by
  unfold tensorOneNorm; rfl

/-- Nonnegativity of `tensorOneNorm`. -/
lemma tensorOneNorm_nonneg (k : ℕ) (h : EuclideanSpace ℝ ι) : 0 ≤ tensorOneNorm k h :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

/-- Factorization $\|h^{\otimes k}\|_1 = (\sum_i |h_i|)^k$ (Eq. 8, first equality). -/
theorem tensorOneNorm_eq_pow_sum_abs (k : ℕ) (h : EuclideanSpace ℝ ι) :
    tensorOneNorm k h = (∑ i : ι, |h.ofLp i|) ^ k := by
  rw [tensorOneNorm_def, ← Fintype.prod_sum fun (_ : Fin k) (i : ι) ↦ |h.ofLp i|]
  simp [Finset.prod_const, Finset.card_univ]

/-- Specialization of `tensorOneNorm` at order $k = 1$. -/
@[simp]
theorem tensorOneNorm_one (h : EuclideanSpace ℝ ι) :
    tensorOneNorm 1 h = ∑ i : ι, |h.ofLp i| := by
  rw [tensorOneNorm_eq_pow_sum_abs, pow_one]

/-- Specialization of `tensorOneNorm` at order $k = 2$. -/
theorem tensorOneNorm_two (h : EuclideanSpace ℝ ι) :
    tensorOneNorm 2 h = ∑ i : ι, ∑ j : ι, |h.ofLp i * h.ofLp j| := by
  rw [tensorOneNorm_eq_pow_sum_abs, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_mul]

/-- Euclidean norm bound $\|h^{\otimes k}\|_1 \le p^{k/2} \|h\|_2^k$ where $p = |\iota|$
(Eq. 8). -/
theorem tensorOneNorm_le_card_rpow_mul_norm_pow (k : ℕ) (h : EuclideanSpace ℝ ι) :
    tensorOneNorm k h ≤ (Fintype.card ι : ℝ) ^ ((k : ℝ) / 2) * ‖h‖ ^ k := by
  rw [tensorOneNorm_eq_pow_sum_abs]
  have hcs : ∑ i : ι, |h.ofLp i| ≤ Real.sqrt (Fintype.card ι) * ‖h‖ := by
    have hsq := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |h.ofLp i|)
    have hnorm : Real.sqrt (∑ i : ι, |h.ofLp i| ^ 2) = ‖h‖ := by
      simp only [sq_abs]
      rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg h)]
    rw [hnorm] at hsq
    simpa using hsq
  calc
    (∑ i : ι, |h.ofLp i|) ^ k ≤ (Real.sqrt (Fintype.card ι) * ‖h‖) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs k
    _ = (Real.sqrt (Fintype.card ι)) ^ k * ‖h‖ ^ k := mul_pow _ _ k
    _ = (Fintype.card ι : ℝ) ^ ((k : ℝ) / 2) * ‖h‖ ^ k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2
      ring

end TensorOneNorm

/-! ### 3. Power Posterior, Scaled LAN Densities, and Bayes Estimator -/

section PowerPosteriorDefs

variable {ι : Type*} [Fintype ι]

/-- Normalizing constant $\int_\Theta f(\theta)^\alpha \pi(\theta)\,d\theta$ of the
$\alpha$-posterior (Eq. 1 denominator). -/
@[nolint defsWithUnderscore]
noncomputable def powerPosteriorNormConst (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) : ℝ :=
  ∫ θ in Θ, f θ ^ α * π θ

/-- Unfolding equation for `powerPosteriorNormConst`. -/
lemma powerPosteriorNormConst_def (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) :
    powerPosteriorNormConst f π Θ α = ∫ θ in Θ, f θ ^ α * π θ := by
  unfold powerPosteriorNormConst; rfl

/-- The $\alpha$-posterior (power posterior) density
$\pi_{n,\alpha}(\theta \mid X^n) = \frac{f_n(X^n \mid \theta)^\alpha \pi(\theta)}
{\int_\Theta f_n(X^n \mid \theta)^\alpha \pi(\theta)\,d\theta}$ supported on $\Theta$ (Eq. 1). -/
@[nolint defsWithUnderscore]
noncomputable def powerPosteriorDensity (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  Θ.indicator (fun u ↦ f u ^ α * π u / powerPosteriorNormConst f π Θ α) θ

/-- Unfolding equation for `powerPosteriorDensity`. -/
lemma powerPosteriorDensity_def (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) :
    powerPosteriorDensity f π Θ α =
      Θ.indicator (fun u ↦ f u ^ α * π u / powerPosteriorNormConst f π Θ α) := by
  unfold powerPosteriorDensity; rfl

/-- Pointwise evaluation of `powerPosteriorDensity` inside $\Theta$. -/
lemma powerPosteriorDensity_apply_of_mem {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} {θ : EuclideanSpace ℝ ι} (hθ : θ ∈ Θ) :
    powerPosteriorDensity f π Θ α θ =
      f θ ^ α * π θ / powerPosteriorNormConst f π Θ α := by
  simp [powerPosteriorDensity_def, indicator_of_mem hθ]

/-- Pointwise vanishing of `powerPosteriorDensity` outside $\Theta$. -/
lemma powerPosteriorDensity_apply_of_notMem {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} {θ : EuclideanSpace ℝ ι} (hθ : θ ∉ Θ) :
    powerPosteriorDensity f π Θ α θ = 0 := by
  simp [powerPosteriorDensity_def, indicator_of_notMem hθ]

/-- Nonnegativity of `powerPosteriorDensity` when $f, \pi \ge 0$ on $\Theta$ and the normalizing
constant is nonnegative. -/
lemma powerPosteriorDensity_nonneg {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    (hf : ∀ θ ∈ Θ, 0 ≤ f θ) (hπ : ∀ θ ∈ Θ, 0 ≤ π θ)
    (hZ : 0 ≤ powerPosteriorNormConst f π Θ α) (θ : EuclideanSpace ℝ ι) :
    0 ≤ powerPosteriorDensity f π Θ α θ := by
  by_cases hθ : θ ∈ Θ
  · rw [powerPosteriorDensity_apply_of_mem hθ]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hf θ hθ) α) (hπ θ hθ)) hZ
  · rw [powerPosteriorDensity_apply_of_notMem hθ]

/-- Total integral $\int_{\mathbb{R}^p} \pi_{n,\alpha}(\theta \mid X^n)\,d\theta = 1$ when the
normalizing constant is positive. -/
theorem integral_powerPosteriorDensity_eq_one {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} (hΘ : MeasurableSet Θ)
    (hZ : 0 < powerPosteriorNormConst f π Θ α) :
    ∫ θ, powerPosteriorDensity f π Θ α θ ∂volume = 1 := by
  rw [powerPosteriorDensity_def, integral_indicator hΘ]
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, ← powerPosteriorNormConst_def, mul_inv_cancel₀ hZ.ne']

/-- The centered and scaled $\alpha$-posterior density
$\pi_{n,\alpha}^{LAN}(h \mid X^n) = n^{-p/2} \pi_{n,\alpha}(\theta^* + h / \sqrt{n} \mid X^n)$
(Eq. 6, first equation). -/
@[nolint defsWithUnderscore]
noncomputable def scaledPowerPosteriorDensity (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) (n : ℕ) (θStar h : EuclideanSpace ℝ ι) : ℝ :=
  (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
    powerPosteriorDensity f π Θ α (θStar + (Real.sqrt n)⁻¹ • h)

/-- Unfolding equation for `scaledPowerPosteriorDensity`. -/
lemma scaledPowerPosteriorDensity_def (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) (n : ℕ) (θStar : EuclideanSpace ℝ ι) :
    scaledPowerPosteriorDensity f π Θ α n θStar =
      fun h ↦ (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
        powerPosteriorDensity f π Θ α (θStar + (Real.sqrt n)⁻¹ • h) := by
  unfold scaledPowerPosteriorDensity; rfl

/-- Nonnegativity of `scaledPowerPosteriorDensity`. -/
lemma scaledPowerPosteriorDensity_nonneg {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} (n : ℕ) (θStar : EuclideanSpace ℝ ι)
    (hf : ∀ θ ∈ Θ, 0 ≤ f θ) (hπ : ∀ θ ∈ Θ, 0 ≤ π θ)
    (hZ : 0 ≤ powerPosteriorNormConst f π Θ α) (h : EuclideanSpace ℝ ι) :
    0 ≤ scaledPowerPosteriorDensity f π Θ α n θStar h :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (powerPosteriorDensity_nonneg hf hπ hZ _)

/-- Change-of-variables scaling identity on `EuclideanSpace ℝ ι` for any complete normed codomain:
for $n \ge 1$, $\int n^{-p/2} \bullet g(\theta^* + h/\sqrt{n})\,dh = \int g(\theta)\,d\theta$. -/
theorem integral_scaled_smul_eq_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ ι → F) {n : ℕ} (hn : 1 ≤ n) (θStar : EuclideanSpace ℝ ι) :
    ∫ h, ((n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2)) • g (θStar + (Real.sqrt n)⁻¹ • h) ∂volume =
      ∫ θ, g θ ∂volume := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinv_nonneg : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr hsqrt_pos.le
  rw [integral_smul,
    Measure.integral_comp_smul_of_nonneg volume (fun z ↦ g (θStar + z)) (Real.sqrt n)⁻¹
      (hR := hinv_nonneg),
    integral_add_left_eq_self g θStar, finrank_euclideanSpace, smul_smul]
  have hjac : (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
      (((Real.sqrt n)⁻¹ ^ Fintype.card ι)⁻¹) = 1 := by
    rw [inv_pow, inv_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add hn_pos]
    have hexp : -(Fintype.card ι : ℝ) / 2 + (1 / 2 : ℝ) * (Fintype.card ι : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hjac, one_smul]

/-- Scalar specialization of `integral_scaled_smul_eq_integral` for real-valued integrands. -/
theorem integral_scaled_eq_integral (g : EuclideanSpace ℝ ι → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (θStar : EuclideanSpace ℝ ι) :
    ∫ h, (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) * g (θStar + (Real.sqrt n)⁻¹ • h) ∂volume =
      ∫ θ, g θ ∂volume := by
  simpa only [smul_eq_mul] using integral_scaled_smul_eq_integral g hn θStar

/-- **Remark 1 (Part 1)**: for $n \ge 1$, $\pi_{n,\alpha}^{LAN}$ is a proper probability density
integrating to $1$. -/
theorem integral_scaledPowerPosteriorDensity_eq_one {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} {n : ℕ} (hn : 1 ≤ n) (hΘ : MeasurableSet Θ)
    (hZ : 0 < powerPosteriorNormConst f π Θ α) (θStar : EuclideanSpace ℝ ι) :
    ∫ h, scaledPowerPosteriorDensity f π Θ α n θStar h ∂volume = 1 := by
  rw [scaledPowerPosteriorDensity_def, integral_scaled_eq_integral _ hn θStar,
    integral_powerPosteriorDensity_eq_one hΘ hZ]

/-- The $\alpha$-posterior mean estimator
$\hat{\theta}^B = \int_{\mathbb{R}^p} \theta\,\pi_{n,\alpha}(\theta \mid X^n)\,d\theta$
(Section II-D, Theorem 2). -/
@[nolint defsWithUnderscore]
noncomputable def bayesEstimator (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) : EuclideanSpace ℝ ι :=
  ∫ θ, powerPosteriorDensity f π Θ α θ • θ ∂volume

/-- Unfolding equation for `bayesEstimator`. -/
lemma bayesEstimator_def (f π : EuclideanSpace ℝ ι → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) :
    bayesEstimator f π Θ α = ∫ θ, powerPosteriorDensity f π Θ α θ • θ ∂volume := by
  unfold bayesEstimator; rfl

/-- Integrability of `powerPosteriorDensity` when $f^\alpha \pi$ is integrable on $\Theta$. -/
theorem integrable_powerPosteriorDensity {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} (hΘ : MeasurableSet Θ)
    (hint : IntegrableOn (fun θ ↦ f θ ^ α * π θ) Θ volume) :
    Integrable (powerPosteriorDensity f π Θ α) volume := by
  rw [powerPosteriorDensity_def, integrable_indicator_iff hΘ]
  unfold IntegrableOn
  simpa only [div_eq_mul_inv] using hint.mul_const (powerPosteriorNormConst f π Θ α)⁻¹

/-- LAN centering identity
$\hat{\theta}^B = \theta^* + n^{-1/2} \int h\,\pi_{n,\alpha}^{LAN}(h)\,dh$
(Eq. 23, line 446). -/
theorem bayesEstimator_eq_add_scaled_integral {f π : EuclideanSpace ℝ ι → ℝ}
    {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hΘ : MeasurableSet Θ) (hZ : 0 < powerPosteriorNormConst f π Θ α)
    (hdens_int : Integrable (powerPosteriorDensity f π Θ α) volume)
    (hmom_int : Integrable (fun θ ↦ powerPosteriorDensity f π Θ α θ • θ) volume)
    (θStar : EuclideanSpace ℝ ι) :
    bayesEstimator f π Θ α =
      θStar + (Real.sqrt n)⁻¹ •
        ∫ h, scaledPowerPosteriorDensity f π Θ α n θStar h • h ∂volume := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have h1 : ∫ h, scaledPowerPosteriorDensity f π Θ α n θStar h • h ∂volume =
      ∫ θ, powerPosteriorDensity f π Θ α θ • (Real.sqrt n • (θ - θStar)) ∂volume := by
    rw [← integral_scaled_smul_eq_integral
      (fun u ↦ powerPosteriorDensity f π Θ α u • (Real.sqrt n • (u - θStar))) hn θStar]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    rw [scaledPowerPosteriorDensity_def]
    simp only [add_sub_cancel_left, smul_smul]
    congr 1
    field_simp [hsqrt_ne]
  rw [h1]
  have h_integrand :
      (fun θ ↦ powerPosteriorDensity f π Θ α θ • (Real.sqrt n • (θ - θStar))) =
        (fun θ ↦ (Real.sqrt n • (fun u ↦ powerPosteriorDensity f π Θ α u • u)) θ -
          (Real.sqrt n * powerPosteriorDensity f π Θ α θ) • θStar) := by
    ext θ
    simp only [Pi.smul_apply, smul_sub, smul_smul]
    rw [mul_comm (powerPosteriorDensity f π Θ α θ)]
  have hint_const : Integrable
      (fun θ ↦ (Real.sqrt n * powerPosteriorDensity f π Θ α θ) • θStar) volume :=
    (hdens_int.const_mul (Real.sqrt n)).smul_const θStar
  rw [h_integrand, integral_sub (hmom_int.smul (Real.sqrt n)) hint_const]
  simp only [Pi.smul_apply]
  rw [integral_smul, integral_smul_const, integral_const_mul,
    integral_powerPosteriorDensity_eq_one hΘ hZ, mul_one, ← bayesEstimator_def,
    smul_sub, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul, smul_smul,
    inv_mul_cancel₀ hsqrt_ne, one_smul, add_sub_cancel]

/-- The limiting centered and scaled Gaussian density
$\phi_n(h) = \phi(h \mid \sqrt{n}(\hat{\theta}^{ML} - \theta^*), V_{\theta^*}^{-1} / \alpha)$
(Eq. 6, second equation, corrected to match Remark 1, Remark 2, and Eq. 16). -/
@[nolint defsWithUnderscore]
noncomputable def scaledLimitingGaussianDensity [DecidableEq ι] (α : ℝ) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) : ℝ :=
  multivariateGaussianPDFReal (Real.sqrt n • (θHat - θStar)) (α⁻¹ • V⁻¹) h

/-- Unfolding equation for `scaledLimitingGaussianDensity`. -/
lemma scaledLimitingGaussianDensity_def [DecidableEq ι] (α : ℝ) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) :
    scaledLimitingGaussianDensity α n θHat θStar V =
      multivariateGaussianPDFReal (Real.sqrt n • (θHat - θStar)) (α⁻¹ • V⁻¹) := by
  unfold scaledLimitingGaussianDensity; rfl

/-- Nonnegativity of `scaledLimitingGaussianDensity`. -/
lemma scaledLimitingGaussianDensity_nonneg [DecidableEq ι] (α : ℝ) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) :
    0 ≤ scaledLimitingGaussianDensity α n θHat θStar V h :=
  multivariateGaussianPDFReal_nonneg _ _ h

/-- Measurability of `scaledLimitingGaussianDensity`. -/
@[fun_prop]
lemma measurable_scaledLimitingGaussianDensity [DecidableEq ι] (α : ℝ) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) :
    Measurable (scaledLimitingGaussianDensity α n θHat θStar V) :=
  measurable_multivariateGaussianPDFReal _ _

/-- **Remark 1 (Part 2)**: for $\alpha > 0$ and positive definite $V_{\theta^*}$, the limiting
Gaussian density $\phi_n(h)$ integrates to $1$. -/
theorem integral_scaledLimitingGaussianDensity_eq_one [DecidableEq ι] {α : ℝ} (hα : 0 < α) (n : ℕ)
    (θHat θStar : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    ∫ h, scaledLimitingGaussianDensity α n θHat θStar V h ∂volume = 1 := by
  have hCov : (α⁻¹ • V⁻¹).PosDef := hV.inv.smul (inv_pos.mpr hα)
  have h_eq : (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (multivariateGaussianPDF (Real.sqrt n • (θHat - θStar)) (α⁻¹ • V⁻¹)) =
      multivariateGaussian (Real.sqrt n • (θHat - θStar)) (α⁻¹ • V⁻¹) :=
    (multivariateGaussian_eq_withDensity hCov _).symm
  have h1 := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (measurable_multivariateGaussianPDFReal (Real.sqrt n • (θHat - θStar)) (α⁻¹ • V⁻¹)).aemeasurable
    (ae_of_all _ fun h ↦
      multivariateGaussianPDFReal_nonneg (Real.sqrt n • (θHat - θStar)) (α⁻¹ • V⁻¹) h)
    (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← multivariateGaussianPDF_def] at h1
  rw [scaledLimitingGaussianDensity_def, ← h1, h_eq]
  simp

end PowerPosteriorDefs

/-! ### 4. Likelihood-Ratio Discrepancy Functions -/

section LikelihoodRatioDiscrepancy

variable {ι : Type*}

/-- The positive likelihood-ratio discrepancy
$f_n^+(g, h) = \{1 - \frac{\varphi(h)\psi(g)}{\psi(h)\varphi(g)}\}^+$ (Eq. 10). -/
@[nolint defsWithUnderscore]
noncomputable def lrRatioPos (φ ψ : EuclideanSpace ℝ ι → ℝ)
    (g h : EuclideanSpace ℝ ι) : ℝ :=
  posPart (1 - (φ h * ψ g) / (ψ h * φ g))

/-- Unfolding equation for `lrRatioPos`. -/
lemma lrRatioPos_def (φ ψ : EuclideanSpace ℝ ι → ℝ) (g h : EuclideanSpace ℝ ι) :
    lrRatioPos φ ψ g h = posPart (1 - (φ h * ψ g) / (ψ h * φ g)) := by
  unfold lrRatioPos; rfl

/-- The negative likelihood-ratio discrepancy
$f_n^-(g, h) = \{\frac{\psi(h)\varphi(g)}{\varphi(h)\psi(g)} - 1\}^-$ (Eq. 11). -/
@[nolint defsWithUnderscore]
noncomputable def lrRatioNeg (φ ψ : EuclideanSpace ℝ ι → ℝ)
    (g h : EuclideanSpace ℝ ι) : ℝ :=
  negPart ((ψ h * φ g) / (φ h * ψ g) - 1)

/-- Unfolding equation for `lrRatioNeg`. -/
lemma lrRatioNeg_def (φ ψ : EuclideanSpace ℝ ι → ℝ) (g h : EuclideanSpace ℝ ι) :
    lrRatioNeg φ ψ g h = negPart ((ψ h * φ g) / (φ h * ψ g) - 1) := by
  unfold lrRatioNeg; rfl

/-- Nonnegativity of `lrRatioPos`. -/
lemma lrRatioPos_nonneg (φ ψ : EuclideanSpace ℝ ι → ℝ) (g h : EuclideanSpace ℝ ι) :
    0 ≤ lrRatioPos φ ψ g h :=
  posPart_nonneg _

/-- Nonnegativity of `lrRatioNeg`. -/
lemma lrRatioNeg_nonneg (φ ψ : EuclideanSpace ℝ ι → ℝ) (g h : EuclideanSpace ℝ ι) :
    0 ≤ lrRatioNeg φ ψ g h :=
  negPart_nonneg _

/-- Exact swap identity $f_n^-(g, h) = f_n^+(h, g)$ (Eq. 21). -/
theorem lrRatioNeg_eq_lrRatioPos_swap (φ ψ : EuclideanSpace ℝ ι → ℝ)
    (g h : EuclideanSpace ℝ ι) :
    lrRatioNeg φ ψ g h = lrRatioPos φ ψ h g := by
  rw [lrRatioNeg_def, lrRatioPos_def, ← posPart_one_sub]
  congr 1
  ring

/-- Equality of suprema $\sup_{g,h \in S} f_n^-(g, h) = \sup_{g,h \in S} f_n^+(g, h)$ on any
set $S$ (Eq. 22). -/
theorem sSup_lrRatioNeg_eq_sSup_lrRatioPos (φ ψ : EuclideanSpace ℝ ι → ℝ)
    (S : Set (EuclideanSpace ℝ ι)) :
    sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ lrRatioNeg φ ψ p.1 p.2) '' (S ×ˢ S)) =
      sSup ((fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        lrRatioPos φ ψ p.1 p.2) '' (S ×ˢ S)) := by
  congr 1
  ext y
  simp only [mem_image, mem_prod, Prod.exists, lrRatioNeg_eq_lrRatioPos_swap]
  constructor
  · rintro ⟨g, h, ⟨hg, hh⟩, rfl⟩
    exact ⟨h, g, ⟨hh, hg⟩, rfl⟩
  · rintro ⟨h, g, ⟨hh, hg⟩, rfl⟩
    exact ⟨g, h, ⟨hg, hh⟩, rfl⟩

end LikelihoodRatioDiscrepancy

/-! ### 5. Statistical Model Regularity and Assumptions (A0)–(A3) -/

section Assumptions

variable {ι : Type*} [Fintype ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Standard regularity of the parametric model $f_n(\omega, \theta)$ and prior $\pi(\theta)$ on
$\Theta \subseteq \mathbb{R}^\iota$ at tempering power $\alpha > 0$: $\Theta$ is Borel measurable,
$\pi$ is measurable and nonnegative on $\Theta$, and for every $n$, $f_n$ is jointly measurable,
nonnegative on $\Theta$, and yields a positive finite $\alpha$-posterior normalizing constant
$\int_\Theta f_n(\omega, \theta)^\alpha \pi(\theta)\,d\theta$. -/
@[nolint defsWithUnderscore]
def IsRegularStatisticalModel (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) : Prop :=
  0 < α ∧
    MeasurableSet Θ ∧
    Measurable π ∧
    (∀ θ ∈ Θ, 0 ≤ π θ) ∧
    (∀ n, Measurable (Function.uncurry (f n))) ∧
    (∀ n ω, ∀ θ ∈ Θ, 0 ≤ f n ω θ) ∧
    (∀ n ω, IntegrableOn (fun θ ↦ f n ω θ ^ α * π θ) Θ volume) ∧
    (∀ n ω, 0 < powerPosteriorNormConst (f n ω) π Θ α)

/-- Unfolding equation for `IsRegularStatisticalModel`. -/
lemma isRegularStatisticalModel_def (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ) :
    IsRegularStatisticalModel f π Θ α =
      (0 < α ∧ MeasurableSet Θ ∧ Measurable π ∧ (∀ θ ∈ Θ, 0 ≤ π θ) ∧
        (∀ n, Measurable (Function.uncurry (f n))) ∧
        (∀ n ω, ∀ θ ∈ Θ, 0 ≤ f n ω θ) ∧
        (∀ n ω, IntegrableOn (fun θ ↦ f n ω θ ^ α * π θ) Θ volume) ∧
        (∀ n ω, 0 < powerPosteriorNormConst (f n ω) π Θ α)) := by
  unfold IsRegularStatisticalModel; rfl

/-- **Assumption (A1)**: the prior density $\pi$ is continuous and strictly positive on an open
ball $B_{\theta^*}(\delta) \subseteq \Theta$ around $\theta^*$. -/
@[nolint defsWithUnderscore]
def AssumptionA1 (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι))
    (θStar : EuclideanSpace ℝ ι) : Prop :=
  ∃ δ > 0, Metric.ball θStar δ ⊆ Θ ∧
    ContinuousOn π (Metric.ball θStar δ) ∧
    ∀ θ ∈ Metric.ball θStar δ, 0 < π θ

/-- Unfolding equation for `AssumptionA1`. -/
lemma assumptionA1_def (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι))
    (θStar : EuclideanSpace ℝ ι) :
    AssumptionA1 π Θ θStar =
      (∃ δ > 0, Metric.ball θStar δ ⊆ Θ ∧ ContinuousOn π (Metric.ball θStar δ) ∧
        ∀ θ ∈ Metric.ball θStar δ, 0 < π θ) := by
  unfold AssumptionA1; rfl

/-- **Assumption (A3)** (repaired with explicit uniform-in-$n$ bound): there exist $\gamma > 0$
and $M < \infty$ such that the expected $k_0(1+\gamma)$-th scaled $\alpha$-posterior moment is
uniformly bounded across $n$:
$\mathbb{E}_{P_{0,n}}[\int \|h\|_2^{k_0(1+\gamma)} \pi_{n,\alpha}^{LAN}(h \mid X^n)\,dh] \le M$. -/
@[nolint defsWithUnderscore]
def AssumptionA3 (P₀ : (n : ℕ) → Measure (Ω n))
    (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ)
    (θStar : EuclideanSpace ℝ ι) (k₀ : ℕ) : Prop :=
  ∃ γ > 0, ∃ M : ℝ, 0 ≤ M ∧
    (∀ n ω, Integrable (fun h ↦ ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume) ∧
    (∀ n, Integrable (fun ω ↦ ∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) (P₀ n)) ∧
    (∀ n, ∫ ω, (∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n) ≤ M)

/-- Unfolding equation for `AssumptionA3`. -/
lemma assumptionA3_def (P₀ : (n : ℕ) → Measure (Ω n))
    (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (π : EuclideanSpace ℝ ι → ℝ) (Θ : Set (EuclideanSpace ℝ ι)) (α : ℝ)
    (θStar : EuclideanSpace ℝ ι) (k₀ : ℕ) :
    AssumptionA3 P₀ f π Θ α θStar k₀ =
      (∃ γ > 0, ∃ M : ℝ, 0 ≤ M ∧
        (∀ n ω, Integrable (fun h ↦ ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) volume) ∧
        (∀ n, Integrable (fun ω ↦ ∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) (P₀ n)) ∧
        (∀ n, ∫ ω, (∫ h, ‖h‖ ^ ((k₀ : ℝ) * (1 + γ)) *
          scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h ∂volume) ∂(P₀ n) ≤ M)) := by
  unfold AssumptionA3; rfl

end Assumptions

section MatrixAssumptions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Assumption (A0)**: there exists $\theta^* \in \mathrm{interior}(\Theta)$ such that the
(pseudo) MLE sequence $\hat{\theta}^{ML}_n$ is a.e.-measurable, converges in
$P_{0,n}$-probability to $\theta^*$, and satisfies
$\sqrt{n}(\hat{\theta}^{ML}_n - \theta^*) \xrightarrow{d} \mathcal{N}(0, \tilde{V}_{\theta^*})$
under $P_{0,n}$ for a positive semidefinite asymptotic covariance matrix $\tilde{V}_{\theta^*}$. -/
@[nolint defsWithUnderscore]
def AssumptionA0 (P₀ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P₀ n)]
    (Θ : Set (EuclideanSpace ℝ ι)) (θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (V_tilde : Matrix ι ι ℝ) : Prop :=
  θStar ∈ interior Θ ∧
    V_tilde.PosSemidef ∧
    (∀ n, AEMeasurable (θHat n) (P₀ n)) ∧
    (∀ ε > 0, Tendsto (fun n ↦ (P₀ n).real {ω | ε < dist (θHat n ω) θStar}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun (n : ℕ) (ω : Ω n) ↦ Real.sqrt (n : ℝ) • (θHat n ω - θStar))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P₀ (multivariateGaussian 0 V_tilde)

/-- Unfolding equation for `AssumptionA0`. -/
lemma assumptionA0_def (P₀ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P₀ n)]
    (Θ : Set (EuclideanSpace ℝ ι)) (θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (V_tilde : Matrix ι ι ℝ) :
    AssumptionA0 P₀ Θ θHat θStar V_tilde =
      (θStar ∈ interior Θ ∧ V_tilde.PosSemidef ∧ (∀ n, AEMeasurable (θHat n) (P₀ n)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (P₀ n).real {ω | ε < dist (θHat n ω) θStar}) atTop (𝓝 0)) ∧
        TendstoInDistribution (fun (n : ℕ) (ω : Ω n) ↦ Real.sqrt (n : ℝ) • (θHat n ω - θStar))
          atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P₀
          (multivariateGaussian 0 V_tilde)) := by
  unfold AssumptionA0; rfl

/-- Local asymptotic normality remainder
$R_n(h) = \log(f_n(X^n \mid \theta^* + h/\sqrt{n}) / f_n(X^n \mid \theta^*))
- h^T V_{\theta^*} \Delta_{n,\theta^*} + \frac{1}{2} h^T V_{\theta^*} h$ (Eq. 2). -/
@[nolint defsWithUnderscore]
noncomputable def lanRemainder (f : EuclideanSpace ℝ ι → ℝ)
    (θHat θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (n : ℕ)
    (h : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (f (θStar + (Real.sqrt n)⁻¹ • h) / f θStar) -
    ⟪h, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫ +
    (1 / 2 : ℝ) * ⟪h, V.toEuclideanLin h⟫

/-- Unfolding equation for `lanRemainder`. -/
lemma lanRemainder_def (f : EuclideanSpace ℝ ι → ℝ)
    (θHat θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) (n : ℕ)
    (h : EuclideanSpace ℝ ι) :
    lanRemainder f θHat θStar V n h =
      Real.log (f (θStar + (Real.sqrt n)⁻¹ • h) / f θStar) -
        ⟪h, V.toEuclideanLin (Real.sqrt n • (θHat - θStar))⟫ +
        (1 / 2 : ℝ) * ⟪h, V.toEuclideanLin h⟫ := by
  unfold lanRemainder; rfl

/-- **Assumption (A2)**: there exists a positive definite matrix $V_{\theta^*}$ such that on every
compact set $K \subseteq \mathbb{R}^\iota$, with $P_{0,n}$-probability tending to $1$ the
likelihood is strictly positive on $\{\theta^*\} \cup (\theta^* + n^{-1/2} K)$ and $|R_n|$ is
bounded above on $K$, and $\sup_{h \in K} |R_n(h)| \to 0$ in $P_{0,n}$-probability. -/
@[nolint defsWithUnderscore]
def AssumptionA2 (P₀ : (n : ℕ) → Measure (Ω n))
    (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) : Prop :=
  V.PosDef ∧
    (∀ K : Set (EuclideanSpace ℝ ι), IsCompact K →
      Tendsto (fun n ↦ (P₀ n).real
        {ω | ¬ (0 < f n ω θStar ∧
          (∀ h ∈ K, 0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h)) ∧
          BddAbove ((fun h ↦ |lanRemainder (f n ω) (θHat n ω) θStar V n h|) '' K))})
        atTop (𝓝 0)) ∧
    (∀ K : Set (EuclideanSpace ℝ ι), IsCompact K → ∀ ε > 0,
      Tendsto (fun n ↦ (P₀ n).real
        {ω | ε < sSup ((fun h ↦ |lanRemainder (f n ω) (θHat n ω) θStar V n h|) '' K)})
        atTop (𝓝 0))

/-- Unfolding equation for `AssumptionA2`. -/
lemma assumptionA2_def (P₀ : (n : ℕ) → Measure (Ω n))
    (f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ)
    (θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) :
    AssumptionA2 P₀ f θHat θStar V =
      (V.PosDef ∧
        (∀ K : Set (EuclideanSpace ℝ ι), IsCompact K →
          Tendsto (fun n ↦ (P₀ n).real
            {ω | ¬ (0 < f n ω θStar ∧
              (∀ h ∈ K, 0 < f n ω (θStar + (Real.sqrt n)⁻¹ • h)) ∧
              BddAbove ((fun h ↦ |lanRemainder (f n ω) (θHat n ω) θStar V n h|) '' K))})
            atTop (𝓝 0)) ∧
        (∀ K : Set (EuclideanSpace ℝ ι), IsCompact K → ∀ ε > 0,
          Tendsto (fun n ↦ (P₀ n).real
            {ω | ε < sSup ((fun h ↦ |lanRemainder (f n ω) (θHat n ω) θStar V n h|) '' K)})
            atTop (𝓝 0))) := by
  unfold AssumptionA2; rfl

end MatrixAssumptions

end Papers.arxiv_2310_07900
