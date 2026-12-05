module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v1),
   https://arxiv.org/abs/2309.02672v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02672.Preliminaries
public import Papers.arxiv_2309_02672.OptimalGaussianNoise
public import Papers.arxiv_2309_02672.HybridClippingNoise
public import Papers.arxiv_2309_02672.CoordinateSampling

/-!
# Twice Sampling and Hybrid Clipping with Optimal Gaussian Noise

This module formalizes Sections 5.2 and 5.4, Appendices G and H, and Appendix J of
Hanshen Xiao, Jun Wan, and Srinivas Devadas, *"Geometry of Sensitivity: Twice Sampling and Hybrid
Clipping in Differential Privacy with Optimal Gaussian Noise and Application to Deep Learning"*
(`arXiv:2309.02672v1`), under standard Lean axioms:

1. **Pearson–Vajda $\chi^t$-pseudo-divergence positivity and polynomial reflection identity**:
   closed-form evaluation and non-negativity of the 1D equal-variance Gaussian Pearson–Vajda
   $\chi^t$-pseudo-divergence $\mathbb{E}_{\mathcal{G}_0}[(\mathcal{G}_1 / \mathcal{G}_0 - 1)^t]$
   (`integral_gaussianPDFReal_chiPseudoDiv_eq`, `integral_gaussianPDFReal_chiPseudoDiv_nonneg`),
   the polynomial reflection identity
   $(2 - r)^v = r^v - 2 \sum_{j \le v,\, j\text{ odd}} \binom{v}{j} (r - 1)^j$
   (`two_sub_pow_eq_pow_sub_two_mul_sum_odd`), and the moment reflection bound
   $\mathbb{E}_{\mu_0}[(2 - r)^v] \le \mathbb{E}_{\mu_0}[r^v]$
   (`integral_two_sub_pow_le_integral_pow`).
2. **Privacy amplification from $(q_1, q_2)$-twice Poisson sampling**:
   the $(q_1, q_2)$-twice sampling Rényi moment sum (`twiceSamplingMoment`) and RDP bound
   (`twiceSamplingBound`), monotonicity in $\epsilon_0(v)$, forward and reverse mixture moment
   bounds (`integral_one_sub_add_mul_pow_eq`, `twiceSampling_forward_rdp_le_twiceSamplingBound`,
   `twiceSampling_reverse_moment_le_twiceSamplingMoment`), and specialization to coordinate-wise
   subsampled Gaussian mixtures (`twiceSamplingCoordBound`,
   `twiceSamplingCoordBound_one_eq_coordSamplingBound_mul`,
   `coordSamplingBound_mul_le_twiceSamplingCoordBound`).
3. **Asymptotic privacy improvement from twice sampling**:
   the large-$d_0$ asymptotic twice-sampling Rényi moment and RDP bound
   (`twiceSamplingAsympMoment`, `twiceSamplingAsympBound`), convergence as $d_0 \to \infty$
   (`tendsto_twiceSampling_coordSamplingTauBound_atTop`), and small-$(q_1, q_2)$
   $O(\alpha (q_1 q_2)^2 \tau)$ bounds (`twiceSamplingAsympBound_le_log_two_mul`,
   `twiceSamplingAsympBound_le_two_mul`).
4. **Noise optimization for hybrid clipping and twice sampling**:
   the multi-subspace hybrid $\ell_2 \cap \ell_\infty$ sensitivity set
   (`hybridL2LinfSensitivitySet`), per-subspace coordinate-sampling RDP loss and bound
   (`hybridCoordSamplingLoss`, `hybridCoordSamplingBound`,
   `hybridCoordSamplingLoss_le_hybridCoordSamplingBound`), combined hybrid twice-sampling RDP
   objective and total noise variance (`hybridTwiceSamplingBound`, `hybridTotalVariance`,
   `hybridTwiceSampling_rdp_of_feasible`), and a concrete non-degenerate two-subspace feasibility
   witness on $\mathbb{R}^4$ (`exists_hybridTwiceSampling_feasible_nondegenerate`).

## Main declarations

* `Papers.arxiv_2309_02672.integral_gaussianPDFReal_chiPseudoDiv_eq`,
  `Papers.arxiv_2309_02672.integral_gaussianPDFReal_chiPseudoDiv_nonneg`
* `Papers.arxiv_2309_02672.two_sub_pow_eq_pow_sub_two_mul_sum_odd`,
  `Papers.arxiv_2309_02672.integral_two_sub_pow_le_integral_pow`
* `Papers.arxiv_2309_02672.twiceSamplingMoment`, `Papers.arxiv_2309_02672.twiceSamplingBound`,
  `Papers.arxiv_2309_02672.twiceSamplingCoordBound`
* `Papers.arxiv_2309_02672.twiceSampling_forward_rdp_le_twiceSamplingBound`,
  `Papers.arxiv_2309_02672.twiceSampling_reverse_moment_le_twiceSamplingMoment`
* `Papers.arxiv_2309_02672.twiceSamplingCoordBound_one_eq_coordSamplingBound_mul`,
  `Papers.arxiv_2309_02672.coordSamplingBound_mul_le_twiceSamplingCoordBound`
* `Papers.arxiv_2309_02672.twiceSamplingAsympMoment`,
  `Papers.arxiv_2309_02672.twiceSamplingAsympBound`,
  `Papers.arxiv_2309_02672.tendsto_twiceSampling_coordSamplingTauBound_atTop`,
  `Papers.arxiv_2309_02672.twiceSamplingAsympBound_le_log_two_mul`,
  `Papers.arxiv_2309_02672.twiceSamplingAsympBound_le_two_mul`
* `Papers.arxiv_2309_02672.hybridL2LinfSensitivitySet`,
  `Papers.arxiv_2309_02672.hybridCoordSamplingLoss`,
  `Papers.arxiv_2309_02672.hybridCoordSamplingBound`,
  `Papers.arxiv_2309_02672.hybridTwiceSamplingBound`,
  `Papers.arxiv_2309_02672.hybridTotalVariance`,
  `Papers.arxiv_2309_02672.hybridCoordSamplingLoss_le_hybridCoordSamplingBound`,
  `Papers.arxiv_2309_02672.hybridTwiceSampling_rdp_of_feasible`,
  `Papers.arxiv_2309_02672.exists_hybridTwiceSampling_feasible_nondegenerate`

## Source correspondence

* Appendix G (`\label{app: thm: sampling twice}`, Equations (37)–(38), `appen2-ts.tex:292-322`) ->
  `two_sub_pow_eq_pow_sub_two_mul_sum_odd`, `integral_two_sub_pow_eq`,
  `integral_two_sub_pow_le_integral_pow`, `integral_gaussianPDFReal_chiPseudoDiv_eq`,
  `integral_gaussianPDFReal_chiPseudoDiv_nonneg`
* Section 5.2, Algorithm 2, Theorem 5.4
  (`\label{thm: sampling twice}`, `main4-twiceSP.tex:105-125`), and
  Appendix G (`\label{generic sampling RDP 1}`,
  `appen2-ts.tex:190-291`) ->
  `twiceSamplingMoment`, `twiceSamplingBound`, `twiceSamplingBound_mono_eps`,
  `integral_one_sub_add_mul_pow_eq`, `twiceSampling_forward_moment_le_twiceSamplingMoment`,
  `twiceSampling_forward_rdp_le_twiceSamplingBound`,
  `twiceSampling_reverse_moment_le_twiceSamplingMoment`, `twiceSamplingCoordBound`,
  `twiceSamplingCoordBound_one_eq_coordSamplingBound_mul`,
  `coordSamplingBound_mul_le_twiceSamplingCoordBound`
* Section 5.2, Corollary 5.5 (`\label{cor: twice-sampling improvement}`,
  `main4-twiceSP.tex:126-131`) and Appendix H (`\label{app: cor: twice-sampling improvement}`,
  `appen2-ts.tex:327-370`) ->
  `twiceSamplingAsympMoment`, `twiceSamplingAsympBound`,
  `twiceSamplingAsympMoment_eq_one_add`, `tendsto_twiceSampling_coordSamplingTauBound_atTop`,
  `twiceSamplingAsympBound_le_log_two_mul`, `twiceSamplingAsympBound_le_two_mul`
* Section 5.4, Theorem 5.6 (`\label{cor: optimized noise hybrid+twice}`,
  `main4-twiceSP.tex:201-219`), Appendix I, Algorithm 3
  (`\label{alg: hybrid+twice-sampling}`, `appen3_exp.tex:7-40`), and Appendix J
  (`\label{app: cor: optimized noise hybrid+twice}`, `appen3_exp.tex:83-119`) ->
  `hybridL2LinfSensitivitySet`, `hybridCoordSamplingLoss`, `hybridCoordSamplingBound`,
  `hybridTwiceSamplingBound`, `hybridTotalVariance`,
  `hybridCoordSamplingLoss_le_hybridCoordSamplingBound`,
  `hybridTwiceSampling_rdp_of_feasible`, `exists_hybridTwiceSampling_feasible_nondegenerate`

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2309_02672

/-! ### Part 1: Pearson–Vajda $\chi^t$-Pseudo-Divergence and Reflection Moment Bound -/

private theorem integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Polynomial reflection identity around $r = 1$: for any real number $r$ and natural exponent $v$,
$(2 - r)^v = r^v - 2 \sum_{j \le v,\, j\text{ odd}} \binom{v}{j} (r - 1)^j$. -/
theorem two_sub_pow_eq_pow_sub_two_mul_sum_odd (r : ℝ) (v : ℕ) :
    (2 - r) ^ v = r ^ v - 2 * ∑ j ∈ (Finset.range (v + 1)).filter Odd,
      (Nat.choose v j : ℝ) * (r - 1) ^ j := by
  set u : ℝ := r - 1
  have h1 : 2 - r = -u + 1 := by dsimp [u]; ring
  have h2 : r = u + 1 := by dsimp [u]; ring
  have hexp1 : (-u + 1) ^ v =
      ∑ j ∈ Finset.range (v + 1), (Nat.choose v j : ℝ) * (-1 : ℝ) ^ j * u ^ j := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul u, mul_pow, one_pow, mul_one]; ring
  have hexp2 : (u + 1) ^ v = ∑ j ∈ Finset.range (v + 1), (Nat.choose v j : ℝ) * u ^ j := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [one_pow, mul_one]; ring
  have hdiff : (2 - r) ^ v - r ^ v =
      ∑ j ∈ Finset.range (v + 1), (Nat.choose v j : ℝ) * ((-1 : ℝ) ^ j - 1) * u ^ j := by
    rw [h1, h2, hexp1, hexp2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (v + 1)) Odd
    (fun j ↦ (Nat.choose v j : ℝ) * ((-1 : ℝ) ^ j - 1) * u ^ j)).symm
  have hodd : ∑ j ∈ (Finset.range (v + 1)).filter Odd,
      (Nat.choose v j : ℝ) * ((-1 : ℝ) ^ j - 1) * u ^ j =
      -2 * ∑ j ∈ (Finset.range (v + 1)).filter Odd, (Nat.choose v j : ℝ) * u ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [((Finset.mem_filter.mp hj).2).neg_one_pow]; ring
  have heven : ∑ j ∈ (Finset.range (v + 1)).filter (fun j ↦ ¬ Odd j),
      (Nat.choose v j : ℝ) * ((-1 : ℝ) ^ j - 1) * u ^ j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [(Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hj).2).neg_one_pow, sub_self, mul_zero,
        zero_mul]
  rw [hsplit, hodd, heven, add_zero] at hdiff; linarith

/-- Integral form of the polynomial reflection identity for a measurable function `r : Ω → ℝ`. -/
theorem integral_two_sub_pow_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Ω → ℝ) (v : ℕ) (h_int_r : Integrable (fun ω ↦ (r ω) ^ v) μ)
    (h_int_odd : ∀ j ∈ (Finset.range (v + 1)).filter Odd, Integrable (fun ω ↦ (r ω - 1) ^ j) μ) :
    ∫ ω, (2 - r ω) ^ v ∂μ = (∫ ω, (r ω) ^ v ∂μ) -
      2 * ∑ j ∈ (Finset.range (v + 1)).filter Odd,
        (Nat.choose v j : ℝ) * ∫ ω, (r ω - 1) ^ j ∂μ := by
  have hpt : (fun ω ↦ (2 - r ω) ^ v) = fun ω ↦ (r ω) ^ v -
      2 * ∑ j ∈ (Finset.range (v + 1)).filter Odd, (Nat.choose v j : ℝ) * (r ω - 1) ^ j := by
    ext ω; exact two_sub_pow_eq_pow_sub_two_mul_sum_odd (r ω) v
  have h_sum_int : Integrable (fun ω ↦ ∑ j ∈ (Finset.range (v + 1)).filter Odd,
      (Nat.choose v j : ℝ) * (r ω - 1) ^ j) μ :=
    integrable_sum _ fun j hj ↦ (h_int_odd j hj).const_mul _
  rw [hpt, integral_sub h_int_r (h_sum_int.const_mul 2), integral_const_mul,
    integral_finsetSum _ fun j hj ↦ (h_int_odd j hj).const_mul _]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- **Moment reflection inequality**: whenever the odd centered moments $\int (r - 1)^j \, d\mu$
($j \le v$ odd) are non-negative, $\int (2 - r)^v \, d\mu \le \int r^v \, d\mu$. -/
theorem integral_two_sub_pow_le_integral_pow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Ω → ℝ) (v : ℕ) (h_int_r : Integrable (fun ω ↦ (r ω) ^ v) μ)
    (h_int_odd : ∀ j ∈ (Finset.range (v + 1)).filter Odd, Integrable (fun ω ↦ (r ω - 1) ^ j) μ)
    (h_nonneg : ∀ j ∈ (Finset.range (v + 1)).filter Odd, 0 ≤ ∫ ω, (r ω - 1) ^ j ∂μ) :
    ∫ ω, (2 - r ω) ^ v ∂μ ≤ ∫ ω, (r ω) ^ v ∂μ := by
  rw [integral_two_sub_pow_eq μ r v h_int_r h_int_odd]
  have hsum : 0 ≤ ∑ j ∈ (Finset.range (v + 1)).filter Odd,
      (Nat.choose v j : ℝ) * ∫ ω, (r ω - 1) ^ j ∂μ :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (h_nonneg j hj)
  linarith

private theorem gaussianPDFReal_shifted_mul_ratio_pow (κ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (s : ℝ) (m : ℕ) (o : ℝ) :
    gaussianPDFReal κ v o * (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m =
      Real.exp ((m : ℝ) * ((m : ℝ) - 1) * s ^ 2 / (2 * (v : ℝ))) *
        gaussianPDFReal (κ + (m : ℝ) * s) v o := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  have hratio : gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o =
      Real.exp (-(o - (κ + s)) ^ 2 / (2 * (v : ℝ)) - (-(o - κ) ^ 2 / (2 * (v : ℝ)))) := by
    simp only [gaussianPDFReal]; rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub]
  rw [hratio, ← Real.exp_nat_mul]; simp only [gaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2; field_simp [hv_pos.ne']; ring

private theorem gaussianPDFReal_chiPseudoDiv_eq_sum (κ s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℕ) :
    (fun o : ℝ ↦ gaussianPDFReal κ v o *
        (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o - 1) ^ t) =
      fun o : ℝ ↦ ∑ m ∈ Finset.range (t + 1),
        ((Nat.choose t m : ℝ) * (-1 : ℝ) ^ (t - m) *
          Real.exp ((m : ℝ) * ((m : ℝ) - 1) * s ^ 2 / (2 * (v : ℝ)))) *
          gaussianPDFReal (κ + (m : ℝ) * s) v o := by
  ext o; rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hterm : gaussianPDFReal κ v o *
      ((gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m *
        (-1 : ℝ) ^ (t - m) * (Nat.choose t m : ℝ)) =
      ((Nat.choose t m : ℝ) * (-1 : ℝ) ^ (t - m)) *
        (gaussianPDFReal κ v o * (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o) ^ m) := by
    ring
  rw [hterm, gaussianPDFReal_shifted_mul_ratio_pow κ hv s m o]; ring

/-- Integrability of the 1D Gaussian Pearson–Vajda $\chi^t$-pseudo-divergence integrand
$o \mapsto \mathcal{G}_\kappa(o) (\mathcal{G}_{\kappa + s}(o) / \mathcal{G}_\kappa(o) - 1)^t$. -/
theorem integrable_gaussianPDFReal_chiPseudoDiv (κ s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℕ) :
    Integrable (fun o : ℝ ↦ gaussianPDFReal κ v o *
      (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o - 1) ^ t) := by
  rw [gaussianPDFReal_chiPseudoDiv_eq_sum κ s hv t]
  exact integrable_sum _ fun m _ ↦ (integrable_gaussianPDFReal _ _).const_mul _

/-- Closed-form binomial evaluation of the 1D Gaussian Pearson–Vajda $\chi^t$-pseudo-divergence:
$\int \mathcal{G}_\kappa(o) (\mathcal{G}_{\kappa + s}(o) / \mathcal{G}_\kappa(o) - 1)^t \, do =
\sum_{m=0}^t \binom{t}{m} (-1)^{t - m} \exp(m (m - 1) s^2 / (2 v))$. -/
theorem integral_gaussianPDFReal_chiPseudoDiv_eq (κ s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℕ) :
    ∫ o : ℝ, gaussianPDFReal κ v o *
        (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o - 1) ^ t =
      ∑ m ∈ Finset.range (t + 1),
        (Nat.choose t m : ℝ) * (-1 : ℝ) ^ (t - m) *
          Real.exp ((m : ℝ) * ((m : ℝ) - 1) * s ^ 2 / (2 * (v : ℝ))) := by
  rw [gaussianPDFReal_chiPseudoDiv_eq_sum κ s hv t,
    integral_finsetSum _ fun m _ ↦ (integrable_gaussianPDFReal _ _).const_mul _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

private theorem exp_half_chiPseudoDiv_symm_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℕ) :
    0 ≤ Real.exp (-a / 2) * (Real.exp a - 1) ^ t +
      Real.exp (a / 2) * (Real.exp (-a) - 1) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · positivity
  · set x : ℝ := 1 - Real.exp (-a)
    set y : ℝ := Real.exp a - 1
    have hy : 0 ≤ y := sub_nonneg.mpr (Real.one_le_exp ha)
    have hxy : x = Real.exp (-a) * y := by
      dsimp [x, y]; rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hx : 0 ≤ x := by rw [hxy]; positivity
    have hxt : Real.exp (a / 2) * x ^ t = Real.exp (a / 2 + (t : ℝ) * (-a)) * y ^ t := by
      rw [hxy, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    have hexp_le : Real.exp (a / 2 + (t : ℝ) * (-a)) ≤ Real.exp (-a / 2) := by
      apply Real.exp_le_exp.mpr
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    have hdom : Real.exp (a / 2) * x ^ t ≤ Real.exp (-a / 2) * y ^ t := by
      rw [hxt]; exact mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hy t)
    have hneg_pow : -(x ^ t) ≤ (-x) ^ t := by
      have h1 : |(-x) ^ t| = x ^ t := by rw [abs_pow, abs_neg, abs_of_nonneg hx]
      rw [← h1]; exact neg_abs_le ((-x) ^ t)
    have hneg_mul : -(Real.exp (a / 2) * x ^ t) ≤ Real.exp (a / 2) * (-x) ^ t := by
      linarith [mul_le_mul_of_nonneg_left hneg_pow (Real.exp_pos (a / 2)).le]
    have h_nx : Real.exp (-a) - 1 = -x := by dsimp [x]; ring
    rw [h_nx]; linarith

private theorem exp_half_chiPseudoDiv_symm_nonneg (a : ℝ) (t : ℕ) :
    0 ≤ Real.exp (-a / 2) * (Real.exp a - 1) ^ t +
      Real.exp (a / 2) * (Real.exp (-a) - 1) ^ t := by
  rcases le_total 0 a with ha | ha
  · exact exp_half_chiPseudoDiv_symm_nonneg_of_nonneg ha t
  · have h := exp_half_chiPseudoDiv_symm_nonneg_of_nonneg (neg_nonneg.mpr ha) t
    rw [neg_neg] at h; linarith

/-- **Non-negativity of the 1D Gaussian Pearson–Vajda $\chi^t$-pseudo-divergence**: for any mean
$\kappa \in \mathbb{R}$, shift $s \in \mathbb{R}$, non-zero variance $v \in \mathbb{R}_{\ge 0}$,
and order $t \in \mathbb{N}$,
$0 \le \int_{\mathbb{R}} \mathcal{G}_\kappa(o)
  (\mathcal{G}_{\kappa + s}(o) / \mathcal{G}_\kappa(o) - 1)^t \, do$. -/
theorem integral_gaussianPDFReal_chiPseudoDiv_nonneg (κ s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℕ) :
    0 ≤ ∫ o : ℝ, gaussianPDFReal κ v o *
      (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o - 1) ^ t := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  set f : ℝ → ℝ := fun o ↦ gaussianPDFReal κ v o *
    (gaussianPDFReal (κ + s) v o / gaussianPDFReal κ v o - 1) ^ t
  set c : ℝ := κ + s / 2
  set g : ℝ → ℝ := fun u ↦ f (c + u)
  have hf_int : Integrable f := integrable_gaussianPDFReal_chiPseudoDiv κ s hv t
  have hg_int : Integrable g := hf_int.comp_add_left c
  have hg_neg_int : Integrable (fun u ↦ g (-u)) := hg_int.comp_neg
  have hint_g : ∫ u : ℝ, g u = ∫ o : ℝ, f o := integral_add_left_eq_self f c
  have hint_g_neg : ∫ u : ℝ, g (-u) = ∫ o : ℝ, f o := by rw [integral_neg_eq_self g, hint_g]
  have hdouble : 2 * ∫ o : ℝ, f o = ∫ u : ℝ, (g u + g (-u)) := by
    rw [integral_add hg_int hg_neg_int, hint_g, hint_g_neg]; ring
  have h_eval : ∀ u : ℝ, g u =
      ((√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(u ^ 2 + s ^ 2 / 4) / (2 * (v : ℝ)))) *
        (Real.exp (-(s * u / (v : ℝ)) / 2) * (Real.exp (s * u / (v : ℝ)) - 1) ^ t) := by
    intro u; dsimp [g, f, c]
    have hratio : gaussianPDFReal (κ + s) v (κ + s / 2 + u) /
        gaussianPDFReal κ v (κ + s / 2 + u) = Real.exp (s * u / (v : ℝ)) := by
      simp only [gaussianPDFReal]; rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub]
      congr 1; field_simp [hv_pos.ne']; ring
    have hpdf : gaussianPDFReal κ v (κ + s / 2 + u) =
        ((√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(u ^ 2 + s ^ 2 / 4) / (2 * (v : ℝ)))) *
          Real.exp (-(s * u / (v : ℝ)) / 2) := by
      simp only [gaussianPDFReal]
      conv_rhs => rw [mul_assoc, ← Real.exp_add]
      congr 2; field_simp [hv_pos.ne']; ring
    rw [hratio, hpdf, mul_assoc]
  have h_pt_nonneg : (0 : ℝ → ℝ) ≤ fun u ↦ g u + g (-u) := by
    intro u; change 0 ≤ g u + g (-u); rw [h_eval u, h_eval (-u)]
    have hsq : (-u) ^ 2 = u ^ 2 := neg_sq u
    have hsu : s * (-u) / (v : ℝ) = -(s * u / (v : ℝ)) := by ring
    have hsu2 : -(-(s * u / (v : ℝ))) / 2 = (s * u / (v : ℝ)) / 2 := by ring
    rw [hsq, hsu, hsu2, ← mul_add]
    exact mul_nonneg (by positivity) (exp_half_chiPseudoDiv_symm_nonneg (s * u / (v : ℝ)) t)
  have hint_nonneg : 0 ≤ ∫ u : ℝ, (g u + g (-u)) := integral_nonneg h_pt_nonneg
  linarith

/-! ### Part 2: Privacy Amplification from Twice Sampling (Theorem 5.4) -/

/-- The $(q_1, q_2)$-twice sampling Rényi moment sum
$(1 - q_1)^\alpha + \sum_{v=1}^\alpha \binom{\alpha}{v} (1 - q_1)^{\alpha - v} q_1^v
  \exp((v - 1) \epsilon_0(v))$. -/
def twiceSamplingMoment (α : ℕ) (q₁ : ℝ) (ε₀ : ℕ → ℝ) : ℝ :=
  (1 - q₁) ^ α + ∑ v ∈ Finset.Icc 1 α,
    (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * Real.exp (((v : ℝ) - 1) * ε₀ v)

theorem twiceSamplingMoment_def (α : ℕ) (q₁ : ℝ) (ε₀ : ℕ → ℝ) :
    twiceSamplingMoment α q₁ ε₀ = (1 - q₁) ^ α + ∑ v ∈ Finset.Icc 1 α,
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * Real.exp (((v : ℝ) - 1) * ε₀ v) := by
  rfl

/-- The $(q_1, q_2)$-twice sampling Rényi differential privacy bound
$\epsilon(\alpha) = (\alpha - 1)^{-1} \log(\mathrm{twiceSamplingMoment}(\alpha, q_1, \epsilon_0))$.
-/
def twiceSamplingBound (α : ℕ) (q₁ : ℝ) (ε₀ : ℕ → ℝ) : ℝ :=
  ((α : ℝ) - 1)⁻¹ * Real.log (twiceSamplingMoment α q₁ ε₀)

theorem twiceSamplingBound_def (α : ℕ) (q₁ : ℝ) (ε₀ : ℕ → ℝ) :
    twiceSamplingBound α q₁ ε₀ =
      ((α : ℝ) - 1)⁻¹ * Real.log (twiceSamplingMoment α q₁ ε₀) := by rfl

private theorem sum_binomial_weights_twice (α : ℕ) (q : ℝ) :
    ∑ v ∈ Finset.range (α + 1), (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v = 1 := by
  have h := add_pow q (1 - q) α; rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun v _ ↦ by ring).trans h.symm

/-- Full binomial sum representation of `twiceSamplingMoment` over `Finset.range (α + 1)` when
$\epsilon_0(0) = 0$. -/
theorem twiceSamplingMoment_eq_sum_range (α : ℕ) (q₁ : ℝ) {ε₀ : ℕ → ℝ} (hε₀ : ε₀ 0 = 0) :
    twiceSamplingMoment α q₁ ε₀ = ∑ v ∈ Finset.range (α + 1),
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * Real.exp (((v : ℝ) - 1) * ε₀ v) := by
  unfold twiceSamplingMoment
  have hrange : Finset.range (α + 1) = insert 0 (Finset.Icc 1 α) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]; simp [hε₀]

/-- Regrouped representation of `twiceSamplingMoment` separating the $v = 0$ and $v = 1$ terms and
summing over $v \in [2, \alpha]$. -/
theorem twiceSamplingMoment_eq_regrouped {α : ℕ} (hα : 2 ≤ α) (q₁ : ℝ) (ε₀ : ℕ → ℝ) :
    twiceSamplingMoment α q₁ ε₀ = (1 - q₁) ^ α + (α : ℝ) * (1 - q₁) ^ (α - 1) * q₁ +
      ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * Real.exp (((v : ℝ) - 1) * ε₀ v) := by
  unfold twiceSamplingMoment
  have hIcc : Finset.Icc 1 α = insert 1 (Finset.Icc 2 α) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), ← add_assoc]; simp

/-- Centered representation of `twiceSamplingMoment` for $\alpha \ge 2$:
$\mathrm{twiceSamplingMoment}(\alpha, q_1, \epsilon_0) =
1 + \sum_{v=2}^\alpha \binom{\alpha}{v} (1 - q_1)^{\alpha - v} q_1^v
  (\exp((v - 1) \epsilon_0(v)) - 1)$. -/
theorem twiceSamplingMoment_eq_one_add {α : ℕ} (hα : 2 ≤ α) (q₁ : ℝ) (ε₀ : ℕ → ℝ) :
    twiceSamplingMoment α q₁ ε₀ = 1 + ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        (Real.exp (((v : ℝ) - 1) * ε₀ v) - 1) := by
  have h1 := sum_binomial_weights_twice α q₁
  have hrange0 : Finset.range (α + 1) = insert 0 (Finset.Icc 1 α) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hIcc1 : Finset.Icc 1 α = insert 1 (Finset.Icc 2 α) := by
    ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hrange0, Finset.sum_insert (by simp), hIcc1, Finset.sum_insert (by simp)] at h1
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, one_mul,
    Nat.choose_one_right, pow_one] at h1
  rw [twiceSamplingMoment_eq_regrouped hα]
  have hsplit : ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        (Real.exp (((v : ℝ) - 1) * ε₀ v) - 1) =
    (∑ v ∈ Finset.Icc 2 α, (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        Real.exp (((v : ℝ) - 1) * ε₀ v)) -
      ∑ v ∈ Finset.Icc 2 α, (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit]; linarith

@[simp, grind =]
theorem twiceSamplingMoment_zero_eps {α : ℕ} (hα : 2 ≤ α) (q₁ : ℝ) :
    twiceSamplingMoment α q₁ (fun _ ↦ 0) = 1 := by
  rw [twiceSamplingMoment_eq_one_add hα]; simp

@[simp, grind =]
theorem twiceSamplingBound_zero_eps {α : ℕ} (hα : 2 ≤ α) (q₁ : ℝ) :
    twiceSamplingBound α q₁ (fun _ ↦ 0) = 0 := by
  simp [twiceSamplingBound, twiceSamplingMoment_zero_eps hα]

@[simp, grind =]
theorem twiceSamplingMoment_zero_rate (α : ℕ) (ε₀ : ℕ → ℝ) :
    twiceSamplingMoment α 0 ε₀ = 1 := by
  unfold twiceSamplingMoment
  have hsum : ∑ v ∈ Finset.Icc 1 α,
      (Nat.choose α v : ℝ) * (1 - (0 : ℝ)) ^ (α - v) * (0 : ℝ) ^ v *
        Real.exp (((v : ℝ) - 1) * ε₀ v) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [Finset.mem_Icc] at hv; simp [zero_pow (by omega : v ≠ 0)]
  rw [hsum]; simp

@[simp, grind =]
theorem twiceSamplingBound_zero_rate (α : ℕ) (ε₀ : ℕ → ℝ) :
    twiceSamplingBound α 0 ε₀ = 0 := by simp [twiceSamplingBound]

/-- For $\alpha \ge 1$ and $0 \le q_1 \le 1$, `twiceSamplingMoment α q₁ ε₀` is strictly positive
for every function $\epsilon_0 : \mathbb{N} \to \mathbb{R}$. -/
theorem twiceSamplingMoment_pos_of_one_le {α : ℕ} (hα : 1 ≤ α) {q₁ : ℝ} (hq0 : 0 ≤ q₁)
    (hq1 : q₁ ≤ 1) (ε₀ : ℕ → ℝ) : 0 < twiceSamplingMoment α q₁ ε₀ := by
  unfold twiceSamplingMoment
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq1
  have hterm_nonneg : ∀ v ∈ Finset.Icc 1 α,
      0 ≤ (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        Real.exp (((v : ℝ) - 1) * ε₀ v) := fun v _ ↦ by positivity
  rcases lt_or_eq_of_le hq1 with hlt | rfl
  · have h1q_pos : 0 < (1 - q₁) ^ α := pow_pos (sub_pos.mpr hlt) α
    linarith [Finset.sum_nonneg hterm_nonneg]
  · have hsum_ge := Finset.single_le_sum hterm_nonneg (Finset.mem_Icc.mpr ⟨hα, le_rfl⟩)
    have hα_pos : 0 < (Nat.choose α α : ℝ) * (1 - (1 : ℝ)) ^ (α - α) * (1 : ℝ) ^ α *
        Real.exp (((α : ℝ) - 1) * ε₀ α) := by simp [Real.exp_pos]
    have h0_nonneg : (0 : ℝ) ≤ (1 - 1) ^ α := by positivity
    linarith

/-- For $\alpha \ge 2$, $0 \le q_1 \le 1$, and $\epsilon_0(v) \ge 0$ on $v \in [2, \alpha]$,
`1 ≤ twiceSamplingMoment α q₁ ε₀`. -/
theorem twiceSamplingMoment_ge_one {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ} (hq0 : 0 ≤ q₁)
    (hq1 : q₁ ≤ 1) {ε₀ : ℕ → ℝ} (hε₀ : ∀ v ∈ Finset.Icc 2 α, 0 ≤ ε₀ v) :
    1 ≤ twiceSamplingMoment α q₁ ε₀ := by
  rw [twiceSamplingMoment_eq_one_add hα]
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq1
  have hsum : 0 ≤ ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        (Real.exp (((v : ℝ) - 1) * ε₀ v) - 1) := by
    refine Finset.sum_nonneg fun v hv ↦ ?_
    have hv_ge : (1 : ℝ) ≤ (v : ℝ) := by
      rw [Finset.mem_Icc] at hv; exact_mod_cast (by omega : 1 ≤ v)
    have hexp : 0 ≤ Real.exp (((v : ℝ) - 1) * ε₀ v) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hv_ge) (hε₀ v hv)))
    positivity
  linarith

/-- For $\alpha \ge 2$, $0 \le q_1 \le 1$, and $\epsilon_0(v) \ge 0$ on $v \in [2, \alpha]$,
`0 ≤ twiceSamplingBound α q₁ ε₀`. -/
theorem twiceSamplingBound_nonneg {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ} (hq0 : 0 ≤ q₁)
    (hq1 : q₁ ≤ 1) {ε₀ : ℕ → ℝ} (hε₀ : ∀ v ∈ Finset.Icc 2 α, 0 ≤ ε₀ v) :
    0 ≤ twiceSamplingBound α q₁ ε₀ := by
  unfold twiceSamplingBound
  have : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (twiceSamplingMoment_ge_one hα hq0 hq1 hε₀))

/-- Monotonicity of `twiceSamplingMoment` with respect to the inner coordinate-sampling RDP
schedule $\epsilon_0(v)$ for $v \in [2, \alpha]$. -/
theorem twiceSamplingMoment_mono_eps {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ} (hq0 : 0 ≤ q₁)
    (hq1 : q₁ ≤ 1) {ε₀ ε₀' : ℕ → ℝ} (h_le : ∀ v ∈ Finset.Icc 2 α, ε₀ v ≤ ε₀' v) :
    twiceSamplingMoment α q₁ ε₀ ≤ twiceSamplingMoment α q₁ ε₀' := by
  rw [twiceSamplingMoment_eq_regrouped hα, twiceSamplingMoment_eq_regrouped hα]
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq1
  refine add_le_add le_rfl (Finset.sum_le_sum fun v hv ↦ ?_)
  have hv_ge : (1 : ℝ) ≤ (v : ℝ) := by
    rw [Finset.mem_Icc] at hv; exact_mod_cast (by omega : 1 ≤ v)
  have hexp : Real.exp (((v : ℝ) - 1) * ε₀ v) ≤ Real.exp (((v : ℝ) - 1) * ε₀' v) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h_le v hv) (sub_nonneg.mpr hv_ge))
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Monotonicity of `twiceSamplingBound` with respect to the inner coordinate-sampling RDP
schedule $\epsilon_0(v)$ for $v \in [2, \alpha]$. -/
theorem twiceSamplingBound_mono_eps {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ} (hq0 : 0 ≤ q₁)
    (hq1 : q₁ ≤ 1) {ε₀ ε₀' : ℕ → ℝ} (h_le : ∀ v ∈ Finset.Icc 2 α, ε₀ v ≤ ε₀' v) :
    twiceSamplingBound α q₁ ε₀ ≤ twiceSamplingBound α q₁ ε₀' := by
  unfold twiceSamplingBound
  have h1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  have hpos : 0 < twiceSamplingMoment α q₁ ε₀ :=
    twiceSamplingMoment_pos_of_one_le (by omega) hq0 hq1 ε₀
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log hpos (twiceSamplingMoment_mono_eps hα hq0 hq1 h_le)) (by positivity)

/-- Forward mixture moment binomial expansion: for a probability measure $\mu_0$ and likelihood
ratio $r : \Omega \to \mathbb{R}$ with $\int r \, d\mu_0 = 1$,
$\int ((1 - q_1) + q_1 r)^\alpha \, d\mu_0 = (1 - q_1)^\alpha + \alpha (1 - q_1)^{\alpha - 1} q_1 +
  \sum_{v=2}^\alpha \binom{\alpha}{v} (1 - q_1)^{\alpha - v} q_1^v \int r^v \, d\mu_0$. -/
theorem integral_one_sub_add_mul_pow_eq {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω)
    [IsProbabilityMeasure μ₀] {α : ℕ} (hα : 2 ≤ α) (q₁ : ℝ) {r : Ω → ℝ}
    (hr_int1 : Integrable r μ₀) (hr1 : ∫ ω, r ω ∂μ₀ = 1)
    (hr_int : ∀ v ∈ Finset.Icc 2 α, Integrable (fun ω ↦ (r ω) ^ v) μ₀) :
    ∫ ω, ((1 - q₁) + q₁ * r ω) ^ α ∂μ₀ = (1 - q₁) ^ α + (α : ℝ) * (1 - q₁) ^ (α - 1) * q₁ +
      ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * (∫ ω, (r ω) ^ v ∂μ₀) := by
  have hrange0 : Finset.range (α + 1) = insert 0 (insert 1 (Finset.Icc 2 α)) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hpt : (fun ω ↦ ((1 - q₁) + q₁ * r ω) ^ α) =
      fun ω ↦ ((1 - q₁) ^ α + ((α : ℝ) * (1 - q₁) ^ (α - 1) * q₁) * r ω) +
        ∑ v ∈ Finset.Icc 2 α,
          ((Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v) * (r ω) ^ v := by
    ext ω
    rw [add_comm (1 - q₁) (q₁ * r ω), add_pow, hrange0,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, one_mul,
      Nat.choose_one_right, pow_one]
    have hsum_eq : ∑ v ∈ Finset.Icc 2 α,
        (q₁ * r ω) ^ v * (1 - q₁) ^ (α - v) * (Nat.choose α v : ℝ) =
      ∑ v ∈ Finset.Icc 2 α,
        ((Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v) * (r ω) ^ v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow]; ring
    rw [hsum_eq]; ring
  have h_sum_int : Integrable (fun ω ↦ ∑ v ∈ Finset.Icc 2 α,
      ((Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v) * (r ω) ^ v) μ₀ :=
    integrable_sum _ fun v hv ↦ (hr_int v hv).const_mul _
  have h_c_int : Integrable (fun _ : Ω ↦ (1 - q₁) ^ α) μ₀ := integrable_const _
  have h_r1_int : Integrable (fun ω ↦ ((α : ℝ) * (1 - q₁) ^ (α - 1) * q₁) * r ω) μ₀ :=
    hr_int1.const_mul _
  have h_cr_int : Integrable
      (fun ω ↦ (1 - q₁) ^ α + ((α : ℝ) * (1 - q₁) ^ (α - 1) * q₁) * r ω) μ₀ :=
    h_c_int.add h_r1_int
  rw [hpt, integral_add h_cr_int h_sum_int, integral_add h_c_int h_r1_int,
    integral_const, probReal_univ, one_smul, integral_const_mul, hr1, mul_one,
    integral_finsetSum _ fun v hv ↦ (hr_int v hv).const_mul _]
  congr 1; exact Finset.sum_congr rfl fun v _ ↦ integral_const_mul _ _

/-- **Forward twice-sampling mixture moment bound**: if $\mu_0$ is a probability measure,
$\int r \, d\mu_0 = 1$, and $\int r^v \, d\mu_0 \le \exp((v - 1) \epsilon_0(v))$ for all
$v \in [2, \alpha]$, then
$\int ((1 - q_1) + q_1 r)^\alpha \, d\mu_0 \le
  \mathrm{twiceSamplingMoment}(\alpha, q_1, \epsilon_0)$. -/
theorem twiceSampling_forward_moment_le_twiceSamplingMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ}
    (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1) {r : Ω → ℝ} {ε₀ : ℕ → ℝ}
    (hr_int1 : Integrable r μ₀) (hr1 : ∫ ω, r ω ∂μ₀ = 1)
    (hr_int : ∀ v ∈ Finset.Icc 2 α, Integrable (fun ω ↦ (r ω) ^ v) μ₀)
    (hr_le : ∀ v ∈ Finset.Icc 2 α, ∫ ω, (r ω) ^ v ∂μ₀ ≤ Real.exp (((v : ℝ) - 1) * ε₀ v)) :
    ∫ ω, ((1 - q₁) + q₁ * r ω) ^ α ∂μ₀ ≤ twiceSamplingMoment α q₁ ε₀ := by
  rw [integral_one_sub_add_mul_pow_eq μ₀ hα q₁ hr_int1 hr1 hr_int,
    twiceSamplingMoment_eq_regrouped hα]
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq1
  refine add_le_add le_rfl (Finset.sum_le_sum fun v hv ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hr_le v hv) (by positivity)

/-- **Forward twice-sampling Rényi divergence bound**: under the hypotheses of
`twiceSampling_forward_moment_le_twiceSamplingMoment`, if $r(\omega) \ge 0$ everywhere, then
$(\alpha - 1)^{-1} \log \int ((1 - q_1) + q_1 r)^\alpha \, d\mu_0 \le
  \mathrm{twiceSamplingBound}(\alpha, q_1, \epsilon_0)$. -/
theorem twiceSampling_forward_rdp_le_twiceSamplingBound {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ}
    (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1) {r : Ω → ℝ} {ε₀ : ℕ → ℝ}
    (hr_nonneg : ∀ ω, 0 ≤ r ω) (hr_int1 : Integrable r μ₀) (hr1 : ∫ ω, r ω ∂μ₀ = 1)
    (hr_int : ∀ v ∈ Finset.Icc 2 α, Integrable (fun ω ↦ (r ω) ^ v) μ₀)
    (hr_le : ∀ v ∈ Finset.Icc 2 α, ∫ ω, (r ω) ^ v ∂μ₀ ≤ Real.exp (((v : ℝ) - 1) * ε₀ v)) :
    ((α : ℝ) - 1)⁻¹ * Real.log (∫ ω, ((1 - q₁) + q₁ * r ω) ^ α ∂μ₀) ≤
      twiceSamplingBound α q₁ ε₀ := by
  unfold twiceSamplingBound
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq1
  have h_int_pos : 0 < ∫ ω, ((1 - q₁) + q₁ * r ω) ^ α ∂μ₀ := by
    rw [integral_one_sub_add_mul_pow_eq μ₀ hα q₁ hr_int1 hr1 hr_int]
    have hsum_nonneg : 0 ≤ ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * (∫ ω, (r ω) ^ v ∂μ₀) :=
      Finset.sum_nonneg fun v _ ↦
        mul_nonneg (by positivity)
          (integral_nonneg (show (0 : Ω → ℝ) ≤ fun ω ↦ (r ω) ^ v from
            fun ω ↦ pow_nonneg (hr_nonneg ω) v))
    rcases lt_or_eq_of_le hq1 with hlt | rfl
    · have h1q_pos : 0 < (1 - q₁) ^ α := pow_pos (sub_pos.mpr hlt) α
      have hterm1 : 0 ≤ (α : ℝ) * (1 - q₁) ^ (α - 1) * q₁ := by positivity
      linarith
    · have hα_mem : α ∈ Finset.Icc 2 α := Finset.mem_Icc.mpr ⟨hα, le_rfl⟩
      have h_single := Finset.single_le_sum
        (f := fun v ↦ (Nat.choose α v : ℝ) * (1 - (1 : ℝ)) ^ (α - v) * (1 : ℝ) ^ v *
          (∫ ω, (r ω) ^ v ∂μ₀))
        (fun v _ ↦ mul_nonneg (by positivity)
          (integral_nonneg (show (0 : Ω → ℝ) ≤ fun ω ↦ (r ω) ^ v from
            fun ω ↦ pow_nonneg (hr_nonneg ω) v))) hα_mem
      have h_jensen : 1 ≤ ∫ ω, (r ω) ^ α ∂μ₀ := by
        have hj := ConvexOn.map_integral_le (convexOn_pow α) (continuousOn_pow α) isClosed_Ici
          (Filter.Eventually.of_forall hr_nonneg) hr_int1 (hr_int α hα_mem)
        simpa [hr1] using hj
      have h_last : 1 ≤ (Nat.choose α α : ℝ) * (1 - (1 : ℝ)) ^ (α - α) * (1 : ℝ) ^ α *
          (∫ ω, (r ω) ^ α ∂μ₀) := by simpa using h_jensen
      have h0 : 0 ≤ (1 - (1 : ℝ)) ^ α + (α : ℝ) * (1 - (1 : ℝ)) ^ (α - 1) * 1 := by positivity
      linarith
  have h1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log h_int_pos
      (twiceSampling_forward_moment_le_twiceSamplingMoment μ₀ hα hq0 hq1 hr_int1 hr1 hr_int hr_le))
    (by positivity)

/-- **Reverse twice-sampling decomposition moment bound**: if $\mu_0$ is a probability measure,
$\int r \, d\mu_0 = 1$, all odd centered moments $\int (r - 1)^j \, d\mu_0$ ($j \le \alpha$ odd)
are non-negative, and both the forward moments $\int r^v \, d\mu_0$ and reverse moments $M_1(v)$
are bounded by $\exp((v - 1) \epsilon_0(v))$ for $v \in [2, \alpha]$ (with $M_1(0) = M_1(1) = 1$),
then the decomposed reverse mixture moment satisfies
$\sum_{v=0}^\alpha \binom{\alpha}{v} (1 - q_1)^{\alpha - v} q_1^v
  (q_1 M_1(v) + (1 - q_1) \int (2 - r)^v \, d\mu_0) \le
  \mathrm{twiceSamplingMoment}(\alpha, q_1, \epsilon_0)$. -/
theorem twiceSampling_reverse_moment_le_twiceSamplingMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀] {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ}
    (hq0 : 0 ≤ q₁) (hq1 : q₁ ≤ 1) {r : Ω → ℝ} {M₁ ε₀ : ℕ → ℝ}
    (hM0 : M₁ 0 = 1) (hM1 : M₁ 1 = 1) (hr_int1 : Integrable r μ₀) (hr1 : ∫ ω, r ω ∂μ₀ = 1)
    (hr_int : ∀ v ∈ Finset.Icc 2 α, Integrable (fun ω ↦ (r ω) ^ v) μ₀)
    (h_int_odd : ∀ j ∈ (Finset.range (α + 1)).filter Odd,
      Integrable (fun ω ↦ (r ω - 1) ^ j) μ₀)
    (h_odd_nonneg : ∀ j ∈ (Finset.range (α + 1)).filter Odd, 0 ≤ ∫ ω, (r ω - 1) ^ j ∂μ₀)
    (hr_le : ∀ v ∈ Finset.Icc 2 α, ∫ ω, (r ω) ^ v ∂μ₀ ≤ Real.exp (((v : ℝ) - 1) * ε₀ v))
    (hM_le : ∀ v ∈ Finset.Icc 2 α, M₁ v ≤ Real.exp (((v : ℝ) - 1) * ε₀ v)) :
    ∑ v ∈ Finset.range (α + 1),
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          (q₁ * M₁ v + (1 - q₁) * ∫ ω, (2 - r ω) ^ v ∂μ₀) ≤
      twiceSamplingMoment α q₁ ε₀ := by
  have h1q : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq1
  have hrange0 : Finset.range (α + 1) = insert 0 (insert 1 (Finset.Icc 2 α)) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange0, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    twiceSamplingMoment_eq_regrouped hα]
  have hv0 : (Nat.choose α 0 : ℝ) * (1 - q₁) ^ (α - 0) * q₁ ^ 0 *
      (q₁ * M₁ 0 + (1 - q₁) * ∫ ω, (2 - r ω) ^ 0 ∂μ₀) = (1 - q₁) ^ α := by
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, one_mul, hM0,
      integral_const, probReal_univ, smul_eq_mul]; ring
  have hv1 : (Nat.choose α 1 : ℝ) * (1 - q₁) ^ (α - 1) * q₁ ^ 1 *
      (q₁ * M₁ 1 + (1 - q₁) * ∫ ω, (2 - r ω) ^ 1 ∂μ₀) =
      (α : ℝ) * (1 - q₁) ^ (α - 1) * q₁ := by
    have hint2 : ∫ ω, (2 - r ω) ^ 1 ∂μ₀ = 1 := by
      simp only [pow_one]
      rw [integral_sub (integrable_const (2 : ℝ)) hr_int1, integral_const, probReal_univ,
        smul_eq_mul, one_mul, hr1]; ring
    rw [Nat.choose_one_right, pow_one, hM1, hint2]; ring
  rw [hv0, hv1, ← add_assoc]
  refine add_le_add le_rfl (Finset.sum_le_sum fun v hv ↦ ?_)
  have hv_le_α : v ≤ α := (Finset.mem_Icc.mp hv).2
  have hsub_filter : (Finset.range (v + 1)).filter Odd ⊆ (Finset.range (α + 1)).filter Odd :=
    Finset.filter_subset_filter Odd (Finset.range_mono (Nat.add_le_add_right hv_le_α 1))
  have hrefl : ∫ ω, (2 - r ω) ^ v ∂μ₀ ≤ ∫ ω, (r ω) ^ v ∂μ₀ :=
    integral_two_sub_pow_le_integral_pow μ₀ r v (hr_int v hv)
      (fun j hj ↦ h_int_odd j (hsub_filter hj)) (fun j hj ↦ h_odd_nonneg j (hsub_filter hj))
  have hcomb : q₁ * M₁ v + (1 - q₁) * ∫ ω, (2 - r ω) ^ v ∂μ₀ ≤
      Real.exp (((v : ℝ) - 1) * ε₀ v) := by
    calc q₁ * M₁ v + (1 - q₁) * ∫ ω, (2 - r ω) ^ v ∂μ₀
        ≤ q₁ * Real.exp (((v : ℝ) - 1) * ε₀ v) + (1 - q₁) * Real.exp (((v : ℝ) - 1) * ε₀ v) :=
          add_le_add (mul_le_mul_of_nonneg_left (hM_le v hv) hq0)
            (mul_le_mul_of_nonneg_left (hrefl.trans (hr_le v hv)) h1q)
      _ = Real.exp (((v : ℝ) - 1) * ε₀ v) := by ring
  exact mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- Concrete $(q_1, q_2)$-twice sampling Rényi differential privacy bound obtained by plugging
the $q_2$-coordinate-wise subsampled Gaussian bound `coordSamplingBound v d₀ q₂ σ c_inf` into
`twiceSamplingBound`. -/
def twiceSamplingCoordBound (α : ℕ) (d₀ q₁ q₂ σ c_inf : ℝ) : ℝ :=
  twiceSamplingBound α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ c_inf)

theorem twiceSamplingCoordBound_def (α : ℕ) (d₀ q₁ q₂ σ c_inf : ℝ) :
    twiceSamplingCoordBound α d₀ q₁ q₂ σ c_inf =
      twiceSamplingBound α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ c_inf) := by rfl

/-- Double binomial composition identity: composing an outer $q_1$-binomial sum of order $\alpha$
with an inner $q_2$-binomial sum of order $v$ produces a single $(q_1 q_2)$-binomial sum of order
$\alpha$. -/
theorem sum_binomial_comp_binomial (α : ℕ) (q₁ q₂ : ℝ) (g : ℕ → ℝ) :
    ∑ v ∈ Finset.range (α + 1),
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          (∑ l ∈ Finset.range (v + 1),
            (Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l * g l) =
      ∑ l ∈ Finset.range (α + 1),
        (Nat.choose α l : ℝ) * (1 - q₁ * q₂) ^ (α - l) * (q₁ * q₂) ^ l * g l := by
  have hext : ∀ v ∈ Finset.range (α + 1),
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        (∑ l ∈ Finset.range (v + 1), (Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l * g l) =
      ∑ l ∈ Finset.range (α + 1),
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          ((Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l * g l) := by
    intro v hv; rw [Finset.mem_range] at hv; rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_subset (Finset.range_mono (by omega : v + 1 ≤ α + 1)) fun l _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : v < l)]; simp
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hsub : Finset.Icc l α ⊆ Finset.range (α + 1) := fun v hv ↦ by
    rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hsub]
  · have hbij : ∑ v ∈ Finset.Icc l α,
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          ((Nat.choose v l : ℝ) * (1 - q₂) ^ (v - l) * q₂ ^ l * g l) =
      ∑ k ∈ Finset.range (α - l + 1),
        (Nat.choose α (l + k) : ℝ) * (1 - q₁) ^ (α - (l + k)) * q₁ ^ (l + k) *
          ((Nat.choose (l + k) l : ℝ) * (1 - q₂) ^ k * q₂ ^ l * g l) := by
      refine Finset.sum_bij (fun v _ ↦ v - l) ?_ ?_ ?_ ?_
      · intro v hv; rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega
      · intro v₁ hv₁ v₂ hv₂ h; rw [Finset.mem_Icc] at hv₁ hv₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨l + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left l k⟩
      · intro v hv; rw [Finset.mem_Icc] at hv; rw [Nat.add_sub_of_le hv.1]
    rw [hbij]
    have hterm : ∀ k ∈ Finset.range (α - l + 1),
        (Nat.choose α (l + k) : ℝ) * (1 - q₁) ^ (α - (l + k)) * q₁ ^ (l + k) *
          ((Nat.choose (l + k) l : ℝ) * (1 - q₂) ^ k * q₂ ^ l * g l) =
        ((Nat.choose α l : ℝ) * (q₁ * q₂) ^ l * g l) *
          ((q₁ * (1 - q₂)) ^ k * (1 - q₁) ^ ((α - l) - k) * (Nat.choose (α - l) k : ℝ)) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hchoose_nat := Nat.choose_mul (n := α) (Nat.le_add_right l k)
      rw [Nat.add_sub_cancel_left] at hchoose_nat
      have hchoose : (Nat.choose α (l + k) : ℝ) * (Nat.choose (l + k) l : ℝ) =
          (Nat.choose α l : ℝ) * (Nat.choose (α - l) k : ℝ) := by exact_mod_cast hchoose_nat
      have hsub_eq : α - (l + k) = (α - l) - k := by omega
      rw [hsub_eq, pow_add q₁ l k, mul_pow q₁ q₂ l, mul_pow q₁ (1 - q₂) k]
      linear_combination ((1 - q₁) ^ (α - l - k) * q₁ ^ l * q₁ ^ k *
        (1 - q₂) ^ k * q₂ ^ l * g l) * hchoose
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
    have hbase : q₁ * (1 - q₂) + (1 - q₁) = 1 - q₁ * q₂ := by ring
    rw [hbase]; ring
  · intro v _ hnot; rw [Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with hlt | hgt
    · rw [Nat.choose_eq_zero_of_lt (by omega : v < l)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : α < v)]; simp

/-- Composing an outer $q_1$-binomial sum of `subsampledGaussianMoment v q₂ σ c_inf` over
$v \in \{0, \dots, \alpha\}$ yields `subsampledGaussianMoment α (q₁ * q₂) σ c_inf`. -/
theorem sum_binomial_subsampledGaussianMoment (α : ℕ) (q₁ q₂ σ c_inf : ℝ) :
    ∑ v ∈ Finset.range (α + 1),
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * subsampledGaussianMoment v q₂ σ c_inf =
      subsampledGaussianMoment α (q₁ * q₂) σ c_inf := by
  simp_rw [subsampledGaussianMoment_eq_sum_range]
  exact sum_binomial_comp_binomial α q₁ q₂
    (fun l ↦ Real.exp ((l : ℝ) * ((l : ℝ) - 1) * c_inf ^ 2 / (2 * σ ^ 2)))

/-- Expressing `twiceSamplingMoment α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ c_inf)` as the
$q_1$-binomial expectation of `(subsampledGaussianMoment v q₂ σ c_inf) ^ d₀`. -/
theorem twiceSamplingMoment_coordSamplingBound_eq_sum_rpow {α : ℕ} (hα : 2 ≤ α)
    (d₀ q₁ : ℝ) {q₂ : ℝ} (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (σ c_inf : ℝ) :
    twiceSamplingMoment α q₁ (fun v ↦ coordSamplingBound v d₀ q₂ σ c_inf) =
      ∑ v ∈ Finset.range (α + 1),
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          (subsampledGaussianMoment v q₂ σ c_inf) ^ d₀ := by
  have hrange0 : Finset.range (α + 1) = insert 0 (insert 1 (Finset.Icc 2 α)) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [twiceSamplingMoment_eq_regrouped hα, hrange0,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hm0 : subsampledGaussianMoment 0 q₂ σ c_inf = 1 := by
    simp [subsampledGaussianMoment_eq_sum_range]
  have hm1 : subsampledGaussianMoment 1 q₂ σ c_inf = 1 := by
    rw [subsampledGaussianMoment_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hm0, hm1, Real.one_rpow]
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, mul_one, one_mul,
    Nat.choose_one_right, pow_one, ← add_assoc]
  congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_Icc] at hv
  have hv1_ne : (v : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
    linarith
  have hm_pos := subsampledGaussianMoment_pos hv.1 hq₂0 hq₂1 σ c_inf
  congr 1; rw [coordSamplingBound_def, Real.rpow_def_of_pos hm_pos]
  congr 1; field_simp [hv1_ne]

/-- **Reduction of $(q_1, q_2)$-twice sampling to rate-$(q_1 q_2)$ subsampled Gaussian at
$d_0 = 1$**: when $d_0 = 1$, `twiceSamplingCoordBound α 1 q₁ q₂ σ c_inf` coincides with
`coordSamplingBound α 1 (q₁ * q₂) σ c_inf`. -/
theorem twiceSamplingCoordBound_one_eq_coordSamplingBound_mul {α : ℕ} (hα : 2 ≤ α)
    (q₁ : ℝ) {q₂ : ℝ} (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (σ c_inf : ℝ) :
    twiceSamplingCoordBound α 1 q₁ q₂ σ c_inf = coordSamplingBound α 1 (q₁ * q₂) σ c_inf := by
  rw [twiceSamplingCoordBound_def, twiceSamplingBound_def, coordSamplingBound_def, one_div,
    twiceSamplingMoment_coordSamplingBound_eq_sum_rpow hα 1 q₁ hq₂0 hq₂1 σ c_inf]
  simp_rw [Real.rpow_one]; rw [sum_binomial_subsampledGaussianMoment]

/-- **Comparison between $(q_1, q_2)$-twice sampling and rate-$(q_1 q_2)$ coordinate-wise sampling**
for $d_0 \ge 1$: coordinate-wise sampling with combined rate $q = q_1 q_2$ has Rényi divergence
bound at most the $(q_1, q_2)$-twice sampling bound
`coordSamplingBound α d₀ (q₁ * q₂) σ c_inf ≤ twiceSamplingCoordBound α d₀ q₁ q₂ σ c_inf`. -/
theorem coordSamplingBound_mul_le_twiceSamplingCoordBound {α : ℕ} (hα : 2 ≤ α)
    {d₀ q₁ q₂ : ℝ} (hd₀ : 1 ≤ d₀) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) (σ c_inf : ℝ) :
    coordSamplingBound α d₀ (q₁ * q₂) σ c_inf ≤ twiceSamplingCoordBound α d₀ q₁ q₂ σ c_inf := by
  have h1q₁ : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq₁1
  let p : ℕ → ℝ := fun v ↦ (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v
  let a : ℕ → ℝ := fun v ↦ subsampledGaussianMoment v q₂ σ c_inf
  have hp_nonneg : ∀ v ∈ Finset.range (α + 1), 0 ≤ p v := fun v _ ↦ by dsimp [p]; positivity
  have hp_sum : ∑ v ∈ Finset.range (α + 1), p v = 1 := sum_binomial_weights_twice α q₁
  have ha_nonneg : ∀ v ∈ Finset.range (α + 1), 0 ≤ a v := by
    intro v _
    rcases v with _ | _ | v
    · simp [a, subsampledGaussianMoment_eq_sum_range]
    · rw [show a 1 = 1 by
        dsimp [a]; rw [subsampledGaussianMoment_eq_sum_range, Finset.sum_range_succ,
          Finset.sum_range_one]; simp]
      exact zero_le_one
    · exact (subsampledGaussianMoment_pos (by omega) hq₂0 hq₂1 σ c_inf).le
  have h_jensen := (convexOn_rpow hd₀).map_sum_le hp_nonneg hp_sum ha_nonneg
  simp only [smul_eq_mul] at h_jensen
  rw [sum_binomial_subsampledGaussianMoment,
    ← twiceSamplingMoment_coordSamplingBound_eq_sum_rpow hα d₀ q₁ hq₂0 hq₂1 σ c_inf] at h_jensen
  have hm_mul_pos : 0 < subsampledGaussianMoment α (q₁ * q₂) σ c_inf :=
    subsampledGaussianMoment_pos hα (mul_nonneg hq₁0 hq₂0) (by nlinarith) σ c_inf
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hm_mul_pos d₀) h_jensen
  rw [Real.log_rpow hm_mul_pos] at hlog
  have h1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ((α : ℝ) - 1)⁻¹)
  rw [twiceSamplingCoordBound_def, twiceSamplingBound_def, coordSamplingBound_def]
  exact (le_of_eq (by ring)).trans hmul

/-! ### Part 3: Asymptotic Privacy Improvement from Twice Sampling (Corollary 5.5) -/

/-- Large-$d_0$ asymptotic twice-sampling Rényi moment sum
$(1 - q_1)^\alpha + \sum_{v=1}^\alpha \binom{\alpha}{v} (1 - q_1)^{\alpha - v} q_1^v
  \exp(v (v - 1) q_2^2 \tau)$. -/
def twiceSamplingAsympMoment (α : ℕ) (q₁ q₂ τ : ℝ) : ℝ :=
  (1 - q₁) ^ α + ∑ v ∈ Finset.Icc 1 α,
    (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
      Real.exp ((v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ)

theorem twiceSamplingAsympMoment_def (α : ℕ) (q₁ q₂ τ : ℝ) :
    twiceSamplingAsympMoment α q₁ q₂ τ = (1 - q₁) ^ α + ∑ v ∈ Finset.Icc 1 α,
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        Real.exp ((v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ) := by rfl

/-- Large-$d_0$ asymptotic twice-sampling Rényi differential privacy bound
$(\alpha - 1)^{-1} \log(\mathrm{twiceSamplingAsympMoment}(\alpha, q_1, q_2, \tau))$. -/
def twiceSamplingAsympBound (α : ℕ) (q₁ q₂ τ : ℝ) : ℝ :=
  ((α : ℝ) - 1)⁻¹ * Real.log (twiceSamplingAsympMoment α q₁ q₂ τ)

theorem twiceSamplingAsympBound_def (α : ℕ) (q₁ q₂ τ : ℝ) :
    twiceSamplingAsympBound α q₁ q₂ τ =
      ((α : ℝ) - 1)⁻¹ * Real.log (twiceSamplingAsympMoment α q₁ q₂ τ) := by rfl

/-- `twiceSamplingAsympMoment` equals `twiceSamplingMoment` evaluated at the asymptotic inner
coordinate-sampling RDP schedule $\epsilon_0(v) = v q_2^2 \tau$. -/
theorem twiceSamplingAsympMoment_eq_twiceSamplingMoment (α : ℕ) (q₁ q₂ τ : ℝ) :
    twiceSamplingAsympMoment α q₁ q₂ τ =
      twiceSamplingMoment α q₁ (fun v ↦ (v : ℝ) * q₂ ^ 2 * τ) := by
  unfold twiceSamplingAsympMoment twiceSamplingMoment
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 2; ring

/-- `twiceSamplingAsympBound` equals `twiceSamplingBound` evaluated at the asymptotic inner
coordinate-sampling RDP schedule $\epsilon_0(v) = v q_2^2 \tau$. -/
theorem twiceSamplingAsympBound_eq_twiceSamplingBound (α : ℕ) (q₁ q₂ τ : ℝ) :
    twiceSamplingAsympBound α q₁ q₂ τ =
      twiceSamplingBound α q₁ (fun v ↦ (v : ℝ) * q₂ ^ 2 * τ) := by
  unfold twiceSamplingAsympBound twiceSamplingBound
  rw [twiceSamplingAsympMoment_eq_twiceSamplingMoment]

/-- `twiceSamplingAsympBound α q₁ q₂ τ` coincides with the $d_0 = 1$ coordinate-sampling bound
`coordSamplingTauBound α q₁ (q₂ ^ 2 * τ) 1`. -/
theorem twiceSamplingAsympBound_eq_coordSamplingTauBound_one (α : ℕ) (q₁ q₂ τ : ℝ) :
    twiceSamplingAsympBound α q₁ q₂ τ = coordSamplingTauBound α q₁ (q₂ ^ 2 * τ) 1 := by
  rw [twiceSamplingAsympBound_def, twiceSamplingAsympMoment_def, coordSamplingTauBound_def, one_div]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 1; congr 1; ring

/-- Centered representation of `twiceSamplingAsympMoment` for $\alpha \ge 2$:
$\mathrm{twiceSamplingAsympMoment}(\alpha, q_1, q_2, \tau) =
1 + \sum_{v=2}^\alpha \binom{\alpha}{v} (1 - q_1)^{\alpha - v} q_1^v
  (\exp(v (v - 1) q_2^2 \tau) - 1)$. -/
theorem twiceSamplingAsympMoment_eq_one_add {α : ℕ} (hα : 2 ≤ α) (q₁ q₂ τ : ℝ) :
    twiceSamplingAsympMoment α q₁ q₂ τ = 1 + ∑ v ∈ Finset.Icc 2 α,
      (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
        (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ) - 1) := by
  rw [twiceSamplingAsympMoment_eq_twiceSamplingMoment, twiceSamplingMoment_eq_one_add hα]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 3; ring

/-- For $\alpha \ge 2$, $0 \le q_1 \le 1$, and $\tau \ge 0$,
`1 ≤ twiceSamplingAsympMoment α q₁ q₂ τ`. -/
theorem twiceSamplingAsympMoment_ge_one {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ} (hq₁0 : 0 ≤ q₁)
    (hq₁1 : q₁ ≤ 1) (q₂ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    1 ≤ twiceSamplingAsympMoment α q₁ q₂ τ := by
  rw [twiceSamplingAsympMoment_eq_twiceSamplingMoment]
  exact twiceSamplingMoment_ge_one hα hq₁0 hq₁1 fun v _ ↦ by positivity

/-- For $\alpha \ge 2$, $0 \le q_1 \le 1$, and $\tau \ge 0$,
`0 ≤ twiceSamplingAsympBound α q₁ q₂ τ`. -/
theorem twiceSamplingAsympBound_nonneg {α : ℕ} (hα : 2 ≤ α) {q₁ : ℝ} (hq₁0 : 0 ≤ q₁)
    (hq₁1 : q₁ ≤ 1) (q₂ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ twiceSamplingAsympBound α q₁ q₂ τ := by
  rw [twiceSamplingAsympBound_eq_twiceSamplingBound]
  exact twiceSamplingBound_nonneg hα hq₁0 hq₁1 fun v _ ↦ by positivity

/-- **Asymptotic convergence of the twice-sampling RDP bound as $d_0 \to \infty$**: as $d_0 \to
\infty$, `twiceSamplingBound α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀)` converges to
`twiceSamplingAsympBound α q₁ q₂ τ`. -/
theorem tendsto_twiceSampling_coordSamplingTauBound_atTop {α : ℕ} (hα : 2 ≤ α)
    {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (q₂ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun d₀ : ℝ ↦ twiceSamplingBound α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀))
      atTop (nhds (twiceSamplingAsympBound α q₁ q₂ τ)) := by
  have h_term : ∀ v ∈ Finset.Icc 1 α,
      Tendsto (fun d₀ : ℝ ↦ (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          Real.exp (((v : ℝ) - 1) * coordSamplingTauBound v q₂ τ d₀))
        atTop (nhds ((Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          Real.exp ((v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ))) := by
    intro v hv; rw [Finset.mem_Icc] at hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv2
    · simp
    · have h_mul := (tendsto_coordSamplingTauBound_atTop (by omega : 2 ≤ v) q₂ τ).const_mul
        ((v : ℝ) - 1)
      have h_eq : ((v : ℝ) - 1) * ((v : ℝ) * q₂ ^ 2 * τ) =
          (v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ := by ring
      rw [h_eq] at h_mul
      exact (Real.continuous_exp.tendsto _).comp h_mul |>.const_mul _
  have h_moment : Tendsto
      (fun d₀ : ℝ ↦ twiceSamplingMoment α q₁ (fun v ↦ coordSamplingTauBound v q₂ τ d₀))
      atTop (nhds (twiceSamplingAsympMoment α q₁ q₂ τ)) :=
    tendsto_const_nhds.add (tendsto_sum _ h_term)
  have h_pos := lt_of_lt_of_le zero_lt_one (twiceSamplingAsympMoment_ge_one hα hq₁0 hq₁1 q₂ hτ)
  exact (h_moment.log h_pos.ne').const_mul (((α : ℝ) - 1)⁻¹)

/-- Secant inequality $e^x - 1 \le 2 x$ for $x \in [0, 1]$. -/
theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h16 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hexp16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hmul := mul_le_mul_of_nonneg_right h16 (Real.exp_pos (1 / 6 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hle := pow_le_pow_left₀ (Real.exp_pos (1 / 6 : ℝ)).le hexp16 6
    have h65 : (6 / 5 : ℝ) ^ 6 ≤ 3 := by norm_num
    rw [hpow] at hle; exact hle.trans h65
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  nlinarith

/-- **Logarithmic small-$(q_1, q_2)$ upper bound on `twiceSamplingAsympBound`**: when
$\alpha (\alpha - 1) q_2^2 \tau \le 1$,
$\mathrm{twiceSamplingAsympBound}(\alpha, q_1, q_2, \tau) \le
  \frac{1}{\alpha - 1} \log(1 + 2 \alpha (\alpha - 1) q_1^2 q_2^2 \tau)$. -/
theorem twiceSamplingAsympBound_le_log_two_mul {α : ℕ} (hα : 2 ≤ α)
    {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (q₂ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hq₂_small : (α : ℝ) * ((α : ℝ) - 1) * q₂ ^ 2 * τ ≤ 1) :
    twiceSamplingAsympBound α q₁ q₂ τ ≤
      ((α : ℝ) - 1)⁻¹ * Real.log (1 + 2 * (α : ℝ) * ((α : ℝ) - 1) * q₁ ^ 2 * q₂ ^ 2 * τ) := by
  unfold twiceSamplingAsympBound
  have h1q₁ : 0 ≤ 1 - q₁ := sub_nonneg.mpr hq₁1
  have h_pos := lt_of_lt_of_le zero_lt_one (twiceSamplingAsympMoment_ge_one hα hq₁0 hq₁1 q₂ hτ)
  have h_moment_le : twiceSamplingAsympMoment α q₁ q₂ τ ≤
      1 + 2 * (α : ℝ) * ((α : ℝ) - 1) * q₁ ^ 2 * q₂ ^ 2 * τ := by
    rw [twiceSamplingAsympMoment_eq_one_add hα]
    have h_sum_le : ∑ v ∈ Finset.Icc 2 α,
        (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v *
          (Real.exp ((v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ) - 1) ≤
      ∑ v ∈ Finset.Icc 2 α, (2 * q₂ ^ 2 * τ) *
        ((Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v * ((v : ℝ) * ((v : ℝ) - 1))) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [Finset.mem_Icc] at hv
      have hv_ge : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
      have hv_le : (v : ℝ) ≤ (α : ℝ) := by exact_mod_cast hv.2
      have hv1_nonneg : 0 ≤ (v : ℝ) - 1 := by linarith
      have hv_fall_le : (v : ℝ) * ((v : ℝ) - 1) ≤ (α : ℝ) * ((α : ℝ) - 1) :=
        mul_le_mul hv_le (by linarith) hv1_nonneg (by linarith)
      have hqτ : 0 ≤ q₂ ^ 2 * τ := mul_nonneg (sq_nonneg q₂) hτ
      have hx0 : 0 ≤ (v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ := by positivity
      have hx1 : (v : ℝ) * ((v : ℝ) - 1) * q₂ ^ 2 * τ ≤ 1 := by nlinarith
      have hexp := exp_sub_one_le_two_mul hx0 hx1
      have hmul := mul_le_mul_of_nonneg_left hexp
        (by positivity : 0 ≤ (Nat.choose α v : ℝ) * (1 - q₁) ^ (α - v) * q₁ ^ v)
      linarith
    rw [← Finset.mul_sum, sum_binomial_falling_two hα q₁] at h_sum_le; linarith
  have h1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast (by omega : 1 ≤ α)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log h_pos h_moment_le) (by positivity)

/-- **Linear $O(\alpha (q_1 q_2)^2 \tau)$ small-$(q_1, q_2)$ upper bound on
`twiceSamplingAsympBound`**: when $\alpha (\alpha - 1) q_2^2 \tau \le 1$,
$\mathrm{twiceSamplingAsympBound}(\alpha, q_1, q_2, \tau) \le 2 \alpha (q_1 q_2)^2 \tau$. -/
theorem twiceSamplingAsympBound_le_two_mul {α : ℕ} (hα : 2 ≤ α)
    {q₁ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (q₂ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hq₂_small : (α : ℝ) * ((α : ℝ) - 1) * q₂ ^ 2 * τ ≤ 1) :
    twiceSamplingAsympBound α q₁ q₂ τ ≤ 2 * (α : ℝ) * (q₁ * q₂) ^ 2 * τ := by
  refine (twiceSamplingAsympBound_le_log_two_mul hα hq₁0 hq₁1 q₂ hτ hq₂_small).trans ?_
  have hα_ge : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hα1_pos : 0 < (α : ℝ) - 1 := by linarith
  set u : ℝ := 2 * (α : ℝ) * ((α : ℝ) - 1) * q₁ ^ 2 * q₂ ^ 2 * τ
  have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
  have hlog_le : Real.log (1 + u) ≤ u := by
    rw [Real.log_le_iff_le_exp (by positivity)]; linarith [Real.add_one_le_exp u]
  calc ((α : ℝ) - 1)⁻¹ * Real.log (1 + u)
      ≤ ((α : ℝ) - 1)⁻¹ * u := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hα1_pos.le)
    _ = 2 * (α : ℝ) * (q₁ * q₂) ^ 2 * τ := by dsimp [u]; field_simp [hα1_pos.ne']

/-! ### Part 4: Hybrid Clipping and Twice Sampling Noise Optimization (Theorem 5.6) -/

/-- The multi-subspace hybrid $\ell_2 \cap \ell_\infty$ sensitivity set
$\mathsf{S} = \{\bm{s} \in \mathbb{R}^d \mid \forall j \in \{1, \dots, m\},\;
  \sum_{l \in R_j} \langle \bm{s}, \bm{u}_l \rangle^2 \le c_{2,j}^2 \;\wedge\;
  \forall l \in R_j,\; |\langle \bm{s}, \bm{u}_l \rangle| \le c_{\infty, j}\}$
associated with an orthonormal basis $U$, subspace partition `blockOf : Fin d → Fin m`, and
per-subspace $\ell_2$ and $\ell_\infty$ clipping budgets $c_2, c_\infty : \mathrm{Fin}\;m \to
\mathbb{R}$. -/
def hybridL2LinfSensitivitySet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ c_inf : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { s | ∀ j : Fin m, (∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2 ≤ (c₂ j) ^ 2) ∧
      (∀ l ∈ blockIndices blockOf j, |⟪s, U l⟫| ≤ c_inf j) }

theorem hybridL2LinfSensitivitySet_def {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ c_inf : Fin m → ℝ) :
    hybridL2LinfSensitivitySet U blockOf c₂ c_inf =
      { s | ∀ j : Fin m, (∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2 ≤ (c₂ j) ^ 2) ∧
          (∀ l ∈ blockIndices blockOf j, |⟪s, U l⟫| ≤ c_inf j) } := by rfl

@[simp, grind =]
theorem mem_hybridL2LinfSensitivitySet_iff {d m : ℕ}
    {U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    {blockOf : Fin d → Fin m} {c₂ c_inf : Fin m → ℝ} {s : EuclideanSpace ℝ (Fin d)} :
    s ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf ↔
      ∀ j : Fin m, (∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2 ≤ (c₂ j) ^ 2) ∧
        (∀ l ∈ blockIndices blockOf j, |⟪s, U l⟫| ≤ c_inf j) := by rfl

/-- Every hybrid $\ell_2 \cap \ell_\infty$ sensitivity set is contained in the corresponding
hybrid $\ell_2$-clipping sensitivity set `hybridClippingSet U blockOf c₂`. -/
theorem hybridL2LinfSensitivitySet_subset_hybridClippingSet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ c_inf : Fin m → ℝ) :
    hybridL2LinfSensitivitySet U blockOf c₂ c_inf ⊆ hybridClippingSet U blockOf c₂ := by
  intro s hs; rw [mem_hybridClippingSet_iff]; exact fun j ↦ (hs j).1

/-- When $c_{\infty, j} \ge 0$ for all $j$, the zero vector belongs to
`hybridL2LinfSensitivitySet U blockOf c₂ c_inf`. -/
theorem zero_mem_hybridL2LinfSensitivitySet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) {c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 ≤ c_inf j) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf :=
  fun j ↦ ⟨by simp [sq_nonneg (c₂ j)], fun _ _ ↦ by simp [hc_inf j]⟩

theorem nonempty_hybridL2LinfSensitivitySet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ : Fin m → ℝ) {c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 ≤ c_inf j) :
    (hybridL2LinfSensitivitySet U blockOf c₂ c_inf).Nonempty :=
  ⟨0, zero_mem_hybridL2LinfSensitivitySet U blockOf c₂ hc_inf⟩

/-- Every hybrid $\ell_2 \cap \ell_\infty$ sensitivity set is bounded in $\mathbb{R}^d$. -/
theorem isBounded_hybridL2LinfSensitivitySet {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (c₂ c_inf : Fin m → ℝ) :
    Bornology.IsBounded (hybridL2LinfSensitivitySet U blockOf c₂ c_inf) :=
  (isBounded_hybridClippingSet U blockOf c₂).subset
    (hybridL2LinfSensitivitySet_subset_hybridClippingSet U blockOf c₂ c_inf)

/-- Multi-subspace coordinate-wise Rényi divergence sum
$\sum_{j=1}^m \sum_{l \in R_j} \mathsf{D}_v((1 - q_2)\mathcal{N}(0, \sigma_j^2) +
  q_2\mathcal{N}(\langle \bm{s}, \bm{u}_l \rangle, \sigma_j^2) \Vert \mathcal{N}(0, \sigma_j^2))$
under $q_2$-coordinate-wise Poisson sampling and per-subspace Gaussian noise $\sigma_j$. -/
def hybridCoordSamplingLoss {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (v : ℕ) (q₂ : ℝ) (σ : Fin m → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin m, ∑ l ∈ blockIndices blockOf j, subsampledGaussianRDP v q₂ (σ j) ⟪s, U l⟫

theorem hybridCoordSamplingLoss_def {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (v : ℕ) (q₂ : ℝ) (σ : Fin m → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    hybridCoordSamplingLoss U blockOf v q₂ σ s =
      ∑ j : Fin m, ∑ l ∈ blockIndices blockOf j, subsampledGaussianRDP v q₂ (σ j) ⟪s, U l⟫ := by
  rfl

@[simp, grind =]
theorem hybridCoordSamplingLoss_zero {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (v : ℕ) (q₂ : ℝ) (σ : Fin m → ℝ) :
    hybridCoordSamplingLoss U blockOf v q₂ σ 0 = 0 := by simp [hybridCoordSamplingLoss]

@[simp, grind =]
theorem hybridCoordSamplingLoss_neg {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (v : ℕ) (q₂ : ℝ) (σ : Fin m → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    hybridCoordSamplingLoss U blockOf v q₂ σ (-s) = hybridCoordSamplingLoss U blockOf v q₂ σ s := by
  unfold hybridCoordSamplingLoss
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_neg_left, subsampledGaussianRDP_neg]

/-- Fiberwise equivalence expressing `hybridCoordSamplingLoss` as a flat sum over `l : Fin d`. -/
theorem hybridCoordSamplingLoss_eq_sum_fin {d m : ℕ}
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) (v : ℕ) (q₂ : ℝ) (σ : Fin m → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    hybridCoordSamplingLoss U blockOf v q₂ σ s =
      ∑ l : Fin d, subsampledGaussianRDP v q₂ (σ (blockOf l)) ⟪s, U l⟫ := by
  unfold hybridCoordSamplingLoss
  rw [← sum_over_blocks blockOf (fun l ↦ subsampledGaussianRDP v q₂ (σ (blockOf l)) ⟪s, U l⟫)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  rw [mem_blockIndices_iff.mp hl]

/-- Closed-form multi-subspace coordinate-wise sampling Rényi divergence bound
$\epsilon_0(v) = \sum_{j=1}^m \frac{d_{0,j}}{v - 1} \log\bigl((1 - q_2)^v +
  \sum_{l=1}^v \binom{v}{l} (1 - q_2)^{v - l} q_2^l \exp(l (l - 1) c_{\infty, j}^2 / (2 \sigma_j^2))
\bigr)$. -/
def hybridCoordSamplingBound {m : ℕ} (v : ℕ) (q₂ : ℝ) (d₀ c_inf σ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, coordSamplingBound v (d₀ j) q₂ (σ j) (c_inf j)

theorem hybridCoordSamplingBound_def {m : ℕ} (v : ℕ) (q₂ : ℝ) (d₀ c_inf σ : Fin m → ℝ) :
    hybridCoordSamplingBound v q₂ d₀ c_inf σ =
      ∑ j : Fin m, coordSamplingBound v (d₀ j) q₂ (σ j) (c_inf j) := by rfl

theorem hybridCoordSamplingBound_nonneg {m v : ℕ} (hv : 2 ≤ v) {q₂ : ℝ} (hq₂0 : 0 ≤ q₂)
    (hq₂1 : q₂ ≤ 1) {d₀ : Fin m → ℝ} (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j) (c_inf σ : Fin m → ℝ) :
    0 ≤ hybridCoordSamplingBound v q₂ d₀ c_inf σ := by
  unfold hybridCoordSamplingBound
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [coordSamplingBound_eq_mul_rdp]
  exact mul_nonneg (hd₀ j) (subsampledGaussianRDP_nonneg hv hq₂0 hq₂1 (σ j) (c_inf j))

/-- The combined hybrid clipping and $(q_1, q_2)$-twice sampling Rényi differential privacy bound
$(\alpha - 1)^{-1} \log\bigl((1 - q_1)^\alpha + \sum_{v=1}^\alpha \binom{\alpha}{v}
  (1 - q_1)^{\alpha - v} q_1^v \exp((v - 1) \epsilon_0(v))\bigr)$
with $\epsilon_0(v) = \mathrm{hybridCoordSamplingBound}(v, q_2, \bm{d}_0, \bm{c}_\infty,
\bm{\sigma})$. -/
def hybridTwiceSamplingBound {m : ℕ} (α : ℕ) (q₁ q₂ : ℝ) (d₀ c_inf σ : Fin m → ℝ) : ℝ :=
  twiceSamplingBound α q₁ (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf σ)

theorem hybridTwiceSamplingBound_def {m : ℕ} (α : ℕ) (q₁ q₂ : ℝ) (d₀ c_inf σ : Fin m → ℝ) :
    hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ =
      twiceSamplingBound α q₁ (fun v ↦ hybridCoordSamplingBound v q₂ d₀ c_inf σ) := by rfl

theorem hybridTwiceSamplingBound_nonneg {m α : ℕ} (hα : 2 ≤ α) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    {d₀ : Fin m → ℝ} (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j) (c_inf σ : Fin m → ℝ) :
    0 ≤ hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ :=
  twiceSamplingBound_nonneg hα hq₁0 hq₁1 fun _ hv ↦
    hybridCoordSamplingBound_nonneg (Finset.mem_Icc.mp hv).1 hq₂0 hq₂1 hd₀ c_inf σ

/-- Total Gaussian noise variance $\mathbb{E}[\|\tilde{\bm{e}}\|_2^2] = \sum_{j=1}^m r_j \sigma_j^2$
across $m$ orthogonal subspace blocks of ranks $r_1, \dots, r_m$. -/
def hybridTotalVariance {d m : ℕ} (blockOf : Fin d → Fin m) (σ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (blockRank blockOf j : ℝ) * (σ j) ^ 2

theorem hybridTotalVariance_def {d m : ℕ} (blockOf : Fin d → Fin m) (σ : Fin m → ℝ) :
    hybridTotalVariance blockOf σ = ∑ j : Fin m, (blockRank blockOf j : ℝ) * (σ j) ^ 2 := by rfl

theorem hybridTotalVariance_nonneg {d m : ℕ} (blockOf : Fin d → Fin m) (σ : Fin m → ℝ) :
    0 ≤ hybridTotalVariance blockOf σ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Summing the per-coordinate Gaussian noise variances $\sigma_{\mathrm{blockOf}(l)}^2$ over all
$l \in \{1, \dots, d\}$ equals `hybridTotalVariance blockOf σ`. -/
theorem sum_sigma_blockOf_sq_eq_hybridTotalVariance {d m : ℕ}
    (blockOf : Fin d → Fin m) (σ : Fin m → ℝ) :
    ∑ l : Fin d, (σ (blockOf l)) ^ 2 = hybridTotalVariance blockOf σ :=
  sum_const_block blockOf (fun j ↦ (σ j) ^ 2)

/-- **Multi-subspace coordinate-wise Rényi divergence bound under hybrid $\ell_2 \cap \ell_\infty$
clipping**: when $c_{2,j} = \sqrt{d_{0,j}} c_{\infty, j}$ with $d_{0,j} \ge 0$ and
$c_{\infty, j} > 0$, every sensitivity vector
$\bm{s} \in \mathrm{hybridL2LinfSensitivitySet}(U, \mathrm{blockOf}, \bm{c}_2, \bm{c}_\infty)$
satisfies
$\mathrm{hybridCoordSamplingLoss}(U, \mathrm{blockOf}, v, q_2, \bm{\sigma}, \bm{s}) \le
  \mathrm{hybridCoordSamplingBound}(v, q_2, \bm{d}_0, \bm{c}_\infty, \bm{\sigma})$. -/
theorem hybridCoordSamplingLoss_le_hybridCoordSamplingBound {d m v : ℕ} (hv : 2 ≤ v)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) {q₂ : ℝ} (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (σ : Fin m → ℝ) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf) :
    hybridCoordSamplingLoss U blockOf v q₂ σ s ≤ hybridCoordSamplingBound v q₂ d₀ c_inf σ := by
  unfold hybridCoordSamplingLoss hybridCoordSamplingBound
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases hs j with ⟨hl2, hlinf⟩
  have h_sec : ∑ l ∈ blockIndices blockOf j, subsampledGaussianRDP v q₂ (σ j) ⟪s, U l⟫ ≤
      ∑ l ∈ blockIndices blockOf j,
        (⟪s, U l⟫ ^ 2 / (c_inf j) ^ 2) * subsampledGaussianRDP v q₂ (σ j) (c_inf j) := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have h := subsampledGaussianRDP_le_secant hv hq₂0 hq₂1 (σ j)
      (p := 2) zero_lt_two le_rfl (hc_inf j) (hlinf l hl)
    simpa [Real.rpow_two, sq_abs] using h
  rw [← Finset.sum_mul, ← Finset.sum_div] at h_sec
  have hc2_sq : (c₂ j) ^ 2 = d₀ j * (c_inf j) ^ 2 := by
    rw [hc_rel j, mul_pow, Real.sq_sqrt (hd₀ j)]
  have h_div : (∑ l ∈ blockIndices blockOf j, ⟪s, U l⟫ ^ 2) / (c_inf j) ^ 2 ≤ d₀ j := by
    rw [div_le_iff₀ (sq_pos_of_pos (hc_inf j)), ← hc2_sq]; exact hl2
  rw [coordSamplingBound_eq_mul_rdp]
  exact h_sec.trans (mul_le_mul_of_nonneg_right h_div
    (subsampledGaussianRDP_nonneg hv hq₂0 hq₂1 (σ j) (c_inf j)))

/-- **Privacy guarantee and variance identity for hybrid clipping with twice sampling**: if a noise
parameter vector $\bm{\sigma} = (\sigma_1, \dots, \sigma_m)$ satisfies the optimization constraint
$\mathrm{hybridTwiceSamplingBound}(\alpha, q_1, q_2, \bm{d}_0, \bm{c}_\infty, \bm{\sigma}) \le
\epsilon$, then for every sensitivity vector
$\bm{s} \in \mathrm{hybridL2LinfSensitivitySet}(U, \mathrm{blockOf}, \bm{c}_2, \bm{c}_\infty)$,
the $(q_1, q_2)$-twice sampling RDP bound evaluated at the per-vector coordinate-sampling loss is at
most $\mathrm{hybridTwiceSamplingBound}(\alpha, q_1, q_2, \bm{d}_0, \bm{c}_\infty, \bm{\sigma}) \le
\epsilon$, and the total coordinate noise variance across $\mathbb{R}^d$ equals
$\sum_{j=1}^m r_j \sigma_j^2$. -/
theorem hybridTwiceSampling_rdp_of_feasible {d m α : ℕ} (hα : 2 ≤ α)
    (U : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (blockOf : Fin d → Fin m) {q₁ q₂ ε : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1)
    (σ : Fin m → ℝ) {d₀ c₂ c_inf : Fin m → ℝ}
    (hc_inf : ∀ j : Fin m, 0 < c_inf j) (hd₀ : ∀ j : Fin m, 0 ≤ d₀ j)
    (hc_rel : ∀ j : Fin m, c₂ j = Real.sqrt (d₀ j) * c_inf j)
    (h_feas : hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ ≤ ε)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ hybridL2LinfSensitivitySet U blockOf c₂ c_inf) :
    twiceSamplingBound α q₁ (fun v ↦ hybridCoordSamplingLoss U blockOf v q₂ σ s) ≤
        hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ ∧
      twiceSamplingBound α q₁ (fun v ↦ hybridCoordSamplingLoss U blockOf v q₂ σ s) ≤ ε ∧
      (∑ l : Fin d, (σ (blockOf l)) ^ 2 = hybridTotalVariance blockOf σ) := by
  have h_mono : twiceSamplingBound α q₁ (fun v ↦ hybridCoordSamplingLoss U blockOf v q₂ σ s) ≤
      hybridTwiceSamplingBound α q₁ q₂ d₀ c_inf σ :=
    twiceSamplingBound_mono_eps hα hq₁0 hq₁1 fun v hv ↦
      hybridCoordSamplingLoss_le_hybridCoordSamplingBound (Finset.mem_Icc.mp hv).1 U blockOf
        hq₂0 hq₂1 σ hc_inf hd₀ hc_rel hs
  exact ⟨h_mono, h_mono.trans h_feas, sum_sigma_blockOf_sq_eq_hybridTotalVariance blockOf σ⟩

/-- Concrete two-subspace partition of $\mathbb{R}^4$ into a rank-$2$ principal subspace
($l \in \{0, 1\}$) and a rank-$2$ residual subspace ($l \in \{2, 3\}$). -/
def twoSubspaceBlockOf (l : Fin 4) : Fin 2 := if l.val < 2 then 0 else 1

theorem twoSubspaceBlockOf_def (l : Fin 4) :
    twoSubspaceBlockOf l = if l.val < 2 then 0 else 1 := by rfl

theorem blockIndices_twoSubspaceBlockOf_zero : blockIndices twoSubspaceBlockOf 0 = {0, 1} := by
  ext l; rw [mem_blockIndices_iff]; fin_cases l <;> decide

theorem blockIndices_twoSubspaceBlockOf_one : blockIndices twoSubspaceBlockOf 1 = {2, 3} := by
  ext l; rw [mem_blockIndices_iff]; fin_cases l <;> decide

@[simp, grind =]
theorem blockRank_twoSubspaceBlockOf_zero : blockRank twoSubspaceBlockOf 0 = 2 := by
  rw [blockRank_def, blockIndices_twoSubspaceBlockOf_zero]; decide

@[simp, grind =]
theorem blockRank_twoSubspaceBlockOf_one : blockRank twoSubspaceBlockOf 1 = 2 := by
  rw [blockRank_def, blockIndices_twoSubspaceBlockOf_one]; decide

private theorem subsampledGaussianRDP_two_le_two_mul_sq_div {q σ c_inf : ℝ}
    (hσ : 0 < σ) (hc_le : c_inf ^ 2 ≤ σ ^ 2) :
    subsampledGaussianRDP 2 q σ c_inf ≤ (2 * q ^ 2 * c_inf ^ 2) * (1 / σ ^ 2) := by
  rw [subsampledGaussianRDP_def, subsampledGaussianMoment_eq_one_add (le_rfl : 2 ≤ 2)]
  have hIcc : Finset.Icc 2 2 = {2} := by ext v; simp
  rw [hIcc, Finset.sum_singleton]
  simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul, Nat.cast_ofNat]
  have harg : (2 : ℝ) * (2 - 1) * c_inf ^ 2 / (2 * σ ^ 2) = c_inf ^ 2 / σ ^ 2 := by ring
  rw [harg]
  have hx0 : 0 ≤ c_inf ^ 2 / σ ^ 2 := by positivity
  have hx1 : c_inf ^ 2 / σ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hσ)).mpr hc_le
  have hexp := exp_sub_one_le_two_mul hx0 hx1
  have hpos : 0 < 1 + q ^ 2 * (Real.exp (c_inf ^ 2 / σ ^ 2) - 1) := by
    have : 0 ≤ Real.exp (c_inf ^ 2 / σ ^ 2) - 1 := sub_nonneg.mpr (Real.one_le_exp hx0)
    positivity
  have h_le1 : 1 + q ^ 2 * (Real.exp (c_inf ^ 2 / σ ^ 2) - 1) ≤
      1 + (2 * q ^ 2 * c_inf ^ 2) * (1 / σ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg q)
    have h_eq : q ^ 2 * (2 * (c_inf ^ 2 / σ ^ 2)) = (2 * q ^ 2 * c_inf ^ 2) * (1 / σ ^ 2) := by
      ring
    linarith
  have h_pos2 : 0 < 1 + (2 * q ^ 2 * c_inf ^ 2) * (1 / σ ^ 2) := by positivity
  have hlog : Real.log (1 + q ^ 2 * (Real.exp (c_inf ^ 2 / σ ^ 2) - 1)) ≤
      (2 * q ^ 2 * c_inf ^ 2) * (1 / σ ^ 2) :=
    (Real.log_le_log hpos h_le1).trans ((Real.log_le_iff_le_exp h_pos2).mpr
      (by linarith [Real.add_one_le_exp ((2 * q ^ 2 * c_inf ^ 2) * (1 / σ ^ 2))]))
  linarith

/-- **Joint intended-domain non-vacuity and feasibility witness for Theorem 5.6**: on the
two-subspace decomposition of $\mathbb{R}^4$ (`twoSubspaceBlockOf`, $r_0 = r_1 = 2$) with parameters
$d_{0,0} = 1$, $d_{0,1} = 2$, $c_{\infty, 0} = 1$, $c_{\infty, 1} = 1 / 2$,
$c_{2, j} = \sqrt{d_{0, j}} c_{\infty, j}$, $q_1 = 1 / 10$, $q_2 = 1 / 2$, and $\alpha = 2$, the
sensitivity set `hybridL2LinfSensitivitySet` contains a vector with non-zero components in both
subspaces, and for every target privacy budget $\epsilon > 0$ there exists a positive noise vector
$\bm{\sigma} : \mathrm{Fin}\;2 \to \mathbb{R}$ ($\sigma_j > 0$) satisfying the hybrid
twice-sampling privacy constraint `hybridTwiceSamplingBound 2 (1 / 10) (1 / 2) d₀ c_inf σ ≤ ε`
together with all hypotheses of `hybridTwiceSampling_rdp_of_feasible`. -/
theorem exists_hybridTwiceSampling_feasible_nondegenerate
    (U : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) {ε : ℝ} (hε : 0 < ε) :
    let d₀ : Fin 2 → ℝ := ![1, 2]
    let c_inf : Fin 2 → ℝ := ![1, 1 / 2]
    let c₂ : Fin 2 → ℝ := fun j ↦ Real.sqrt (d₀ j) * c_inf j
    (∃ s ∈ hybridL2LinfSensitivitySet U twoSubspaceBlockOf c₂ c_inf,
      ⟪s, U 0⟫ ≠ 0 ∧ ⟪s, U 2⟫ ≠ 0) ∧
    (∃ σ : Fin 2 → ℝ, (∀ j : Fin 2, 0 < σ j) ∧
      hybridTwiceSamplingBound 2 (1 / 10) (1 / 2) d₀ c_inf σ ≤ ε ∧
      0 < hybridTotalVariance twoSubspaceBlockOf σ) := by
  intro d₀ c_inf c₂
  constructor
  · let s : EuclideanSpace ℝ (Fin 4) := (1 : ℝ) • U 0 + (1 / 2 : ℝ) • U 2
    have h00 : ⟪U 0, U 0⟫ = 1 := by simp
    have h01 : ⟪U 0, U 1⟫ = 0 := U.orthonormal.2 (by decide)
    have h02 : ⟪U 0, U 2⟫ = 0 := U.orthonormal.2 (by decide)
    have h03 : ⟪U 0, U 3⟫ = 0 := U.orthonormal.2 (by decide)
    have h20 : ⟪U 2, U 0⟫ = 0 := U.orthonormal.2 (by decide)
    have h21 : ⟪U 2, U 1⟫ = 0 := U.orthonormal.2 (by decide)
    have h22 : ⟪U 2, U 2⟫ = 1 := by simp
    have h23 : ⟪U 2, U 3⟫ = 0 := U.orthonormal.2 (by decide)
    have h0 : ⟪s, U 0⟫ = 1 := by
      dsimp [s]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h00, h20]; norm_num
    have h1 : ⟪s, U 1⟫ = 0 := by
      dsimp [s]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h01, h21]; norm_num
    have h2 : ⟪s, U 2⟫ = 1 / 2 := by
      dsimp [s]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h02, h22]; norm_num
    have h3 : ⟪s, U 3⟫ = 0 := by
      dsimp [s]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h03, h23]; norm_num
    refine ⟨s, ?_, by linarith, by linarith⟩
    rw [mem_hybridL2LinfSensitivitySet_iff]; intro j; fin_cases j
    · change (∑ l ∈ blockIndices twoSubspaceBlockOf 0, ⟪s, U l⟫ ^ 2 ≤ (c₂ 0) ^ 2) ∧
        ∀ l ∈ blockIndices twoSubspaceBlockOf 0, |⟪s, U l⟫| ≤ c_inf 0
      rw [blockIndices_twoSubspaceBlockOf_zero, Finset.sum_pair (by decide)]
      refine ⟨by dsimp [c₂, d₀, c_inf]; rw [h0, h1, Real.sqrt_one]; norm_num, fun l hl ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · dsimp [c_inf]; rw [h0]; norm_num
      · dsimp [c_inf]; rw [h1]; norm_num
    · change (∑ l ∈ blockIndices twoSubspaceBlockOf 1, ⟪s, U l⟫ ^ 2 ≤ (c₂ 1) ^ 2) ∧
        ∀ l ∈ blockIndices twoSubspaceBlockOf 1, |⟪s, U l⟫| ≤ c_inf 1
      rw [blockIndices_twoSubspaceBlockOf_one, Finset.sum_pair (by decide)]
      refine ⟨by dsimp [c₂, d₀, c_inf]; rw [h2, h3, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num, fun l hl ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · dsimp [c_inf]; rw [h2]; norm_num
      · dsimp [c_inf]; rw [h3]; norm_num
  · set σ₀ : ℝ := max 1 (Real.sqrt (1 / ε))
    have hσ₀_ge_one : 1 ≤ σ₀ := le_max_left 1 _
    have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le zero_lt_one hσ₀_ge_one
    have hσ₀_sq_ge : 1 / ε ≤ σ₀ ^ 2 := by
      have h1 : Real.sqrt (1 / ε) ≤ σ₀ := le_max_right 1 _
      have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / ε)]) h1
      rwa [Real.sq_sqrt (by positivity)] at h2
    refine ⟨fun _ ↦ σ₀, fun _ ↦ hσ₀_pos, ?_, ?_⟩
    · unfold hybridTwiceSamplingBound twiceSamplingBound
      rw [twiceSamplingMoment_eq_one_add (le_rfl : 2 ≤ 2)]
      have hIcc : Finset.Icc 2 2 = {2} := by ext v; simp
      rw [hIcc, Finset.sum_singleton]
      simp only [Nat.choose_self, Nat.cast_one, tsub_self, pow_zero, mul_one, one_mul,
        Nat.cast_ofNat]
      have h_coord0 : subsampledGaussianRDP 2 (1 / 2) σ₀ 1 ≤ (1 / 2 : ℝ) * (1 / σ₀ ^ 2) := by
        have h := subsampledGaussianRDP_two_le_two_mul_sq_div (q := 1 / 2) (σ := σ₀) (c_inf := 1)
          hσ₀_pos (by nlinarith)
        linarith
      have h_coord1 :
          subsampledGaussianRDP 2 (1 / 2) σ₀ (1 / 2) ≤ (1 / 8 : ℝ) * (1 / σ₀ ^ 2) := by
        have h := subsampledGaussianRDP_two_le_two_mul_sq_div (q := 1 / 2) (σ := σ₀)
          (c_inf := 1 / 2) hσ₀_pos (by nlinarith)
        linarith
      have h_hyb : hybridCoordSamplingBound 2 (1 / 2) d₀ c_inf (fun _ ↦ σ₀) ≤
          (3 / 4 : ℝ) * (1 / σ₀ ^ 2) := by
        unfold hybridCoordSamplingBound
        rw [Fin.sum_univ_two, coordSamplingBound_eq_mul_rdp, coordSamplingBound_eq_mul_rdp]
        change (1 : ℝ) * subsampledGaussianRDP 2 (1 / 2) σ₀ 1 +
          (2 : ℝ) * subsampledGaussianRDP 2 (1 / 2) σ₀ (1 / 2) ≤ (3 / 4 : ℝ) * (1 / σ₀ ^ 2)
        linarith
      have h_hyb_nonneg : 0 ≤ hybridCoordSamplingBound 2 (1 / 2) d₀ c_inf (fun _ ↦ σ₀) :=
        hybridCoordSamplingBound_nonneg (le_rfl : 2 ≤ 2) (by norm_num) (by norm_num)
          (fun j ↦ by fin_cases j <;> (dsimp [d₀]; norm_num)) c_inf (fun _ ↦ σ₀)
      have h_inv_le_one : 1 / σ₀ ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hσ₀_pos)]; nlinarith
      have h_hyb_le_one : ((2 : ℝ) - 1) *
          hybridCoordSamplingBound 2 (1 / 2) d₀ c_inf (fun _ ↦ σ₀) ≤ 1 := by linarith
      have hexp := exp_sub_one_le_two_mul (by linarith) h_hyb_le_one
      have h_pos : 0 < 1 + (1 / 10 : ℝ) ^ 2 *
          (Real.exp ((2 - 1) * hybridCoordSamplingBound 2 (1 / 2) d₀ c_inf (fun _ ↦ σ₀)) - 1) := by
        have : 0 ≤ Real.exp ((2 - 1) *
            hybridCoordSamplingBound 2 (1 / 2) d₀ c_inf (fun _ ↦ σ₀)) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (by linarith))
        positivity
      have h_arg_le : 1 + (1 / 10 : ℝ) ^ 2 *
          (Real.exp ((2 - 1) * hybridCoordSamplingBound 2 (1 / 2) d₀ c_inf (fun _ ↦ σ₀)) - 1) ≤
          1 + (3 / 200 : ℝ) * (1 / σ₀ ^ 2) := by linarith
      have h_pos2 : 0 < 1 + (3 / 200 : ℝ) * (1 / σ₀ ^ 2) := by positivity
      have hlog : Real.log (1 + (1 / 10 : ℝ) ^ 2 *
          (Real.exp ((2 - 1) * hybridCoordSamplingBound 2 (1 / 2) d₀ c_inf (fun _ ↦ σ₀)) - 1)) ≤
          (3 / 200 : ℝ) * (1 / σ₀ ^ 2) :=
        (Real.log_le_log h_pos h_arg_le).trans ((Real.log_le_iff_le_exp h_pos2).mpr
          (by linarith [Real.add_one_le_exp ((3 / 200 : ℝ) * (1 / σ₀ ^ 2))]))
      have h_inv_le : 1 / σ₀ ^ 2 ≤ ε := by
        rw [div_le_iff₀ (sq_pos_of_pos hσ₀_pos), mul_comm]
        have hmul := mul_le_mul_of_nonneg_right hσ₀_sq_ge hε.le
        rwa [div_mul_cancel₀ 1 hε.ne'] at hmul
      have h_inv_nonneg : (0 : ℝ) ≤ 1 / σ₀ ^ 2 := by positivity
      have h_two_inv : ((2 : ℝ) - 1)⁻¹ = 1 := by norm_num
      rw [h_two_inv, one_mul]; linarith
    · unfold hybridTotalVariance
      rw [Fin.sum_univ_two, blockRank_twoSubspaceBlockOf_zero, blockRank_twoSubspaceBlockOf_one]
      positivity

end Papers.arxiv_2309_02672
