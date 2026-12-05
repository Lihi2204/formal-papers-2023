module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16502.DriftProperties
public import Papers.arxiv_2306_16502.Games

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Unconditional Merit-Gap O(γ) Convergence and Appendix Errata Counterexamples

Unconditional merit-gap `O(γ)` convergence (`thm:minmax`) for SGDA (`0 < gamma < mu / L ^ 2`)
and SEG (`0 < gamma < 1 / (2 * mu + √3 * ell)`) over all `lam ≥ 0`, plus two erratum
counterexamples for `Appendix/App-convexconcave.tex`, under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Span-Simplex Merit-Gap Bound for Monotone Operators -/
section SpanSimplexBound
variable {d : ℕ}

/-- For monotone `V` with `IsWQSM V xStar mu lam`, there exist `x_c` in `closedBall` around
`xStar` and `K ≥ 0` bounding `meritGap V x` linearly by `inner` at `xStar` and `x_c`. -/
theorem monotoneOp_meritGap_le_span_simplex
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam : ℝ} (hwqsm : IsWQSM V xStar mu lam)
    (hmono : IsMonotoneOp V) : ∃ x_c : EuclideanSpace ℝ (Fin d), ∃ K ≥ 0,
    x_c ∈ Metric.closedBall xStar (Real.sqrt (lam / mu)) ∧ ∀ x, 0 ≤ inner ℝ (V x) (x - x_c) ∧
      meritGap V x ≤ inner ℝ (V x) (x - xStar) + K * inner ℝ (V x) (x - x_c) := by
  classical
  let T : Set (Euc d) := (fun s ↦ s - xStar) '' viSolutions V; let W := Submodule.span ℝ T
  obtain ⟨bSet, hb_sub, hspan_b, hli⟩ := exists_linearIndependent ℝ T
  let _instF : Fintype bSet := @Fintype.ofFinite _ hli.finite
  let b : Module.Basis bSet ℝ ↥W := (Module.Basis.span hli).map
    (LinearEquiv.ofEq _ _ (by simpa [Subtype.range_coe] using hspan_b))
  let s : bSet → Euc d := fun i ↦ (hb_sub i.2).choose
  have hs_mem : ∀ i, s i ∈ viSolutions V := fun i ↦ (hb_sub i.2).choose_spec.1
  have hs_sub : ∀ i, s i - xStar = ((b i : ↥W) : Euc d) :=
    fun i ↦ (hb_sub i.2).choose_spec.2.trans (by simp [b, Module.Basis.span_apply])
  let N : ℝ := Fintype.card bSet; have hN1 : (0 : ℝ) < N + 1 := by positivity
  let c₀ : ↥W := (N + 1)⁻¹ • ∑ i : bSet, b i; let x_c : Euc d := xStar + (c₀ : Euc d)
  let B_norm : ℝ := ∑ i : bSet, ‖(b.coord i).toContinuousLinearMap‖
  have hB0 : 0 ≤ B_norm := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r : ℝ := (N + 1)⁻¹ * (B_norm + 1)⁻¹; have hr : 0 < r := by positivity
  have hxc_ball : x_c ∈ Metric.closedBall xStar (Real.sqrt (lam / mu)) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      show (c₀ : Euc d) = (N + 1)⁻¹ • ∑ i : bSet, ((b i : ↥W) : Euc d) by simp [c₀],
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hN1).le]
    have hsum : ‖∑ i : bSet, ((b i : ↥W) : Euc d)‖ ≤ N * Real.sqrt (lam / mu) := calc
      _ ≤ ∑ i : bSet, ‖((b i : ↥W) : Euc d)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : bSet, Real.sqrt (lam / mu) := Finset.sum_le_sum fun i _ ↦ by
        rw [← hs_sub i]; simpa [Metric.mem_closedBall, dist_eq_norm] using
          hwqsm.viSolutions_subset_closedBall (hs_mem i)
      _ = N * Real.sqrt (lam / mu) := by simp [Finset.sum_const, nsmul_eq_mul, N]
    exact (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hN1).le).trans (by
      rw [← mul_assoc]; exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
        ((inv_mul_le_iff₀ hN1).mpr (by linarith)))
  have hmono_s (x s' : Euc d) (hs' : s' ∈ viSolutions V) : 0 ≤ inner ℝ (V x) (x - s') := by
    simpa [mem_viSolutions_iff.mp hs'] using (isMonotoneOp_iff.mp hmono) x s'
  have hball_ineq : ∀ (x : Euc d) (v : ↥W), ‖v‖ ≤ r →
      inner ℝ (V x) (v : Euc d) ≤ inner ℝ (V x) (x - x_c) := fun x v hv ↦ by
    let t₀ : ℝ := (N + 1)⁻¹ - ∑ i : bSet, b.repr v i; let t := fun i ↦ (N + 1)⁻¹ + b.repr v i
    have hsum_abs : ∑ i : bSet, |b.repr v i| < (N + 1)⁻¹ := by
      have hle : ∑ i : bSet, |b.repr v i| ≤ B_norm * ‖v‖ := by
        simpa [Real.norm_eq_abs, B_norm, Finset.sum_mul] using
          Finset.sum_le_sum fun i _ ↦ (b.coord i).toContinuousLinearMap.le_opNorm v
      nlinarith [mul_le_mul_of_nonneg_left hv hB0, inv_pos.mpr hN1,
        ((mul_inv_lt_iff₀ (by positivity)).mpr (by linarith) : B_norm * (B_norm + 1)⁻¹ < 1),
        show B_norm * r = (N + 1)⁻¹ * (B_norm * (B_norm + 1)⁻¹) by dsimp [r]; ring]
    have ht₀_pos : 0 < t₀ := by
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ le_abs_self (b.repr v i)]
    have ht_nn : ∀ i : bSet, 0 ≤ t i := fun i ↦ by
      linarith [(neg_le_abs (b.repr v i)).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (b.repr v j)) (Finset.mem_univ i))]
    have hsum_t : t₀ + ∑ i : bSet, t i = 1 := by
      simp [t₀, t, Finset.sum_add_distrib, nsmul_eq_mul, N]; field_simp [hN1.ne']; ring
    have hcv : (c₀ : Euc d) + (v : Euc d) = ∑ i : bSet, t i • (s i - xStar) := by
      have hW : c₀ + v = ∑ i : bSet, t i • b i := by
        conv_lhs => rw [← b.sum_repr v]
        simp only [c₀, t, add_smul, Finset.sum_add_distrib, Finset.smul_sum]
      simpa [hs_sub] using congrArg (Subtype.val : ↥W → Euc d) hW
    have hdiff : (x - x_c) - (v : Euc d) = t₀ • (x - xStar) + ∑ i : bSet, t i • (x - s i) := by
      simp_rw [show ∀ i, t i • (x - s i) = t i • (x - xStar) - t i • (s i - xStar) from
        fun _ ↦ by rw [← smul_sub]; congr 1; abel, Finset.sum_sub_distrib, ← Finset.sum_smul,
        ← hcv, ← add_sub_assoc, ← add_smul, hsum_t, one_smul]; dsimp [x_c]; abel
    have hnonneg : 0 ≤ inner ℝ (V x) ((x - x_c) - (v : Euc d)) := by
      rw [hdiff, inner_add_right, real_inner_smul_right, inner_sum]
      simp_rw [real_inner_smul_right]
      exact add_nonneg (mul_nonneg ht₀_pos.le (hmono_s x xStar hwqsm.mem_viSolutions))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht_nn i) (hmono_s x (s i) (hs_mem i)))
    rw [inner_sub_right] at hnonneg; linarith
  refine ⟨x_c, Real.sqrt (lam / mu) / r, by positivity, hxc_ball, fun x ↦ ?_⟩
  have h0 : 0 ≤ inner ℝ (V x) (x - x_c) := by simpa using hball_ineq x 0 (by simp [hr.le])
  let w₀ : ↥W := W.orthogonalProjectionOnto (V x)
  have hw₀_bound : r * ‖w₀‖ ≤ inner ℝ (V x) (x - x_c) := by
    by_cases hw : w₀ = 0
    · simp [hw, h0]
    · have hnw : 0 < ‖w₀‖ := norm_pos_iff.mpr hw
      have hv_le := hball_ineq x ((r / ‖w₀‖) • w₀) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ r hnw.ne'])
      rw [Submodule.coe_smul, real_inner_smul_right,
        ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w₀ (V x),
        real_inner_self_eq_norm_sq] at hv_le
      nlinarith [show r * ‖w₀‖ = (r / ‖w₀‖) * ‖w₀‖ ^ 2 by field_simp [hnw.ne']]
  refine ⟨h0, ?_⟩; rw [meritGap_apply]
  refine csSup_le (Set.Nonempty.image _ ⟨xStar, hwqsm.mem_viSolutions⟩) ?_
  rintro _ ⟨s', hs', rfl⟩
  let u : ↥W := ⟨xStar - s', by simpa using W.neg_mem (Submodule.subset_span ⟨s', hs', rfl⟩)⟩
  have hcs : inner ℝ (V x) (xStar - s') ≤ ‖w₀‖ * Real.sqrt (lam / mu) := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u (V x)]
    refine (real_inner_le_norm w₀ u).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    change ‖xStar - s'‖ ≤ _; rw [norm_sub_rev]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hwqsm.viSolutions_subset_closedBall hs'
  have hw₀_div : ‖w₀‖ ≤ r⁻¹ * inner ℝ (V x) (x - x_c) :=
    inv_mul_cancel_left₀ hr.ne' ‖w₀‖ ▸ mul_le_mul_of_nonneg_left hw₀_bound (by positivity)
  dsimp only; rw [show x - s' = (x - xStar) + (xStar - s') by abel, inner_add_right,
    div_eq_mul_inv (Real.sqrt (lam / mu)) r]
  nlinarith [mul_le_mul_of_nonneg_right hw₀_div (Real.sqrt_nonneg (lam / mu))]
end SpanSimplexBound

/-! ### 2. Full Step-Size SGDA Stationary Bounds (`0 < gamma < mu / L ^ 2`) -/
section FullStepSizeSGDA
variable {d : ℕ}

private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ ∧
      ∫ x, f x + g x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := ⟨hf.add hg, integral_add hf hg⟩
private lemma int_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ ∧
      ∫ x, f x - g x ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ := ⟨hf.sub hg, integral_sub hf hg⟩
private lemma int_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} (c : ℝ) {f : α → ℝ}
    (hf : Integrable f μ) : Integrable (fun x ↦ c * f x) μ ∧
      ∫ x, c * f x ∂μ = c * ∫ x, f x ∂μ := ⟨hf.const_mul c, integral_const_mul c f⟩

private lemma integral_norm_V_sq_le_three_halves {V : Euc d → Euc d} {xStar : Euc d} {L : ℝ}
    (hlg : HasLinearGrowth V L) {π : Measure (Euc d)} [IsProbabilityMeasure π]
    (hdiff : Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π) (hV_int : Integrable (fun x ↦ ‖V x‖ ^ 2) π) :
    ∫ x, ‖V x‖ ^ 2 ∂π ≤
      (3 / 2 : ℝ) * L ^ 2 * ∫ x, ‖x - xStar‖ ^ 2 ∂π + 3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 := by
  have hdom := int_add (int_mul ((3 / 2 : ℝ) * L ^ 2) hdiff).1
    (integrable_const (μ := π) (3 * L ^ 2 * (1 + ‖xStar‖) ^ 2))
  have hle := integral_mono hV_int hdom.1 fun x ↦ by
    have hx : ‖x‖ ≤ ‖xStar‖ + ‖x - xStar‖ := by simpa using norm_add_le xStar (x - xStar)
    have hV := pow_le_pow_left₀ (norm_nonneg _) ((hlg.bound x).trans (mul_le_mul_of_nonneg_left
      (by linarith : 1 + ‖x‖ ≤ (1 + ‖xStar‖) + ‖x - xStar‖) hlg.pos.le)) 2
    nlinarith [sq_nonneg (L * ‖x - xStar‖ - 2 * (L * (1 + ‖xStar‖)))]
  rwa [hdom.2, (int_mul _ hdiff).2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hle

private lemma sgda_stationary_inner_gap_le_lt {V : Euc d → Euc d} {xStar : Euc d}
    (x_c : Euc d) {mu lam L sigma gamma : ℝ} {νU : Kernel (Euc d) (Euc d)}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ inner ℝ (V x) (x - x_c)) π ∧
      ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤ (gamma / 2) * (∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2) := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  obtain ⟨hdiff, hV_int, _⟩ :=
    sgda_invariant_integrable hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  have hxc : Integrable (fun x ↦ ‖x - x_c‖ ^ 2) π :=
    (int_add (int_mul 2 hdiff).1 (integrable_const (2 * ‖xStar - x_c‖ ^ 2))).1.mono'
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x xStar x_c) 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (‖x - xStar‖ - ‖xStar - x_c‖)])
  have hinn : Integrable (fun x ↦ inner ℝ (V x) (x - x_c)) π :=
    ((hV_int.add hxc).div_const 2).mono'
      (hV.aestronglyMeasurable.inner (continuous_id.sub continuous_const).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have := abs_real_inner_le_norm (V x) (x - x_c)
        simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_nonneg (‖V x‖ - ‖x - x_c‖)])
  let g : Euc d → ℝ := fun y ↦ ‖y - x_c‖ ^ 2
  let Φ : Euc d → ℝ := fun x ↦
    -(2 * gamma) * inner ℝ (V x) (x - x_c) + gamma ^ 2 * (‖V x‖ ^ 2 + sigma ^ 2)
  have hVs := int_add hV_int (integrable_const (μ := π) (sigma ^ 2))
  have hΦ := int_add (int_mul (-(2 * gamma)) hinn).1 (int_mul (gamma ^ 2) hVs.1).1
  have hpt : ∀ x, ∫ y, g y ∂(sgdaKernel V gamma νU x) ≤ g x + Φ x := fun x ↦ by
    have hm : Measurable (sgdaStep V gamma x) :=
      (measurable_uncurry_sgdaStep hV gamma).comp (measurable_const.prodMk measurable_id)
    have hgc : Continuous g := (continuous_id.sub continuous_const).norm.pow 2
    rw [sgdaKernel_apply hV gamma νU x, integral_map hm.aemeasurable hgc.aestronglyMeasurable]
    let a := x - x_c - gamma • V x; have hu : Integrable (fun u : Euc d ↦ u) (νU x) := (hmean x).1
    have h1 := int_sub (integrable_const (μ := νU x) (‖a‖ ^ 2))
      (int_mul (2 * gamma) (hu.const_inner a)).1
    have h2 := int_add h1.1 (int_mul (gamma ^ 2) (hvar x).1).1
    have hnsq (p q : Euc d) : ‖p - gamma • q‖ ^ 2 =
        ‖p‖ ^ 2 - 2 * gamma * inner ℝ p q + gamma ^ 2 * ‖q‖ ^ 2 := by rw [norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma_pos.le, mul_pow]; ring
    rw [show (fun u ↦ g (sgdaStep V gamma x u)) =
        fun u ↦ (‖a‖ ^ 2 - 2 * gamma * inner ℝ a u) + gamma ^ 2 * ‖u‖ ^ 2 from funext fun u ↦ by
      dsimp only [g]; rw [show sgdaStep V gamma x u - x_c = a - gamma • u by
        simp only [sgdaStep_apply, a]; module, hnsq],
      h2.2, h1.2, (int_mul _ (hu.const_inner a)).2, (int_mul _ (hvar x).1).2, integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_inner hu a, (hmean x).2, inner_zero_right,
      mul_zero, sub_zero, show a = (x - x_c) - gamma • V x from rfl,
      hnsq, real_inner_comm (V x) (x - x_c)]
    have := mul_le_mul_of_nonneg_left (hvar x).2 (sq_nonneg gamma); dsimp [g, Φ]; linarith
  have hgb : Integrable g (π.bind (sgdaKernel V gamma νU)) := hπ.def.symm ▸ hxc
  have hker : Integrable (fun x ↦ ∫ y, g y ∂(sgdaKernel V gamma νU x)) π :=
    ((Measure.integrable_bind_iff (sgdaKernel V gamma νU).measurable
      hgb.aestronglyMeasurable).mp hgb).2.congr (Eventually.of_forall fun x ↦
        integral_congr_ae (Eventually.of_forall fun y ↦ Real.norm_of_nonneg (sq_nonneg _)))
  have hle := integral_mono hker (int_add hxc hΦ.1).1 hpt
  rw [← Measure.integral_bind (sgdaKernel V gamma νU).measurable.aemeasurable hgb, hπ.def,
    (int_add hxc hΦ.1).2, hΦ.2, (int_mul (-(2 * gamma)) hinn).2, (int_mul (gamma ^ 2) hVs.1).2,
    hVs.2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
  exact ⟨hinn, le_of_mul_le_mul_left (by dsimp only [g] at hle; linarith :
    (2 * gamma) * ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤
      (2 * gamma) * ((gamma / 2) * (∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2))) (by positivity)⟩

/-- Stationary second-moment bound around `xStar` for SGDA invariant probability measures over the
full step-size range `0 < gamma < mu / L ^ 2`. -/
theorem sgda_stationary_norm_sub_sq_le_unif
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] (hπ : (sgdaKernel V gamma νU).Invariant π) :
    ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ 4 * lam / mu + 6 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2 / L ^ 2 := by
  have hmu := hwqsm.mu_pos; have hL := hlg.pos
  obtain ⟨hdiff, hV_int, hinn⟩ :=
    sgda_invariant_integrable hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  have hgap :=
    (sgda_stationary_inner_gap_le_lt xStar hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ).2
  have hw1 := int_sub (int_mul mu hdiff).1 (integrable_const (μ := π) lam)
  have hw := integral_mono hw1.1 hinn hwqsm.bound
  rw [hw1.2, (int_mul mu hdiff).2, integral_const, smul_eq_mul, probReal_univ, one_mul] at hw
  have hV_sq := integral_norm_V_sq_le_three_halves hlg hdiff hV_int
  have hgL : gamma * L ^ 2 ≤ mu := by linarith [(lt_div_iff₀ (sq_pos_of_pos hL)).mp hgamma_lt]
  have hI0 : 0 ≤ ∫ x, ‖x - xStar‖ ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right ((div_le_div_iff₀ zero_lt_two (by positivity)).mpr
    (by linarith) : gamma / 2 ≤ mu / (2 * L ^ 2))
    (by positivity : 0 ≤ 3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + sigma ^ 2)
  have hmul : (mu / 4) * (4 * lam / mu + 6 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2 / L ^ 2) =
      lam + (mu / (2 * L ^ 2)) * (3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + sigma ^ 2) := by
    field_simp [hmu.ne', hL.ne']; ring
  exact le_of_mul_le_mul_left (by rw [hmul]; nlinarith [hgamma_pos]) (by positivity)

/-- Stationary shifted-center gap `O(γ)` bound for SGDA at arbitrary `x_c` over the full
step-size range `0 < gamma < mu / L ^ 2` and all `lam ≥ 0`. -/
theorem sgda_stationary_shift_gap_le_lt
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} (x_c : EuclideanSpace ℝ (Fin d))
    {mu lam L sigma gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < mu / L ^ 2) (π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure π] (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ inner ℝ (V x) (x - x_c)) π ∧ ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤
      (3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2) * gamma := by
  obtain ⟨hdiff, hV_int, _⟩ :=
    sgda_invariant_integrable hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  obtain ⟨hinn, hgap⟩ :=
    sgda_stationary_inner_gap_le_lt x_c hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  have hnorm := sgda_stationary_norm_sub_sq_le_unif hV hwqsm hlg hνU hgamma_pos hgamma_lt π hπ
  have hV_sq := integral_norm_V_sq_le_three_halves hlg hdiff hV_int
  let C : ℝ := 3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2
  have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (3 / 2 : ℝ) * L ^ 2)
  have heq : (3 / 2 : ℝ) * L ^ 2 * (4 * lam / mu + 6 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2 / L ^ 2)
      + 3 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + sigma ^ 2 = 2 * C := by
    dsimp [C]; field_simp [hwqsm.mu_pos.ne', hlg.pos.ne']; ring
  exact ⟨hinn, hgap.trans ((mul_le_mul_of_nonneg_left (by linarith :
    ∫ x, ‖V x‖ ^ 2 ∂π + sigma ^ 2 ≤ 2 * C) (by positivity : 0 ≤ gamma / 2)).trans_eq (by ring))⟩
end FullStepSizeSGDA

/-! ### 3. Unconditional Merit-Gap O(γ) Convergence (`thm:minmax`) -/
section ThmMinmax
variable {d : ℕ}

private lemma integrable_norm_sq_of_lyapunovEnergy {xStar : Euc d} {π : Measure (Euc d)}
    [IsProbabilityMeasure π] (hE : Integrable (lyapunovEnergy xStar) π) :
    Integrable (fun x ↦ ‖x‖ ^ 2) π :=
  (int_add (int_mul 2 hE).1 (integrable_const (2 * ‖xStar‖ ^ 2))).1.mono'
    (continuous_id.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), lyapunovEnergy_apply]; have := pow_le_pow_left₀
        (norm_nonneg _) (by simpa [add_sub_cancel] using norm_add_le (x - xStar) xStar) 2
      nlinarith [sq_nonneg (‖x - xStar‖ - ‖xStar‖)])

/-- Unconditional `\label{thm:minmax}` for SGDA invariant probability measures, valid for all
`lam ≥ 0` and `0 < gamma < mu / L ^ 2` (without `HasDecomposedUniformBoundedDensity`). -/
theorem thm_minmax_sgda_invariant {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hmono : IsMonotoneOp V) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < mu / L ^ 2 → ∀ (π : Measure (EuclideanSpace ℝ (Fin d))),
      [IsProbabilityMeasure π] → (sgdaKernel V gamma νU).Invariant π →
      Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  obtain ⟨x_c, K, hK, _, hpw⟩ := monotoneOp_meritGap_le_span_simplex hwqsm hmono
  have hmu := hwqsm.mu_pos; have hlam := hwqsm.lam_nonneg
  let C₀ : ℝ := 3 * L ^ 2 * lam / mu + 6 * L ^ 2 * (1 + ‖xStar‖) ^ 2 + 2 * sigma ^ 2
  refine ⟨(1 + K) * C₀, by dsimp [C₀]; positivity, fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, hinn_star⟩ := sgda_invariant_integrable hV hwqsm hlg hνU hgp hgl π hπ
  have hm_int := meritGap_integrable_of_isWQSM hV hwqsm hdiff hV_int
  have hgap_star := (sgda_stationary_shift_gap_le_lt xStar hV hwqsm hlg hνU hgp hgl π hπ).2
  obtain ⟨hinn_c, hgap_c⟩ := sgda_stationary_shift_gap_le_lt x_c hV hwqsm hlg hνU hgp hgl π hπ
  have hKint := int_mul K hinn_c; have hrhs := int_add hinn_star hKint.1
  have hint := (integral_mono hm_int hrhs.1 fun x ↦ (hpw x).2).trans_eq hrhs.2
  exact ⟨hm_int, hint.trans (by nlinarith [hKint.2, mul_le_mul_of_nonneg_left hgap_c hK])⟩

/-- Unconditional `\label{thm:minmax}` for SEG invariant probability measures, valid for all
`lam ≥ 0` and `0 < gamma < 1 / (2 * mu + Real.sqrt 3 * ell)`. -/
theorem thm_minmax_seg_invariant {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hmono : IsMonotoneOp V) (halpha0 : 0 < alpha)
    (halpha1 : alpha < 1) : ∃ C ≥ 0, ∀ gamma, 0 < gamma →
      gamma < 1 / (2 * mu + Real.sqrt 3 * ell) → ∀ (π : Measure (EuclideanSpace ℝ (Fin d))),
      [IsProbabilityMeasure π] → (segKernel V alpha gamma νU).Invariant π →
      Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  obtain ⟨x_c, K, hK, hxc_ball, hpw⟩ := monotoneOp_meritGap_le_span_simplex hwqsm hmono
  have hmu := hwqsm.mu_pos; have hlam := hwqsm.lam_nonneg
  have hell := hlip.pos; have ha1 := sub_pos.mpr halpha1
  have hxc_sq : ‖xStar - x_c‖ ^ 2 ≤ lam / mu := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hxc_ball
    simpa [Real.sq_sqrt (div_nonneg hlam hmu.le)] using
      pow_le_pow_left₀ (norm_nonneg _) hxc_ball 2
  let M₂ := (2 * lam + 3 * sigma ^ 2 / mu) / ((1 - alpha) * mu)
  let C_star := (ell ^ 3 + 2 * ell ^ 2 + ell) * M₂ + (ell + 3 / 2) * sigma ^ 2
  let C_c := C_star + ell * (lam / mu)
  refine ⟨C_star + K * C_c, by dsimp [C_c, C_star, M₂]; positivity, fun gamma hgp hgl π _ hπ ↦ ?_⟩
  obtain ⟨hdiff, hV_int, hinn_star⟩ :=
    seg_invariant_integrable hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  have hm_int := meritGap_integrable_of_isWQSM hlip.measurable hwqsm hdiff hV_int
  have hgap_star := seg_stationary_anchor_gap_le hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  obtain ⟨hinn_c, hgap_c⟩ :=
    seg_stationary_shift_gap_le x_c hwqsm hlip hνU halpha0 halpha1 hgp hgl π hπ
  have hgap_c' : ∫ x, inner ℝ (V x) (x - x_c) ∂π ≤ C_c * gamma := hgap_c.trans
    (mul_le_mul_of_nonneg_right (by dsimp [C_c, C_star, M₂]; nlinarith [hxc_sq, hell]) hgp.le)
  have hi := int_mul K hinn_c; have hrhs := int_add hinn_star hi.1
  have hint := (integral_mono hm_int hrhs.1 fun x ↦ (hpw x).2).trans_eq hrhs.2
  exact ⟨hm_int, hint.trans (by dsimp [C_star, M₂] at hgap_star ⊢; nlinarith [hi.2, hK, hgap_c'])⟩

/-- Unconditional `\label{thm:minmax}` for SGDA (`Body/Games.tex:16-27`): unique invariant `π`
with finite second moment and `∫ x, meritGap V x ∂π ≤ C * gamma` for `0 < gamma < mu / L ^ 2`. -/
theorem thm_minmax_sgda {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hmono : IsMonotoneOp V) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < mu / L ^ 2 →
      ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
        (sgdaKernel V gamma νU).Invariant π ∧ (∀ π', IsProbabilityMeasure π' →
          (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧ Integrable (fun x ↦ ‖x‖ ^ 2) π ∧
        Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  obtain ⟨C, hC, hinv⟩ := thm_minmax_sgda_invariant hV hwqsm hlg hνU hmono
  refine ⟨C, hC, fun gamma hgp hgl ↦ ?_⟩
  obtain ⟨π, hp, hi, hu, hE, _⟩ := sgdaKernel_geometric_ergodic hV hwqsm hlg hνU hdecomp hgp hgl
  exact ⟨π, hp, hi, hu, integrable_norm_sq_of_lyapunovEnergy hE, hinv gamma hgp hgl π hi⟩

/-- Unconditional `\label{thm:minmax}` for double step-size SEG (`Body/Games.tex:16-27`): unique
invariant `π` with finite second moment and `∫ x, meritGap V x ∂π ≤ C * gamma`. -/
theorem thm_minmax_seg {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hmono : IsMonotoneOp V) (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < 1 / (2 * mu + Real.sqrt 3 * ell) →
      ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
        (segKernel V alpha gamma νU).Invariant π ∧ (∀ π', IsProbabilityMeasure π' →
          (segKernel V alpha gamma νU).Invariant π' → π' = π) ∧ Integrable (fun x ↦ ‖x‖ ^ 2) π ∧
        Integrable (meritGap V) π ∧ ∫ x, meritGap V x ∂π ≤ C * gamma := by
  obtain ⟨C, hC, hinv⟩ := thm_minmax_seg_invariant hwqsm hlip hνU hmono halpha0 halpha1
  refine ⟨C, hC, fun gamma hgp hgl ↦ ?_⟩
  obtain ⟨π, hp, hi, hu, hE, _⟩ :=
    segKernel_geometric_ergodic hwqsm hlip hνU hdecomp halpha0 halpha1 hgp hgl
  exact ⟨π, hp, hi, hu, integrable_norm_sq_of_lyapunovEnergy hE, hinv gamma hgp hgl π hi⟩

/-- Unified paper statement `\label{thm:minmax}` (`Body/Games.tex:16-27`) for SGDA and double
step-size SEG across all `lam ≥ 0` and the full step-size regimes of `\label{thm:convergence}`. -/
theorem thm_minmax {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam sigma gammaMax : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {κ : ℝ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU) (hmono : IsMonotoneOp V)
    (halg : (∃ L : ℝ, Measurable V ∧ HasLinearGrowth V L ∧ gammaMax = mu / L ^ 2 ∧
        κ = fun gamma ↦ sgdaKernel V gamma νU) ∨ (∃ ell alpha : ℝ, IsLipschitzOp V ell ∧
        0 < alpha ∧ alpha < 1 ∧ gammaMax = 1 / (2 * mu + Real.sqrt 3 * ell) ∧
        κ = fun gamma ↦ segKernel V alpha gamma νU)) :
    ∃ C ≥ 0, ∀ gamma, 0 < gamma → gamma < gammaMax →
      ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
        (κ gamma).Invariant π ∧ (∀ π', IsProbabilityMeasure π' → (κ gamma).Invariant π' →
          π' = π) ∧ Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ Integrable (meritGap V) π ∧
        ∫ x, meritGap V x ∂π ≤ C * gamma := by
  rcases halg with ⟨L, hV, hlg, rfl, rfl⟩ | ⟨ell, alpha, hlip, ha0, ha1, rfl, rfl⟩
  · exact thm_minmax_sgda hV hwqsm hlg hνU hdecomp hmono
  · exact thm_minmax_seg hwqsm hlip hνU hdecomp hmono ha0 ha1
end ThmMinmax

/-! ### 4. Erratum Counterexamples for `Appendix/App-convexconcave.tex` -/
section AppErrata

private def realToEuc1 : ℝ ≃ₗᵢ[ℝ] Euc 1 where
  toFun r := WithLp.toLp 2 fun _ ↦ r; invFun x := x 0
  map_add' _ _ := by ext i; fin_cases i; simp
  map_smul' _ _ := by ext i; fin_cases i; simp
  left_inv _ := rfl; right_inv x := by ext i; fin_cases i; rfl
  norm_map' r := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma euc1_norm (x : Euc 1) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
private lemma euc1_inner (x y : Euc 1) : inner ℝ x y = x 0 * y 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Counterexample refuting `meritGap V x ≤ ell * ‖x - xStar‖ ^ 2` (`App-convexconcave.tex:37`)
via `s(t) = max (t - 1) (min (t + 1) 0)` at `xStar = single 0 1`. -/
theorem erratum_meritGap_gt_lip_norm_sub_sq :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xStar x : EuclideanSpace ℝ (Fin 1)) (R mu lam ell : ℝ),
      HasBoundedSolution V R ∧ IsWQSM V xStar mu lam ∧ IsLipschitzOp V ell ∧
        HasLinearGrowth V ell ∧ IsMonotoneOp V ∧ meritGap V x = 5 / 4 ∧
        ell * ‖x - xStar‖ ^ 2 = 1 / 4 ∧ ell * ‖x - xStar‖ ^ 2 < meritGap V x := by
  let s : ℝ → ℝ := fun t ↦ max (t - 1) (min (t + 1) 0)
  let V : Euc 1 → Euc 1 := fun z ↦ realToEuc1 (s (z 0))
  let e₀ : Euc 1 := EuclideanSpace.single 0 1; have he₀ : e₀ 0 = 1 := by simp [e₀]
  let x : Euc 1 := (3 / 2 : ℝ) • e₀; have hx0 : x 0 = 3 / 2 := by simp [x, he₀]
  have hVe₀ : V e₀ = 0 := by ext i; fin_cases i; simp [V, realToEuc1, s, he₀]
  have hVne₀ : V (-e₀) = 0 := by ext i; fin_cases i; simp [V, realToEuc1, s, he₀]
  have hs_lip : ∀ a b : ℝ, |s b - s a| ≤ |b - a| := fun a b ↦ by
    simp only [s, max_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (b - a), neg_abs_le (b - a)]
  have hwqsm : IsWQSM V e₀ (1 / 2) 2 := isWQSM_iff.mpr ⟨mem_viSolutions_iff.mpr hVe₀,
    by norm_num, by norm_num, fun z ↦ by
      rw [euc1_norm, sq_abs, euc1_inner]; change (1 / 2 : ℝ) * (z 0 - e₀ 0) ^ 2 - 2 ≤
        s (z 0) * (z 0 - e₀ 0); rw [he₀]; simp only [s, max_def, min_def]
      split_ifs <;> nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 0 + 1)]⟩
  have hVx : V x = (1 / 2 : ℝ) • e₀ := by
    ext i; fin_cases i; simp [V, realToEuc1, s, hx0, he₀]; norm_num
  have hsol_ge : ∀ y ∈ viSolutions V, (-1 : ℝ) ≤ y 0 := fun y hy ↦ by
    have h0 : s (y 0) = 0 := congrArg (fun w : Euc 1 ↦ w 0) (mem_viSolutions_iff.mp hy)
    by_contra! hlt; simp only [s, max_def, min_def] at h0; split_ifs at h0 <;> linarith
  have hgap : meritGap V x = 5 / 4 := by
    rw [meritGap_apply]; refine le_antisymm (csSup_le (Set.Nonempty.image _
      ⟨e₀, mem_viSolutions_iff.mpr hVe₀⟩) (by
        rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [euc1_inner]
        simp only [PiLp.sub_apply, hVx, PiLp.smul_apply, smul_eq_mul, he₀, hx0]
        nlinarith [hsol_ge y hy])) (le_csSup (meritGap_le_add_norm_mul hwqsm x).1
      ⟨-e₀, mem_viSolutions_iff.mpr hVne₀, by
        dsimp only; rw [euc1_inner]; simp [hVx, hx0, he₀]; norm_num⟩)
  refine ⟨V, e₀, x, 1, 1 / 2, 2, 1, hasBoundedSolution_iff.mpr ⟨e₀, mem_viSolutions_iff.mpr hVe₀,
    by simp [euc1_norm, he₀]⟩, hwqsm, isLipschitzOp_iff.mpr ⟨one_pos, fun a b ↦ by
      rw [one_mul, euc1_norm, euc1_norm]; exact hs_lip (a 0) (b 0)⟩,
    hasLinearGrowth_iff.mpr ⟨one_pos, fun z ↦ by
      rw [one_mul, euc1_norm, euc1_norm, show (V z) 0 = s (z 0) from rfl]
      linarith [show |s (z 0)| ≤ |z 0| by simpa [s] using hs_lip 0 (z 0)]⟩,
    isMonotoneOp_iff.mpr fun a b ↦ by
      rw [euc1_inner]; change 0 ≤ (s (a 0) - s (b 0)) * (a 0 - b 0)
      simp only [s, max_def, min_def]; split_ifs <;> nlinarith [sq_nonneg (a 0 - b 0)],
    hgap, by rw [one_mul, euc1_norm, sq_abs]; simp [x, he₀]; norm_num,
    by rw [hgap, one_mul, euc1_norm, sq_abs]; simp [x, he₀]; norm_num⟩

/-- Counterexample refuting `\label{thm:app-minmax}` (`App-convexconcave.tex:9`) without
monotonicity via `V x := if x = single 0 1 then 0 else x` and Gaussian noise. -/
theorem erratum_app_minmax_without_monotone :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))),
      Measurable V ∧ HasBoundedSolution V 0 ∧ IsWQSM V 0 1 1 ∧ HasLinearGrowth V 1 ∧
        IsZeroMeanBoundedVarNoise νU 1 ∧ HasDecomposedUniformBoundedDensity νU ∧
        ¬ IsMonotoneOp V ∧ ∀ C ≥ 0, ∃ gamma ∈ Set.Ioo (0 : ℝ) 1,
          ∃ π : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure π ∧
            (sgdaKernel V gamma νU).Invariant π ∧ Integrable (meritGap V) π ∧
            C * gamma < ∫ x, meritGap V x ∂π := by
  let e₀ : Euc 1 := EuclideanSpace.single 0 1; have he₀ : e₀ 0 = 1 := by simp [e₀]
  let V : Euc 1 → Euc 1 := fun x ↦ if x = e₀ then 0 else x
  let μ₀ := (gaussianReal 0 1).map realToEuc1; let νU := Kernel.const (Euc 1) μ₀
  have hm_e1 : Measurable realToEuc1 := realToEuc1.continuous.measurable
  have hV_meas : Measurable V := .ite (measurableSet_singleton e₀) measurable_const measurable_id
  have hV0 : V 0 = 0 := by simp [V]
  have hwqsm : IsWQSM V 0 1 1 := isWQSM_iff.mpr ⟨mem_viSolutions_iff.mpr hV0, one_pos,
    zero_le_one, fun x ↦ by by_cases hx : x = e₀ <;> simp [V, hx, euc1_norm, he₀]⟩
  have hlg : HasLinearGrowth V 1 := hasLinearGrowth_iff.mpr ⟨one_pos, fun x ↦ by
    by_cases hx : x = e₀ <;> simp [V, hx]; linarith [norm_nonneg e₀]⟩
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff hm_e1.aemeasurable).mpr inferInstance
  let L1 : ℝ →L[ℝ] Euc 1 := realToEuc1.toLinearIsometry.toContinuousLinearMap
  have hnm : Continuous (fun u : Euc 1 ↦ ‖u‖ ^ 2) := continuous_norm.pow 2
  have hid1 : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hnoise : IsZeroMeanBoundedVarNoise νU 1 := isZeroMeanBoundedVarNoise_iff.mpr
    ⟨inferInstance, one_pos, fun _ ↦ ⟨(integrable_map_measure aestronglyMeasurable_id
        hm_e1.aemeasurable).mpr (L1.integrable_comp hid1), by
      rw [Kernel.const_apply]; change ∫ u, id u ∂((gaussianReal 0 1).map realToEuc1) = 0
      rw [integral_map hm_e1.aemeasurable aestronglyMeasurable_id]
      change ∫ r, L1 (id r) ∂gaussianReal 0 1 = 0; rw [L1.integral_comp_comm hid1]
      change L1 (∫ r : ℝ, r ∂gaussianReal 0 1) = 0; rw [integral_id_gaussianReal, map_zero]⟩,
    fun _ ↦ ⟨(integrable_map_measure hnm.aestronglyMeasurable hm_e1.aemeasurable).mpr (by
        simpa [Function.comp_def, realToEuc1.norm_map, sq_abs] using
          (memLp_id_gaussianReal 2).integrable_sq), by
      rw [Kernel.const_apply, integral_map hm_e1.aemeasurable hnm.aestronglyMeasurable]
      have hv := (variance_eq_integral aemeasurable_id).symm.trans
        (variance_id_gaussianReal (μ := 0) (v := (1 : NNReal)))
      simpa [realToEuc1.norm_map, Real.norm_eq_abs, sq_abs, integral_id_gaussianReal]
        using hv.le⟩⟩
  have hdens : μ₀ = (volume : Measure (Euc 1)).withDensity
      (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (z 0))) := by
    ext s hs; rw [Measure.map_apply hm_e1 hs, gaussianReal_apply 0 one_ne_zero _,
      withDensity_apply _ hs, ← realToEuc1.measurePreserving.setLIntegral_comp_preimage_emb
        realToEuc1.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ s]
    exact setLIntegral_congr_fun (hs.preimage hm_e1) fun r _ ↦ by
      simp [realToEuc1, gaussianPDF_def]
  have hdecomp : HasDecomposedUniformBoundedDensity νU :=
    hasDecomposedUniformBoundedDensity_iff.mpr ⟨νU, Kernel.const _ (Measure.dirac 0),
      fun _ z ↦ gaussianPDFReal 0 1 (z 0), (measurable_gaussianPDFReal 0 1).comp
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_snd),
      fun _ z ↦ gaussianPDFReal_nonneg 0 1 (z 0), inferInstance, inferInstance, fun _ ↦ by
        rw [Kernel.const_apply, Kernel.const_apply, Measure.prod_dirac, Measure.map_map
          (show Measurable fun q : Euc 1 × Euc 1 ↦ q.1 + q.2 by fun_prop)
          (show Measurable fun x : Euc 1 ↦ (x, (0 : Euc 1)) by fun_prop)]
        simp [Function.comp_def], fun _ ↦ hdens, fun _ K _ hK ↦ by
        obtain ⟨R, hKR⟩ := hK.subset_closedBall (0 : Euc 1)
        refine ⟨(Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-R ^ 2 / 2), by positivity,
          fun _ _ z hz ↦ ?_⟩
        have hn : abs (z 0) ≤ R := euc1_norm z ▸ mem_closedBall_zero_iff.mp (hKR hz)
        have hsq : (z 0) ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs (z 0), abs_nonneg (z 0), hn]
        rw [gaussianPDFReal_def]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          simp only [NNReal.coe_one, mul_one, sub_zero]; linarith)) (by positivity),
      fun _ _ ↦ ⟨0, le_rfl, 1, one_pos, fun _ ↦ by simp⟩⟩
  have hnot_mono : ¬ IsMonotoneOp V := fun hm ↦ by
    have h := (isMonotoneOp_iff.mp hm) e₀ ((1 / 2 : ℝ) • e₀)
    have hne : (1 / 2 : ℝ) • e₀ ≠ e₀ := fun heq ↦ by simpa [he₀] using congrArg (· 0) heq
    dsimp only [V] at h; rw [ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0, ite_eq_right_iff.mpr
      fun h0 ↦ absurd h0 hne, zero_sub, inner_neg_left, real_inner_smul_left, show e₀ -
      (1 / 2 : ℝ) • e₀ = (1 / 2 : ℝ) • e₀ by module, real_inner_smul_right, euc1_inner, he₀] at h
    linarith
  let c₀ : ℝ := (gaussianReal 0 1).real (Set.Iic (-1 : ℝ))
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos (fun hzero ↦ by
    have h1 := measure_mono_null (Set.Icc_subset_Iic_self (a := (-2 : ℝ)) (b := -1))
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero)
    rw [Real.volume_Icc] at h1; norm_num at h1) (measure_ne_top _ _)
  refine ⟨V, νU, hV_meas, hasBoundedSolution_iff.mpr ⟨0, mem_viSolutions_iff.mpr hV0, by simp⟩,
    hwqsm, hlg, hnoise, hdecomp, hnot_mono, fun C hC ↦ ?_⟩
  let gamma : ℝ := min (1 / 2) (c₀ ^ 2 / (8 * (C + 1) ^ 2))
  have hg_pos : 0 < gamma := lt_min (by norm_num) (by positivity)
  have hg_lt : gamma < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hv_pos : 0 < gamma / (2 - gamma) := div_pos hg_pos (by linarith)
  let v : NNReal := NNReal.mk (gamma / (2 - gamma)) hv_pos.le
  let π : Measure (Euc 1) := (gaussianReal 0 v).map realToEuc1
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hm_e1.aemeasurable).mpr inferInstance
  have hπ_inv : (sgdaKernel V gamma νU).Invariant π := by
    change π.bind (sgdaKernel V gamma νU) = π; refine Measure.ext fun A hA ↦ ?_
    let f1 : ℝ → ℝ := fun r ↦ (1 - gamma) * r; let f2 : ℝ → ℝ := fun u ↦ (-gamma) * u
    have hm1 : Measurable f1 := (by fun_prop); have hm2 : Measurable f2 := (by fun_prop)
    have hconv : ((gaussianReal 0 v).map f1).conv ((gaussianReal 0 1).map f2) =
        gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal,
        mul_zero, mul_zero, add_zero, mul_one]; congr 1; apply NNReal.eq
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, v]
      field_simp [(by linarith : 2 - gamma ≠ 0)]; ring
    have hr_ne : ∀ᵐ r ∂gaussianReal 0 v, r ≠ 1 := ae_iff.mpr (by
      rw [show {r : ℝ | ¬r ≠ 1} = {1} from Set.ext fun _ ↦ not_ne_iff]
      exact gaussianReal_absolutelyContinuous 0
        (fun (h : v = 0) ↦ hv_pos.ne' (congrArg NNReal.toReal h)) Real.volume_singleton)
    calc (π.bind (sgdaKernel V gamma νU)) A
      _ = ∫⁻ r, (gaussianReal 0 1) {u | realToEuc1 (f1 r + f2 u) ∈ A} ∂gaussianReal 0 v := by
          rw [Measure.bind_apply hA (sgdaKernel V gamma νU).measurable.aemeasurable,
            lintegral_map ((sgdaKernel V gamma νU).measurable_coe hA) hm_e1]
          refine lintegral_congr_ae ?_; filter_upwards [hr_ne] with r hr
          have hne : realToEuc1 r ≠ e₀ := fun h ↦
            hr (by simpa [realToEuc1, e₀] using congrArg (· 0) h)
          have hmg : Measurable (sgdaStep V gamma (realToEuc1 r)) := (measurable_uncurry_sgdaStep
            hV_meas gamma).comp (measurable_const.prodMk measurable_id)
          rw [sgdaKernel_apply_set hV_meas gamma νU _ hA, Kernel.const_apply,
            show {u | sgdaStep V gamma (realToEuc1 r) u ∈ A} =
              sgdaStep V gamma (realToEuc1 r) ⁻¹' A from rfl,
            Measure.map_apply hm_e1 (hA.preimage hmg)]; congr 1; ext u
          change sgdaStep V gamma (realToEuc1 r) (realToEuc1 u) ∈ A ↔ _
          rw [show sgdaStep V gamma (realToEuc1 r) (realToEuc1 u) =
              realToEuc1 (f1 r + f2 u) from by
            simp only [sgdaStep_apply, V, ite_eq_right_iff.mpr fun h ↦ absurd h hne, f1, f2]
            ext i; simp [realToEuc1]; ring]; rfl
      _ = (((gaussianReal 0 v).map f1) ∗ ((gaussianReal 0 1).map f2)) (realToEuc1 ⁻¹' A) := by
          rw [Measure.conv, Measure.map_prod_map _ _ hm1 hm2, Measure.map_map measurable_add
            (hm1.prodMap hm2), Measure.map_apply (measurable_add.comp (hm1.prodMap hm2))
            (hA.preimage hm_e1), Measure.prod_apply ((hA.preimage hm_e1).preimage
            (measurable_add.comp (hm1.prodMap hm2)))]; rfl
      _ = π A := by rw [hconv]; exact (Measure.map_apply hm_e1 hA).symm
  obtain ⟨hdiff_int, hV_int, _⟩ :=
    sgda_invariant_integrable hV_meas hwqsm hlg hnoise hg_pos (by simpa using hg_lt) π hπ_inv
  have hm_int := meritGap_integrable_of_isWQSM hV_meas hwqsm hdiff_int hV_int
  let σ : ℝ := Real.sqrt (gamma / (2 - gamma)); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  let S_neg : Set (Euc 1) := {x : Euc 1 | x 0 ≤ -σ}
  have hS_meas : MeasurableSet S_neg :=
    measurableSet_Iic.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hpw_lb : ∀ x : Euc 1, S_neg.indicator (fun _ ↦ σ) x ≤ meritGap V x := fun x ↦ by
    rw [meritGap_apply]; by_cases hx : x ∈ S_neg
    · rw [indicator_of_mem hx]; refine le_trans ?_ (le_csSup (meritGap_le_add_norm_mul hwqsm x).1
        ⟨e₀, mem_viSolutions_iff.mpr (by simp [V]), rfl⟩)
      have hxne : x ≠ e₀ := fun h ↦ by have : x 0 ≤ -σ := hx; rw [h, he₀] at this; linarith
      dsimp only [V]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxne, euc1_inner,
        show (x - e₀) 0 = x 0 - 1 by simp [he₀]]
      have hle : x 0 ≤ -σ := hx
      exact (by linarith [hle, mul_self_nonneg (x 0)] : σ ≤ x 0 * x 0 - x 0).trans_eq (by ring)
    · rw [indicator_of_notMem hx]; exact le_trans (by by_cases hx0 : x = e₀ <;> simp [V, hx0])
        (le_csSup (meritGap_le_add_norm_mul hwqsm x).1 ⟨0, mem_viSolutions_iff.mpr hV0, rfl⟩)
  have hS_mass : π.real S_neg = c₀ := by
    have hmap_σ : (gaussianReal 0 1).map (fun r ↦ σ * r) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt hv_pos.le))
    have hpre1 : (fun r ↦ σ * r) ⁻¹' Set.Iic (-σ) = Set.Iic (-1 : ℝ) := by
      ext r; simp only [mem_preimage, mem_Iic]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [hσ_pos]⟩
    dsimp only [π]; rw [Measure.real, Measure.map_apply hm_e1 hS_meas,
      show realToEuc1 ⁻¹' S_neg = Set.Iic (-σ) from by ext r; simp [S_neg, realToEuc1], ← hmap_σ,
      Measure.map_apply (show Measurable fun r ↦ σ * r by fun_prop) measurableSet_Iic, hpre1]; rfl
  have hint_lb : c₀ * σ ≤ ∫ x, meritGap V x ∂π := by
    have hm := integral_mono ((integrable_const σ).indicator hS_meas) hm_int hpw_lb
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, hS_mass] at hm; linarith
  have hC_lt : C * gamma < c₀ * Real.sqrt (gamma / 2) := by
    have h1 : gamma * (8 * (C + 1) ^ 2) ≤ c₀ ^ 2 :=
      (le_div_iff₀ (by positivity : 0 < 8 * (C + 1) ^ 2)).mp (min_le_right _ _)
    have hsq : (2 * (C + 1) * gamma) ^ 2 ≤ (c₀ * Real.sqrt (gamma / 2)) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ gamma / 2)]; nlinarith [hg_pos]
    nlinarith [le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq, hg_pos, hC]
  exact ⟨gamma, ⟨hg_pos, hg_lt⟩, π, hπ_prob, hπ_inv, hm_int, hC_lt.trans_le
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hg_pos.le
      (by linarith) (by linarith))) hc₀_pos.le).trans hint_lb)⟩
end AppErrata

end Papers.arxiv_2306_16502
