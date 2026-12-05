module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, "MAC, a novel stochastic
optimization method", arXiv:2304.12248 (v1), https://arxiv.org/abs/2304.12248v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_12248/README.md. -/

public import Papers.arxiv_2304_12248.MainTheorem

import Mathlib.Probability.StrongLaw

/-!
# Source Discrepancies and Formal Counterexamples for MAC (Errata 1–5)

Concrete, machine-checked counterexamples demonstrating the first five mathematical discrepancies in
`arXiv:2304.12248v1` ("MAC, a novel stochastic optimization method") under standard Lean axioms:

1. **Unit covariance vs. small-ball support**: A centered probability measure supported on
   `macBall d T` cannot have identity covariance whenever `T < d`, and `uniformOnBallMeasure 1 1`
   does not have covariance `1`.
2. **Penalty upper bound**: `macPenalty Q ρ x ≤ 1` fails when `ρ > 0` and `Q x < 0`.
3. **Domain invariance**: `macMean ... 1 ∈ D` can fail with positive probability under i.i.d. draws
   from an ambient measure `IsMACAmbientMeasure ν T` when `u₀ + U₀ ξᵢ` exits `D`.
4. **Local vs. global minimizers and boundary exit**: `macGlobalMins` on `macRestrictedSet` need
   not agree with `macGlobalMins D Q`, and both cumulative `macMean` and fresh-batch `macMeanFresh`
   can almost surely fail to converge to `u₀ + U₀ x̄` along `macConstrainedFilter` if
   `(u₀ + U₀ ·) '' macBall d T ⊈ D`.
5. **Missing convergence hypotheses**: Almost-sure convergence along `macConstrainedFilter` fails
   without `x̄ ∈ ν.support` or without `0 < γ 1 (β 1)`.

Shared 1-dimensional Euclidean helpers include `unitVec1`, `unitVec1_apply_zero`,
`isMACAmbientMeasure_uniformOnBallMeasure_of_sq_le`, `uniformOnBallMeasure_fin_one_ball`,
`macSamplePoints_step1`, `macMean_succ_of_eq`, and `macCovSqrt_succ_of_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2304_12248

section Helpers

/-- The standard basis vector in `EuclideanSpace ℝ (Fin 1)`. -/
def unitVec1 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℝ)

/-- Coordinate evaluation of `unitVec1` at `0`. -/
@[simp, grind =]
lemma unitVec1_apply_zero : unitVec1 0 = 1 := by simp [unitVec1]

private lemma smul_unitVec1_apply_zero (a : ℝ) : (a • unitVec1) 0 = a := by simp [unitVec1]

private lemma eq_smul_unitVec1 (x : EuclideanSpace ℝ (Fin 1)) : x = (x 0) • unitVec1 := by
  ext i; rw [Fin.eq_zero i, PiLp.smul_apply, smul_eq_mul]
  change x 0 = x 0 * unitVec1 0; rw [unitVec1_apply_zero, mul_one]

private lemma norm_sq_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_fin_one, Real.sqrt_sq_eq_abs]

private lemma toEuclideanCLM_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  ext i; rw [Matrix.toEuclideanCLM_apply_apply]; simp [Matrix.one_apply]

private def box1D (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | a ≤ x 0 ∧ x 0 ≤ b}

private lemma box1D_nonempty {a b : ℝ} (hab : a ≤ b) : (box1D a b).Nonempty := by
  refine ⟨a • unitVec1, ?_⟩
  change a ≤ (a • unitVec1) 0 ∧ (a • unitVec1) 0 ≤ b
  rw [smul_unitVec1_apply_zero]; exact ⟨le_rfl, hab⟩

private lemma zero_mem_box1D {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ box1D a b := ⟨by simpa using ha, by simpa using hb⟩

private lemma isCompact_box1D (a b : ℝ) : IsCompact (box1D a b) := by
  have hsub : box1D a b ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max |a| |b|) := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one]
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  exact (isCompact_closedBall 0 (max |a| |b|)).of_isClosed_subset
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)) hsub

private lemma convex_box1D (a b : ℝ) : Convex ℝ (box1D a b) := by
  intro x hx y hy u v hu hv huv
  have hx1 : a ≤ x.ofLp 0 := hx.1; have hx2 : x.ofLp 0 ≤ b := hx.2
  have hy1 : a ≤ y.ofLp 0 := hy.1; have hy2 : y.ofLp 0 ≤ b := hy.2
  refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · linarith [mul_le_mul_of_nonneg_left hx1 hu, mul_le_mul_of_nonneg_left hy1 hv,
      show u * a + v * a = a by linear_combination a * huv]
  · linarith [mul_le_mul_of_nonneg_left hx2 hu, mul_le_mul_of_nonneg_left hy2 hv,
      show u * b + v * b = b by linear_combination b * huv]

private lemma memLp_id_two_of_measure_macBall {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] {T : ℝ}
    (hball : ν (macBall d T) = 1) :
    0 ≤ T ∧ MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν := by
  have hT : 0 ≤ T := by
    by_contra hlt
    have hempty : macBall d T = ∅ := by
      ext x; simp only [mem_macBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hlt) (sq_nonneg _)
    rw [hempty, measure_empty] at hball; exact zero_ne_one hball
  have hnull : ν (macBall d T)ᶜ = 0 := by
    rw [measure_compl (isCompact_macBall d T).measurableSet (measure_ne_top ν _),
      measure_univ, hball, tsub_self]
  refine ⟨hT, MemLp.of_bound aestronglyMeasurable_id (Real.sqrt T) ?_⟩
  filter_upwards [ae_iff.mpr hnull] with x hx; exact Real.le_sqrt_of_sq_le (mem_macBall_iff.mp hx)

/-- Monotonicity of `IsMACAmbientMeasure` in the squared-radius threshold `T ≥ r ^ 2` for
`uniformOnBallMeasure d r`. -/
theorem isMACAmbientMeasure_uniformOnBallMeasure_of_sq_le {d : ℕ} [NeZero d]
    {r T : ℝ} (hr : 0 < r) (hT : r ^ 2 ≤ T) :
    IsMACAmbientMeasure (uniformOnBallMeasure d r) T := by
  have h := isMACAmbientMeasure_uniformOnBallMeasure d hr
  have : IsProbabilityMeasure (uniformOnBallMeasure d r) := h.isProbabilityMeasure
  refine ⟨h.isProbabilityMeasure, ?_, h.integral_id, h.exists_scalar_cov⟩
  have hsub : macBall d (r ^ 2) ⊆ macBall d T :=
    fun _ hx ↦ mem_macBall_iff.mpr ((mem_macBall_iff.mp hx).trans hT)
  exact le_antisymm prob_le_one (h.measure_macBall.symm.trans_le (measure_mono hsub))

/-- Exact real measure `r / R` of a sub-ball `Metric.ball c r ⊆ Metric.ball 0 R` under
`uniformOnBallMeasure 1 R`. -/
theorem uniformOnBallMeasure_fin_one_ball {c : EuclideanSpace ℝ (Fin 1)}
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hsub : Metric.ball c r ⊆ Metric.ball 0 R) :
    (uniformOnBallMeasure 1 R).real (Metric.ball c r) = r / R := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hvr : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (Metric.ball c r) =
      ENNReal.ofReal r * (volume : Measure (EuclideanSpace ℝ (Fin 1))) (Metric.ball 0 1) := by
    simpa [hfin] using
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 1))) c hr
  have hvR : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (Metric.ball 0 R) =
      ENNReal.ofReal R * (volume : Measure (EuclideanSpace ℝ (Fin 1))) (Metric.ball 0 1) := by
    simpa [hfin] using
      Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 1))) 0 hR
  set v₁ : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin 1))) (Metric.ball 0 1)
  have hv₁_pos : 0 < v₁ := Metric.measure_ball_pos volume 0 zero_lt_one
  have hv₁_lt : v₁ < ⊤ := (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top
  have hmeas_eq : uniformOnBallMeasure 1 R (Metric.ball c r) = ENNReal.ofReal (r / R) := by
    rw [uniformOnBallMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Set.inter_eq_self_of_subset_left hsub, hvr, hvR,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hR).ne') (Or.inl ENNReal.ofReal_ne_top)]
    calc (ENNReal.ofReal R)⁻¹ * v₁⁻¹ * (ENNReal.ofReal r * v₁)
        = (ENNReal.ofReal R)⁻¹ * ENNReal.ofReal r * (v₁⁻¹ * v₁) := by ring
      _ = (ENNReal.ofReal R)⁻¹ * ENNReal.ofReal r := by
          rw [ENNReal.inv_mul_cancel hv₁_pos.ne' hv₁_lt.ne, mul_one]
      _ = ENNReal.ofReal (r / R) := by rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hR]
  rw [Measure.real, hmeas_eq, ENNReal.toReal_ofReal (div_nonneg hr.le hR.le)]

private lemma frobenius_norm_one_fin_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  have hsq : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma smul_unitVec1_mem_macBall {c T : ℝ} (hc : c ^ 2 ≤ T) :
    c • unitVec1 ∈ macBall 1 T := by
  rw [mem_macBall_iff, norm_sq_fin_one, smul_unitVec1_apply_zero]; exact hc

private lemma smul_unitVec1_mem_support {c r : ℝ} (hr : 0 < r) (hc : |c| ≤ r) :
    c • unitVec1 ∈ (uniformOnBallMeasure 1 r).support := by
  rw [support_uniformOnBallMeasure 1 hr, Metric.mem_closedBall, dist_zero_right,
    norm_fin_one, smul_unitVec1_apply_zero]; exact hc

private lemma macGlobalMins_sq_sub {D : Set (EuclideanSpace ℝ (Fin 1))} {c : ℝ}
    (hc : c • unitVec1 ∈ D) : macGlobalMins D (fun x ↦ (x 0 - c) ^ 2) = {c • unitVec1} := by
  ext x; rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hx_min⟩
    have hle := hx_min (c • unitVec1) hc
    rw [smul_unitVec1_apply_zero, sub_self, zero_pow (by norm_num)] at hle
    rw [eq_smul_unitVec1 x, (by nlinarith : x 0 = c)]
  · rintro rfl; refine ⟨hc, fun y _ ↦ ?_⟩
    rw [smul_unitVec1_apply_zero, sub_self, zero_pow (by norm_num)]; exact sq_nonneg _

private lemma macBall_subset_box1D {r a b : ℝ} (hr : 0 ≤ r) (ha : a ≤ -r) (hb : r ≤ b) :
    ∀ x ∈ macBall 1 (r ^ 2), 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x ∈ box1D a b := by
  intro x hx; rw [mem_macBall_iff, norm_sq_fin_one] at hx
  have habs : |x 0| ≤ r := by
    simpa [Real.norm_eq_abs] using le_of_sq_le_sq (by simpa [abs_sq] using hx) hr
  rw [zero_add, toEuclideanCLM_one]
  exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

private lemma quad1D_ball_and_mins {a b r : ℝ} (hr : 0 < r) (ha : a ≤ -r) (hb : r ≤ b) :
    IsMACAmbientMeasure (uniformOnBallMeasure 1 r) (r ^ 2) ∧
    (∀ x ∈ macBall 1 (r ^ 2),
      (0 : EuclideanSpace ℝ (Fin 1)) + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x ∈ box1D a b) ∧
    macGlobalMins (macRestrictedSet (box1D a b) 0 1 (r ^ 2))
      (fun x ↦ ((0 + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x) 0 - r) ^ 2) = {r • unitVec1} ∧
    macGlobalMins (box1D a b) (fun x ↦ (x 0 - r) ^ 2) = {r • unitVec1} ∧
    r • unitVec1 ∈ (uniformOnBallMeasure 1 r).support := by
  have hsub := macBall_subset_box1D hr.le ha hb
  have hball : r • unitVec1 ∈ macBall 1 (r ^ 2) := smul_unitVec1_mem_macBall le_rfl
  have hD : r • unitVec1 ∈ box1D a b := by simpa using hsub (r • unitVec1) hball
  have hres : r • unitVec1 ∈ macRestrictedSet (box1D a b) 0 1 (r ^ 2) :=
    mem_macRestrictedSet_iff.mpr ⟨mem_macBall_iff.mp hball, hsub (r • unitVec1) hball⟩
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((0 + Matrix.toEuclideanCLM (𝕜 := ℝ) 1 x) 0 - r) ^ 2) = fun x ↦ (x 0 - r) ^ 2 := by
    funext x; rw [zero_add, toEuclideanCLM_one]
  refine ⟨isMACAmbientMeasure_uniformOnBallMeasure_of_sq_le hr le_rfl, hsub, ?_,
    macGlobalMins_sq_sub hD, smul_unitVec1_mem_support hr (by rw [abs_of_pos hr])⟩
  rw [hfun]; exact macGlobalMins_sq_sub hres

/-- Step-1 evaluation of `macSamplePoints` when `α 0 = 0`. -/
lemma macSamplePoints_step1 {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    {α : ℕ → ℕ} (hα0 : α 0 = 0) (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (U₀ : Matrix (Fin d) (Fin d) ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    macSamplePoints Q α γ u₀ U₀ ξ 1 i = u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ (ξ i) := by
  rw [macSamplePoints_succ Q α γ u₀ U₀ ξ 0 i, hα0]; simp [macMean_zero, macCovSqrt_zero]

/-- Rewriting `macMean ... (n + 1)` with concrete sample count `m = α (n + 1)` and inverse
temperature `g = γ (n + 1)`. -/
lemma macMean_succ_of_eq {d n m : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℕ → ℕ} {γ : ℕ → ℝ} {g : ℝ} {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hα : α (n + 1) = m) (hγ : γ (n + 1) = g) :
    macMean Q α γ u₀ U₀ ξ (n + 1) = ConsensusBased.softminPoint Q g
      (fun i : Fin m ↦ macSamplePoints Q α γ u₀ U₀ ξ (n + 1) i.1) := by
  rw [macMean_succ, hγ]; cases hα; rfl

/-- Rewriting `macCovSqrt ... (n + 1)` with concrete sample count `m = α (n + 1)` and inverse
temperature `g = γ (n + 1)`. -/
lemma macCovSqrt_succ_of_eq {d n m : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℕ → ℕ} {γ : ℕ → ℝ} {g : ℝ} {u₀ : EuclideanSpace ℝ (Fin d)}
    {U₀ : Matrix (Fin d) (Fin d) ℝ} {ξ : ℕ → EuclideanSpace ℝ (Fin d)}
    (hα : α (n + 1) = m) (hγ : γ (n + 1) = g) :
    macCovSqrt Q α γ u₀ U₀ ξ (n + 1) = WeightedCovariance.softmaxCovarianceSqrt Q g
      (fun i : Fin m ↦ macSamplePoints Q α γ u₀ U₀ ξ (n + 1) i.1) := by
  rw [macCovSqrt_succ, hγ]; cases hα; rfl

end Helpers

/-! ### Erratum 1: Unit covariance vs. small-ball support -/

section Erratum1

/-- No centered probability measure assigning mass `1` to `macBall d T` with `T < d` can have
identity covariance matrix. -/
theorem covMatrix_ne_one_of_measure_macBall {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] {T : ℝ}
    (hball : ν (macBall d T) = 1) (hmean : ∫ x, x ∂ν = 0) (hTd : T < (d : ℝ)) :
    TauCeti.covMatrix ν ≠ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨_, hmem2⟩ := memLp_id_two_of_measure_macBall hball
  have htrace_eq :=
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix ν hmem2 0
  simp only [sub_zero, hmean, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at htrace_eq
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hmem2
  have hnull : ν (macBall d T)ᶜ = 0 := by
    rw [measure_compl (isCompact_macBall d T).measurableSet (measure_ne_top ν _),
      measure_univ, hball, tsub_self]
  have hle : (TauCeti.covMatrix ν).trace ≤ T := by
    rw [← htrace_eq]
    calc ∫ x, ‖x‖ ^ 2 ∂ν ≤ ∫ _ : EuclideanSpace ℝ (Fin d), T ∂ν :=
          integral_mono_ae hint_sq (integrable_const T)
            (ae_iff.mpr hnull |>.mono fun _ hx ↦ mem_macBall_iff.mp hx)
      _ = T := by simp
  intro hcov; have htr : (TauCeti.covMatrix ν).trace = (d : ℝ) := by rw [hcov]; simp
  linarith

/-- For any `d ≥ 1` and `T < 1`, no centered probability measure supported on `macBall d T` has
identity covariance matrix. -/
theorem not_exists_unitCov_ambient_of_lt_one {d : ℕ} [NeZero d] {T : ℝ} (hT : T < 1) :
    ¬ ∃ ν : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure ν ∧ ν (macBall d T) = 1 ∧
      ∫ x, x ∂ν = 0 ∧ TauCeti.covMatrix ν = (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rintro ⟨ν, _, hball, hmean, hcov⟩
  exact covMatrix_ne_one_of_measure_macBall hball hmean
    (hT.trans_le (by exact_mod_cast NeZero.pos d)) hcov

/-- In dimension `d = 1`, `uniformOnBallMeasure 1 1` does not have covariance `1`. -/
theorem covMatrix_uniformOnBallMeasure_one_ne_one :
    TauCeti.covMatrix (uniformOnBallMeasure 1 1) ≠ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  set μ : Measure (EuclideanSpace ℝ (Fin 1)) := uniformOnBallMeasure 1 1
  have hamb := isMACAmbientMeasure_uniformOnBallMeasure 1 zero_lt_one
  have : IsProbabilityMeasure μ := hamb.isProbabilityMeasure
  have hball : μ (macBall 1 1) = 1 := by simpa [μ] using hamb.measure_macBall
  have hmean : ∫ x, x ∂μ = 0 := hamb.integral_id
  obtain ⟨_, hmem2⟩ := memLp_id_two_of_measure_macBall hball
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hmem2
  set B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_real : μ.real B = 1 / 2 := by
    simpa [B, μ] using uniformOnBallMeasure_fin_one_ball (c := 0) (by norm_num) zero_lt_one
      (Metric.ball_subset_ball (by norm_num))
  have hBc_real : μ.real Bᶜ = 1 / 2 := by
    rw [Measure.real, measure_compl hB_meas (measure_ne_top μ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    change 1 - μ.real B = 1 / 2; linarith
  have hsplit : ∫ x, ‖x‖ ^ 2 ∂μ = (∫ x in B, ‖x‖ ^ 2 ∂μ) + ∫ x in Bᶜ, ‖x‖ ^ 2 ∂μ :=
    (integral_add_compl hB_meas hint_sq).symm
  have hB_le : ∫ x in B, ‖x‖ ^ 2 ∂μ ≤ 1 / 8 := by
    have hle : ∫ x in B, ‖x‖ ^ 2 ∂μ ≤ ∫ _ in B, (1 / 4 : ℝ) ∂μ := by
      refine setIntegral_mono_on hint_sq.integrableOn
        (integrableOn_const (measure_ne_top μ _)) hB_meas fun x hx ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      linarith [sq_le_sq' (by linarith [norm_nonneg x]) hx.le]
    rw [setIntegral_const, smul_eq_mul, hB_real] at hle; linarith
  have hnull : μ (macBall 1 1)ᶜ = 0 := by
    rw [measure_compl (isCompact_macBall 1 1).measurableSet (measure_ne_top μ _),
      measure_univ, hball, tsub_self]
  have hBc_le : ∫ x in Bᶜ, ‖x‖ ^ 2 ∂μ ≤ 1 / 2 := by
    have hle : ∫ x in Bᶜ, ‖x‖ ^ 2 ∂μ ≤ ∫ _ in Bᶜ, (1 : ℝ) ∂μ :=
      integral_mono_ae hint_sq.integrableOn (integrableOn_const (measure_ne_top μ _))
        (ae_restrict_of_ae (ae_iff.mpr hnull |>.mono fun _ hx ↦ mem_macBall_iff.mp hx))
    rw [setIntegral_const, smul_eq_mul, hBc_real] at hle; linarith
  have htrace_eq :=
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix μ hmem2 0
  simp only [sub_zero, hmean, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at htrace_eq
  intro hcov; have htr : (TauCeti.covMatrix μ).trace = 1 := by rw [hcov]; simp
  linarith

end Erratum1

/-! ### Erratum 2: Penalty upper bound fails for negative objective values -/

section Erratum2

/-- The exponential penalty `macPenalty Q ρ x` can exceed `1` when `0 ≤ ρ` and `Q x < 0`. -/
theorem exists_macPenalty_gt_one :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      0 ≤ ρ ∧ x ∈ D ∧ 1 < macPenalty Q ρ x := by
  refine ⟨Metric.closedBall 0 1, fun _ ↦ -1, 1, 0,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall 0 1,
    convex_closedBall 0 1, continuous_const, zero_le_one,
    Metric.mem_closedBall_self zero_le_one, ?_⟩
  rw [macPenalty_def]; simp [Real.one_lt_exp_iff]

end Erratum2

/-! ### Erratum 3: Iterates need not remain in `D` -/

section Erratum3

/-- `macMean ... 1` can exit a compact convex domain `D` with strictly positive probability under
i.i.d. draws from an ambient measure `IsMACAmbientMeasure ν T` even when `u₀ ∈ D`, `U₀.PosDef`,
`0 < T < 1 / 4`, and `Q` has a unique global minimizer on `D`. -/
theorem exists_macMean_not_mem_domain.{u} :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
      (N : ℕ) (g : ℝ) (xStar : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
      IsMACAmbientMeasure ν T ∧ IsMACSchedule α γ β ∧
      0 < α 1 (β 1) ∧ 0 < γ 1 (β 1) ∧ 0 < N ∧ 0 < g ∧
      macGlobalMins D Q = {xStar} ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ P → (∀ i, HasLaw (ξ i) ν P) →
        ¬ (∀ᵐ ω ∂P,
          macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ (fun i ↦ ξ i ω) 1 ∈ D) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := box1D 0 1
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
  let u₀ : EuclideanSpace ℝ (Fin 1) := (1 / 12 : ℝ) • unitVec1
  let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := 1 / 9
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := uniformOnBallMeasure 1 (1 / 3)
  let α : ℕ → ℕ → ℕ := fun m M ↦ m + M
  let γ : ℕ → ℕ → ℕ := fun m M ↦ m + M
  let β : ℕ → ℕ := id
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  have hamb : IsMACAmbientMeasure ν T :=
    isMACAmbientMeasure_uniformOnBallMeasure_of_sq_le (by norm_num) (by norm_num [T])
  have hsched : IsMACSchedule α γ β :=
    ⟨isMACDoubleSeq_add, isMACDoubleSeq_add, rfl, monotone_id, rfl⟩
  have hmin_D : macGlobalMins D Q = {xStar} := by
    have hQ_sub : Q = fun x ↦ (x 0 - 0) ^ 2 := by funext x; dsimp only [Q]; rw [sub_zero]
    rw [hQ_sub, show xStar = (0 : ℝ) • unitVec1 by simp [xStar]]
    exact macGlobalMins_sq_sub (by simpa using zero_mem_box1D le_rfl zero_le_one)
  refine ⟨D, Q, u₀, U₀, T, ν, α, γ, β, 1, 1, xStar,
    box1D_nonempty zero_le_one, isCompact_box1D 0 1, convex_box1D 0 1,
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).pow 2,
    ⟨by dsimp only [u₀]; rw [smul_unitVec1_apply_zero]; norm_num,
     by dsimp only [u₀]; rw [smul_unitVec1_apply_zero]; norm_num⟩,
    Matrix.PosDef.one, by norm_num, by norm_num, hamb, hsched, by simp [α, β], by simp [γ, β],
    zero_lt_one, zero_lt_one, hmin_D, ?_⟩
  intro Ω _ P _ ξ h_indep h_law hae
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball ((-1 / 4 : ℝ) • unitVec1) (1 / 12)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_sub : B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 3) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hx
    have hnorm : ‖(-1 / 4 : ℝ) • unitVec1‖ = 1 / 4 := by
      rw [norm_fin_one, smul_unitVec1_apply_zero]; norm_num
    calc ‖x‖ = ‖(x - (-1 / 4 : ℝ) • unitVec1) + (-1 / 4 : ℝ) • unitVec1‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - (-1 / 4 : ℝ) • unitVec1‖ + ‖(-1 / 4 : ℝ) • unitVec1‖ := norm_add_le _ _
      _ < 1 / 3 := by linarith
  have hB_real : ν.real B = 1 / 4 :=
    (uniformOnBallMeasure_fin_one_ball (by norm_num) (by norm_num) hB_sub).trans (by norm_num)
  have hνB_ne : ν B ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hB_real; norm_num at hB_real
  have hB_shift : ∀ z ∈ B, u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ z ∈ box1D (-1) (-1 / 12) :=
    fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm, norm_fin_one, PiLp.sub_apply,
        smul_unitVec1_apply_zero] at hz
      dsimp only [u₀, U₀]; rw [toEuclideanCLM_one]
      refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, smul_unitVec1_apply_zero]
      · linarith [(abs_lt.mp hz).1]
      · linarith [(abs_lt.mp hz).2]
  have hsub_compl : ξ 0 ⁻¹' B ∩ ξ 1 ⁻¹' B ⊆
      {ω | ¬ macMean Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun i ↦ ξ i ω) 1 ∈ D} :=
    fun ω ⟨h0, h1⟩ hD ↦ by
      have : NeZero (macAlpha α β 1 1) := ⟨by simp [macAlpha_apply, α, β]⟩
      have hpts : ∀ i : Fin (macAlpha α β 1 1),
          macSamplePoints Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀ (fun j ↦ ξ j ω) 1 i ∈
            box1D (-1) (-1 / 12) := fun i ↦ by
        rw [macSamplePoints_step1 Q (macAlpha_zero_step hsched 1)]
        have hi : i.1 < 2 := by simpa [macAlpha_apply, α, β] using i.isLt
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1
        · rw [hi0]; exact hB_shift _ h0
        · rw [hi1]; exact hB_shift _ h1
      have hm := macMean_mem_convex_of_samplePoints Q (macAlpha α β 1) (macGamma γ β 1) u₀ U₀
        (fun j ↦ ξ j ω) 0 (convex_box1D (-1) (-1 / 12)) hpts
      linarith [hD.1, hm.2]
  have hzero : P (ξ 0 ⁻¹' B ∩ ξ 1 ⁻¹' B) = 0 := measure_mono_null hsub_compl (ae_iff.mp hae)
  have hP0 : P (ξ 0 ⁻¹' B) = ν B := (h_law 0).measure_eq (p := (· ∈ B)) hB_meas
  have hP1 : P (ξ 1 ⁻¹' B) = ν B := (h_law 1).measure_eq (p := (· ∈ B)) hB_meas
  have hmul : P (ξ 0 ⁻¹' B ∩ ξ 1 ⁻¹' B) = ν B * ν B := by
    rw [(h_indep.indepFun zero_ne_one).measure_inter_preimage_eq_mul B B hB_meas hB_meas, hP0, hP1]
  exact mul_ne_zero hνB_ne hνB_ne (hmul.symm.trans hzero)

end Erratum3

/-! ### Erratum 4: Local vs. global minimizers and boundary exit -/

section Erratum4

/-- Uniqueness of the global minimizer of `x ↦ Q (u₀ + U₀ x)` on `macRestrictedSet D u₀ U₀ T`
does not imply that `macGlobalMins D Q` coincides with the image of that minimizer. -/
theorem exists_unique_argmin_restricted_ne_globalMins :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (xBar : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} ∧
      macGlobalMins D Q ≠ {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := box1D (-2) 2
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 - 2) ^ 2
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0
  let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := 1 / 9
  let xBar : EuclideanSpace ℝ (Fin 1) := (1 / 3 : ℝ) • unitVec1
  have hres_eq : macRestrictedSet D u₀ U₀ T = macBall 1 ((1 / 3 : ℝ) ^ 2) := by
    rw [show T = (1 / 3 : ℝ) ^ 2 by norm_num [T]]
    ext x; rw [mem_macRestrictedSet_iff, mem_macBall_iff]
    exact ⟨fun h ↦ h.1, fun h ↦
      ⟨h, macBall_subset_box1D (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num) x
        (mem_macBall_iff.mpr h)⟩⟩
  have hmin_res :
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} := by
    have hfun : (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = Q := by
      funext x; dsimp only [u₀, U₀]; rw [zero_add, toEuclideanCLM_one]
    rw [hres_eq, hfun]; ext x; rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
    have hxBar_mem : xBar ∈ macBall 1 ((1 / 3 : ℝ) ^ 2) := smul_unitVec1_mem_macBall le_rfl
    constructor
    · rintro ⟨hx_res, hx_min⟩
      rw [mem_macBall_iff, norm_sq_fin_one] at hx_res
      have hx_le : x 0 ≤ 1 / 3 :=
        (abs_le.mp (le_of_sq_le_sq (by simpa [abs_sq] using hx_res) (by norm_num))).2
      have hle := hx_min xBar hxBar_mem
      dsimp only [Q, xBar] at hle; rw [smul_unitVec1_apply_zero] at hle
      rw [eq_smul_unitVec1 x, (by nlinarith : x 0 = 1 / 3)]
    · rintro rfl; refine ⟨hxBar_mem, fun y hy ↦ ?_⟩
      rw [mem_macBall_iff, norm_sq_fin_one] at hy
      have hy_le : y 0 ≤ 1 / 3 :=
        (abs_le.mp (le_of_sq_le_sq (by simpa [abs_sq] using hy) (by norm_num))).2
      dsimp only [Q, xBar]; rw [smul_unitVec1_apply_zero]; nlinarith
  have h2_mem : (2 : ℝ) • unitVec1 ∈ D :=
    ⟨by dsimp only [D, box1D]; rw [smul_unitVec1_apply_zero]; norm_num,
     by dsimp only [D, box1D]; rw [smul_unitVec1_apply_zero]⟩
  refine ⟨D, Q, u₀, U₀, T, xBar,
    box1D_nonempty (by norm_num), isCompact_box1D (-2) 2, convex_box1D (-2) 2,
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).pow 2,
    zero_mem_box1D (by norm_num) (by norm_num), Matrix.PosDef.one, by norm_num, by norm_num,
    hmin_res, ?_⟩
  rw [macGlobalMins_sq_sub h2_mem]; intro heq
  have hmem : (2 : ℝ) • unitVec1 ∈ ({u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} :
      Set (EuclideanSpace ℝ (Fin 1))) := heq ▸ rfl
  rw [Set.mem_singleton_iff] at hmem; dsimp only [u₀, U₀, xBar] at hmem
  rw [zero_add, toEuclideanCLM_one] at hmem
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hmem
  rw [smul_unitVec1_apply_zero, smul_unitVec1_apply_zero] at hcoord; norm_num at hcoord

/-- Even when `xBar ∈ ν.support`, `macGlobalMins (macRestrictedSet D u₀ U₀ T) (...) = {xBar}`,
`macGlobalMins D Q = {u₀ + U₀ xBar}`, and `0 < α 1 (β 1), 0 < γ 1 (β 1)`, if
`(u₀ + U₀ ·) '' macBall 1 T ⊈ D`, both cumulative `macMean` and fresh-batch `macMeanFresh` can
almost surely fail to converge to `u₀ + U₀ xBar` along `macConstrainedFilter`. -/
theorem exists_macMean_not_tendsto_globalMin_when_ball_not_subset.{u} :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
      (xBar : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
      IsMACAmbientMeasure ν T ∧ IsMACSchedule α γ β ∧
      0 < α 1 (β 1) ∧ 0 < γ 1 (β 1) ∧
      ¬ ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D) ∧
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} ∧
      macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} ∧
      xBar ∈ ν.support ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ P → (∀ i, HasLaw (ξ i) ν P) →
        ∀ᵐ ω ∂P, ¬ Tendsto
          (fun q : ℕ × ℕ × ℝ ↦
            macMean Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun i ↦ ξ i ω) q.1)
          macConstrainedFilter (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar))) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P → (∀ n i, HasLaw (ξ n i) ν P) →
        ∀ᵐ ω ∂P, ¬ Tendsto
          (fun q : ℕ × ℕ × ℝ ↦
            macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
              (fun n i ↦ ξ n i ω) q.1)
          macConstrainedFilter (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar))) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := box1D 0 2
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 + 1 / 4) ^ 2
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0
  let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := 1 / 9
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := uniformOnBallMeasure 1 (1 / 3)
  let α : ℕ → ℕ → ℕ := fun m M ↦ m + M
  let γ : ℕ → ℕ → ℕ := fun m M ↦ m + M
  let β : ℕ → ℕ := id
  let xBar : EuclideanSpace ℝ (Fin 1) := 0
  let D_amb : Set (EuclideanSpace ℝ (Fin 1)) := box1D (-2) 2
  let xAmb : EuclideanSpace ℝ (Fin 1) := (-1 / 4 : ℝ) • unitVec1
  have hQ_cont : Continuous Q :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).add continuous_const).pow 2
  have hamb : IsMACAmbientMeasure ν T :=
    isMACAmbientMeasure_uniformOnBallMeasure_of_sq_le (by norm_num) (by norm_num [T])
  have hsched : IsMACSchedule α γ β :=
    ⟨isMACDoubleSeq_add, isMACDoubleSeq_add, rfl, monotone_id, rfl⟩
  have hα1 : 0 < α 1 (β 1) := by simp [α, β]
  have hγ1 : 0 < γ 1 (β 1) := by simp [γ, β]
  have hxBar_eq : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar = 0 := by simp [u₀, U₀, xBar]
  have hxAmb_eq : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xAmb = xAmb := by
    dsimp only [u₀, U₀]; rw [zero_add, toEuclideanCLM_one]
  have hxAmb_ball : xAmb ∈ macBall 1 T := smul_unitVec1_mem_macBall (by norm_num [T])
  have hnot_sub : ¬ ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D) := by
    intro hsub
    have hmem := hsub ⟨xAmb, hxAmb_ball, hxAmb_eq⟩
    have hle := hmem.1; dsimp only [xAmb] at hle; rw [smul_unitVec1_apply_zero] at hle
    norm_num at hle
  have hmin_D : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} := by
    rw [hxBar_eq]; ext x; rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
    have h0D : (0 : EuclideanSpace ℝ (Fin 1)) ∈ D := zero_mem_box1D le_rfl (by norm_num)
    constructor
    · rintro ⟨hxD, hx_min⟩
      have hle := hx_min 0 h0D; dsimp only [Q] at hle
      have hx0 : 0 ≤ x 0 := hxD.1
      have h00 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      rw [h00] at hle
      rw [eq_smul_unitVec1 x, (by nlinarith : x 0 = 0), zero_smul]
    · rintro rfl; refine ⟨h0D, fun y hy ↦ ?_⟩
      dsimp only [Q]; have hy0 : 0 ≤ y 0 := hy.1
      have h00 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      rw [h00]; nlinarith
  have hmin_res :
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} :=
    macGlobalMins_restricted_eq_singleton_of_globalMins (by simp [xBar, T]) Matrix.PosDef.one hmin_D
  have hsupp : xBar ∈ ν.support := by
    have h := smul_unitVec1_mem_support (c := 0) (r := 1 / 3) (by norm_num) (by norm_num)
    rwa [zero_smul] at h
  have himg_amb : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D_amb := by
    rintro _ ⟨x, hx, rfl⟩
    rw [show T = (1 / 3 : ℝ) ^ 2 by norm_num [T]] at hx
    exact macBall_subset_box1D (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num) x hx
  have hxAmb_supp : xAmb ∈ ν.support := smul_unitVec1_mem_support (by norm_num) (by norm_num)
  have hint_amb : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xAmb ∈ interior D_amb := by
    rw [hxAmb_eq, mem_interior]
    refine ⟨Metric.ball 0 1, fun y hy ↦ ?_, Metric.isOpen_ball, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_fin_one] at hy
      exact ⟨by linarith [(abs_lt.mp hy).1], by linarith [(abs_lt.mp hy).2]⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_fin_one]
      dsimp only [xAmb]; rw [smul_unitVec1_apply_zero]; norm_num
  have hmin_amb : macGlobalMins D_amb Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xAmb} := by
    rw [hxAmb_eq]
    have hQ_sub : Q = fun x ↦ (x 0 - (-1 / 4)) ^ 2 := by funext x; dsimp only [Q]; ring_nf
    rw [hQ_sub]; exact macGlobalMins_sq_sub (himg_amb ⟨xAmb, hxAmb_ball, hxAmb_eq⟩)
  have hsched_rate : ∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
      (α n (β n) : ℝ) ≤ C * Real.exp (M * (γ n (β n) : ℝ)) := by
    refine ⟨1, zero_lt_one, 1, zero_le_one, fun n ↦ ?_⟩
    simp only [α, γ, β, id_eq, one_mul]
    linarith [Real.add_one_le_exp ((n + n : ℕ) : ℝ)]
  have hne : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xAmb ≠
      u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar := by
    rw [hxAmb_eq, hxBar_eq]; intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    dsimp only [xAmb] at hc; simp [unitVec1_apply_zero] at hc
  refine ⟨D, Q, u₀, U₀, T, ν, α, γ, β, xBar,
    box1D_nonempty (by norm_num), isCompact_box1D 0 2, convex_box1D 0 2, hQ_cont,
    zero_mem_box1D le_rfl (by norm_num), Matrix.PosDef.one, by norm_num, by norm_num,
    hamb, hsched, hα1, hγ1, hnot_sub, hmin_res, hmin_D, hsupp, ?_, ?_⟩
  · intro Ω _ P _ ξ h_indep h_law
    filter_upwards [ae_tendsto_mac_cumulative (isCompact_box1D (-2) 2) (convex_box1D (-2) 2)
      hQ_cont.continuousOn hamb himg_amb hxAmb_supp hint_amb hmin_amb hsched hα1 hγ1 hsched_rate
      ξ h_indep h_law] with ω hω htend
    exact hne (tendsto_nhds_unique hω.2.2.1 htend)
  · intro Ω _ P _ ξ h_indep h_law
    filter_upwards [ae_tendsto_macFresh hQ_cont.continuousOn Matrix.PosDef.one (by norm_num [T])
      hamb himg_amb hxAmb_supp hmin_amb hsched hα1 hγ1 ξ h_indep h_law] with ω hω htend
    exact hne (tendsto_nhds_unique hω.2.2.1 htend)

end Erratum4

/-! ### Erratum 5: Missing hypotheses `x̄ ∈ ν.support` and `0 < γ 1 (β 1)` -/

section Erratum5

private def alpha5 (m M : ℕ) : ℕ := 2 ^ (m + M) - 1

private lemma isMACDoubleSeq_alpha5 : IsMACDoubleSeq alpha5 := by
  refine ⟨fun m₁ m₂ M₁ M₂ hm hM ↦ ?_, fun M K ↦ ⟨K + 1, ?_⟩, fun m K ↦ ⟨K + 1, ?_⟩⟩
  · exact Nat.sub_le_sub_right (Nat.pow_le_pow_right zero_lt_two (Nat.add_le_add hm hM)) 1
  · have h1 : K + 1 ≤ 2 ^ (K + 1) := Nat.lt_two_pow_self.le
    have h2 : 2 ^ (K + 1) ≤ 2 ^ (K + 1 + M) := Nat.pow_le_pow_right zero_lt_two (by omega)
    change K ≤ 2 ^ (K + 1 + M) - 1; omega
  · have h1 : K + 1 ≤ 2 ^ (K + 1) := Nat.lt_two_pow_self.le
    have h2 : 2 ^ (K + 1) ≤ 2 ^ (m + (K + 1)) := Nat.pow_le_pow_right zero_lt_two (by omega)
    change K ≤ 2 ^ (m + (K + 1)) - 1; omega

private noncomputable def q5 (x : EuclideanSpace ℝ (Fin 1)) : ℝ := min 1 (6 * |x 0 - 1 / 3|)

private lemma q5_eq_one_of_norm_lt {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1 / 6) :
    q5 x = 1 := by
  rw [norm_fin_one] at hx
  have h1 : 1 / 6 < |x 0 - 1 / 3| := by
    have htri := abs_sub_abs_le_abs_sub (1 / 3 : ℝ) (x 0)
    rw [abs_sub_comm, abs_of_pos (by norm_num)] at htri; linarith [abs_nonneg (x 0)]
  exact min_eq_left (by linarith)

private lemma macStep_uniform_contraction (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
    (α : ℕ → ℕ) (γ : ℕ → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin 1))
    (hξ : ∀ i, ‖ξ i‖ ≤ 1 / 12) (k : ℕ)
    (hα1 : 0 < α (k + 1)) (hα_ratio : 4 * α (k + 1) ≤ α (k + 2))
    (hw1 : ∀ i : Fin (α (k + 1)),
      Finset.univ.softmax (fun j : Fin (α (k + 1)) ↦
        -(γ (k + 1) * Q (macSamplePoints Q α γ 0 1 ξ (k + 1) j.1))) i = (α (k + 1) : ℝ)⁻¹)
    (hw2 : ∀ i : Fin (α (k + 2)),
      Finset.univ.softmax (fun j : Fin (α (k + 2)) ↦
        -(γ (k + 2) * Q (macSamplePoints Q α γ 0 1 ξ (k + 2) j.1))) i = (α (k + 2) : ℝ)⁻¹) :
    ‖macMean Q α γ 0 1 ξ (k + 2) - macMean Q α γ 0 1 ξ (k + 1)‖ ≤
      ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ * (1 / 12) ∧
    ‖macCovSqrt Q α γ 0 1 ξ (k + 2)‖ ≤ (3 / 5 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ := by
  have hα2 : 0 < α (k + 2) := by omega
  have hα_le : α (k + 1) ≤ α (k + 2) := by omega
  have : NeZero (α (k + 1)) := ⟨hα1.ne'⟩; have : NeZero (α (k + 2)) := ⟨hα2.ne'⟩
  have huk_eq : macMean Q α γ 0 1 ξ (k + 1) =
      (α (k + 1) : ℝ)⁻¹ • ∑ i ∈ Finset.range (α (k + 1)),
        macSamplePoints Q α γ 0 1 ξ (k + 1) i := by
    rw [macMean_succ Q α γ 0 1 ξ k, ← WeightedCovariance.weightedMean_softmax_eq_softminPoint,
      WeightedCovariance.weightedMean_def]
    simp_rw [hw1, ← Finset.smul_sum, Fin.sum_univ_eq_sum_range]
  have hsum_old : ∑ i ∈ Finset.range (α (k + 1)), macSamplePoints Q α γ 0 1 ξ (k + 1) i =
      (α (k + 1) : ℝ) • macMean Q α γ 0 1 ξ (k + 1) := by
    rw [huk_eq, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hα1.ne'), one_smul]
  have huk2_eq : macMean Q α γ 0 1 ξ (k + 2) =
      (α (k + 2) : ℝ)⁻¹ • ∑ i ∈ Finset.range (α (k + 2)),
        macSamplePoints Q α γ 0 1 ξ (k + 2) i := by
    rw [macMean_succ Q α γ 0 1 ξ (k + 1),
      ← WeightedCovariance.weightedMean_softmax_eq_softminPoint,
      WeightedCovariance.weightedMean_def]
    simp_rw [hw2, ← Finset.smul_sum, Fin.sum_univ_eq_sum_range]
  have hdiff_eq : macMean Q α γ 0 1 ξ (k + 2) - macMean Q α γ 0 1 ξ (k + 1) =
      (α (k + 2) : ℝ)⁻¹ • ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α γ 0 1 ξ (k + 1)) (ξ i) := by
    rw [huk2_eq, ← Finset.sum_range_add_sum_Ico _ hα_le]
    have h1 : ∑ i ∈ Finset.range (α (k + 1)), macSamplePoints Q α γ 0 1 ξ (k + 2) i =
        (α (k + 1) : ℝ) • macMean Q α γ 0 1 ξ (k + 1) := by
      rw [← hsum_old]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [macSamplePoints_succ Q α γ 0 1 ξ (k + 1) i,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hi) hnot]
    have h2 : ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)), macSamplePoints Q α γ 0 1 ξ (k + 2) i =
        ((α (k + 2) - α (k + 1) : ℕ) : ℝ) • macMean Q α γ 0 1 ξ (k + 1) +
        ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α γ 0 1 ξ (k + 1)) (ξ i) := by
      calc ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)), macSamplePoints Q α γ 0 1 ξ (k + 2) i
          = ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)), (macMean Q α γ 0 1 ξ (k + 1) +
              Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α γ 0 1 ξ (k + 1)) (ξ i)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [macSamplePoints_succ Q α γ 0 1 ξ (k + 1) i,
              ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (Finset.mem_Ico.mp hi).1)]
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico]; norm_cast
    rw [h1, h2, ← add_assoc, ← add_smul,
      show (α (k + 1) : ℝ) + ((α (k + 2) - α (k + 1) : ℕ) : ℝ) = (α (k + 2) : ℝ) from by
        exact_mod_cast Nat.add_sub_cancel' hα_le,
      smul_add, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hα2.ne'),
      one_smul, add_sub_cancel_left]
  have hdiff_le : ‖macMean Q α γ 0 1 ξ (k + 2) - macMean Q α γ 0 1 ξ (k + 1)‖ ≤
      ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ * (1 / 12) := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hcard : ((α (k + 2) - α (k + 1) : ℕ) : ℝ) ≤ (α (k + 2) : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    calc (α (k + 2) : ℝ)⁻¹ * ‖∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
            Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α γ 0 1 ξ (k + 1)) (ξ i)‖
        ≤ (α (k + 2) : ℝ)⁻¹ * ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α γ 0 1 ξ (k + 1)) (ξ i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (α (k + 2) : ℝ)⁻¹ * ∑ _i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
            (‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ * (1 / 12)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            (WeightedCovariance.norm_toEuclideanCLM_le_frobenius _ _).trans
              (mul_le_mul_of_nonneg_left (hξ i) (norm_nonneg _))) (by positivity)
      _ = ((α (k + 2) - α (k + 1) : ℕ) : ℝ) / (α (k + 2) : ℝ) *
            (‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ * (1 / 12)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ 1 * (‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ * (1 / 12)) :=
          mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hcard (Nat.cast_nonneg _)) (by positivity)
      _ = ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ * (1 / 12) := one_mul _
  have hcov_prev : ∑ i ∈ Finset.range (α (k + 1)),
      ‖macSamplePoints Q α γ 0 1 ξ (k + 1) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2 =
        (α (k + 1) : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2 := by
    rw [macCovSqrt_succ Q α γ 0 1 ξ k, WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
      WeightedCovariance.softmaxCovariance_def, WeightedCovariance.trace_weightedCovariance,
      WeightedCovariance.weightedMean_softmax_eq_softminPoint, ← macMean_succ Q α γ 0 1 ξ k]
    simp_rw [hw1]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦
        ‖macSamplePoints Q α γ 0 1 ξ (k + 1) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2),
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hα1.ne'), one_mul]
  have hcov_next : ‖macCovSqrt Q α γ 0 1 ξ (k + 2)‖ ^ 2 ≤
      ((3 / 5 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖) ^ 2 := by
    rw [macCovSqrt_succ Q α γ 0 1 ξ (k + 1),
      WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
      WeightedCovariance.softmaxCovariance_def]
    have hw_sum2 : ∑ _i : Fin (α (k + 2)), (α (k + 2) : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hα2.ne')]
    have hpa2 := WeightedCovariance.norm_sq_weightedMean_sub_add_trace_weightedCovariance
      hw_sum2 (fun i : Fin (α (k + 2)) ↦ macSamplePoints Q α γ 0 1 ξ (k + 2) i.1)
      (macMean Q α γ 0 1 ξ (k + 1))
    simp_rw [hw2]
    have htr2 : (WeightedCovariance.weightedCovariance (fun _ : Fin (α (k + 2)) ↦ (α (k + 2) : ℝ)⁻¹)
          (fun i : Fin (α (k + 2)) ↦ macSamplePoints Q α γ 0 1 ξ (k + 2) i.1)).trace ≤
        (α (k + 2) : ℝ)⁻¹ * ∑ i ∈ Finset.range (α (k + 2)),
          ‖macSamplePoints Q α γ 0 1 ξ (k + 2) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2 := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ (α (k + 2) : ℝ)⁻¹ *
        ‖macSamplePoints Q α γ 0 1 ξ (k + 2) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2)]
      linarith [sq_nonneg
        ‖WeightedCovariance.weightedMean (fun _ : Fin (α (k + 2)) ↦ (α (k + 2) : ℝ)⁻¹)
          (fun i : Fin (α (k + 2)) ↦ macSamplePoints Q α γ 0 1 ξ (k + 2) i.1) -
          macMean Q α γ 0 1 ξ (k + 1)‖]
    rw [← Finset.sum_range_add_sum_Ico _ hα_le] at htr2
    have h_old : ∑ i ∈ Finset.range (α (k + 1)),
        ‖macSamplePoints Q α γ 0 1 ξ (k + 2) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2 =
        (α (k + 1) : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2 := by
      rw [← hcov_prev]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [macSamplePoints_succ Q α γ 0 1 ξ (k + 1) i,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hi) hnot]
    have h_new : ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
        ‖macSamplePoints Q α γ 0 1 ξ (k + 2) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2 ≤
        (α (k + 2) : ℝ) * ((1 / 144 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2) := by
      have hterm : ∀ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
          ‖macSamplePoints Q α γ 0 1 ξ (k + 2) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2 ≤
            (1 / 144 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2 := fun i hi ↦ by
        rw [macSamplePoints_succ Q α γ 0 1 ξ (k + 1) i,
          ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (Finset.mem_Ico.mp hi).1),
          add_sub_cancel_left]
        have hnorm := (WeightedCovariance.norm_toEuclideanCLM_le_frobenius
          (macCovSqrt Q α γ 0 1 ξ (k + 1)) (ξ i)).trans
          (mul_le_mul_of_nonneg_left (hξ i) (norm_nonneg _))
        have h0 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α γ 0 1 ξ (k + 1)) (ξ i)‖ :=
          norm_nonneg _
        have hnn : 0 ≤ ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ * (1 / 12) :=
          mul_nonneg (norm_nonneg _) (by norm_num)
        linarith [sq_le_sq' (by linarith) hnorm]
      calc ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
              ‖macSamplePoints Q α γ 0 1 ξ (k + 2) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2
          ≤ ∑ _i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
              ((1 / 144 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2) := Finset.sum_le_sum hterm
        _ = ((α (k + 2) - α (k + 1) : ℕ) : ℝ) *
              ((1 / 144 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ (α (k + 2) : ℝ) * ((1 / 144 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)
    have hratR : (α (k + 1) : ℝ) / (α (k + 2) : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hα2) (by norm_num)]
      exact_mod_cast (by omega : α (k + 1) * 4 ≤ 1 * α (k + 2))
    refine htr2.trans ?_; rw [h_old]
    calc (α (k + 2) : ℝ)⁻¹ * ((α (k + 1) : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2 +
            ∑ i ∈ Finset.Ico (α (k + 1)) (α (k + 2)),
              ‖macSamplePoints Q α γ 0 1 ξ (k + 2) i - macMean Q α γ 0 1 ξ (k + 1)‖ ^ 2)
        ≤ (α (k + 2) : ℝ)⁻¹ * ((α (k + 1) : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2 +
            (α (k + 2) : ℝ) * ((1 / 144 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right h_new _) (by positivity)
      _ = ((α (k + 1) : ℝ) / (α (k + 2) : ℝ) + 1 / 144) *
            ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2 := by
          rw [mul_add, ← mul_assoc, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hα2.ne'), one_mul, div_eq_inv_mul]; ring
      _ ≤ (1 / 4 + 1 / 144) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (add_le_add_left hratR _) (sq_nonneg _)
      _ ≤ ((3 / 5 : ℝ) * ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg ‖macCovSqrt Q α γ 0 1 ξ (k + 1)‖]
  exact ⟨hdiff_le, le_of_sq_le_sq hcov_next (mul_nonneg (by norm_num) (norm_nonneg _))⟩

private lemma erratum5_iterate_bounds (α' : ℕ → ℕ) (hα0 : α' 0 = 0)
    (hα_pos : ∀ k, 0 < α' (k + 1)) (hα_ratio : ∀ k, 4 * α' (k + 1) ≤ α' (k + 2))
    (γ' : ℕ → ℝ) {ξ : ℕ → EuclideanSpace ℝ (Fin 1)} (hξ : ∀ i, ‖ξ i‖ ≤ 1 / 12) :
    ∀ m : ℕ,
      ‖macCovSqrt q5 α' γ' 0 1 ξ (m + 1)‖ ≤ (3 / 5 : ℝ) ^ m * (1 / 12) ∧
      ‖macMean q5 α' γ' 0 1 ξ (m + 1)‖ ≤ 1 / 12 + (5 / 288 : ℝ) * (1 - (3 / 5 : ℝ) ^ m) ∧
      ∀ i < α' (m + 1), ‖macSamplePoints q5 α' γ' 0 1 ξ (m + 1) i‖ ≤ 31 / 288 := by
  have h_w : ∀ k,
      (∀ i : Fin (α' (k + 1)), ‖macSamplePoints q5 α' γ' 0 1 ξ (k + 1) i.1‖ ≤ 31 / 288) →
      ∀ i : Fin (α' (k + 1)),
        Finset.univ.softmax (fun j : Fin (α' (k + 1)) ↦
          -(γ' (k + 1) * q5 (macSamplePoints q5 α' γ' 0 1 ξ (k + 1) j.1))) i =
          (α' (k + 1) : ℝ)⁻¹ := fun k hp i ↦ by
    have hq : ∀ j : Fin (α' (k + 1)), q5 (macSamplePoints q5 α' γ' 0 1 ξ (k + 1) j.1) = 1 :=
      fun j ↦ q5_eq_one_of_norm_lt ((hp j).trans_lt (by norm_num))
    simp_rw [hq, mul_one]; have : NeZero (α' (k + 1)) := ⟨(hα_pos k).ne'⟩
    simpa [Fintype.card_fin] using Finset.softmax_const Finset.univ_nonempty (-(γ' (k + 1))) i
  intro m; induction m with
  | zero =>
    have : NeZero (α' 1) := ⟨(hα_pos 0).ne'⟩
    have hp0 : ∀ i < α' 1, ‖macSamplePoints q5 α' γ' 0 1 ξ 1 i‖ ≤ 31 / 288 := fun i _ ↦ by
      rw [macSamplePoints_step1 q5 hα0, zero_add, toEuclideanCLM_one]
      exact (hξ i).trans (by norm_num)
    have hw0 := h_w 0 (fun i ↦ hp0 i.1 i.2)
    have hmean0 : macMean q5 α' γ' 0 1 ξ 1 = (α' 1 : ℝ)⁻¹ • ∑ i : Fin (α' 1), ξ i.1 := by
      rw [macMean_succ q5 α' γ' 0 1 ξ 0, ← WeightedCovariance.weightedMean_softmax_eq_softminPoint,
        WeightedCovariance.weightedMean_def]
      simp_rw [hw0, ← Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [macSamplePoints_step1 q5 hα0, zero_add, toEuclideanCLM_one]
    have hu0 : ‖macMean q5 α' γ' 0 1 ξ 1‖ ≤ 1 / 12 := by
      rw [hmean0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (α' 1 : ℝ)⁻¹ * ‖∑ i : Fin (α' 1), ξ i.1‖
          ≤ (α' 1 : ℝ)⁻¹ * ∑ i : Fin (α' 1), ‖ξ i.1‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (α' 1 : ℝ)⁻¹ * ∑ _i : Fin (α' 1), (1 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hξ i.1) (by positivity)
        _ = 1 / 12 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hα_pos 0).ne'), one_mul]
    have hcov0 : ‖macCovSqrt q5 α' γ' 0 1 ξ 1‖ ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by
      rw [macCovSqrt_succ q5 α' γ' 0 1 ξ 0,
        WeightedCovariance.frobenius_norm_sq_softmaxCovarianceSqrt,
        WeightedCovariance.softmaxCovariance_def]
      have hw_sum : ∑ _i : Fin (α' 1), (α' 1 : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hα_pos 0).ne')]
      have hpa := WeightedCovariance.norm_sq_weightedMean_sub_add_trace_weightedCovariance
        hw_sum (fun i : Fin (α' 1) ↦ macSamplePoints q5 α' γ' 0 1 ξ 1 i.1) 0
      simp_rw [hw0]
      have htr : (WeightedCovariance.weightedCovariance (fun _ : Fin (α' 1) ↦ (α' 1 : ℝ)⁻¹)
            (fun i : Fin (α' 1) ↦ macSamplePoints q5 α' γ' 0 1 ξ 1 i.1)).trace ≤
          ∑ i : Fin (α' 1), (α' 1 : ℝ)⁻¹ * ‖macSamplePoints q5 α' γ' 0 1 ξ 1 i.1 - 0‖ ^ 2 := by
        linarith [sq_nonneg
          ‖WeightedCovariance.weightedMean (fun _ : Fin (α' 1) ↦ (α' 1 : ℝ)⁻¹)
            (fun i : Fin (α' 1) ↦ macSamplePoints q5 α' γ' 0 1 ξ 1 i.1) - 0‖]
      refine htr.trans ?_
      calc ∑ i : Fin (α' 1), (α' 1 : ℝ)⁻¹ * ‖macSamplePoints q5 α' γ' 0 1 ξ 1 i.1 - 0‖ ^ 2
          ≤ ∑ _i : Fin (α' 1), (α' 1 : ℝ)⁻¹ * (1 / 12 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [sub_zero, macSamplePoints_step1 q5 hα0, zero_add, toEuclideanCLM_one]
            exact sq_le_sq' (by linarith [norm_nonneg (ξ i.1)]) (hξ i.1)
        _ = (1 / 12 : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hα_pos 0).ne'), one_mul]
    exact ⟨by simpa using le_of_sq_le_sq hcov0 (by norm_num), by simpa using hu0, hp0⟩
  | succ k ih =>
    rcases ih with ⟨hUk, huk, hpk⟩
    have hpow_le : (3 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_nn : 0 ≤ (3 / 5 : ℝ) ^ k := pow_nonneg (by norm_num) k
    have huk_cap : ‖macMean q5 α' γ' 0 1 ξ (k + 1)‖ ≤ 29 / 288 := by linarith
    have hUk_cap : ‖macCovSqrt q5 α' γ' 0 1 ξ (k + 1)‖ ≤ 1 / 12 := by nlinarith
    have hpk2 : ∀ i < α' (k + 2), ‖macSamplePoints q5 α' γ' 0 1 ξ (k + 2) i‖ ≤ 31 / 288 :=
      fun i _ ↦ by
        rw [macSamplePoints_succ q5 α' γ' 0 1 ξ (k + 1) i]; split_ifs with hlt
        · exact hpk i hlt
        · calc ‖macMean q5 α' γ' 0 1 ξ (k + 1) +
                Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt q5 α' γ' 0 1 ξ (k + 1)) (ξ i)‖
              ≤ ‖macMean q5 α' γ' 0 1 ξ (k + 1)‖ +
                ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt q5 α' γ' 0 1 ξ (k + 1)) (ξ i)‖ :=
                norm_add_le _ _
            _ ≤ ‖macMean q5 α' γ' 0 1 ξ (k + 1)‖ +
                ‖macCovSqrt q5 α' γ' 0 1 ξ (k + 1)‖ * ‖ξ i‖ :=
                add_le_add_right (WeightedCovariance.norm_toEuclideanCLM_le_frobenius _ _) _
            _ ≤ 29 / 288 + (1 / 12) * (1 / 12) :=
                add_le_add huk_cap (mul_le_mul hUk_cap (hξ i) (norm_nonneg _) (by norm_num))
            _ = 31 / 288 := by norm_num
    obtain ⟨hdiff_le, hU_step⟩ := macStep_uniform_contraction q5 α' γ' ξ hξ k (hα_pos k)
      (hα_ratio k) (h_w k fun i ↦ hpk i.1 i.2) (h_w (k + 1) fun i ↦ hpk2 i.1 i.2)
    have hdiff_bound :
        ‖macMean q5 α' γ' 0 1 ξ (k + 2) - macMean q5 α' γ' 0 1 ξ (k + 1)‖ ≤
          (3 / 5 : ℝ) ^ k * (1 / 144) :=
      hdiff_le.trans (by linarith [mul_le_mul_of_nonneg_right hUk (by norm_num : (0 : ℝ) ≤ 1 / 12)])
    have huk2 : ‖macMean q5 α' γ' 0 1 ξ (k + 2)‖ ≤
        1 / 12 + (5 / 288 : ℝ) * (1 - (3 / 5 : ℝ) ^ (k + 1)) := by
      calc ‖macMean q5 α' γ' 0 1 ξ (k + 2)‖
          ≤ ‖macMean q5 α' γ' 0 1 ξ (k + 1)‖ +
              ‖macMean q5 α' γ' 0 1 ξ (k + 2) - macMean q5 α' γ' 0 1 ξ (k + 1)‖ := by
            simpa only [add_sub_cancel] using norm_add_le (macMean q5 α' γ' 0 1 ξ (k + 1))
              (macMean q5 α' γ' 0 1 ξ (k + 2) - macMean q5 α' γ' 0 1 ξ (k + 1))
        _ ≤ (1 / 12 + (5 / 288 : ℝ) * (1 - (3 / 5 : ℝ) ^ k)) + (3 / 5 : ℝ) ^ k * (1 / 144) :=
            add_le_add huk hdiff_bound
        _ = 1 / 12 + (5 / 288 : ℝ) * (1 - (3 / 5 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
    have hUk2 : ‖macCovSqrt q5 α' γ' 0 1 ξ (k + 2)‖ ≤ (3 / 5 : ℝ) ^ (k + 1) * (1 / 12) := by
      calc ‖macCovSqrt q5 α' γ' 0 1 ξ (k + 2)‖
          ≤ (3 / 5 : ℝ) * ‖macCovSqrt q5 α' γ' 0 1 ξ (k + 1)‖ := hU_step
        _ ≤ (3 / 5 : ℝ) * ((3 / 5 : ℝ) ^ k * (1 / 12)) :=
            mul_le_mul_of_nonneg_left hUk (by norm_num)
        _ = (3 / 5 : ℝ) ^ (k + 1) * (1 / 12) := by rw [pow_succ]; ring
    exact ⟨hUk2, huk2, hpk2⟩

/-- When `x̄ ∉ ν.support`, both cumulative `macMean` and fresh-batch `macMeanFresh` almost surely
remain bounded away from `u₀ + U₀ x̄` and fail to converge to `u₀ + U₀ x̄` along
`macConstrainedFilter`. -/
theorem exists_not_tendsto_of_notMem_support.{u} :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
      (xBar : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
      IsMACAmbientMeasure ν T ∧ IsMACSchedule α γ β ∧
      0 < α 1 (β 1) ∧ 0 < γ 1 (β 1) ∧
      ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D) ∧
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} ∧
      macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} ∧
      xBar ∈ macBall 1 T ∧ xBar ∉ ν.support ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ P → (∀ i, HasLaw (ξ i) ν P) →
        ∀ᵐ ω ∂P, ¬ Tendsto
          (fun q : ℕ × ℕ × ℝ ↦
            macMean Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun i ↦ ξ i ω) q.1)
          macConstrainedFilter (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar))) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P → (∀ n i, HasLaw (ξ n i) ν P) →
        ∀ᵐ ω ∂P, ¬ Tendsto
          (fun q : ℕ × ℕ × ℝ ↦
            macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
              (fun n i ↦ ξ n i ω) q.1)
          macConstrainedFilter (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar))) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := box1D (-2) 2
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := q5
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0
  let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := 1 / 9
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := uniformOnBallMeasure 1 (1 / 12)
  let α : ℕ → ℕ → ℕ := alpha5
  let γ : ℕ → ℕ → ℕ := fun m M ↦ m + M
  let β : ℕ → ℕ := id
  let xBar : EuclideanSpace ℝ (Fin 1) := (1 / 3 : ℝ) • unitVec1
  have hsched : IsMACSchedule α γ β :=
    ⟨isMACDoubleSeq_alpha5, isMACDoubleSeq_add, rfl, monotone_id, rfl⟩
  have hα1 : 0 < α 1 (β 1) := by simp [α, β, alpha5]
  have hQ_cont : Continuous Q := continuous_const.min (continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).abs)
  have hsub_D : ∀ x ∈ macBall 1 T, u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x ∈ D := by
    rw [show T = (1 / 3 : ℝ) ^ 2 by norm_num [T]]
    exact macBall_subset_box1D (r := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub_D x hx
  have hxBar_eq : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar = xBar := by
    dsimp only [u₀, U₀]; rw [zero_add, toEuclideanCLM_one]
  have hxBar_norm : ‖xBar‖ = 1 / 3 := by
    rw [norm_fin_one]; dsimp only [xBar]; rw [smul_unitVec1_apply_zero]; norm_num
  have hxBar_ball : xBar ∈ macBall 1 T := smul_unitVec1_mem_macBall (by norm_num [T])
  have hxBar_D : xBar ∈ D := by simpa only [hxBar_eq] using hsub_D xBar hxBar_ball
  have hmin_D : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} := by
    rw [hxBar_eq]; ext x; rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hx_min⟩
      have hle := hx_min xBar hxBar_D
      have hval : Q xBar = 0 := by simp [Q, q5, xBar, unitVec1_apply_zero]
      rw [hval] at hle
      have hle' : 6 * |x 0 - 1 / 3| ≤ 0 := by
        have hmin : min 1 (6 * |x 0 - 1 / 3|) ≤ 0 := hle
        rcases min_le_iff.mp hmin with h1 | h2
        · exfalso; linarith
        · exact h2
      have habs0 : |x 0 - 1 / 3| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      rw [eq_smul_unitVec1 x, sub_eq_zero.mp (abs_eq_zero.mp habs0)]
    · rintro rfl; refine ⟨hxBar_D, fun y _ ↦ ?_⟩
      simp only [Q, q5, xBar, smul_unitVec1_apply_zero, sub_self, abs_zero, mul_zero,
        min_eq_right zero_le_one]; exact le_min zero_le_one (by positivity)
  have hmin_res :
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} :=
    macGlobalMins_restricted_eq_singleton_of_globalMins hxBar_ball Matrix.PosDef.one hmin_D
  have hnot_supp : xBar ∉ ν.support := by
    rw [support_uniformOnBallMeasure 1 (by norm_num), Metric.mem_closedBall, dist_zero_right,
      norm_fin_one]; simp [xBar, unitVec1_apply_zero]; norm_num
  have hamb12 := isMACAmbientMeasure_uniformOnBallMeasure 1 (by norm_num : (0 : ℝ) < 1 / 12)
  have : IsProbabilityMeasure ν := hamb12.isProbabilityMeasure
  have hν_ball12 : ν (macBall 1 ((1 / 12 : ℝ) ^ 2)) = 1 := hamb12.measure_macBall
  have hev_idx : ∀ᶠ q : ℕ × ℕ × ℝ in macConstrainedFilter, 1 ≤ q.1 ∧ 1 ≤ q.2.1 :=
    (((eventually_ge_atTop 1).prod_mk ((eventually_ge_atTop 1).prod_mk
      (Filter.Eventually.of_forall fun _ : ℝ ↦ trivial))).mono fun _ h ↦
        ⟨h.1, h.2.1⟩).filter_mono macConstrainedFilter_le
  refine ⟨D, Q, u₀, U₀, T, ν, α, γ, β, xBar,
    box1D_nonempty (by norm_num), isCompact_box1D (-2) 2, convex_box1D (-2) 2, hQ_cont,
    zero_mem_box1D (by norm_num) (by norm_num), Matrix.PosDef.one, by norm_num, by norm_num,
    isMACAmbientMeasure_uniformOnBallMeasure_of_sq_le (by norm_num) (by norm_num [T]),
    hsched, hα1, by simp [γ, β], himg, hmin_res, hmin_D, hxBar_ball, hnot_supp, ?_, ?_⟩
  · intro Ω _ P _ ξ _ h_law
    filter_upwards [ae_forall_mem_macBall_of_hasLaw hν_ball12 ξ h_law] with ω hω htend
    rw [hxBar_eq] at htend
    have hξ' : ∀ i, ‖ξ i ω‖ ≤ 1 / 12 :=
      fun i ↦ le_of_sq_le_sq (mem_macBall_iff.mp (hω i)) (by norm_num)
    have hev_close : ∀ᶠ q : ℕ × ℕ × ℝ in macConstrainedFilter,
        ‖macMean Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
          (fun i ↦ ξ i ω) q.1 - xBar‖ < 1 / 12 := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp htend (1 / 12) (by norm_num)
    obtain ⟨q, ⟨hq1, hN1⟩, hclose⟩ := (hev_idx.and hev_close).exists
    obtain ⟨m, hm⟩ : ∃ m, q.1 = m + 1 := ⟨q.1 - 1, by omega⟩
    have hα0 : macAlpha α β q.2.1 0 = 0 := macAlpha_zero_step hsched q.2.1
    have hα_pos : ∀ k, 0 < macAlpha α β q.2.1 (k + 1) :=
      fun k ↦ macAlpha_pos hsched (by omega) hα1 (Nat.succ_pos k)
    have hα_ratio : ∀ k, 4 * macAlpha α β q.2.1 (k + 1) ≤ macAlpha α β q.2.1 (k + 2) := fun k ↦ by
      simp only [macAlpha_apply, α, β, id_eq, alpha5]
      have hpow : 2 ^ (k + 2 + (k + 2)) = 4 * 2 ^ (k + 1 + (k + 1)) := by
        rw [show k + 2 + (k + 2) = (k + 1 + (k + 1)) + 2 by omega, pow_add]; ring
      have h1 : 1 ≤ 2 ^ (k + 1 + (k + 1)) := Nat.one_le_pow _ 2 (by norm_num)
      have h4 : 4 * (2 ^ (k + 1 + (k + 1)) - 1) ≤ 2 ^ (k + 2 + (k + 2)) - 1 := by omega
      calc 4 * (q.2.1 * (2 ^ (k + 1 + (k + 1)) - 1))
          = q.2.1 * (4 * (2 ^ (k + 1 + (k + 1)) - 1)) := by ring
        _ ≤ q.2.1 * (2 ^ (k + 2 + (k + 2)) - 1) := Nat.mul_le_mul_left q.2.1 h4
    have hb := (erratum5_iterate_bounds (macAlpha α β q.2.1) hα0 hα_pos hα_ratio
      (macGamma γ β q.2.2) hξ' m).2.1
    have hpow_nn : 0 ≤ (3 / 5 : ℝ) ^ m := pow_nonneg (by norm_num) m
    have hlt : ‖macMean Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
        (fun i ↦ ξ i ω) q.1‖ < 1 / 6 := by
      rw [hm]; exact hb.trans_lt (by linarith)
    have htri := norm_sub_norm_le xBar
      (macMean Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun i ↦ ξ i ω) q.1)
    rw [norm_sub_rev, hxBar_norm] at htri
    linarith
  · intro Ω _ P _ ξ _ h_law
    have hae_ball : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, ξ p.1 p.2 ω ∈ macBall 1 ((1 / 12 : ℝ) ^ 2) :=
      ae_forall_mem_macBall_of_hasLaw hν_ball12
        (fun p : ℕ × ℕ ↦ ξ p.1 p.2) (fun p ↦ h_law p.1 p.2)
    filter_upwards [hae_ball] with ω hω htend
    rw [hxBar_eq] at htend
    let T' : ℝ := (1 / 12 : ℝ) ^ 2
    have hball : ∀ n i, ξ n i ω ∈ macBall 1 T' := fun n i ↦ hω (n, i)
    have hrt : Real.sqrt (4 * T') = 1 / 6 := by
      rw [show 4 * T' = (1 / 6 : ℝ) ^ 2 by norm_num [T'], Real.sqrt_sq (by norm_num)]
    have hU₀_norm : ‖U₀‖ = 1 := frobenius_norm_one_fin_one
    have hev_close : ∀ᶠ q : ℕ × ℕ × ℝ in macConstrainedFilter,
        ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
          (fun n i ↦ ξ n i ω) q.1 - xBar‖ < 1 / 30 := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp htend (1 / 30) (by norm_num)
    obtain ⟨q, ⟨hq1, hN1⟩, hclose⟩ := (hev_idx.and hev_close).exists
    have hα_k : ∀ k, 1 ≤ k → 0 < macAlpha α β q.2.1 k :=
      fun k hk ↦ macAlpha_pos hsched (by omega) hα1 hk
    let _ : NeZero (macAlpha α β q.2.1 1) := ⟨(hα_k 1 le_rfl).ne'⟩
    have hu1 : ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
        (fun n i ↦ ξ n i ω) 1‖ ≤ 1 / 12 := by
      have hstep := norm_macMeanFresh_succ_sub_le Q (macAlpha α β q.2.1) (macGamma γ β q.2.2)
        u₀ U₀ (fun n i ↦ ξ n i ω) 0 (T := T') (fun i ↦ hball 0 i)
      rw [macMeanFresh_zero, macCovSqrtFresh_zero, hrt, hU₀_norm] at hstep
      dsimp only [u₀] at hstep; rw [sub_zero] at hstep; linarith
    have hsub1 : ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
        (fun n i ↦ ξ n i ω) q.1 -
          macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) 1‖ ≤ 1 / 5 := by
      have hcauchy := norm_macMeanFresh_sub_le Q (macAlpha α β q.2.1) (macGamma γ β q.2.2)
        u₀ U₀ (fun n i ↦ ξ n i ω) (T := T') (by positivity) (by norm_num [T']) hball hα_k hq1
      rw [hrt, hU₀_norm] at hcauchy; linarith
    have hu_bound : ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
        (fun n i ↦ ξ n i ω) q.1‖ ≤ 17 / 60 := by
      have htri := norm_add_le
        (macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) q.1 -
          macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) 1)
        (macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) 1)
      rw [sub_add_cancel] at htri; linarith
    have htri := norm_sub_norm_le xBar
      (macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) q.1)
    rw [norm_sub_rev, hxBar_norm] at htri
    linarith

/-- When `γ 1 (β 1) = 0`, step-1 weights are uniform, so `macMean ... 1` converges a.s. to `u₀`
(not `u₀ + U₀ x̄`) along `macParamFilter`, and `macMeanFresh` almost surely fails to converge to
`u₀ + U₀ x̄` along `macConstrainedFilter`. -/
theorem exists_not_tendsto_stepOne_of_gamma_stepOne_zero.{u} :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 1))) (Q : EuclideanSpace ℝ (Fin 1) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (U₀ : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1))) (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ)
      (xBar : EuclideanSpace ℝ (Fin 1)),
      D.Nonempty ∧ IsCompact D ∧ Convex ℝ D ∧ Continuous Q ∧
      u₀ ∈ D ∧ U₀.PosDef ∧ 0 < T ∧ T < 1 / 4 ∧
      IsMACAmbientMeasure ν T ∧ IsMACSchedule α γ β ∧
      0 < α 1 (β 1) ∧ γ 1 (β 1) = 0 ∧
      ((fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D) ∧
      macGlobalMins (macRestrictedSet D u₀ U₀ T)
        (fun x ↦ Q (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x)) = {xBar} ∧
      macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} ∧
      xBar ∈ ν.support ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ P → (∀ i, HasLaw (ξ i) ν P) →
        ∀ᵐ ω ∂P,
          Tendsto
            (fun p : ℕ × ℝ ↦
              macMean Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ (fun i ↦ ξ i ω) 1)
            macParamFilter (𝓝 u₀) ∧
          ¬ Tendsto
            (fun p : ℕ × ℝ ↦
              macMean Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ (fun i ↦ ξ i ω) 1)
            macParamFilter (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar))) ∧
      (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun (fun p : ℕ × ℕ ↦ ξ p.1 p.2) P → (∀ n i, HasLaw (ξ n i) ν P) →
        ∀ᵐ ω ∂P, ¬ Tendsto
          (fun q : ℕ × ℕ × ℝ ↦
            macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
              (fun n i ↦ ξ n i ω) q.1)
          macConstrainedFilter (𝓝 (u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar))) := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := box1D (-1) 1
  let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 - 1 / 10) ^ 2
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0
  let U₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let T : ℝ := (1 / 10 : ℝ) ^ 2
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := uniformOnBallMeasure 1 (1 / 10)
  let α : ℕ → ℕ → ℕ := fun m M ↦ m + M
  let γ : ℕ → ℕ → ℕ := fun m M ↦ M + (m - 1)
  let β : ℕ → ℕ := fun n ↦ if n ≤ 1 then 0 else n
  let xBar : EuclideanSpace ℝ (Fin 1) := (1 / 10 : ℝ) • unitVec1
  have hsched : IsMACSchedule α γ β :=
    ⟨isMACDoubleSeq_add,
     ⟨fun _ _ _ _ hm hM ↦ Nat.add_le_add hM (Nat.sub_le_sub_right hm 1),
      fun _ K ↦ ⟨K + 1, by simp [γ]⟩, fun _ K ↦ ⟨K, by simp [γ]⟩⟩,
     rfl, fun m n hmn ↦ by dsimp only [β]; split_ifs <;> omega, rfl⟩
  have hα1 : 0 < α 1 (β 1) := by simp [α, β]
  obtain ⟨hamb, hsub, hmin_res, hmin_D0, hsupp⟩ := quad1D_ball_and_mins (a := -1) (b := 1)
    (r := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  have himg : (fun x ↦ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x) '' macBall 1 T ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩; exact hsub x hx
  have hxBar_eq : u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar = xBar := by
    dsimp only [u₀, U₀]; rw [zero_add, toEuclideanCLM_one]
  have hxBar_norm : ‖xBar‖ = 1 / 10 := by
    rw [norm_fin_one]; dsimp only [xBar]; rw [smul_unitVec1_apply_zero]; norm_num
  have hmin_D : macGlobalMins D Q = {u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ xBar} := by
    rw [hxBar_eq]; exact hmin_D0
  have h_step1_slln :
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ₀ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ₀ P → (∀ i, HasLaw (ξ₀ i) ν P) →
        ∀ᵐ ω ∂P, Tendsto
          (fun p : ℕ × ℝ ↦
            macMean Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ (fun i ↦ ξ₀ i ω) 1)
          (atTop ×ˢ atTop) (𝓝 0) := by
    intro Ω _ P _ ξ₀ h_indep h_law
    have : IsProbabilityMeasure ν := hamb.isProbabilityMeasure
    obtain ⟨_, hmem2⟩ := memLp_id_two_of_measure_macBall hamb.measure_macBall
    have hslln := ProbabilityTheory.strong_law_ae ξ₀
      ((h_law 0).integrable (hmem2.integrable one_le_two))
      (fun i j hij ↦ h_indep.indepFun hij)
      (fun i ↦ ⟨(h_law i).aemeasurable, (h_law 0).aemeasurable,
        (h_law i).map_eq.trans (h_law 0).map_eq.symm⟩)
    have h_exp : P[ξ₀ 0] = 0 := by rw [(h_law 0).integral_eq, hamb.integral_id]
    filter_upwards [hslln] with ω hω; rw [h_exp] at hω
    have h_eq : ∀ N : ℕ, 1 ≤ N → ∀ g : ℝ,
        macMean Q (macAlpha α β N) (macGamma γ β g) u₀ U₀ (fun i ↦ ξ₀ i ω) 1 =
          (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, ξ₀ i ω := fun N hN g ↦ by
      have hα0 : macAlpha α β N 0 = 0 := macAlpha_zero_step hsched N
      have hα1N : macAlpha α β N 1 = N := by simp [macAlpha_apply, α, β]
      have hγ1g : macGamma γ β g 1 = 0 := by simp [macGamma_apply, γ, β]
      have : NeZero N := ⟨by omega⟩
      rw [macMean_succ_of_eq hα1N hγ1g, ← WeightedCovariance.weightedMean_softmax_eq_softminPoint,
        WeightedCovariance.weightedMean_def]
      simp_rw [zero_mul, neg_zero]
      have hconst : ∀ k : Fin N, Finset.univ.softmax (fun _ : Fin N ↦ (0 : ℝ)) k = (N : ℝ)⁻¹ :=
        fun k ↦ by
          simpa [Fintype.card_fin] using Finset.softmax_const Finset.univ_nonempty (0 : ℝ) k
      simp_rw [hconst, ← Finset.smul_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ ξ₀ i ω)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [macSamplePoints_step1 _ hα0]; dsimp only [u₀, U₀]; rw [zero_add, toEuclideanCLM_one]
    exact (hω.comp tendsto_fst).congr' (by
      filter_upwards [(eventually_ge_atTop 1).prod_mk (Eventually.of_forall fun _ ↦ trivial)]
        with p hp
      exact (h_eq p.1 hp.1 p.2).symm)
  refine ⟨D, Q, u₀, U₀, T, ν, α, γ, β, xBar,
    box1D_nonempty (by norm_num), isCompact_box1D (-1) 1, convex_box1D (-1) 1,
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const).pow 2,
    zero_mem_box1D (by norm_num) (by norm_num), Matrix.PosDef.one, by norm_num, by norm_num,
    hamb, hsched, hα1, by simp [γ, β], himg, hmin_res, hmin_D, hsupp, ?_, ?_⟩
  · intro Ω _ P _ ξ h_indep h_law
    filter_upwards [h_step1_slln Ω P ξ h_indep h_law] with ω hω
    have htend0 : Tendsto
        (fun p : ℕ × ℝ ↦
          macMean Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ (fun i ↦ ξ i ω) 1)
        macParamFilter (𝓝 u₀) := hω.mono_left macParamFilter_le
    refine ⟨htend0, fun htendx ↦ ?_⟩
    rw [hxBar_eq] at htendx
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (tendsto_nhds_unique htend0 htendx)
    dsimp only [u₀, xBar] at hcoord
    simp [unitVec1_apply_zero] at hcoord
  · intro Ω _ P _ ξ h_indep h_law
    have : IsProbabilityMeasure ν := hamb.isProbabilityMeasure
    have hξ0_indep : iIndepFun (ξ 0) P :=
      h_indep.precomp (g := fun i : ℕ ↦ ((0 : ℕ), i)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hae_ball : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, ξ p.1 p.2 ω ∈ macBall 1 T :=
      ae_forall_mem_macBall_of_hasLaw hamb.measure_macBall
        (fun p : ℕ × ℕ ↦ ξ p.1 p.2) (fun p ↦ h_law p.1 p.2)
    filter_upwards [h_step1_slln Ω P (ξ 0) hξ0_indep (h_law 0), hae_ball]
      with ω hω_slln hω_ball htend
    rw [hxBar_eq] at htend
    have hball : ∀ n i, ξ n i ω ∈ macBall 1 T := fun n i ↦ hω_ball (n, i)
    have hrt : Real.sqrt (4 * T) = 1 / 5 := by
      rw [show 4 * T = (1 / 5 : ℝ) ^ 2 by norm_num [T], Real.sqrt_sq (by norm_num)]
    have hU₀_norm : ‖U₀‖ = 1 := frobenius_norm_one_fin_one
    have hu1_tend : Tendsto
        (fun p : ℕ × ℝ ↦
          macMeanFresh Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀ (fun n i ↦ ξ n i ω) 1)
        (atTop ×ˢ atTop) (𝓝 0) :=
      hω_slln.congr fun p ↦ (macMeanFresh_one_eq_macMean_one Q
        (macAlpha_zero_step hsched p.1) (macGamma γ β p.2) u₀ U₀ (fun n i ↦ ξ n i ω)).symm
    have hev_u1 : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ atTop,
        ‖macMeanFresh Q (macAlpha α β p.1) (macGamma γ β p.2) u₀ U₀
          (fun n i ↦ ξ n i ω) 1‖ < 1 / 40 := by
      simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hu1_tend (1 / 40) (by norm_num)
    have hev_prod : ∀ᶠ q : ℕ × ℕ × ℝ in
        (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ),
        1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧
          ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) 1‖ < 1 / 40 := by
      refine ((eventually_ge_atTop 1).prod_mk
        (((eventually_ge_atTop 1).prod_mk (Eventually.of_forall fun _ : ℝ ↦ trivial)).and
          hev_u1)).mono fun q hq ↦ ⟨hq.1, hq.2.1.1, hq.2.2⟩
    have hev_close : ∀ᶠ q : ℕ × ℕ × ℝ in macConstrainedFilter,
        ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
          (fun n i ↦ ξ n i ω) q.1 - xBar‖ < 1 / 80 := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp htend (1 / 80) (by norm_num)
    obtain ⟨q, ⟨hq1, hN1, hu1_lt⟩, hclose⟩ :=
      ((hev_prod.filter_mono macConstrainedFilter_le).and hev_close).exists
    have hα_k : ∀ k, 1 ≤ k → 0 < macAlpha α β q.2.1 k :=
      fun k hk ↦ macAlpha_pos hsched (by omega) hα1 hk
    have hU1_le : ‖macCovSqrtFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
        (fun n i ↦ ξ n i ω) 1‖ ≤ 1 / 5 := by
      have h := frobenius_norm_macCovSqrtFresh_le Q (macAlpha α β q.2.1) (macGamma γ β q.2.2)
        u₀ U₀ (fun n i ↦ ξ n i ω) (by positivity) hball 1
      rw [pow_one, hrt, hU₀_norm, mul_one] at h; exact h
    have hsub1 : ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
        (fun n i ↦ ξ n i ω) q.1 -
          macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
            (fun n i ↦ ξ n i ω) 1‖ ≤ 1 / 20 := by
      have hcauchy := norm_macMeanFresh_sub_one_le Q (macAlpha α β q.2.1) (macGamma γ β q.2.2)
        u₀ U₀ (fun n i ↦ ξ n i ω) (by positivity) (by norm_num [T]) hball hα_k hq1
      rw [hrt] at hcauchy; linarith
    have hu_lt : ‖macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀
        (fun n i ↦ ξ n i ω) q.1‖ < 3 / 40 := by
      have htri := norm_add_le
        (macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) q.1 -
          macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) 1)
        (macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) 1)
      rw [sub_add_cancel] at htri; linarith
    have htri := norm_sub_norm_le xBar
      (macMeanFresh Q (macAlpha α β q.2.1) (macGamma γ β q.2.2) u₀ U₀ (fun n i ↦ ξ n i ω) q.1)
    rw [norm_sub_rev, hxBar_norm] at htri
    linarith

end Erratum5

end Papers.arxiv_2304_12248
