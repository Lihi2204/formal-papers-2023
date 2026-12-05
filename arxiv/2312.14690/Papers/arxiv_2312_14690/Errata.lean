module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcheng Niu, Jinming Xu, Ying Sun, Yan
   Huang, Li Chai, "Distributed Stochastic Bilevel Optimization: Improved Complexity and
   Heterogeneity Analysis", arXiv:2312.14690, https://arxiv.org/abs/2312.14690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14690.ConsensusLyapunov
public import Papers.arxiv_2312_14690.InnerTracking

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Source Paper Errata Counterexamples and Joint Non-Vacuity Witness

This module provides `sorry`-free counterexamples (under standard Lean axioms) for all four
discrepancies identified in `arXiv:2312.14690`, together with a non-degenerate two-agent
personalized heterogeneous stochastic joint non-vacuity witness:

* `erratum_assOutlevel_coordwise_disproves_pr_smooth`: coordinate-wise Assumption 2(ii) alone does
  not imply the Lipschitz bound on `v_i^*` in Proposition 1.
* `erratum_assInnerlevel_coordwise_disproves_le_theta_star`: coordinate-wise Assumption 3(ii) alone
  disproves the one-step inner-level recursion of Lemma 5.
* `erratum_le_vstar_step_size_counterexample`: the step-size condition `0 < λ < 1 / μ_g` alone
  disproves the one-step Hv tracking recursion of Lemma 4.
* `erratum_th_1_telescoping_counterexample`, `erratum_th_2_telescoping_counterexample`, and
  `erratum_th_1_printed_weights_mismatch`: literal `V^0 - V^K` telescoping fails at `K = 0` for
  both Theorem 1 and Theorem 2, and the printed `d_5` and `b^2 / m` algebra in the proof of
  Theorem 1 has an algebraic factor mismatch.
* `erratum_corollaries_unbounded_below_counterexample`: without lower-boundedness of `Φ`, the
  ergodic squared hypergradient norm stays identically equal to `1` for all `K`, disproving
  Corollaries 1–4.
* `joint_assumptions_nonvacuous`: non-degenerate `m = 2`, `ρ = 1/4`, personalized heterogeneous
  stochastic witness satisfying Assumptions 1–5 and lower-boundedness of `Φ` simultaneously with
  strictly positive `ρ`, `b_f^2`, `b_g^2`, and oracle variances, and distinct inner optima.
-/

public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

/-! ### Common 1D Euclidean calculus and deterministic oracle helpers -/

section CommonHelpers

private def e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma e0_apply : e0 0 = 1 := rfl

private lemma norm_e0 : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e0]

private lemma norm_eq_abs_zero (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_sq_eq_sq_zero (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [norm_eq_abs_zero, sq_abs]

private lemma eq_smul_e0 (x : EuclideanSpace ℝ (Fin 1)) : x = (x 0) • e0 := by
  ext i; obtain rfl := Subsingleton.elim i 0; simp [e0_apply]

private lemma coord0_eq_innerSL :
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) = fun z ↦ innerSL ℝ e0 z := by
  ext z; simp [innerSL_apply_apply, PiLp.inner_apply, e0_apply]

private lemma hasFDerivAt_comp_coord0 {ψ : ℝ → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hψ : HasDerivAt ψ c (x 0)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ψ (z 0)) (innerSL ℝ (c • e0)) x := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (innerSL ℝ e0) x := by
    rw [coord0_eq_innerSL]; exact (innerSL ℝ e0).hasFDerivAt
  have hcomp := hψ.comp_hasFDerivAt x h0
  have heq : c • innerSL ℝ e0 = innerSL ℝ (c • e0) := by
    ext z; simp [innerSL_apply_apply]
  rwa [heq] at hcomp

private lemma gradient_comp_coord0 {ψ : ℝ → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hψ : HasDerivAt ψ c (x 0)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ ψ (z 0)) x = c • e0 := by
  rw [gradient, (hasFDerivAt_comp_coord0 hψ).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm_apply_apply _

private lemma contDiff_coord0 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) := by
  rw [coord0_eq_innerSL]; exact (innerSL ℝ e0).contDiff

private lemma contDiff_coord0_one : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
  contDiff_coord0.of_le (by norm_num)

private lemma differentiable_coord0 : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
  contDiff_coord0_one.differentiable (by decide)

private lemma strongConvexOn_quad1D {a b c d μ : ℝ} (hμ : μ ≤ a) :
    StrongConvexOn univ μ
      (fun η : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * (η 0 - b) ^ 2 + c * (η 0) + d) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun η : EuclideanSpace ℝ (Fin 1) ↦
      (a / 2) * (η 0 - b) ^ 2 + c * (η 0) + d - μ / 2 * ‖η‖ ^ 2) =
      (fun η : EuclideanSpace ℝ (Fin 1) ↦
        ((a - μ) / 2) * (η 0) ^ 2 + ((c - a * b) * (η 0) + (a / 2 * b ^ 2 + d))) := by
    ext η; rw [norm_sq_eq_sq_zero]; ring
  rw [heq]
  refine ConvexOn.add ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
    ⟨convex_univ, fun x _ y _ t s _ _ hts ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ (a - μ) / 2 := by linarith
    have hdiff : t * (x 0) ^ 2 + s * (y 0) ^ 2 - (t * x 0 + s * y 0) ^ 2 =
        t * s * (x 0 - y 0) ^ 2 := by rw [show s = 1 - t by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ht hs) (sq_nonneg (x 0 - y 0))]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show s = 1 - t by linarith]; linarith

private lemma assNetwork_one_id : AssNetwork 1 !![(1 : ℝ)] 0 := by
  refine ⟨by norm_num, ?_, ?_, ⟨le_rfl, zero_lt_one⟩, fun z ↦ by simp⟩
  · ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; rfl
  · rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; norm_num
    · ext i; obtain rfl := Subsingleton.elim i 0; simp [Matrix.mulVec, dotProduct]
    · ext j; obtain rfl := Subsingleton.elim j 0; simp [Matrix.vecMul, dotProduct]

private lemma assNetwork_two_half : AssNetwork 2 !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] 0 := by
  refine ⟨by norm_num, ?_, ?_, ⟨le_rfl, zero_lt_one⟩, fun z ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num,
      by ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct] <;> norm_num⟩
  · simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat, zero_mul]
    rw [show (1 / 2 : ℝ) * z 0 + 1 / 2 * z 1 - 2⁻¹ * (z 0 + z 1) = 0 by ring]; norm_num

private def unitSample : ∀ s : StochSlot, SampleSpace Unit Unit Unit Unit Unit s
  | .gTheta => ()
  | .gThetaTheta => ()
  | .gXTheta => ()
  | .fTheta => ()
  | .fX => ()

private def detOracles {m n p : ℕ}
    (f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ) :
    LoPAOracles m n p Unit Unit Unit Unit Unit where
  gThetaHat i x θ _ := innerGradTheta g i x θ
  gThetaThetaHat i x θ _ := innerHessThetaTheta g i x θ
  gXThetaHat i x θ _ := innerHessXTheta g i x θ
  fThetaHat i x θ _ := outerGradTheta f i x θ
  fXHat i x θ _ := outerGradX f i x θ

private lemma iIndepFun_dirac {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (c : ∀ i, β i) : iIndepFun (fun i (_ : Unit) ↦ c i) (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hm : MeasurableSet (⋂ i ∈ S, (fun _ : Unit ↦ c i) ⁻¹' sets i) := trivial
  by_cases h : ∀ i ∈ S, c i ∈ sets i
  · have hmem : (() : Unit) ∈ ⋂ i ∈ S, (fun _ : Unit ↦ c i) ⁻¹' sets i := by simpa using h
    rw [Measure.dirac_apply' () hm, Set.indicator_of_mem hmem, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Measure.dirac_apply' () trivial,
      Set.indicator_of_mem (show (() : Unit) ∈ (fun _ : Unit ↦ c i) ⁻¹' sets i from h i hi),
      Pi.one_apply]
  · push Not at h
    obtain ⟨i₀, hi₀, hnot⟩ := h
    have hnmem : (() : Unit) ∉ ⋂ i ∈ S, (fun _ : Unit ↦ c i) ⁻¹' sets i := by
      simp only [Set.mem_iInter, Set.mem_preimage, not_forall]; exact ⟨i₀, hi₀, hnot⟩
    rw [Measure.dirac_apply' () hm, Set.indicator_of_notMem hnmem]
    symm
    refine Finset.prod_eq_zero hi₀ ?_
    rw [Measure.dirac_apply' () trivial,
      Set.indicator_of_notMem (show (() : Unit) ∉ (fun _ : Unit ↦ c i₀) ⁻¹' sets i₀ from hnot)]

private lemma assStochastic_deterministic {m n p : ℕ}
    {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
    (h1 : ∀ i, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      innerGradTheta g i q.1 q.2))
    (h2 : ∀ i, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      innerHessThetaTheta g i q.1 q.2))
    (h3 : ∀ i, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      innerHessXTheta g i q.1 q.2))
    (h4 : ∀ i, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      outerGradTheta f i q.1 q.2))
    (h5 : ∀ i, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      outerGradX f i q.1 q.2)) :
    AssStochastic f g (detOracles f g) (Measure.dirac ())
      (fun idx (_ : Unit) ↦ unitSample idx.2.2) 0 0 0 0 0 :=
  ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    iIndepFun_dirac fun (idx : ℕ × Fin m × StochSlot) ↦ unitSample idx.2.2,
    fun _ ↦ measurable_const,
    fun i ↦ ((h1 i).comp continuous_fst).stronglyMeasurable,
    fun i ↦ ((h2 i).comp continuous_fst).stronglyMeasurable,
    fun i ↦ ((h3 i).comp continuous_fst).stronglyMeasurable,
    fun i ↦ ((h4 i).comp continuous_fst).stronglyMeasurable,
    fun i ↦ ((h5 i).comp continuous_fst).stronglyMeasurable,
    fun _ _ _ _ ↦ by simp [detOracles], fun _ _ _ _ ↦ by simp [detOracles],
    fun _ _ _ _ ↦ by simp [detOracles], fun _ _ _ _ ↦ by simp [detOracles],
    fun _ _ _ _ ↦ by simp [detOracles],
    fun _ _ _ _ ↦ ⟨memLp_const _, by simp [detOracles]⟩,
    fun _ _ _ _ ↦ ⟨memLp_const _, by simp [detOracles]⟩,
    fun _ _ _ _ ↦ ⟨memLp_const _, by simp [detOracles]⟩,
    fun _ _ _ _ ↦ ⟨memLp_const _, by simp [detOracles]⟩,
    fun _ _ _ _ ↦ ⟨memLp_const _, by simp [detOracles]⟩⟩

private lemma assOutlevel_zero {m : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ) :
    AssOutlevel (fun _ _ _ ↦ (0 : ℝ)) g 1 1 1 :=
  ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one⟩, fun _ ↦ differentiable_const 0,
    fun _ _ _ _ _ ↦ by simp [outerGradX_def],
    fun _ _ _ _ _ ↦ by simp [outerGradTheta_def],
    fun _ _ _ _ ↦ by simp [outerGradTheta_def]⟩

private def gQuad1D (a : ℝ) : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ _ θ ↦ (a / 2) * (θ 0) ^ 2

private lemma gQuad1D_innerGradTheta (a : ℝ) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerGradTheta (gQuad1D a) 0 x θ = a • θ := by
  rw [innerGradTheta_def]
  change gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦ (a / 2) * (η 0) ^ 2) θ = a • θ
  have hd : HasDerivAt (fun t : ℝ ↦ (a / 2) * t ^ 2) (a * θ 0) (θ 0) := by
    convert (hasDerivAt_pow 2 (θ 0)).const_mul (a / 2) using 1; ring
  rw [gradient_comp_coord0 hd]
  ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]

private lemma gQuad1D_innerHessThetaTheta (a : ℝ) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerHessThetaTheta (gQuad1D a) 0 x θ =
      a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [innerHessThetaTheta_def]
  have hcd : ContDiff ℝ 2 (fun η : EuclideanSpace ℝ (Fin 1) ↦ gQuad1D a 0 x η) :=
    contDiff_const.mul (contDiff_coord0.pow 2)
  refine hcd.contDiffAt.hasFDerivAt_gradient.unique ?_
  have heq : gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦ gQuad1D a 0 x η) = fun η ↦ a • η := by
    ext η j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) (gQuad1D_innerGradTheta a x η)
  rw [heq]; exact (hasFDerivAt_id θ).const_smul a

private lemma gQuad1D_innerHessXTheta (a : ℝ) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerHessXTheta (gQuad1D a) 0 x θ = 0 := by
  rw [innerHessXTheta_def]
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ innerGradTheta (gQuad1D a) 0 z θ) =
      fun _ ↦ a • θ := by
    ext z j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) (gQuad1D_innerGradTheta a z θ)
  rw [heq, (hasFDerivAt_const (a • θ) x).fderiv, map_zero]

private lemma gQuad1D_assInnerlevel {a : ℝ} (ha : 1 ≤ a) :
    AssInnerlevel (gQuad1D a) 1 a 1 1 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine ⟨⟨zero_lt_one, ha0, zero_lt_one, zero_lt_one, zero_lt_one⟩, fun i ↦ ?_,
    fun i x ↦ ?_, fun i x θ x' θ' ↦ ?_, fun i x θ x' θ' ↦ ?_, fun i x θ x' θ' ↦ ?_,
    fun i x θ ↦ ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    exact contDiff_const.mul ((contDiff_coord0.comp contDiff_snd).pow 2)
  · obtain rfl := Subsingleton.elim i 0
    simpa [gQuad1D] using strongConvexOn_quad1D (a := a) (b := 0) (c := 0) (d := 0) (μ := 1) ha
  · obtain rfl := Subsingleton.elim i 0
    rw [gQuad1D_innerGradTheta, gQuad1D_innerGradTheta, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ha0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x - x'‖])) ha0.le
  · obtain rfl := Subsingleton.elim i 0
    rw [gQuad1D_innerHessXTheta, gQuad1D_innerHessXTheta, sub_self, norm_zero]; positivity
  · obtain rfl := Subsingleton.elim i 0
    rw [gQuad1D_innerHessThetaTheta, gQuad1D_innerHessThetaTheta, sub_self, norm_zero]; positivity
  · obtain rfl := Subsingleton.elim i 0
    rw [gQuad1D_innerHessXTheta, norm_zero]; exact zero_le_one

private lemma gQuad1D_thetaStar {a : ℝ} (ha : 1 ≤ a) (x : EuclideanSpace ℝ (Fin 1)) :
    thetaStar (gQuad1D a) 0 x = 0 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  symm
  refine thetaStar_eq_of_isMin (gQuad1D_assInnerlevel ha) fun η' ↦ ?_
  simp only [gQuad1D, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero]; positivity

private lemma gQuad1D_one_innerHessInv (hIn : AssInnerlevel (gQuad1D 1) 1 1 1 1 1)
    (x θ u : EuclideanSpace ℝ (Fin 1)) : innerHessInv hIn 0 x θ u = u := by
  have h := innerHessInv_innerHessThetaTheta_apply hIn 0 x θ u
  rwa [gQuad1D_innerHessThetaTheta, one_smul, ContinuousLinearMap.id_apply] at h

private lemma assStochastic_det_gQuad1D (a : ℝ)
    {f : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (h4 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      outerGradTheta f 0 q.1 q.2))
    (h5 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      outerGradX f 0 q.1 q.2)) :
    AssStochastic f (gQuad1D a) (detOracles f (gQuad1D a)) (Measure.dirac ())
      (fun idx (_ : Unit) ↦ unitSample idx.2.2) 0 0 0 0 0 := by
  refine assStochastic_deterministic (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_)
  · obtain rfl := Subsingleton.elim i 0
    simp_rw [gQuad1D_innerGradTheta]; exact continuous_snd.const_smul a
  · obtain rfl := Subsingleton.elim i 0
    simp_rw [gQuad1D_innerHessThetaTheta]; exact continuous_const
  · obtain rfl := Subsingleton.elim i 0
    simp_rw [gQuad1D_innerHessXTheta]; exact continuous_const
  · obtain rfl := Subsingleton.elim i 0; exact h4
  · obtain rfl := Subsingleton.elim i 0; exact h5

end CommonHelpers

/-! ### Erratum 1(a): Coordinate-wise Assumption 2(ii) disproves Proposition 1 -/

section Erratum1a

private def err1aEps : ℝ := Real.exp (-20)

private lemma err1aEps_pos : 0 < err1aEps := Real.exp_pos _

private lemma err1aEps_lt_one : err1aEps < 1 := by rw [err1aEps, Real.exp_lt_one_iff]; norm_num

private def err1aLogTerm (a u v : ℝ) : ℝ := u * v * Real.log (u ^ 2 + v ^ 2 + a ^ 2)

private lemma hasDerivAt_err1aLogTerm_u {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    HasDerivAt (fun t ↦ err1aLogTerm a t v)
      (v * Real.log (u ^ 2 + v ^ 2 + a ^ 2) + 2 * u ^ 2 * v / (u ^ 2 + v ^ 2 + a ^ 2)) u := by
  change HasDerivAt (fun t ↦ (t * v) * Real.log (t ^ 2 + v ^ 2 + a ^ 2)) _ u
  have hpos : u ^ 2 + v ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t ↦ t * v) v u := by simpa using (hasDerivAt_id u).mul_const v
  have hd_in : HasDerivAt (fun t ↦ t ^ 2 + v ^ 2 + a ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (a ^ 2)
  convert hd1.mul (hd_in.log hpos) using 1; ring

private lemma hasDerivAt_err1aLogTerm_uu {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    HasDerivAt
      (fun t ↦ v * Real.log (t ^ 2 + v ^ 2 + a ^ 2) + 2 * t ^ 2 * v / (t ^ 2 + v ^ 2 + a ^ 2))
      (2 * u * v * (u ^ 2 + 3 * v ^ 2 + 3 * a ^ 2) / (u ^ 2 + v ^ 2 + a ^ 2) ^ 2) u := by
  have hpos : u ^ 2 + v ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hd_in : HasDerivAt (fun t ↦ t ^ 2 + v ^ 2 + a ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_pow 2 u).add_const (v ^ 2)).add_const (a ^ 2)
  have hd_num : HasDerivAt (fun t ↦ 2 * t ^ 2 * v) (4 * u * v) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (2 : ℝ)).mul_const v using 1; ring
  convert ((hd_in.log hpos).const_mul v).add (hd_num.div hd_in hpos) using 1
  field_simp [hpos]; ring

private lemma abs_err1aLogTerm_uu_le {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    |2 * u * v * (u ^ 2 + 3 * v ^ 2 + 3 * a ^ 2) / (u ^ 2 + v ^ 2 + a ^ 2) ^ 2| ≤ 3 := by
  set D : ℝ := u ^ 2 + v ^ 2 + a ^ 2
  have hD : 0 < D := by positivity
  rw [abs_div, abs_of_pos (sq_pos_of_pos hD), div_le_iff₀ (sq_pos_of_pos hD)]
  have h1 : |2 * u * v| ≤ D := abs_le.2
    ⟨by nlinarith [sq_nonneg (u + v), sq_nonneg a], by nlinarith [sq_nonneg (u - v), sq_nonneg a]⟩
  have h2 : 0 ≤ u ^ 2 + 3 * v ^ 2 + 3 * a ^ 2 := by positivity
  have h3 : u ^ 2 + 3 * v ^ 2 + 3 * a ^ 2 ≤ 3 * D := by dsimp [D]; linarith [sq_nonneg u]
  rw [abs_mul, abs_of_nonneg h2]
  nlinarith [abs_nonneg (2 * u * v)]

private def err1aF : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ x θ ↦
    (x 0) * (θ 0) * Real.log (((x 0) ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2) / ((x 0) ^ 2 + (θ 0) ^ 2 + 1))

private lemma err1aF_deriv_x (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradX err1aF 0 x θ =
      ((θ 0 * Real.log ((x 0) ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2) +
          2 * (x 0) ^ 2 * θ 0 / ((x 0) ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2)) -
        (θ 0 * Real.log ((x 0) ^ 2 + (θ 0) ^ 2 + 1 ^ 2) +
          2 * (x 0) ^ 2 * θ 0 / ((x 0) ^ 2 + (θ 0) ^ 2 + 1 ^ 2))) • e0 := by
  rw [outerGradX_def]
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ err1aF 0 z θ) =
      fun z ↦ err1aLogTerm err1aEps (z 0) (θ 0) - err1aLogTerm 1 (z 0) (θ 0) := by
    ext z
    have h1 : (z 0) ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2 ≠ 0 := by positivity [err1aEps_pos]
    have h2 : (z 0) ^ 2 + (θ 0) ^ 2 + (1 : ℝ) ≠ 0 := by positivity
    simp only [err1aF, err1aLogTerm, Real.log_div h1 h2, one_pow]; ring
  rw [heq]
  exact gradient_comp_coord0 ((hasDerivAt_err1aLogTerm_u err1aEps_pos (x 0) (θ 0)).sub
    (hasDerivAt_err1aLogTerm_u zero_lt_one (x 0) (θ 0)))

private lemma err1aF_deriv_theta (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradTheta err1aF 0 x θ = outerGradX err1aF 0 θ x := by
  rw [outerGradTheta_def, outerGradX_def]
  have heq : (fun η ↦ err1aF 0 x η) = fun η ↦ err1aF 0 η x := by ext η; simp only [err1aF]; ring_nf
  rw [heq]

private lemma err1aF_lipschitz_x (θ x x' : EuclideanSpace ℝ (Fin 1)) :
    ‖outerGradX err1aF 0 x θ - outerGradX err1aF 0 x' θ‖ ≤ 6 * ‖x - x'‖ := by
  rw [err1aF_deriv_x, err1aF_deriv_x, ← sub_smul, norm_smul, norm_e0, mul_one,
    Real.norm_eq_abs, norm_eq_abs_zero]
  let φ : ℝ → ℝ := fun t ↦
    (θ 0 * Real.log (t ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2) +
        2 * t ^ 2 * θ 0 / (t ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2)) -
      (θ 0 * Real.log (t ^ 2 + (θ 0) ^ 2 + 1 ^ 2) +
        2 * t ^ 2 * θ 0 / (t ^ 2 + (θ 0) ^ 2 + 1 ^ 2))
  have hhd : ∀ t : ℝ, HasDerivAt φ
      (2 * t * θ 0 * (t ^ 2 + 3 * (θ 0) ^ 2 + 3 * err1aEps ^ 2) /
          (t ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2) ^ 2 -
        2 * t * θ 0 * (t ^ 2 + 3 * (θ 0) ^ 2 + 3 * 1 ^ 2) /
          (t ^ 2 + (θ 0) ^ 2 + 1 ^ 2) ^ 2) t := fun t ↦
    (hasDerivAt_err1aLogTerm_uu err1aEps_pos t (θ 0)).sub
      (hasDerivAt_err1aLogTerm_uu zero_lt_one t (θ 0))
  have hderiv : ∀ t : ℝ, ‖deriv φ t‖ ≤ 6 := fun t ↦ by
    rw [(hhd t).deriv, Real.norm_eq_abs]
    calc _ ≤ |2 * t * θ 0 * (t ^ 2 + 3 * (θ 0) ^ 2 + 3 * err1aEps ^ 2) /
                (t ^ 2 + (θ 0) ^ 2 + err1aEps ^ 2) ^ 2| +
            |2 * t * θ 0 * (t ^ 2 + 3 * (θ 0) ^ 2 + 3 * 1 ^ 2) /
                (t ^ 2 + (θ 0) ^ 2 + 1 ^ 2) ^ 2| := abs_sub _ _
      _ ≤ 3 + 3 := add_le_add (abs_err1aLogTerm_uu_le err1aEps_pos t (θ 0))
          (abs_err1aLogTerm_uu_le zero_lt_one t (θ 0))
      _ = 6 := by norm_num
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
    Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := φ) (C := 6)
      (fun t _ ↦ (hhd t).differentiableAt) (fun t _ ↦ hderiv t) convex_univ
      (mem_univ (x' 0)) (mem_univ (x 0))

private lemma err1aF_gradTheta_zero_bound (u : ℝ) :
    |u * Real.log ((u ^ 2 + err1aEps ^ 2) / (u ^ 2 + 1))| ≤ 2 := by
  have hnum_pos : 0 < u ^ 2 + err1aEps ^ 2 := by positivity [err1aEps_pos]
  have hden_pos : 0 < u ^ 2 + 1 := by positivity
  have hlog_neg : Real.log ((u ^ 2 + err1aEps ^ 2) / (u ^ 2 + 1)) ≤ 0 :=
    Real.log_nonpos (by positivity)
      ((div_le_one hden_pos).2 (by nlinarith [err1aEps_pos, err1aEps_lt_one]))
  rw [abs_mul, abs_of_nonpos hlog_neg, ← Real.log_inv, inv_div]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have habs_pos : 0 < |u| := abs_pos.2 hu
    have hratio_pos : 0 < (u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2) := by positivity
    by_cases hle1 : |u| ≤ 1
    · have hu2_le : u ^ 2 ≤ 1 := by nlinarith [sq_abs u]
      have hfrac : (u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2) ≤ 2 / u ^ 2 := by
        rw [div_le_div_iff₀ hnum_pos (sq_pos_of_ne_zero hu)]
        nlinarith [sq_nonneg err1aEps, sq_nonneg u]
      have hlog_le : Real.log ((u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2)) ≤ Real.log (2 / u ^ 2) :=
        Real.log_le_log hratio_pos hfrac
      have hlog_split : Real.log (2 / u ^ 2) = Real.log 2 + 2 * Real.log (1 / |u|) := by
        rw [Real.log_div (by norm_num) (sq_pos_of_ne_zero hu).ne', ← sq_abs u,
          Real.log_pow, Real.log_div one_ne_zero habs_pos.ne', Real.log_one, zero_sub]; ring
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog_inv : Real.log (1 / |u|) ≤ 1 / |u| - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [hlog_split] at hlog_le
      have hbound : Real.log ((u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2)) ≤ 2 * (1 / |u|) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hbound habs_pos.le
      have hsimpl : |u| * (2 * (1 / |u|)) = 2 := by field_simp [habs_pos.ne']
      linarith
    · push Not at hle1
      have hfrac : (u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2) ≤ 1 + 1 / u ^ 2 := by
        calc (u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2)
            ≤ (u ^ 2 + 1) / u ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero hu)
                (by linarith [sq_nonneg err1aEps])
          _ = 1 + 1 / u ^ 2 := by field_simp [hu]
      have hlog_le : Real.log ((u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2)) ≤ 1 / u ^ 2 := by
        calc Real.log ((u ^ 2 + 1) / (u ^ 2 + err1aEps ^ 2))
            ≤ Real.log (1 + 1 / u ^ 2) := Real.log_le_log hratio_pos hfrac
          _ ≤ (1 + 1 / u ^ 2) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = 1 / u ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hlog_le habs_pos.le
      have hsimpl : |u| * (1 / u ^ 2) = 1 / |u| := by rw [← sq_abs u]; field_simp [habs_pos.ne']
      have hinv_le : 1 / |u| ≤ 1 := (div_le_one habs_pos).2 hle1.le
      linarith

/-- Coordinate-wise outer Lipschitz continuity together with continuous differentiability,
bounded outer `θ`-gradient along inner optima, and full inner-level regularity does not imply
the Lipschitz bound `‖v_i^*(x) - v_i^*(x')‖ ≤ L_{v^*} ‖x - x'‖`. -/
theorem erratum_assOutlevel_coordwise_disproves_pr_smooth :
    ∃ (f g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (hIn : AssInnerlevel g 1 1 1 1 1),
      (∀ i, ContDiff ℝ 1 (Function.uncurry (f i))) ∧
      (∀ i θ x x', ‖outerGradX f i x θ - outerGradX f i x' θ‖ ≤ 6 * ‖x - x'‖) ∧
      (∀ i x θ θ', ‖outerGradTheta f i x θ - outerGradTheta f i x θ'‖ ≤ 6 * ‖θ - θ'‖) ∧
      (∀ i x η, (∀ η', g i x η ≤ g i x η') → ‖outerGradTheta f i x η‖ ≤ 2) ∧
      ¬ ∀ x x', ‖vStar (f := f) hIn 0 x - vStar (f := f) hIn 0 x'‖ ≤
        LvStar 6 2 1 1 1 * ‖x - x'‖ := by
  refine ⟨err1aF, gQuad1D 1, gQuad1D_assInnerlevel le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; obtain rfl := Subsingleton.elim i 0
    have hcd_x : ContDiff ℝ 1
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.1 0) :=
      contDiff_coord0_one.comp contDiff_fst
    have hcd_θ : ContDiff ℝ 1
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
      contDiff_coord0_one.comp contDiff_snd
    have hden1 : ∀ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        (q.1 0) ^ 2 + (q.2 0) ^ 2 + err1aEps ^ 2 ≠ 0 := fun q ↦ by positivity [err1aEps_pos]
    have hden2 : ∀ q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        (q.1 0) ^ 2 + (q.2 0) ^ 2 + 1 ≠ 0 := fun q ↦ by positivity
    have hcd_num : ContDiff ℝ 1
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0) ^ 2 + (q.2 0) ^ 2 + err1aEps ^ 2) :=
      ((hcd_x.pow 2).add (hcd_θ.pow 2)).add contDiff_const
    have hcd_den : ContDiff ℝ 1
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (q.1 0) ^ 2 + (q.2 0) ^ 2 + (1 : ℝ)) :=
      ((hcd_x.pow 2).add (hcd_θ.pow 2)).add contDiff_const
    exact (hcd_x.mul hcd_θ).mul ((hcd_num.div hcd_den hden2).log fun q ↦
      div_ne_zero (hden1 q) (hden2 q))
  · intro i θ x x'; obtain rfl := Subsingleton.elim i 0; exact err1aF_lipschitz_x θ x x'
  · intro i x θ θ'; obtain rfl := Subsingleton.elim i 0
    rw [err1aF_deriv_theta, err1aF_deriv_theta]; exact err1aF_lipschitz_x x θ θ'
  · intro i x η hmin; obtain rfl := Subsingleton.elim i 0
    have hη0 : η = 0 := by
      have h := thetaStar_eq_of_isMin (gQuad1D_assInnerlevel le_rfl) hmin
      rwa [gQuad1D_thetaStar le_rfl] at h
    subst hη0
    rw [err1aF_deriv_theta, err1aF_deriv_x]
    have hsimp : (x 0 * Real.log ((0 : ℝ) ^ 2 + (x 0) ^ 2 + err1aEps ^ 2) +
          2 * (0 : ℝ) ^ 2 * x 0 / ((0 : ℝ) ^ 2 + (x 0) ^ 2 + err1aEps ^ 2)) -
        (x 0 * Real.log ((0 : ℝ) ^ 2 + (x 0) ^ 2 + 1 ^ 2) +
          2 * (0 : ℝ) ^ 2 * x 0 / ((0 : ℝ) ^ 2 + (x 0) ^ 2 + 1 ^ 2)) =
        x 0 * Real.log (((x 0) ^ 2 + err1aEps ^ 2) / ((x 0) ^ 2 + 1)) := by
      have h1 : (x 0) ^ 2 + err1aEps ^ 2 ≠ 0 := by positivity [err1aEps_pos]
      have h2 : (x 0) ^ 2 + 1 ≠ 0 := by positivity
      simp only [zero_pow two_ne_zero, zero_add, one_pow]
      rw [Real.log_div h1 h2]; ring
    simp only [PiLp.zero_apply]
    rw [hsimp, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    exact err1aF_gradTheta_zero_bound (x 0)
  · intro hlip
    have hpt := hlip (err1aEps • e0) 0
    have hv0 : vStar (f := err1aF) (gQuad1D_assInnerlevel le_rfl) 0 0 = 0 := by
      rw [vStar_def, innerHessInvVec_def, gQuad1D_thetaStar le_rfl, gQuad1D_one_innerHessInv,
        err1aF_deriv_theta, err1aF_deriv_x]; simp
    have hvε : vStar (f := err1aF) (gQuad1D_assInnerlevel le_rfl) 0 (err1aEps • e0) =
        (err1aEps * Real.log ((2 * err1aEps ^ 2) / (err1aEps ^ 2 + 1))) • e0 := by
      rw [vStar_def, innerHessInvVec_def, gQuad1D_thetaStar le_rfl, gQuad1D_one_innerHessInv,
        err1aF_deriv_theta, err1aF_deriv_x]
      simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, mul_one]
      congr 1
      have h1 : 2 * err1aEps ^ 2 ≠ 0 := by positivity [err1aEps_pos]
      have h2 : err1aEps ^ 2 + 1 ≠ 0 := by positivity
      rw [show (0 : ℝ) ^ 2 + err1aEps ^ 2 + err1aEps ^ 2 = 2 * err1aEps ^ 2 by ring,
        show (0 : ℝ) ^ 2 + err1aEps ^ 2 + 1 ^ 2 = err1aEps ^ 2 + 1 by ring,
        Real.log_div h1 h2]; ring
    rw [hv0, hvε, sub_zero, sub_zero, norm_smul, norm_smul, norm_e0, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos err1aEps_pos,
      show LvStar 6 2 1 1 1 = 16 by rw [lvStar_def, lv_def, lThetaStar_def]; norm_num] at hpt
    have hlog_lt : Real.log ((2 * err1aEps ^ 2) / (err1aEps ^ 2 + 1)) < -39 := by
      have hpos : 0 < (2 * err1aEps ^ 2) / (err1aEps ^ 2 + 1) := by positivity [err1aEps_pos]
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hε2 : 0 < err1aEps ^ 2 := sq_pos_of_pos err1aEps_pos
      have hupper : (2 * err1aEps ^ 2) / (err1aEps ^ 2 + 1) < Real.exp (-39) := by
        have h1 : (2 * err1aEps ^ 2) / (err1aEps ^ 2 + 1) < 2 * err1aEps ^ 2 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hexp : Real.exp 1 * err1aEps ^ 2 = Real.exp (-39) := by
          rw [err1aEps, sq, ← Real.exp_add, ← Real.exp_add]; norm_num
        nlinarith
      calc Real.log ((2 * err1aEps ^ 2) / (err1aEps ^ 2 + 1))
          < Real.log (Real.exp (-39)) := Real.log_lt_log hpos hupper
        _ = -39 := Real.log_exp _
    have habs_gt : 39 < |Real.log ((2 * err1aEps ^ 2) / (err1aEps ^ 2 + 1))| := by
      rw [abs_of_neg (by linarith)]; linarith
    nlinarith [err1aEps_pos]

end Erratum1a

/-! ### Erratum 1(b): Coordinate-wise Assumption 3(ii) disproves Lemma 5 -/

section Erratum1b

private def err1bG : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ x θ ↦ (1 / 2 : ℝ) * (θ 0) ^ 2 + 100 * (x 0) * (θ 0)

private lemma err1bG_innerGradTheta (i : Fin 2) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerGradTheta err1bG i x θ = θ + (100 : ℝ) • x := by
  rw [innerGradTheta_def]
  change gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦
    (1 / 2 : ℝ) * (η 0) ^ 2 + 100 * (x 0) * (η 0)) θ = θ + (100 : ℝ) • x
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + 100 * (x 0) * t)
      (θ 0 + 100 * x 0) (θ 0) :=
    (show HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (θ 0) (θ 0) by
      convert (hasDerivAt_pow 2 (θ 0)).const_mul (1 / 2 : ℝ) using 1; ring).add
      (by simpa using (hasDerivAt_id (θ 0)).const_mul (100 * x 0))
  rw [gradient_comp_coord0 hd]
  ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]

private lemma err1bG_innerHessThetaTheta (i : Fin 2) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerHessThetaTheta err1bG i x θ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [innerHessThetaTheta_def]
  have hcd : ContDiff ℝ 2 (fun η : EuclideanSpace ℝ (Fin 1) ↦ err1bG i x η) :=
    (contDiff_const.mul (contDiff_coord0.pow 2)).add (contDiff_const.mul contDiff_coord0)
  refine hcd.contDiffAt.hasFDerivAt_gradient.unique ?_
  have heq : gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦ err1bG i x η) =
      fun η ↦ η + (100 : ℝ) • x := by
    ext η j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) (err1bG_innerGradTheta i x η)
  rw [heq]; exact (hasFDerivAt_id θ).add_const ((100 : ℝ) • x)

private lemma err1bG_innerHessXTheta (i : Fin 2) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerHessXTheta err1bG i x θ =
      (100 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [innerHessXTheta_def]
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ innerGradTheta err1bG i z θ) =
      fun z ↦ θ + (100 : ℝ) • z := by
    ext z j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) (err1bG_innerGradTheta i z θ)
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ θ + (100 : ℝ) • z)
      ((100 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
    ((hasFDerivAt_id x).const_smul (100 : ℝ)).const_add θ
  rw [heq, hf.fderiv, map_smul, ContinuousLinearMap.adjoint_id]

private lemma err1bG_thetaStar (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    thetaStar err1bG i x = (-100 : ℝ) • x := by
  have hmin : IsMinOn (fun η ↦ err1bG i x η) univ ((-100 : ℝ) • x) := fun η _ ↦ by
    change (1 / 2 : ℝ) * (((-100 : ℝ) • x) 0) ^ 2 + 100 * (x 0) * (((-100 : ℝ) • x) 0) ≤
      (1 / 2 : ℝ) * (η 0) ^ 2 + 100 * (x 0) * (η 0)
    simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith [sq_nonneg (η 0 + 100 * x 0)]
  have hle : err1bG i x (thetaStar err1bG i x) ≤ err1bG i x ((-100 : ℝ) • x) :=
    (Classical.epsilon_spec ⟨(-100 : ℝ) • x, hmin⟩) (mem_univ _)
  simp only [err1bG, PiLp.smul_apply, smul_eq_mul] at hle
  have hzero : (thetaStar err1bG i x) 0 + 100 * x 0 = 0 :=
    sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
  ext j; obtain rfl := Subsingleton.elim j 0; simp only [PiLp.smul_apply, smul_eq_mul]; linarith

/-- Coordinate-wise inner gradient Lipschitz continuity together with the network, outer-level,
stochastic, and remaining inner-level assumptions disproves the one-step inner-level tracking
inequality at `k = 0`. -/
theorem erratum_assInnerlevel_coordwise_disproves_le_theta_star :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ)
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (oracles : LoPAOracles 2 1 1 Unit Unit Unit Unit Unit)
      (sampleVar : ∀ idx : ℕ × Fin 2 × StochSlot,
        Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2)
      (init : LoPAState 2 1 1),
      AssNetwork 2 W 0 ∧
      AssOutlevel f g 1 1 1 ∧
      (∀ i, ContDiff ℝ 2 (Function.uncurry (g i))) ∧
      (∀ i x, StrongConvexOn univ (1 : ℝ) (fun η ↦ g i x η)) ∧
      (∀ i x θ θ', ‖innerGradTheta g i x θ - innerGradTheta g i x θ'‖ ≤ 1 * ‖θ - θ'‖) ∧
      (∀ i x θ x' θ', ‖innerHessXTheta g i x θ - innerHessXTheta g i x' θ'‖ ≤
        1 * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
      (∀ i x θ x' θ', ‖innerHessThetaTheta g i x θ - innerHessThetaTheta g i x' θ'‖ ≤
        1 * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) ∧
      (∀ i x θ, ‖innerHessXTheta g i x θ‖ ≤ 100) ∧
      AssStochastic f g oracles (Measure.dirac ()) sampleVar 0 0 0 0 0 ∧
      ∀ (useGT : Bool),
        let α : ℝ := 1 / 2
        let β : ℝ := 1 / 2
        let lam : ℝ := 1 / 2
        let γ : ℝ := 1 / 2
        let τ : ℝ := 1 / 2
        let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init 0
        let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init 1
        0 < β ∧ β < min (2 / (1 + 1)) ((1 + 1) / (2 * 1 * 1)) ∧
        ¬ (∫ ω, ∑ i : Fin 2,
              ‖(stNext ω).θ i - thetaStar g i (nodeAvg (stNext ω).x)‖ ^ 2 ∂(Measure.dirac ()) ≤
            (1 - (1 * 1 / (1 + 1)) * β) *
              ∫ ω, ∑ i : Fin 2,
                ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2 ∂(Measure.dirac ()) +
            (4 * 1 ^ 2 * β / omegaTheta 1 1) *
              ∫ ω, ∑ i : Fin 2, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂(Measure.dirac ()) +
            (2 : ℝ) * (2 * (LThetaStar 100 1) ^ 2 / (omegaTheta 1 1 * β)) * τ ^ 2 * α ^ 2 *
              ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂(Measure.dirac ()) +
            2 * (2 : ℝ) * β ^ 2 * 0 ^ 2) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
  let sv : ∀ idx : ℕ × Fin 2 × StochSlot,
      Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2 :=
    fun idx _ ↦ unitSample idx.2.2
  let init : LoPAState 2 1 1 :=
    { x := fun i ↦ if i = 0 then e0 else -e0
      θ := fun _ ↦ 0, v := fun _ ↦ 0, z := fun _ ↦ 0, y := fun _ ↦ 0 }
  refine ⟨W, f, err1bG, detOracles f err1bG, sv, init, assNetwork_two_half, assOutlevel_zero err1bG,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (contDiff_const.mul ((contDiff_coord0.comp contDiff_snd).pow 2)).add
      ((contDiff_const.mul (contDiff_coord0.comp contDiff_fst)).mul
        (contDiff_coord0.comp contDiff_snd))
  · intro i x
    simpa [err1bG] using
      strongConvexOn_quad1D (a := 1) (b := 0) (c := 100 * x 0) (d := 0) (μ := 1) le_rfl
  · intro i x θ θ'
    rw [err1bG_innerGradTheta, err1bG_innerGradTheta, one_mul,
      show θ + (100 : ℝ) • x - (θ' + (100 : ℝ) • x) = θ - θ' by abel]
  · intro i x θ x' θ'
    rw [err1bG_innerHessXTheta, err1bG_innerHessXTheta, sub_self, norm_zero]; positivity
  · intro i x θ x' θ'
    rw [err1bG_innerHessThetaTheta, err1bG_innerHessThetaTheta, sub_self, norm_zero]; positivity
  · intro i x θ
    rw [err1bG_innerHessXTheta, norm_smul, Real.norm_of_nonneg (by norm_num),
      ContinuousLinearMap.norm_id]; norm_num
  · refine assStochastic_deterministic (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_)
    · simp_rw [err1bG_innerGradTheta]
      exact continuous_snd.add (continuous_fst.const_smul (100 : ℝ))
    · simp_rw [err1bG_innerHessThetaTheta]; exact continuous_const
    · simp_rw [err1bG_innerHessXTheta]; exact continuous_const
    · simpa [outerGradTheta_def, f] using (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 1))))
    · simpa [outerGradX_def, f] using (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 1))))
  · intro useGT
    refine ⟨by norm_num, by norm_num, fun hle ↦ ?_⟩
    have havg_x0 : nodeAvg init.x = 0 := by rw [nodeAvg_def, Fin.sum_univ_two]; simp [init]
    have havg_y0 : nodeAvg init.y = 0 := by simp [init, nodeAvg_def]
    have havg_x1 :
        nodeAvg (lopaSeq W (detOracles f err1bG) useGT (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2)
          sv init 1 ()).x = 0 := by
      rw [lopaSeq_succ, lopaSeq_zero, nodeAvg_x_lopaStep assNetwork_two_half.2.2.1, havg_x0,
        havg_y0, smul_zero, sub_zero]
    simp only [integral_dirac, lopaSeq_zero, havg_x0, havg_y0, err1bG_thetaStar,
      smul_zero, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle
    rw [havg_x1] at hle
    simp only [smul_zero, sub_zero] at hle
    have hlhs : ∑ i : Fin 2,
        ‖(lopaSeq W (detOracles f err1bG) useGT (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2)
          sv init 1 ()).θ i‖ ^ 2 = 5000 := by
      rw [Fin.sum_univ_two]
      simp only [lopaSeq_succ, lopaSeq_zero, lopaStep_θ, lopaDirD_def, detOracles,
        err1bG_innerGradTheta, init, ite_true, Fin.one_eq_zero_iff, zero_add, zero_sub, norm_neg,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 100), norm_e0]
      norm_num [norm_e0]
    have hsumx : ∑ i : Fin 2, ‖init.x i‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_two]; simp [init, norm_e0]; norm_num
    have hsumθ : ∑ i : Fin 2, ‖init.θ i‖ ^ 2 = 0 := by simp [init]
    have hω : omegaTheta 1 1 = 1 / 4 := by rw [omegaTheta_def]; norm_num
    rw [hlhs, hsumx, hsumθ, hω] at hle
    norm_num at hle

end Erratum1b

/-! ### Erratum 2: Lemma 4 fails under `0 < λ < 1 / μ_g` alone -/

section Erratum2

/-- Under all standing network, outer-level, inner-level, and stochastic assumptions with
`μ_g = 1` and `L_{g,θ} = 10`, the literal step-size hypothesis `0 < λ < 1 / μ_g` allows `λ = 1/2`,
at which the one-step Hv tracking inequality fails strictly at `k = 0` (`LHS = 16 > 1/2 = RHS`). -/
theorem erratum_le_vstar_step_size_counterexample :
    ∃ (W : Matrix (Fin 1) (Fin 1) ℝ)
      (f g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (hIn : AssInnerlevel g 1 10 1 1 1)
      (oracles : LoPAOracles 1 1 1 Unit Unit Unit Unit Unit)
      (sampleVar : ∀ idx : ℕ × Fin 1 × StochSlot,
        Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2)
      (init : LoPAState 1 1 1),
      AssNetwork 1 W 0 ∧
      AssOutlevel f g 1 1 1 ∧
      AssStochastic f g oracles (Measure.dirac ()) sampleVar 0 0 0 0 0 ∧
      ∀ (useGT : Bool) (α β γ τ : ℝ),
        let lam : ℝ := 1 / 2
        let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init 0
        let stNext := lopaSeq W oracles useGT α β lam γ τ sampleVar init 1
        0 < lam ∧ lam < 1 / 1 ∧
        ¬ (∫ ω, ∑ i : Fin 1,
              ‖(stNext ω).v i - vStar (f := f) hIn i (nodeAvg (stNext ω).x)‖ ^ 2
              ∂(Measure.dirac ()) ≤
            (1 - 1 * lam) *
              ∫ ω, ∑ i : Fin 1,
                ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2 ∂(Measure.dirac ()) +
            (4 * Lfgθ 1 1 1 1 * lam / 1) *
              ∫ ω, ∑ i : Fin 1, ‖(st ω).x i - nodeAvg (st ω).x‖ ^ 2 ∂(Measure.dirac ()) +
            (4 * Lfgθ 1 1 1 1 * lam / 1) *
              ∫ ω, ∑ i : Fin 1, ‖(st ω).θ i - thetaStar g i (nodeAvg (st ω).x)‖ ^ 2
                ∂(Measure.dirac ()) +
            (1 : ℝ) * (6 * (LvStar 1 1 1 1 1) ^ 2 / (1 * lam)) * τ ^ 2 * α ^ 2 *
              ∫ ω, ‖nodeAvg (st ω).y‖ ^ 2 ∂(Measure.dirac ()) +
            2 * (1 : ℝ) * lam ^ 2 * (0 ^ 2 + (2 * (boundM 1 1) ^ 2 +
              (2 / (1 : ℝ)) *
                ∫ ω, ∑ i : Fin 1,
                  ‖(st ω).v i - vStar (f := f) hIn i (nodeAvg (st ω).x)‖ ^ 2
                  ∂(Measure.dirac ())) * 0 ^ 2)) := by
  let W : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
  let g := gQuad1D 10
  let hIn : AssInnerlevel g 1 10 1 1 1 := gQuad1D_assInnerlevel (by norm_num)
  let sv : ∀ idx : ℕ × Fin 1 × StochSlot,
      Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2 :=
    fun idx _ ↦ unitSample idx.2.2
  let init : LoPAState 1 1 1 :=
    { x := fun _ ↦ 0, θ := fun _ ↦ 0, v := fun _ ↦ e0, z := fun _ ↦ 0, y := fun _ ↦ 0 }
  refine ⟨W, f, g, hIn, detOracles f g, sv, init, assNetwork_one_id, assOutlevel_zero g,
    assStochastic_det_gQuad1D 10
      (by convert continuous_const (y := (0 : EuclideanSpace ℝ (Fin 1))) using 1
          ext q j; simp [outerGradTheta_def, f])
      (by convert continuous_const (y := (0 : EuclideanSpace ℝ (Fin 1))) using 1
          ext q j; simp [outerGradX_def, f]), ?_⟩
  intro useGT α β γ τ
  refine ⟨by norm_num, by norm_num, fun hle ↦ ?_⟩
  have hvstar : ∀ x, vStar (f := f) hIn 0 x = 0 := fun x ↦ by
    rw [vStar_def, innerHessInvVec_def, outerGradTheta_def]; simp [f]
  have hθstar : ∀ x, thetaStar g 0 x = 0 := gQuad1D_thetaStar (by norm_num)
  simp only [integral_dirac, Fin.sum_univ_one, lopaSeq_zero, hvstar, hθstar, sub_zero] at hle
  have hv1 : (lopaSeq W (detOracles f g) useGT α β (1 / 2) γ τ sv init 1 ()).v 0 =
      (-4 : ℝ) • e0 := by
    rw [lopaSeq_succ, lopaSeq_zero, lopaStep_v, lopaDirH_def]
    change e0 - (1 / 2 : ℝ) • (innerHessThetaTheta (gQuad1D 10) 0 0 0 e0 -
      outerGradTheta f 0 0 0) = (-4 : ℝ) • e0
    rw [gQuad1D_innerHessThetaTheta, smul_apply, ContinuousLinearMap.id_apply,
      show outerGradTheta f 0 0 0 = 0 by simp [outerGradTheta_def, f], sub_zero, smul_smul]
    ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]; norm_num
  rw [hv1] at hle
  have hnorm4 : ‖(-4 : ℝ) • e0‖ ^ 2 = 16 := by rw [norm_smul, Real.norm_eq_abs, norm_e0]; norm_num
  have hnorm1 : ‖init.v 0‖ ^ 2 = 1 := by simp [init, norm_e0]
  have hx0 : init.x 0 - nodeAvg init.x = 0 := by simp [init, nodeAvg_def]
  have hy0 : nodeAvg init.y = 0 := by simp [init, nodeAvg_def]
  rw [hnorm4, hnorm1, hx0, show init.θ 0 = 0 from rfl, hy0] at hle
  norm_num at hle

end Erratum2

/-! ### Erratum 3: Literal `V^0 - V^K` telescoping and printed `d_5` algebra mismatch -/

section Erratum3

private def err3F : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ x _ ↦ (1 / 2 : ℝ) * (x 0) ^ 2

private lemma err3F_outerGradX (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradX err3F 0 x θ = x := by
  rw [outerGradX_def]
  change gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0) ^ 2) x = x
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (x 0) (x 0) := by
    convert (hasDerivAt_pow 2 (x 0)).const_mul (1 / 2 : ℝ) using 1; ring
  rw [gradient_comp_coord0 hd, ← eq_smul_e0]

private lemma err3F_outerGradTheta (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradTheta err3F 0 x θ = 0 := by simp [outerGradTheta_def, err3F]

private lemma err3_assOutlevel : AssOutlevel err3F (gQuad1D 1) 1 1 1 := by
  refine ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one⟩, fun i ↦ ?_, fun i x θ x' θ' ↦ ?_,
    fun i x θ x' θ' ↦ ?_, fun i x η _ ↦ ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    have hx : Differentiable ℝ
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.1 0) :=
      differentiable_coord0.comp differentiable_fst
    exact (hx.pow 2).const_mul (1 / 2 : ℝ)
  · obtain rfl := Subsingleton.elim i 0
    rw [err3F_outerGradX, err3F_outerGradX, one_mul]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖θ - θ'‖])
  · obtain rfl := Subsingleton.elim i 0
    rw [err3F_outerGradTheta, err3F_outerGradTheta, sub_self, norm_zero]; positivity
  · obtain rfl := Subsingleton.elim i 0
    rw [err3F_outerGradTheta, norm_zero]; exact zero_le_one

private lemma err3_assHeterogeneity : AssHeterogeneity err3F (gQuad1D 1) 0 0 := by
  refine ⟨⟨le_rfl, le_rfl⟩, fun x θ ↦ ?_, fun x θ ↦ ?_, fun x θOpt _ ↦ ?_,
    fun x θOpt _ ↦ ?_, fun x θOpt _ ↦ ?_⟩ <;>
    simp [globalOuterGradX_def, globalOuterGradTheta_def, nodeAvg_def]

private lemma err3_assStochastic :
    AssStochastic err3F (gQuad1D 1) (detOracles err3F (gQuad1D 1)) (Measure.dirac ())
      (fun idx (_ : Unit) ↦ unitSample idx.2.2) 0 0 0 0 0 :=
  assStochastic_det_gQuad1D 1 (by simp_rw [err3F_outerGradTheta]; exact continuous_const)
    (by simp_rw [err3F_outerGradX]; exact continuous_fst)

private lemma err3_globalHypergrad (x : EuclideanSpace ℝ (Fin 1)) :
    globalHypergrad (f := err3F) (gQuad1D_assInnerlevel le_rfl) x = x := by
  rw [globalHypergrad_def, nodeAvg_def, Fin.sum_univ_one, localHypergrad_def,
    surrogateHypergrad_def, err3F_outerGradX, gQuad1D_innerHessXTheta]; simp

/-- Counterexample showing that the literal `V^0 - V^K` telescoping bound for `LoPA-LG` fails at
`K = 0` for every positive step-size choice and arbitrary Lyapunov weights. -/
theorem erratum_th_1_telescoping_counterexample :
    ∃ (W : Matrix (Fin 1) (Fin 1) ℝ)
      (f g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (hIn : AssInnerlevel g 1 1 1 1 1)
      (oracles : LoPAOracles 1 1 1 Unit Unit Unit Unit Unit)
      (sampleVar : ∀ idx : ℕ × Fin 1 × StochSlot,
        Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2)
      (init : LoPAState 1 1 1),
      AssNetwork 1 W 0 ∧
      AssOutlevel f g 1 1 1 ∧
      AssHeterogeneity f g 0 0 ∧
      AssStochastic f g oracles (Measure.dirac ()) sampleVar 0 0 0 0 0 ∧
      ∀ (α β lam γ τ d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ),
        0 < α → 0 < β → 0 < lam → 0 < γ → 0 < τ →
        let st := lopaSeq W oracles false α β lam γ τ sampleVar init
        let V : ℕ → ℝ := fun k ↦
          ∫ ω, lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆ (st k ω) ∂(Measure.dirac ())
        let b2 : ℝ := heterogeneityB2 1 1 1 1 1 1 1 0 0
        let φ : ℝ := lyapunovPhi 1 1 1 1 1 1 1 1
        let ϑ : ℝ := 24 * α * φ / ((1 - 0) ^ 2 * γ)
        let σLG2 : ℝ :=
          ((1 / (1 : ℝ)) * (d₃ / τ) + d₄ / τ) * (0 ^ 2 + 2 * (boundM 1 1) ^ 2 * 0 ^ 2) *
            (γ ^ 2 / α ^ 2) +
          2 * (d₁ / τ) * (0 ^ 2 + 2 * (boundM 1 1) ^ 2 * 0 ^ 2) * (lam ^ 2 / α ^ 2) +
          2 * (d₂ / τ) * 0 ^ 2 * (β ^ 2 / α ^ 2)
        ¬ (∀ K : ℕ,
            (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
              ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂(Measure.dirac ()) ≤
            4 * (V 0 - V K) / (τ * α * ((K : ℝ) + 1)) + 4 * α * σLG2 +
              (4 * ϑ / (1 : ℝ)) * α ^ 2 * b2) := by
  let W : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let sv : ∀ idx : ℕ × Fin 1 × StochSlot,
      Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2 :=
    fun idx _ ↦ unitSample idx.2.2
  let init : LoPAState 1 1 1 :=
    { x := fun _ ↦ e0, θ := fun _ ↦ 0, v := fun _ ↦ 0, z := fun _ ↦ e0, y := fun _ ↦ e0 }
  refine ⟨W, err3F, gQuad1D 1, gQuad1D_assInnerlevel le_rfl, detOracles err3F (gQuad1D 1), sv, init,
    assNetwork_one_id, err3_assOutlevel, err3_assHeterogeneity, err3_assStochastic,
    fun α β lam γ τ d₀ d₁ d₂ d₃ d₄ d₅ d₆ _ _ _ _ _ hforall ↦ ?_⟩
  have h0 := hforall 0
  simp only [Finset.range_one, Finset.sum_singleton, integral_dirac, lopaSeq_zero,
    sub_self, mul_zero, zero_div, zero_add, Nat.cast_zero, div_one, one_mul,
    heterogeneityB2_def, err3_globalHypergrad, init, nodeAvg_const Nat.zero_lt_one, norm_e0] at h0
  norm_num at h0

/-- Counterexample showing that the literal `V^0 - V^K` telescoping bound for `LoPA-GT` fails at
`K = 0` for every positive step-size choice and arbitrary Lyapunov weights. -/
theorem erratum_th_2_telescoping_counterexample :
    ∃ (W : Matrix (Fin 1) (Fin 1) ℝ)
      (f g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (hIn : AssInnerlevel g 1 1 1 1 1)
      (oracles : LoPAOracles 1 1 1 Unit Unit Unit Unit Unit)
      (sampleVar : ∀ idx : ℕ × Fin 1 × StochSlot,
        Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2)
      (init : LoPAState 1 1 1),
      AssNetwork 1 W 0 ∧
      AssOutlevel f g 1 1 1 ∧
      AssStochastic f g oracles (Measure.dirac ()) sampleVar 0 0 0 0 0 ∧
      ∀ (α β lam γ τ d₀ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ),
        0 < α → 0 < β → 0 < lam → 0 < γ → 0 < τ →
        let st := lopaSeq W oracles true α β lam γ τ sampleVar init
        let V : ℕ → ℝ := fun k ↦
          ∫ ω, lopaLyapunov (f := f) hIn d₀ d₁ d₂ d₃ d₄ d₅ d₆ (st k ω) ∂(Measure.dirac ())
        let σGT2 : ℝ :=
          ((1 / (1 : ℝ)) * (d₃ / τ) + d₄ / τ + 2 * d₆ / (τ * (1 - 0))) *
            (0 ^ 2 + 2 * (boundM 1 1) ^ 2 * 0 ^ 2) * (γ ^ 2 / α ^ 2) +
          2 * (d₁ / τ) * (0 ^ 2 + 2 * (boundM 1 1) ^ 2 * 0 ^ 2) * (lam ^ 2 / α ^ 2) +
          2 * (d₂ / τ) * 0 ^ 2 * (β ^ 2 / α ^ 2)
        ¬ (∀ K : ℕ,
            (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
              ∫ ω, ‖globalHypergrad (f := f) hIn (nodeAvg (st k ω).x)‖ ^ 2 ∂(Measure.dirac ()) ≤
            2 * (V 0 - V K) / (τ * α * ((K : ℝ) + 1)) + 2 * α * σGT2) := by
  let W : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let sv : ∀ idx : ℕ × Fin 1 × StochSlot,
      Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2 :=
    fun idx _ ↦ unitSample idx.2.2
  let init : LoPAState 1 1 1 :=
    { x := fun _ ↦ e0, θ := fun _ ↦ 0, v := fun _ ↦ 0, z := fun _ ↦ e0, y := fun _ ↦ e0 }
  refine ⟨W, err3F, gQuad1D 1, gQuad1D_assInnerlevel le_rfl, detOracles err3F (gQuad1D 1), sv, init,
    assNetwork_one_id, err3_assOutlevel, err3_assStochastic,
    fun α β lam γ τ d₀ d₁ d₂ d₃ d₄ d₅ d₆ _ _ _ _ _ hforall ↦ ?_⟩
  have h0 := hforall 0
  simp only [Finset.range_one, Finset.sum_singleton, integral_dirac, lopaSeq_zero,
    sub_self, mul_zero, zero_div, zero_add, Nat.cast_zero, div_one, one_mul,
    err3_globalHypergrad, init, nodeAvg_const Nat.zero_lt_one, norm_e0] at h0
  norm_num at h0

/-- Algebraic mismatch in the printed `LoPA-LG` Lyapunov weights: the defined `d_5` equals
`4 * φ * α / (1 - ρ)` rather than `2 * φ * α / (1 - ρ)`, and its heterogeneity coefficient
`d_5 * (6 * τ * α^2 / (1 - ρ))` disagrees with `(24 * φ * τ * α^4 / ((1 - ρ)^2 * γ)) * γ` for all
positive `φ, τ, γ`, `0 < α < 1`, and `ρ < 1`. -/
theorem erratum_th_1_printed_weights_mismatch {φ τ α ρ γ : ℝ}
    (hφ : 0 < φ) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) (hρ : ρ < 1) (hγ : 0 < γ) :
    let d₅ : ℝ := 2 * (φ * τ) * (2 * α / (τ * (1 - ρ)))
    d₅ = 4 * φ * α / (1 - ρ) ∧
    d₅ ≠ 2 * φ * α / (1 - ρ) ∧
    d₅ * (6 * τ * α ^ 2 / (1 - ρ)) ≠ (24 * φ * τ * α ^ 4 / ((1 - ρ) ^ 2 * γ)) * γ := by
  intro d₅
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ
  have hd5 : d₅ = 4 * φ * α / (1 - ρ) := by dsimp only [d₅]; field_simp [hτ.ne', h1ρ.ne']; ring
  refine ⟨hd5, ?_, ?_⟩
  · rw [hd5]; intro heq
    have hpos : 0 < 2 * φ * α / (1 - ρ) := by positivity
    have hdiff : 4 * φ * α / (1 - ρ) - 2 * φ * α / (1 - ρ) = 2 * φ * α / (1 - ρ) := by ring
    linarith
  · rw [hd5]; intro heq
    have hdiff : (4 * φ * α / (1 - ρ)) * (6 * τ * α ^ 2 / (1 - ρ)) -
        (24 * φ * τ * α ^ 4 / ((1 - ρ) ^ 2 * γ)) * γ =
        24 * φ * τ * α ^ 3 * (1 - α) / (1 - ρ) ^ 2 := by
      field_simp [h1ρ.ne', hγ.ne']; ring
    have h1α : 0 < 1 - α := sub_pos.2 hα1
    have hpos : 0 < 24 * φ * τ * α ^ 3 * (1 - α) / (1 - ρ) ^ 2 := by positivity
    linarith

end Erratum3

/-! ### Erratum 4: Corollaries 1–4 fail without lower-boundedness of `Φ` -/

section Erratum4

private def err4F : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ x _ ↦ x 0

private lemma err4F_outerGradX (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradX err4F 0 x θ = e0 := by
  rw [outerGradX_def]
  change gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) x = e0
  simpa using gradient_comp_coord0 (hasDerivAt_id (x 0))

private lemma err4F_outerGradTheta (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradTheta err4F 0 x θ = 0 := by simp [outerGradTheta_def, err4F]

private lemma err4_globalHypergrad (x : EuclideanSpace ℝ (Fin 1)) :
    globalHypergrad (f := err4F) (gQuad1D_assInnerlevel le_rfl) x = e0 := by
  rw [globalHypergrad_def, nodeAvg_def, Fin.sum_univ_one, localHypergrad_def,
    surrogateHypergrad_def, err4F_outerGradX, gQuad1D_innerHessXTheta]; simp

/-- Counterexample showing that all standing assumptions can hold while `Φ` is unbounded below
and the ergodic average squared hypergradient norm equals `1` identically for every scheme, every
step-size tuple, every initialization, and every horizon `K`. -/
theorem erratum_corollaries_unbounded_below_counterexample :
    ∃ (W : Matrix (Fin 1) (Fin 1) ℝ)
      (f g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (hIn : AssInnerlevel g 1 1 1 1 1)
      (oracles : LoPAOracles 1 1 1 Unit Unit Unit Unit Unit)
      (sampleVar : ∀ idx : ℕ × Fin 1 × StochSlot,
        Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2),
      AssNetwork 1 W 0 ∧
      AssOutlevel f g 1 1 1 ∧
      AssHeterogeneity f g 0 0 ∧
      AssStochastic f g oracles (Measure.dirac ()) sampleVar 0 0 0 0 0 ∧
      ∀ (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState 1 1 1) (K : ℕ),
        (1 / ((K : ℝ) + 1)) * ∑ k ∈ Finset.range (K + 1),
          ∫ ω, ‖globalHypergrad (f := f) hIn
            (nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x)‖ ^ 2
            ∂(Measure.dirac ()) = 1 := by
  let W : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let sv : ∀ idx : ℕ × Fin 1 × StochSlot,
      Unit → SampleSpace Unit Unit Unit Unit Unit idx.2.2 :=
    fun idx _ ↦ unitSample idx.2.2
  refine ⟨W, err4F, gQuad1D 1, gQuad1D_assInnerlevel le_rfl, detOracles err4F (gQuad1D 1), sv,
    assNetwork_one_id, ?_, ?_,
    assStochastic_det_gQuad1D 1 (by simp_rw [err4F_outerGradTheta]; exact continuous_const)
      (by simp_rw [err4F_outerGradX]; exact continuous_const), ?_⟩
  · refine ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one⟩, fun i ↦ ?_, fun i x θ x' θ' ↦ ?_,
      fun i x θ x' θ' ↦ ?_, fun i x η _ ↦ ?_⟩
    · obtain rfl := Subsingleton.elim i 0
      exact differentiable_coord0.comp differentiable_fst
    · obtain rfl := Subsingleton.elim i 0
      rw [err4F_outerGradX, err4F_outerGradX, sub_self, norm_zero]; positivity
    · obtain rfl := Subsingleton.elim i 0
      rw [err4F_outerGradTheta, err4F_outerGradTheta, sub_self, norm_zero]; positivity
    · obtain rfl := Subsingleton.elim i 0
      rw [err4F_outerGradTheta, norm_zero]; exact zero_le_one
  · refine ⟨⟨le_rfl, le_rfl⟩, fun x θ ↦ ?_, fun x θ ↦ ?_, fun x θOpt _ ↦ ?_,
      fun x θOpt _ ↦ ?_, fun x θOpt _ ↦ ?_⟩ <;>
      simp [globalOuterGradX_def, globalOuterGradTheta_def, nodeAvg_def]
  · intro useGT α β lam γ τ init K
    simp only [integral_dirac, err4_globalHypergrad, norm_e0, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    have hpos : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]

end Erratum4

/-! ### Non-degenerate 2-agent personalized heterogeneous stochastic joint non-vacuity witness -/

section NonVacuityWitness

private def witnessW : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

private def witnessF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0, x, θ => (1 / 2 : ℝ) * (x 0) ^ 2 + Real.sin (θ 0)
  | 1, x, θ => (1 / 2 : ℝ) * (x 0 - 1) ^ 2 + Real.cos (θ 0)

private def witnessG : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ
  | 0, x, θ => (1 / 2 : ℝ) * (θ 0 - x 0) ^ 2
  | 1, x, θ => (1 / 2 : ℝ) * (θ 0 - x 0 - 1) ^ 2

private lemma witnessW_assNetwork : AssNetwork 2 witnessW (1 / 4) := by
  refine ⟨by norm_num, ?_, ?_, ⟨by norm_num, by norm_num⟩, fun z ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [mem_doublyStochastic]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [witnessW],
      by ext i; fin_cases i <;> simp [witnessW, Matrix.mulVec, dotProduct] <;> norm_num,
      by ext j; fin_cases j <;> simp [witnessW, Matrix.vecMul, dotProduct] <;> norm_num⟩
  · simp only [Fin.sum_univ_two, witnessW, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat]
    nlinarith [sq_nonneg (z 0 + z 1)]

private lemma witnessF_outerGradX_zero (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradX witnessF 0 x θ = x := by
  rw [outerGradX_def]
  change gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
    (1 / 2 : ℝ) * (z 0) ^ 2 + Real.sin (θ 0)) x = x
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + Real.sin (θ 0)) (x 0) (x 0) := by
    convert ((hasDerivAt_pow 2 (x 0)).const_mul (1 / 2 : ℝ)).add_const (Real.sin (θ 0)) using 1
    ring
  rw [gradient_comp_coord0 hd, ← eq_smul_e0]

private lemma witnessF_outerGradX_one (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradX witnessF 1 x θ = x - e0 := by
  rw [outerGradX_def]
  change gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦
    (1 / 2 : ℝ) * (z 0 - 1) ^ 2 + Real.cos (θ 0)) x = x - e0
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1) ^ 2 + Real.cos (θ 0))
      (x 0 - 1) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 (x 0) := (hasDerivAt_id (x 0)).sub_const 1
    convert ((h1.pow 2).const_mul (1 / 2 : ℝ)).add_const (Real.cos (θ 0)) using 1; ring
  rw [gradient_comp_coord0 hd]
  ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]

private lemma witnessF_outerGradTheta_zero (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradTheta witnessF 0 x θ = (Real.cos (θ 0)) • e0 := by
  rw [outerGradTheta_def]
  change gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦
    (1 / 2 : ℝ) * (x 0) ^ 2 + Real.sin (η 0)) θ = (Real.cos (θ 0)) • e0
  exact gradient_comp_coord0 ((Real.hasDerivAt_sin (θ 0)).const_add _)

private lemma witnessF_outerGradTheta_one (x θ : EuclideanSpace ℝ (Fin 1)) :
    outerGradTheta witnessF 1 x θ = (-Real.sin (θ 0)) • e0 := by
  rw [outerGradTheta_def]
  change gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦
    (1 / 2 : ℝ) * (x 0 - 1) ^ 2 + Real.cos (η 0)) θ = (-Real.sin (θ 0)) • e0
  exact gradient_comp_coord0 ((Real.hasDerivAt_cos (θ 0)).const_add _)

private lemma witnessG_innerGradTheta_zero (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerGradTheta witnessG 0 x θ = θ - x := by
  rw [innerGradTheta_def]
  change gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (η 0 - x 0) ^ 2) θ = θ - x
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - x 0) ^ 2) (θ 0 - x 0) (θ 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x 0) 1 (θ 0) := (hasDerivAt_id (θ 0)).sub_const (x 0)
    convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  rw [gradient_comp_coord0 hd]
  ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]

private lemma witnessG_innerGradTheta_one (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerGradTheta witnessG 1 x θ = θ - x - e0 := by
  rw [innerGradTheta_def]
  change gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (η 0 - x 0 - 1) ^ 2) θ =
    θ - x - e0
  have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - x 0 - 1) ^ 2)
      (θ 0 - x 0 - 1) (θ 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x 0 - 1) 1 (θ 0) :=
      ((hasDerivAt_id (θ 0)).sub_const (x 0)).sub_const 1
    convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  rw [gradient_comp_coord0 hd]
  ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]

private lemma witnessG_innerHessThetaTheta (i : Fin 2) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerHessThetaTheta witnessG i x θ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [innerHessThetaTheta_def]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hcd : ContDiff ℝ 2 (fun η : EuclideanSpace ℝ (Fin 1) ↦ witnessG 0 x η) :=
      contDiff_const.mul ((contDiff_coord0.sub contDiff_const).pow 2)
    refine hcd.contDiffAt.hasFDerivAt_gradient.unique ?_
    have heq : gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦ witnessG 0 x η) = fun η ↦ η - x := by
      ext η j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j)
        (witnessG_innerGradTheta_zero x η)
    rw [heq]; exact (hasFDerivAt_id θ).sub_const x
  · have hcd : ContDiff ℝ 2 (fun η : EuclideanSpace ℝ (Fin 1) ↦ witnessG 1 x η) :=
      contDiff_const.mul (((contDiff_coord0.sub contDiff_const).sub contDiff_const).pow 2)
    refine hcd.contDiffAt.hasFDerivAt_gradient.unique ?_
    have heq : gradient (fun η : EuclideanSpace ℝ (Fin 1) ↦ witnessG 1 x η) =
        fun η ↦ η - x - e0 := by
      ext η j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j)
        (witnessG_innerGradTheta_one x η)
    rw [heq]; exact ((hasFDerivAt_id θ).sub_const x).sub_const e0

private lemma witnessG_innerHessXTheta (i : Fin 2) (x θ : EuclideanSpace ℝ (Fin 1)) :
    innerHessXTheta witnessG i x θ = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [innerHessXTheta_def]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ innerGradTheta witnessG 0 z θ) =
        fun z ↦ θ - z := by
      ext z j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j)
        (witnessG_innerGradTheta_zero z θ)
    have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ θ - z)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) θ x).sub (hasFDerivAt_id (𝕜 := ℝ) x)
      rwa [zero_sub] at h
    rw [heq, hf.fderiv, map_neg, ContinuousLinearMap.adjoint_id]
  · have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ innerGradTheta witnessG 1 z θ) =
        fun z ↦ θ - z - e0 := by
      ext z j; exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j)
        (witnessG_innerGradTheta_one z θ)
    have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ θ - z - e0)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
      have h := ((hasFDerivAt_const (𝕜 := ℝ) θ x).sub (hasFDerivAt_id (𝕜 := ℝ) x)).sub_const e0
      rwa [zero_sub] at h
    rw [heq, hf.fderiv, map_neg, ContinuousLinearMap.adjoint_id]

private lemma abs_cos_sub_cos_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := Real.cos) (C := 1)
    (fun t _ ↦ (Real.hasDerivAt_cos t).differentiableAt)
    (fun t _ ↦ by rw [(Real.hasDerivAt_cos t).deriv, Real.norm_eq_abs, abs_neg]
                  exact Real.abs_sin_le_one t)
    convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_sin_sub_sin_le_abs (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := Real.sin) (C := 1)
    (fun t _ ↦ (Real.hasDerivAt_sin t).differentiableAt)
    (fun t _ ↦ by rw [(Real.hasDerivAt_sin t).deriv, Real.norm_eq_abs]
                  exact Real.abs_cos_le_one t)
    convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma witness_assOutlevel : AssOutlevel witnessF witnessG 1 1 1 := by
  refine ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one⟩, fun i ↦ ?_, fun i x θ x' θ' ↦ ?_,
    fun i x θ x' θ' ↦ ?_, fun i x η _ ↦ ?_⟩
  · have hx : Differentiable ℝ
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.1 0) :=
      differentiable_coord0.comp differentiable_fst
    have hθ : Differentiable ℝ
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
      differentiable_coord0.comp differentiable_snd
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact ((hx.pow 2).const_mul (1 / 2 : ℝ)).add hθ.sin
    · exact (((hx.sub_const 1).pow 2).const_mul (1 / 2 : ℝ)).add hθ.cos
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [witnessF_outerGradX_zero, witnessF_outerGradX_zero, one_mul]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖θ - θ'‖])
    · rw [witnessF_outerGradX_one, witnessF_outerGradX_one, one_mul,
        show x - e0 - (x' - e0) = x - x' by abel]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖θ - θ'‖])
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [witnessF_outerGradTheta_zero, witnessF_outerGradTheta_zero, ← sub_smul, norm_smul,
        norm_e0, mul_one, Real.norm_eq_abs, one_mul]
      exact (abs_cos_sub_cos_le_abs (θ 0) (θ' 0)).trans <| by
        rw [← PiLp.sub_apply, ← norm_eq_abs_zero]
        exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x - x'‖])
    · rw [witnessF_outerGradTheta_one, witnessF_outerGradTheta_one, ← sub_smul, norm_smul,
        norm_e0, mul_one, Real.norm_eq_abs, one_mul,
        show |-Real.sin (θ 0) - -Real.sin (θ' 0)| = |Real.sin (θ 0) - Real.sin (θ' 0)| by
          rw [← abs_neg]; congr 1; ring]
      exact (abs_sin_sub_sin_le_abs (θ 0) (θ' 0)).trans <| by
        rw [← PiLp.sub_apply, ← norm_eq_abs_zero]
        exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x - x'‖])
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [witnessF_outerGradTheta_zero, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
      exact Real.abs_cos_le_one (η 0)
    · rw [witnessF_outerGradTheta_one, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_neg]
      exact Real.abs_sin_le_one (η 0)

private lemma norm_sub_sub_le_two_sqrt {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖v - u‖ ≤ 2 * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have htri : ‖v - u‖ ≤ ‖u‖ + ‖v‖ := by linarith [norm_sub_le v u]
  have hsq : (‖u‖ + ‖v‖) ^ 2 ≤ 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]
  calc ‖v - u‖ ≤ ‖u‖ + ‖v‖ := htri
    _ ≤ Real.sqrt (4 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := Real.le_sqrt_of_sq_le hsq
    _ = 2 * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

private lemma witness_assInnerlevel : AssInnerlevel witnessG 1 2 1 1 1 := by
  refine ⟨⟨zero_lt_one, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one⟩, fun i ↦ ?_,
    fun i x ↦ ?_, fun i x θ x' θ' ↦ ?_, fun i x θ x' θ' ↦ ?_, fun i x θ x' θ' ↦ ?_,
    fun i x θ ↦ ?_⟩
  · have hx : ContDiff ℝ 2
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.1 0) :=
      contDiff_coord0.comp contDiff_fst
    have hθ : ContDiff ℝ 2
        (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
      contDiff_coord0.comp contDiff_snd
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact contDiff_const.mul ((hθ.sub hx).pow 2)
    · exact contDiff_const.mul (((hθ.sub hx).sub contDiff_const).pow 2)
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simpa [witnessG] using
        strongConvexOn_quad1D (a := 1) (b := x 0) (c := 0) (d := 0) (μ := 1) le_rfl
    · convert strongConvexOn_quad1D (a := 1) (b := x 0 + 1) (c := 0) (d := 0) (μ := 1) le_rfl
        using 1
      ext η; simp only [witnessG, zero_mul, add_zero]; ring
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [witnessG_innerGradTheta_zero, witnessG_innerGradTheta_zero,
        show θ - x - (θ' - x') = (θ - θ') - (x - x') by abel]
      exact norm_sub_sub_le_two_sqrt (x - x') (θ - θ')
    · rw [witnessG_innerGradTheta_one, witnessG_innerGradTheta_one,
        show θ - x - e0 - (θ' - x' - e0) = (θ - θ') - (x - x') by abel]
      exact norm_sub_sub_le_two_sqrt (x - x') (θ - θ')
  · rw [witnessG_innerHessXTheta, witnessG_innerHessXTheta, sub_self, norm_zero]; positivity
  · rw [witnessG_innerHessThetaTheta, witnessG_innerHessThetaTheta, sub_self, norm_zero]; positivity
  · rw [witnessG_innerHessXTheta, norm_neg, ContinuousLinearMap.norm_id]

private lemma witnessG_thetaStar_zero (x : EuclideanSpace ℝ (Fin 1)) :
    thetaStar witnessG 0 x = x := by
  symm
  refine thetaStar_eq_of_isMin witness_assInnerlevel fun η' ↦ ?_
  simp only [witnessG, sub_self, zero_pow two_ne_zero, mul_zero]; positivity

private lemma witnessG_thetaStar_one (x : EuclideanSpace ℝ (Fin 1)) :
    thetaStar witnessG 1 x = x + e0 := by
  symm
  refine thetaStar_eq_of_isMin witness_assInnerlevel fun η' ↦ ?_
  simp only [witnessG, PiLp.add_apply, e0_apply,
    show x 0 + 1 - x 0 - 1 = 0 by ring, zero_pow two_ne_zero, mul_zero]; positivity

private lemma witness_assHeterogeneity : AssHeterogeneity witnessF witnessG 1 1 := by
  refine ⟨⟨zero_le_one, zero_le_one⟩, fun x θ ↦ ?_, fun x θ ↦ ?_, fun x θOpt _ ↦ ?_,
    fun x θOpt _ ↦ ?_, fun x θOpt _ ↦ ?_⟩
  · rw [Fin.sum_univ_two, globalOuterGradX_def, nodeAvg_def, Fin.sum_univ_two,
      witnessF_outerGradX_zero, witnessF_outerGradX_one]
    have h0 : x - (2 : ℝ)⁻¹ • (x + (x - e0)) = (1 / 2 : ℝ) • e0 := by
      ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]; ring
    have h1 : x - e0 - (2 : ℝ)⁻¹ • (x + (x - e0)) = (-1 / 2 : ℝ) • e0 := by
      ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]; ring
    rw [Nat.cast_ofNat, h0, h1, norm_smul, norm_smul, norm_e0, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs]; norm_num
  · rw [Fin.sum_univ_two, globalOuterGradTheta_def, nodeAvg_def, Fin.sum_univ_two,
      witnessF_outerGradTheta_zero, witnessF_outerGradTheta_one]
    set c : ℝ := Real.cos (θ 0)
    set s : ℝ := Real.sin (θ 0)
    have h0 : c • e0 - (2 : ℝ)⁻¹ • (c • e0 + (-s) • e0) = ((c + s) / 2) • e0 := by
      ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]; ring
    have h1 : (-s) • e0 - (2 : ℝ)⁻¹ • (c • e0 + (-s) • e0) = (-((c + s) / 2)) • e0 := by
      ext j; obtain rfl := Subsingleton.elim j 0; simp [e0_apply]; ring
    rw [Nat.cast_ofNat, h0, h1, norm_smul, norm_smul, norm_e0, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq (θ 0), sq_nonneg (c - s)]
  · simp only [Fin.sum_univ_two, witnessG_innerGradTheta_zero, witnessG_innerGradTheta_one,
      sub_self, norm_zero, zero_pow two_ne_zero, zero_add, add_zero, Nat.cast_ofNat,
      show ∀ η : EuclideanSpace ℝ (Fin 1), η - x - (η - x - e0) = e0 from fun _ ↦ by abel,
      show ∀ η : EuclideanSpace ℝ (Fin 1), η - x - e0 - (η - x) = -e0 from fun _ ↦ by abel,
      norm_neg, norm_e0]; norm_num
  · simp [witnessG_innerHessXTheta]
  · simp [witnessG_innerHessThetaTheta]

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  constructor
  simp only [coinMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private def boolToSample : ∀ s : StochSlot, Bool → SampleSpace Bool Bool Bool Bool Bool s
  | .gTheta, b => b
  | .gThetaTheta, b => b
  | .gXTheta, b => b
  | .fTheta, b => b
  | .fX, b => b

private lemma measurable_boolToSample (s : StochSlot) : Measurable (boolToSample s) := by
  cases s <;> exact measurable_id

private def witnessOracles : LoPAOracles 2 1 1 Bool Bool Bool Bool Bool where
  gThetaHat i x θ b := innerGradTheta witnessG i x θ + (radSign b) • e0
  gThetaThetaHat i x θ b :=
    innerHessThetaTheta witnessG i x θ +
      (radSign b) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  gXThetaHat i x θ b :=
    innerHessXTheta witnessG i x θ +
      (radSign b) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  fThetaHat i x θ b := outerGradTheta witnessF i x θ + (radSign b) • e0
  fXHat i x θ b := outerGradX witnessF i x θ + (radSign b) • e0

private lemma integral_infinitePi_rad_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (idx : ℕ × Fin 2 × StochSlot) (a v₀ : E) :
    have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
    ∫ ω : (ℕ × Fin 2 × StochSlot) → Bool, (a + radSign (ω idx) • v₀)
      ∂(Measure.infinitePi fun _ : ℕ × Fin 2 × StochSlot ↦ coinMeasure) = a := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let μP : Measure ((ℕ × Fin 2 × StochSlot) → Bool) := Measure.infinitePi fun _ ↦ coinMeasure
  have hmap : μP.map (fun ω ↦ ω idx) = coinMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ × Fin 2 × StochSlot ↦ coinMeasure) idx
  have hcont : Continuous (fun b : Bool ↦ a + radSign b • v₀) :=
    continuous_const.add ((continuous_of_discreteTopology (f := radSign)).smul continuous_const)
  have hmeas : AEMeasurable (fun ω : (ℕ × Fin 2 × StochSlot) → Bool ↦ ω idx) μP :=
    (measurable_pi_apply idx).aemeasurable
  have hsm : AEStronglyMeasurable (fun b : Bool ↦ a + radSign b • v₀) (μP.map (fun ω ↦ ω idx)) :=
    hcont.stronglyMeasurable.aestronglyMeasurable
  have hstep := integral_map hmeas hsm
  rw [hmap] at hstep
  change ∫ ω, (a + radSign (ω idx) • v₀) ∂μP = a
  rw [← hstep]
  unfold coinMeasure
  have hint : ∀ b : Bool, Integrable (fun x : Bool ↦ a + radSign x • v₀)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure (hint true) (hint false), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [radSign, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_add, smul_neg]
  rw [add_add_add_comm, add_neg_cancel, add_zero, ← add_smul]; norm_num

private lemma memLp_infinitePi_rad_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (idx : ℕ × Fin 2 × StochSlot) (a v₀ : E) :
    have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
    MemLp (fun ω : (ℕ × Fin 2 × StochSlot) → Bool ↦ a + radSign (ω idx) • v₀) 2
      (Measure.infinitePi fun _ : ℕ × Fin 2 × StochSlot ↦ coinMeasure) := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hcont : Continuous (fun b : Bool ↦ a + radSign b • v₀) :=
    continuous_const.add ((continuous_of_discreteTopology (f := radSign)).smul continuous_const)
  refine MemLp.of_bound
    ((hcont.stronglyMeasurable.comp_measurable (measurable_pi_apply idx)).aestronglyMeasurable)
    (‖a‖ + ‖v₀‖) (ae_of_all _ fun ω ↦ ?_)
  calc ‖a + radSign (ω idx) • v₀‖ ≤ ‖a‖ + ‖radSign (ω idx) • v₀‖ := norm_add_le _ _
    _ = ‖a‖ + ‖v₀‖ := by rw [norm_smul, Real.norm_eq_abs]; cases ω idx <;> simp [radSign]

private lemma integral_infinitePi_rad_var {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (idx : ℕ × Fin 2 × StochSlot) (a v₀ : E) :
    have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
    ∫ ω : (ℕ × Fin 2 × StochSlot) → Bool, ‖(a + radSign (ω idx) • v₀) - a‖ ^ 2
      ∂(Measure.infinitePi fun _ : ℕ × Fin 2 × StochSlot ↦ coinMeasure) = ‖v₀‖ ^ 2 := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hpt : ∀ ω : (ℕ × Fin 2 × StochSlot) → Bool,
      ‖(a + radSign (ω idx) • v₀) - a‖ ^ 2 = ‖v₀‖ ^ 2 := fun ω ↦ by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; cases ω idx <;> simp [radSign]
  simp only [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Joint non-vacuity witness on a non-degenerate two-agent personalized heterogeneous stochastic
problem with `ρ = 1/4 ∈ (0, 1)`, distinct `x`-coupled inner optima `θ_0^*(x) = x ≠ x + e_0 =
θ_1^*(x)`, nonzero outer and inner heterogeneity, strictly positive Rademacher oracle variances
across all five slots, and a lower-bounded global objective `Φ`. -/
theorem joint_assumptions_nonvacuous :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ)
      (f g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (oracles : LoPAOracles 2 1 1 Bool Bool Bool Bool Bool)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (sampleVar : ∀ idx : ℕ × Fin 2 × StochSlot,
        Ω → SampleSpace Bool Bool Bool Bool Bool idx.2.2)
      (ρ Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ bfSq bgSq σgθ σgθθ σgxθ σfθ σfx : ℝ),
      AssNetwork 2 W ρ ∧ AssOutlevel f g Lfx Lfθ Cfθ ∧ AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ ∧
      AssHeterogeneity f g bfSq bgSq ∧
      AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx ∧
      (∃ phiMin : ℝ, ∀ x, phiMin ≤ globalObjective f g x) ∧
      0 < ρ ∧ (∀ x, thetaStar g 0 x ≠ thetaStar g 1 x) ∧
      0 < bfSq ∧ 0 < bgSq ∧ 0 < σgθ ∧ 0 < σgθθ ∧ 0 < σgxθ ∧ 0 < σfθ ∧ 0 < σfx := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let Ω := (ℕ × Fin 2 × StochSlot) → Bool
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ × Fin 2 × StochSlot ↦ coinMeasure
  let sv : ∀ idx : ℕ × Fin 2 × StochSlot,
      Ω → SampleSpace Bool Bool Bool Bool Bool idx.2.2 :=
    fun idx ω ↦ boolToSample idx.2.2 (ω idx)
  have hrad : Continuous (fun q : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Bool ↦
      radSign q.2) :=
    (continuous_of_discreteTopology (f := radSign)).comp continuous_snd
  refine ⟨witnessW, witnessF, witnessG, witnessOracles, Ω, inferInstance, μ, inferInstance, sv,
    1 / 4, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    witnessW_assNetwork, witness_assOutlevel, witness_assInnerlevel, witness_assHeterogeneity,
    ?_, ?_, by norm_num, ?_, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one⟩
  · refine ⟨⟨zero_le_one, zero_le_one, zero_le_one, zero_le_one, zero_le_one⟩,
      ProbabilityTheory.iIndepFun_infinitePi fun idx ↦ measurable_boolToSample idx.2.2,
      fun idx ↦ (measurable_boolToSample idx.2.2).comp (measurable_pi_apply idx),
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      fun k i x θ ↦ integral_infinitePi_rad_add (k, i, .gTheta) _ _,
      fun k i x θ ↦ integral_infinitePi_rad_add (k, i, .gThetaTheta) _ _,
      fun k i x θ ↦ integral_infinitePi_rad_add (k, i, .gXTheta) _ _,
      fun k i x θ ↦ integral_infinitePi_rad_add (k, i, .fTheta) _ _,
      fun k i x θ ↦ integral_infinitePi_rad_add (k, i, .fX) _ _,
      fun k i x θ ↦ ⟨memLp_infinitePi_rad_add (k, i, .gTheta) _ _, by
        dsimp only [witnessOracles, sv, boolToSample]; rw [integral_infinitePi_rad_var, norm_e0]⟩,
      fun k i x θ ↦ ⟨memLp_infinitePi_rad_add (k, i, .gThetaTheta) _ _, by
        dsimp only [witnessOracles, sv, boolToSample]
        rw [integral_infinitePi_rad_var, ContinuousLinearMap.norm_id]⟩,
      fun k i x θ ↦ ⟨memLp_infinitePi_rad_add (k, i, .gXTheta) _ _, by
        dsimp only [witnessOracles, sv, boolToSample]
        rw [integral_infinitePi_rad_var, ContinuousLinearMap.norm_id]⟩,
      fun k i x θ ↦ ⟨memLp_infinitePi_rad_add (k, i, .fTheta) _ _, by
        dsimp only [witnessOracles, sv, boolToSample]; rw [integral_infinitePi_rad_var, norm_e0]⟩,
      fun k i x θ ↦ ⟨memLp_infinitePi_rad_add (k, i, .fX) _ _, by
        dsimp only [witnessOracles, sv, boolToSample]; rw [integral_infinitePi_rad_var, norm_e0]⟩⟩
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp only [witnessOracles, witnessG_innerGradTheta_zero]
        exact (((continuous_snd.comp continuous_fst).sub
          (continuous_fst.comp continuous_fst)).add (hrad.smul continuous_const)).stronglyMeasurable
      · simp only [witnessOracles, witnessG_innerGradTheta_one]
        exact ((((continuous_snd.comp continuous_fst).sub
          (continuous_fst.comp continuous_fst)).sub continuous_const).add
          (hrad.smul continuous_const)).stronglyMeasurable
    · simp only [witnessOracles, witnessG_innerHessThetaTheta]
      exact (continuous_const.add (hrad.smul continuous_const)).stronglyMeasurable
    · simp only [witnessOracles, witnessG_innerHessXTheta]
      exact (continuous_const.add (hrad.smul continuous_const)).stronglyMeasurable
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp only [witnessOracles, witnessF_outerGradTheta_zero]
        have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Bool ↦
            Real.cos (q.1.2 0)) :=
          Real.continuous_cos.comp
            ((contDiff_coord0.continuous.comp continuous_snd).comp continuous_fst)
        exact ((hc.smul continuous_const).add (hrad.smul continuous_const)).stronglyMeasurable
      · simp only [witnessOracles, witnessF_outerGradTheta_one]
        have hs : Continuous (fun q : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Bool ↦
            -Real.sin (q.1.2 0)) :=
          (Real.continuous_sin.comp
            ((contDiff_coord0.continuous.comp continuous_snd).comp continuous_fst)).neg
        exact ((hs.smul continuous_const).add (hrad.smul continuous_const)).stronglyMeasurable
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp only [witnessOracles, witnessF_outerGradX_zero]
        exact ((continuous_fst.comp continuous_fst).add
          (hrad.smul continuous_const)).stronglyMeasurable
      · simp only [witnessOracles, witnessF_outerGradX_one]
        exact (((continuous_fst.comp continuous_fst).sub continuous_const).add
          (hrad.smul continuous_const)).stronglyMeasurable
  · refine ⟨-1, fun x ↦ ?_⟩
    rw [globalObjective_def, nodeAvg_def, Fin.sum_univ_two, localObjective_def, localObjective_def]
    simp only [witnessF, Nat.cast_ofNat, smul_eq_mul]
    nlinarith [Real.neg_one_le_sin ((thetaStar witnessG 0 x) 0),
      Real.neg_one_le_cos ((thetaStar witnessG 1 x) 0), sq_nonneg (x 0), sq_nonneg (x 0 - 1)]
  · intro x h
    rw [witnessG_thetaStar_zero, witnessG_thetaStar_one] at h
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp only [PiLp.add_apply, e0_apply] at hc; linarith

end NonVacuityWitness

end Papers.arxiv_2312_14690
