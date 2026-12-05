module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Zhang, Jiang Hu, Mikael Johansson,
   "Composite federated learning with heterogeneous data", arXiv:2309.01795 (v1),
   https://arxiv.org/abs/2309.01795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Calculus.FDeriv.Norm
public import Papers.arxiv_2309_01795.Convergence

/-!
# Concrete Non-Vacuity Witnesses and Indicator Boundary Counterexample

Constructs an explicit heterogeneous two-worker $\ell_1$-regularized composite problem in
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) instantiating all hypotheses of Theorem 3.4
(`compositeFL_linear_convergence`) and Corollary 3.6 (`compositeFL_linear_convergence_indicator`),
together with a compiling counterexample on the compact convex set $\mathcal{C} = \{0\} \subset
\mathbb{R}$ (`compact_indicator_unbounded_subdifferential`) showing that compact convex
indicator functions need not have uniformly bounded subdifferentials (`BoundedSubgradRegularizer`).

## Main declarations

* `Papers.arxiv_2309_01795.witnessF` and `Papers.arxiv_2309_01795.witnessGrad`:
  two-worker heterogeneous strongly convex smooth quadratics on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2309_01795.witnessL1Reg`: $\ell_1$-norm regularizer on `EuclideanSpace ℝ (Fin 2)`
  satisfying `BoundedSubgradRegularizer 1 witnessL1Reg`.
* `Papers.arxiv_2309_01795.compositeFL_linear_convergence_witness`: concrete instantiation of
  Theorem 3.4.
* `Papers.arxiv_2309_01795.compositeFL_linear_convergence_indicator_witness`: concrete
  instantiation of Corollary 3.6 on the closed unit ball.
* `Papers.arxiv_2309_01795.compact_indicator_unbounded_subdifferential`: proof that
  $I_{\{0\}} : \mathbb{R} \to \overline{\mathbb{R}}$ satisfies `IndicatorConvexRegularizer` on a
  compact convex set yet admits no finite uniform subgradient bound $B_g$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_01795

open MeasureTheory
open scoped NNReal InnerProductSpace

section HeterogeneousEuclideanWitness

/-- First worker's target center $c_0 = (1, 0) \in \mathbb{R}^2$. -/
def witnessCenter0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

/-- Second worker's target center $c_1 = (-1, 0) \in \mathbb{R}^2$. -/
def witnessCenter1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (-1)

/-- Two-worker heterogeneous quadratic objectives $f_i(x) = \frac{1}{2}\|x - c_i\|^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessF (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) * ‖x - witnessCenter0‖ ^ 2
  else (1 / 2 : ℝ) * ‖x - witnessCenter1‖ ^ 2

/-- Exact gradients $\nabla f_i(x) = x - c_i$ of `witnessF`. -/
def witnessGrad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then x - witnessCenter0 else x - witnessCenter1

/-- The two local objectives are genuinely heterogeneous ($\nabla f_0(0) \ne \nabla f_1(0)$). -/
theorem witness_heterogeneous : witnessGrad 0 0 ≠ witnessGrad 1 0 := by
  intro h
  have h0 : (witnessGrad 0 0) 0 = -1 := by
    simp [witnessGrad, witnessCenter0]
  have h1 : (witnessGrad 1 0) 0 = 1 := by
    simp [witnessGrad, witnessCenter1]
  rw [h, h1] at h0
  norm_num at h0

private lemma half_norm_sq_sub_strongConvexOn (c : EuclideanSpace ℝ (Fin 2)) :
    StrongConvexOn Set.univ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  rw [StrongConvexOn]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 -
      ‖(a • x + b • y) - c‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have hvec : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    have hdiff : (x - c) - (y - c) = x - y := sub_sub_sub_cancel_right x y c
    rw [hvec, ← hdiff]
    set u := x - c
    set v := y - c
    have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have hau : ‖a • u + b • v‖ ^ 2 =
        a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      ring
    rw [hau, hsub]
    have ha2 : a ^ 2 = a * (1 - b) := by
      have h1 : a = 1 - b := by linarith
      calc a ^ 2 = a * a := sq a
        _ = a * (1 - b) := by rw [← h1]
    have hb2 : b ^ 2 = b * (1 - a) := by
      have h1 : b = 1 - a := by linarith
      calc b ^ 2 = b * b := sq b
        _ = b * (1 - a) := by rw [← h1]
    rw [ha2, hb2]
    ring
  have hgoal : (1 / 2 : ℝ) * ‖(a • x + b • y) - c‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖x - c‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y - c‖ ^ 2) -
        a * b * (1 / 2 * ‖x - y‖ ^ 2) := by
    linarith
  simpa only [smul_eq_mul] using hgoal

private lemma half_norm_sq_sub_hasLipschitzGrad (c : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasLipschitzGrad 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - c) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hhalf := (TauCeti.hasFDerivAt_norm_sq_sub c x).const_mul (1 / 2 : ℝ)
    refine hhalf.congr_fderiv ?_
    ext v
    simp
  · rw [one_mul, sub_sub_sub_cancel_right]

/-- `witnessF` satisfies Assumption 3.1 (`LocalSmoothStrongConvex 1 1 witnessF witnessGrad`). -/
theorem witness_localSmoothStrongConvex :
    LocalSmoothStrongConvex 1 1 witnessF witnessGrad := by
  refine ⟨zero_lt_one, zero_lt_one, fun i ↦ ?_⟩
  fin_cases i
  · exact ⟨half_norm_sq_sub_strongConvexOn witnessCenter0,
      half_norm_sq_sub_hasLipschitzGrad witnessCenter0⟩
  · exact ⟨half_norm_sq_sub_strongConvexOn witnessCenter1,
      half_norm_sq_sub_hasLipschitzGrad witnessCenter1⟩

/-- Scaled $\ell_1$-norm regularizer $g(x) = \frac{1}{2}(|x_0| + |x_1|)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessL1Reg (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((1 / 2 : ℝ) * (|x 0| + |x 1|) : ℝ) : EReal)

/-- `witnessL1Reg` satisfies Assumption 3.2 (`BoundedSubgradRegularizer 1 witnessL1Reg`). -/
theorem witness_boundedSubgradRegularizer :
    BoundedSubgradRegularizer 1 witnessL1Reg := by
  refine ⟨zero_le_one,
    ⟨fun x h ↦ EReal.coe_ne_bot _ h, 0, EReal.coe_ne_top _⟩,
    ?_, ?_, ?_⟩
  · rw [convex_iff_forall_pos]
    rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      witnessL1Reg, EReal.coe_le_coe_iff] at hxr hys ⊢
    have h0 : |(a • x + b • y) 0| ≤ a * |x 0| + b * |y 0| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb.le]
    have h1 : |(a • x + b • y) 1| ≤ a * |x 1| + b * |y 1| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha.le, abs_of_nonneg hb.le]
    nlinarith
  · have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply _ _ (0 : Fin 2)
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply _ _ (1 : Fin 2)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (|x 0| + |x 1|)) :=
      continuous_const.mul ((continuous_abs.comp h0).add (continuous_abs.comp h1))
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · intro x s hs
    have hy := ((TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ (Fin 2)))).1 hs).2.2
      (x + s)
    simp only [innerₗ_apply_apply, add_sub_cancel_left, witnessL1Reg] at hy
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hy
    have hdiff0 : |(x + s) 0| - |x 0| ≤ |s 0| := by
      simp only [PiLp.add_apply]
      have h := abs_add_le (x 0) (s 0)
      linarith
    have hdiff1 : |(x + s) 1| - |x 1| ≤ |s 1| := by
      simp only [PiLp.add_apply]
      have h := abs_add_le (x 1) (s 1)
      linarith
    have hnorm0 : |s 0| ≤ ‖s‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s (0 : Fin 2)
    have hnorm1 : |s 1| ≤ ‖s‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le s (1 : Fin 2)
    have hinner : ⟪s, s⟫_ℝ = ‖s‖ ^ 2 := real_inner_self_eq_norm_sq s
    nlinarith [norm_nonneg s]

private lemma witness_avgObj_ge (z : EuclideanSpace ℝ (Fin 2)) :
    1 / 2 ≤ avgObj witnessF z := by
  have hsum : avgObj witnessF z =
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖z - witnessCenter0‖ ^ 2 +
        (1 / 2 : ℝ) * ‖z - witnessCenter1‖ ^ 2) := by
    simp [avgObj_def, Fin.sum_univ_two, witnessF]
  have hpar : ‖z - witnessCenter0‖ ^ 2 + ‖z - witnessCenter1‖ ^ 2 =
      2 * ‖z‖ ^ 2 + 2 := by
    have hc1 : witnessCenter1 = -witnessCenter0 := by
      ext j; fin_cases j <;> simp [witnessCenter0, witnessCenter1]
    have h0n : ‖witnessCenter0‖ ^ 2 = 1 := by simp [witnessCenter0]
    rw [hc1, sub_neg_eq_add]
    have hpa := parallelogram_law_with_norm ℝ z witnessCenter0
    rw [h0n] at hpa
    linarith
  nlinarith [sq_nonneg ‖z‖]

/-- $0 \in \mathbb{R}^2$ is a global minimizer of `avgObj witnessF + witnessL1Reg`. -/
theorem witness_zero_isMin :
    witnessL1Reg 0 ≠ ⊤ ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        TauCeti.erealCompositeObj (avgObj witnessF) witnessL1Reg 0 ≤
          TauCeti.erealCompositeObj (avgObj witnessF) witnessL1Reg z := by
  refine ⟨EReal.coe_ne_top _, fun z ↦ ?_⟩
  have havg0 : avgObj witnessF 0 = 1 / 2 := by
    simp [avgObj_def, witnessF, witnessCenter0, witnessCenter1]
  have havg_z := witness_avgObj_ge z
  have hg0 : witnessL1Reg 0 = (0 : EReal) := by simp [witnessL1Reg]
  have hgz : (0 : EReal) ≤ witnessL1Reg z := by
    simp only [witnessL1Reg]
    exact EReal.coe_nonneg.2 (by positivity)
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
  simp only [havg0, hg0, add_zero]
  calc (((1 / 2 : ℝ) : EReal))
      ≤ ((avgObj witnessF z : ℝ) : EReal) := EReal.coe_le_coe_iff.2 havg_z
    _ = ((avgObj witnessF z : ℝ) : EReal) + 0 := (add_zero _).symm
    _ ≤ ((avgObj witnessF z : ℝ) : EReal) + witnessL1Reg z := add_le_add_right hgz _

/-- Concrete local step size $\eta = 1/450$. -/
def witnessEta : ℝ≥0 := ⟨1 / 450, by norm_num⟩

/-- Concrete global step size $\eta_g = \sqrt{2}$. -/
def witnessEtaG : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩

/-- `witnessEta` and `witnessEtaG` satisfy `StepSizeChoice 1 1 witnessEta witnessEtaG 2 2`. -/
theorem witness_stepSizeChoice : StepSizeChoice 1 1 witnessEta witnessEtaG 2 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < (1 / 450 : ℝ)
    norm_num
  · change (0 : ℝ) < Real.sqrt 2
    exact Real.sqrt_pos.2 (by norm_num)
  · rw [tEta_def]
    change ((1 / 450 : ℝ) * Real.sqrt 2 * ((2 : ℕ) : ℝ)) ≤ 1 / (150 * 1 ^ 2)
    have hsq : ((1 / 450 : ℝ) * Real.sqrt 2 * ((2 : ℕ) : ℝ)) ^ 2 ≤
        (1 / (150 * 1 ^ 2 : ℝ)) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc ((1 / 450 : ℝ) * Real.sqrt 2 * ((2 : ℕ) : ℝ)) ^ 2
          = (4 / 202500 : ℝ) * Real.sqrt 2 ^ 2 := by push_cast; ring
        _ = 8 / 202500 := by rw [hs2]; norm_num
        _ ≤ (1 / (150 * 1 ^ 2 : ℝ)) ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 hsq
  · change Real.sqrt 2 = Real.sqrt ((2 : ℕ) : ℝ)
    norm_num

private lemma witness_filteredStochasticGradients (g : EuclideanSpace ℝ (Fin 2) → EReal) :
    FilteredStochasticGradients (Measure.dirac (PUnit.unit : PUnit.{1}))
      (fun _ _ ↦ ⊤) witnessGrad g witnessEta witnessEtaG 2 (fun _ ↦ 0)
      (fun _ _ _ i x ↦ witnessGrad i x) 0 1 := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
    stronglyMeasurable_const, fun _ _ _ ↦ stronglyMeasurable_const,
    fun _ _ _ ↦ memLp_dirac (by simp),
    fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
  · exact Filter.EventuallyEq.of_eq
      (condExp_const (μ := Measure.dirac (PUnit.unit : PUnit.{1})) (m := ⊤) le_rfl _)
  · simp [stochGradAt_def]
  · simp only [stochGradAt_def, sub_self, inner_zero_left]
    exact Filter.EventuallyEq.of_eq
      (condExp_const (μ := Measure.dirac (PUnit.unit : PUnit.{1})) (m := ⊤) le_rfl (0 : ℝ))

/-- **Joint intended-domain instantiation of Theorem 3.4**:
all hypotheses of `compositeFL_linear_convergence` are jointly satisfied on the heterogeneous
two-worker $\ell_1$-regularized quadratic problem in $\mathbb{R}^2$. -/
theorem compositeFL_linear_convergence_witness (R : ℕ) :
    expectLyapunovOmega (Measure.dirac (PUnit.unit : PUnit.{1}))
      witnessGrad witnessL1Reg witnessEta witnessEtaG 2 (fun _ ↦ 0)
      (fun _ _ _ i x ↦ witnessGrad i x) 0 R ≤
    (1 - 1 * tEta (witnessEta : ℝ) (witnessEtaG : ℝ) 2 / 3) ^ R *
      expectLyapunovOmega (Measure.dirac (PUnit.unit : PUnit.{1}))
        witnessGrad witnessL1Reg witnessEta witnessEtaG 2 (fun _ ↦ 0)
        (fun _ _ _ i x ↦ witnessGrad i x) 0 0 +
    (30 * (witnessEta : ℝ) * (witnessEtaG : ℝ) / 1) *
      (0 ^ 2 / (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) +
    (21 * ((2 : ℕ) : ℝ) * (witnessEta : ℝ) * (witnessEtaG : ℝ) /
      (1 * ((2 : ℕ) : ℝ))) * 1 ^ 2 :=
  compositeFL_linear_convergence
    (P := Measure.dirac (PUnit.unit : PUnit.{1}))
    witness_localSmoothStrongConvex witness_boundedSubgradRegularizer
    witness_stepSizeChoice (witness_filteredStochasticGradients witnessL1Reg)
    (memLp_dirac (by simp)) witness_zero_isMin.1 witness_zero_isMin.2 R

/-- Closed unit ball $\mathcal{C} = \{x \in \mathbb{R}^2 : \|x\| \le 1\}$. -/
def witnessBall : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Indicator regularizer $I_{\mathcal{C}}$ on `witnessBall`. -/
def witnessBallReg : EuclideanSpace ℝ (Fin 2) → EReal :=
  VariationalAnalysis.charIndicator witnessBall

/-- `witnessBallReg` satisfies `IndicatorConvexRegularizer witnessBall witnessBallReg`. -/
theorem witness_indicatorConvexRegularizer :
    IndicatorConvexRegularizer witnessBall witnessBallReg :=
  ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 1, rfl⟩

/-- $0 \in \mathrm{int}(\mathcal{C})$ satisfies `InteriorOptimalGradZero witnessGrad 0`. -/
theorem witness_interiorOptimalGradZero :
    InteriorOptimalGradZero witnessGrad 0 := by
  ext j
  fin_cases j <;> simp [avgGrad_def, avgVec_def, Fin.sum_univ_two,
    witnessGrad, witnessCenter0, witnessCenter1]

private theorem witness_ball_zero_isMin :
    witnessBallReg 0 ≠ ⊤ ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        TauCeti.erealCompositeObj (avgObj witnessF) witnessBallReg 0 ≤
          TauCeti.erealCompositeObj (avgObj witnessF) witnessBallReg z := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessBall :=
    Metric.mem_closedBall_self zero_le_one
  refine ⟨by simp [witnessBallReg, VariationalAnalysis.charIndicator_of_mem h0_mem], fun z ↦ ?_⟩
  have havg0 : avgObj witnessF 0 = 1 / 2 := by
    simp [avgObj_def, witnessF, witnessCenter0, witnessCenter1]
  have havg_z := witness_avgObj_ge z
  have hg0 : witnessBallReg 0 = (0 : EReal) :=
    VariationalAnalysis.charIndicator_of_mem h0_mem
  have hgz : (0 : EReal) ≤ witnessBallReg z :=
    VariationalAnalysis.charIndicator_nonneg witnessBall z
  rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def]
  simp only [havg0, hg0, add_zero]
  calc (((1 / 2 : ℝ) : EReal))
      ≤ ((avgObj witnessF z : ℝ) : EReal) := EReal.coe_le_coe_iff.2 havg_z
    _ = ((avgObj witnessF z : ℝ) : EReal) + 0 := (add_zero _).symm
    _ ≤ ((avgObj witnessF z : ℝ) : EReal) + witnessBallReg z := add_le_add_right hgz _

/-- **Joint intended-domain instantiation of Corollary 3.6**:
all hypotheses of `compositeFL_linear_convergence_indicator` are jointly satisfied on the
closed unit ball in $\mathbb{R}^2$. -/
theorem compositeFL_linear_convergence_indicator_witness (R : ℕ) :
    expectLyapunovOmega (Measure.dirac (PUnit.unit : PUnit.{1}))
      witnessGrad witnessBallReg witnessEta witnessEtaG 2 (fun _ ↦ 0)
      (fun _ _ _ i x ↦ witnessGrad i x) 0 R ≤
    (1 - 1 * tEta (witnessEta : ℝ) (witnessEtaG : ℝ) 2 / 3) ^ R *
      expectLyapunovOmega (Measure.dirac (PUnit.unit : PUnit.{1}))
        witnessGrad witnessBallReg witnessEta witnessEtaG 2 (fun _ ↦ 0)
        (fun _ _ _ i x ↦ witnessGrad i x) 0 0 +
    (30 * (witnessEta : ℝ) * (witnessEtaG : ℝ) / 1) *
      (0 ^ 2 / (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) :=
  compositeFL_linear_convergence_indicator
    (P := Measure.dirac (PUnit.unit : PUnit.{1}))
    witness_localSmoothStrongConvex witness_indicatorConvexRegularizer
    witness_stepSizeChoice (witness_filteredStochasticGradients witnessBallReg)
    (memLp_dirac (by simp)) witness_ball_zero_isMin.1 witness_ball_zero_isMin.2
    witness_interiorOptimalGradZero R

end HeterogeneousEuclideanWitness

section CompactIndicatorCounterexample

/-- **Counterexample to uniform subgradient boundedness for compact convex indicators
(Assumption 3.2 / Theorem 3.4)**: for the compact convex singleton $\mathcal{C} = \{0\} \subset
\mathbb{R}$, $g = I_{\{0\}}$ satisfies `IndicatorConvexRegularizer`, yet every $s \in \mathbb{R}$
belongs to $\partial I_{\{0\}}(0)$, so no finite uniform bound $B_g$ exists. -/
theorem compact_indicator_unbounded_subdifferential :
    IsCompact ({0} : Set ℝ) ∧
      IndicatorConvexRegularizer ({0} : Set ℝ) (VariationalAnalysis.charIndicator ({0} : Set ℝ)) ∧
      (∀ s : ℝ, s ∈ TauCeti.subdifferential (innerₗ ℝ)
        (VariationalAnalysis.charIndicator ({0} : Set ℝ)) 0) ∧
      ¬ ∃ B_g : ℝ, BoundedSubgradRegularizer B_g
        (VariationalAnalysis.charIndicator ({0} : Set ℝ)) := by
  have hsub : ∀ s : ℝ,
      s ∈ TauCeti.subdifferential (innerₗ ℝ)
        (VariationalAnalysis.charIndicator ({0} : Set ℝ)) 0 := by
    intro s
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨VariationalAnalysis.charIndicator_ne_bot _ 0, ?_, fun y ↦ ?_⟩
    · simp
    · by_cases hy : y = 0
      · subst hy
        simp
      · rw [VariationalAnalysis.charIndicator_of_notMem (S := ({0} : Set ℝ)) hy]
        exact le_top
  refine ⟨isCompact_singleton,
    ⟨Set.singleton_nonempty 0, isClosed_singleton, convex_singleton 0, rfl⟩,
    hsub, ?_⟩
  rintro ⟨B_g, _, _, _, _, hbound⟩
  have h1 := hbound 0 (|B_g| + 1) (hsub (|B_g| + 1))
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  linarith [le_abs_self B_g]

end CompactIndicatorCounterexample

end Papers.arxiv_2309_01795
