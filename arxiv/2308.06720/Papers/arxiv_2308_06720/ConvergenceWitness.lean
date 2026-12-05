module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xintai Chen, Biqian Feng, Yongpeng Wu,
   Derrick Wing Kwan Ng, Robert Schober, "Joint Beamforming and Antenna Movement Design for
   Moveable Antenna Systems Based on Statistical CSI", arXiv:2308.06720 (v1),
   https://arxiv.org/abs/2308.06720v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06720.Convergence
public import Papers.arxiv_2308_06720.Problem11Convergence

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stochastic Non-Vacuity Witnesses for Problems (23) and (11) CSSCA Convergence

This module provides unconditional genuinely stochastic (`Ω = Bool`, positive gradient noise
`σ_g = 1 / 2 > 0`, `m = n = Fin 2`, certifying `xHat 0 true ≠ xHat 0 false`) non-vacuity witnesses:
- `cssca_problem23_nonvacuous` invoking `Papers.arxiv_2308_06720.cssca_problem23_ae_stationarity`
  for smooth nonlinear objective `f(z) = ⟪c, z⟫_ℝ - (1 / 2) * ‖z‖ ^ 2` with `L = 1`;
- `cssca_problem11_nonvacuous` invoking
  `Papers.arxiv_2308_06720.cssca_problem11_rate_ae_stationarity_of_finite` with nonempty
  separation constraints (`D = 1 / 2 > 0`), `P = 2`, `σ = 1`, constant identity MIMO channel
  `H = 1`, and active `avgAchievableRate` covariance gradient.
-/

public section
namespace Papers.arxiv_2308_06720
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal Matrix.Norms.Frobenius ComplexOrder
noncomputable section

section WitnessHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private noncomputable def projW {C : Set E} (h1 : C.Nonempty) (h2 : Convex ℝ C) (h3 : IsClosed C)
    (u : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex h1 h3.isComplete h2 u).choose

private lemma projW_mem {C : Set E} (h1 : C.Nonempty) (h2 : Convex ℝ C) (h3 : IsClosed C)
    (u : E) : projW h1 h2 h3 u ∈ C :=
  (exists_norm_eq_iInf_of_complete_convex h1 h3.isComplete h2 u).choose_spec.1

private lemma projW_vi {C : Set E} (h1 : C.Nonempty) (h2 : Convex ℝ C) (h3 : IsClosed C)
    (u : E) {w : E} (hw : w ∈ C) :
    ⟪u - projW h1 h2 h3 u, w - projW h1 h2 h3 u⟫_ℝ ≤ 0 :=
  have hs := (exists_norm_eq_iInf_of_complete_convex h1 h3.isComplete h2 u).choose_spec
  (norm_eq_iInf_iff_real_inner_le_zero h2 hs.1).mp hs.2 w hw

private lemma projW_self {C : Set E} (h1 : C.Nonempty) (h2 : Convex ℝ C) (h3 : IsClosed C)
    {z : E} (hz : z ∈ C) : projW h1 h2 h3 z = z := by
  set p := projW h1 h2 h3 z
  have hvi := projW_vi h1 h2 h3 z hz
  have hEq : ⟪z - p, z - p⟫_ℝ = ‖z - p‖ ^ 2 := real_inner_self_eq_norm_sq (z - p)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [hvi, hEq, norm_nonneg (z - p)]) (norm_nonneg _)))).symm

private lemma hasGradientAt_inner_sub_half_norm_sq (c z : E) :
    HasGradientAt (fun w ↦ ⟪c, w⟫_ℝ - (1 / 2 : ℝ) * ‖w‖ ^ 2) (c - z) z := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < 2 * δ)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hEq : (⟪c, z + h⟫_ℝ - (1 / 2 : ℝ) * ‖z + h‖ ^ 2) - (⟪c, z⟫_ℝ - (1 / 2 : ℝ) * ‖z‖ ^ 2) -
      (InnerProductSpace.toDual ℝ E (c - z)) h = -(1 / 2) * ‖h‖ ^ 2 := by
    simp only [InnerProductSpace.toDual_apply_apply, inner_add_right, inner_sub_left,
      norm_add_sq_real]
    ring
  rw [hEq, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg ‖h‖])]
  nlinarith [norm_nonneg h]

end WitnessHelpers

private noncomputable def stochIterSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (proj : E → E) (τ γ : ℕ → ℝ) (x0 c v : E) (ω : Bool) : ℕ → E × E
  | 0 => (x0, 0)
  | r + 1 =>
    let ih := stochIterSeq proj τ γ x0 c v ω r
    let g_r := if r = 0 then (if ω then v else -v) else c - ih.1
    let p_next := (1 - τ r) • ih.2 + τ r • (g_r - (2 * (-1 : ℝ)) • ih.1)
    (convexUpdate (γ r) ih.1 (proj ((1 / 2 : ℝ) • p_next)), p_next)

private noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_boolUniform : IsProbabilityMeasure boolUniformMeasure := ⟨by
  simp only [boolUniformMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1⟩

private def boolFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ⟨fun | 0 => ⊥ | _ + 1 => inferInstance,
   fun i j hij ↦ by
     cases i with
     | zero => exact bot_le
     | succ i =>
       cases j with
       | zero => omega
       | succ j => exact le_rfl,
   fun r ↦ by cases r <;> [exact bot_le; exact le_rfl]⟩

private lemma boolFiltration_succ (r : ℕ) :
    boolFiltration (r + 1) = (inferInstance : MeasurableSpace Bool) := rfl

private lemma stronglyMeasurable_bool {E : Type*} [TopologicalSpace E] (h : Bool → E) :
    StronglyMeasurable h := by
  have : h = fun b ↦ if b = true then h true else h false := by ext b; cases b <;> rfl
  rw [this]
  exact stronglyMeasurable_const.ite (measurableSet_singleton true) stronglyMeasurable_const

private lemma boolUniform_forall_of_ae {P : Bool → Prop}
    (hP : ∀ᵐ ω ∂boolUniformMeasure, P ω) (ω : Bool) : P ω := by
  by_contra hnot
  have hzero : boolUniformMeasure {ω} = 0 :=
    le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr hnot)).trans (ae_iff.mp hP).le)
  cases ω <;> simp [boolUniformMeasure] at hzero

private lemma boolUniform_condExp_pm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : E) :
    boolUniformMeasure[fun ω : Bool ↦ if ω then v else -v | boolFiltration 0]
      =ᵐ[boolUniformMeasure] 0 := by
  have hprob := isProbabilityMeasure_boolUniform
  have hint : Integrable (fun ω : Bool ↦ if ω then v else -v) boolUniformMeasure :=
    (MemLp.of_bound (stronglyMeasurable_bool _).aestronglyMeasurable ‖v‖
      (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)).integrable one_le_two
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (boolFiltration.le 0) hint
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
  change MeasurableSet[⊥] s at hs
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
  · simp
  · simp only [Measure.restrict_univ, Pi.zero_apply, integral_zero]
    have h1 : Integrable (fun ω : Bool ↦ if ω then v else -v)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have h2 : Integrable (fun ω : Bool ↦ if ω then v else -v)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    rw [show boolUniformMeasure =
          (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ↓reduceIte,
      Bool.false_eq_true, smul_neg, add_neg_cancel]

private noncomputable def witnessMid : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ WithLp.toLp 2 ![(2 * i.val + 1 / 2 : ℝ), 1 / 2]

private noncomputable def witnessX0 : Problem23Space (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 witnessMid, WithLp.toLp 2 witnessMid), 0)

private noncomputable def witnessPerturb : Problem23Space (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then WithLp.toLp 2 ![(1 / 2 : ℝ), 0] else 0), 0), 0)

private lemma witnessX0_ne_zero : witnessX0 ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun w : Problem23Space (Fin 2) (Fin 2) ↦ w.ofLp.1.ofLp.1 0 0) h0
  change (2 * (0 : ℕ) + 1 / 2 : ℝ) = 0 at h1; norm_num at h1

private lemma norm_witnessPerturb : ‖witnessPerturb‖ = 1 / 2 := by
  have hv_sq : ‖witnessPerturb‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, witnessPerturb, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, ↓reduceIte, Fin.one_eq_zero_iff, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    norm_num
  nlinarith [norm_nonneg witnessPerturb]

private lemma witness_psd_zero :
    matrixOfCoord (0 : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ)) ∈ psdTraceBall 2 := by
  rw [mem_psdTraceBall_iff, show matrixOfCoord (0 : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ)) = 0 by
    ext i j; simp]
  exact ⟨Matrix.PosSemidef.zero, by norm_num⟩

private lemma witnessX0_mem_feasible :
    let xl : Fin 2 → ℝ := fun i ↦ (2 * i.val : ℝ)
    let xu : Fin 2 → ℝ := fun i ↦ (2 * i.val + 1 : ℝ)
    let yl : Fin 2 → ℝ := fun _ ↦ 0; let yu : Fin 2 → ℝ := fun _ ↦ 1
    witnessX0 ∈ problem23FeasibleSet xl xu yl yu xl xu yl yu 2 := by
  rw [mem_problem23FeasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, witness_psd_zero⟩ <;>
  · rw [mem_planarMovementRegion_iff]; dsimp [witnessX0, witnessMid]
    constructor <;> constructor <;> linarith

private lemma witness_step0_mem_feasible (ω : Bool) :
    let xl : Fin 2 → ℝ := fun i ↦ (2 * i.val : ℝ)
    let xu : Fin 2 → ℝ := fun i ↦ (2 * i.val + 1 : ℝ)
    let yl : Fin 2 → ℝ := fun _ ↦ 0; let yu : Fin 2 → ℝ := fun _ ↦ 1
    witnessX0 + (1 / 2 : ℝ) • (if ω then witnessPerturb else -witnessPerturb) ∈
      problem23FeasibleSet xl xu yl yu xl xu yl yu 2 := by
  rw [mem_problem23FeasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [mem_planarMovementRegion_iff]
    fin_cases i <;> cases ω <;> simp [witnessX0, witnessPerturb, witnessMid] <;> norm_num
  · rw [mem_planarMovementRegion_iff]
    fin_cases j <;> cases ω <;> simp [witnessX0, witnessPerturb, witnessMid] <;> norm_num
  · have hq : (witnessX0 + (1 / 2 : ℝ) • (if ω then witnessPerturb else -witnessPerturb)).ofLp.2 =
        0 := by cases ω <;> simp [witnessX0, witnessPerturb]
    rw [hq]; exact witness_psd_zero

private lemma witness_step0_ne :
    witnessX0 + (1 / 2 : ℝ) • witnessPerturb ≠ witnessX0 + (1 / 2 : ℝ) • (-witnessPerturb) := by
  intro hEq
  have hcoord := congrArg (fun w : Problem23Space (Fin 2) (Fin 2) ↦ w.ofLp.1.ofLp.1 0 0) hEq
  change (2 * (0 : ℕ) + 1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 / 2 : ℝ) =
      (2 * (0 : ℕ) + 1 / 2 : ℝ) + (1 / 2 : ℝ) * -(1 / 2 : ℝ) at hcoord
  norm_num at hcoord

private lemma problem23CurvatureOp_neg_one_eq {m n : Type*} [Fintype m] [Fintype n] :
    problem23CurvatureOp (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) =
      (-1 : ℝ) • ContinuousLinearMap.id ℝ (Problem23Space m n) := by
  ext1 u
  rw [problem23CurvatureOp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)) rfl

/-- Unconditional genuinely stochastic (`Ω = Bool`, positive noise `σ_g = 1/2 > 0`, smooth
nonlinear objective `f(z) = ⟪c, z⟫_ℝ - (1 / 2) * ‖z‖ ^ 2` with `L = 1`) non-vacuity witness
invoking `cssca_problem23_ae_stationarity` directly on `m = n = Fin 2`, `P = 2`, disjoint boxes
`[2i, 2i + 1] × [0, 1]`, and `cssca_stepsize_witness`. -/
theorem cssca_problem23_nonvacuous :
    let xl : Fin 2 → ℝ := fun i ↦ (2 * i.val : ℝ)
    let xu : Fin 2 → ℝ := fun i ↦ (2 * i.val + 1 : ℝ)
    let yl : Fin 2 → ℝ := fun _ ↦ 0; let yu : Fin 2 → ℝ := fun _ ↦ 1
    let C := problem23FeasibleSet xl xu yl yu xl xu yl yu 2
    ∃ (c : Problem23Space (Fin 2) (Fin 2)) (σ_g L : ℝ)
      (x xHat g : ℕ → Bool → Problem23Space (Fin 2) (Fin 2)),
      let f : Problem23Space (Fin 2) (Fin 2) → ℝ := fun z ↦ ⟪c, z⟫_ℝ - (1 / 2 : ℝ) * ‖z‖ ^ 2
      c ≠ 0 ∧ 0 < σ_g ∧ L = 1 ∧
      (∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖) ∧
      (∀ ω : Bool, ‖g 0 ω - gradient f (x 0 ω)‖ = σ_g) ∧
      xHat 0 true ≠ xHat 0 false ∧
      ∀ ω : Bool, (∀ r, x r ω ∈ C ∧ xHat r ω ∈ C) ∧
        Tendsto (fun r ↦ ‖xHat r ω - x r ω‖) atTop (𝓝 0) ∧
        ∃ xStar : Problem23Space (Fin 2) (Fin 2),
          MapClusterPt xStar atTop (x · ω) ∧ IsVariationalStationaryOn C f xStar := by
  intro xl xu yl yu C
  have hxlu : ∀ i : Fin 2, xl i ≤ xu i := fun i ↦ by dsimp [xl, xu]; linarith
  have hylu : ∀ i : Fin 2, yl i ≤ yu i := fun _ ↦ by norm_num [yl, yu]
  have hC_ne : C.Nonempty := nonempty_problem23FeasibleSet hxlu hylu hxlu hylu (by norm_num)
  have hC_conv : Convex ℝ C := convex_problem23FeasibleSet xl xu yl yu xl xu yl yu 2
  have hC_closed : IsClosed C := isClosed_problem23FeasibleSet xl xu yl yu xl xu yl yu 2
  let f : Problem23Space (Fin 2) (Fin 2) → ℝ := fun z ↦ ⟪witnessX0, z⟫_ℝ - (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hgrad : ∀ z : Problem23Space (Fin 2) (Fin 2), HasGradientAt f (witnessX0 - z) z :=
    hasGradientAt_inner_sub_half_norm_sq witnessX0
  have hgrad_eq : ∀ z, gradient f z = witnessX0 - z := fun z ↦ (hgrad z).gradient
  have hf_lip : ∀ y ∈ C, ∀ z ∈ C, ‖gradient f y - gradient f z‖ ≤ 1 * ‖y - z‖ := fun y _ z _ ↦ by
    rw [hgrad_eq, hgrad_eq, one_mul, show (witnessX0 - y) - (witnessX0 - z) = -(y - z) by abel,
      norm_neg]
  let τ := ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ)
  let γ := ProbabilityTheory.polyStepSize 1 1 1
  have hw := cssca_stepsize_witness
  have hτ0 : τ 0 = 1 := by
    rw [show τ 0 = ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ) 0 from rfl,
      ProbabilityTheory.polyStepSize_apply]; norm_num
  have hμ_prob := isProbabilityMeasure_boolUniform
  let seq : ℕ → Bool → Problem23Space (Fin 2) (Fin 2) × Problem23Space (Fin 2) (Fin 2) :=
    fun r ω ↦ stochIterSeq (projW hC_ne hC_conv hC_closed) τ γ witnessX0 witnessX0
      witnessPerturb ω r
  let x : ℕ → Bool → Problem23Space (Fin 2) (Fin 2) := fun r ω ↦ (seq r ω).1
  let xHat : ℕ → Bool → Problem23Space (Fin 2) (Fin 2) :=
    fun r ω ↦ projW hC_ne hC_conv hC_closed ((1 / 2 : ℝ) • (seq (r + 1) ω).2)
  let g : ℕ → Bool → Problem23Space (Fin 2) (Fin 2) :=
    fun r ω ↦ if r = 0 then (if ω then witnessPerturb else -witnessPerturb) else witnessX0 - x r ω
  have hx_mem : ∀ r ω, x r ω ∈ C := fun r ω ↦ Nat.rec witnessX0_mem_feasible (fun k ih ↦
    convexUpdate_mem_of_convex hC_conv (hw.2.2.1 k).1.le (hw.2.2.1 k).2 ih
      (projW_mem hC_ne hC_conv hC_closed _)) r
  have hcoeff : ∀ r ω, (seq r ω).2 =
      Optimization.quadSurrogateCoeff (-1) τ 0 (x · ω) (g · ω) r := fun r ω ↦
    Nat.rec rfl (fun k ih ↦ by
      dsimp only [seq, stochIterSeq]; rw [Optimization.quadSurrogateCoeff_succ, ih]) r
  have hg_memLp : ∀ r, MemLp (g r) 2 boolUniformMeasure := fun r ↦
    MemLp.of_bound (stronglyMeasurable_bool (g r)).aestronglyMeasurable
      (max ‖g r true‖ ‖g r false‖) (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)
  have hg_unbiased : ∀ r, boolUniformMeasure[g r | boolFiltration r] =ᵐ[boolUniformMeasure]
      fun ω ↦ gradient f (x r ω) := fun r ↦ by
    cases r with
    | zero =>
      have h0 : (fun ω : Bool ↦ gradient f (x 0 ω)) = 0 := by
        ext ω; simp only [x, seq, stochIterSeq, hgrad_eq, sub_self, Pi.zero_apply]
      rw [h0]
      exact boolUniform_condExp_pm_zero witnessPerturb
    | succ r =>
      have hge_s : g (r + 1) = fun ω ↦ gradient f (x (r + 1) ω) := by
        ext ω; simp only [g, Nat.succ_ne_zero, ↓reduceIte, hgrad_eq]
      rw [← hge_s, boolFiltration_succ r]
      exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
        (stronglyMeasurable_bool _) ((hg_memLp (r + 1)).integrable one_le_two))
  have hg_var : ∀ r, boolUniformMeasure[fun ω ↦ ‖g r ω - gradient f (x r ω)‖ ^ 2 |
      boolFiltration r] ≤ᵐ[boolUniformMeasure] fun _ ↦ (1 / 2 : ℝ) ^ 2 := fun r ↦ by
    cases r with
    | zero =>
      have hconst : (fun ω : Bool ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ 2) =
          fun _ ↦ (1 / 2 : ℝ) ^ 2 := by
        ext ω; cases ω <;> simp only [g, x, seq, stochIterSeq, ↓reduceIte, Bool.false_eq_true,
          hgrad_eq, sub_self, sub_zero, norm_neg, norm_witnessPerturb]
      rw [hconst]
      exact (Filter.EventuallyEq.of_eq
        (condExp_const (μ := boolUniformMeasure) (boolFiltration.le 0) ((1 / 2 : ℝ) ^ 2))).le
    | succ r =>
      have hzero : (fun ω : Bool ↦ ‖g (r + 1) ω - gradient f (x (r + 1) ω)‖ ^ 2) = fun _ ↦ 0 := by
        ext ω; simp only [g, Nat.succ_ne_zero, ↓reduceIte, hgrad_eq, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0)]
      rw [hzero]
      filter_upwards [Filter.EventuallyEq.of_eq
        (condExp_const (μ := boolUniformMeasure) (boolFiltration.le (r + 1)) (0 : ℝ))] with ω hω
      rw [hω]; positivity
  have hae := cssca_problem23_ae_stationarity (μ := boolUniformMeasure) (ℱ := boolFiltration)
    (L := 1) (τ_t := -1) (τ_r := -1) (τ_Q := -1) (σ_g := 1 / 2) (p₀ := 0)
    (x := x) (xHat := xHat) (g := g)
    hxlu hylu hxlu hylu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun z _ ↦ (hgrad z).differentiableAt) hf_lip
    (fun r ↦ (hw.1 r).1) (fun r ↦ (hw.1 r).2) hw.2.1.not_summable hw.2.1.summable_sq
    (fun r ↦ (hw.2.2.1 r).1) (fun r ↦ (hw.2.2.1 r).2) hw.2.2.2.2.2.1.not_summable
    hw.2.2.2.2.1 hw.2.2.2.2.2.2.1 (fun _ ↦ witnessX0_mem_feasible)
    (fun r ω ↦ projW_mem hC_ne hC_conv hC_closed _) stronglyMeasurable_const
    (fun r ↦ by rw [boolFiltration_succ r]; exact stronglyMeasurable_bool _)
    (fun r ↦ by rw [boolFiltration_succ r]; exact stronglyMeasurable_bool _)
    hg_memLp hg_unbiased hg_var (fun _ _ ↦ rfl)
    (fun r ω y hy ↦ by
      rw [problem23CurvatureOp_neg_one_eq, opQuadSurrogateEval_smul_id,
        opQuadSurrogateEval_smul_id]
      exact (Optimization.isMaxOn_quadSurrogateEval_iff_inner_gradient_nonpos (by norm_num)
        τ 0 0 (x · ω) (fun _ ↦ 0) (g · ω) (r + 1) hC_conv
        (projW_mem hC_ne hC_conv hC_closed _)).mpr (fun z hz ↦ by
          rw [Optimization.gradient_quadSurrogateEval, ← hcoeff (r + 1) ω,
            show (2 * (-1 : ℝ)) • xHat r ω + (seq (r + 1) ω).2 =
              (2 : ℝ) • ((1 / 2 : ℝ) • (seq (r + 1) ω).2 - xHat r ω) by
              rw [smul_sub, smul_smul]; norm_num; abel, real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (projW_vi hC_ne hC_conv hC_closed ((1 / 2 : ℝ) • (seq (r + 1) ω).2) hz)) hy)
  have hxHat0_eq : ∀ ω : Bool,
      xHat 0 ω = witnessX0 + (1 / 2 : ℝ) • (if ω then witnessPerturb else -witnessPerturb) :=
    fun ω ↦ by
      have hp1 : (1 / 2 : ℝ) • (seq 1 ω).2 =
          witnessX0 + (1 / 2 : ℝ) • (if ω then witnessPerturb else -witnessPerturb) := by
        dsimp only [seq, stochIterSeq]; rw [hτ0]; norm_num; module
      dsimp only [xHat]
      rw [hp1, projW_self hC_ne hC_conv hC_closed (witness_step0_mem_feasible ω)]
  have hxHat0_ne : xHat 0 true ≠ xHat 0 false := by
    rw [hxHat0_eq true, hxHat0_eq false]; exact witness_step0_ne
  refine ⟨witnessX0, 1 / 2, 1, x, xHat, g, witnessX0_ne_zero, by norm_num, rfl, hf_lip,
    fun ω ↦ ?_, hxHat0_ne, fun ω ↦ ?_⟩
  · have hgx0 : gradient (fun z ↦ ⟪witnessX0, z⟫_ℝ - (1 / 2 : ℝ) * ‖z‖ ^ 2) witnessX0 = 0 := by
      simpa only [sub_self] using hgrad_eq witnessX0
    cases ω <;> simp only [g, x, seq, stochIterSeq, ↓reduceIte, Bool.false_eq_true, hgx0,
      sub_zero, norm_neg, norm_witnessPerturb]
  · obtain ⟨hres, ⟨xStar, hcl⟩, hstat⟩ := boolUniform_forall_of_ae hae ω
    exact ⟨fun r ↦ ⟨hx_mem r ω, projW_mem hC_ne hC_conv hC_closed _⟩, hres, xStar, hcl,
      hstat xStar hcl⟩

section Problem11Helpers

private noncomputable def witnessQ1Coord : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ) :=
  WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℂ) else 0)

private lemma coordToMatrix_witnessQ1Coord :
    coordToMatrix witnessQ1Coord = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  simp [witnessQ1Coord, Matrix.one_apply]

private lemma covGradAchievableRate_one_one :
    covGradAchievableRate 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 =
      (1 / (2 * Real.log 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hS : signalPlusNoiseMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [signalPlusNoiseMatrix_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_one,
      Matrix.conjTranspose_one, smul_eq_mul]
    split_ifs <;> norm_num
  have hS_inv : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one]
    norm_num
  rw [covGradAchievableRate_def, hS, hS_inv]
  ext i j
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Complex.real_smul]
  split_ifs <;> push_cast <;> ring

private noncomputable def witnessGradQ1 : JointDesignSpace (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (0, (1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord)

private lemma hasGradientAt_avgF_constOne (w : JointDesignSpace (Fin 2) (Fin 2))
    (hw : w.ofLp.2 = witnessQ1Coord) :
    HasGradientAt (fun z : JointDesignSpace (Fin 2) (Fin 2) ↦
      avgAchievableRate (Measure.dirac ()) 1
        (fun (_ _ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (_ : Unit) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℂ))
        z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 (coordToMatrix z.ofLp.2))
      witnessGradQ1 w := by
  have hfun : (fun z : JointDesignSpace (Fin 2) (Fin 2) ↦
      avgAchievableRate (Measure.dirac ()) 1
        (fun (_ _ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (_ : Unit) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℂ))
        z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 (coordToMatrix z.ofLp.2)) =
      fun z ↦ achievableRate 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) (coordToMatrix z.ofLp.2) := by
    ext z
    rw [avgAchievableRate_def, integral_dirac]
  rw [hfun]
  have hq : HasGradientAt (fun q' : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ) ↦
      achievableRate 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) (coordToMatrix q'))
      ((1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord) witnessQ1Coord := by
    have h0 := hasGradientAt_achievableRate_coord 1 (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (q := witnessQ1Coord) (by rw [coordToMatrix_witnessQ1Coord]; exact Matrix.PosSemidef.one)
    rw [coordToMatrix_witnessQ1Coord, covGradAchievableRate_one_one] at h0
    convert h0 using 2
    ext p
    simp [witnessQ1Coord, Matrix.one_apply, Complex.real_smul]
  let π₂ : JointDesignSpace (Fin 2) (Fin 2) →L[ℝ] PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
  have hπ_val : π₂ w = witnessQ1Coord := hw
  have hq' : HasGradientAt (fun q' : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ) ↦
      achievableRate 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) (coordToMatrix q'))
      ((1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord) (π₂ w) := by
    rw [hπ_val]; exact hq
  have hcomp := hq'.hasFDerivAt.comp w π₂.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext Δz
  simp only [ContinuousLinearMap.comp_apply, π₂, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_apply, InnerProductSpace.toDual_apply_apply, witnessGradQ1]
  rw [WithLp.prod_inner_apply, inner_zero_left, zero_add]
  rfl

private lemma gradient_avgF_constOne (w : JointDesignSpace (Fin 2) (Fin 2))
    (hw : w.ofLp.2 = witnessQ1Coord) :
    gradient (fun z : JointDesignSpace (Fin 2) (Fin 2) ↦
      avgAchievableRate (Measure.dirac ()) 1
        (fun (_ _ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (_ : Unit) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℂ))
        z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 (coordToMatrix z.ofLp.2)) w = witnessGradQ1 :=
  (hasGradientAt_avgF_constOne w hw).gradient

private noncomputable def stepAB (τ γ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1 / 2)
  | r + 1 =>
    let ab := stepAB τ γ r
    let aNext := (1 - γ r) * ab.1 + γ r * ab.2
    let bNext := (1 - τ (r + 1)) * ab.2 + τ (r + 1) * aNext
    (aNext, bNext)

private lemma stepAB_bounds {τ γ : ℕ → ℝ} (hτ : ∀ r, 0 ≤ τ r ∧ τ r ≤ 1)
    (hγ : ∀ r, 0 ≤ γ r ∧ γ r ≤ 1) (r : ℕ) :
    0 ≤ (stepAB τ γ r).1 ∧ (stepAB τ γ r).1 ≤ 1 / 2 ∧
      0 ≤ (stepAB τ γ r).2 ∧ (stepAB τ γ r).2 ≤ 1 / 2 := by
  induction r with
  | zero => simp [stepAB]
  | succ r ih =>
    rcases ih with ⟨ha0, ha1, hb0, hb1⟩
    rcases hγ r with ⟨hγ0, hγ1⟩
    rcases hτ (r + 1) with ⟨hτ0, hτ1⟩
    dsimp only [stepAB]
    have haN0 : 0 ≤ (1 - γ r) * (stepAB τ γ r).1 + γ r * (stepAB τ γ r).2 := by nlinarith
    have haN1 : (1 - γ r) * (stepAB τ γ r).1 + γ r * (stepAB τ γ r).2 ≤ 1 / 2 := by nlinarith
    exact ⟨haN0, haN1, by nlinarith, by nlinarith⟩

private noncomputable def witnessT0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ WithLp.toLp 2 ![(2 * i.val : ℝ), 0])

private noncomputable def witnessDelta0 : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then WithLp.toLp 2 ![(1 / 2 : ℝ), 0] else 0)

private noncomputable def witnessP11X0 : JointDesignSpace (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2 (witnessT0, witnessT0), witnessQ1Coord)

private noncomputable def witnessP11Perturb : JointDesignSpace (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2 (witnessDelta0, 0), 0)

private lemma norm_witnessP11Perturb : ‖witnessP11Perturb‖ = 1 / 2 := by
  have hv_sq : ‖witnessP11Perturb‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, witnessP11Perturb, witnessDelta0, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, ↓reduceIte, Fin.one_eq_zero_iff,
      PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    norm_num
  nlinarith [norm_nonneg witnessP11Perturb]

private noncomputable def p11X (τ γ : ℕ → ℝ) (r : ℕ) (ω : Bool) :
    JointDesignSpace (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2
    (witnessT0 + (stepAB τ γ r).1 • (if ω then witnessDelta0 else -witnessDelta0), witnessT0),
    witnessQ1Coord)

private noncomputable def p11XHat (τ γ : ℕ → ℝ) (r : ℕ) (ω : Bool) :
    JointDesignSpace (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2
    (witnessT0 + (stepAB τ γ r).2 • (if ω then witnessDelta0 else -witnessDelta0), witnessT0),
    witnessQ1Coord)

private noncomputable def p11G (r : ℕ) (ω : Bool) : JointDesignSpace (Fin 2) (Fin 2) :=
  if r = 0 then witnessGradQ1 + (if ω then witnessP11Perturb else -witnessP11Perturb)
  else witnessGradQ1

private noncomputable def p11P0 : JointDesignSpace (Fin 2) (Fin 2) :=
  WithLp.toLp 2 (0, (2 + 1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord)

private lemma p11X_zero (τ γ : ℕ → ℝ) (ω : Bool) : p11X τ γ 0 ω = witnessP11X0 := by
  simp [p11X, stepAB, witnessP11X0]

private lemma p11X_succ (τ γ : ℕ → ℝ) (r : ℕ) (ω : Bool) :
    p11X τ γ (r + 1) ω = convexUpdate (γ r) (p11X τ γ r ω) (p11XHat τ γ r ω) := by
  rw [convexUpdate_def]
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) ?_
  · apply PiLp.ext; intro i; apply PiLp.ext; intro k
    cases ω <;> simp [p11X, p11XHat, stepAB] <;> ring
  · apply PiLp.ext; intro i; apply PiLp.ext; intro k
    simp [p11X, p11XHat]; ring
  · apply PiLp.ext; intro p
    simp [p11X, p11XHat]; ring

private lemma p11_mem_box {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (ω : Bool) (i : Fin 2) :
    (witnessT0 + a • (if ω then witnessDelta0 else -witnessDelta0)) i ∈
      planarMovementRegion (-4) 4 (-4) 4 := by
  rw [mem_planarMovementRegion_iff]
  fin_cases i <;> cases ω <;> simp [witnessT0, witnessDelta0] <;> constructor <;> linarith

private lemma p11XHat0_ne (τ γ : ℕ → ℝ) : p11XHat τ γ 0 true ≠ p11XHat τ γ 0 false := by
  intro hEq
  have hcoord := congrArg (fun w : JointDesignSpace (Fin 2) (Fin 2) ↦ w.ofLp.1.ofLp.1 0 0) hEq
  simp [p11XHat, stepAB, witnessT0, witnessDelta0] at hcoord
  norm_num at hcoord

private lemma p11_sep_sq_lower {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (ω : Bool)
    {i j : Fin 2} (hij : i ≠ j) :
    (45 / 16 : ℝ) ≤
      ‖(witnessT0 + a • (if ω then witnessDelta0 else -witnessDelta0)) i -
        (witnessT0 + a • (if ω then witnessDelta0 else -witnessDelta0)) j‖ ^ 2 -
        (1 / 2 : ℝ) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · cases ω <;> simp [witnessT0, witnessDelta0] <;> nlinarith
  · cases ω <;> simp [witnessT0, witnessDelta0] <;> nlinarith
  · exact (hij rfl).elim

private lemma p11_sepSurrogate_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1 / 2) (ω : Bool) {i j : Fin 2} (hij : i ≠ j) :
    0 ≤ sepSurrogate (-1)
      ((witnessT0 + a • (if ω then witnessDelta0 else -witnessDelta0)) i)
      ((witnessT0 + a • (if ω then witnessDelta0 else -witnessDelta0)) j)
      ((witnessT0 + b • (if ω then witnessDelta0 else -witnessDelta0)) i)
      ((witnessT0 + b • (if ω then witnessDelta0 else -witnessDelta0)) j) - (1 / 2 : ℝ) ^ 2 := by
  rw [sepSurrogate_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · cases ω <;> simp [witnessT0, witnessDelta0] <;> nlinarith
  · cases ω <;> simp [witnessT0, witnessDelta0] <;> nlinarith
  · exact (hij rfl).elim

private lemma p11_t_coeff_eq {τ γ : ℕ → ℝ} (hτ0 : τ 0 = 1) (r : ℕ) (ω : Bool) :
    Optimization.quadSurrogateCoeff (-1) τ 0 (fun k ↦ (p11X τ γ k ω).ofLp.1.ofLp.1)
      (fun k ↦ (p11G k ω).ofLp.1.ofLp.1) (r + 1) = (2 : ℝ) • (p11XHat τ γ r ω).ofLp.1.ofLp.1 := by
  induction r with
  | zero =>
    rw [Optimization.quadSurrogateCoeff_succ, Optimization.quadSurrogateCoeff_zero, hτ0]
    simp only [sub_self, zero_smul, zero_add, one_smul, p11G, ↓reduceIte, p11X, p11XHat,
      witnessGradQ1, witnessP11Perturb, stepAB, zero_smul, add_zero]
    ext i k
    fin_cases i <;> cases ω <;> simp [witnessT0, witnessDelta0] <;> ring
  | succ r ih =>
    rw [Optimization.quadSurrogateCoeff_succ, ih]
    simp only [p11G, Nat.succ_ne_zero, ↓reduceIte, witnessGradQ1, p11X, p11XHat, stepAB]
    ext i k
    fin_cases i <;> cases ω <;> simp [witnessT0, witnessDelta0] <;> ring

private lemma p11_r_coeff_eq {τ : ℕ → ℝ} (hτ0 : τ 0 = 1) (r : ℕ) :
    Optimization.quadSurrogateCoeff (-1) τ 0 (fun _ ↦ witnessT0) (fun _ ↦ 0) (r + 1) =
      (2 : ℝ) • witnessT0 := by
  induction r with
  | zero =>
    rw [Optimization.quadSurrogateCoeff_succ, Optimization.quadSurrogateCoeff_zero, hτ0]
    norm_num
  | succ r ih =>
    rw [Optimization.quadSurrogateCoeff_succ, ih]
    module

private lemma p11_Q_coeff_eq (τ : ℕ → ℝ) (r : ℕ) :
    Optimization.quadSurrogateCoeff (-1) τ ((2 + 1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord)
      (fun _ ↦ witnessQ1Coord) (fun _ ↦ (1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord) r =
      (2 + 1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Optimization.quadSurrogateCoeff_succ, ih]
    module

private lemma inner_witnessQ1Coord_eq_trace_re (q : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ)) :
    ⟪witnessQ1Coord, q⟫_ℝ = (coordToMatrix q).trace.re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [witnessQ1Coord, Matrix.trace, Matrix.diag_apply, Complex.inner]

private lemma p11_Q_inner_nonpos (q : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ))
    (hq : coordToMatrix q ∈ psdTraceBall 2) :
    ⟪(1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord, q - witnessQ1Coord⟫_ℝ ≤ 0 := by
  rw [real_inner_smul_left, inner_sub_right, inner_witnessQ1Coord_eq_trace_re,
    inner_witnessQ1Coord_eq_trace_re, coordToMatrix_witnessQ1Coord]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 := by
    simp [Matrix.trace, Matrix.diag_apply]
  have htrq : (coordToMatrix q).trace.re ≤ 2 := ((mem_psdTraceBall_iff 2 _).mp hq).2
  have hc0 : 0 < 1 / (2 * Real.log 2) := div_pos one_pos (mul_pos two_pos (Real.log_pos one_lt_two))
  exact mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith)

end Problem11Helpers

/-- Unconditional genuinely stochastic (`Ω = Bool`, positive noise `σ_g = 1 / 2 > 0`, `m = n =
Fin 2`, nonempty separation constraint `D = 1 / 2 > 0`, `P = 2`, `σ = 1`, constant identity MIMO
channel `H = 1`) non-vacuity witness invoking `cssca_problem11_rate_ae_stationarity_of_finite`
directly and certifying `xHat 0 true ≠ xHat 0 false` as well as `IsFiniteKKTStationaryOn` at a
cluster point for every realization. -/
theorem cssca_problem11_nonvacuous :
    let Ct := planarMovementRegion (-4) 4 (-4) 4
    let Cr := planarMovementRegion (-4) 4 (-4) 4
    let D : ℝ := 1 / 2
    let P : ℝ := 2
    let σ : ℝ := 1
    let μG : Measure Unit := Measure.dirac ()
    let H : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
        Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ _ ↦ 1
    let avgF : JointDesignSpace (Fin 2) (Fin 2) → ℝ := fun w ↦
      avgAchievableRate μG σ H w.ofLp.1.ofLp.1 w.ofLp.1.ofLp.2 (coordToMatrix w.ofLp.2)
    ∃ (σ_g : ℝ) (x xHat g_obj : ℕ → Bool → JointDesignSpace (Fin 2) (Fin 2)),
      0 < σ_g ∧
      (∀ ω : Bool, ‖g_obj 0 ω - gradient avgF (x 0 ω)‖ = σ_g) ∧
      xHat 0 true ≠ xHat 0 false ∧
      ∀ ω : Bool,
        (∀ r, x r ω ∈ problem11BaseSet Ct Cr P ∧ ∀ j, 0 ≤ problem11SepConstraint D j (x r ω)) ∧
        (∃ xStar ∈ problem11BaseSet Ct Cr P,
          MapClusterPt xStar atTop (x · ω) ∧
          IsFiniteKKTStationaryOn (problem11BaseSet Ct Cr P) avgF
            (problem11SepConstraint D) xStar) := by
  intro Ct Cr D P σ μG H avgF
  let τ := ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ)
  let γ := ProbabilityTheory.polyStepSize 1 1 1
  have hw := cssca_stepsize_witness
  have hτ0 : τ 0 = 1 := by
    rw [show τ 0 = ProbabilityTheory.polyStepSize 1 1 (2 / 3 : ℝ) 0 from rfl,
      ProbabilityTheory.polyStepSize_apply]
    norm_num
  have hτ01 : ∀ r, 0 ≤ τ r ∧ τ r ≤ 1 := fun r ↦ ⟨(hw.1 r).1.le, (hw.1 r).2⟩
  have hγ01 : ∀ r, 0 ≤ γ r ∧ γ r ≤ 1 := fun r ↦ ⟨(hw.2.2.1 r).1.le, (hw.2.2.1 r).2⟩
  have hCt_conv : Convex ℝ Ct := convex_planarMovementRegion (-4) 4 (-4) 4
  have hCt_comp : IsCompact Ct := Metric.isCompact_of_isClosed_isBounded
    (isClosed_planarMovementRegion (-4) 4 (-4) 4) (isBounded_planarMovementRegion (-4) 4 (-4) 4)
  have hμ_prob := isProbabilityMeasure_boolUniform
  let x := p11X τ γ
  let xHat := p11XHat τ γ
  let g_obj := p11G
  have hg_memLp : ∀ r, MemLp (g_obj r) 2 boolUniformMeasure := fun r ↦
    MemLp.of_bound (stronglyMeasurable_bool (g_obj r)).aestronglyMeasurable
      (max ‖g_obj r true‖ ‖g_obj r false‖) (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)
  have hg_unbiased : ∀ r, boolUniformMeasure[g_obj r | boolFiltration r] =ᵐ[boolUniformMeasure]
      fun ω ↦ gradient avgF (x r ω) := fun r ↦ by
    cases r with
    | zero =>
      have hgrad0 : (fun ω : Bool ↦ gradient avgF (x 0 ω)) = fun _ ↦ witnessGradQ1 := by
        ext ω; exact gradient_avgF_constOne (x 0 ω) rfl
      rw [hgrad0]
      have hpm_int : Integrable (fun ω : Bool ↦ if ω then witnessP11Perturb else -witnessP11Perturb)
          boolUniformMeasure :=
        (MemLp.of_bound (stronglyMeasurable_bool _).aestronglyMeasurable ‖witnessP11Perturb‖
          (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp)).integrable one_le_two
      have hadd := condExp_add (integrable_const witnessGradQ1) hpm_int (boolFiltration 0)
      have hconst := condExp_const (μ := boolUniformMeasure) (boolFiltration.le 0) witnessGradQ1
      have hpm := boolUniform_condExp_pm_zero witnessP11Perturb
      have hg0_eq : g_obj 0 = (fun _ : Bool ↦ witnessGradQ1) +
          fun ω : Bool ↦ if ω then witnessP11Perturb else -witnessP11Perturb := rfl
      rw [hg0_eq]
      filter_upwards [hadd, hpm] with ω hω1 hω2
      change boolUniformMeasure[((fun _ : Bool ↦ witnessGradQ1) +
        fun b : Bool ↦ if b then witnessP11Perturb else -witnessP11Perturb) | boolFiltration 0] ω =
        witnessGradQ1
      rw [hω1]
      simp only [Pi.add_apply, hconst, hω2, Pi.zero_apply, add_zero]
    | succ r =>
      have hge_s : g_obj (r + 1) = fun ω ↦ gradient avgF (x (r + 1) ω) := by
        ext ω
        simp only [g_obj, p11G, Nat.succ_ne_zero, ↓reduceIte]
        exact (gradient_avgF_constOne (x (r + 1) ω) rfl).symm
      rw [← hge_s, boolFiltration_succ r]
      exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
        (stronglyMeasurable_bool _) ((hg_memLp (r + 1)).integrable one_le_two))
  have hg_var : ∀ r, boolUniformMeasure[fun ω ↦ ‖g_obj r ω - gradient avgF (x r ω)‖ ^ 2 |
      boolFiltration r] ≤ᵐ[boolUniformMeasure] fun _ ↦ (1 / 2 : ℝ) ^ 2 := fun r ↦ by
    cases r with
    | zero =>
      have hconst : (fun ω : Bool ↦ ‖g_obj 0 ω - gradient avgF (x 0 ω)‖ ^ 2) =
          fun _ ↦ (1 / 2 : ℝ) ^ 2 := by
        ext ω
        rw [gradient_avgF_constOne (x 0 ω) rfl]
        cases ω <;> simp only [g_obj, p11G, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_left,
          norm_neg, norm_witnessP11Perturb]
      rw [hconst]
      exact (Filter.EventuallyEq.of_eq
        (condExp_const (μ := boolUniformMeasure) (boolFiltration.le 0) ((1 / 2 : ℝ) ^ 2))).le
    | succ r =>
      have hzero : (fun ω : Bool ↦ ‖g_obj (r + 1) ω - gradient avgF (x (r + 1) ω)‖ ^ 2) =
          fun _ ↦ 0 := by
        ext ω
        rw [gradient_avgF_constOne (x (r + 1) ω) rfl]
        simp only [g_obj, p11G, Nat.succ_ne_zero, ↓reduceIte, sub_self, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0)]
      rw [hzero]
      filter_upwards [Filter.EventuallyEq.of_eq
        (condExp_const (μ := boolUniformMeasure) (boolFiltration.le (r + 1)) (0 : ℝ))] with ω hω
      rw [hω]; positivity
  have hQ_mem : coordToMatrix witnessQ1Coord ∈ psdTraceBall 2 := by
    rw [mem_psdTraceBall_iff, coordToMatrix_witnessQ1Coord]
    exact ⟨Matrix.PosSemidef.one, by simp [Matrix.trace, Matrix.diag_apply]⟩
  have hQ_ball_conv : Convex ℝ {q : PiLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℂ) |
      coordToMatrix q ∈ psdTraceBall 2} := fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
    change coordToMatrix (a • q₁ + b • q₂) ∈ psdTraceBall 2
    rw [show coordToMatrix (a • q₁ + b • q₂) = a • coordToMatrix q₁ + b • coordToMatrix q₂ by
      ext i j; simp]
    exact convex_psdTraceBall 2 hq₁ hq₂ ha hb hab
  have hae := cssca_problem11_rate_ae_stationarity_of_finite
    (Ω := Bool) (ΩG := Unit) (m := Fin 2) (n := Fin 2)
    (μ := boolUniformMeasure) (ℱ := boolFiltration) (μG := μG) (σ := σ) (H := H)
    (fun _ ↦ contDiff_const) hCt_conv hCt_comp hCt_conv hCt_comp
    (D := D) (P := P) (τ_t := -1) (τ_r := -1) (τ_Q := -1) (σ_g := 1 / 2)
    (p₀ := p11P0) (τ_g := fun _ ↦ -1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun r ↦ (hw.1 r).1) (fun r ↦ (hw.1 r).2) hw.2.1.not_summable hw.2.1.summable_sq
    (fun r ↦ (hw.2.2.1 r).1) (fun r ↦ (hw.2.2.1 r).2) hw.2.2.2.2.2.1.not_summable
    hw.2.2.2.2.1 hw.2.2.2.2.2.2.1
    (fun ω ↦ (mem_problem11BaseSet_iff Ct Cr P _).mpr ⟨fun i ↦
      p11_mem_box (stepAB_bounds hτ01 hγ01 0).1 (stepAB_bounds hτ01 hγ01 0).2.1 ω i,
      fun j ↦ by
        rw [show (x 0 ω).ofLp.1.ofLp.2 j = (witnessT0 + (0 : ℝ) • witnessDelta0) j by
          simp [x, p11X]]
        exact p11_mem_box (le_refl 0) (by norm_num) true j,
      hQ_mem⟩)
    (fun ω j ↦ by
      rcases j with ⟨⟨i, k⟩, hik⟩ | ⟨⟨i, k⟩, hik⟩
      · rw [problem11SepConstraint_inl]
        have h := p11_sep_sq_lower (stepAB_bounds hτ01 hγ01 0).1 (stepAB_bounds hτ01 hγ01 0).2.1
          ω hik
        dsimp only [D, x, p11X] at h ⊢
        linarith
      · rw [problem11SepConstraint_inr]
        have h := p11_sep_sq_lower (le_refl 0) (by norm_num) true hik
        simp only [zero_smul, add_zero] at h
        dsimp only [D, x, p11X] at h ⊢
        linarith)
    (fun r ω ↦ (mem_problem11BaseSet_iff Ct Cr P _).mpr ⟨fun i ↦
      p11_mem_box (stepAB_bounds hτ01 hγ01 r).2.2.1 (stepAB_bounds hτ01 hγ01 r).2.2.2 ω i,
      fun j ↦ by
        rw [show (xHat r ω).ofLp.1.ofLp.2 j = (witnessT0 + (0 : ℝ) • witnessDelta0) j by
          simp [xHat, p11XHat]]
        exact p11_mem_box (le_refl 0) (by norm_num) true j,
      hQ_mem⟩)
    (fun r ω j ↦ by
      rcases j with ⟨⟨i, k⟩, hik⟩ | ⟨⟨i, k⟩, hik⟩
      · rw [problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inl]
        exact p11_sepSurrogate_nonneg (stepAB_bounds hτ01 hγ01 r).1
          (stepAB_bounds hτ01 hγ01 r).2.1 (stepAB_bounds hτ01 hγ01 r).2.2.1
          (stepAB_bounds hτ01 hγ01 r).2.2.2 ω hik
      · rw [problem11SepConstraint_quadOpMinorant_eq_sepSurrogate_inr]
        rw [show (x r ω).ofLp.1.ofLp.2 = witnessT0 + (0 : ℝ) • witnessDelta0 by simp [x, p11X],
          show (p11XHat τ γ r ω).ofLp.1.ofLp.2 = witnessT0 + (0 : ℝ) • witnessDelta0 by
            simp [p11XHat]]
        exact p11_sepSurrogate_nonneg (le_refl 0) (by norm_num) (le_refl 0) (by norm_num) true hik)
    (by
      rw [show x 0 = fun _ ↦ witnessP11X0 from funext (p11X_zero τ γ)]
      exact stronglyMeasurable_const)
    (fun r ↦ by rw [boolFiltration_succ r]; exact stronglyMeasurable_bool _)
    (fun r ↦ by rw [boolFiltration_succ r]; exact stronglyMeasurable_bool _)
    hg_memLp hg_unbiased hg_var (p11X_succ τ γ)
    (fun r ω y hy _ ↦ by
      rw [opQuadSurrogateEval_problem11CurvatureOp_eq, opQuadSurrogateEval_problem11CurvatureOp_eq]
      have ht_le : Optimization.quadSurrogateEval (-1) τ p11P0.ofLp.1.ofLp.1 0
          (fun k ↦ (x k ω).ofLp.1.ofLp.1) (fun _ ↦ 0) (fun k ↦ (g_obj k ω).ofLp.1.ofLp.1)
          (r + 1) y.ofLp.1.ofLp.1 ≤
          Optimization.quadSurrogateEval (-1) τ p11P0.ofLp.1.ofLp.1 0
          (fun k ↦ (x k ω).ofLp.1.ofLp.1) (fun _ ↦ 0) (fun k ↦ (g_obj k ω).ofLp.1.ofLp.1)
          (r + 1) (xHat r ω).ofLp.1.ofLp.1 :=
        (Optimization.isMaxOn_quadSurrogateEval_iff_inner_gradient_nonpos (by norm_num) τ
          p11P0.ofLp.1.ofLp.1 0 (fun k ↦ (x k ω).ofLp.1.ofLp.1) (fun _ ↦ 0)
          (fun k ↦ (g_obj k ω).ofLp.1.ofLp.1) (r + 1) convex_univ
          (Set.mem_univ _)).mpr (fun z _ ↦ by
            rw [Optimization.gradient_quadSurrogateEval, show p11P0.ofLp.1.ofLp.1 = 0 from rfl,
              p11_t_coeff_eq hτ0 r ω,
              show (2 * (-1 : ℝ)) • (xHat r ω).ofLp.1.ofLp.1 +
                (2 : ℝ) • (p11XHat τ γ r ω).ofLp.1.ofLp.1 = 0 by
                change (2 * (-1 : ℝ)) • (p11XHat τ γ r ω).ofLp.1.ofLp.1 +
                  (2 : ℝ) • (p11XHat τ γ r ω).ofLp.1.ofLp.1 = 0
                module,
              inner_zero_left]) (Set.mem_univ _)
      have hr_le : Optimization.quadSurrogateEval (-1) τ p11P0.ofLp.1.ofLp.2 0
          (fun k ↦ (x k ω).ofLp.1.ofLp.2) (fun _ ↦ 0) (fun k ↦ (g_obj k ω).ofLp.1.ofLp.2)
          (r + 1) y.ofLp.1.ofLp.2 ≤
          Optimization.quadSurrogateEval (-1) τ p11P0.ofLp.1.ofLp.2 0
          (fun k ↦ (x k ω).ofLp.1.ofLp.2) (fun _ ↦ 0) (fun k ↦ (g_obj k ω).ofLp.1.ofLp.2)
          (r + 1) (xHat r ω).ofLp.1.ofLp.2 :=
        (Optimization.isMaxOn_quadSurrogateEval_iff_inner_gradient_nonpos (by norm_num) τ
          p11P0.ofLp.1.ofLp.2 0 (fun k ↦ (x k ω).ofLp.1.ofLp.2) (fun _ ↦ 0)
          (fun k ↦ (g_obj k ω).ofLp.1.ofLp.2) (r + 1) convex_univ
          (Set.mem_univ _)).mpr (fun z _ ↦ by
            have hg_r_eq : (fun k ↦ (g_obj k ω).ofLp.1.ofLp.2) = fun _ ↦ 0 := by
              ext k; cases k <;> cases ω <;> simp [g_obj, p11G, witnessGradQ1, witnessP11Perturb]
            rw [Optimization.gradient_quadSurrogateEval, show p11P0.ofLp.1.ofLp.2 = 0 from rfl,
              show (fun k ↦ (x k ω).ofLp.1.ofLp.2) = fun _ ↦ witnessT0 from rfl, hg_r_eq,
              p11_r_coeff_eq hτ0 r, show (xHat r ω).ofLp.1.ofLp.2 = witnessT0 from rfl,
              show (2 * (-1 : ℝ)) • witnessT0 + (2 : ℝ) • witnessT0 = 0 by module,
              inner_zero_left]) (Set.mem_univ _)
      have hQ_le : Optimization.quadSurrogateEval (-1) τ p11P0.ofLp.2 0
          (fun k ↦ (x k ω).ofLp.2) (fun _ ↦ 0) (fun k ↦ (g_obj k ω).ofLp.2)
          (r + 1) y.ofLp.2 ≤
          Optimization.quadSurrogateEval (-1) τ p11P0.ofLp.2 0
          (fun k ↦ (x k ω).ofLp.2) (fun _ ↦ 0) (fun k ↦ (g_obj k ω).ofLp.2)
          (r + 1) (xHat r ω).ofLp.2 :=
        (Optimization.isMaxOn_quadSurrogateEval_iff_inner_gradient_nonpos (by norm_num) τ
          p11P0.ofLp.2 0 (fun k ↦ (x k ω).ofLp.2) (fun _ ↦ 0)
          (fun k ↦ (g_obj k ω).ofLp.2) (r + 1) hQ_ball_conv hQ_mem).mpr (fun q hq ↦ by
            have hg_Q_eq : (fun k ↦ (g_obj k ω).ofLp.2) =
                fun _ ↦ (1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord := by
              ext k; cases k <;> cases ω <;> simp [g_obj, p11G, witnessGradQ1, witnessP11Perturb]
            rw [Optimization.gradient_quadSurrogateEval,
              show p11P0.ofLp.2 = (2 + 1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord from rfl,
              show (fun k ↦ (x k ω).ofLp.2) = fun _ ↦ witnessQ1Coord from rfl, hg_Q_eq,
              p11_Q_coeff_eq τ (r + 1),
              show (2 * (-1 : ℝ)) • witnessQ1Coord +
                (2 + 1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord =
                (1 / (2 * Real.log 2) : ℝ) • witnessQ1Coord by module]
            exact p11_Q_inner_nonpos q hq) ((mem_problem11BaseSet_iff Ct Cr P _).mp hy).2.2
      exact add_le_add (add_le_add ht_le hr_le) hQ_le)
  refine ⟨1 / 2, x, xHat, g_obj, by norm_num, fun ω ↦ ?_, p11XHat0_ne τ γ, fun ω ↦ ?_⟩
  · rw [gradient_avgF_constOne (x 0 ω) rfl]
    cases ω <;> simp [g_obj, p11G, norm_witnessP11Perturb]
  · obtain ⟨hx_all, _, ⟨xStar, hxStar_mem, hcl⟩, hstat⟩ := boolUniform_forall_of_ae hae ω
    refine ⟨hx_all, xStar, hxStar_mem, hcl, (hstat xStar hcl).2.2 ?_⟩
    rw [satisfiesMFCQOn_iff]
    refine ⟨xStar, hxStar_mem, fun j hj0 ↦ ?_⟩
    exfalso
    let F : Set (JointDesignSpace (Fin 2) (Fin 2)) :=
      {z | (45 / 16 : ℝ) ≤ problem11SepConstraint D j z}
    have hF_closed : IsClosed F := isClosed_Ici.preimage (continuous_iff_continuousAt.mpr fun z ↦
      (differentiableAt_problem11SepConstraint D j z).continuousAt)
    have hF_mem : ∀ r, x r ω ∈ F := fun r ↦ by
      rcases j with ⟨⟨i, k⟩, hik⟩ | ⟨⟨i, k⟩, hik⟩
      · exact (p11_sep_sq_lower (stepAB_bounds hτ01 hγ01 r).1 (stepAB_bounds hτ01 hγ01 r).2.1
          ω hik).trans_eq (problem11SepConstraint_inl D i k hik (x r ω)).symm
      · have h := p11_sep_sq_lower (le_refl 0) (by norm_num) true hik
        simp only [zero_smul, add_zero] at h
        exact h.trans_eq (problem11SepConstraint_inr D i k hik (x r ω)).symm
    have hcpF : ClusterPt xStar (𝓟 F) :=
      ClusterPt.mono hcl (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hF_mem)))
    have hxF : xStar ∈ F := hF_closed.closure_eq ▸ mem_closure_iff_clusterPt.mpr hcpF
    have hxF' : (45 / 16 : ℝ) ≤ problem11SepConstraint D j xStar := hxF
    linarith

end
end Papers.arxiv_2308_06720
