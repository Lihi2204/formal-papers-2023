module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Coupling
public import PaperLib.Probability.ConvexOrder.Irreducible
public import Papers.arxiv_2310_14473.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.ConvexOrder.IrreducibleCompactness
import Papers.arxiv_2310_14473.DualAttainment
import Papers.arxiv_2310_14473.Duality
import Papers.arxiv_2310_14473.MainTheorem

/-!
# Non-Vacuity Witnesses and Sharpness Counterexamples

Explicit non-degenerate domain witnesses verifying joint satisfiability of all hypotheses of
Theorem 1.1 (`americanOptimizer_mutuallySingular`, `americanOptimizer_unique_of_coupling`),
Proposition 2.1 (`relaxedPrimalValue_eq_relaxedDualValue`), and Proposition 2.2
(`exists_isExtendedRelaxedDualOptimizer_of_isIrreducibleConvexOrder`), together with a non-trivial
pure exercise boundary witness and a sharpness counterexample when strict convexity fails.

## Main declarations

* `Papers.arxiv_2310_14473.exists_joint_witness_theorem_main`: joint non-degenerate witness on
  `(barycentricBalayageMeasure (-1) 0 1, TauCeti.Probability.uniformMeasure (-3) 3)` with
  `c₁ x = -2` and `c₂ (x, y) = y ^ 2` satisfying every hypothesis of Theorem 1.1 simultaneously
  and exhibiting an American primal optimizer `(π, 0)` with `P_c = \overline{P}_c = \overline{D}_c`.
* `Papers.arxiv_2310_14473.exists_nontrivial_pure_exercise_measure`: explicit non-trivial pure
  exercise measure `μ₁ = ENNReal.ofReal (1 / 2) • Measure.dirac 1` dominated by
  `μ = barycentricBalayageMeasure (-1) 0 1` with `μ₁ ≠ 0`, `μ₁ ≠ μ`, and `μ₁ ⊥ μ - μ₁`.
* `Papers.arxiv_2310_14473.exists_non_strictly_convex_non_pure_optimizer`: sharpness witness
  showing that dropping strict convexity of `y ↦ c₂(x, y)` allows randomized optimizers
  `μ₁ = 2⁻¹ • μ` violating `μ₁ ⊥ μ - μ₁`.

## Source correspondence

* Section 1 (`arXiv:2310.14473v2`, Theorem 1.1 at `main.tex:538`, Remark at `main.tex:541`) and
  Section 2:
  `Papers.arxiv_2310_14473.exists_joint_witness_theorem_main`,
  `Papers.arxiv_2310_14473.exists_nontrivial_pure_exercise_measure`,
  `Papers.arxiv_2310_14473.exists_non_strictly_convex_non_pure_optimizer`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_14473

private lemma uniformMeasure_abs_cont (a b : ℝ) :
    TauCeti.Probability.uniformMeasure a b ≪ (volume : Measure ℝ) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hvol ↦ ?_
  rw [TauCeti.Probability.uniformMeasure_apply]
  have h0 : volume (s ∩ Set.Ioc a b) = 0 := measure_mono_null Set.inter_subset_left hvol
  rw [h0, mul_zero]

private lemma strictConvexOn_sq : StrictConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
  rw [hab, sub_self, zero_mul, add_zero] at hid
  linarith

/-- **Joint non-vacuity witness** for Theorem 1.1 (`americanOptimizer_mutuallySingular`),
Proposition 2.1 (`relaxedPrimalValue_eq_relaxedDualValue`), and Proposition 2.2
(`exists_isExtendedRelaxedDualOptimizer_of_isIrreducibleConvexOrder`): on the irreducible
martingale pair `(μ, ν) = (barycentricBalayageMeasure (-1) 0 1, uniformMeasure (-3) 3)` with
payoffs `c₁ x = -2` and `c₂ (x, y) = y ^ 2`, all hypotheses of Theorem 1.1 hold jointly,
`P_c = \overline{P}_c = \overline{D}_c`, and there exists an American primal optimizer `(π, μ₁)`
satisfying `μ₁ ⊥ μ - μ₁`. -/
theorem exists_joint_witness_theorem_main :
    (let μ : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-3) 3
    let c₁ : ℝ → ℝ := fun _ ↦ -2
    let c₂ : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2
    Continuous c₁ ∧ Continuous c₂ ∧ IsIrreducibleConvexOrder μ ν ∧
      (∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
        ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y) ∧
      ν ≪ (volume : Measure ℝ) ∧
      (∀ᵐ x ∂μ, StrictConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y))) ∧
      (∀ᵐ x ∂μ, c₁ x ≠ c₂ (x, x)) ∧
      americanPrimalValue c₁ c₂ μ ν = relaxedPrimalValue (americanCostVec c₁ c₂) μ ν ∧
      relaxedPrimalValue (americanCostVec c₁ c₂) μ ν =
        relaxedDualValue (americanCostVec c₁ c₂) μ ν ∧
      ∃ π : Measure (ℝ × ℝ), ∃ μ₁ : Measure ℝ,
        IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁ ∧ μ₁.MutuallySingular (μ - μ₁)) := by
  dsimp only
  set μ : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
  set ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-3) 3
  set c₁ : ℝ → ℝ := fun _ ↦ -2
  set c₂ : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2
  have hc₁ : Continuous c₁ := continuous_const
  have hc₂ : Continuous c₂ := continuous_snd.pow 2
  have h_irr : IsIrreducibleConvexOrder μ ν :=
    isIrreducibleConvexOrder_barycentricBalayage_uniformMeasure
  have hμν : ConvexOrder μ ν := h_irr.convexOrder
  have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
  have hv_c : Continuous (fun _ : ℝ ↦ (2 : ℝ)) := continuous_const
  have hw_c : Continuous (fun y : ℝ ↦ y ^ 2) := continuous_id.pow 2
  have hv_i : Integrable (fun _ : ℝ ↦ (2 : ℝ)) μ := integrable_const 2
  have hw_i : Integrable (fun y : ℝ ↦ y ^ 2) ν :=
    TauCeti.Probability.integrable_uniformMeasure hw_c.integrableOn_Ioc
  have hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y := by
    refine ⟨fun _ ↦ 2, fun y ↦ y ^ 2, hv_c, hw_c, hv_i, hw_i, fun x y ↦ ?_⟩
    dsimp only [c₁, c₂]
    rw [abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_nonneg (sq_nonneg y)]
    norm_num
  have hν_ac : ν ≪ (volume : Measure ℝ) := uniformMeasure_abs_cont (-3) 3
  have hc₂_strict : ∀ᵐ x ∂μ, StrictConvexOn ℝ Set.univ (fun y ↦ c₂ (x, y)) :=
    ae_of_all μ fun _ ↦ strictConvexOn_sq
  have hc_ne : ∀ᵐ x ∂μ, c₁ x ≠ c₂ (x, x) := ae_of_all μ fun x h ↦ by
    dsimp only [c₁, c₂] at h
    linarith [sq_nonneg x]
  obtain ⟨π, hπ⟩ := nonempty_isMartingaleCouplingMeasure_iff_convexOrder.mpr hμν
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hc_vec_cont : ∀ l : Fin 2, Continuous (americanCostVec c₁ c₂ l) :=
    forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩
  have hdom_vec : ∃ v' w' : ℝ → ℝ, Continuous v' ∧ Continuous w' ∧ Integrable v' μ ∧
      Integrable w' ν ∧ ∀ x y : ℝ, ∑ l : Fin 2, |americanCostVec c₁ c₂ l (x, y)| ≤ v' x + w' y :=
    ⟨fun _ ↦ 2, fun y ↦ y ^ 2, hv_c, hw_c, hv_i, hw_i, fun x y ↦
      (sum_abs_americanCostVec c₁ c₂ x y).trans_le (by
        dsimp only [c₁, c₂]
        rw [abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_nonneg (sq_nonneg y)]
        norm_num)⟩
  have hpay_zero : americanPrimalPayoff c₁ c₂ π μ 0 = ∫ y, y ^ 2 ∂ν := by
    rw [americanPrimalPayoff_apply, integral_fst_sharedKernelPair_zero hπ (fun _ ↦ zero_le) c₁,
      integral_zero_measure, zero_add, sharedKernelPair_one, Measure.sub_zero,
      hπ.isCoupling.compProd_condKernel, ← hπ.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable hw_c.aestronglyMeasurable]
  have hrel_upper : relaxedPrimalValue (americanCostVec c₁ c₂) μ ν ≤ ∫ y, y ^ 2 ∂ν := by
    refine relaxedPrimalValue_le hμν fun γ hγ ↦ ?_
    have hsum_mart := hγ.sum_isMartingaleCouplingMeasure
    rw [Fin.sum_univ_two] at hsum_mart
    have h0_int : Integrable (americanCostVec c₁ c₂ 0) (γ 0) :=
      hγ.integrable_of_exists_dom hc_vec_cont hdom_vec 0
    have h1_int : Integrable (americanCostVec c₁ c₂ 1) (γ 1) :=
      hγ.integrable_of_exists_dom hc_vec_cont hdom_vec 1
    rw [americanCostVec_zero] at h0_int
    rw [americanCostVec_one] at h1_int
    have h0_nonpos : ∫ p, c₁ p.1 ∂(γ 0) ≤ 0 :=
      integral_nonpos_of_ae (ae_of_all _ fun _ ↦ by dsimp only [c₁]; norm_num)
    have h1_le_sum : ∫ p, c₂ p ∂(γ 1) ≤ ∫ p, p.2 ^ 2 ∂(γ 0 + γ 1) := by
      have hsum_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (γ 0 + γ 1) := by
        rw [← hsum_mart.snd_eq, Measure.snd] at hw_i
        exact (integrable_map_measure hw_c.aestronglyMeasurable
          measurable_snd.aemeasurable).mp hw_i
      rw [integral_add_measure (hsum_int.mono_measure (Measure.le_iff.mpr fun _ _ ↦ le_self_add))
        (hsum_int.mono_measure (Measure.le_iff.mpr fun _ _ ↦ le_add_self))]
      have h0_nn : 0 ≤ ∫ p, p.2 ^ 2 ∂(γ 0) :=
        integral_nonneg_of_ae (ae_of_all _ fun p ↦ sq_nonneg p.2)
      dsimp only [c₂]; linarith
    have htot_eq : ∫ p, p.2 ^ 2 ∂(γ 0 + γ 1) = ∫ y, y ^ 2 ∂ν := by
      rw [← hsum_mart.snd_eq, Measure.snd,
        integral_map measurable_snd.aemeasurable hw_c.aestronglyMeasurable]
    rw [relaxedPrimalPayoff_apply, Fin.sum_univ_two, americanCostVec_zero, americanCostVec_one]
    linarith
  have hle_val : ∫ y, y ^ 2 ∂ν ≤ americanPrimalValue c₁ c₂ μ ν :=
    hpay_zero ▸ le_americanPrimalValue hc₁ hc₂ hdom hπ (fun _ ↦ zero_le)
  have hval_le_rel := americanPrimalValue_le_relaxedPrimalValue hc₁ hc₂ hμν hdom
  have heq_val : americanPrimalValue c₁ c₂ μ ν = relaxedPrimalValue (americanCostVec c₁ c₂) μ ν :=
    le_antisymm hval_le_rel (hrel_upper.trans hle_val)
  have hduality : relaxedPrimalValue (americanCostVec c₁ c₂) μ ν =
      relaxedDualValue (americanCostVec c₁ c₂) μ ν :=
    relaxedPrimalValue_eq_relaxedDualValue
      (forall_continuous_americanCostVec_iff.mpr ⟨hc₁, hc₂⟩) hμν hdom_vec
  have hopt_zero : IsAmericanPrimalOptimizer c₁ c₂ μ ν π 0 :=
    isAmericanPrimalOptimizer_iff.mpr ⟨hπ, fun _ ↦ zero_le,
      le_antisymm (le_americanPrimalValue hc₁ hc₂ hdom hπ (fun _ ↦ zero_le))
        ((hval_le_rel.trans hrel_upper).trans_eq hpay_zero.symm)⟩
  have hsing := americanOptimizer_mutuallySingular hc₁ hc₂ hμν hdom hν_ac hc₂_strict hc_ne
    heq_val hopt_zero
  exact ⟨hc₁, hc₂, h_irr, hdom, hν_ac, hc₂_strict, hc_ne, heq_val, hduality,
    π, 0, hopt_zero, hsing⟩

/-- **Non-trivial pure exercise boundary witness**: on `μ = barycentricBalayageMeasure (-1) 0 1`,
the pure exercise measure `μ₁ = ENNReal.ofReal (1 / 2) • Measure.dirac 1` satisfies `μ₁ ≤ μ`,
`μ₁ ≠ 0`, `μ₁ ≠ μ`, and `μ₁.MutuallySingular (μ - μ₁)` (exercising at `x = 1` and continuing at
`x = -1`). -/
theorem exists_nontrivial_pure_exercise_measure :
    (let μ : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
    ∃ μ₁ : Measure ℝ, μ₁ ≤ μ ∧ μ₁ ≠ 0 ∧ μ₁ ≠ μ ∧ μ₁.MutuallySingular (μ - μ₁)) := by
  dsimp only
  set μ : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
  let w : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  have hw_ne0 : w ≠ 0 := by
    dsimp only [w]; rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hw_top : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ_eq : μ = w • Measure.dirac (-1) + w • Measure.dirac 1 := by
    dsimp only [μ, w]
    rw [barycentricBalayageMeasure_def]
    have hl : baryWeightLeft (-1) 0 1 = 1 / 2 := by
      rw [baryWeightLeft_apply]; norm_num
    have hr : baryWeightRight (-1) 0 1 = 1 / 2 := by
      rw [baryWeightRight_apply]; norm_num
    rw [hl, hr]
  let μ₁ : Measure ℝ := w • Measure.dirac 1
  have hμ₁_le : μ₁ ≤ μ := by
    rw [hμ_eq]; exact Measure.le_iff.mpr fun _ _ ↦ le_add_self
  have hμ_sub : μ - μ₁ = w • Measure.dirac (-1) := by
    ext s hs
    have hfin : IsFiniteMeasure μ₁ :=
      ⟨by
        dsimp only [μ₁]
        rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact hw_top.lt_top⟩
    rw [Measure.sub_apply hs hμ₁_le, hμ_eq]
    dsimp only [μ₁]
    rw [add_apply, ENNReal.add_sub_cancel_right (measure_ne_top (w • Measure.dirac 1) s)]
  refine ⟨μ₁, hμ₁_le, ?_, ?_, ?_⟩
  · intro h0
    have hv := congrArg (fun m : Measure ℝ ↦ m {1}) h0
    dsimp only [μ₁] at hv
    simp only [smul_apply, FunLike.coe_zero, Pi.zero_apply] at hv
    rw [Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply, smul_eq_mul, mul_one] at hv
    exact hw_ne0 hv
  · intro heq
    have hv := congrArg (fun m : Measure ℝ ↦ m {-1}) heq
    rw [hμ_eq] at hv
    dsimp only [μ₁] at hv
    simp only [add_apply, smul_apply] at hv
    rw [Measure.dirac_apply' _ (measurableSet_singleton (-1)),
      Measure.dirac_apply' _ (measurableSet_singleton (-1)),
      Set.indicator_of_mem (Set.mem_singleton (-1)),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({-1} : Set ℝ))] at hv
    simp at hv
    exact hw_ne0 hv.symm
  · rw [hμ_sub]
    refine ⟨{1}ᶜ, (measurableSet_singleton 1).compl, ?_, ?_⟩
    · dsimp only [μ₁]
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)).compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton 1))]
      simp
    · rw [smul_apply, compl_compl, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)),
        Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({1} : Set ℝ))]
      simp

/-- **Sharpness counterexample (necessity of strict convexity)**: on
`(μ, ν) = (barycentricBalayageMeasure (-1) 0 1, uniformMeasure (-3) 3)` with `c₁ x = 0` and
`c₂ (x, y) = 0` (convex in `y`, not strictly convex), the half-randomized exercise measure
`μ₁ = (2 : ℝ≥0∞)⁻¹ • μ` is an American primal optimizer yet satisfies
`¬ μ₁.MutuallySingular (μ - μ₁)`. -/
theorem exists_non_strictly_convex_non_pure_optimizer :
    (let μ : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
    let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-3) 3
    let c₁ : ℝ → ℝ := fun _ ↦ 0
    let c₂ : ℝ × ℝ → ℝ := fun _ ↦ 0
    ∃ π : Measure (ℝ × ℝ), ∃ μ₁ : Measure ℝ,
      IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁ ∧ ¬ μ₁.MutuallySingular (μ - μ₁)) := by
  dsimp only
  set μ : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
  set ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-3) 3
  set c₁ : ℝ → ℝ := fun _ ↦ 0
  set c₂ : ℝ × ℝ → ℝ := fun _ ↦ 0
  have h_irr := isIrreducibleConvexOrder_barycentricBalayage_uniformMeasure
  have hμν := h_irr.convexOrder
  have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
  have hc₁ : Continuous c₁ := continuous_const
  have hc₂ : Continuous c₂ := continuous_const
  have hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, |c₁ x| + |c₂ (x, y)| ≤ v x + w y :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, continuous_const, continuous_const, integrable_const 0,
      integrable_const 0, fun _ _ ↦ by dsimp only [c₁, c₂]; norm_num⟩
  obtain ⟨π, hπ⟩ := nonempty_isMartingaleCouplingMeasure_iff_convexOrder.mpr hμν
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  let half : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hhalf_ne0 : half ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hhalf_add : half + half = 1 := by
    dsimp only [half]; rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
  let μ₁ : Measure ℝ := half • μ
  have hμ₁_le : μ₁ ≤ μ := Measure.le_iff.mpr fun s _ ↦ by
    dsimp only [μ₁]
    rw [smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (by dsimp only [half]; norm_num)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le μ hμ₁_le
  have hμ_sub : μ - μ₁ = half • μ := by
    have hsum : μ₁ + half • μ = μ := by
      dsimp only [μ₁]; rw [← add_smul, hhalf_add, one_smul]
    conv_lhs => rw [← hsum]
    rw [add_comm μ₁, Measure.add_sub_cancel]
  have hpay_all : ∀ {π' : Measure (ℝ × ℝ)} {α : Measure ℝ},
      IsMartingaleCouplingMeasure π' μ ν → α ≤ μ →
      americanPrimalPayoff c₁ c₂ π' μ α = 0 := by
    intro π' α hπ' hα
    have : IsFiniteMeasure π' := hπ'.isFiniteMeasure
    have : IsFiniteMeasure α := isFiniteMeasure_of_le μ hα
    rw [americanPrimalPayoff_apply, integral_fst_sharedKernelPair_zero hπ' hα c₁]
    dsimp only [c₁, c₂]
    simp
  have hopt_μ₁ : IsAmericanPrimalOptimizer c₁ c₂ μ ν π μ₁ :=
    (isAmericanPrimalOptimizer_iff_forall_le hc₁ hc₂ hdom).mpr ⟨hπ, hμ₁_le, fun π' α hπ' hα ↦ by
      rw [hpay_all hπ' hα, hpay_all hπ hμ₁_le]⟩
  refine ⟨π, μ₁, hopt_μ₁, ?_⟩
  rw [mutuallySingular_sub_iff_inf_eq_zero, hμ_sub, inf_idem]
  intro h0
  have hv := congrArg (fun m : Measure ℝ ↦ m univ) h0
  dsimp only [μ₁] at hv
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    FunLike.coe_zero, Pi.zero_apply] at hv
  exact hhalf_ne0 hv

end Papers.arxiv_2310_14473
