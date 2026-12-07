module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Yue Liu, Jiaquan Lu, "Maximum
   Likelihood Estimation for Maximal Distribution under Sublinear Expectation",
   arXiv:2301.05354v1, https://arxiv.org/abs/2301.05354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05354.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Law of Large Numbers and Independence Properties under Sublinear Expectation

This module formalizes Section 2 (Remarks 2.3, 2.6, 2.8, Theorem 2.10, and Remark 2.11) of
Xinpeng Li, Yue Liu, and Jiaquan Lu, *Maximum Likelihood Estimation for Maximal Distribution
under Sublinear Expectation* (`arXiv:2301.05354v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_05354.cdfApprox`,
  `Papers.arxiv_2301_05354.tendsto_integral_cdfApprox_eq_cdf`,
  `Papers.arxiv_2301_05354.exists_same_cdfCapacity_ne_sublinearDist`:
  Remark 2.3 on Lipschitz approximations of cumulative distribution functions in the linear case
  and non-determination of a sublinear distribution by its upper-probability CDF capacity.
* `Papers.arxiv_2301_05354.IsIndependentFinSeq.prod_nonneg_eq`,
  `Papers.arxiv_2301_05354.asymSublinearExp`,
  `Papers.arxiv_2301_05354.exists_asymmetric_independence_and_strictly_weaker_eqid2`:
  Remarks 2.6 and 2.8 on factorization of nonnegative bounded Lipschitz products, asymmetry of
  Peng's independence, and strict weakness of product factorization relative to full independence.
* `Papers.arxiv_2301_05354.intervalDist`,
  `Papers.arxiv_2301_05354.law_of_large_numbers`:
  Theorem 2.10, Peng's weak law of large numbers for uniformly integrable i.i.d. sequences under
  sublinear expectation.
* `Papers.arxiv_2301_05354.lln_convergence_rate_of_bdd`:
  Remark 2.11, the $O(1/n)$ mean-square convergence rate for bounded i.i.d. sequences.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2301_05354

/-! ### 0. Private helper combinators for Lipschitz and bounded Lipschitz functions -/

section PrivateLipHelpers

private theorem mk_lip {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K φ) : IsLipFun φ :=
  isLipFun_iff.mpr ⟨K, hK⟩

private theorem mk_bddLip {E : Type*} [PseudoMetricSpace E] {φ : E → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K φ) (M : ℝ) (hM : ∀ x, |φ x| ≤ M) : IsBoundedLipFun φ :=
  isBoundedLipFun_iff.mpr ⟨mk_lip hK, M, hM⟩

private theorem lip_fst {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] :
    LipschitzWith 1 (Prod.fst : α × β → α) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    rw [Prod.dist_eq, NNReal.coe_one, one_mul]; exact le_max_left _ _

private theorem lip_snd {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] :
    LipschitzWith 1 (Prod.snd : α × β → β) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by
    rw [Prod.dist_eq, NNReal.coe_one, one_mul]; exact le_max_right _ _

private theorem bddLip_comp {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {φ : F → ℝ} (hφ : IsBoundedLipFun φ) {g : E → F} {K : ℝ≥0} (hg : LipschitzWith K g) :
    IsBoundedLipFun (fun x ↦ φ (g x)) := by
  obtain ⟨hL, M, hM⟩ := isBoundedLipFun_iff.mp hφ
  exact isBoundedLipFun_iff.mpr ⟨hL.comp hg, M, fun x ↦ hM (g x)⟩

private theorem isBoundedLipFun_clamp {a b : ℝ} (hab : a ≤ b) :
    IsBoundedLipFun (fun t : ℝ ↦ Max.max a (Min.min b t)) :=
  mk_bddLip (lipschitzWith_clamp a b) (Max.max |a| |b|) fun t ↦ by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans (le_max_left _ _)),
      max_le (hab.trans ((le_abs_self b).trans (le_max_right _ _)))
        ((min_le_left _ _).trans ((le_abs_self b).trans (le_max_right _ _)))⟩

private theorem mem_lip_one (E : Type*) [PseudoMetricSpace E] :
    (1 : E → ℝ) ∈ lipSubmodule E :=
  mem_lipSubmodule_iff.mpr (isLipFun_const 1)

private theorem isLipFun_comp_lip {E : Type*} [PseudoMetricSpace E]
    {φ : ℝ → ℝ} (hφ : IsLipFun φ) {g : E → ℝ} (hg : IsLipFun g) :
    IsLipFun (fun x ↦ φ (g x)) := by
  obtain ⟨Kg, hKg⟩ := isLipFun_iff.mp hg
  exact hφ.comp hKg

private theorem sum_range_avg_mem {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗) (n : ℕ) :
    (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ∈ 𝓗 := by
  have heq : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) =
      ((n : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ Finset.range n, X i ω) := by
    ext ω; simp [div_eq_inv_mul]
  rw [heq]; exact 𝓗.smul_mem _ (IsLipClosed.sum_mem _ fun i _ ↦ hX i)

private theorem amgm_sq {t ε : ℝ} (hε : 0 < ε) :
    t ≤ (1 / (4 * ε)) * t ^ 2 + ε := by
  have hsq : 0 ≤ (t - 2 * ε) ^ 2 := sq_nonneg _
  rw [one_div_mul_eq_div, ← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < 4 * ε)]
  nlinarith

end PrivateLipHelpers

/-! ### 1. Remark 2.3: CDF Approximation and Non-Determination by Capacity -/

section Remark2_3

/-- Bounded Lipschitz approximation `φ_n(y) = 1 / (1 + n * (y - x)^+)` to the indicator of
`(-∞, x]`. -/
noncomputable def cdfApprox (x : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  1 / (1 + (n : ℝ) * Max.max (y - x) 0)

/-- Definitional unfolding of `cdfApprox`. -/
theorem cdfApprox_def (x : ℝ) (n : ℕ) :
    cdfApprox x n = fun y ↦ 1 / (1 + (n : ℝ) * Max.max (y - x) 0) := by rfl

/-- Evaluation of `cdfApprox`. -/
@[simp] theorem cdfApprox_apply (x : ℝ) (n : ℕ) (y : ℝ) :
    cdfApprox x n y = 1 / (1 + (n : ℝ) * Max.max (y - x) 0) := by rfl

private theorem cdfApprox_denom_ge_one (x : ℝ) (n : ℕ) (y : ℝ) :
    1 ≤ 1 + (n : ℝ) * Max.max (y - x) 0 := by
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (le_max_right (y - x) 0)]

/-- `cdfApprox` is everywhere nonnegative. -/
theorem cdfApprox_nonneg (x : ℝ) (n : ℕ) (y : ℝ) : 0 ≤ cdfApprox x n y := by
  rw [cdfApprox_apply]
  exact div_nonneg zero_le_one (zero_le_one.trans (cdfApprox_denom_ge_one x n y))

/-- `cdfApprox` is everywhere bounded above by `1`. -/
theorem cdfApprox_le_one (x : ℝ) (n : ℕ) (y : ℝ) : cdfApprox x n y ≤ 1 := by
  rw [cdfApprox_apply]
  exact div_le_one_of_le₀ (cdfApprox_denom_ge_one x n y)
    (zero_le_one.trans (cdfApprox_denom_ge_one x n y))

/-- For every `x : ℝ` and `n : ℕ`, `cdfApprox x n` is bounded and globally `n`-Lipschitz. -/
theorem cdfApprox_isBoundedLipFun (x : ℝ) (n : ℕ) : IsBoundedLipFun (cdfApprox x n) := by
  refine mk_bddLip (K := (n : ℝ≥0)) (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_) 1 fun y ↦ ?_
  · rw [Real.dist_eq, Real.dist_eq, cdfApprox_apply, cdfApprox_apply]
    set u₁ : ℝ := 1 + (n : ℝ) * Max.max (y₁ - x) 0
    set u₂ : ℝ := 1 + (n : ℝ) * Max.max (y₂ - x) 0
    have hu₁ : 1 ≤ u₁ := cdfApprox_denom_ge_one x n y₁
    have hu₂ : 1 ≤ u₂ := cdfApprox_denom_ge_one x n y₂
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le zero_lt_one hu₁
    have hu₂_pos : 0 < u₂ := lt_of_lt_of_le zero_lt_one hu₂
    have hdiff : 1 / u₁ - 1 / u₂ = (u₂ - u₁) / (u₁ * u₂) := by
      field_simp [hu₁_pos.ne', hu₂_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hu₁_pos hu₂_pos)]
    have hmax_lip : LipschitzWith 1 (fun y : ℝ ↦ Max.max (y - x) 0) := by
      have h1 : LipschitzWith 1 (fun y : ℝ ↦ y - x) :=
        LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
      simpa using h1.max (LipschitzWith.const 0)
    have hmax_le : |Max.max (y₂ - x) 0 - Max.max (y₁ - x) 0| ≤ |y₁ - y₂| := by
      simpa [Real.dist_eq, abs_sub_comm] using hmax_lip.dist_le_mul y₂ y₁
    have hu_diff : |u₂ - u₁| = (n : ℝ) * |Max.max (y₂ - x) 0 - Max.max (y₁ - x) 0| := by
      have heq : u₂ - u₁ = (n : ℝ) * (Max.max (y₂ - x) 0 - Max.max (y₁ - x) 0) := by
        dsimp only [u₁, u₂]; ring
      rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc |u₂ - u₁| / (u₁ * u₂) ≤ |u₂ - u₁| := div_le_self (abs_nonneg _) (by nlinarith)
      _ = (n : ℝ) * |Max.max (y₂ - x) 0 - Max.max (y₁ - x) 0| := hu_diff
      _ ≤ (n : ℝ) * |y₁ - y₂| := mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg n)
      _ = ((n : ℝ≥0) : ℝ) * |y₁ - y₂| := by simp
  · rw [abs_of_nonneg (cdfApprox_nonneg x n y)]
    exact cdfApprox_le_one x n y

/-- `cdfApprox x n y` is antitone (nonincreasing) in `n`. -/
theorem cdfApprox_antitone (x y : ℝ) : Antitone (fun n : ℕ ↦ cdfApprox x n y) := by
  intro m n hmn
  simp only [cdfApprox_apply]
  exact one_div_le_one_div_of_le
    (lt_of_lt_of_le zero_lt_one (cdfApprox_denom_ge_one x m y)) (by gcongr)

/-- Pointwise convergence `cdfApprox x n y → 1_{(-∞, x]}(y)` as `n → ∞`. -/
theorem tendsto_cdfApprox_indicator (x y : ℝ) :
    Tendsto (fun n : ℕ ↦ cdfApprox x n y) atTop (𝓝 ((Set.Iic x).indicator (1 : ℝ → ℝ) y)) := by
  by_cases hy : y ≤ x
  · rw [Set.indicator_of_mem (show y ∈ Set.Iic x from hy), Pi.one_apply]
    have hconst : (fun n : ℕ ↦ cdfApprox x n y) = fun _ ↦ (1 : ℝ) := by
      ext n; rw [cdfApprox_apply, max_eq_right (sub_nonpos.mpr hy)]; norm_num
    rw [hconst]; exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem (show y ∉ Set.Iic x from hy)]
    have hpos : 0 < y - x := sub_pos.mpr (lt_of_not_ge hy)
    have heq : (fun n : ℕ ↦ cdfApprox x n y) = fun n : ℕ ↦ (1 + (n : ℝ) * (y - x))⁻¹ := by
      ext n; rw [cdfApprox_apply, max_eq_left hpos.le, one_div]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
      (Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop))

/-- On a classical probability space `(Ω, P)`, the expectations `∫ cdfApprox x n (X ω) ∂P`
converge to the cumulative distribution function `P.real {ω | X ω ≤ x}` as `n → ∞`. -/
theorem tendsto_integral_cdfApprox_eq_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, cdfApprox x n (X ω) ∂P) atTop (𝓝 (P.real {ω | X ω ≤ x})) := by
  have hind_eq : (fun ω ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X ω)) =
      ({ω | X ω ≤ x}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : X ω ≤ x <;> simp [Set.indicator, h]
  have hint_eq : ∫ ω, (Set.Iic x).indicator (1 : ℝ → ℝ) (X ω) ∂P = P.real {ω | X ω ≤ x} := by
    rw [hind_eq, integral_indicator_const (1 : ℝ) (measurableSet_le hX measurable_const)]; simp
  rw [← hint_eq]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((cdfApprox_isBoundedLipFun x n).isLipFun.measurable.comp hX).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdfApprox_nonneg x n (X ω))]
      exact cdfApprox_le_one x n (X ω))
    (Filter.Eventually.of_forall fun ω ↦ tendsto_cdfApprox_indicator x (X ω))

private theorem measureReal_dirac_Iic (c x : ℝ) :
    (Measure.dirac c).real {ω : ℝ | ω ≤ x} = if c ≤ x then 1 else 0 := by
  change ((Measure.dirac c) (Set.Iic x)).toReal = _
  rw [Measure.dirac_apply' c measurableSet_Iic]
  by_cases h : c ≤ x <;> simp [h]

private theorem upperProb_pair_dirac_zero (a : ℝ) (ha : 0 ≤ a) (x : ℝ) :
    upperProb ({Measure.dirac (0 : ℝ), Measure.dirac a} : Set (Measure ℝ)) {ω : ℝ | ω ≤ x} =
      if 0 ≤ x then 1 else 0 := by
  rw [upperProb_apply]
  have himg : (fun P : Measure ℝ ↦ P.real {ω : ℝ | ω ≤ x}) ''
      ({Measure.dirac (0 : ℝ), Measure.dirac a} : Set (Measure ℝ)) =
      {(Measure.dirac (0 : ℝ)).real {ω : ℝ | ω ≤ x},
        (Measure.dirac a).real {ω : ℝ | ω ≤ x}} := by ext r; simp [or_comm]
  rw [himg, csSup_pair, measureReal_dirac_Iic 0 x, measureReal_dirac_Iic a x]
  by_cases h0 : 0 ≤ x
  · by_cases ha' : a ≤ x <;> simp [h0, ha']
  · have ha' : ¬ a ≤ x := fun h ↦ h0 (ha.trans h)
    simp [h0, ha']

private theorem upperExpectation_pair_dirac_id (a : ℝ) (ha : 0 ≤ a) :
    upperExpectation ({Measure.dirac (0 : ℝ), Measure.dirac a} : Set (Measure ℝ))
      (id : ℝ → ℝ) = a := by
  rw [upperExpectation_apply]
  have himg : (fun P : Measure ℝ ↦ ∫ ω, (id : ℝ → ℝ) ω ∂P) ''
      ({Measure.dirac (0 : ℝ), Measure.dirac a} : Set (Measure ℝ)) =
      {∫ ω, (id : ℝ → ℝ) ω ∂Measure.dirac (0 : ℝ),
        ∫ ω, (id : ℝ → ℝ) ω ∂Measure.dirac a} := by ext r; simp [or_comm]
  rw [himg, csSup_pair, integral_dirac, integral_dirac]
  exact max_eq_right ha

/-- Two nonempty credal sets of probability measures can assign the exact same upper-probability
CDF capacity `V(X ≤ x)` for every `x : ℝ` while inducing different upper expectations `E[X]`. -/
theorem exists_same_cdfCapacity_ne_sublinearDist :
    ∃ (𝓟₁ 𝓟₂ : Set (Measure ℝ)),
      𝓟₁.Nonempty ∧ 𝓟₂.Nonempty ∧
      (∀ P ∈ 𝓟₁, IsProbabilityMeasure P) ∧ (∀ P ∈ 𝓟₂, IsProbabilityMeasure P) ∧
      (∀ P ∈ 𝓟₁, Integrable (id : ℝ → ℝ) P) ∧ (∀ P ∈ 𝓟₂, Integrable (id : ℝ → ℝ) P) ∧
      BddAbove ((fun P : Measure ℝ ↦ ∫ ω, (id : ℝ → ℝ) ω ∂P) '' 𝓟₁) ∧
      BddAbove ((fun P : Measure ℝ ↦ ∫ ω, (id : ℝ → ℝ) ω ∂P) '' 𝓟₂) ∧
      (∀ x : ℝ, upperProb 𝓟₁ {ω : ℝ | ω ≤ x} = upperProb 𝓟₂ {ω : ℝ | ω ≤ x}) ∧
      upperExpectation 𝓟₁ (id : ℝ → ℝ) ≠ upperExpectation 𝓟₂ (id : ℝ → ℝ) := by
  refine ⟨{Measure.dirac (0 : ℝ), Measure.dirac 1},
    {Measure.dirac (0 : ℝ), Measure.dirac 2},
    ⟨Measure.dirac 0, Or.inl rfl⟩, ⟨Measure.dirac 0, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro P (rfl | rfl) <;> infer_instance
  · rintro P (rfl | rfl) <;> infer_instance
  · rintro P (rfl | rfl) <;> exact integrable_dirac (by norm_num)
  · rintro P (rfl | rfl) <;> exact integrable_dirac (by norm_num)
  · refine ⟨1, ?_⟩
    rintro _ ⟨P, (rfl | rfl), rfl⟩ <;> simp
  · refine ⟨2, ?_⟩
    rintro _ ⟨P, (rfl | rfl), rfl⟩ <;> simp
  · intro x
    rw [upperProb_pair_dirac_zero 1 zero_le_one x, upperProb_pair_dirac_zero 2 (by norm_num) x]
  · rw [upperExpectation_pair_dirac_id 1 zero_le_one,
      upperExpectation_pair_dirac_id 2 (by norm_num)]; norm_num

end Remark2_3

/-! ### 2. Remarks 2.6 and 2.8: Factorization and Asymmetry of Independence -/

section Remarks2_6_And_2_8

/-- For an independent finite sequence `X : Fin n → Ω → ℝ` and nonnegative bounded Lipschitz
functions `φ_i`, the sublinear expectation of the product factors as the product of sublinear
expectations. -/
theorem IsIndependentFinSeq.prod_nonneg_eq {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hind : IsIndependentFinSeq E X)
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsBoundedLipFun (φ i)) (hφ0 : ∀ i t, 0 ≤ φ i t) :
    E (fun ω ↦ ∏ i : Fin n, φ i (X i ω)) = ∏ i : Fin n, E (fun ω ↦ φ i (X i ω)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hE.map_const 1
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      let X' : Fin (k + 1) → Ω → ℝ := fun i ↦ X i.castSucc
      let φ' : Fin (k + 1) → ℝ → ℝ := fun i ↦ φ i.castSucc
      have hind' : IsIndependentFinSeq E X' := isIndependentFinSeq_iff.mpr fun j hj hj1 ↦
        isIndependentFinSeq_iff.mp hind j (hj.trans (Nat.lt_succ_self _)) hj1
      have hind_last : IsIndependentVec E X' (fun _ : Fin 1 ↦ X (Fin.last (k + 1))) :=
        isIndependentFinSeq_iff.mp hind (k + 1) (Nat.lt_succ_self _) (Nat.succ_pos k)
      let ψ : (Fin (k + 1) → ℝ) × (Fin 1 → ℝ) → ℝ :=
        fun p ↦ (∏ i : Fin (k + 1), φ' i (p.1 i)) * φ (Fin.last (k + 1)) (p.2 0)
      have hψ_left : IsBoundedLipFun (fun p : (Fin (k + 1) → ℝ) × (Fin 1 → ℝ) ↦
          ∏ i : Fin (k + 1), φ' i (p.1 i)) :=
        isBoundedLipFun_prod Finset.univ fun i _ ↦
          bddLip_comp (hφ i.castSucc) ((LipschitzWith.eval i).comp lip_fst)
      have hψ_right : IsBoundedLipFun (fun p : (Fin (k + 1) → ℝ) × (Fin 1 → ℝ) ↦
          φ (Fin.last (k + 1)) (p.2 0)) :=
        bddLip_comp (hφ (Fin.last (k + 1))) ((LipschitzWith.eval 0).comp lip_snd)
      have hprod_eq : (fun ω ↦ ∏ i : Fin (k + 2), φ i (X i ω)) =
          fun ω ↦ ψ (fun i ↦ X' i ω, fun _ ↦ X (Fin.last (k + 1)) ω) := by
        ext ω; exact Fin.prod_univ_castSucc (fun i ↦ φ i (X i ω))
      rw [hprod_eq, isIndependentVec_iff.mp hind_last ψ (hψ_left.mul hψ_right).isLipFun]
      have hlast_mem : (fun ω' ↦ φ (Fin.last (k + 1)) (X (Fin.last (k + 1)) ω')) ∈ 𝓗 :=
        hE.isLipClosed.comp_one (hX (Fin.last (k + 1))) (hφ (Fin.last (k + 1))).isLipFun
      have hinner : (fun ω ↦ E (fun ω' ↦ ψ (fun i ↦ X' i ω, fun _ ↦ X (Fin.last (k + 1)) ω'))) =
          fun ω ↦ E (fun ω' ↦ φ (Fin.last (k + 1)) (X (Fin.last (k + 1)) ω')) *
            ∏ i : Fin (k + 1), φ' i (X' i ω) := by
        ext ω
        have hc : 0 ≤ ∏ i : Fin (k + 1), φ' i (X' i ω) :=
          Finset.prod_nonneg fun i _ ↦ hφ0 i.castSucc (X' i ω)
        dsimp only [ψ]
        rw [hE.map_smul_of_nonneg hc hlast_mem, mul_comm]
      rw [hinner]
      have hd : 0 ≤ E (fun ω' ↦ φ (Fin.last (k + 1)) (X (Fin.last (k + 1)) ω')) :=
        hE.nonneg_of_nonneg hlast_mem fun ω' ↦ hφ0 (Fin.last (k + 1)) (X (Fin.last (k + 1)) ω')
      have hprod_mem : (fun ω ↦ ∏ i : Fin (k + 1), φ' i (X' i ω)) ∈ 𝓗 :=
        hE.isLipClosed.prod_comp_mem_of_bdd (fun i ↦ hX i.castSucc) (fun i ↦ hφ i.castSucc)
      rw [hE.map_smul_of_nonneg hd hprod_mem,
        ih (fun i ↦ hX i.castSucc) hind' (fun i ↦ hφ i.castSucc) (fun i t ↦ hφ0 i.castSucc t),
        mul_comm]
      exact (Fin.prod_univ_castSucc (fun i ↦ E (fun ω ↦ φ i (X i ω)))).symm

/-- Sublinear expectation on `ℝ × ℝ` where `X = Prod.fst` is symmetric Bernoulli on `{-1, 1}`
and `Y = Prod.snd` is maximally distributed on `[-1, 1]` independently of `X` (Peng's Example
1.3.15). -/
noncomputable def asymSublinearExp (f : (ℝ × ℝ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * sSup ((fun y : ℝ ↦ f (1, y)) '' Set.Icc (-1) 1) +
    (1 / 2 : ℝ) * sSup ((fun y : ℝ ↦ f (-1, y)) '' Set.Icc (-1) 1)

/-- Definitional unfolding of `asymSublinearExp`. -/
theorem asymSublinearExp_def :
    asymSublinearExp = fun f ↦
      (1 / 2 : ℝ) * sSup ((fun y : ℝ ↦ f (1, y)) '' Set.Icc (-1) 1) +
        (1 / 2 : ℝ) * sSup ((fun y : ℝ ↦ f (-1, y)) '' Set.Icc (-1) 1) := by rfl

/-- Evaluation of `asymSublinearExp`. -/
@[simp] theorem asymSublinearExp_apply (f : (ℝ × ℝ) → ℝ) :
    asymSublinearExp f =
      (1 / 2 : ℝ) * sSup ((fun y : ℝ ↦ f (1, y)) '' Set.Icc (-1) 1) +
        (1 / 2 : ℝ) * sSup ((fun y : ℝ ↦ f (-1, y)) '' Set.Icc (-1) 1) := by rfl

private theorem bddAbove_slice_Icc {f : (ℝ × ℝ) → ℝ} (hf : IsLipFun f) (a : ℝ) :
    BddAbove ((fun y : ℝ ↦ f (a, y)) '' Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image (hf.continuous.comp (continuous_const.prodMk continuous_id))).bddAbove

private theorem sSup_image_const_Icc (c : ℝ) :
    sSup ((fun _ : ℝ ↦ c) '' Set.Icc (-1 : ℝ) 1) = c := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  rw [Set.Nonempty.image_const hne c, csSup_singleton]

/-- `(ℝ × ℝ, C_Lip(ℝ × ℝ), asymSublinearExp)` is a sublinear expectation space. -/
theorem sublinearExpSpace_asymSublinearExp :
    SublinearExpSpace (lipSubmodule (ℝ × ℝ)) asymSublinearExp := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  refine SublinearExpSpace.mk (isLipClosed_lipSubmodule (ℝ × ℝ)) ?_ ?_ ?_ ?_
  · intro f g hf hg hle
    rw [mem_lipSubmodule_iff] at hf hg
    simp only [asymSublinearExp_apply]
    have hstep : ∀ a : ℝ, sSup ((fun y : ℝ ↦ f (a, y)) '' Set.Icc (-1) 1) ≤
        sSup ((fun y : ℝ ↦ g (a, y)) '' Set.Icc (-1) 1) := fun a ↦
      csSup_le (hne.image _) fun r ⟨y, hy, hr⟩ ↦
        hr ▸ (hle (a, y)).trans (le_csSup (bddAbove_slice_Icc hg a) ⟨y, hy, rfl⟩)
    linarith [hstep 1, hstep (-1)]
  · intro c
    simp only [asymSublinearExp_apply, sSup_image_const_Icc]; ring
  · intro f g hf hg
    rw [mem_lipSubmodule_iff] at hf hg
    simp only [asymSublinearExp_apply, Pi.add_apply]
    have hstep : ∀ a : ℝ, sSup ((fun y : ℝ ↦ f (a, y) + g (a, y)) '' Set.Icc (-1) 1) ≤
        sSup ((fun y : ℝ ↦ f (a, y)) '' Set.Icc (-1) 1) +
          sSup ((fun y : ℝ ↦ g (a, y)) '' Set.Icc (-1) 1) := fun a ↦
      csSup_le (hne.image _) fun r ⟨y, hy, hr⟩ ↦ hr ▸
        add_le_add (le_csSup (bddAbove_slice_Icc hf a) ⟨y, hy, rfl⟩)
          (le_csSup (bddAbove_slice_Icc hg a) ⟨y, hy, rfl⟩)
    linarith [hstep 1, hstep (-1)]
  · intro c f hc hf
    rw [mem_lipSubmodule_iff] at hf
    simp only [asymSublinearExp_apply, Pi.smul_apply, smul_eq_mul]
    have hscale : ∀ a : ℝ, sSup ((fun y : ℝ ↦ c * f (a, y)) '' Set.Icc (-1) 1) =
        c * sSup ((fun y : ℝ ↦ f (a, y)) '' Set.Icc (-1) 1) := fun a ↦ by
      by_cases hc0 : c = 0
      · subst hc0; simp only [zero_mul, sSup_image_const_Icc]
      · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        refine le_antisymm ?_ ?_
        · exact csSup_le (hne.image _) fun r ⟨y, hy, hr⟩ ↦ hr ▸
            mul_le_mul_of_nonneg_left (le_csSup (bddAbove_slice_Icc hf a) ⟨y, hy, rfl⟩) hc
        · rw [← le_div_iff₀' hcp]
          refine csSup_le (hne.image _) fun r ⟨y, hy, hr⟩ ↦ ?_
          rw [le_div_iff₀' hcp, ← hr]
          exact le_csSup (bddAbove_slice_Icc (hf.smul c) a) ⟨y, hy, rfl⟩
    rw [hscale 1, hscale (-1)]; ring

/-- Under `asymSublinearExp`, `Y = Prod.snd` is independent of `X = Prod.fst`. -/
theorem isIndependent1D_asymSublinearExp_fst_snd :
    IsIndependent1D asymSublinearExp Prod.fst Prod.snd :=
  isIndependent1D_iff.mpr fun φ _ ↦ by
    have hinner : ∀ x : ℝ, asymSublinearExp (fun ω' : ℝ × ℝ ↦ φ (x, ω'.2)) =
        sSup ((fun y : ℝ ↦ φ (x, y)) '' Set.Icc (-1) 1) := fun x ↦ by
      simp only [asymSublinearExp_apply]; ring
    simp only [hinner, asymSublinearExp_apply, sSup_image_const_Icc]

/-- Under `asymSublinearExp`, `X = Prod.fst` is not independent of `Y = Prod.snd`. -/
theorem not_isIndependent1D_asymSublinearExp_snd_fst :
    ¬ IsIndependent1D asymSublinearExp Prod.snd Prod.fst := by
  intro hind
  let clamp : ℝ → ℝ := fun t ↦ Max.max (-1) (Min.min 1 t)
  have hclamp : IsBoundedLipFun clamp := isBoundedLipFun_clamp (by norm_num)
  let φ : ℝ × ℝ → ℝ := fun p ↦ clamp p.1 * clamp p.2
  have hφ : IsLipFun φ :=
    ((bddLip_comp hclamp lip_fst).mul (bddLip_comp hclamp lip_snd)).isLipFun
  have hEq := isIndependent1D_iff.mp hind φ hφ
  have hclamp_id : ∀ y ∈ Set.Icc (-1 : ℝ) 1, clamp y = y := fun y hy ↦ by
    dsimp only [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have h1 : clamp 1 = 1 := hclamp_id 1 ⟨by norm_num, le_rfl⟩
  have hm1 : clamp (-1) = -1 := hclamp_id (-1) ⟨le_rfl, by norm_num⟩
  have hLHS : asymSublinearExp (fun ω ↦ φ (ω.2, ω.1)) = 1 := by
    simp only [asymSublinearExp_apply, φ, h1, hm1, mul_one, mul_neg_one]
    have himg1 : (fun y : ℝ ↦ clamp y) '' Set.Icc (-1) 1 = Set.Icc (-1) 1 := by
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨y, hy, h⟩ ↦ by rw [← h, hclamp_id y hy]; exact hy,
        fun hz ↦ ⟨z, hz, hclamp_id z hz⟩⟩
    have himg2 : (fun y : ℝ ↦ -clamp y) '' Set.Icc (-1) 1 = Set.Icc (-1) 1 := by
      ext z; simp only [Set.mem_image, Set.mem_Icc]
      exact ⟨fun ⟨y, hy, h⟩ ↦ by rw [← h, hclamp_id y hy]; constructor <;> linarith,
        fun hz ↦ ⟨-z, ⟨by linarith, by linarith⟩, by
          rw [hclamp_id (-z) ⟨by linarith, by linarith⟩, neg_neg]⟩⟩
    rw [himg1, himg2, csSup_Icc (by norm_num)]; norm_num
  have hRHS : asymSublinearExp (fun ω ↦ asymSublinearExp (fun ω' ↦ φ (ω.2, ω'.1))) = 0 := by
    have hinner : ∀ y : ℝ, asymSublinearExp (fun ω' : ℝ × ℝ ↦ φ (y, ω'.1)) = 0 := fun y ↦ by
      simp only [asymSublinearExp_apply, φ, h1, hm1, mul_one, mul_neg_one, sSup_image_const_Icc]
      ring
    simp only [hinner, asymSublinearExp_apply, sSup_image_const_Icc]; norm_num
  linarith

/-- Despite `¬ IsIndependent1D asymSublinearExp Prod.snd Prod.fst`, the pair `(Prod.snd, Prod.fst)`
still satisfies nonnegative bounded-Lipschitz product factorization. -/
theorem asymSublinearExp_prod_nonneg_snd_fst {φ ψ : ℝ → ℝ}
    (hφ : IsBoundedLipFun φ) (hψ : IsBoundedLipFun ψ)
    (hφ0 : ∀ t, 0 ≤ φ t) (hψ0 : ∀ t, 0 ≤ ψ t) :
    asymSublinearExp (fun ω ↦ φ ω.2 * ψ ω.1) =
      asymSublinearExp (fun ω ↦ φ ω.2) * asymSublinearExp (fun ω ↦ ψ ω.1) := by
  have hE := sublinearExpSpace_asymSublinearExp
  have hX : ∀ i : Fin 2, (![Prod.fst, Prod.snd] i : (ℝ × ℝ) → ℝ) ∈ lipSubmodule (ℝ × ℝ) := by
    intro i; fin_cases i
    · exact mem_lipSubmodule_iff.mpr (mk_lip lip_fst)
    · exact mem_lipSubmodule_iff.mpr (mk_lip lip_snd)
  have hind : IsIndependentFinSeq asymSublinearExp ![Prod.fst, Prod.snd] :=
    isIndependentFinSeq_iff.mpr fun k hk hk1 ↦ by
      have hk_eq : k = 1 := by omega
      subst hk_eq
      refine isIndependentVec_iff.mpr fun Φ hΦ ↦ ?_
      have hmap : LipschitzWith 1
          (fun p : ℝ × ℝ ↦ ((fun _ : Fin 1 ↦ p.1), (fun _ : Fin 1 ↦ p.2))) := by
        refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
        rw [Prod.dist_eq, NNReal.coe_one, one_mul, max_le_iff]
        exact ⟨(dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_max_left _ _,
          (dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_max_right _ _⟩
      have h1 := isIndependent1D_iff.mp isIndependent1D_asymSublinearExp_fst_snd
        (fun p ↦ Φ (fun _ ↦ p.1, fun _ ↦ p.2)) (hΦ.comp hmap)
      have hvec0 : ∀ ω : ℝ × ℝ,
          (fun i : Fin 1 ↦ ![Prod.fst, Prod.snd] ⟨i.1, i.2.trans hk⟩ ω) = fun _ ↦ ω.1 := by
        intro ω; ext i; fin_cases i; rfl
      have hvec1 : ∀ ω : ℝ × ℝ, (fun _ : Fin 1 ↦ ![Prod.fst, Prod.snd] ⟨1, hk⟩ ω) = fun _ ↦ ω.2 :=
        fun _ ↦ rfl
      simpa only [hvec0, hvec1] using h1
  have hfac := hind.prod_nonneg_eq hE hX (φ := ![ψ, φ])
    (fun i ↦ by fin_cases i <;> assumption) (fun i t ↦ by fin_cases i <;> simp [hφ0, hψ0])
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hfac
  have hcomm : (fun ω : ℝ × ℝ ↦ φ ω.2 * ψ ω.1) = fun ω ↦ ψ ω.1 * φ ω.2 := by
    ext ω; exact mul_comm _ _
  rw [hcomm, hfac, mul_comm]

/-- Peng's independence is not symmetric in general, and nonnegative product factorization is
strictly weaker than Peng's independence. -/
theorem exists_asymmetric_independence_and_strictly_weaker_eqid2 :
    ∃ (Ω : Type) (𝓗 : Submodule ℝ (Ω → ℝ)) (E : (Ω → ℝ) → ℝ) (X Y : Ω → ℝ),
      SublinearExpSpace 𝓗 E ∧ X ∈ 𝓗 ∧ Y ∈ 𝓗 ∧
      IsIndependent1D E X Y ∧ ¬ IsIndependent1D E Y X ∧
      (∀ φ ψ : ℝ → ℝ, IsBoundedLipFun φ → IsBoundedLipFun ψ →
        (∀ t, 0 ≤ φ t) → (∀ t, 0 ≤ ψ t) →
        E (fun ω ↦ φ (Y ω) * ψ (X ω)) = E (fun ω ↦ φ (Y ω)) * E (fun ω ↦ ψ (X ω))) :=
  ⟨ℝ × ℝ, lipSubmodule (ℝ × ℝ), asymSublinearExp, Prod.fst, Prod.snd,
    sublinearExpSpace_asymSublinearExp,
    mem_lipSubmodule_iff.mpr (mk_lip lip_fst),
    mem_lipSubmodule_iff.mpr (mk_lip lip_snd),
    isIndependent1D_asymSublinearExp_fst_snd, not_isIndependent1D_asymSublinearExp_snd_fst,
    fun _ _ hφ hψ hφ0 hψ0 ↦ asymSublinearExp_prod_nonneg_snd_fst hφ hψ hφ0 hψ0⟩

end Remarks2_6_And_2_8

/-! ### 3. Interval Distance and Remark 2.11: Sharp Quadratic Convergence Rate -/

section IntervalDistAndRate

/-- Distance `d_{[a, b]}(x) = max(x - b, max(a - x, 0))` from `x` to `[a, b]`. -/
def intervalDist (a b x : ℝ) : ℝ :=
  Max.max (x - b) (Max.max (a - x) 0)

/-- Definitional unfolding of `intervalDist`. -/
theorem intervalDist_def (a b : ℝ) :
    intervalDist a b = fun x ↦ Max.max (x - b) (Max.max (a - x) 0) := by rfl

/-- Evaluation of `intervalDist`. -/
@[simp] theorem intervalDist_apply (a b x : ℝ) :
    intervalDist a b x = Max.max (x - b) (Max.max (a - x) 0) := by rfl

/-- `intervalDist a b x` is always nonnegative. -/
theorem intervalDist_nonneg (a b x : ℝ) : 0 ≤ intervalDist a b x :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- `intervalDist a b x = 0` iff `x ∈ [a, b]`. -/
theorem intervalDist_eq_zero_iff (a b x : ℝ) :
    intervalDist a b x = 0 ↔ x ∈ Set.Icc a b := by
  rw [intervalDist_apply, Set.mem_Icc]
  constructor
  · intro h
    have h1 : x - b ≤ 0 := (le_max_left _ _).trans h.le
    have h2 : a - x ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans h.le
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩
    exact le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
      (intervalDist_nonneg a b x)

private theorem abs_sub_clamp_eq_intervalDist {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    |x - Max.max a (Min.min b x)| = intervalDist a b x := by
  rw [intervalDist_apply]
  by_cases h1 : x < a
  · rw [min_eq_right (h1.le.trans hab), max_eq_left h1.le, abs_of_neg (sub_neg.mpr h1),
      max_eq_right (le_trans (by linarith) (le_max_left (a - x) 0)),
      max_eq_left (by linarith : 0 ≤ a - x)]; ring
  · push Not at h1
    by_cases h2 : x ≤ b
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
      exact (le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
        (intervalDist_nonneg a b x)).symm
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right hab, abs_of_pos (sub_pos.mpr h2),
        max_eq_left (max_le (by linarith) (by linarith))]

private theorem intervalDist_le_abs_sub {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    intervalDist a b x ≤ |x - y| := by
  rw [intervalDist_apply]
  exact max_le ((show x - b ≤ x - y by linarith [hy.2]).trans (le_abs_self _))
    (max_le ((show a - x ≤ -(x - y) by linarith [hy.1]).trans (neg_le_abs _)) (abs_nonneg _))

/-- For `a ≤ b`, `intervalDist a b x` equals `inf_{y ∈ [a, b]} |x - y|`. -/
theorem intervalDist_eq_sInf {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    intervalDist a b x = sInf ((fun y : ℝ ↦ |x - y|) '' Set.Icc a b) := by
  let u : ℝ := Max.max a (Min.min b x)
  have hu : u ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨|x - u|, u, hu, rfl⟩ fun r ⟨y, hy, hr⟩ ↦ hr ▸ intervalDist_le_abs_sub hy
  · rw [← abs_sub_clamp_eq_intervalDist hab x]
    exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _⟩ ⟨u, hu, rfl⟩

/-- `intervalDist a b` is globally Lipschitz. -/
theorem intervalDist_isLipFun (a b : ℝ) : IsLipFun (intervalDist a b) := by
  rw [intervalDist_def]
  exact (isLipFun_id.sub (isLipFun_const b)).max
    (((isLipFun_const a).sub isLipFun_id).max (isLipFun_const 0))

/-- Positive scaling homogeneity of `intervalDist`. -/
theorem intervalDist_scale {a b x c : ℝ} (hc : 0 ≤ c) :
    intervalDist (c * a) (c * b) (c * x) = c * intervalDist a b x := by
  simp only [intervalDist_apply]
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_sub, mul_sub, mul_zero]

private theorem le_sSup_Icc_add_mul_intervalDist {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ) (x : ℝ) :
    φ x ≤ sSup (φ '' Set.Icc a b) + (K : ℝ) * intervalDist a b x := by
  let u : ℝ := Max.max a (Min.min b x)
  have hu : u ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hlip : |φ x - φ u| ≤ (K : ℝ) * |x - u| := by
    simpa [Real.dist_eq] using hK.dist_le_mul x u
  have hsup : φ u ≤ sSup (φ '' Set.Icc a b) :=
    le_csSup (isCompact_Icc.image hK.continuous).bddAbove ⟨u, hu, rfl⟩
  rw [← abs_sub_clamp_eq_intervalDist hab x]
  linarith [le_abs_self (φ x - φ u)]

private def clampedSq (R t : ℝ) : ℝ :=
  Max.max (-R) (Min.min R t) ^ 2

private theorem clampedSq_eq_sq {R t : ℝ} (ht : |t| ≤ R) : clampedSq R t = t ^ 2 := by
  dsimp only [clampedSq]; have h := abs_le.mp ht; rw [min_eq_right h.2, max_eq_right h.1]

private theorem clampedSq_isBoundedLipFun {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedLipFun (clampedSq R) := by
  have hcl := isBoundedLipFun_clamp (a := -R) (b := R) (by linarith)
  have hsq : clampedSq R = fun t ↦ Max.max (-R) (Min.min R t) * Max.max (-R) (Min.min R t) := by
    ext t; simp [clampedSq, sq]
  rw [hsq]; exact hcl.mul hcl

private theorem bdd_mean_bounds {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : Ω → ℝ} (hX : X ∈ 𝓗)
    {M : ℝ} (hbdd : ∀ ω, |X ω| ≤ M) :
    -M ≤ lowerExpectation E X ∧ lowerExpectation E X ≤ E X ∧ E X ≤ M := by
  have hhi : E X ≤ M := hE.le_const hX fun ω ↦ (le_abs_self (X ω)).trans (hbdd ω)
  have hneg : E (-X) ≤ M := hE.le_const (𝓗.neg_mem hX) fun ω ↦ (neg_le_abs (X ω)).trans (hbdd ω)
  exact ⟨by rw [lowerExpectation_apply]; linarith, hE.lowerExpectation_le hX, hhi⟩

private theorem intervalDist_bdd_sum {a b M s : ℝ} {k : ℕ}
    (ha : -M ≤ a) (hab : a ≤ b) (hb : b ≤ M) (hs : |s| ≤ (k : ℝ) * M) :
    |intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s| ≤ 2 * (k : ℝ) * M := by
  rw [abs_of_nonneg (intervalDist_nonneg _ _ _), intervalDist_apply]
  have hs' := abs_le.mp hs
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM : 0 ≤ M := by linarith
  have hka : -((k : ℝ) * M) ≤ (k : ℝ) * a := by nlinarith
  have hkb : (k : ℝ) * b ≤ (k : ℝ) * M := by nlinarith
  have hkab : (k : ℝ) * a ≤ (k : ℝ) * b := by nlinarith
  exact max_le (by linarith) (max_le (by linarith) (by nlinarith))

private theorem abs_sum_range_le {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ}
    (hbdd : ∀ i ω, |X i ω| ≤ M) (k : ℕ) (ω : Ω) :
    |∑ i ∈ Finset.range k, X i ω| ≤ (k : ℝ) * M := by
  calc |∑ i ∈ Finset.range k, X i ω|
      ≤ ∑ i ∈ Finset.range k, |X i ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, M := Finset.sum_le_sum fun i _ ↦ hbdd i ω
    _ = (k : ℝ) * M := by simp

private theorem one_step_intervalDist_sq_le {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X₀ : Ω → ℝ} (hX₀ : X₀ ∈ 𝓗)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ ω, |X₀ ω| ≤ M) (k : ℕ) {s : ℝ} (hs : |s| ≤ (k : ℝ) * M) :
    E (fun ω ↦ intervalDist (((k + 1 : ℕ) : ℝ) * lowerExpectation E X₀)
        (((k + 1 : ℕ) : ℝ) * E X₀) (s + X₀ ω) ^ 2) ≤
      intervalDist ((k : ℝ) * lowerExpectation E X₀) ((k : ℝ) * E X₀) s ^ 2 +
        E (fun ω ↦ X₀ ω ^ 2) := by
  set a : ℝ := lowerExpectation E X₀
  set b : ℝ := E X₀
  obtain ⟨ha, hab, hb⟩ := bdd_mean_bounds hE hX₀ hbdd
  have hX₀_sq_mem : (fun ω ↦ X₀ ω ^ 2) ∈ 𝓗 := by
    have heq : (fun ω ↦ X₀ ω ^ 2) = fun ω ↦ clampedSq M (X₀ ω) := by
      ext ω; exact (clampedSq_eq_sq (hbdd ω)).symm
    rw [heq]; exact hE.isLipClosed.comp_one hX₀ (clampedSq_isBoundedLipFun hM).isLipFun
  let f : Ω → ℝ := fun ω ↦
    intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + X₀ ω) ^ 2
  have hf_mem : f ∈ 𝓗 := by
    have hf_eq : f = fun ω ↦ clampedSq (2 * ((k + 1 : ℕ) : ℝ) * M)
        (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + X₀ ω)) := by
      ext ω
      have hsx : |s + X₀ ω| ≤ ((k + 1 : ℕ) : ℝ) * M := by
        have h1 := (abs_add_le s (X₀ ω)).trans (add_le_add hs (hbdd ω))
        push_cast; linarith
      exact (clampedSq_eq_sq (intervalDist_bdd_sum ha hab hb hsx)).symm
    rw [hf_eq]
    exact hE.isLipClosed.comp_one hX₀
      (isLipFun_comp_lip (clampedSq_isBoundedLipFun (by positivity)).isLipFun
        (isLipFun_comp_lip (intervalDist_isLipFun _ _) ((isLipFun_const s).add isLipFun_id)))
  obtain ⟨L, hL_mem, hL_eq⟩ :=
    hE.isSublinearExpectation.exists_mem_dominatingExpectations_apply_eq ⟨f, hf_mem⟩
  rw [mem_dominatingExpectations_iff] at hL_mem
  set μ_L : ℝ := L ⟨X₀, hX₀⟩
  have hμ_le : μ_L ≤ b := hL_mem.2 ⟨X₀, hX₀⟩
  have ha_le_μ : a ≤ μ_L := by
    have hneg : L (-⟨X₀, hX₀⟩) ≤ E (-X₀) := hL_mem.2 (-⟨X₀, hX₀⟩)
    rw [map_neg] at hneg
    dsimp only [a]; rw [lowerExpectation_apply]; linarith
  let u : ℝ := Max.max ((k : ℝ) * a) (Min.min ((k : ℝ) * b) s)
  have hkab : (k : ℝ) * a ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)
  have hu_mem : u ∈ Set.Icc ((k : ℝ) * a) ((k : ℝ) * b) :=
    ⟨le_max_left _ _, max_le hkab (min_le_left _ _)⟩
  have hsu : (s - u) ^ 2 = intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s ^ 2 := by
    rw [← sq_abs (s - u), abs_sub_clamp_eq_intervalDist hkab s]
  have huμ_mem : u + μ_L ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) := by
    push_cast; exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
  let c0 : ℝ := intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s ^ 2 - 2 * (s - u) * μ_L + μ_L ^ 2
  let c1 : ℝ := 2 * (s - u) - 2 * μ_L
  let oneH : 𝓗 := ⟨(1 : Ω → ℝ), hE.isLipClosed.one_mem⟩
  let gH : 𝓗 := c0 • oneH + c1 • ⟨X₀, hX₀⟩ + ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq_mem⟩
  have hle : (⟨f, hf_mem⟩ : 𝓗) ≤ gH := fun ω ↦ by
    have hd_le := intervalDist_le_abs_sub (x := s + X₀ ω) huμ_mem
    have hsq_le : f ω ≤ ((s + X₀ ω) - (u + μ_L)) ^ 2 := by
      dsimp only [f]
      have h1 := pow_le_pow_left₀ (intervalDist_nonneg _ _ _) hd_le 2
      rwa [sq_abs] at h1
    have hexp : ((s + X₀ ω) - (u + μ_L)) ^ 2 =
        (s - u) ^ 2 - 2 * (s - u) * μ_L + μ_L ^ 2 + (2 * (s - u) - 2 * μ_L) * X₀ ω +
          X₀ ω ^ 2 := by ring
    rw [hexp, hsu] at hsq_le
    simpa [gH, oneH, c0, c1] using hsq_le
  have hL_le : L ⟨f, hf_mem⟩ ≤ L gH := OrderHomClass.mono L hle
  have hL_gH : L gH = intervalDist ((k : ℝ) * a) ((k : ℝ) * b) s ^ 2 +
      L ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq_mem⟩ - μ_L ^ 2 := by
    simp only [gH, oneH, map_add, map_smul, smul_eq_mul, hL_mem.1, mul_one]
    change c0 + c1 * μ_L + L ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq_mem⟩ = _
    dsimp only [c0, c1]; ring
  have hL_sq : L ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq_mem⟩ ≤ E (fun ω ↦ X₀ ω ^ 2) :=
    hL_mem.2 ⟨fun ω ↦ X₀ ω ^ 2, hX₀_sq_mem⟩
  change E f ≤ _
  rw [← hL_eq]
  linarith [sq_nonneg μ_L]

private theorem sum_intervalDist_sq_le {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ i ω, |X i ω| ≤ M)
    (hiid : IsIIDSeq E X) (k : ℕ) :
    E (fun ω ↦ intervalDist ((k : ℝ) * lowerExpectation E (X 0)) ((k : ℝ) * E (X 0))
        (∑ i ∈ Finset.range k, X i ω) ^ 2) ≤ (k : ℝ) * E (fun ω ↦ X 0 ω ^ 2) := by
  set a : ℝ := lowerExpectation E (X 0)
  set b : ℝ := E (X 0)
  obtain ⟨ha, hab, hb⟩ := bdd_mean_bounds hE (hX 0) (hbdd 0)
  obtain ⟨hind_seq, hid_seq⟩ := isIIDSeq_iff.mp hiid
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty]
    have h0 : intervalDist 0 0 0 ^ 2 = 0 := by simp [intervalDist_apply]
    simp only [h0, hE.map_const 0, le_refl]
  | succ m ih =>
    cases m with
    | zero =>
      have h1 := one_step_intervalDist_sq_le hE (hX 0) hM (hbdd 0) 0 (s := 0) (by simp)
      change E (fun ω ↦ intervalDist ((1 : ℕ) * a) ((1 : ℕ) * b) (0 + X 0 ω) ^ 2) ≤
        intervalDist ((0 : ℕ) * a) ((0 : ℕ) * b) 0 ^ 2 + E (fun ω ↦ X 0 ω ^ 2) at h1
      have h0 : intervalDist ((0 : ℕ) * a) ((0 : ℕ) * b) 0 ^ 2 = 0 := by simp [intervalDist_apply]
      simpa only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul, zero_add,
        h0] using h1
    | succ j =>
      set k : ℕ := j + 1
      have hk : 1 ≤ k := Nat.succ_pos j
      set R : ℝ := 2 * ((k + 1 : ℕ) : ℝ) * M
      let ψ : (Fin k → ℝ) × (Fin 1 → ℝ) → ℝ := fun p ↦
        clampedSq R (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b)
          ((∑ i : Fin k, p.1 i) + p.2 0))
      have hψ_lip : IsLipFun ψ :=
        isLipFun_comp_lip (clampedSq_isBoundedLipFun (by positivity)).isLipFun
          (isLipFun_comp_lip (intervalDist_isLipFun _ _)
            ((isLipFun_sum Finset.univ fun i _ ↦
              mk_lip ((LipschitzWith.eval i).comp lip_fst)).add
              (mk_lip ((LipschitzWith.eval 0).comp lip_snd))))
      have hLHS_eq : (fun ω ↦ intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b)
            (∑ i ∈ Finset.range (k + 1), X i ω) ^ 2) =
          fun ω ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω) := by
        ext ω
        have hsum : ∑ i ∈ Finset.range (k + 1), X i ω = (∑ i : Fin k, X i.1 ω) + X k ω := by
          rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
        dsimp only [ψ]; rw [← hsum]
        exact (clampedSq_eq_sq
          (intervalDist_bdd_sum ha hab hb (abs_sum_range_le hbdd (k + 1) ω))).symm
      rw [hLHS_eq, isIndependentVec_iff.mp (isIndependentSeq_iff.mp hind_seq k hk) ψ hψ_lip]
      have hinner_mem : (fun ω ↦ E (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω'))) ∈ 𝓗 :=
        isLipClosed_iff.mp hE.isLipClosed k (fun i : Fin k ↦ X i.1)
          (fun x ↦ E (fun ω' ↦ ψ (x, fun _ ↦ X k ω')))
          (fun i ↦ hX i.1) (isLipFun_inner_slice hE (fun _ ↦ hX k) hψ_lip)
      have hprev_mem : (fun ω ↦ intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
            (∑ i ∈ Finset.range k, X i ω) ^ 2) ∈ 𝓗 := by
        have hprev_eq : (fun ω ↦ intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
              (∑ i ∈ Finset.range k, X i ω) ^ 2) =
            fun ω ↦ clampedSq (2 * (k : ℝ) * M)
              (intervalDist ((k : ℝ) * a) ((k : ℝ) * b) (∑ i ∈ Finset.range k, X i ω)) := by
          ext ω
          exact (clampedSq_eq_sq (intervalDist_bdd_sum ha hab hb (abs_sum_range_le hbdd k ω))).symm
        rw [hprev_eq]
        exact hE.isLipClosed.comp_one (IsLipClosed.sum_mem _ fun i _ ↦ hX i)
          (isLipFun_comp_lip (clampedSq_isBoundedLipFun (by positivity)).isLipFun
            (intervalDist_isLipFun _ _))
      have hpt : ∀ ω, E (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω')) ≤
          intervalDist ((k : ℝ) * a) ((k : ℝ) * b) (∑ i ∈ Finset.range k, X i ω) ^ 2 +
            E (fun ω' ↦ X 0 ω' ^ 2) := fun ω ↦ by
        set s : ℝ := ∑ i ∈ Finset.range k, X i ω
        have hs_eq : (∑ i : Fin k, X i.1 ω) = s := Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) k
        have hs_bdd : |s| ≤ (k : ℝ) * M := abs_sum_range_le hbdd k ω
        have hslice_lip : IsLipFun (fun y : ℝ ↦
            clampedSq R (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + y))) :=
          isLipFun_comp_lip (clampedSq_isBoundedLipFun (by positivity)).isLipFun
            (isLipFun_comp_lip (intervalDist_isLipFun _ _) ((isLipFun_const s).add isLipFun_id))
        have hrew1 : (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω')) =
            fun ω' ↦ clampedSq R
              (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + X k ω')) := by
          ext ω'; dsimp only [ψ]; rw [hs_eq]
        have hrew2 : (fun ω' ↦ clampedSq R
              (intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b) (s + X 0 ω'))) =
            fun ω' ↦ intervalDist (((k + 1 : ℕ) : ℝ) * a) (((k + 1 : ℕ) : ℝ) * b)
              (s + X 0 ω') ^ 2 := by
          ext ω'
          have hsx : |s + X 0 ω'| ≤ ((k + 1 : ℕ) : ℝ) * M := by
            have h1 := (abs_add_le s (X 0 ω')).trans (add_le_add hs_bdd (hbdd 0 ω'))
            push_cast; linarith
          exact clampedSq_eq_sq (intervalDist_bdd_sum ha hab hb hsx)
        rw [hrew1, identicallyDistributed_iff.mp (hid_seq k) _ hslice_lip, hrew2]
        exact one_step_intervalDist_sq_le hE (hX 0) hM (hbdd 0) k hs_bdd
      have hmono := hE.mono hinner_mem
        (𝓗.add_mem hprev_mem (hE.isLipClosed.const_mem (E (fun ω' ↦ X 0 ω' ^ 2)))) hpt
      change _ ≤ E (fun ω ↦ intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
          (∑ i ∈ Finset.range k, X i ω) ^ 2 + E (fun ω' ↦ X 0 ω' ^ 2)) at hmono
      rw [hE.map_add_const hprev_mem] at hmono
      calc E (fun ω ↦ E (fun ω' ↦ ψ (fun i : Fin k ↦ X i.1 ω, fun _ ↦ X k ω')))
          ≤ E (fun ω ↦ intervalDist ((k : ℝ) * a) ((k : ℝ) * b)
              (∑ i ∈ Finset.range k, X i ω) ^ 2) + E (fun ω' ↦ X 0 ω' ^ 2) := hmono
        _ ≤ (k : ℝ) * E (fun ω ↦ X 0 ω ^ 2) + E (fun ω ↦ X 0 ω ^ 2) := add_le_add ih le_rfl
        _ = ((k + 1 : ℕ) : ℝ) * E (fun ω ↦ X 0 ω ^ 2) := by push_cast; ring

/-- For a bounded i.i.d. sequence `X : ℕ → Ω → ℝ` under a sublinear expectation `E`, the
mean-square distance of the sample average `(∑_{i < n} X_i) / n` to the mean interval
`[lowerExpectation E (X 0), E (X 0)]` satisfies the sharp $O(1/n)$ bound
`|E[d_{[μ_lo, μ_hi]}((∑_{i < n} X_i) / n)^2]| ≤ E[X_0^2] / n` for all `n ≥ 1`.
(Boundedness ensures `X_0^2` and the squared distance lie in the Lipschitz-closed domain `𝓗`
without extending `C_Lip` independence.) -/
theorem lln_convergence_rate_of_bdd {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) {M : ℝ} (hbdd : ∀ i ω, |X i ω| ≤ M)
    (hiid : IsIIDSeq E X) {n : ℕ} (hn : 1 ≤ n) :
    |E (fun ω ↦ intervalDist (lowerExpectation E (X 0)) (E (X 0))
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2)| ≤
      E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by
  set M' : ℝ := Max.max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hbdd' : ∀ i ω, |X i ω| ≤ M' := fun i ω ↦ (hbdd i ω).trans (le_max_left M 0)
  set a : ℝ := lowerExpectation E (X 0)
  set b : ℝ := E (X 0)
  obtain ⟨ha, hab, hb⟩ := bdd_mean_bounds hE (hX 0) (hbdd' 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale : (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) =
      fun ω ↦ (1 / ((n : ℝ) ^ 2)) *
        intervalDist ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i ω) ^ 2 := by
    ext ω
    have h1 : intervalDist ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i ω) =
        (n : ℝ) * intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) := by
      rw [← intervalDist_scale hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
    rw [h1]; field_simp [hn_pos.ne']
  have hsum_mem : (fun ω ↦ intervalDist ((n : ℝ) * a) ((n : ℝ) * b)
        (∑ i ∈ Finset.range n, X i ω) ^ 2) ∈ 𝓗 := by
    have heq : (fun ω ↦ intervalDist ((n : ℝ) * a) ((n : ℝ) * b)
          (∑ i ∈ Finset.range n, X i ω) ^ 2) =
        fun ω ↦ clampedSq (2 * (n : ℝ) * M')
          (intervalDist ((n : ℝ) * a) ((n : ℝ) * b) (∑ i ∈ Finset.range n, X i ω)) := by
      ext ω
      exact (clampedSq_eq_sq (intervalDist_bdd_sum ha hab hb (abs_sum_range_le hbdd' n ω))).symm
    rw [heq]
    exact hE.isLipClosed.comp_one (IsLipClosed.sum_mem _ fun i _ ↦ hX i)
      (isLipFun_comp_lip (clampedSq_isBoundedLipFun (by positivity)).isLipFun
        (intervalDist_isLipFun _ _))
  have hmem : (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) ∈ 𝓗 := by
    rw [hscale]; exact 𝓗.smul_mem (1 / ((n : ℝ) ^ 2)) hsum_mem
  have hnonneg : 0 ≤ E (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) ^ 2) :=
    hE.nonneg_of_nonneg hmem fun _ ↦ sq_nonneg _
  rw [abs_of_nonneg hnonneg, hscale, hE.map_smul_of_nonneg (by positivity) hsum_mem]
  have hbound := sum_intervalDist_sq_le hE hX hM' hbdd' hiid n
  calc (1 / (n : ℝ) ^ 2) * E (fun ω ↦ intervalDist ((n : ℝ) * a) ((n : ℝ) * b)
          (∑ i ∈ Finset.range n, X i ω) ^ 2)
      ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) * E (fun ω ↦ X 0 ω ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = E (fun ω ↦ X 0 ω ^ 2) / (n : ℝ) := by field_simp [hn_pos.ne']

end IntervalDistAndRate

/-! ### 4. Theorem 2.10: Peng's Weak Law of Large Numbers -/

section Theorem2_10

private theorem abs_posLinearMap_sub_le {E : Type*} [PseudoMetricSpace E]
    (L : (lipSubmodule E) →ₚ[ℝ] ℝ) (hL1 : L ⟨(1 : E → ℝ), mem_lip_one E⟩ = 1)
    {f g : lipSubmodule E} {C : ℝ} (hfg : ∀ x, |f.1 x - g.1 x| ≤ C) :
    |L f - L g| ≤ C := by
  let oneL : lipSubmodule E := ⟨(1 : E → ℝ), mem_lip_one E⟩
  have h1 : L f - L g ≤ C := by
    have h := OrderHomClass.mono L (show f - g ≤ C • oneL from fun x ↦ by
      simpa [oneL] using (le_abs_self (f.1 x - g.1 x)).trans (hfg x))
    rw [map_sub, map_smul, smul_eq_mul, hL1, mul_one] at h; exact h
  have h2 : -C ≤ L f - L g := by
    have h := OrderHomClass.mono L (show (-C) • oneL ≤ f - g from fun x ↦ by
      simpa [oneL] using (abs_le.mp (hfg x)).1)
    rw [map_sub, map_smul, smul_eq_mul, hL1, mul_one] at h; exact h
  exact abs_le.mpr ⟨h2, h1⟩

private theorem lipschitzWith_snoc_right {n : ℕ} (x : Fin n → ℝ) :
    LipschitzWith 1 (fun y : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) x y) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i

private theorem dist_snoc_left {n : ℕ} (x₁ x₂ : Fin n → ℝ) (y : ℝ) :
    dist (Fin.snoc (α := fun _ ↦ ℝ) x₁ y) (Fin.snoc (α := fun _ ↦ ℝ) x₂ y) ≤ dist x₁ x₂ :=
  (dist_pi_le_iff dist_nonneg).mpr fun i ↦
    Fin.lastCases (by simp) (fun j ↦ by simpa using dist_le_pi_dist x₁ x₂ j) i

private noncomputable def slicePosLin (L : (lipSubmodule ℝ) →ₚ[ℝ] ℝ)
    (hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1) (n : ℕ) :
    (lipSubmodule (Fin (n + 1) → ℝ)) →ₚ[ℝ] (lipSubmodule (Fin n → ℝ)) where
  toLinearMap :=
    { toFun := fun f ↦
        ⟨fun x ↦ L ⟨fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) x y),
            mem_lipSubmodule_iff.mpr
              ((mem_lipSubmodule_iff.mp f.2).comp (lipschitzWith_snoc_right x))⟩,
          mem_lipSubmodule_iff.mpr <| by
            obtain ⟨K, hK⟩ := isLipFun_iff.mp (mem_lipSubmodule_iff.mp f.2)
            refine mk_lip (K := K) (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_)
            rw [Real.dist_eq]
            refine abs_posLinearMap_sub_le L hL1 fun y ↦ ?_
            have h1 := hK.dist_le_mul (Fin.snoc (α := fun _ ↦ ℝ) x₁ y)
              (Fin.snoc (α := fun _ ↦ ℝ) x₂ y)
            rw [Real.dist_eq] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (dist_snoc_left x₁ x₂ y) K.coe_nonneg)⟩
      map_add' := fun f g ↦ by
        ext x
        exact map_add L ⟨fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) x y), _⟩
          ⟨fun y ↦ g.1 (Fin.snoc (α := fun _ ↦ ℝ) x y), _⟩
      map_smul' := fun c f ↦ by
        ext x; exact map_smul L c ⟨fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) x y), _⟩ }
  monotone' := fun f g hfg x ↦
    OrderHomClass.mono L (show (⟨fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) x y), _⟩ :
      lipSubmodule ℝ) ≤ ⟨fun y ↦ g.1 (Fin.snoc (α := fun _ ↦ ℝ) x y), _⟩ from
        fun y ↦ hfg (Fin.snoc (α := fun _ ↦ ℝ) x y))

private noncomputable def iterProdLin (L : (lipSubmodule ℝ) →ₚ[ℝ] ℝ)
    (hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1) :
    ∀ n : ℕ, (lipSubmodule (Fin n → ℝ)) →ₚ[ℝ] ℝ
  | 0 =>
    { toLinearMap :=
        { toFun := fun f ↦ f.1 Fin.elim0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      monotone' := fun _ _ hfg ↦ hfg Fin.elim0 }
  | n + 1 =>
    { toLinearMap := (iterProdLin L hL1 n).toLinearMap.comp (slicePosLin L hL1 n).toLinearMap
      monotone' := fun _ _ hfg ↦
        OrderHomClass.mono (iterProdLin L hL1 n) (OrderHomClass.mono (slicePosLin L hL1 n) hfg) }

private theorem iterProdLin_one (L : (lipSubmodule ℝ) →ₚ[ℝ] ℝ)
    (hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1) (n : ℕ) :
    iterProdLin L hL1 n ⟨(1 : (Fin n → ℝ) → ℝ), mem_lip_one (Fin n → ℝ)⟩ = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hslice : slicePosLin L hL1 m ⟨(1 : (Fin (m + 1) → ℝ) → ℝ), mem_lip_one _⟩ =
        ⟨(1 : (Fin m → ℝ) → ℝ), mem_lip_one _⟩ := by ext x; exact hL1
    change iterProdLin L hL1 m (slicePosLin L hL1 m ⟨1, mem_lip_one _⟩) = 1
    rw [hslice, ih]

private theorem iterProdLin_le_E {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Y i ∈ 𝓗) (hiid : IsIIDSeq E Y)
    {L : (lipSubmodule ℝ) →ₚ[ℝ] ℝ} (hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1)
    (hLdom : ∀ f : lipSubmodule ℝ, L f ≤ E (fun ω ↦ f.1 (Y 0 ω))) :
    ∀ (n : ℕ) (f : lipSubmodule (Fin n → ℝ)),
      iterProdLin L hL1 n f ≤ E (fun ω ↦ f.1 (fun i : Fin n ↦ Y i.1 ω))
  | 0, f => by
    have hEq : (fun ω : Ω ↦ f.1 (fun i : Fin 0 ↦ Y i.1 ω)) = fun _ ↦ f.1 Fin.elim0 := by
      ext ω; exact congrArg f.1 (Subsingleton.elim _ _)
    rw [hEq, hE.map_const]; exact le_rfl
  | 1, f => by
    change L ⟨fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 y), _⟩ ≤
      E (fun ω ↦ f.1 (fun i : Fin 1 ↦ Y i.1 ω))
    have hvec : ∀ ω, Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 (Y 0 ω) = fun i : Fin 1 ↦ Y i.1 ω :=
      fun ω ↦ by
        ext i; fin_cases i
        exact Fin.snoc_last (α := fun _ ↦ ℝ) (Y 0 ω) Fin.elim0
    simpa [hvec] using hLdom ⟨fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 y), _⟩
  | m + 2, f => by
    obtain ⟨hind_seq, hid_seq⟩ := isIIDSeq_iff.mp hiid
    have hk : 1 ≤ m + 1 := Nat.succ_pos m
    have hIH := iterProdLin_le_E hE hY hiid hL1 hLdom (m + 1) (slicePosLin L hL1 (m + 1) f)
    let ψ : (Fin (m + 1) → ℝ) × (Fin 1 → ℝ) → ℝ :=
      fun p ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0))
    have hψ_lip : IsLipFun ψ := by
      have hmap : LipschitzWith 1
          (fun p : (Fin (m + 1) → ℝ) × (Fin 1 → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0)) :=
        LipschitzWith.of_dist_le_mul fun p q ↦ by
          rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]
            exact (dist_le_pi_dist p.2 q.2 0).trans (le_max_right _ _)
          · intro j
            simp only [Fin.snoc_castSucc]
            exact (dist_le_pi_dist p.1 q.1 j).trans (le_max_left _ _)
      exact (mem_lipSubmodule_iff.mp f.2).comp hmap
    have hsnoc_eq : ∀ ω, Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin (m + 1) ↦ Y i.1 ω) (Y (m + 1) ω) =
        fun i : Fin (m + 2) ↦ Y i.1 ω := fun ω ↦ by
      ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
    have hRHS_eq : E (fun ω ↦ f.1 (fun i : Fin (m + 2) ↦ Y i.1 ω)) =
        E (fun ω ↦ E (fun ω' ↦ ψ (fun i : Fin (m + 1) ↦ Y i.1 ω, fun _ ↦ Y (m + 1) ω'))) := by
      have hfun : (fun ω ↦ f.1 (fun i : Fin (m + 2) ↦ Y i.1 ω)) =
          fun ω ↦ ψ (fun i : Fin (m + 1) ↦ Y i.1 ω, fun _ ↦ Y (m + 1) ω) := by
        ext ω; dsimp only [ψ]; rw [hsnoc_eq ω]
      rw [hfun, isIndependentVec_iff.mp (isIndependentSeq_iff.mp hind_seq (m + 1) hk) ψ hψ_lip]
    have hslice_mem :
        (fun ω ↦ (slicePosLin L hL1 (m + 1) f).1 (fun i : Fin (m + 1) ↦ Y i.1 ω)) ∈ 𝓗 :=
      isLipClosed_iff.mp hE.isLipClosed (m + 1) (fun i : Fin (m + 1) ↦ Y i.1)
        (slicePosLin L hL1 (m + 1) f).1 (fun i ↦ hY i.1)
        (mem_lipSubmodule_iff.mp (slicePosLin L hL1 (m + 1) f).2)
    have hinner_mem :
        (fun ω ↦ E (fun ω' ↦ ψ (fun i : Fin (m + 1) ↦ Y i.1 ω, fun _ ↦ Y (m + 1) ω'))) ∈ 𝓗 :=
      isLipClosed_iff.mp hE.isLipClosed (m + 1) (fun i : Fin (m + 1) ↦ Y i.1)
        (fun x ↦ E (fun ω' ↦ ψ (x, fun _ ↦ Y (m + 1) ω')))
        (fun i ↦ hY i.1) (isLipFun_inner_slice hE (fun _ ↦ hY (m + 1)) hψ_lip)
    have hpt : ∀ ω, (slicePosLin L hL1 (m + 1) f).1 (fun i : Fin (m + 1) ↦ Y i.1 ω) ≤
        E (fun ω' ↦ ψ (fun i : Fin (m + 1) ↦ Y i.1 ω, fun _ ↦ Y (m + 1) ω')) := fun ω ↦ by
      have hlip_y : IsLipFun
          (fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin (m + 1) ↦ Y i.1 ω) y)) :=
        (mem_lipSubmodule_iff.mp f.2).comp (lipschitzWith_snoc_right _)
      have hdom := hLdom
        ⟨fun y ↦ f.1 (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin (m + 1) ↦ Y i.1 ω) y),
          mem_lipSubmodule_iff.mpr hlip_y⟩
      have hid := identicallyDistributed_iff.mp (hid_seq (m + 1)) _ hlip_y
      exact hdom.trans hid.symm.le
    rw [hRHS_eq]
    exact hIH.trans (hE.mono hslice_mem hinner_mem hpt)

private theorem iterProdLin_mul_snoc (L : (lipSubmodule ℝ) →ₚ[ℝ] ℝ)
    (hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1) {n : ℕ}
    {g : lipSubmodule (Fin n → ℝ)} {h : lipSubmodule ℝ}
    (hgh : (fun v : Fin (n + 1) → ℝ ↦ g.1 (Fin.init v) * h.1 (v (Fin.last n))) ∈
      lipSubmodule (Fin (n + 1) → ℝ)) :
    iterProdLin L hL1 (n + 1) ⟨fun v ↦ g.1 (Fin.init v) * h.1 (v (Fin.last n)), hgh⟩ =
      iterProdLin L hL1 n g * L h := by
  have hslice : slicePosLin L hL1 n ⟨fun v ↦ g.1 (Fin.init v) * h.1 (v (Fin.last n)), hgh⟩ =
      (L h) • g := by
    ext x
    have hfun : (⟨fun y ↦ g.1 (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) x y)) *
            h.1 (Fin.snoc (α := fun _ ↦ ℝ) x y (Fin.last n)),
          mem_lipSubmodule_iff.mpr
            ((mem_lipSubmodule_iff.mp hgh).comp (lipschitzWith_snoc_right x))⟩ :
          lipSubmodule ℝ) = g.1 x • h := by ext y; simp
    change L ⟨fun y ↦ g.1 (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) x y)) *
        h.1 (Fin.snoc (α := fun _ ↦ ℝ) x y (Fin.last n)), _⟩ = L h * g.1 x
    rw [hfun, map_smul, smul_eq_mul, mul_comm]
  change iterProdLin L hL1 n (slicePosLin L hL1 n ⟨_, hgh⟩) = _
  rw [hslice, map_smul, smul_eq_mul, mul_comm]

private theorem iterProdLin_coord (L : (lipSubmodule ℝ) →ₚ[ℝ] ℝ)
    (hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1) {q : ℝ → ℝ} (hq : IsBoundedLipFun q) :
    ∀ (n : ℕ) (i : Fin n),
      iterProdLin L hL1 n ⟨fun v ↦ q (v i),
        mem_lipSubmodule_iff.mpr (hq.isLipFun.comp (LipschitzWith.eval i))⟩ =
        L ⟨q, mem_lipSubmodule_iff.mpr hq.isLipFun⟩
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.lastCases ?_ ?_ i
    · have h1 : (⟨fun v : Fin (n + 1) → ℝ ↦ q (v (Fin.last n)),
            mem_lipSubmodule_iff.mpr (hq.isLipFun.comp (LipschitzWith.eval (Fin.last n)))⟩ :
            lipSubmodule (Fin (n + 1) → ℝ)) =
          ⟨fun v ↦ (1 : (Fin n → ℝ) → ℝ) (Fin.init v) * q (v (Fin.last n)), by
            simpa using mem_lipSubmodule_iff.mpr
              (hq.isLipFun.comp (LipschitzWith.eval (Fin.last n)))⟩ := by ext v; simp
      rw [h1, iterProdLin_mul_snoc L hL1 (g := ⟨1, mem_lip_one _⟩)
        (h := ⟨q, mem_lipSubmodule_iff.mpr hq.isLipFun⟩), iterProdLin_one L hL1 n, one_mul]
    · intro j
      have h1 : (⟨fun v : Fin (n + 1) → ℝ ↦ q (v j.castSucc),
            mem_lipSubmodule_iff.mpr (hq.isLipFun.comp (LipschitzWith.eval j.castSucc))⟩ :
            lipSubmodule (Fin (n + 1) → ℝ)) =
          ⟨fun v ↦ (fun x : Fin n → ℝ ↦ q (x j)) (Fin.init v) * (1 : ℝ → ℝ) (v (Fin.last n)), by
            simpa [Fin.init_def] using mem_lipSubmodule_iff.mpr
              (hq.isLipFun.comp (LipschitzWith.eval j.castSucc))⟩ := by ext v; simp [Fin.init_def]
      rw [h1, iterProdLin_mul_snoc L hL1
        (g := ⟨fun x ↦ q (x j), mem_lipSubmodule_iff.mpr (hq.isLipFun.comp (LipschitzWith.eval j))⟩)
        (h := ⟨1, mem_lip_one ℝ⟩), hL1, mul_one, iterProdLin_coord L hL1 hq n j]

private theorem mem_lip_mul_coords {n : ℕ} {q : ℝ → ℝ} (hq : IsBoundedLipFun q) (i j : Fin n) :
    (fun v : Fin n → ℝ ↦ q (v i) * q (v j)) ∈ lipSubmodule (Fin n → ℝ) :=
  mem_lipSubmodule_iff.mpr
    ((bddLip_comp hq (LipschitzWith.eval i)).mul (bddLip_comp hq (LipschitzWith.eval j))).isLipFun

private theorem iterProdLin_mul_coord_lt (L : (lipSubmodule ℝ) →ₚ[ℝ] ℝ)
    (hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1) {q : ℝ → ℝ} (hq : IsBoundedLipFun q) :
    ∀ (n : ℕ) (i j : Fin n), i < j →
      iterProdLin L hL1 n ⟨fun v ↦ q (v i) * q (v j), mem_lip_mul_coords hq i j⟩ =
        L ⟨q, mem_lipSubmodule_iff.mpr hq.isLipFun⟩ * L ⟨q, mem_lipSubmodule_iff.mpr hq.isLipFun⟩
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, j, hij => by
    refine Fin.lastCases ?_ ?_ j hij
    · intro hi_lt
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi_lt.ne
      have h1 : (⟨fun v : Fin (n + 1) → ℝ ↦ q (v i'.castSucc) * q (v (Fin.last n)),
            mem_lip_mul_coords hq i'.castSucc (Fin.last n)⟩ : lipSubmodule (Fin (n + 1) → ℝ)) =
          ⟨fun v ↦ (fun x : Fin n → ℝ ↦ q (x i')) (Fin.init v) * q (v (Fin.last n)), by
            simpa [Fin.init_def] using mem_lip_mul_coords hq i'.castSucc (Fin.last n)⟩ := by
        ext v; simp [Fin.init_def]
      have hg : (fun x : Fin n → ℝ ↦ q (x i')) ∈ lipSubmodule (Fin n → ℝ) :=
        mem_lipSubmodule_iff.mpr (hq.isLipFun.comp (LipschitzWith.eval i'))
      rw [h1, iterProdLin_mul_snoc L hL1 (g := ⟨_, hg⟩)
        (h := ⟨q, mem_lipSubmodule_iff.mpr hq.isLipFun⟩), iterProdLin_coord L hL1 hq n i']
    · intro j' hij'
      have hi_ne : i ≠ Fin.last n := fun h ↦ by
        subst h; exact not_lt_of_ge (Fin.le_last j'.castSucc) hij'
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne
      have hij'' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp hij'
      have h1 : (⟨fun v : Fin (n + 1) → ℝ ↦ q (v i'.castSucc) * q (v j'.castSucc),
            mem_lip_mul_coords hq i'.castSucc j'.castSucc⟩ : lipSubmodule (Fin (n + 1) → ℝ)) =
          ⟨fun v ↦ (fun x : Fin n → ℝ ↦ q (x i') * q (x j')) (Fin.init v) *
              (1 : ℝ → ℝ) (v (Fin.last n)), by
            simpa [Fin.init_def] using mem_lip_mul_coords hq i'.castSucc j'.castSucc⟩ := by
        ext v; simp [Fin.init_def]
      rw [h1, iterProdLin_mul_snoc L hL1 (g := ⟨_, mem_lip_mul_coords hq i' j'⟩)
        (h := ⟨1, mem_lip_one ℝ⟩), hL1, mul_one, iterProdLin_mul_coord_lt L hL1 hq n i' j' hij'']

private theorem bounded_lln_upper {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Y i ∈ 𝓗) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ i ω, |Y i ω| ≤ M)
    (hiid : IsIIDSeq E Y) {φ : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) -
        sSup (φ '' Set.Icc (lowerExpectation E (Y 0)) (E (Y 0))) ≤
      (K : ℝ) * (ε + M ^ 2 / (ε * (n : ℝ))) := by
  set a : ℝ := lowerExpectation E (Y 0)
  set b : ℝ := E (Y 0)
  obtain ⟨ha, hab, hb⟩ := bdd_mean_bounds hE (hY 0) (hbdd 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg_mem := sum_range_avg_mem hY n
  have hφavg_mem : (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) ∈ 𝓗 :=
    hE.isLipClosed.comp_one havg_mem (mk_lip hK)
  have hd_mem : (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) ∈ 𝓗 :=
    hE.isLipClosed.comp_one havg_mem (intervalDist_isLipFun a b)
  have hdsq_mem : (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) ^ 2) ∈ 𝓗 := by
    have heq : (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) ^ 2) =
        fun ω ↦ clampedSq (2 * M) (intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) := by
      ext ω
      have havg_bdd : |(∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)| ≤ (1 : ℕ) * M := by
        rw [Nat.cast_one, one_mul, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
        simpa [mul_comm] using abs_sum_range_le hbdd n ω
      have hd_bdd := intervalDist_bdd_sum (k := 1) ha hab hb havg_bdd
      rw [Nat.cast_one, one_mul, one_mul, mul_one] at hd_bdd
      exact (clampedSq_eq_sq hd_bdd).symm
    rw [heq]
    exact hE.isLipClosed.comp_one havg_mem
      (isLipFun_comp_lip (clampedSq_isBoundedLipFun (by positivity)).isLipFun
        (intervalDist_isLipFun a b))
  have hdsq_le : E (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) ^ 2) ≤
      M ^ 2 / (n : ℝ) := by
    have hY0sq_mem : (fun ω ↦ Y 0 ω ^ 2) ∈ 𝓗 := by
      have heq : (fun ω ↦ Y 0 ω ^ 2) = fun ω ↦ clampedSq M (Y 0 ω) := by
        ext ω; exact (clampedSq_eq_sq (hbdd 0 ω)).symm
      rw [heq]; exact hE.isLipClosed.comp_one (hY 0) (clampedSq_isBoundedLipFun hM).isLipFun
    have hY0sq_le : E (fun ω ↦ Y 0 ω ^ 2) ≤ M ^ 2 :=
      hE.le_const hY0sq_mem fun ω ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y 0 ω)) (hbdd 0 ω) 2
    exact (le_abs_self _).trans
      ((lln_convergence_rate_of_bdd hE hY hbdd hiid hn).trans
        (div_le_div_of_nonneg_right hY0sq_le hn_pos.le))
  have hd_amgm : E (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) ≤
      ε + M ^ 2 / (4 * ε * (n : ℝ)) := by
    have hsmul_mem : (fun ω ↦ (1 / (4 * ε)) *
        intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) ^ 2) ∈ 𝓗 :=
      𝓗.smul_mem (1 / (4 * ε)) hdsq_mem
    have hrhs_mem : (fun ω ↦ (1 / (4 * ε)) *
        intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) ^ 2 + ε) ∈ 𝓗 :=
      𝓗.add_mem hsmul_mem (hE.isLipClosed.const_mem ε)
    have hmono := hE.mono hd_mem hrhs_mem fun _ ↦ amgm_sq hε
    rw [hE.map_add_const hsmul_mem ε, hE.map_smul_of_nonneg (by positivity) hdsq_mem] at hmono
    calc E (fun ω ↦ intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)))
        ≤ (1 / (4 * ε)) * (M ^ 2 / (n : ℝ)) + ε := by
          linarith [mul_le_mul_of_nonneg_left hdsq_le (by positivity : 0 ≤ 1 / (4 * ε))]
      _ = ε + M ^ 2 / (4 * ε * (n : ℝ)) := by field_simp [hε.ne', hn_pos.ne']; ring
  have hKhd_mem : (fun ω ↦ (K : ℝ) *
      intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) ∈ 𝓗 := 𝓗.smul_mem (K : ℝ) hd_mem
  have hφ_rhs_mem : (fun ω ↦ (K : ℝ) * intervalDist a b ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) +
      sSup (φ '' Set.Icc a b)) ∈ 𝓗 := 𝓗.add_mem hKhd_mem (hE.isLipClosed.const_mem _)
  have hφ_le := hE.mono hφavg_mem hφ_rhs_mem fun ω ↦ by
    linarith [le_sSup_Icc_add_mul_intervalDist hab hK ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))]
  rw [hE.map_add_const hKhd_mem, hE.map_smul_of_nonneg K.coe_nonneg hd_mem] at hφ_le
  have h4 : M ^ 2 / (4 * ε * (n : ℝ)) ≤ M ^ 2 / (ε * (n : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg M) (mul_pos hε hn_pos)
      (by have h := mul_pos hε hn_pos; linarith)
  have hstep : (K : ℝ) * (ε + M ^ 2 / (4 * ε * (n : ℝ))) ≤
      (K : ℝ) * (ε + M ^ 2 / (ε * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl h4) K.coe_nonneg
  linarith [mul_le_mul_of_nonneg_left hd_amgm K.coe_nonneg]

private theorem bounded_lln_lower {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Y i ∈ 𝓗) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ i ω, |Y i ω| ≤ M)
    (hiid : IsIIDSeq E Y) {φ : ℝ → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    sSup (φ '' Set.Icc (lowerExpectation E (Y 0)) (E (Y 0))) -
        E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) ≤
      (K : ℝ) * (ε + M ^ 2 / (ε * (n : ℝ))) := by
  set a : ℝ := lowerExpectation E (Y 0); set b : ℝ := E (Y 0)
  obtain ⟨ha, hab, hb⟩ := bdd_mean_bounds hE (hY 0) (hbdd 0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := exists_mem_Icc_eq_sSup hab hK.continuous
  rw [← hμ_eq]
  have hE1 := sublinearExpSpace_sublinearDist1D hE (hY 0)
  have hμ_mem1 : μ ∈ Set.Icc (lowerExpectation (sublinearDist1D E (Y 0)) id)
      (sublinearDist1D E (Y 0) id) := by
    have hlo : lowerExpectation (sublinearDist1D E (Y 0)) id = a := by
      rw [lowerExpectation_apply, sublinearDist1D_apply]; dsimp only [a]
      rw [lowerExpectation_apply]; rfl
    rw [hlo, sublinearDist1D_apply]; exact hμ_mem
  obtain ⟨L, hL_mem, hL_id⟩ :=
    hE1.exists_dominating_linear_eq (mem_lipSubmodule_iff.mpr isLipFun_id) hμ_mem1
  rw [mem_dominatingExpectations_iff] at hL_mem
  have hL1 : L ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ = 1 := hL_mem.1
  have hLdom : ∀ f : lipSubmodule ℝ, L f ≤ E (fun ω ↦ f.1 (Y 0 ω)) := fun f ↦ by
    simpa [sublinearDist1D_apply] using hL_mem.2 f
  let cl : ℝ → ℝ := fun t ↦ Max.max (-M) (Min.min M t)
  have hcl_bdd : IsBoundedLipFun cl := isBoundedLipFun_clamp (by linarith)
  have hcl_abs : ∀ t, |cl t| ≤ M := fun t ↦ by
    dsimp only [cl]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let q : ℝ → ℝ := fun t ↦ cl t - μ
  have hq_abs : ∀ t, |q t| ≤ 2 * M := fun t ↦ by
    have hμ_abs : |μ| ≤ M := abs_le.mpr ⟨ha.trans hμ_mem.1, hμ_mem.2.trans hb⟩
    calc |cl t - μ| ≤ |cl t| + |μ| := abs_sub _ _
      _ ≤ M + M := add_le_add (hcl_abs t) hμ_abs
      _ = 2 * M := by ring
  have hq_bdd : IsBoundedLipFun q :=
    isBoundedLipFun_iff.mpr ⟨hcl_bdd.isLipFun.sub (isLipFun_const μ), 2 * M, hq_abs⟩
  have hLq : L ⟨q, mem_lipSubmodule_iff.mpr hq_bdd.isLipFun⟩ = 0 := by
    let d : lipSubmodule ℝ :=
      ⟨fun t ↦ cl t - t, mem_lipSubmodule_iff.mpr (hcl_bdd.isLipFun.sub isLipFun_id)⟩
    have hd_zero : ∀ ω, d.1 (Y 0 ω) = 0 := fun ω ↦ by
      dsimp only [d, cl]; have h := abs_le.mp (hbdd 0 ω)
      rw [min_eq_right h.2, max_eq_right h.1, sub_self]
    have hLd1 : L d ≤ 0 := by
      have h1 := hLdom d
      have hfun : (fun ω ↦ d.1 (Y 0 ω)) = 0 := by ext ω; exact hd_zero ω
      rw [hfun, hE.map_zero] at h1; exact h1
    have hLd2 : 0 ≤ L d := by
      have h1 := hLdom (-d)
      have hfun : (fun ω ↦ (-d).1 (Y 0 ω)) = 0 := by ext ω; simp [hd_zero ω]
      rw [hfun, hE.map_zero, map_neg] at h1; linarith
    have hq_decomp : (⟨q, mem_lipSubmodule_iff.mpr hq_bdd.isLipFun⟩ : lipSubmodule ℝ) =
        d + ⟨id, mem_lipSubmodule_iff.mpr isLipFun_id⟩ - μ • ⟨(1 : ℝ → ℝ), mem_lip_one ℝ⟩ := by
      ext t; simp [q, d]
    rw [hq_decomp, map_sub, map_add, map_smul, le_antisymm hLd1 hLd2, hL_id, hL1, smul_eq_mul]; ring
  let avgCl : (Fin n → ℝ) → ℝ := fun v ↦ (∑ i : Fin n, cl (v i)) / (n : ℝ)
  have havgCl_lip : IsLipFun avgCl := by
    have hsum : IsLipFun (fun v : Fin n → ℝ ↦ ∑ i : Fin n, cl (v i)) :=
      isLipFun_sum Finset.univ fun i _ ↦ hcl_bdd.isLipFun.comp (LipschitzWith.eval i)
    simpa only [avgCl, div_eq_inv_mul] using hsum.smul (n : ℝ)⁻¹
  let err : (Fin n → ℝ) → ℝ := fun v ↦ (∑ i : Fin n, q (v i)) / (n : ℝ)
  have herr_eq : ∀ v, avgCl v - μ = err v := fun v ↦ by
    dsimp only [avgCl, err, q]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have herr_sq_mem : (fun v : Fin n → ℝ ↦ err v ^ 2) ∈ lipSubmodule (Fin n → ℝ) := by
    have herr_lip : IsLipFun err := by
      have hsum : IsLipFun (fun v : Fin n → ℝ ↦ ∑ i : Fin n, q (v i)) :=
        isLipFun_sum Finset.univ fun i _ ↦ hq_bdd.isLipFun.comp (LipschitzWith.eval i)
      simpa only [err, div_eq_inv_mul] using hsum.smul (n : ℝ)⁻¹
    have herr_bdd : IsBoundedLipFun err :=
      isBoundedLipFun_iff.mpr ⟨herr_lip, 2 * M, fun v ↦ by
        dsimp only [err]; rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
        calc |∑ i : Fin n, q (v i)| ≤ ∑ i : Fin n, |q (v i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (2 * M) := Finset.sum_le_sum fun i _ ↦ hq_abs (v i)
          _ = 2 * M * (n : ℝ) := by simp [mul_comm]⟩
    have hsq : (fun v ↦ err v ^ 2) = fun v ↦ err v * err v := by ext v; ring
    rw [hsq]; exact mem_lipSubmodule_iff.mpr (herr_bdd.mul herr_bdd).isLipFun
  let P := iterProdLin L hL1 n
  have hP1 : P ⟨(1 : (Fin n → ℝ) → ℝ), mem_lip_one (Fin n → ℝ)⟩ = 1 := iterProdLin_one L hL1 n
  have hP_err_sq : P ⟨fun v ↦ err v ^ 2, herr_sq_mem⟩ ≤ 4 * M ^ 2 / (n : ℝ) := by
    have hexpand : (⟨fun v ↦ err v ^ 2, herr_sq_mem⟩ : lipSubmodule (Fin n → ℝ)) =
        (1 / ((n : ℝ) ^ 2)) • ∑ i : Fin n, ∑ j : Fin n,
          (⟨fun v ↦ q (v i) * q (v j), mem_lip_mul_coords hq_bdd i j⟩ :
            lipSubmodule (Fin n → ℝ)) := by
      ext v
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      dsimp only [err]; rw [div_pow, sq, Finset.sum_mul_sum]; ring
    rw [hexpand, map_smul, smul_eq_mul, map_sum]
    have hinner_sum : ∀ i : Fin n,
        P (∑ j : Fin n, ⟨fun v ↦ q (v i) * q (v j), mem_lip_mul_coords hq_bdd i j⟩) ≤
          4 * M ^ 2 := fun i ↦ by
      rw [map_sum]
      have hdiag : ∀ j : Fin n, j ≠ i →
          P ⟨fun v ↦ q (v i) * q (v j), mem_lip_mul_coords hq_bdd i j⟩ = 0 := fun j hji ↦ by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hcomm : (⟨fun v ↦ q (v i) * q (v j), mem_lip_mul_coords hq_bdd i j⟩ :
              lipSubmodule (Fin n → ℝ)) =
              ⟨fun v ↦ q (v j) * q (v i), mem_lip_mul_coords hq_bdd j i⟩ := by
            ext v; exact mul_comm _ _
          rw [hcomm]; exact (iterProdLin_mul_coord_lt L hL1 hq_bdd n j i hlt).trans (by simp [hLq])
        · exact (iterProdLin_mul_coord_lt L hL1 hq_bdd n i j hgt).trans (by simp [hLq])
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hdiag j hji) (fun h ↦ (h (Finset.mem_univ i)).elim)]
      have hle_const : (⟨fun v ↦ q (v i) * q (v i), mem_lip_mul_coords hq_bdd i i⟩ :
            lipSubmodule (Fin n → ℝ)) ≤ (4 * M ^ 2) • ⟨(1 : (Fin n → ℝ) → ℝ), mem_lip_one _⟩ :=
        fun v ↦ by
          have hsq : q (v i) * q (v i) ≤ (2 * M) ^ 2 := by
            simpa [sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg (q (v i))) (hq_abs (v i)) 2
          simpa [show (2 * M) ^ 2 = 4 * M ^ 2 by ring] using hsq
      have hmono := OrderHomClass.mono P hle_const
      rw [map_smul, smul_eq_mul, hP1, mul_one] at hmono; exact hmono
    calc (1 / (n : ℝ) ^ 2) * ∑ i : Fin n,
            P (∑ j : Fin n, ⟨fun v ↦ q (v i) * q (v j), mem_lip_mul_coords hq_bdd i j⟩)
        ≤ (1 / (n : ℝ) ^ 2) * ∑ _i : Fin n, (4 * M ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinner_sum i) (by positivity)
      _ = 4 * M ^ 2 / (n : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hφavgCl_mem : (fun v : Fin n → ℝ ↦ φ (avgCl v)) ∈ lipSubmodule (Fin n → ℝ) :=
    mem_lipSubmodule_iff.mpr (isLipFun_comp_lip (mk_lip hK) havgCl_lip)
  let oneL : lipSubmodule (Fin n → ℝ) := ⟨(1 : (Fin n → ℝ) → ℝ), mem_lip_one _⟩
  let lhsL : lipSubmodule (Fin n → ℝ) := (φ μ) • oneL - ⟨fun v ↦ φ (avgCl v), hφavgCl_mem⟩
  let rhsL : lipSubmodule (Fin n → ℝ) :=
    ((K : ℝ) * ε) • oneL + ((K : ℝ) / (4 * ε)) • ⟨fun v ↦ err v ^ 2, herr_sq_mem⟩
  have hP_le := OrderHomClass.mono P (show lhsL ≤ rhsL from fun v ↦ by
    have hlip : φ μ - φ (avgCl v) ≤ (K : ℝ) * |err v| := by
      have h := hK.dist_le_mul μ (avgCl v)
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm μ (avgCl v), herr_eq v] at h
      exact (le_abs_self _).trans h
    have hamgm : |err v| ≤ (1 / (4 * ε)) * err v ^ 2 + ε := by
      simpa [sq_abs] using amgm_sq (t := |err v|) hε
    have h1 := hlip.trans (mul_le_mul_of_nonneg_left hamgm K.coe_nonneg)
    have h2 : (K : ℝ) * ((1 / (4 * ε)) * err v ^ 2 + ε) =
        (K : ℝ) * ε + (K : ℝ) / (4 * ε) * err v ^ 2 := by ring
    change φ μ * 1 - φ (avgCl v) ≤ (K : ℝ) * ε * 1 + (K : ℝ) / (4 * ε) * err v ^ 2
    linarith)
  simp only [lhsL, rhsL, oneL, map_sub, map_add, map_smul, smul_eq_mul] at hP_le
  rw [hP1, mul_one, mul_one] at hP_le
  have hP_dom : P ⟨fun v ↦ φ (avgCl v), hφavgCl_mem⟩ ≤
      E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) := by
    have h := iterProdLin_le_E hE hY hiid hL1 hLdom n ⟨fun v ↦ φ (avgCl v), hφavgCl_mem⟩
    have hY_eq : (fun ω ↦ φ (avgCl (fun i : Fin n ↦ Y i.1 ω))) =
        fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)) := by
      ext ω; congr 1; dsimp only [avgCl]; congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω) n]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [cl]; have h' := abs_le.mp (hbdd i.1 ω); rw [min_eq_right h'.2, max_eq_right h'.1]
    rwa [hY_eq] at h
  have hK4 : (K : ℝ) / (4 * ε) * (4 * M ^ 2 / (n : ℝ)) =
      (K : ℝ) * (M ^ 2 / (ε * (n : ℝ))) := by field_simp [hε.ne', hn_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hP_err_sq (by positivity : 0 ≤ (K : ℝ) / (4 * ε))
  linarith

private theorem abs_sub_clamp_eq_posPart {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |t - Max.max (-M) (Min.min M t)| = Max.max (|t| - M) 0 := by
  by_cases h1 : M < t
  · rw [min_eq_left h1.le, max_eq_right (by linarith), abs_of_pos (by linarith),
      abs_of_pos (by linarith), max_eq_left (by linarith)]
  · push Not at h1
    by_cases h2 : t < -M
    · rw [min_eq_right h1, max_eq_left h2.le, abs_of_neg (by linarith),
        abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
    · push Not at h2
      rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]
      have habs : |t| ≤ M := abs_le.mpr ⟨h2, h1⟩
      rw [max_eq_right (by linarith)]

private theorem abs_sSup_Icc_sub_le {a b a' b' η : ℝ} {φ : ℝ → ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hab' : a' ≤ b') (ha : |a - a'| ≤ η) (hb : |b - b'| ≤ η)
    (hK : LipschitzWith K φ) :
    |sSup (φ '' Set.Icc a b) - sSup (φ '' Set.Icc a' b')| ≤ (K : ℝ) * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans ha
  have hdir : ∀ {u v u' v' : ℝ}, u ≤ v → u' ≤ v' → |u - u'| ≤ η → |v - v'| ≤ η →
      sSup (φ '' Set.Icc u v) - sSup (φ '' Set.Icc u' v') ≤ (K : ℝ) * η := by
    intro u v u' v' huv huv' hu hv
    obtain ⟨x, hx, hx_eq⟩ := exists_mem_Icc_eq_sSup huv hK.continuous
    let x' : ℝ := Max.max u' (Min.min v' x)
    have hx' : x' ∈ Set.Icc u' v' := ⟨le_max_left _ _, max_le huv' (min_le_left _ _)⟩
    have hdist : |x - x'| ≤ η := by
      rw [abs_sub_clamp_eq_intervalDist huv' x, intervalDist_apply]
      have hu' := abs_le.mp hu; have hv' := abs_le.mp hv
      exact max_le (by linarith [hx.2]) (max_le (by linarith [hx.1]) hη)
    have hlip : φ x - φ x' ≤ (K : ℝ) * |x - x'| := by
      have h := hK.dist_le_mul x x'; rw [Real.dist_eq, Real.dist_eq] at h
      exact (le_abs_self _).trans h
    have hsup' : φ x' ≤ sSup (φ '' Set.Icc u' v') :=
      le_csSup (isCompact_Icc.image hK.continuous).bddAbove ⟨x', hx', rfl⟩
    rw [← hx_eq]; linarith [mul_le_mul_of_nonneg_left hdist K.coe_nonneg]
  exact abs_le.mpr ⟨by
    have h := hdir hab' hab (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]); linarith,
    hdir hab hab' ha hb⟩

/-- **Peng's Weak Law of Large Numbers**: for any uniformly integrable i.i.d. sequence `{X_i}` on
a sublinear expectation space `(Ω, 𝓗, E)` and every globally Lipschitz function `φ ∈ C_Lip(ℝ)`,
`lim_{n → ∞} E[φ((∑_{i < n} X_i) / n)] = sup_{μ ∈ [lowerExpectation E (X 0), E (X 0)]} φ(μ)`. -/
theorem law_of_large_numbers {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hiid : IsIIDSeq E X) (hui : IsUniformlyIntegrable E (X 0))
    {φ : ℝ → ℝ} (hφ : IsLipFun φ) :
    Tendsto (fun n : ℕ ↦ E (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))))
      atTop (𝓝 (sSup (φ '' Set.Icc (lowerExpectation E (X 0)) (E (X 0))))) := by
  obtain ⟨K, hK⟩ := isLipFun_iff.mp hφ; obtain ⟨_, hid_seq⟩ := isIIDSeq_iff.mp hiid
  set a : ℝ := lowerExpectation E (X 0); set b : ℝ := E (X 0)
  have hab : a ≤ b := hE.lowerExpectation_le (hX 0)
  rw [Metric.tendsto_atTop]; intro δ hδ
  set K₁ : ℝ := (K : ℝ) + 1; have hK₁ : 0 < K₁ := by positivity
  rw [isUniformlyIntegrable_iff, Metric.tendsto_atTop] at hui
  obtain ⟨M₀, hM₀⟩ := hui (δ / (4 * K₁)) (by positivity)
  set M : ℝ := Max.max M₀ 1; have hM : 0 ≤ M := le_trans zero_le_one (le_max_right M₀ 1)
  set η : ℝ := E (fun ω ↦ Max.max (|X 0 ω| - M) 0)
  have htail_mem : ∀ i, (fun ω ↦ Max.max (|X i ω| - M) 0) ∈ 𝓗 := fun i ↦
    hE.isLipClosed.posPart_mem
      (𝓗.sub_mem (hE.isLipClosed.abs_mem (hX i)) (hE.isLipClosed.const_mem M))
  have hη_nonneg : 0 ≤ η := hE.nonneg_of_nonneg (htail_mem 0) (fun _ ↦ le_max_right _ _)
  have hη_lt : η < δ / (4 * K₁) := by
    have h := hM₀ M (le_max_left M₀ 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hη_nonneg] at h
  let Y : ℕ → Ω → ℝ := fun i ω ↦ Max.max (-M) (Min.min M (X i ω))
  have hY : ∀ i, Y i ∈ 𝓗 := fun i ↦ hE.isLipClosed.clamp_mem (-M) M (hX i)
  have hY_bdd : ∀ i ω, |Y i ω| ≤ M := fun i ω ↦ by
    dsimp only [Y]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hY_iid : IsIIDSeq E Y := hiid.comp_lip (mk_lip (lipschitzWith_clamp (-M) M))
  set aM : ℝ := lowerExpectation E (Y 0); set bM : ℝ := E (Y 0)
  have hb_diff : |b - bM| ≤ η := by
    have hEq : (fun ω ↦ |X 0 ω - Y 0 ω|) = fun ω ↦ Max.max (|X 0 ω| - M) 0 := by
      ext ω; exact abs_sub_clamp_eq_posPart hM (X 0 ω)
    simpa [b, bM, η, hEq] using hE.abs_sub_le (hX 0) (hY 0)
  have ha_diff : |a - aM| ≤ η := by
    have h1 := hE.abs_sub_le (𝓗.neg_mem (hX 0)) (𝓗.neg_mem (hY 0))
    have hEq : (fun ω ↦ |(-X 0) ω - (-Y 0) ω|) = fun ω ↦ Max.max (|X 0 ω| - M) 0 := by
      ext ω; rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
      exact abs_sub_clamp_eq_posPart hM (X 0 ω)
    rw [hEq] at h1; dsimp only [a, aM]
    rwa [lowerExpectation_apply, lowerExpectation_apply, neg_sub_neg, abs_sub_comm]
  have hsup_diff : |sSup (φ '' Set.Icc a b) - sSup (φ '' Set.Icc aM bM)| ≤ (K : ℝ) * η :=
    abs_sSup_Icc_sub_le hab (hE.lowerExpectation_le (hY 0)) ha_diff hb_diff hK
  set ε : ℝ := δ / (4 * K₁); have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K₁ * M ^ 2 / (ε * (δ / 4)))
  refine ⟨Max.max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_gt : K₁ * M ^ 2 / (ε * (δ / 4)) < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hn))
  have hφX_mem : (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) ∈ 𝓗 :=
    hE.isLipClosed.comp_one (sum_range_avg_mem hX n) hφ
  have hφY_mem : (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) ∈ 𝓗 :=
    hE.isLipClosed.comp_one (sum_range_avg_mem hY n) hφ
  have htrunc : |E (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) -
      E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)))| ≤ (K : ℝ) * η := by
    have hsum_tail_mem : (fun ω ↦ ∑ i ∈ Finset.range n, Max.max (|X i ω| - M) 0) ∈ 𝓗 :=
      IsLipClosed.sum_mem _ fun i _ ↦ htail_mem i
    have hmono := hE.mono (hE.isLipClosed.abs_mem (𝓗.sub_mem hφX_mem hφY_mem))
      (𝓗.smul_mem ((K : ℝ) / (n : ℝ)) hsum_tail_mem) fun ω ↦ by
        have hlip : |φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) -
              φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))| ≤
            (K : ℝ) * |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) -
              (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)| := by
          simpa [Real.dist_eq] using hK.dist_le_mul _ _
        have hsub : |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) -
              (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)| ≤
            (∑ i ∈ Finset.range n, Max.max (|X i ω| - M) 0) / (n : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hn_pos, ← Finset.sum_sub_distrib]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          calc |∑ i ∈ Finset.range n, (X i ω - Y i ω)|
              ≤ ∑ i ∈ Finset.range n, |X i ω - Y i ω| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i ∈ Finset.range n, Max.max (|X i ω| - M) 0 :=
                Finset.sum_congr rfl fun i _ ↦ abs_sub_clamp_eq_posPart hM (X i ω)
        have h1 := hlip.trans (mul_le_mul_of_nonneg_left hsub K.coe_nonneg)
        simpa [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc] using h1
    change _ ≤ E (fun ω ↦ ((K : ℝ) / (n : ℝ)) *
        ∑ i ∈ Finset.range n, Max.max (|X i ω| - M) 0) at hmono
    rw [hE.map_smul_of_nonneg (by positivity) hsum_tail_mem] at hmono
    have hsum_le : E (fun ω ↦ ∑ i ∈ Finset.range n, Max.max (|X i ω| - M) 0) ≤ (n : ℝ) * η := by
      have hlip_tail : IsLipFun (fun t : ℝ ↦ Max.max (|t| - M) 0) :=
        (isLipFun_id.abs.sub (isLipFun_const M)).posPart
      have hcongr : ∑ i ∈ Finset.range n, E (fun ω ↦ Max.max (|X i ω| - M) 0) = (n : ℝ) * η := by
        have h := Finset.sum_congr (s₁ := Finset.range n) rfl fun i _ ↦
          identicallyDistributed_iff.mp (hid_seq i) _ hlip_tail
        simp [h, η]
      exact (hE.map_sum_le (Finset.range n) fun i _ ↦ htail_mem i).trans hcongr.le
    calc |E (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) -
            E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)))|
        ≤ ((K : ℝ) / (n : ℝ)) * E (fun ω ↦ ∑ i ∈ Finset.range n, Max.max (|X i ω| - M) 0) :=
          (hE.abs_sub_le hφX_mem hφY_mem).trans hmono
      _ ≤ ((K : ℝ) / (n : ℝ)) * ((n : ℝ) * η) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (K : ℝ) * η := by field_simp [hn_pos.ne']
  have hbdd_err : |E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))) -
      sSup (φ '' Set.Icc aM bM)| ≤ (K : ℝ) * (ε + M ^ 2 / (ε * (n : ℝ))) :=
    abs_le.mpr ⟨by linarith [bounded_lln_lower hE hY hM hY_bdd hY_iid hK hn1 hε],
      bounded_lln_upper hE hY hM hY_bdd hY_iid hK hn1 hε⟩
  have hKη : (K : ℝ) * η < δ / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ K₁ by linarith) hη_nonneg
    have h2 := mul_lt_mul_of_pos_left hη_lt hK₁
    have h3 : K₁ * (δ / (4 * K₁)) = δ / 4 := by field_simp [hK₁.ne']
    linarith
  have hKε : (K : ℝ) * ε < δ / 4 := by
    have h1 := mul_lt_mul_of_pos_right (show (K : ℝ) < K₁ by linarith) hε
    have h2 : K₁ * ε = δ / 4 := by dsimp only [ε]; field_simp [hK₁.ne']
    linarith
  have hKrate : (K : ℝ) * (M ^ 2 / (ε * (n : ℝ))) < δ / 4 := by
    have h1 := mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ K₁ by linarith)
      (by positivity : 0 ≤ M ^ 2 / (ε * (n : ℝ)))
    have h2 : K₁ * (M ^ 2 / (ε * (n : ℝ))) < δ / 4 := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < ε * (δ / 4))).mp hn_gt
      rw [mul_div_assoc', div_lt_iff₀ (mul_pos hε hn_pos)]; linarith
    linarith
  rw [Real.dist_eq]
  have h1 := abs_sub_le (E (fun ω ↦ φ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ))))
    (E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ)))) (sSup (φ '' Set.Icc a b))
  have h2 := abs_sub_le (E (fun ω ↦ φ ((∑ i ∈ Finset.range n, Y i ω) / (n : ℝ))))
    (sSup (φ '' Set.Icc aM bM)) (sSup (φ '' Set.Icc a b))
  rw [abs_sub_comm (sSup (φ '' Set.Icc aM bM)) (sSup (φ '' Set.Icc a b))] at h2
  have hmul_dist : (K : ℝ) * (ε + M ^ 2 / (ε * (n : ℝ))) =
      (K : ℝ) * ε + (K : ℝ) * (M ^ 2 / (ε * (n : ℝ))) := by ring
  linarith

end Theorem2_10

end Papers.arxiv_2301_05354
