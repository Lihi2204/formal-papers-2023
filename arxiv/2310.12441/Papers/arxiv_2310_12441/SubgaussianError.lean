module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2310_12441.Basic
public import Papers.arxiv_2310_12441.Primitives
import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Subgaussian Error Propagation and Homomorphic `RLWE` Vector Operations

Subgaussian error analysis and Section 4 homomorphic `RLWE` vector operations for
`arXiv:2310.12441v1` under standard Lean axioms (`Large-Plaintext.tex:433-443, 1397-1434,
1500-1602, 1632-1656`): disproof of the literal Section 2(5) Gaussian tail exponent
(`counterexample_gaussian_tail_exp_neg_sigma_sq`) and `HasSubgaussianMGF` tail bounds
(`hasSubgaussianMGF_mono`, `measureReal_abs_ge_le_of_hasSubgaussianMGF`,
`hasSubgaussianMGF_gaussianReal_zero`), optimal `1 / 12` uniform proxy
(`hasSubgaussianMGF_of_isUniform_Ico_neg_half_half`), bounded-weight conditioning lemmas
(`hasSubgaussianMGF_sum_int_mul`, `hasSubgaussianMGF_add_sum_random_int_mul`,
`hasSubgaussianMGF_sum_random_int_mul`), `RLWEVec` and `stdBootRingMatrix` error propagation
(`rlweVecMulPlainMatrix`, `hasSubgaussianMGF_stdBootRingMatrix_pow_mulVec`), external product and
Chillotti et al. Corollary 3.15 (`rlweVecMulRGSW`, `negacyclicMulWeight`,
`hasSubgaussianMGF_rlweVecMulRGSW_error`), homomorphic ternary `CMux` and Lemma 8 (`rlweVecCMux`,
`rlweVecCMuxError`, `rlweVecPhase_rlweVecCMux_stdBootRingMatrix`,
`hasSubgaussianMGF_rlweVecCMuxError`), and LWE `KeySwitch`/`ModulusSwitch` variance proxies
(`hasSubgaussianMGF_lweKeySwitch_error`, `abs_roundNearestRat_sub_le`,
`hasSubgaussianMGF_modulusSwitch_error`).
-/

public section
namespace Papers.arxiv_2310_12441
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Gaussian Tail Disproof, Subgaussian MGF API, and Uniform `1/12` Proxy -/

/-- Counterexample refuting the literal tail exponent `-σ u^2` at `σ = 1` for `gaussianReal 0 1`. -/
theorem counterexample_gaussian_tail_exp_neg_sigma_sq :
    ¬ ∃ C > (0 : ℝ), ∀ u > (0 : ℝ),
      (gaussianReal 0 1).real {x : ℝ | u < |x|} ≤ C * Real.exp (-1 * u ^ 2) := by
  rintro ⟨C, _, hbound⟩
  let c₀ : ℝ := (√(2 * Real.pi))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
  let u : ℝ := max 6 (C / c₀ + 2)
  have hu6 : 6 ≤ u := le_max_left _ _; have huC : C / c₀ + 2 ≤ u := le_max_right _ _
  let I : Set ℝ := Set.Icc (u + 1) (u + 2)
  have hI_sub : I ⊆ {x : ℝ | u < |x|} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, abs_of_pos (by linarith [hx.1] : 0 < x)]; linarith [hx.1]
  have hint_nn : 0 ≤ ∫ x in I, gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg 0 1 x
  have hreal_eq : (gaussianReal 0 1).real I = ∫ x in I, gaussianPDFReal 0 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero I, ENNReal.toReal_ofReal hint_nn]
  have hpt : ∀ x ∈ I, c₀ * Real.exp (-(u + 2) ^ 2 / 2) ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])) hc₀_pos.le
  have hvol_I : volume I = 1 := by
    rw [Real.volume_Icc, show (u + 2) - (u + 1) = 1 by ring, ENNReal.ofReal_one]
  have hvol_real : volume.real I = 1 := by simp [Measure.real, hvol_I]
  have hge := setIntegral_ge_of_const_le measurableSet_Icc
    (by rw [hvol_I]; exact ENNReal.one_ne_top) hpt (integrable_gaussianPDFReal 0 1).integrableOn
  rw [hvol_real, one_smul] at hge
  have hineq := (hge.trans (hreal_eq ▸ measureReal_mono hI_sub (measure_ne_top _ _))).trans
    (hbound u (by linarith))
  have hmul := mul_le_mul_of_nonneg_right hineq (Real.exp_pos (u ^ 2)).le
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
    show -1 * u ^ 2 + u ^ 2 = 0 by ring, Real.exp_zero, mul_one] at hmul
  have hexp_ge : u - 1 ≤ Real.exp (-(u + 2) ^ 2 / 2 + u ^ 2) :=
    (show u - 1 ≤ Real.exp (u - 2) by linarith [Real.add_one_le_exp (u - 2)]).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  have h2 := mul_le_mul_of_nonneg_left (show C / c₀ + 1 ≤ u - 1 by linarith) hc₀_pos.le
  have h3 : c₀ * (C / c₀ + 1) = C + c₀ := by field_simp [hc₀_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hexp_ge hc₀_pos.le]

/-- Variance-proxy monotonicity for `HasSubgaussianMGF`. -/
theorem hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c₁ c₂ : ℝ≥0} (hle : c₁ ≤ c₂) (hX : HasSubgaussianMGF X c₁ μ) : HasSubgaussianMGF X c₂ μ := by
  exact hX.mono hle

/-- Two-sided Chernoff tail bound `μ.real {ω | u ≤ |X ω|} ≤ 2 exp(-u^2 / (2 c))`. -/
theorem measureReal_abs_ge_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |X ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * (c : ℝ))) := by
  have _ : IsFiniteMeasure μ := hX.isFiniteMeasure
  have hsub : {ω | u ≤ |X ω|} ⊆ {ω | u ≤ X ω} ∪ {ω | u ≤ -X ω} := fun _ hω ↦ by
    simpa using le_abs.mp hω
  calc μ.real {ω | u ≤ |X ω|}
      ≤ μ.real ({ω | u ≤ X ω} ∪ {ω | u ≤ -X ω}) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real {ω | u ≤ X ω} + μ.real {ω | u ≤ -X ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (2 * (c : ℝ))) + Real.exp (-u ^ 2 / (2 * (c : ℝ))) :=
        add_le_add (hX.measure_ge_le hu) (hX.neg.measure_ge_le hu)
    _ = 2 * Real.exp (-u ^ 2 / (2 * (c : ℝ))) := by ring

/-- Centered Gaussian subgaussianity and two-sided tail bound for `gaussianReal 0 v`. -/
theorem hasSubgaussianMGF_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) : HasSubgaussianMGF X v μ ∧
      ∀ u : ℝ, 0 ≤ u → μ.real {ω | u ≤ |X ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
  refine ⟨hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hX, fun _ hu ↦ ?_⟩
  exact measureReal_abs_ge_le_of_hasSubgaussianMGF
    (hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hX) hu

private lemma sinh_div_le_exp_sq_div_six {x : ℝ} (hx : x ≠ 0) :
    Real.sinh x / x ≤ Real.exp (x ^ 2 / 6) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hy : 0 < -x := neg_pos.mpr hneg
    have hdiv : Real.sinh (-x) / (-x) ≤ Real.exp ((-x) ^ 2 / 6) :=
      (div_le_iff₀ hy).mpr (by linarith [Real.sinh_le_mul_exp_sq_div_six hy.le])
    simpa [Real.sinh_neg, neg_div_neg_eq] using hdiv
  · exact absurd rfl hx
  · exact (div_le_iff₀ hpos).mpr (by linarith [Real.sinh_le_mul_exp_sq_div_six hpos.le])

/-- Optimal subgaussian variance proxy `1 / 12` for a uniform law on `[-1 / 2, 1 / 2)`. -/
theorem hasSubgaussianMGF_of_isUniform_Ico_neg_half_half {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Ω → ℝ}
    (hU : MeasureTheory.pdf.IsUniform U (Set.Ico (-1 / 2 : ℝ) (1 / 2)) μ) :
    HasSubgaussianMGF U (1 / 12 : ℝ≥0) μ := by
  refine (HasSubgaussianMGF.id_map_iff hU.aemeasurable).mp ?_
  have hvol : volume (Set.Ico (-1 / 2 : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Ico, show (1 / 2 : ℝ) - (-1 / 2) = 1 by ring, ENNReal.ofReal_one]
  rw [hU.map_eq, ProbabilityTheory.cond, hvol, inv_one, one_smul, restrict_Ico_eq_restrict_Ioc]
  refine ⟨fun t ↦ ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self, fun t ↦ ?_⟩
  rw [mgf]; simp only [id_eq]
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  by_cases ht : t = 0
  · subst ht; simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun y : ℝ ↦ Real.exp (t * y) / t) (Real.exp (t * x)) x := fun x _ ↦ by
      have hd := ((Real.hasDerivAt_exp (t * x)).comp x ((hasDerivAt_id x).const_mul t)).div_const t
      rwa [show Real.exp (t * x) * (t * 1) / t = Real.exp (t * x) by field_simp [ht]] at hd
    have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (t * x)) volume (-1 / 2) (1 / 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show Real.exp (t * (1 / 2)) / t - Real.exp (t * (-1 / 2)) / t =
        Real.sinh (t / 2) / (t / 2) by
        rw [Real.sinh_eq, show t * (1 / 2 : ℝ) = t / 2 by ring,
          show t * (-1 / 2 : ℝ) = -(t / 2) by ring]; field_simp [ht]]
    exact (sinh_div_le_exp_sq_div_six (div_ne_zero ht two_ne_zero)).trans
      (Real.exp_le_exp.mpr (by push_cast; linarith))

/-! ### 2. Subgaussian Linear Forms with Deterministic or Independent Bounded Weights -/

private lemma hasSubgaussianMGF_add_of_indepFun_pair_finite_range {Ω E α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] {μ : Measure Ω} {X : Ω → ℝ} {W : Ω → α} {Y : Ω → E} {cX cY : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ) (hW : AEMeasurable W μ)
    (hindep : IndepFun (fun ω ↦ (X ω, W ω)) Y μ) (Φ : α → E → ℝ)
    (hΦ_meas : ∀ a : α, Measurable (Φ a))
    (hΦ_sub : ∀ a : α, HasSubgaussianMGF (fun ω ↦ Φ a (Y ω)) cY μ) :
    HasSubgaussianMGF (fun ω ↦ X ω + Φ (W ω) (Y ω)) (cX + cY) μ := by
  cases nonempty_fintype α
  let ind : α → α → ℝ := fun a x ↦ Set.indicator {a} (fun _ ↦ (1 : ℝ)) x
  have hind_meas : ∀ a : α, Measurable (ind a) :=
    fun a ↦ measurable_const.indicator (measurableSet_singleton a)
  have hind_nonneg : ∀ a x : α, 0 ≤ ind a x :=
    fun a x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hind_le_one : ∀ a x : α, |ind a x| ≤ 1 := fun a x ↦ by by_cases h : x = a <;> simp [ind, h]
  have hind_sum : ∀ x : α, ∑ a : α, ind a x = 1 := fun x ↦ by
    rw [Fintype.sum_eq_single x fun a hne ↦ by simp [ind, hne.symm]]; simp [ind]
  have hdecomp : ∀ (t : ℝ) (ω : Ω), Real.exp (t * (X ω + Φ (W ω) (Y ω))) =
      ∑ a : α, (ind a (W ω) * Real.exp (t * X ω)) * Real.exp (t * Φ a (Y ω)) := fun t ω ↦ by
    rw [Fintype.sum_eq_single (W ω) fun a hne ↦ by simp [ind, hne.symm]]
    simp only [ind, Set.mem_singleton_iff, Set.indicator_of_mem, one_mul, mul_add, Real.exp_add]
  have hterm_int : ∀ (t : ℝ) (a : α), Integrable (fun ω ↦ ind a (W ω) * Real.exp (t * X ω)) μ ∧
      Integrable (fun ω ↦ (ind a (W ω) * Real.exp (t * X ω)) * Real.exp (t * Φ a (Y ω))) μ ∧
      IndepFun (fun ω ↦ ind a (W ω) * Real.exp (t * X ω))
        (fun ω ↦ Real.exp (t * Φ a (Y ω))) μ := fun t a ↦ by
    have hf_meas : Measurable (fun p : ℝ × α ↦ ind a p.2 * Real.exp (t * p.1)) :=
      ((hind_meas a).comp measurable_snd).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_fst))
    have hg_meas : Measurable (fun y : E ↦ Real.exp (t * Φ a y)) :=
      Real.measurable_exp.comp (measurable_const.mul (hΦ_meas a))
    have hind_a := hindep.comp hf_meas hg_meas
    have hf_int : Integrable (fun ω ↦ ind a (W ω) * Real.exp (t * X ω)) μ := by
      refine (hX.integrable_exp_mul t).mono'
        (hf_meas.comp_aemeasurable (hX.aemeasurable.prodMk hW)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hind_le_one a (W ω))
    exact ⟨hf_int, hind_a.integrable_mul hf_int ((hΦ_sub a).integrable_exp_mul t), hind_a⟩
  refine ⟨fun t ↦ (integrable_finsetSum Finset.univ fun a _ ↦ (hterm_int t a).2.1).congr
    (ae_of_all _ fun ω ↦ (hdecomp t ω).symm), fun t ↦ ?_⟩
  rw [mgf]; simp_rw [hdecomp t]; rw [integral_finsetSum Finset.univ fun a _ ↦ (hterm_int t a).2.1]
  calc ∑ a : α, ∫ ω, (ind a (W ω) * Real.exp (t * X ω)) * Real.exp (t * Φ a (Y ω)) ∂μ
      = ∑ a : α, (∫ ω, ind a (W ω) * Real.exp (t * X ω) ∂μ) *
          (∫ ω, Real.exp (t * Φ a (Y ω)) ∂μ) := Finset.sum_congr rfl fun a _ ↦
        (hterm_int t a).2.2.integral_mul_eq_mul_integral (hterm_int t a).1.aestronglyMeasurable
          ((hΦ_sub a).integrable_exp_mul t).aestronglyMeasurable
    _ ≤ ∑ a : α, (∫ ω, ind a (W ω) * Real.exp (t * X ω) ∂μ) * Real.exp ((cY : ℝ) * t ^ 2 / 2) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ((hΦ_sub a).mgf_le t)
          (integral_nonneg fun ω ↦ mul_nonneg (hind_nonneg a (W ω)) (Real.exp_pos _).le)
    _ = (∫ ω, Real.exp (t * X ω) ∂μ) * Real.exp ((cY : ℝ) * t ^ 2 / 2) := by
        rw [← Finset.sum_mul, ← integral_finsetSum Finset.univ fun a _ ↦ (hterm_int t a).1]
        congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; rw [← Finset.sum_mul, hind_sum (W ω), one_mul]
    _ ≤ Real.exp ((cX : ℝ) * t ^ 2 / 2) * Real.exp ((cY : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (hX.mgf_le t) (Real.exp_pos _).le
    _ = Real.exp (((cX + cY : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Subgaussian variance proxy `|ι| * B^2 * c` for deterministic integer weights `|w i| ≤ B`. -/
theorem hasSubgaussianMGF_sum_int_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {e : ι → Ω → ℝ} {c : ℝ≥0} (B : ℕ) (he_indep : iIndepFun e μ)
    (he_sub : ∀ i : ι, HasSubgaussianMGF (e i) c μ) (w : ι → ℤ) (hw : ∀ i : ι, |w i| ≤ (B : ℤ)) :
    HasSubgaussianMGF (fun ω ↦ ∑ i : ι, (w i : ℝ) * e i ω) (Fintype.card ι * B ^ 2 * c) μ := by
  have hind_mul : iIndepFun (fun i ω ↦ (w i : ℝ) * e i ω) μ :=
    he_indep.comp (fun i x ↦ (w i : ℝ) * x) fun _ ↦ measurable_const.mul measurable_id
  refine (HasSubgaussianMGF.sum_of_iIndepFun hind_mul
    (s := Finset.univ) fun i _ ↦ (he_sub i).const_mul (w i : ℝ)).mono ?_
  rw [← NNReal.coe_le_coe]; push_cast
  calc ∑ i : ι, (w i : ℝ) ^ 2 * (c : ℝ)
      ≤ ∑ _i : ι, (B : ℝ) ^ 2 * (c : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hwi : |(w i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hw i
        rw [← sq_abs (w i : ℝ)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hwi 2) c.coe_nonneg
    _ = (Fintype.card ι : ℝ) * (B : ℝ) ^ 2 * (c : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Conditioning lemma for `X + ∑ i, w_i e_i` when `(X, w)` is independent of `e`. -/
theorem hasSubgaussianMGF_add_sum_random_int_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : Ω → ℝ} {w : Ω → ι → ℤ} {e : ι → Ω → ℝ} {cX c : ℝ≥0} (B : ℕ)
    (hX : HasSubgaussianMGF X cX μ) (hw_meas : AEMeasurable w μ)
    (hw_bound : ∀ (ω : Ω) (i : ι), |w ω i| ≤ (B : ℤ)) (he_indep : iIndepFun e μ)
    (he_sub : ∀ i : ι, HasSubgaussianMGF (e i) c μ)
    (hindep : IndepFun (fun ω ↦ (X ω, w ω)) (fun ω i ↦ e i ω) μ) :
    HasSubgaussianMGF (fun ω ↦ X ω + ∑ i : ι, (w ω i : ℝ) * e i ω)
      (cX + Fintype.card ι * B ^ 2 * c) μ := by
  let enc : ℤ → Fin (2 * B + 1) := fun z ↦
    if h : (z + B).toNat < 2 * B + 1 then ⟨(z + B).toNat, h⟩ else ⟨0, Nat.succ_pos _⟩
  let dec : Fin (2 * B + 1) → ℤ := fun k ↦ (k.val : ℤ) - (B : ℤ)
  have hdec_bound : ∀ k : Fin (2 * B + 1), |dec k| ≤ (B : ℤ) := fun k ↦ by
    have := k.isLt; rw [abs_le]; dsimp [dec]; omega
  have hdec_enc : ∀ z : ℤ, |z| ≤ (B : ℤ) → dec (enc z) = z := fun z hz ↦ by
    rw [abs_le] at hz; have hlt : (z + B).toNat < 2 * B + 1 := by omega
    simp only [enc, hlt, ↓reduceDIte, dec]; omega
  let encVec : (ι → ℤ) → (ι → Fin (2 * B + 1)) := fun f i ↦ enc (f i)
  have henc_meas : Measurable encVec := measurable_of_countable encVec
  have hindep_W := hindep.comp (measurable_fst.prodMk (henc_meas.comp measurable_snd)) measurable_id
  let Φ : (ι → Fin (2 * B + 1)) → (ι → ℝ) → ℝ := fun a y ↦ ∑ i : ι, (dec (a i) : ℝ) * y i
  have hΦ_meas : ∀ a : ι → Fin (2 * B + 1), Measurable (Φ a) :=
    fun a ↦ Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hΦ_sub : ∀ a : ι → Fin (2 * B + 1),
      HasSubgaussianMGF (fun ω ↦ Φ a (fun i ↦ e i ω)) (Fintype.card ι * B ^ 2 * c) μ := fun a ↦
    hasSubgaussianMGF_sum_int_mul B he_indep he_sub (fun i ↦ dec (a i)) fun i ↦ hdec_bound (a i)
  refine (hasSubgaussianMGF_add_of_indepFun_pair_finite_range hX
    (henc_meas.comp_aemeasurable hw_meas) hindep_W Φ hΦ_meas hΦ_sub).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [Φ, encVec]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hdec_enc (w ω i) (hw_bound ω i)]

/-- Subgaussian variance proxy `|ι| * B^2 * c` for `∑ i, w_i e_i` with `w` independent of `e`. -/
theorem hasSubgaussianMGF_sum_random_int_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ι → ℤ} {e : ι → Ω → ℝ} {c : ℝ≥0} (B : ℕ)
    (hw_meas : AEMeasurable w μ) (hw_bound : ∀ (ω : Ω) (i : ι), |w ω i| ≤ (B : ℤ))
    (he_indep : iIndepFun e μ) (he_sub : ∀ i : ι, HasSubgaussianMGF (e i) c μ)
    (hindep : IndepFun w (fun ω i ↦ e i ω) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i : ι, (w ω i : ℝ) * e i ω) (Fintype.card ι * B ^ 2 * c) μ := by
  have hadd := hasSubgaussianMGF_add_sum_random_int_mul B HasSubgaussianMGF.fun_zero hw_meas
    hw_bound he_indep he_sub (hindep.comp (measurable_const.prodMk measurable_id) measurable_id)
  rw [zero_add] at hadd; exact hadd.congr (ae_of_all _ fun _ ↦ zero_add _)

/-! ### 3. `RLWE` Vectors, Plaintext Matrix Action, and `stdBootRingMatrix` Error Propagation -/

private lemma countable_zmod : ∀ Q : ℕ, Countable (ZMod Q)
  | 0 => by change Countable ℤ; infer_instance
  | _ + 1 => inferInstance

private lemma negacyclicCoeff_gen_pow_of_lt_two_mul {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    {s : ℕ} (hs : s < 2 * N) (m : Fin N) : negacyclicCoeff hN ((negacyclicGen R N) ^ s) m =
      if s = (m : ℕ) then 1 else if s = (m : ℕ) + N then -1 else 0 := by
  have hm_lt : (m : ℕ) < N := m.isLt
  by_cases hlt : s < N
  · rw [show (negacyclicGen R N) ^ s = (negacyclicGen R N) ^ ((⟨s, hlt⟩ : Fin N) : ℕ) from rfl,
      negacyclicCoeff_gen_pow hN]
    simp [Fin.ext_iff, show s ≠ (m : ℕ) + N by omega]
  · have hlt' : s - N < N := by omega
    have hsplit : s = (s - N) + N := by omega
    rw [hsplit, negacyclicGen_pow_add_dim, negacyclicCoeff_neg, show (negacyclicGen R N) ^ (s - N) =
      (negacyclicGen R N) ^ ((⟨s - N, hlt'⟩ : Fin N) : ℕ) from rfl,
      negacyclicCoeff_gen_pow hN, ← hsplit]
    simp only [Fin.ext_iff, show (s - N = (m : ℕ)) ↔ (s = (m : ℕ) + N) by omega,
      show s ≠ (m : ℕ) by omega, ↓reduceIte]
    split_ifs <;> simp

private lemma negacyclicCoeff_sum_smul_gen_pow_add {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (f : Fin N → R) {c : ℕ} (hc : c ≤ N) (m : Fin N) :
    negacyclicCoeff hN (∑ j : Fin N, f j • (negacyclicGen R N) ^ ((j : ℕ) + c)) m =
      if hcm : c ≤ (m : ℕ) then f ⟨(m : ℕ) - c, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
      else -f ⟨N + (m : ℕ) - c, by have := m.isLt; omega⟩ := by
  rw [negacyclicCoeff_sum]; have hm_lt := m.isLt
  let j₀ : Fin N := if hcm : c ≤ (m : ℕ) then
    ⟨(m : ℕ) - c, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ else ⟨N + (m : ℕ) - c, by omega⟩
  rw [Fintype.sum_eq_single j₀]
  · by_cases hcm : c ≤ (m : ℕ)
    · simp only [j₀, hcm, ↓reduceDIte, negacyclicCoeff_smul]
      rw [negacyclicCoeff_gen_pow_of_lt_two_mul hN (by omega) m]
      simp [show (m : ℕ) - c + c = (m : ℕ) by omega]
    · simp only [j₀, hcm, ↓reduceDIte, negacyclicCoeff_smul]
      rw [negacyclicCoeff_gen_pow_of_lt_two_mul hN (by omega) m]
      simp [show N + (m : ℕ) - c + c = (m : ℕ) + N by omega, hN.ne']
  · intro j hj; have hj_lt := j.isLt
    rw [negacyclicCoeff_smul, negacyclicCoeff_gen_pow_of_lt_two_mul hN (by omega) m]
    by_cases hcm : c ≤ (m : ℕ)
    · have : (j : ℕ) ≠ (m : ℕ) - c := fun h ↦ hj (by simp [j₀, hcm, Fin.ext_iff, h])
      simp [show (j : ℕ) + c ≠ (m : ℕ) by omega, show (j : ℕ) + c ≠ (m : ℕ) + N by omega]
    · have : (j : ℕ) ≠ N + (m : ℕ) - c := fun h ↦ hj (by simp [j₀, hcm, Fin.ext_iff, h])
      simp [show (j : ℕ) + c ≠ (m : ℕ) by omega, show (j : ℕ) + c ≠ (m : ℕ) + N by omega]

/-- Coefficient permutation-and-negation formula for multiplying by `negacyclicGen R N`. -/
theorem negacyclicCoeff_gen_mul {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p : NegacyclicRing R N) (m : Fin N) : negacyclicCoeff hN (negacyclicGen R N * p) m =
      if (m : ℕ) = 0 then -negacyclicCoeff hN p ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      else negacyclicCoeff hN p ⟨(m : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ := by
  have hmul : negacyclicGen R N * p =
      ∑ k : Fin N, negacyclicCoeff hN p k • (negacyclicGen R N) ^ ((k : ℕ) + 1) := by
    conv_lhs => rw [← sum_negacyclicCoeff_smul_gen_pow hN p]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, pow_succ']
  rw [hmul, negacyclicCoeff_sum_smul_gen_pow_add hN (negacyclicCoeff hN p) hN m]
  by_cases hm0 : (m : ℕ) = 0 <;> simp [hm0, Nat.one_le_iff_ne_zero]

/-- An `r`-dimensional vector of `RLWE_{n, q}` ciphertexts. -/
abbrev RLWEVec (r n q : ℕ) : Type := Fin r → RLWECiphertext n q

/-- Equivalence between `RLWEVec r n q` and `r × 2` matrices over `NegacyclicModRing n q`. -/
def rlweVecMatrixEquiv (r n q : ℕ) :
    RLWEVec r n q ≃ Matrix (Fin r) (Fin 2) (NegacyclicModRing n q) where
  toFun v := Matrix.of fun i col ↦ if col = 0 then (v i).1 else (v i).2
  invFun M i := (M i 0, M i 1)
  left_inv v := by funext i; ext <;> simp
  right_inv M := by ext i col; fin_cases col <;> simp
@[simp] theorem rlweVecMatrixEquiv_apply_zero {r n q : ℕ} (v : RLWEVec r n q) (i : Fin r) :
    rlweVecMatrixEquiv r n q v i 0 = (v i).1 := by rfl
@[simp] theorem rlweVecMatrixEquiv_apply_one {r n q : ℕ} (v : RLWEVec r n q) (i : Fin r) :
    rlweVecMatrixEquiv r n q v i 1 = (v i).2 := by simp [rlweVecMatrixEquiv]
@[simp] theorem rlweVecMatrixEquiv_symm_apply {r n q : ℕ}
    (M : Matrix (Fin r) (Fin 2) (NegacyclicModRing n q)) (i : Fin r) :
    (rlweVecMatrixEquiv r n q).symm M i = (M i 0, M i 1) := by rfl

private abbrev RLWEVecCoeffTable (r N Q : ℕ) : Type :=
  Fin r → (Fin N → ZMod Q) × (Fin N → ZMod Q)

/-- Canonical `(a_m, b_m)_{i, m}` coefficient table of an `RLWEVec r N Q`. -/
noncomputable def rlweVecCoeff {r N : ℕ} (hN : 0 < N) {Q : ℕ} (v : RLWEVec r N Q) :
    Fin r → (Fin N → ZMod Q) × (Fin N → ZMod Q) :=
  fun i ↦ (negacyclicCoeff hN (v i).1, negacyclicCoeff hN (v i).2)
theorem rlweVecCoeff_def {r N : ℕ} (hN : 0 < N) {Q : ℕ} (v : RLWEVec r N Q) :
    rlweVecCoeff hN v = fun i ↦ (negacyclicCoeff hN (v i).1, negacyclicCoeff hN (v i).2) := by rfl
@[simp] theorem rlweVecCoeff_apply {r N : ℕ} (hN : 0 < N) {Q : ℕ} (v : RLWEVec r N Q) (i : Fin r) :
    rlweVecCoeff hN v i = (negacyclicCoeff hN (v i).1, negacyclicCoeff hN (v i).2) := by rfl

private noncomputable def rlweVecOfCoeff {r N Q : ℕ} (c : RLWEVecCoeffTable r N Q) :
    RLWEVec r N Q := fun i ↦ (∑ m : Fin N, (c i).1 m • (negacyclicGen (ZMod Q) N) ^ (m : ℕ),
  ∑ m : Fin N, (c i).2 m • (negacyclicGen (ZMod Q) N) ^ (m : ℕ))
private lemma rlweVecOfCoeff_rlweVecCoeff {r N : ℕ} (hN : 0 < N) {Q : ℕ} (v : RLWEVec r N Q) :
    rlweVecOfCoeff (rlweVecCoeff hN v) = v := by
  funext i; exact Prod.ext (sum_negacyclicCoeff_smul_gen_pow hN (v i).1)
    (sum_negacyclicCoeff_smul_gen_pow hN (v i).2)

/-- Componentwise `RLWE` phase vector `(rlwePhase s (v_i))_{i ∈ Fin r}`. -/
noncomputable def rlweVecPhase {r n q : ℕ} (s : NegacyclicModRing n q) (v : RLWEVec r n q) :
    Fin r → NegacyclicModRing n q := fun i ↦ rlwePhase s (v i)
theorem rlweVecPhase_def {r n q : ℕ} (s : NegacyclicModRing n q) (v : RLWEVec r n q) :
    rlweVecPhase s v = fun i ↦ rlwePhase s (v i) := by rfl
@[simp] theorem rlweVecPhase_apply {r n q : ℕ} (s : NegacyclicModRing n q) (v : RLWEVec r n q)
    (i : Fin r) : rlweVecPhase s v i = rlwePhase s (v i) := by rfl
@[simp] theorem rlwePhase_add {n q : ℕ} (s : NegacyclicModRing n q) (ct₁ ct₂ : RLWECiphertext n q) :
    rlwePhase s (ct₁ + ct₂) = rlwePhase s ct₁ + rlwePhase s ct₂ := by
  simp only [rlwePhase_def, Prod.fst_add, Prod.snd_add]; ring
@[simp] theorem rlwePhase_sub {n q : ℕ} (s : NegacyclicModRing n q) (ct₁ ct₂ : RLWECiphertext n q) :
    rlwePhase s (ct₁ - ct₂) = rlwePhase s ct₁ - rlwePhase s ct₂ := by
  simp only [rlwePhase_def, Prod.fst_sub, Prod.snd_sub]; ring
@[simp] theorem rlweVecPhase_add {r n q : ℕ} (s : NegacyclicModRing n q) (v₁ v₂ : RLWEVec r n q) :
    rlweVecPhase s (v₁ + v₂) = rlweVecPhase s v₁ + rlweVecPhase s v₂ := by
  funext i; exact rlwePhase_add s (v₁ i) (v₂ i)
@[simp] theorem rlweVecPhase_sub {r n q : ℕ} (s : NegacyclicModRing n q) (v₁ v₂ : RLWEVec r n q) :
    rlweVecPhase s (v₁ - v₂) = rlweVecPhase s v₁ - rlweVecPhase s v₂ := by
  funext i; exact rlwePhase_sub s (v₁ i) (v₂ i)

/-- Componentwise `RLWE` encryption relation on an `r`-dimensional ciphertext vector. -/
def IsRLWEVecEncryption {r n : ℕ} (hn : 0 < n) {q t : ℕ} (s : NegacyclicModRing n q)
    (v : RLWEVec r n q) (m : Fin r → NegacyclicModRing n t) (e : Fin r → NegacyclicModRing n q) :
    Prop := ∀ i : Fin r, IsRLWEEncryption hn s (v i) (m i) (e i)
theorem isRLWEVecEncryption_def {r n : ℕ} (hn : 0 < n) {q t : ℕ} (s : NegacyclicModRing n q)
    (v : RLWEVec r n q) (m : Fin r → NegacyclicModRing n t) (e : Fin r → NegacyclicModRing n q) :
    IsRLWEVecEncryption hn s v m e = ∀ i : Fin r, IsRLWEEncryption hn s (v i) (m i) (e i) := by rfl
@[simp] theorem isRLWEVecEncryption_iff {r n : ℕ} {hn : 0 < n} {q t : ℕ} {s : NegacyclicModRing n q}
    {v : RLWEVec r n q} {m : Fin r → NegacyclicModRing n t} {e : Fin r → NegacyclicModRing n q} :
    IsRLWEVecEncryption hn s v m e ↔ ∀ i : Fin r, IsRLWEEncryption hn s (v i) (m i) (e i) := by rfl

/-- Left action of an `r × r` plaintext polynomial matrix on an `RLWEVec r n q`. -/
noncomputable def rlweVecMulPlainMatrix {r n q : ℕ}
    (M : Matrix (Fin r) (Fin r) (NegacyclicModRing n q)) (v : RLWEVec r n q) : RLWEVec r n q :=
  fun i ↦ (∑ j : Fin r, M i j * (v j).1, ∑ j : Fin r, M i j * (v j).2)
theorem rlweVecMulPlainMatrix_def {r n q : ℕ}
    (M : Matrix (Fin r) (Fin r) (NegacyclicModRing n q)) (v : RLWEVec r n q) :
    rlweVecMulPlainMatrix M v =
      fun i ↦ (∑ j : Fin r, M i j * (v j).1, ∑ j : Fin r, M i j * (v j).2) := by rfl
@[simp] theorem rlweVecMulPlainMatrix_apply {r n q : ℕ}
    (M : Matrix (Fin r) (Fin r) (NegacyclicModRing n q)) (v : RLWEVec r n q) (i : Fin r) :
    rlweVecMulPlainMatrix M v i =
      (∑ j : Fin r, M i j * (v j).1, ∑ j : Fin r, M i j * (v j).2) := by rfl

/-- Matrix-product compatibility of `rlweVecMulPlainMatrix` under `rlweVecMatrixEquiv`. -/
theorem rlweVecMatrixEquiv_rlweVecMulPlainMatrix {r n q : ℕ}
    (M : Matrix (Fin r) (Fin r) (NegacyclicModRing n q)) (v : RLWEVec r n q) :
    rlweVecMatrixEquiv r n q (rlweVecMulPlainMatrix M v) = M * rlweVecMatrixEquiv r n q v := by
  ext i col; fin_cases col <;> simp [Matrix.mul_apply, rlweVecMatrixEquiv]

/-- Multiplying an `RLWEVec` by a plaintext matrix `M` multiplies its phase vector by `M`. -/
theorem rlweVecPhase_rlweVecMulPlainMatrix {r n q : ℕ} (s : NegacyclicModRing n q)
    (M : Matrix (Fin r) (Fin r) (NegacyclicModRing n q)) (v : RLWEVec r n q) :
    rlweVecPhase s (rlweVecMulPlainMatrix M v) = M.mulVec (rlweVecPhase s v) := by
  funext i; simp only [rlweVecPhase_apply, rlweVecMulPlainMatrix_apply, rlwePhase_def,
    Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Single-step action of `stdBootRingMatrix R N r` on a vector over `NegacyclicRing R N`. -/
theorem stdBootRingMatrix_mulVec_apply {R : Type*} [CommRing R] {N r : ℕ}
    (V : Fin r → NegacyclicRing R N) (i : Fin r) : ((stdBootRingMatrix R N r).mulVec V) i =
      (if (i : ℕ) = 0 then negacyclicGen R N else 1) * V (cyclicPredPerm r i) := by
  simp only [Matrix.mulVec, dotProduct, stdBootRingMatrix_apply]
  rw [Fintype.sum_eq_single (cyclicPredPerm r i) fun j hj ↦ by simp [hj.symm]]; simp

@[simp] theorem map_negacyclicModHom_stdBootRingMatrix (N Q r : ℕ) :
    (stdBootRingMatrix ℤ N r).map (negacyclicModHom N Q) = stdBootRingMatrix (ZMod Q) N r := by
  ext i j; simp only [Matrix.map_apply, stdBootRingMatrix_apply]; split_ifs <;> simp

/-- Modular reduction `negacyclicModHom N Q` commutes with powers of `stdBootRingMatrix`. -/
theorem negacyclicModHom_stdBootRingMatrix_pow_mulVec {N Q r : ℕ} (c : ℕ)
    (E : Fin r → NegacyclicIntRing N) (i : Fin r) :
    negacyclicModHom N Q (((stdBootRingMatrix ℤ N r ^ c).mulVec E) i) =
      ((stdBootRingMatrix (ZMod Q) N r ^ c).mulVec (fun j ↦ negacyclicModHom N Q (E j))) i := by
  have hpow : (negacyclicModHom N Q).mapMatrix (stdBootRingMatrix ℤ N r ^ c) =
      stdBootRingMatrix (ZMod Q) N r ^ c := by rw [map_pow]; simp
  rw [← hpow]; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Multiplying a lifted integer error vector by `stdBootRingMatrix ℤ N r ^ c` preserves `β_sq`. -/
theorem hasSubgaussianMGF_stdBootRingMatrix_pow_mulVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N r : ℕ} (hN : 0 < N) (c : ℕ) {E : Ω → Fin r → NegacyclicIntRing N}
    {β_sq : ℝ≥0} (hE : ∀ (j : Fin r) (k : Fin N),
      HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (E ω j) k : ℤ) : ℝ)) β_sq μ) :
    ∀ (i : Fin r) (m : Fin N), HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN
        (((stdBootRingMatrix ℤ N r ^ c).mulVec (E ω)) i) m : ℤ) : ℝ)) β_sq μ := by
  induction c with
  | zero => intro i m; simpa using hE i m
  | succ c ih =>
    intro i m
    have hstep : ∀ ω : Ω, ((stdBootRingMatrix ℤ N r ^ (c + 1)).mulVec (E ω)) i =
        ((stdBootRingMatrix ℤ N r).mulVec ((stdBootRingMatrix ℤ N r ^ c).mulVec (E ω))) i :=
      fun ω ↦ by rw [pow_succ', ← Matrix.mulVec_mulVec]
    by_cases hi0 : (i : ℕ) = 0
    · by_cases hm0 : (m : ℕ) = 0
      · refine (ih (cyclicPredPerm r i) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).neg.congr
          (ae_of_all _ fun ω ↦ ?_)
        simp [hstep ω, stdBootRingMatrix_mulVec_apply, hi0, negacyclicCoeff_gen_mul hN, hm0]
      · refine (ih (cyclicPredPerm r i)
          ⟨(m : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩).congr (ae_of_all _ fun ω ↦ ?_)
        simp [hstep ω, stdBootRingMatrix_mulVec_apply, hi0, negacyclicCoeff_gen_mul hN, hm0]
    · refine (ih (cyclicPredPerm r i) m).congr (ae_of_all _ fun ω ↦ ?_)
      simp [hstep ω, stdBootRingMatrix_mulVec_apply, hi0]

/-! ### 4. Componentwise `RLWEVec × RGSW` External Product and Subgaussian Error Growth -/

/-- Componentwise external product of an `RLWEVec r N Q` with an `RGSWCiphertext N Q l_B`. -/
noncomputable def rlweVecMulRGSW {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ}
    (v : RLWEVec r N Q) (C : RGSWCiphertext N Q l_B) : RLWEVec r N Q :=
  fun i ↦ rlweMulRGSW hN B l_B (v i) C
theorem rlweVecMulRGSW_def {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ}
    (v : RLWEVec r N Q) (C : RGSWCiphertext N Q l_B) :
    rlweVecMulRGSW hN B l_B v C = fun i ↦ rlweMulRGSW hN B l_B (v i) C := by rfl
@[simp] theorem rlweVecMulRGSW_apply {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ}
    (v : RLWEVec r N Q) (C : RGSWCiphertext N Q l_B) (i : Fin r) :
    rlweVecMulRGSW hN B l_B v C i = rlweMulRGSW hN B l_B (v i) C := by rfl

/-- Exact phase propagation for componentwise `rlweVecMulRGSW` with lifted `RGSW` error `eC`. -/
theorem rlweVecPhase_rlweVecMulRGSW {r N B l_B Q : ℕ} (hN : 0 < N) (hB : 0 < B) (hQ : 0 < Q)
    (hlen : Q ≤ B ^ l_B) (z mC : NegacyclicModRing N Q) (v : RLWEVec r N Q)
    (C : RGSWCiphertext N Q l_B) (eC : Fin (2 * l_B) → NegacyclicIntRing N)
    (hC : IsRGSWEncryption B l_B z C mC (fun row ↦ negacyclicModHom N Q (eC row))) (i : Fin r) :
    rlweVecPhase z (rlweVecMulRGSW hN B l_B v C) i = mC * rlweVecPhase z v i +
      negacyclicModHom N Q
        (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B (v i) row * eC row) := by
  rw [rlweVecPhase_apply, rlweVecMulRGSW_apply,
    rlwePhase_rlweMulRGSW hN hB hQ hlen z mC (v i) C _ hC, map_sum]
  simp only [map_mul]; rfl

/-- Signed negacyclic Toeplitz weight satisfying `(p * e)_m = ∑_k w_{m, k}(p) e_k`. -/
noncomputable def negacyclicMulWeight {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p : NegacyclicRing R N) (m k : Fin N) : R :=
  if _ : (k : ℕ) ≤ (m : ℕ) then
    negacyclicCoeff hN p ⟨(m : ℕ) - (k : ℕ), lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
  else -negacyclicCoeff hN p ⟨N + (m : ℕ) - (k : ℕ), by have := k.isLt; have := m.isLt; omega⟩
theorem negacyclicMulWeight_def {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p : NegacyclicRing R N) (m k : Fin N) : negacyclicMulWeight hN p m k =
      if _ : (k : ℕ) ≤ (m : ℕ) then
        negacyclicCoeff hN p ⟨(m : ℕ) - (k : ℕ), lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
      else -negacyclicCoeff hN p
        ⟨N + (m : ℕ) - (k : ℕ), by have := k.isLt; have := m.isLt; omega⟩ := by rfl

/-- Exact coefficient expansion `(p * e)_m = ∑_k negacyclicMulWeight hN p m k * e_k`. -/
theorem negacyclicCoeff_mul_eq_sum_weight {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p e : NegacyclicRing R N) (m : Fin N) : negacyclicCoeff hN (p * e) m =
      ∑ k : Fin N, negacyclicMulWeight hN p m k * negacyclicCoeff hN e k := by
  have hprod : p * e = ∑ k : Fin N, ∑ j : Fin N, (negacyclicCoeff hN p j * negacyclicCoeff hN e k) •
      (negacyclicGen R N) ^ ((j : ℕ) + (k : ℕ)) := by
    conv_lhs =>
      rw [← sum_negacyclicCoeff_smul_gen_pow hN p, ← sum_negacyclicCoeff_smul_gen_pow hN e]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  rw [hprod, negacyclicCoeff_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [negacyclicCoeff_sum_smul_gen_pow_add hN
      (fun j ↦ negacyclicCoeff hN p j * negacyclicCoeff hN e k) k.isLt.le m,
    negacyclicMulWeight_def]
  split_ifs <;> ring

/-- Entrywise bound `|negacyclicMulWeight hN p m k| ≤ B` when `|negacyclicCoeff hN p j| ≤ B`. -/
theorem abs_negacyclicMulWeight_le {N B : ℕ} (hN : 0 < N) {p : NegacyclicIntRing N}
    (hp : ∀ j : Fin N, |negacyclicCoeff hN p j| ≤ (B : ℤ)) (m k : Fin N) :
    |negacyclicMulWeight hN p m k| ≤ (B : ℤ) := by
  rw [negacyclicMulWeight_def]; split_ifs
  · exact hp _
  · rw [abs_neg]; exact hp _

/-- Every polynomial coefficient of `rlweDigitDecomp hN B l_B ct row` lies in `[-B, B]`. -/
theorem abs_negacyclicCoeff_rlweDigitDecomp_le {N B l_B Q : ℕ} (hN : 0 < N) (hB : 0 < B)
    (ct : RLWECiphertext N Q) (row : Fin (2 * l_B)) (m : Fin N) :
    |negacyclicCoeff hN (rlweDigitDecomp hN B l_B ct row) m| ≤ (B : ℤ) := by
  have hpoly : ∀ (a : NegacyclicModRing N Q) (j : Fin l_B),
      |negacyclicCoeff hN (polyDigitDecomp hN B l_B a j) m| ≤ (B : ℤ) := fun a j ↦ by
    rw [polyDigitDecomp_def, negacyclicCoeff_sum,
      Fintype.sum_eq_single m fun i him ↦ by
        rw [negacyclicCoeff_smul, negacyclicCoeff_gen_pow hN]; simp [him],
      negacyclicCoeff_smul, negacyclicCoeff_gen_pow hN]
    simp only [↓reduceIte, mul_one, Nat.abs_cast]
    exact Int.ofNat_le.mpr (digitDecomp_lt hB (negacyclicCoeff hN a m) j).le
  rw [rlweDigitDecomp_def]; split_ifs <;> exact hpoly _ _

/-- External-product subgaussian variance proxy `β_sq + 2 * N * l_B * B^2 * σ_sq`. -/
theorem hasSubgaussianMGF_rlweVecMulRGSW_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r N B l_B Q : ℕ} (hN : 0 < N) (hB : 0 < B) {v : Ω → RLWEVec r N Q}
    {E : Ω → Fin r → NegacyclicIntRing N} {eC : Ω → Fin (2 * l_B) → NegacyclicIntRing N}
    {β_sq σ_sq : ℝ≥0} (hv : AEMeasurable (fun ω ↦ rlweVecCoeff hN (v ω)) μ)
    (hE : ∀ (j : Fin r) (k : Fin N),
      HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (E ω j) k : ℤ) : ℝ)) β_sq μ)
    (heC_indep : iIndepFun
      (fun (p : Fin (2 * l_B) × Fin N) ω ↦ ((negacyclicCoeff hN (eC ω p.1) p.2 : ℤ) : ℝ)) μ)
    (heC_sub : ∀ (row : Fin (2 * l_B)) (k : Fin N),
      HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (eC ω row) k : ℤ) : ℝ)) σ_sq μ)
    (hindep : IndepFun
      (fun ω ↦ (rlweVecCoeff hN (v ω), fun (j : Fin r) (k : Fin N) ↦ negacyclicCoeff hN (E ω j) k))
      (fun ω (p : Fin (2 * l_B) × Fin N) ↦ ((negacyclicCoeff hN (eC ω p.1) p.2 : ℤ) : ℝ)) μ)
    (i : Fin r) (m : Fin N) :
    HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (E ω i + ∑ row : Fin (2 * l_B),
        rlweDigitDecomp hN B l_B (v ω i) row * eC ω row) m : ℤ) : ℝ))
      (β_sq + 2 * N * l_B * B ^ 2 * σ_sq) μ := by
  have : Countable (ZMod Q) := countable_zmod Q
  let wDet : RLWEVecCoeffTable r N Q → Fin (2 * l_B) × Fin N → ℤ :=
    fun c p ↦ negacyclicMulWeight hN (rlweDigitDecomp hN B l_B (rlweVecOfCoeff c i) p.1) m p.2
  let w : Ω → Fin (2 * l_B) × Fin N → ℤ := fun ω ↦ wDet (rlweVecCoeff hN (v ω))
  have hw_eq : ∀ (ω : Ω) (p : Fin (2 * l_B) × Fin N),
      w ω p = negacyclicMulWeight hN (rlweDigitDecomp hN B l_B (v ω i) p.1) m p.2 :=
    fun ω p ↦ by dsimp [w, wDet]; rw [rlweVecOfCoeff_rlweVecCoeff]
  have hw_meas : AEMeasurable w μ := (Measurable.of_discrete (f := wDet)).comp_aemeasurable hv
  have hw_bound : ∀ (ω : Ω) (p : Fin (2 * l_B) × Fin N), |w ω p| ≤ (B : ℤ) := fun ω p ↦ by
    rw [hw_eq]
    exact abs_negacyclicMulWeight_le hN (abs_negacyclicCoeff_rlweDigitDecomp_le hN hB _ _) m p.2
  have hindep' : IndepFun (fun ω ↦ (((negacyclicCoeff hN (E ω i) m : ℤ) : ℝ), w ω))
      (fun ω (p : Fin (2 * l_B) × Fin N) ↦ ((negacyclicCoeff hN (eC ω p.1) p.2 : ℤ) : ℝ)) μ :=
    hindep.comp (Measurable.of_discrete (f := fun pair :
        RLWEVecCoeffTable r N Q × (Fin r → Fin N → ℤ) ↦ ((pair.2 i m : ℝ), wDet pair.1)))
      measurable_id
  have hmain := hasSubgaussianMGF_add_sum_random_int_mul B (hE i m) hw_meas hw_bound
    heC_indep (fun p ↦ heC_sub p.1 p.2) hindep'
  rw [show β_sq + Fintype.card (Fin (2 * l_B) × Fin N) * B ^ 2 * σ_sq =
      β_sq + 2 * N * l_B * B ^ 2 * σ_sq by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring] at hmain
  refine hmain.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only; simp_rw [hw_eq ω, Fintype.sum_prod_type]
  rw [negacyclicCoeff_add, negacyclicCoeff_sum, Int.cast_add, Int.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun row _ ↦ ?_
  rw [negacyclicCoeff_mul_eq_sum_weight hN, Int.cast_sum]; simp only [Int.cast_mul]

/-! ### 5. Homomorphic Ternary `CMux` on `RLWEVec` and Subgaussian Error Bound -/

/-- Homomorphic ternary `CMux` on `RLWEVec r N Q` using `RGSW` selectors `Cpos` and `Cneg`. -/
noncomputable def rlweVecCMux {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ}
    (Cpos Cneg : RGSWCiphertext N Q l_B) (c₁ c₀ cneg₁ : RLWEVec r N Q) : RLWEVec r N Q :=
  c₀ + rlweVecMulRGSW hN B l_B (c₁ - c₀) Cpos + rlweVecMulRGSW hN B l_B (cneg₁ - c₀) Cneg
theorem rlweVecCMux_def {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ}
    (Cpos Cneg : RGSWCiphertext N Q l_B) (c₁ c₀ cneg₁ : RLWEVec r N Q) :
    rlweVecCMux hN B l_B Cpos Cneg c₁ c₀ cneg₁ =
      c₀ + rlweVecMulRGSW hN B l_B (c₁ - c₀) Cpos +
        rlweVecMulRGSW hN B l_B (cneg₁ - c₀) Cneg := by rfl
@[simp] theorem rlweVecCMux_apply {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ}
    (Cpos Cneg : RGSWCiphertext N Q l_B) (c₁ c₀ cneg₁ : RLWEVec r N Q) (i : Fin r) :
    rlweVecCMux hN B l_B Cpos Cneg c₁ c₀ cneg₁ i =
      c₀ i + rlweMulRGSW hN B l_B (c₁ i - c₀ i) Cpos +
        rlweMulRGSW hN B l_B (cneg₁ i - c₀ i) Cneg := by rfl

/-- Lifted integer error vector `e_CMux ∈ ℛ_N^r` of homomorphic ternary `rlweVecCMux`. -/
noncomputable def rlweVecCMuxError {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ} (d : ℤ)
    (c₁ c₀ cneg₁ : RLWEVec r N Q) (E₁ E₀ Eneg₁ : Fin r → NegacyclicIntRing N)
    (ePos eNeg : Fin (2 * l_B) → NegacyclicIntRing N) : Fin r → NegacyclicIntRing N :=
  fun i ↦ cmux (posPartTernary d) (negPartTernary d) (E₁ i) (E₀ i) (Eneg₁ i) +
    (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((c₁ - c₀) i) row * ePos row +
      ∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((cneg₁ - c₀) i) row * eNeg row)
theorem rlweVecCMuxError_def {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ} (d : ℤ)
    (c₁ c₀ cneg₁ : RLWEVec r N Q) (E₁ E₀ Eneg₁ : Fin r → NegacyclicIntRing N)
    (ePos eNeg : Fin (2 * l_B) → NegacyclicIntRing N) :
    rlweVecCMuxError hN B l_B d c₁ c₀ cneg₁ E₁ E₀ Eneg₁ ePos eNeg =
      fun i ↦ cmux (posPartTernary d) (negPartTernary d) (E₁ i) (E₀ i) (Eneg₁ i) +
        (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((c₁ - c₀) i) row * ePos row +
          ∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((cneg₁ - c₀) i) row * eNeg row) := by
  rfl
@[simp] theorem rlweVecCMuxError_apply {r N : ℕ} (hN : 0 < N) (B l_B : ℕ) {Q : ℕ} (d : ℤ)
    (c₁ c₀ cneg₁ : RLWEVec r N Q) (E₁ E₀ Eneg₁ : Fin r → NegacyclicIntRing N)
    (ePos eNeg : Fin (2 * l_B) → NegacyclicIntRing N) (i : Fin r) :
    rlweVecCMuxError hN B l_B d c₁ c₀ cneg₁ E₁ E₀ Eneg₁ ePos eNeg i =
      cmux (posPartTernary d) (negPartTernary d) (E₁ i) (E₀ i) (Eneg₁ i) +
        (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((c₁ - c₀) i) row * ePos row +
          ∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((cneg₁ - c₀) i) row * eNeg row) := by
  rfl

/-- Exact algebraic phase propagation for homomorphic ternary `rlweVecCMux` (`d ∈ {1, 0, -1}`). -/
theorem rlweVecPhase_rlweVecCMux {r N B l_B Q : ℕ} (hN : 0 < N) (hB : 0 < B) (hQ : 0 < Q)
    (hlen : Q ≤ B ^ l_B) (z : NegacyclicModRing N Q) {d : ℤ} (hd : d = 1 ∨ d = 0 ∨ d = -1)
    (Cpos Cneg : RGSWCiphertext N Q l_B) (c₁ c₀ cneg₁ : RLWEVec r N Q)
    (ePos eNeg : Fin (2 * l_B) → NegacyclicIntRing N)
    (hCpos : IsRGSWEncryption B l_B z Cpos (posPartTernary d : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos row)))
    (hCneg : IsRGSWEncryption B l_B z Cneg (negPartTernary d : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg row))) (i : Fin r) :
    rlweVecPhase z (rlweVecCMux hN B l_B Cpos Cneg c₁ c₀ cneg₁) i =
      (if d = 1 then rlweVecPhase z c₁ i
        else if d = 0 then rlweVecPhase z c₀ i else rlweVecPhase z cneg₁ i) +
        negacyclicModHom N Q
          (∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((c₁ - c₀) i) row * ePos row +
            ∑ row : Fin (2 * l_B), rlweDigitDecomp hN B l_B ((cneg₁ - c₀) i) row * eNeg row) := by
  rw [rlweVecCMux_def, rlweVecPhase_add, rlweVecPhase_add]
  simp only [Pi.add_apply, rlweVecPhase_rlweVecMulRGSW hN hB hQ hlen z _ _ _ _ hCpos,
    rlweVecPhase_rlweVecMulRGSW hN hB hQ hlen z _ _ _ _ hCneg, rlweVecPhase_sub, Pi.sub_apply,
    map_add]
  rcases hd with rfl | rfl | rfl <;> norm_num <;> ring

/-- Specialization of `rlweVecPhase_rlweVecCMux` to `stdBootRingMatrix` rotations `P(±a) v`. -/
theorem rlweVecPhase_rlweVecCMux_stdBootRingMatrix {r N B l_B Q q' : ℕ} (hN : 0 < N) (hB : 0 < B)
    (hQ : 0 < Q) (hlen : Q ≤ B ^ l_B) (z : NegacyclicModRing N Q) (a : ZMod q') {d : ℤ}
    (hd : d = 1 ∨ d = 0 ∨ d = -1) (Cpos Cneg : RGSWCiphertext N Q l_B) (v : RLWEVec r N Q)
    (m : Fin r → NegacyclicModRing N Q) (E : Fin r → NegacyclicIntRing N)
    (hv : ∀ j : Fin r, rlweVecPhase z v j = m j + negacyclicModHom N Q (E j))
    (ePos eNeg : Fin (2 * l_B) → NegacyclicIntRing N)
    (hCpos : IsRGSWEncryption B l_B z Cpos (posPartTernary d : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (ePos row)))
    (hCneg : IsRGSWEncryption B l_B z Cneg (negPartTernary d : NegacyclicModRing N Q)
      (fun row ↦ negacyclicModHom N Q (eNeg row))) (i : Fin r) :
    let c₁ := rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ (-a).val) v
    let cneg₁ := rlweVecMulPlainMatrix (stdBootRingMatrix (ZMod Q) N r ^ a.val) v
    rlweVecPhase z (rlweVecCMux hN B l_B Cpos Cneg c₁ v cneg₁) i =
      ((stdBootRingMatrix (ZMod Q) N r ^ (-(a * (d : ZMod q'))).val).mulVec m) i +
        negacyclicModHom N Q (rlweVecCMuxError hN B l_B d c₁ v cneg₁
          ((stdBootRingMatrix ℤ N r ^ (-a).val).mulVec E) E
          ((stdBootRingMatrix ℤ N r ^ a.val).mulVec E) ePos eNeg i) := by
  dsimp only
  rw [rlweVecPhase_rlweVecCMux hN hB hQ hlen z hd Cpos Cneg _ v _ ePos eNeg hCpos hCneg i,
    rlweVecCMuxError_apply, map_add, rlweVecPhase_rlweVecMulPlainMatrix,
    rlweVecPhase_rlweVecMulPlainMatrix, show rlweVecPhase z v = m + fun j ↦
      negacyclicModHom N Q (E j) from funext hv]
  rcases hd with rfl | rfl | rfl <;>
    simp [cmux_def, Matrix.mulVec_add, negacyclicModHom_stdBootRingMatrix_pow_mulVec, add_assoc]

/-- Subgaussian error bound `β_sq + 4 * N * l_B * B^2 * σ_sq` for `rlweVecCMuxError`. -/
theorem hasSubgaussianMGF_rlweVecCMuxError {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r N B l_B Q : ℕ} (hN : 0 < N) (hB : 0 < B) {d : ℤ} (hd : d = 1 ∨ d = 0 ∨ d = -1)
    {c₁ c₀ cneg₁ : Ω → RLWEVec r N Q} {E₁ E₀ Eneg₁ : Ω → Fin r → NegacyclicIntRing N}
    {ePos eNeg : Ω → Fin (2 * l_B) → NegacyclicIntRing N} {β_sq σ_sq : ℝ≥0}
    (hc : AEMeasurable
      (fun ω ↦ (rlweVecCoeff hN (c₁ ω), rlweVecCoeff hN (c₀ ω), rlweVecCoeff hN (cneg₁ ω))) μ)
    (hE₁ : ∀ (j : Fin r) (k : Fin N),
      HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (E₁ ω j) k : ℤ) : ℝ)) β_sq μ)
    (hE₀ : ∀ (j : Fin r) (k : Fin N),
      HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (E₀ ω j) k : ℤ) : ℝ)) β_sq μ)
    (hEneg₁ : ∀ (j : Fin r) (k : Fin N),
      HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (Eneg₁ ω j) k : ℤ) : ℝ)) β_sq μ)
    (he_indep : iIndepFun (fun (idx : Bool × Fin (2 * l_B) × Fin N) ω ↦
      ((negacyclicCoeff hN ((if idx.1 then ePos ω else eNeg ω) idx.2.1) idx.2.2 : ℤ) : ℝ)) μ)
    (he_sub : ∀ idx : Bool × Fin (2 * l_B) × Fin N, HasSubgaussianMGF
      (fun ω ↦ ((negacyclicCoeff hN ((if idx.1 then ePos ω else eNeg ω) idx.2.1) idx.2.2 : ℤ) : ℝ))
      σ_sq μ)
    (hindep : IndepFun
      (fun ω ↦ ((rlweVecCoeff hN (c₁ ω), rlweVecCoeff hN (c₀ ω), rlweVecCoeff hN (cneg₁ ω)),
        (fun (j : Fin r) (k : Fin N) ↦ negacyclicCoeff hN (E₁ ω j) k,
          fun (j : Fin r) (k : Fin N) ↦ negacyclicCoeff hN (E₀ ω j) k,
          fun (j : Fin r) (k : Fin N) ↦ negacyclicCoeff hN (Eneg₁ ω j) k)))
      (fun ω (idx : Bool × Fin (2 * l_B) × Fin N) ↦
        ((negacyclicCoeff hN ((if idx.1 then ePos ω else eNeg ω) idx.2.1) idx.2.2 : ℤ) : ℝ)) μ)
    (i : Fin r) (m : Fin N) :
    HasSubgaussianMGF (fun ω ↦ ((negacyclicCoeff hN (rlweVecCMuxError hN B l_B d (c₁ ω) (c₀ ω)
        (cneg₁ ω) (E₁ ω) (E₀ ω) (Eneg₁ ω) (ePos ω) (eNeg ω) i) m : ℤ) : ℝ))
      (β_sq + 4 * N * l_B * B ^ 2 * σ_sq) μ := by
  have : Countable (ZMod Q) := countable_zmod Q
  have : Countable (RLWEVecCoeffTable r N Q) := inferInstance
  have : MeasurableSingletonClass (RLWEVecCoeffTable r N Q) := inferInstance
  have : Countable (Fin r → Fin N → ℤ) := inferInstance
  have : MeasurableSingletonClass (Fin r → Fin N → ℤ) := inferInstance
  let X : Ω → ℝ := fun ω ↦ ((negacyclicCoeff hN
    (cmux (posPartTernary d) (negPartTernary d) (E₁ ω i) (E₀ ω i) (Eneg₁ ω i)) m : ℤ) : ℝ)
  have hX : HasSubgaussianMGF X β_sq μ := by
    rcases hd with rfl | rfl | rfl
    · simpa [X, cmux_def] using hE₁ i m
    · simpa [X, cmux_def] using hE₀ i m
    · simpa [X, cmux_def] using hEneg₁ i m
  let wDet : (RLWEVecCoeffTable r N Q × RLWEVecCoeffTable r N Q × RLWEVecCoeffTable r N Q) →
      Bool × Fin (2 * l_B) × Fin N → ℤ := fun ct idx ↦
    negacyclicMulWeight hN (rlweDigitDecomp hN B l_B
      ((if idx.1 then rlweVecOfCoeff ct.1 - rlweVecOfCoeff ct.2.1
        else rlweVecOfCoeff ct.2.2 - rlweVecOfCoeff ct.2.1) i) idx.2.1) m idx.2.2
  let w : Ω → Bool × Fin (2 * l_B) × Fin N → ℤ := fun ω ↦
    wDet (rlweVecCoeff hN (c₁ ω), rlweVecCoeff hN (c₀ ω), rlweVecCoeff hN (cneg₁ ω))
  have hw_eq : ∀ (ω : Ω) (idx : Bool × Fin (2 * l_B) × Fin N), w ω idx = negacyclicMulWeight hN
      (rlweDigitDecomp hN B l_B ((if idx.1 then c₁ ω - c₀ ω else cneg₁ ω - c₀ ω) i) idx.2.1)
      m idx.2.2 := fun ω idx ↦ by dsimp [w, wDet]; simp only [rlweVecOfCoeff_rlweVecCoeff]
  have hw_meas : AEMeasurable w μ := (Measurable.of_discrete (f := wDet)).comp_aemeasurable hc
  have hw_bound : ∀ (ω : Ω) (idx : Bool × Fin (2 * l_B) × Fin N), |w ω idx| ≤ (B : ℤ) :=
    fun ω idx ↦ by
      rw [hw_eq]
      exact abs_negacyclicMulWeight_le hN
        (abs_negacyclicCoeff_rlweDigitDecomp_le hN hB _ _) m idx.2.2
  let xDet : ((Fin r → Fin N → ℤ) × (Fin r → Fin N → ℤ) × (Fin r → Fin N → ℤ)) → ℝ := fun et ↦
    ((cmux (posPartTernary d) (negPartTernary d) (et.1 i m) (et.2.1 i m) (et.2.2 i m) : ℤ) : ℝ)
  have hx_eq : ∀ ω : Ω, X ω = xDet (fun j k ↦ negacyclicCoeff hN (E₁ ω j) k,
      fun j k ↦ negacyclicCoeff hN (E₀ ω j) k, fun j k ↦ negacyclicCoeff hN (Eneg₁ ω j) k) :=
    fun ω ↦ by rcases hd with rfl | rfl | rfl <;> simp [X, xDet, cmux_def]
  have hindep' : IndepFun (fun ω ↦ (X ω, w ω)) (fun ω (idx : Bool × Fin (2 * l_B) × Fin N) ↦
      ((negacyclicCoeff hN ((if idx.1 then ePos ω else eNeg ω) idx.2.1) idx.2.2 : ℤ) : ℝ)) μ := by
    convert hindep.comp (Measurable.of_discrete (f := fun p ↦ (xDet p.2, wDet p.1))) measurable_id
      using 1
    · funext ω; simp only [Function.comp_apply, hx_eq ω, w]
    · rfl
  have hmain := hasSubgaussianMGF_add_sum_random_int_mul B hX hw_meas hw_bound
    he_indep he_sub hindep'
  rw [show β_sq + Fintype.card (Bool × Fin (2 * l_B) × Fin N) * B ^ 2 * σ_sq =
      β_sq + 4 * N * l_B * B ^ 2 * σ_sq by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin]; push_cast; ring] at hmain
  refine hmain.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [X]; simp_rw [hw_eq ω, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [rlweVecCMuxError_apply, negacyclicCoeff_add, negacyclicCoeff_add, negacyclicCoeff_sum,
    negacyclicCoeff_sum, Int.cast_add, Int.cast_add, Int.cast_sum, Int.cast_sum]
  congr 1; congr 1 <;> refine Finset.sum_congr rfl fun row _ ↦ by
    rw [negacyclicCoeff_mul_eq_sum_weight hN, Int.cast_sum]; simp only [Int.cast_mul]

/-! ### 6. `LWE` KeySwitch and ModulusSwitch Subgaussian Variance Proxies -/

/-- Subgaussian variance proxy `β_sq + N * l_KS * σ_KS_sq` for `lweKeySwitch` error. -/
theorem hasSubgaussianMGF_lweKeySwitch_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N l_KS B_KS Q : ℕ} (hB_KS : 0 < B_KS) {ct : Ω → LWECiphertext N Q} {e_in : Ω → ℤ}
    {eKS : Fin N × Fin l_KS × Fin B_KS → Ω → ℤ} {β_sq σ_KS_sq : ℝ≥0} (hct : AEMeasurable ct μ)
    (he_in : HasSubgaussianMGF (fun ω ↦ (e_in ω : ℝ)) β_sq μ) (heKS_indep : iIndepFun eKS μ)
    (heKS_sub : ∀ idx : Fin N × Fin l_KS × Fin B_KS,
      HasSubgaussianMGF (fun ω ↦ (eKS idx ω : ℝ)) σ_KS_sq μ)
    (hindep : IndepFun (fun ω ↦ (e_in ω, ct ω)) (fun ω idx ↦ eKS idx ω) μ) :
    HasSubgaussianMGF (fun ω ↦ (((e_in ω - ∑ ij : Fin N × Fin l_KS,
        eKS (ij.1, ij.2, ⟨digitDecomp B_KS l_KS ((ct ω).1 ij.1) ij.2,
          digitDecomp_lt hB_KS ((ct ω).1 ij.1) ij.2⟩) ω : ℤ) : ℝ)))
      (β_sq + N * l_KS * σ_KS_sq) μ := by
  have : Countable (ZMod Q) := countable_zmod Q
  let wDet : LWECiphertext N Q → Fin N × Fin l_KS → Fin B_KS := fun c ij ↦
    ⟨digitDecomp B_KS l_KS (c.1 ij.1) ij.2, digitDecomp_lt hB_KS (c.1 ij.1) ij.2⟩
  have hindep' := hindep.comp (Measurable.of_discrete (f := fun p : ℤ × LWECiphertext N Q ↦
    ((p.1 : ℝ), wDet p.2))) measurable_id
  let Φ : (Fin N × Fin l_KS → Fin B_KS) → (Fin N × Fin l_KS × Fin B_KS → ℤ) → ℝ :=
    fun a y ↦ ∑ ij : Fin N × Fin l_KS, -(y (ij.1, ij.2, a ij) : ℝ)
  have hΦ_meas : ∀ a : Fin N × Fin l_KS → Fin B_KS, Measurable (Φ a) := fun a ↦
    Finset.measurable_sum Finset.univ fun ij _ ↦
      ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (measurable_pi_apply (ij.1, ij.2, a ij))).neg
  have hΦ_sub : ∀ a : Fin N × Fin l_KS → Fin B_KS,
      HasSubgaussianMGF (fun ω ↦ Φ a (fun idx ↦ eKS idx ω)) (N * l_KS * σ_KS_sq) μ := fun a ↦ by
    let emb : Fin N × Fin l_KS → Fin N × Fin l_KS × Fin B_KS := fun ij ↦ (ij.1, ij.2, a ij)
    have hemb : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [emb, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
    have hind_emb : iIndepFun (fun ij ω ↦ -(eKS (emb ij) ω : ℝ)) μ :=
      (heKS_indep.precomp hemb).comp (fun _ z ↦ -(z : ℝ)) (fun _ ↦ measurable_of_countable _)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind_emb
      (s := Finset.univ) fun ij _ ↦ (heKS_sub (emb ij)).neg
    rwa [show (∑ _ij : Fin N × Fin l_KS, σ_KS_sq) = N * l_KS * σ_KS_sq by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]; ext; push_cast; ring] at hsum
  refine (hasSubgaussianMGF_add_of_indepFun_pair_finite_range he_in
    ((Measurable.of_discrete (f := wDet)).comp_aemeasurable hct) hindep' Φ hΦ_meas hΦ_sub).congr
    (ae_of_all _ fun ω ↦ ?_)
  dsimp [Φ, wDet]; rw [Finset.sum_neg_distrib, Int.cast_sub, Int.cast_sum, sub_eq_add_neg]

/-- Deterministic nearest-integer rounding bound `|⌊x⌉ - x| ≤ 1 / 2` for `roundNearestRat`. -/
theorem abs_roundNearestRat_sub_le (x : ℚ) :
    |((roundNearestRat x : ℤ) : ℝ) - (x : ℝ)| ≤ 1 / 2 := by
  rw [roundNearestRat_def, abs_le]
  have h1 : (((⌊x + 1 / 2⌋ : ℤ) : ℚ) : ℝ) ≤ ((x + 1 / 2 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (Int.floor_le (x + 1 / 2))
  have h2 : ((x + 1 / 2 : ℚ) : ℝ) < ((((⌊x + 1 / 2⌋ : ℤ) : ℚ) + 1 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr (Int.lt_floor_add_one (x + 1 / 2))
  push_cast at h1 h2; constructor <;> linarith

/-- Euclidean norm identity relating `∑ i, (s i).natAbs ^ 2` to `∑ i, (s i : ℝ) ^ 2`. -/
theorem cast_sum_natAbs_sq {n : ℕ} (s : Fin n → ℤ) :
    ((∑ i : Fin n, (s i).natAbs ^ 2 : ℕ) : ℝ) = ∑ i : Fin n, (s i : ℝ) ^ 2 := by
  push_cast; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Subgaussian variance proxy `(q / Q)^2 * β_sq + (‖s‖_2^2 + 1) / 12` for `ModulusSwitch`. -/
theorem hasSubgaussianMGF_modulusSwitch_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n q Q : ℕ} (s : Fin n → ℤ) {X Ub : Ω → ℝ} {Ua : Fin n → Ω → ℝ} {β_sq : ℝ≥0}
    (hX : HasSubgaussianMGF X β_sq μ)
    (hUb : MeasureTheory.pdf.IsUniform Ub (Set.Ico (-1 / 2 : ℝ) (1 / 2)) μ)
    (hUa : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (Ua i) (Set.Ico (-1 / 2 : ℝ) (1 / 2)) μ)
    (hU_indep : iIndepFun (fun o : Option (Fin n) ↦ Option.elim o Ub Ua) μ)
    (hXU_indep : IndepFun X
      (fun ω (o : Option (Fin n)) ↦ Option.elim o (Ub ω) (fun i ↦ Ua i ω)) μ) :
    HasSubgaussianMGF
      (fun ω ↦ ((q : ℝ) / (Q : ℝ)) * X ω + (Ub ω - ∑ i : Fin n, (s i : ℝ) * Ua i ω))
      (((q : ℝ≥0) / (Q : ℝ≥0)) ^ 2 * β_sq +
        ((∑ i : Fin n, (s i).natAbs ^ 2 : ℕ) + 1 : ℝ≥0) / 12) μ := by
  have hX_scaled : HasSubgaussianMGF (fun ω ↦ ((q : ℝ) / (Q : ℝ)) * X ω)
      (((q : ℝ≥0) / (Q : ℝ≥0)) ^ 2 * β_sq) μ :=
    (hX.const_mul ((q : ℝ) / (Q : ℝ))).mono (by rw [← NNReal.coe_le_coe]; push_cast; rfl)
  let wt : Option (Fin n) → ℝ := fun o ↦ Option.elim o 1 (fun i ↦ -(s i : ℝ))
  have hU_each : ∀ o : Option (Fin n), HasSubgaussianMGF (Option.elim o Ub Ua) (1 / 12 : ℝ≥0) μ :=
    fun o ↦ Option.casesOn o (hasSubgaussianMGF_of_isUniform_Ico_neg_half_half hUb)
      fun i ↦ hasSubgaussianMGF_of_isUniform_Ico_neg_half_half (hUa i)
  have hU_wt_indep : iIndepFun (fun o ω ↦ wt o * Option.elim o Ub Ua ω) μ :=
    hU_indep.comp (fun o x ↦ wt o * x) fun _ ↦ measurable_const.mul measurable_id
  have hU_wt_each : ∀ o : Option (Fin n), HasSubgaussianMGF (fun ω ↦ wt o * Option.elim o Ub Ua ω)
      (Option.elim o (1 / 12 : ℝ≥0) (fun i ↦ (((s i).natAbs ^ 2 : ℕ) : ℝ≥0) / 12)) μ := by
    rintro (_ | i)
    · dsimp [wt]; refine ((hU_each none).const_mul 1).mono ?_
      rw [← NNReal.coe_le_coe]; change (1 : ℝ) ^ 2 * ((1 / 12 : ℝ≥0) : ℝ) ≤ _; push_cast; linarith
    · dsimp [wt]; refine ((hU_each (some i)).const_mul (-(s i : ℝ))).mono ?_
      rw [← NNReal.coe_le_coe]; change (-(s i : ℝ)) ^ 2 * ((1 / 12 : ℝ≥0) : ℝ) ≤ _
      have : ((s i).natAbs : ℝ) ^ 2 = (s i : ℝ) ^ 2 := by simp
      push_cast; linarith
  have hU_round : HasSubgaussianMGF (fun ω ↦ Ub ω - ∑ i : Fin n, (s i : ℝ) * Ua i ω)
      (((∑ i : Fin n, (s i).natAbs ^ 2 : ℕ) + 1 : ℝ≥0) / 12) μ := by
    refine ((HasSubgaussianMGF.sum_of_iIndepFun hU_wt_indep (s := Finset.univ)
      fun o _ ↦ hU_wt_each o).mono ?_).congr (ae_of_all _ fun ω ↦ ?_)
    · rw [← NNReal.coe_le_coe, Fintype.sum_option]; simp only [Option.elim_none, Option.elim_some]
      push_cast; rw [← Finset.sum_div]; linarith
    · simp only [wt, Fintype.sum_option, Option.elim_none, Option.elim_some, one_mul, neg_mul,
        Finset.sum_neg_distrib, sub_eq_add_neg]
  exact hX_scaled.add_of_indepFun hU_round (hXU_indep.comp (measurable_const.mul measurable_id)
    ((measurable_pi_apply none).sub (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply (some i)))))

end Papers.arxiv_2310_12441
