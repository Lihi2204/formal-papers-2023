module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Shuang Chen, Lianyong Qian,
   "Bell-INGARCH Model", arXiv:2311.11352, https://arxiv.org/abs/2311.11352. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2311_11352.Defs
public import TauCeti.Probability.Process.MarkovChain

/-!
# Two-Sided Non-i.i.d. Second-Order Stationary Bell-INGARCH$(p, q)$ Process on `ℤ → ℕ`

Constructs an explicit two-sided non-i.i.d. second-order stationary Bell-INGARCH$(p, q)$ count time
series on `(ℤ → ℕ, Filtration.piLE)` via Kolmogorov's projective limit extension of a two-state
Bell Markov chain (`twoStateIntensity`, `twoStateBellKernel`, `twoStateBellInvariant`,
`twoStateBellPathMeasure`), proving strict shift invariance, `IsWeaklyStationary`,
`IsGeneralBellIngarch p q`, strictly positive lag-`1` autocovariance, and non-independence of
adjacent observations for `0 < θ₀ < θ₁`.

## Main declarations

- **Two-state Bell Markov kernel and invariant distribution**:
  `twoStateIntensity`, `twoStateIntensity_def`, `twoStateIntensity_apply`, `twoStateIntensity_pos`,
  `twoStateBellKernel`, `twoStateBellKernel_def`, `twoStateBellKernel_apply`,
  `instIsMarkovKernelTwoStateBellKernel`, `twoStateWeightZero`, `twoStateWeightZero_def`,
  `twoStateWeightZero_pos`, `twoStateWeightZero_le_one`, `twoStateBellInvariant`,
  `twoStateBellInvariant_def`, `isProbabilityMeasure_twoStateBellInvariant`,
  `invariant_twoStateBellKernel`.
- **Two-sided Kolmogorov projective-limit process on `ℤ → ℕ`**:
  `twoStateBellFamily`, `isProbabilityMeasure_twoStateBellFamily`,
  `isProjectiveMeasureFamily_twoStateBellFamily`, `twoStateBellPathMeasure`,
  `twoStateBellPathMeasure_def`, `isProbabilityMeasure_twoStateBellPathMeasure`,
  `map_shift_twoStateBellPathMeasure`, `map_eval_twoStateBellPathMeasure`,
  `map_pair_twoStateBellPathMeasure`, `memLp_coord_twoStateBellPathMeasure`,
  `integral_natCast_twoStateBellInvariant`.
- **Second-order stationarity, Bell-INGARCH realization, and non-i.i.d. witness**:
  `isWeaklyStationary_twoStateBellProcess`, `isGeneralBellIngarch_twoStateBellProcess`,
  `cov_twoStateBellProcess_pos`, `not_indepFun_twoStateBellProcess`.

## Source correspondence

Corresponds to Section 3 (`main.tex`, lines 122–150):
- General Bell-INGARCH$(p, q)$ model `\label{e3.1}` (`main.tex`, lines 124–129) and existence of
  a non-trivial second-order stationary Bell-INGARCH$(p, q)$ process (`main.tex`, line 149):
  `twoStateBellPathMeasure`, `isWeaklyStationary_twoStateBellProcess`,
  `isGeneralBellIngarch_twoStateBellProcess`, `cov_twoStateBellProcess_pos`,
  `not_indepFun_twoStateBellProcess`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_11352

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

private lemma measureReal_le_one_of_prob {α : Type*} {mα : MeasurableSpace α}
    (ν : Measure[mα] α) [IsProbabilityMeasure ν] (s : Set α) : ν.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma isFiniteMeasure_withDensity_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    IsFiniteMeasure (μ.withDensity f) :=
  isFiniteMeasure_withDensity <| (lt_of_le_of_lt (lintegral_mono hf) <| by
    rw [lintegral_one]; exact measure_lt_top μ Set.univ).ne

private lemma condExp_indicator_of_forall_setLIntegral_eq {Ω : Type*} {mΩ m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {D : Set Ω} (hD : MeasurableSet[mΩ] D)
    {p : Ω → ℝ≥0∞} (hp_meas : Measurable[m] p) (hp_le : ∀ ω, p ω ≤ 1)
    (hlint : ∀ E, MeasurableSet[m] E →
      ∫⁻ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ = ∫⁻ ω in E, p ω ∂μ) :
    μ[Set.indicator D (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ] fun ω ↦ (p ω).toReal := by
  have h_trim : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hind_int : Integrable (Set.indicator D (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hD
  have hrhs_meas : Measurable[m] (fun ω ↦ (p ω).toReal) := hp_meas.ennreal_toReal
  have hrhs_int : Integrable (fun ω ↦ (p ω).toReal) μ := by
    refine Integrable.of_bound (hrhs_meas.mono hm le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hp_le ω)).trans_eq ENNReal.toReal_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hind_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) (fun E hE _ ↦ ?_)
    hrhs_meas.stronglyMeasurable.aestronglyMeasurable).symm
  have hlhs_ofReal : ENNReal.ofReal (∫ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      ∫⁻ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hind_int.restrict
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ D <;> simp [hω]
  have hrhs_ofReal : ENNReal.ofReal (∫ ω in E, (p ω).toReal ∂μ) = ∫⁻ ω in E, p ω ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hrhs_int.restrict
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun ω ↦ ENNReal.ofReal_toReal ((hp_le ω).trans_lt ENNReal.one_lt_top).ne
  have h_eq : ENNReal.ofReal (∫ ω in E, Set.indicator D (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      ENNReal.ofReal (∫ ω in E, (p ω).toReal ∂μ) := by
    rw [hlhs_ofReal, hrhs_ofReal, hlint E hE]
  rw [← ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
    h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

private lemma markovChainLaw_setLIntegral_next_mem {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) {A : Set (Fin (n + 1) → S)} (hA : MeasurableSet A) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ ω in (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A,
        Set.indicator {ω' : ℕ → S | ω' (n + 1) ∈ B} (fun _ ↦ (1 : ℝ≥0∞)) ω
        ∂TauCeti.Probability.markovChainLaw ν κ =
      ∫⁻ ω in (fun ω (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A, κ (ω n) B
        ∂TauCeti.Probability.markovChainLaw ν κ := by
  let μ := TauCeti.Probability.markovChainLaw ν κ
  let preMap : (ℕ → S) → (Fin (n + 1) → S) := fun ω i ↦ ω i.1
  have hpreMap : Measurable preMap := by fun_prop
  have hEv : MeasurableSet {ω : ℕ → S | ω (n + 1) ∈ B} :=
    hB.preimage (measurable_pi_apply (n + 1))
  have hrect : (preMap ⁻¹' A) ∩ {ω : ℕ → S | ω (n + 1) ∈ B} =
      (fun ω : ℕ → S ↦ (preMap ω, ω (n + 1))) ⁻¹' (A ×ˢ B) := by
    ext ω; simp [preMap]
  have hp_eq : μ.map preMap = TauCeti.Probability.prefixLaw μ (fun k ω ↦ ω k) (n + 1) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  rw [lintegral_indicator hEv, setLIntegral_const, one_mul, Measure.restrict_apply hEv,
    Set.inter_comm, hrect, ← Measure.map_apply (hpreMap.prodMk (measurable_pi_apply (n + 1)))
      (hA.prod hB),
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ n, hp_eq]
  exact TauCeti.Probability.prefixLaw_compProd_apply_prod (X := fun k (ω : ℕ → S) ↦ ω k)
    κ (fun k ↦ measurable_pi_apply k) n hA hB

/-- Two-state feedback intensity `twoStateIntensity θ₀ θ₁ x`: returns `θ₀` when `x = 0` and `θ₁`
when `x ≥ 1`. -/
def twoStateIntensity (θ₀ θ₁ : ℝ≥0) (x : ℕ) : ℝ≥0 := if x = 0 then θ₀ else θ₁

theorem twoStateIntensity_def (θ₀ θ₁ : ℝ≥0) :
    twoStateIntensity θ₀ θ₁ = fun x ↦ if x = 0 then θ₀ else θ₁ := by rfl

@[simp, grind =]
theorem twoStateIntensity_apply (θ₀ θ₁ : ℝ≥0) (x : ℕ) :
    twoStateIntensity θ₀ θ₁ x = if x = 0 then θ₀ else θ₁ := by rfl

/-- When both `θ₀` and `θ₁` are strictly positive, `twoStateIntensity θ₀ θ₁ x` is strictly positive
for every `x : ℕ`. -/
theorem twoStateIntensity_pos {θ₀ θ₁ : ℝ≥0} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (x : ℕ) :
    0 < twoStateIntensity θ₀ θ₁ x := by rw [twoStateIntensity_apply]; split_ifs <;> assumption

/-- Homogeneous Markov kernel on `ℕ` sending `x` to `bellMeasure (twoStateIntensity θ₀ θ₁ x)`. -/
def twoStateBellKernel (θ₀ θ₁ : ℝ≥0) : Kernel ℕ ℕ :=
  Kernel.mk (fun x ↦ bellMeasure (twoStateIntensity θ₀ θ₁ x))
    (measurable_bellMeasure.comp Measurable.of_discrete)

theorem twoStateBellKernel_def (θ₀ θ₁ : ℝ≥0) :
    twoStateBellKernel θ₀ θ₁ = Kernel.mk (fun x ↦ bellMeasure (twoStateIntensity θ₀ θ₁ x))
      (measurable_bellMeasure.comp Measurable.of_discrete) := by rfl

@[simp, grind =]
theorem twoStateBellKernel_apply (θ₀ θ₁ : ℝ≥0) (x : ℕ) :
    twoStateBellKernel θ₀ θ₁ x = bellMeasure (twoStateIntensity θ₀ θ₁ x) := by rfl

/-- `twoStateBellKernel θ₀ θ₁` is a Markov kernel on `ℕ`. -/
instance instIsMarkovKernelTwoStateBellKernel (θ₀ θ₁ : ℝ≥0) :
    IsMarkovKernel (twoStateBellKernel θ₀ θ₁) :=
  ⟨fun x ↦ by rw [twoStateBellKernel_apply]; infer_instance⟩

/-- Equilibrium probability `w₀ = p₁ / (1 - p₀ + p₁)` assigned to `{0}` by the stationary law of
`twoStateBellKernel θ₀ θ₁`, where `p_i = (bellMeasure θ_i).real {0}`. -/
def twoStateWeightZero (θ₀ θ₁ : ℝ≥0) : ℝ :=
  (bellMeasure θ₁).real {0} / (1 - (bellMeasure θ₀).real {0} + (bellMeasure θ₁).real {0})

theorem twoStateWeightZero_def (θ₀ θ₁ : ℝ≥0) :
    twoStateWeightZero θ₀ θ₁ =
      (bellMeasure θ₁).real {0} / (1 - (bellMeasure θ₀).real {0} + (bellMeasure θ₁).real {0}) := by
  rfl

private lemma bellMeasure_real_zero_pos (θ : ℝ≥0) : 0 < (bellMeasure θ).real {0} := by
  rw [bellMeasure_real_singleton]
  simp only [pow_zero, one_mul, Nat.bell_zero, Nat.cast_one, mul_one, Nat.factorial_zero, div_one]
  exact Real.exp_pos _

/-- `twoStateWeightZero θ₀ θ₁` is strictly positive for all `θ₀ θ₁ : ℝ≥0`. -/
theorem twoStateWeightZero_pos (θ₀ θ₁ : ℝ≥0) : 0 < twoStateWeightZero θ₀ θ₁ := by
  rw [twoStateWeightZero_def]
  exact div_pos (bellMeasure_real_zero_pos θ₁)
    (by linarith [bellMeasure_real_zero_pos θ₁, measureReal_le_one_of_prob (bellMeasure θ₀) {0}])

/-- `twoStateWeightZero θ₀ θ₁ ≤ 1` for all `θ₀ θ₁ : ℝ≥0`. -/
theorem twoStateWeightZero_le_one (θ₀ θ₁ : ℝ≥0) : twoStateWeightZero θ₀ θ₁ ≤ 1 := by
  rw [twoStateWeightZero_def]
  have hp1_pos := bellMeasure_real_zero_pos θ₁
  have hp0_le := measureReal_le_one_of_prob (bellMeasure θ₀) {0}
  rw [div_le_one (by linarith)]; linarith

/-- Explicit stationary mixture probability measure on `ℕ` for `twoStateBellKernel θ₀ θ₁`:
`w₀ • bellMeasure θ₀ + (1 - w₀) • bellMeasure θ₁`. -/
def twoStateBellInvariant (θ₀ θ₁ : ℝ≥0) : Measure ℕ :=
  ENNReal.ofReal (twoStateWeightZero θ₀ θ₁) • bellMeasure θ₀ +
    ENNReal.ofReal (1 - twoStateWeightZero θ₀ θ₁) • bellMeasure θ₁

theorem twoStateBellInvariant_def (θ₀ θ₁ : ℝ≥0) :
    twoStateBellInvariant θ₀ θ₁ =
      ENNReal.ofReal (twoStateWeightZero θ₀ θ₁) • bellMeasure θ₀ +
        ENNReal.ofReal (1 - twoStateWeightZero θ₀ θ₁) • bellMeasure θ₁ := by rfl

/-- `twoStateBellInvariant θ₀ θ₁` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_twoStateBellInvariant (θ₀ θ₁ : ℝ≥0) :
    IsProbabilityMeasure (twoStateBellInvariant θ₀ θ₁) := ⟨by
  rw [twoStateBellInvariant_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (twoStateWeightZero_pos θ₀ θ₁).le
      (sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)),
    add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma twoStateBellInvariant_singleton_zero (θ₀ θ₁ : ℝ≥0) :
    twoStateBellInvariant θ₀ θ₁ {0} = ENNReal.ofReal (twoStateWeightZero θ₀ θ₁) := by
  have hw0 : 0 ≤ twoStateWeightZero θ₀ θ₁ := (twoStateWeightZero_pos θ₀ θ₁).le
  have hw1 : 0 ≤ 1 - twoStateWeightZero θ₀ θ₁ := sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)
  have hden_pos : 0 < 1 - (bellMeasure θ₀).real {0} + (bellMeasure θ₁).real {0} := by
    linarith [bellMeasure_real_zero_pos θ₁, measureReal_le_one_of_prob (bellMeasure θ₀) {0}]
  rw [twoStateBellInvariant_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← ofReal_measureReal (measure_ne_top (bellMeasure θ₀) {0}),
    ← ofReal_measureReal (measure_ne_top (bellMeasure θ₁) {0}),
    ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1,
    ← ENNReal.ofReal_add (mul_nonneg hw0 measureReal_nonneg) (mul_nonneg hw1 measureReal_nonneg)]
  congr 1; rw [twoStateWeightZero_def]; field_simp [hden_pos.ne']; ring

private lemma twoStateBellInvariant_compl_zero (θ₀ θ₁ : ℝ≥0) :
    twoStateBellInvariant θ₀ θ₁ ({0}ᶜ : Set ℕ) =
      ENNReal.ofReal (1 - twoStateWeightZero θ₀ θ₁) := by
  have hprob : twoStateBellInvariant θ₀ θ₁ ({0} : Set ℕ) +
      twoStateBellInvariant θ₀ θ₁ ({0}ᶜ : Set ℕ) = 1 := by
    rw [measure_add_measure_compl (measurableSet_singleton 0), measure_univ]
  rw [twoStateBellInvariant_singleton_zero] at hprob
  have hsum_one : ENNReal.ofReal (twoStateWeightZero θ₀ θ₁) +
      ENNReal.ofReal (1 - twoStateWeightZero θ₀ θ₁) = 1 := by
    rw [← ENNReal.ofReal_add (twoStateWeightZero_pos θ₀ θ₁).le
      (sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)), add_sub_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hprob.trans hsum_one.symm)

/-- `twoStateBellInvariant θ₀ θ₁` is an invariant probability measure for
`twoStateBellKernel θ₀ θ₁`. -/
theorem invariant_twoStateBellKernel (θ₀ θ₁ : ℝ≥0) :
    (twoStateBellKernel θ₀ θ₁).Invariant (twoStateBellInvariant θ₀ θ₁) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    ← lintegral_add_compl _ (measurableSet_singleton (0 : ℕ))]
  have h_on_zero : ∫⁻ x in ({0} : Set ℕ), twoStateBellKernel θ₀ θ₁ x s
      ∂twoStateBellInvariant θ₀ θ₁ =
        ENNReal.ofReal (twoStateWeightZero θ₀ θ₁) * bellMeasure θ₀ s := by
    have hcongr : EqOn (fun x : ℕ ↦ twoStateBellKernel θ₀ θ₁ x s)
        (fun _ ↦ bellMeasure θ₀ s) {0} := fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx; subst hx
      simp [twoStateBellKernel_apply, twoStateIntensity_apply]
    rw [setLIntegral_congr_fun (measurableSet_singleton 0) hcongr, setLIntegral_const,
      twoStateBellInvariant_singleton_zero, mul_comm]
  have h_on_compl : ∫⁻ x in ({0}ᶜ : Set ℕ), twoStateBellKernel θ₀ θ₁ x s
      ∂twoStateBellInvariant θ₀ θ₁ =
        ENNReal.ofReal (1 - twoStateWeightZero θ₀ θ₁) * bellMeasure θ₁ s := by
    have hcongr : EqOn (fun x : ℕ ↦ twoStateBellKernel θ₀ θ₁ x s)
        (fun _ ↦ bellMeasure θ₁ s) ({0}ᶜ) := fun x hx ↦ by
      have hx0 : x ≠ 0 := by simpa using hx
      simp [twoStateBellKernel_apply, twoStateIntensity_apply, hx0]
    rw [setLIntegral_congr_fun (measurableSet_singleton 0).compl hcongr, setLIntegral_const,
      twoStateBellInvariant_compl_zero, mul_comm]
  rw [h_on_zero, h_on_compl, twoStateBellInvariant_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]

private lemma markovChainLaw_map_shift_one {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsFiniteMeasure μ₀] {κ : Kernel α α} [IsMarkovKernel κ]
    (h_inv : κ.Invariant μ₀) :
    (TauCeti.Probability.markovChainLaw μ₀ κ).map (fun u n ↦ u (n + 1)) =
      TauCeti.Probability.markovChainLaw μ₀ κ := by
  let μ := TauCeti.Probability.markovChainLaw μ₀ κ
  let sh : (ℕ → α) → (ℕ → α) := fun u n ↦ u (n + 1)
  have hsh : Measurable sh := Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  refine Measure.eq_markovChainLaw μ₀ κ ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hsh]
    change μ.map (fun u ↦ u 1) = μ₀
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
    exact h_inv.def
  · let tail : (Fin (n + 2) → α) → (Fin (n + 1) → α) := fun w i ↦ w i.succ
    have htail : Measurable tail := Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
    have hlhs : (μ.map sh).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
        (μ.map (fun u ↦ ((fun i : Fin (n + 2) ↦ u i.1), u (n + 2)))).map (Prod.map tail id) := by
      rw [Measure.map_map (by fun_prop) hsh,
        Measure.map_map (htail.prodMap measurable_id) (by fun_prop)]; rfl
    have hcomap : κ.comap (fun w : Fin (n + 2) → α ↦ w (Fin.last (n + 1)))
          (measurable_pi_apply (Fin.last (n + 1))) =
        (κ.comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).comap tail htail := by
      ext w s _; simp [tail, Kernel.comap_apply, Fin.succ_last]
    have hbase : (μ.map fun u (i : Fin (n + 2)) ↦ u i.1).map tail =
        (μ.map sh).map fun x (i : Fin (n + 1)) ↦ x i.1 := by
      rw [Measure.map_map htail (by fun_prop), Measure.map_map (by fun_prop) hsh]; rfl
    rw [hlhs, TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd μ₀ κ (n + 1),
      hcomap, Measure.map_prodMap_compProd_comap _ _ htail, hbase]

private lemma markovChainLaw_map_shift_add {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsFiniteMeasure μ₀] {κ : Kernel α α} [IsMarkovKernel κ]
    (h_inv : κ.Invariant μ₀) (d : ℕ) :
    (TauCeti.Probability.markovChainLaw μ₀ κ).map (fun u n ↦ u (n + d)) =
      TauCeti.Probability.markovChainLaw μ₀ κ := by
  induction d with
  | zero => simp only [Nat.add_zero]; exact Measure.map_id
  | succ d ih =>
    let sh1 : (ℕ → α) → (ℕ → α) := fun u n ↦ u (n + 1)
    let shd : (ℕ → α) → (ℕ → α) := fun u n ↦ u (n + d)
    have hcomp : (fun (u : ℕ → α) n ↦ u (n + (d + 1))) = shd ∘ sh1 := rfl
    rw [hcomp, ← Measure.map_map (g := shd) (f := sh1)
      (Measurable.of_eval fun n ↦ measurable_pi_apply (n + d))
      (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)),
      markovChainLaw_map_shift_one h_inv, ih]

private def minBoundFinset (J : Finset ℤ) : ℤ := if hJ : J.Nonempty then J.min' hJ else 0

private lemma minBoundFinset_le {J : Finset ℤ} {j : ℤ} (hj : j ∈ J) : minBoundFinset J ≤ j := by
  rw [minBoundFinset, dite_eq_left ⟨j, hj⟩]; exact Finset.min'_le J j hj

private def projFromNat (J : Finset ℤ) (a : ℤ) (u : ℕ → ℕ) (j : J) : ℕ := u (j.1 - a).natAbs

private lemma measurable_projFromNat (J : Finset ℤ) (a : ℤ) : Measurable (projFromNat J a) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (j.1 - a).natAbs

/-- Projective family of finite-dimensional marginals on `ℤ` induced by the stationary Markov chain
`markovChainLaw (twoStateBellInvariant θ₀ θ₁) (twoStateBellKernel θ₀ θ₁)`. -/
def twoStateBellFamily (θ₀ θ₁ : ℝ≥0) (J : Finset ℤ) : Measure (J → ℕ) :=
  (TauCeti.Probability.markovChainLaw (twoStateBellInvariant θ₀ θ₁)
    (twoStateBellKernel θ₀ θ₁)).map (projFromNat J (minBoundFinset J))

/-- Each finite-dimensional marginal `twoStateBellFamily θ₀ θ₁ J` is a probability measure. -/
instance isProbabilityMeasure_twoStateBellFamily (θ₀ θ₁ : ℝ≥0) (J : Finset ℤ) :
    IsProbabilityMeasure (twoStateBellFamily θ₀ θ₁ J) :=
  ⟨by rw [twoStateBellFamily, Measure.map_apply (measurable_projFromNat J _) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private lemma twoStateBellFamily_eq_map_projFromNat (θ₀ θ₁ : ℝ≥0) (J : Finset ℤ) {a : ℤ}
    (ha : ∀ j ∈ J, a ≤ j) :
    twoStateBellFamily θ₀ θ₁ J = (TauCeti.Probability.markovChainLaw (twoStateBellInvariant θ₀ θ₁)
      (twoStateBellKernel θ₀ θ₁)).map (projFromNat J a) := by
  let μ_nat := TauCeti.Probability.markovChainLaw (twoStateBellInvariant θ₀ θ₁)
    (twoStateBellKernel θ₀ θ₁)
  have hshift_le {b c : ℤ} (hbc : b ≤ c) (hc : ∀ j ∈ J, c ≤ j) :
      μ_nat.map (projFromNat J b) = μ_nat.map (projFromNat J c) := by
    let d : ℕ := (c - b).natAbs
    let shd : (ℕ → ℕ) → (ℕ → ℕ) := fun u n ↦ u (n + d)
    have hcomp : projFromNat J b = projFromNat J c ∘ shd := by
      funext u j; have hjc : c ≤ j.1 := hc j.1 j.2
      change u (j.1 - b).natAbs = u ((j.1 - c).natAbs + d); congr 1; omega
    rw [hcomp, ← Measure.map_map (g := projFromNat J c) (f := shd) (measurable_projFromNat J c)
      (Measurable.of_eval fun n ↦ measurable_pi_apply (n + d)),
      markovChainLaw_map_shift_add (invariant_twoStateBellKernel θ₀ θ₁) d]
  exact (hshift_le (min_le_left (minBoundFinset J) a) fun _ hj ↦ minBoundFinset_le hj).symm.trans
    (hshift_le (min_le_right (minBoundFinset J) a) ha)

/-- `twoStateBellFamily θ₀ θ₁` is a consistent projective measure family over `Finset ℤ`. -/
theorem isProjectiveMeasureFamily_twoStateBellFamily (θ₀ θ₁ : ℝ≥0) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ ↦ ℕ) (twoStateBellFamily θ₀ θ₁) := fun I J hJI ↦ by
  let a : ℤ := minBoundFinset I
  rw [twoStateBellFamily_eq_map_projFromNat θ₀ θ₁ I fun _ hi ↦ minBoundFinset_le hi,
    twoStateBellFamily_eq_map_projFromNat θ₀ θ₁ J fun _ hj ↦ minBoundFinset_le (hJI hj),
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ℤ ↦ ℕ) hJI)
      (measurable_projFromNat I a)]; rfl

/-- Two-sided stationary path measure on `ℤ → ℕ` for the two-state Bell-INGARCH feedback kernel,
constructed via Kolmogorov's projective extension `MeasureTheory.projectiveLimitExtension`. -/
def twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) : Measure (ℤ → ℕ) :=
  projectiveLimitExtension (twoStateBellFamily θ₀ θ₁)
    (isProjectiveMeasureFamily_twoStateBellFamily θ₀ θ₁)

theorem twoStateBellPathMeasure_def (θ₀ θ₁ : ℝ≥0) :
    twoStateBellPathMeasure θ₀ θ₁ = projectiveLimitExtension (twoStateBellFamily θ₀ θ₁)
      (isProjectiveMeasureFamily_twoStateBellFamily θ₀ θ₁) := by rfl

/-- `twoStateBellPathMeasure θ₀ θ₁` is a probability measure on `ℤ → ℕ`. -/
instance isProbabilityMeasure_twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) :
    IsProbabilityMeasure (twoStateBellPathMeasure θ₀ θ₁) := by
  rw [twoStateBellPathMeasure_def]; infer_instance

private lemma map_fromZAt_twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) (a : ℤ) :
    (twoStateBellPathMeasure θ₀ θ₁).map (fun (ω : ℤ → ℕ) (n : ℕ) ↦ ω (a + (n : ℤ))) =
      TauCeti.Probability.markovChainLaw (twoStateBellInvariant θ₀ θ₁)
        (twoStateBellKernel θ₀ θ₁) := by
  let fromZ : (ℤ → ℕ) → (ℕ → ℕ) := fun ω n ↦ ω (a + (n : ℤ))
  have hfromZ : Measurable fromZ := Measurable.of_eval fun n ↦ measurable_pi_apply (a + (n : ℤ))
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun m ↦ ?_
  let emb : ℕ ↪ ℤ := ⟨fun n ↦ a + (n : ℤ), fun x y hxy ↦ by dsimp at hxy; omega⟩
  let J : Finset ℤ := (Finset.range m).map emb
  have haJ : ∀ j ∈ J, a ≤ j := fun j hj ↦ by
    rcases Finset.mem_map.mp hj with ⟨n, _, rfl⟩; change a ≤ a + (n : ℤ); omega
  let readFin : (J → ℕ) → (Fin m → ℕ) := fun y i ↦
    y ⟨a + (i.1 : ℤ), Finset.mem_map.mpr ⟨i.1, Finset.mem_range.mpr i.isLt, rfl⟩⟩
  have hread : Measurable readFin := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp_nat : readFin ∘ projFromNat J a = TauCeti.Probability.prefixProj ℕ m := by
    funext u i
    simp only [Function.comp_apply, readFin, projFromNat, TauCeti.Probability.prefixProj_apply]
    congr 1; omega
  rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj m) hfromZ,
    show TauCeti.Probability.prefixProj ℕ m ∘ fromZ = readFin ∘ J.restrict from rfl,
    ← Measure.map_map hread (Finset.measurable_restrict J), twoStateBellPathMeasure_def,
    map_restrict_projectiveLimit, twoStateBellFamily_eq_map_projFromNat θ₀ θ₁ J haJ,
    Measure.map_map hread (measurable_projFromNat J a), hcomp_nat]

/-- Strict shift invariance of `twoStateBellPathMeasure θ₀ θ₁` under time translation `t ↦ t + k`
for every `k : ℤ`. -/
theorem map_shift_twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) (k : ℤ) :
    (twoStateBellPathMeasure θ₀ θ₁).map (fun (ω : ℤ → ℕ) (t : ℤ) ↦ ω (t + k)) =
      twoStateBellPathMeasure θ₀ θ₁ := by
  let shZ : (ℤ → ℕ) → (ℤ → ℕ) := fun ω t ↦ ω (t + k)
  have hshZ : Measurable shZ := Measurable.of_eval fun t ↦ measurable_pi_apply (t + k)
  refine (projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_twoStateBellFamily θ₀ θ₁) fun J ↦ ?_).trans
    (twoStateBellPathMeasure_def θ₀ θ₁).symm
  let a : ℤ := minBoundFinset J
  have haJ : ∀ j ∈ J, a ≤ j := fun _ hj ↦ minBoundFinset_le hj
  let fromZ : (ℤ → ℕ) → (ℕ → ℕ) := fun ω n ↦ ω ((a + k) + (n : ℤ))
  have hfromZ : Measurable fromZ :=
    Measurable.of_eval fun n ↦ measurable_pi_apply ((a + k) + (n : ℤ))
  have hcomp : J.restrict ∘ shZ = projFromNat J a ∘ fromZ := by
    funext ω j; have hja : a ≤ j.1 := haJ j.1 j.2
    simp only [Function.comp_apply, Finset.restrict_def, shZ, projFromNat, fromZ]; congr 1; omega
  rw [Measure.map_map (Finset.measurable_restrict J) hshZ, hcomp,
    ← Measure.map_map (measurable_projFromNat J a) hfromZ,
    map_fromZAt_twoStateBellPathMeasure θ₀ θ₁ (a + k),
    ← twoStateBellFamily_eq_map_projFromNat θ₀ θ₁ J haJ]

/-- At every time `t : ℤ`, the coordinate `ω ↦ ω t` under `twoStateBellPathMeasure θ₀ θ₁` has
marginal law `twoStateBellInvariant θ₀ θ₁`. -/
theorem map_eval_twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) (t : ℤ) :
    (twoStateBellPathMeasure θ₀ θ₁).map (fun ω : ℤ → ℕ ↦ ω t) = twoStateBellInvariant θ₀ θ₁ := by
  let fromZ : (ℤ → ℕ) → (ℕ → ℕ) := fun ω n ↦ ω (t + (n : ℤ))
  have hfromZ : Measurable fromZ := Measurable.of_eval fun n ↦ measurable_pi_apply (t + (n : ℤ))
  rw [show (fun ω : ℤ → ℕ ↦ ω t) = (fun u : ℕ → ℕ ↦ u 0) ∘ fromZ by funext ω; simp [fromZ],
    ← Measure.map_map (measurable_pi_apply 0) hfromZ,
    map_fromZAt_twoStateBellPathMeasure θ₀ θ₁ t, TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- At every time `t : ℤ`, the adjacent coordinate pair `(ω t, ω (t + 1))` under
`twoStateBellPathMeasure θ₀ θ₁` has joint law
`twoStateBellInvariant θ₀ θ₁ ⊗ₘ twoStateBellKernel θ₀ θ₁`. -/
theorem map_pair_twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) (t : ℤ) :
    (twoStateBellPathMeasure θ₀ θ₁).map (fun ω : ℤ → ℕ ↦ (ω t, ω (t + 1))) =
      twoStateBellInvariant θ₀ θ₁ ⊗ₘ twoStateBellKernel θ₀ θ₁ := by
  let fromZ : (ℤ → ℕ) → (ℕ → ℕ) := fun ω n ↦ ω (t + (n : ℤ))
  have hfromZ : Measurable fromZ := Measurable.of_eval fun n ↦ measurable_pi_apply (t + (n : ℤ))
  rw [show (fun ω : ℤ → ℕ ↦ (ω t, ω (t + 1))) = (fun u : ℕ → ℕ ↦ (u 0, u 1)) ∘ fromZ by
      funext ω; simp [fromZ],
    ← Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hfromZ,
    map_fromZAt_twoStateBellPathMeasure θ₀ θ₁ t, TauCeti.Probability.markovChainLaw_map_pair_succ,
    TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- Every coordinate observable `ω ↦ (ω t : ℝ)` belongs to `L^p (twoStateBellPathMeasure θ₀ θ₁)`
for every `p : ℝ≥0`. -/
theorem memLp_coord_twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) (t : ℤ) (p : ℝ≥0) :
    MemLp (fun ω : ℤ → ℕ ↦ (ω t : ℝ)) p (twoStateBellPathMeasure θ₀ θ₁) := by
  have hinv : MemLp (fun z : ℕ ↦ (z : ℝ)) p
      ((twoStateBellPathMeasure θ₀ θ₁).map (fun ω : ℤ → ℕ ↦ ω t)) := by
    rw [map_eval_twoStateBellPathMeasure θ₀ θ₁ t, twoStateBellInvariant_def]
    exact ((memLp_natCast_bellMeasure θ₀ p).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((memLp_natCast_bellMeasure θ₁ p).smul_measure ENNReal.ofReal_ne_top)
  exact (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable
    (measurable_pi_apply t).aemeasurable).mp hinv

/-- Expectation of `z ↦ (z : ℝ)` under the invariant law `twoStateBellInvariant θ₀ θ₁`. -/
theorem integral_natCast_twoStateBellInvariant (θ₀ θ₁ : ℝ≥0) :
    ∫ x : ℕ, (x : ℝ) ∂twoStateBellInvariant θ₀ θ₁ =
      twoStateWeightZero θ₀ θ₁ * ((θ₀ : ℝ) * Real.exp (θ₀ : ℝ)) +
        (1 - twoStateWeightZero θ₀ θ₁) * ((θ₁ : ℝ) * Real.exp (θ₁ : ℝ)) := by
  rw [twoStateBellInvariant_def,
    integral_add_measure
      (((memLp_natCast_bellMeasure θ₀ 1).integrable le_rfl).smul_measure ENNReal.ofReal_ne_top)
      (((memLp_natCast_bellMeasure θ₁ 1).integrable le_rfl).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (twoStateWeightZero_pos θ₀ θ₁).le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)),
    smul_eq_mul, smul_eq_mul, integral_natCast_bellMeasure, integral_natCast_bellMeasure]

/-- Second-order (weak) stationarity of the two-sided two-state Bell-INGARCH coordinate process
`(t, ω) ↦ (ω t : ℝ)` under `twoStateBellPathMeasure θ₀ θ₁`. -/
theorem isWeaklyStationary_twoStateBellProcess (θ₀ θ₁ : ℝ≥0) :
    IsWeaklyStationary (fun t (ω : ℤ → ℕ) ↦ (ω t : ℝ)) (twoStateBellPathMeasure θ₀ θ₁) := by
  rw [isWeaklyStationary_iff]
  refine ⟨fun t ↦ memLp_coord_twoStateBellPathMeasure θ₀ θ₁ t 2, fun t ↦ ?_, fun t s ↦ ?_⟩
  · have hm0 : ∫ z : ℕ, (z : ℝ) ∂(twoStateBellPathMeasure θ₀ θ₁).map (fun ω ↦ ω 0) =
        ∫ ω, (ω 0 : ℝ) ∂twoStateBellPathMeasure θ₀ θ₁ :=
      integral_map (measurable_pi_apply 0).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    have hmt : ∫ z : ℕ, (z : ℝ) ∂(twoStateBellPathMeasure θ₀ θ₁).map (fun ω ↦ ω t) =
        ∫ ω, (ω t : ℝ) ∂twoStateBellPathMeasure θ₀ θ₁ :=
      integral_map (measurable_pi_apply t).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [map_eval_twoStateBellPathMeasure θ₀ θ₁ 0] at hm0
    rw [map_eval_twoStateBellPathMeasure θ₀ θ₁ t] at hmt
    exact hmt.symm.trans hm0
  · let sh : (ℤ → ℕ) → (ℤ → ℕ) := fun ω u ↦ ω (u + s)
    have hsh : Measurable sh := Measurable.of_eval fun u ↦ measurable_pi_apply (u + s)
    have hcov := covariance_map_fun
      (X := fun ω : ℤ → ℕ ↦ (ω (t - s) : ℝ)) (Y := fun ω : ℤ → ℕ ↦ (ω 0 : ℝ))
      (Z := sh) (μ := twoStateBellPathMeasure θ₀ θ₁)
      (Measurable.of_discrete.comp (measurable_pi_apply (t - s))).aestronglyMeasurable
      (Measurable.of_discrete.comp (measurable_pi_apply 0)).aestronglyMeasurable hsh.aemeasurable
    rw [map_shift_twoStateBellPathMeasure θ₀ θ₁ s] at hcov
    simpa only [sh, sub_add_cancel, zero_add] using hcov.symm

private lemma condExp_singleton_twoStateBellPathMeasure (θ₀ θ₁ : ℝ≥0) (t : ℤ) (k : ℕ) :
    (twoStateBellPathMeasure θ₀ θ₁)[
        Set.indicator {ω : ℤ → ℕ | ω t = k} (fun _ ↦ (1 : ℝ)) |
          Filtration.piLE (t - 1)] =ᵐ[twoStateBellPathMeasure θ₀ θ₁]
      fun ω ↦ (bellMeasure (twoStateIntensity θ₀ θ₁ (ω (t - 1)))).real {k} := by
  let νZ := twoStateBellPathMeasure θ₀ θ₁
  let κ := twoStateBellKernel θ₀ θ₁
  let invM := twoStateBellInvariant θ₀ θ₁
  have hEv : MeasurableSet {ω : ℤ → ℕ | ω t = k} :=
    (measurableSet_singleton k).preimage (measurable_pi_apply t)
  have hcond := condExp_indicator_of_forall_setLIntegral_eq (μ := νZ)
    (Filtration.piLE.le (t - 1)) hEv
    ((κ.measurable_coe (measurableSet_singleton k)).comp
      (Filtration.adapted_piLE (X := fun _ : ℤ ↦ ℕ) (t - 1)))
    (fun _ ↦ prob_le_one) fun E hE ↦ by
      obtain ⟨B, hB, rfl⟩ := hE
      let fL : (ℤ → ℕ) → ℝ≥0∞ := Set.indicator {ω : ℤ → ℕ | ω t = k} (fun _ ↦ 1)
      let fR : (ℤ → ℕ) → ℝ≥0∞ := fun ω ↦ κ (ω (t - 1)) {k}
      let rLe := Preorder.restrictLe (π := fun _ : ℤ ↦ ℕ) (t - 1)
      have hrLe : Measurable rLe := Preorder.measurable_restrictLe (t - 1)
      let μL : Measure (Set.Iic (t - 1) → ℕ) := (νZ.withDensity fL).map rLe
      let μR : Measure (Set.Iic (t - 1) → ℕ) := (νZ.withDensity fR).map rLe
      have hwdL : IsFiniteMeasure (νZ.withDensity fL) :=
        isFiniteMeasure_withDensity_le_one νZ fun ω ↦ by by_cases hω : ω t = k <;> simp [fL, hω]
      have hwdR : IsFiniteMeasure (νZ.withDensity fR) :=
        isFiniteMeasure_withDensity_le_one νZ fun _ ↦ prob_le_one
      have hμL_fin : IsFiniteMeasure μL := Measure.isFiniteMeasure_map _ _
      have hμR_fin : IsFiniteMeasure μR := Measure.isFiniteMeasure_map _ _
      have hcyl_eq : ∀ C ∈ measurableCylinders (fun _ : Set.Iic (t - 1) ↦ ℕ), μL C = μR C := by
        intro C hC
        have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
        obtain ⟨J₀, S₀, hS₀, rfl⟩ := (mem_measurableCylinders C).mp hC
        let a : ℤ := min (t - 1) (minBoundFinset (J₀.image Subtype.val))
        have ha_t : a ≤ t - 1 := min_le_left _ _
        have ha_J₀ : ∀ j ∈ J₀, a ≤ j.1 := fun j hj ↦
          (min_le_right _ _).trans (minBoundFinset_le (Finset.mem_image_of_mem Subtype.val hj))
        let n : ℕ := (t - 1 - a).natAbs
        have han : a + (n : ℤ) = t - 1 := by omega
        have han1 : a + ((n : ℤ) + 1) = t := by omega
        let fromZ : (ℤ → ℕ) → (ℕ → ℕ) := fun ω m ↦ ω (a + (m : ℤ))
        have hfromZ : Measurable fromZ :=
          Measurable.of_eval fun m ↦ measurable_pi_apply (a + (m : ℤ))
        let projPre : (Fin (n + 1) → ℕ) → (J₀ → ℕ) := fun w j ↦
          w ⟨(j.1.1 - a).natAbs, by
            have hj_le : j.1.1 ≤ t - 1 := j.1.2
            have hj_ge : a ≤ j.1.1 := ha_J₀ j.1 j.2
            omega⟩
        have hA_nat : MeasurableSet (projPre ⁻¹' S₀) :=
          hS₀.preimage (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
        let E_nat : Set (ℕ → ℕ) := (fun u (i : Fin (n + 1)) ↦ u i.1) ⁻¹' (projPre ⁻¹' S₀)
        have hE_nat_amb : MeasurableSet E_nat := hA_nat.preimage (by fun_prop)
        have hpre_cyl : rLe ⁻¹' cylinder J₀ S₀ = fromZ ⁻¹' E_nat := by
          ext ω
          simp only [Set.mem_preimage, mem_cylinder, E_nat, projPre, Finset.restrict_def, rLe,
            Preorder.restrictLe, fromZ]
          refine Iff.of_eq (congrArg (· ∈ S₀) (funext fun j ↦ ?_))
          have hj_ge : a ≤ j.1.1 := ha_J₀ j.1 j.2
          change ω j.1.1 = ω (a + ((j.1.1 - a).natAbs : ℤ)); congr 1; omega
        let gL : (ℕ → ℕ) → ℝ≥0∞ := Set.indicator {u' : ℕ → ℕ | u' (n + 1) = k} (fun _ ↦ 1)
        have hgL : Measurable gL := measurable_const.indicator
          ((measurableSet_singleton k).preimage (measurable_pi_apply (n + 1)))
        let gR : (ℕ → ℕ) → ℝ≥0∞ := fun u ↦ κ (u n) {k}
        have hgR : Measurable gR :=
          (κ.measurable_coe (measurableSet_singleton k)).comp (measurable_pi_apply n)
        have hmap_a : νZ.map fromZ = TauCeti.Probability.markovChainLaw invM κ :=
          map_fromZAt_twoStateBellPathMeasure θ₀ θ₁ a
        have hL_eval : μL (cylinder J₀ S₀) =
            ∫⁻ u in E_nat, gL u ∂TauCeti.Probability.markovChainLaw invM κ := by
          rw [Measure.map_apply hrLe hC_meas, withDensity_apply _ (hC_meas.preimage hrLe),
            hpre_cyl, ← hmap_a, setLIntegral_map hE_nat_amb hgL hfromZ]
          exact setLIntegral_congr_fun (hE_nat_amb.preimage hfromZ) fun ω _ ↦ by
            simp [fL, gL, fromZ, Set.indicator_apply, han1]
        have hR_eval : μR (cylinder J₀ S₀) =
            ∫⁻ u in E_nat, gR u ∂TauCeti.Probability.markovChainLaw invM κ := by
          rw [Measure.map_apply hrLe hC_meas, withDensity_apply _ (hC_meas.preimage hrLe),
            hpre_cyl, ← hmap_a, setLIntegral_map hE_nat_amb hgR hfromZ]
          exact setLIntegral_congr_fun (hE_nat_amb.preimage hfromZ) fun ω _ ↦ by
            simp [fR, gR, fromZ, han]
        rw [hL_eval, hR_eval]
        exact markovChainLaw_setLIntegral_next_mem invM κ n hA_nat (measurableSet_singleton k)
      have hμ_eq : μL = μR :=
        ext_of_generate_finite (measurableCylinders (fun _ : Set.Iic (t - 1) ↦ ℕ))
          generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders hcyl_eq
          (hcyl_eq Set.univ (univ_mem_measurableCylinders _))
      have hB_eq : μL B = μR B := congrArg (fun m ↦ m B) hμ_eq
      rw [Measure.map_apply hrLe hB, withDensity_apply _ (hB.preimage hrLe),
        Measure.map_apply hrLe hB, withDensity_apply _ (hB.preimage hrLe)] at hB_eq
      exact hB_eq
  filter_upwards [hcond] with ω hω
  rw [hω, Function.comp_apply, ← measureReal_def, twoStateBellKernel_apply]

/-- For `0 < θ₀`, `0 < θ₁`, any `1 ≤ p`, and any `q : ℕ`, the two-sided stationary coordinate
process on `(ℤ → ℕ, Filtration.piLE, twoStateBellPathMeasure θ₀ θ₁)` satisfies
`IsGeneralBellIngarch p q` with feedback map `fun xs _ ↦ twoStateIntensity θ₀ θ₁ (xs ⟨0, hp⟩)`. -/
theorem isGeneralBellIngarch_twoStateBellProcess {θ₀ θ₁ : ℝ≥0} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    IsGeneralBellIngarch p q (fun xs _ ↦ twoStateIntensity θ₀ θ₁ (xs ⟨0, hp⟩))
      (Filtration.piLE (X := fun _ : ℤ ↦ ℕ))
      (fun t ω ↦ ω t)
      (fun t ω ↦ twoStateIntensity θ₀ θ₁ (ω (t - 1)))
      (twoStateBellPathMeasure θ₀ θ₁) := by
  rw [isGeneralBellIngarch_iff]
  refine ⟨⟨fun t ↦ Filtration.adapted_piLE (X := fun _ : ℤ ↦ ℕ) t, fun t ↦ ?_, fun t ↦ ?_,
    fun t k ↦ ?_⟩, fun t ↦ ?_⟩
  · exact (Measurable.of_discrete (f := twoStateIntensity θ₀ θ₁)).comp
      (Filtration.adapted_piLE (X := fun _ : ℤ ↦ ℕ) (t - 1))
  · exact Eventually.of_forall fun ω ↦ twoStateIntensity_pos hθ₀ hθ₁ (ω (t - 1))
  · exact condExp_singleton_twoStateBellPathMeasure θ₀ θ₁ t k
  · exact Eventually.of_forall fun ω ↦ by simp

/-- Strictly positive lag-`1` covariance of the two-sided stationary two-state Bell-INGARCH process
whenever `0 < θ₀ < θ₁`. -/
theorem cov_twoStateBellProcess_pos {θ₀ θ₁ : ℝ≥0} (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) :
    0 < cov[fun ω : ℤ → ℕ ↦ (ω 1 : ℝ), fun ω : ℤ → ℕ ↦ (ω 0 : ℝ);
      twoStateBellPathMeasure θ₀ θ₁] := by
  let νZ := twoStateBellPathMeasure θ₀ θ₁
  let invM := twoStateBellInvariant θ₀ θ₁
  let κ := twoStateBellKernel θ₀ θ₁
  have hX1 : MemLp (fun ω : ℤ → ℕ ↦ (ω 1 : ℝ)) 2 νZ :=
    memLp_coord_twoStateBellPathMeasure θ₀ θ₁ 1 2
  have hX0 : MemLp (fun ω : ℤ → ℕ ↦ (ω 0 : ℝ)) 2 νZ :=
    memLp_coord_twoStateBellPathMeasure θ₀ θ₁ 0 2
  have hmean_eq : ∫ ω, (ω 1 : ℝ) ∂νZ = ∫ ω, (ω 0 : ℝ) ∂νZ :=
    (isWeaklyStationary_twoStateBellProcess θ₀ θ₁).integral_eq 1
  have hmean0_eq : ∫ ω, (ω 0 : ℝ) ∂νZ = ∫ x : ℕ, (x : ℝ) ∂invM := by
    have hm : ∫ x : ℕ, (x : ℝ) ∂νZ.map (fun ω ↦ ω 0) = ∫ ω, (ω 0 : ℝ) ∂νZ :=
      integral_map (measurable_pi_apply 0).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [map_eval_twoStateBellPathMeasure θ₀ θ₁ 0] at hm; exact hm.symm
  have hmean0_pos : 0 < ∫ x : ℕ, (x : ℝ) ∂invM := by
    rw [integral_natCast_twoStateBellInvariant]
    have hw0_pos : 0 < twoStateWeightZero θ₀ θ₁ := twoStateWeightZero_pos θ₀ θ₁
    have hm0_pos : 0 < (θ₀ : ℝ) * Real.exp (θ₀ : ℝ) := by
      have hθ₀' : (0 : ℝ) < (θ₀ : ℝ) := NNReal.coe_pos.mpr hθ₀; positivity
    have hterm2_nn : 0 ≤ (1 - twoStateWeightZero θ₀ θ₁) * ((θ₁ : ℝ) * Real.exp (θ₁ : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr (twoStateWeightZero_le_one θ₀ θ₁)) (by positivity)
    linarith [mul_pos hw0_pos hm0_pos]
  have hmean0_lt_m1 : ∫ x : ℕ, (x : ℝ) ∂invM < (θ₁ : ℝ) * Real.exp (θ₁ : ℝ) := by
    rw [integral_natCast_twoStateBellInvariant]
    have hw0_pos : 0 < twoStateWeightZero θ₀ θ₁ := twoStateWeightZero_pos θ₀ θ₁
    have hm_lt := strictMono_mul_exp_nnreal hθ
    nlinarith
  have hprod_eq : ∫ ω, (ω 1 : ℝ) * (ω 0 : ℝ) ∂νZ =
      ((θ₁ : ℝ) * Real.exp (θ₁ : ℝ)) * ∫ x : ℕ, (x : ℝ) ∂invM := by
    have hpair_meas : Measurable (fun ω : ℤ → ℕ ↦ (ω 0, ω 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hpair0 : νZ.map (fun ω : ℤ → ℕ ↦ (ω 0, ω 1)) = invM ⊗ₘ κ := by
      simpa only [zero_add] using map_pair_twoStateBellPathMeasure θ₀ θ₁ 0
    let prodFun : ℕ × ℕ → ℝ := fun xy ↦ (xy.2 : ℝ) * (xy.1 : ℝ)
    have hprod_int_pair : Integrable prodFun (invM ⊗ₘ κ) := by
      rw [← hpair0]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        hpair_meas.aemeasurable).mpr (hX1.integrable_mul hX0)
    have hmap_int : ∫ xy, prodFun xy ∂νZ.map (fun ω ↦ (ω 0, ω 1)) =
        ∫ ω, prodFun (ω 0, ω 1) ∂νZ :=
      integral_map hpair_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [hpair0, Measure.integral_compProd hprod_int_pair] at hmap_int
    rw [← hmap_int]
    have hinner (x : ℕ) :
        ∫ y : ℕ, prodFun (x, y) ∂κ x = ((θ₁ : ℝ) * Real.exp (θ₁ : ℝ)) * (x : ℝ) := by
      dsimp only [prodFun]
      rw [integral_mul_const, twoStateBellKernel_apply, integral_natCast_bellMeasure]
      rcases eq_or_ne x 0 with rfl | hx <;> simp [twoStateIntensity_apply, *]
    simp_rw [hinner, integral_const_mul]
  change 0 < cov[fun ω : ℤ → ℕ ↦ (ω 1 : ℝ), fun ω : ℤ → ℕ ↦ (ω 0 : ℝ); νZ]
  rw [covariance_eq_sub hX1 hX0]
  change 0 < (∫ ω, (ω 1 : ℝ) * (ω 0 : ℝ) ∂νZ) - (∫ ω, (ω 1 : ℝ) ∂νZ) * (∫ ω, (ω 0 : ℝ) ∂νZ)
  rw [hprod_eq, hmean_eq, hmean0_eq]
  nlinarith [hmean0_pos, hmean0_lt_m1]

/-- For `0 < θ₀ < θ₁`, adjacent coordinates `ω ↦ ω 1` and `ω ↦ ω 0` are not independent under
`twoStateBellPathMeasure θ₀ θ₁`, witnessing that the stationary Bell-INGARCH process is non-i.i.d.
-/
theorem not_indepFun_twoStateBellProcess {θ₀ θ₁ : ℝ≥0} (hθ₀ : 0 < θ₀) (hθ : θ₀ < θ₁) :
    ¬ IndepFun (fun ω : ℤ → ℕ ↦ ω 1) (fun ω : ℤ → ℕ ↦ ω 0) (twoStateBellPathMeasure θ₀ θ₁) := by
  intro hind
  have hind_real : IndepFun (fun ω : ℤ → ℕ ↦ (ω 1 : ℝ)) (fun ω : ℤ → ℕ ↦ (ω 0 : ℝ))
      (twoStateBellPathMeasure θ₀ θ₁) :=
    hind.comp Measurable.of_discrete Measurable.of_discrete
  have hzero := hind_real.covariance_eq_zero
    (memLp_coord_twoStateBellPathMeasure θ₀ θ₁ 1 2)
    (memLp_coord_twoStateBellPathMeasure θ₀ θ₁ 0 2)
  linarith [cov_twoStateBellProcess_pos hθ₀ hθ]

end Papers.arxiv_2311_11352
