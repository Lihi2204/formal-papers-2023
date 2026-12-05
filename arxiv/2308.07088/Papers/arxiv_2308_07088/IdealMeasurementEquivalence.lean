module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07088.NonMyopicBellman
public import Papers.arxiv_2308_07088.BernoulliAnalytical
public import Papers.arxiv_2308_07088.DetectionSampling

/-!
# Ideal-Measurement Equivalence and Section 5.4 / 6.2.4 Witnesses

Formalizes the ideal-measurement equivalence theorem from the Appendix and Section 6.2.4 of
Hernandez, Garcia-Fernandez, and Maskell (`arXiv:2308.07088`) under standard Lean axioms, its
Bernoulli sensor-control instantiation (`Σ = 0`, `λ_FA = 0`, `0 ≤ P_d ≤ 1`), the Section 5.4
single-target observation threshold, and concrete two-step witnesses for ideal equivalence
(`P_d = 3/5 < 1`) and strict open-loop/closed-loop divergence under clutter/partial information.

## Main declarations and source correspondence

- Appendix (`lines 2155-2198`), Section 6.2.4 (`lines 1205-1208`, `1436-1446`):
  `openLoopCost_eq_zero_of_exists_ne`, `openLoopOptValue_eq_zero_of_exists_ne`,
  `bellmanOptValue_eq_zero_of_exists_ne`, `bellmanOptValue_noDet_eq_real_singleton_chain`,
  `bellmanOptValue_noDet_eq_openLoopOptValue_noDet`,
  `bellmanOptValue_eq_openLoopOptValue_of_ideal`, `bellmanFirstObj_eq_openLoopFirstObj_of_ideal`,
  `isMinOnUniv_bellmanFirstObj_iff_openLoopFirstObj_of_ideal`.
- Bernoulli ideal model (`Σ = 0`, `λ_FA = 0`, `0 ≤ P_d ≤ 1`): `idealLik`, `idealHypMeas`,
  `idealPostProb`, `idealPost`, `idealStepMeasure`, `idealStepKernel`,
  `idealBernoulli_bellmanOptValue_eq_openLoopOptValue`,
  `idealBernoulli_bellmanFirstObj_eq_openLoopFirstObj`, `idealBernoulli_optFirstAction_iff`.
- Section 5.4 (`line 804` footnote) and `T = 2` witness: `idealBernoulli_singleStep_notMem`,
  `idealBernoulli_singleStep_mem`, `idealBernoulli_singleStep_reduction`,
  `idealBernoulli_section54_demo_values`, `idealBernoulli_twoStep_pd_lt_one_witness` (the `T = 2`
  clutter separation counterexample lives in `Papers/arxiv_2308_07088/ClutterCounterexample.lean`).
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section SharedHelpers

private lemma integrable_of_measurable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ hC)

private lemma const_add_ciInf {B : Type*} [Nonempty B] (c : ℝ) {f : B → ℝ}
    (hf : BddBelow (Set.range f)) : (⨅ b : B, (c + f b)) = c + ⨅ b : B, f b :=
  le_antisymm (sub_le_iff_le_add'.mp <| le_ciInf fun b ↦ sub_le_iff_le_add'.mpr <| ciInf_le
    ⟨c + hf.some, by rintro _ ⟨b', rfl⟩; exact add_le_add_right (hf.some_mem ⟨b', rfl⟩) c⟩ b)
    (le_ciInf fun b ↦ add_le_add_right (ciInf_le hf b) c)

private lemma measurableSet_pi_singleton {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (m : ℕ) (φ : Z) :
    MeasurableSet ({fun _ : Fin m ↦ φ} : Set (Fin m → Z)) :=
  (show ({fun _ : Fin m ↦ φ} : Set (Fin m → Z)) = Set.univ.pi (fun _ ↦ {φ}) by
      ext f; simp [Set.mem_pi, funext_iff]) ▸
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton φ

private lemma mmsGospa_zero_measure {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] (c : ℝ) : mmsGospa c (0 : Measure (Finset α)) = 0 :=
  le_antisymm ((mmsGospa_le_msGospa c 0 ∅).trans_eq <| by rw [msGospa_def]; simp)
    (mmsGospa_nonneg c 0)

/-- Nonnegativity of `gammaNorm` under valid Bernoulli prior and nonnegative likelihoods. -/
lemma gammaNorm_nonneg {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w : Fin n → ℝ} (hw : IsProbDist w) {lik : Fin m → Option (Fin n) → ℝ}
    (hlik : ∀ j o, 0 ≤ lik j o) : 0 ≤ gammaNorm r w lik :=
  gammaNorm_def r w lik ▸ Finset.sum_nonneg fun o _ ↦ unnormPost_nonneg hr0 hr1 hw.nonneg hlik o

/-- Token projecting `Z` onto `Option {z // z ∈ pts}` for finite-support measurability proofs. -/
def finiteToken {Z : Type*} [DecidableEq Z] (pts : Finset Z) (u : Z) :
    Option {z : Z // z ∈ pts} := if hu : u ∈ pts then some ⟨u, hu⟩ else none

/-- Functions vanishing outside `pts` induce equal likelihood profiles on equal `finiteToken`
histories. -/
lemma lik_eq_of_finiteToken {Z ι A : Type*} [DecidableEq Z] (pts : Finset Z)
    {L : A → Z → Option ι → ℝ} (hzero : ∀ a z o, z ∉ pts → L a z o = 0) {k : ℕ}
    (a : Fin k → A) {h₁ h₂ : Fin k → Z}
    (htok : (fun j ↦ finiteToken pts (h₁ j)) = (fun j ↦ finiteToken pts (h₂ j))) :
    (fun j : Fin k ↦ L (a j) (h₁ j)) = (fun j : Fin k ↦ L (a j) (h₂ j)) := by
  ext j o; have htj := congrFun htok j; by_cases hm₁ : h₁ j ∈ pts
  · have hm₂ : h₂ j ∈ pts := by_contra fun hn₂ ↦ by simp [finiteToken, hm₁, hn₂] at htj
    rw [show h₁ j = h₂ j by simpa [finiteToken, hm₁, hm₂, Subtype.ext_iff] using htj]
  · have hn₂ : h₂ j ∉ pts := fun hm₂ ↦ by simp [finiteToken, hm₁, hm₂] at htj
    rw [hzero _ _ o hm₁, hzero _ _ o hn₂]

/-- A function on `Fin k → Z` factoring through `finiteToken pts` is measurable whenever
singletons in `Z` are measurable. -/
lemma measurable_of_finiteToken_factor {Z β : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [DecidableEq Z] [MeasurableSpace β] [Inhabited β]
    (pts : Finset Z) (k : ℕ) {f : (Fin k → Z) → β}
    (hdep : ∀ h₁ h₂ : Fin k → Z,
      (fun j ↦ finiteToken pts (h₁ j)) = (fun j ↦ finiteToken pts (h₂ j)) → f h₁ = f h₂) :
    Measurable f := by
  let κ := Fin k → Option {z : Z // z ∈ pts}
  let proj : (Fin k → Z) → κ := fun h j ↦ finiteToken pts (h j)
  let g : κ → β := fun σ ↦ by
    classical
    exact if hex : ∃ h : Fin k → Z, proj h = σ then f hex.choose else default
  have heq : f = g ∘ proj := by
    ext h; have hex : ∃ h' : Fin k → Z, proj h' = proj h := ⟨h, rfl⟩
    dsimp only [Function.comp_apply, g]; simp only [hex, dite_true]
    exact (hdep _ h hex.choose_spec).symm
  have hproj : @Measurable (Fin k → Z) κ _ ⊤ proj := fun s _ ↦ by
    rw [show proj ⁻¹' s = ⋃ σ ∈ s, proj ⁻¹' ({σ} : Set κ) by ext h; simp]
    refine Set.Finite.measurableSet_biUnion (Set.toFinite s) fun σ _ ↦ ?_
    rw [show proj ⁻¹' ({σ} : Set κ) =
        ⋂ j : Fin k, (fun h : Fin k → Z ↦ h j) ⁻¹' (finiteToken pts ⁻¹' {σ j}) by
      ext h; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, proj]
      exact funext_iff]
    refine MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) ?_
    rcases hσ : σ j with _ | ⟨z, hz⟩
    · exact (show finiteToken pts ⁻¹' {none} = (pts : Set Z)ᶜ by ext u; simp [finiteToken]) ▸
        (Finset.measurableSet pts).compl
    · exact (show finiteToken pts ⁻¹' {some ⟨z, hz⟩} = {z} by
        ext u; by_cases hu : u ∈ pts
        · simp [finiteToken, hu, Subtype.ext_iff]
        · exact iff_of_false (by simp [finiteToken, hu]) (fun h ↦ hu (h ▸ hz))) ▸
        measurableSet_singleton z
  rw [heq]; exact (@measurable_from_top κ β _ g).comp hproj

/-- Appending `x` to an empty prefix `Fin.elim0` yields the constant `Fin 1` vector `fun _ ↦ x`. -/
lemma snoc_elim0_eq_const {X : Type*} (x : X) :
    Fin.snoc (α := fun _ ↦ X) (fun i ↦ Fin.elim0 i) x = fun _ : Fin 1 ↦ x := by
  ext i; fin_cases i; exact Fin.snoc_last _ _
private lemma snoc_const_eq {X : Type*} (m : ℕ) (x : X) :
    Fin.snoc (α := fun _ ↦ X) (fun _ : Fin m ↦ x) x = fun _ ↦ x := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
/-- Equality between the constant function `fun _ : Fin 1 ↦ y` and the singleton vector `![y]`. -/
lemma const_fin1_eq {β : Type*} (y : β) : (fun _ : Fin 1 ↦ y) = ![y] := by
  ext i; fin_cases i; rfl

/-- Any one-step Bayesian posterior predictive mixture measure is a probability measure. -/
lemma bayesStep_isProb {Z A : Type*} {n k : ℕ} [MeasurableSpace Z] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w) (lik : A → Z → Option (Fin n) → ℝ)
    (hlik : ∀ a z o, 0 ≤ lik a z o) (H : A → Option (Fin n) → Measure Z)
    (hH : ∀ a o, IsProbabilityMeasure (H a o)) (z₀ : Z) (a : Fin (k + 1) → A) (h : Fin k → Z) :
    IsProbabilityMeasure (if gammaNorm r w (fun j : Fin k ↦ lik (a (Fin.castSucc j)) (h j)) = 0
      then Measure.dirac z₀
      else Measure.sum fun o : Option (Fin n) ↦
        ENNReal.ofReal (postProb r w (fun j : Fin k ↦ lik (Fin.init a j) (h j)) o) •
          H (a (Fin.last k)) o) := by
  by_cases hγ : gammaNorm r w (fun j : Fin k ↦ lik (a (Fin.castSucc j)) (h j)) = 0
  · rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hγ)]; infer_instance
  · have hp := isProbDist_postProb hr0 hr1 hw (fun j o ↦ hlik _ _ o)
      (lt_of_le_of_ne (gammaNorm_nonneg hr0 hr1 hw fun j o ↦ hlik _ _ o) (Ne.symm hγ))
    rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hγ h')]; refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, fun o ↦ (hH (a (Fin.last k)) o).measure_univ, mul_one]
    exact hp.sum_ofReal

/-- Expansion of integration against a one-step Bayesian posterior predictive mixture when
`gammaNorm ≠ 0`. -/
lemma bayesStep_integral {Z A : Type*} {n k : ℕ} [MeasurableSpace Z] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w) (lik : A → Z → Option (Fin n) → ℝ)
    (hlik : ∀ a z o, 0 ≤ lik a z o) (H : A → Option (Fin n) → Measure Z) (z₀ : Z)
    (a : Fin (k + 1) → A) (h : Fin k → Z)
    (hγ : gammaNorm r w (fun j : Fin k ↦ lik (a (Fin.castSucc j)) (h j)) ≠ 0) (f : Z → ℝ)
    (hf : ∀ o : Option (Fin n), Integrable f (H (a (Fin.last k)) o)) :
    ∫ z, f z ∂(if gammaNorm r w (fun j : Fin k ↦ lik (a (Fin.castSucc j)) (h j)) = 0
        then Measure.dirac z₀
        else Measure.sum fun o : Option (Fin n) ↦
          ENNReal.ofReal (postProb r w (fun j : Fin k ↦ lik (Fin.init a j) (h j)) o) •
            H (a (Fin.last k)) o) =
      ∑ o : Option (Fin n), postProb r w (fun j : Fin k ↦ lik (Fin.init a j) (h j)) o *
        ∫ z, f z ∂(H (a (Fin.last k)) o) := by
  have hp' : IsProbDist (postProb r w (fun j : Fin k ↦ lik (Fin.init a j) (h j))) :=
    isProbDist_postProb hr0 hr1 hw (fun j o ↦ hlik _ _ o)
      (lt_of_le_of_ne (gammaNorm_nonneg hr0 hr1 hw fun j o ↦ hlik _ _ o) (Ne.symm hγ))
  have hint : Integrable f (Measure.sum fun o : Option (Fin n) ↦ ENNReal.ofReal
      (postProb r w (fun j : Fin k ↦ lik (Fin.init a j) (h j)) o) • H (a (Fin.last k)) o) :=
    integrable_sum_measure (fun o ↦ (hf o).smul_measure ENNReal.ofReal_ne_top) Summable.of_finite
  rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hγ h'), integral_sum_measure hint, tsum_fintype]
  exact Finset.sum_congr rfl fun o _ ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hp'.nonneg o)]

/-- Uniform upper bound `mmsGospa c ≤ c^2 / 2` for any Bernoulli Bayesian posterior mixture. -/
lemma bayesPost_mmsGospa_le {α Z A : Type*} {n m : ℕ} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] (x : Fin n → α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w)
    (lik : A → Z → Option (Fin n) → ℝ) (hlik : ∀ a z o, 0 ≤ lik a z o) {c : ℝ} (hc : 0 < c)
    (z : Fin m → Z) (a : Fin m → A) :
    mmsGospa c (hypMeasure (postProb r w (fun j : Fin m ↦ lik (a j) (z j))) x) ≤ c ^ 2 / 2 := by
  refine (mmsGospa_le_msGospa c _ ∅).trans ?_
  let L : Fin m → Option (Fin n) → ℝ := fun j ↦ lik (a j) (z j)
  by_cases hγ : gammaNorm r w L = 0
  · have hp0 : postProb r w L = 0 := by ext o; rw [Pi.zero_apply, postProb_def, hγ, div_zero]
    rw [show hypMeasure (postProb r w L) x = 0 by rw [hp0, hypMeasure_def]; simp, msGospa_def]
    simp only [integral_zero_measure]; positivity
  · have hp := isProbDist_postProb hr0 hr1 hw (fun j o ↦ hlik _ _ o)
      (lt_of_le_of_ne (gammaNorm_nonneg hr0 hr1 hw fun j o ↦ hlik _ _ o) (Ne.symm hγ))
    rw [msGospa_hypMeasure_empty hc hp x]; nlinarith [hp.nonneg none, sq_nonneg c]

end SharedHelpers

section AbstractIdealEquivalence

variable {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace (Finset α)] [MeasurableSpace Z]

/-- If an observed prefix `h` contains at least one outcome distinct from `φ`, then the
closed-loop Bellman value-to-go `bellmanOptValue` vanishes identically. -/
theorem bellmanOptValue_eq_zero_of_exists_ne [Nonempty A]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z) (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (φ : Z) (hpost_det : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A) (h : Fin l.1 → Z),
      (∃ j : Fin l.1, h j ≠ φ) →
        ∀ᵐ z_l ∂(step l.1 a h), mmsGospa c (post l (Fin.snoc h z_l) a) = 0)
    (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) (hne : ∃ j : Fin t, h j ≠ φ) :
    bellmanOptValue step T post c lam t ht a_pref h = 0 := by
  suffices H : ∀ (k t : ℕ) (_ : t + k = T) (ht : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z),
      (∃ j : Fin t, h j ≠ φ) → bellmanOptValue step T post c lam t ht a_pref h = 0 from
    H (T - t) t (by omega) ht a_pref h hne
  intro k; induction k with
  | zero => intro t hk ht a_pref h _; obtain rfl : t = T := by omega
            exact bellmanOptValue_self step _ post c lam ht a_pref h
  | succ k ih =>
      intro t hk ht a_pref h ⟨j, hj⟩; have ht1 : t + 1 ≤ T := by omega
      rw [bellmanOptValue_succ step T post c lam t ht ht1 a_pref h]
      refine (iInf_congr fun a_t ↦ integral_eq_zero_of_ae ?_).trans ciInf_const
      filter_upwards [hpost_det ⟨t, ht1⟩ (Fin.snoc a_pref a_t) h ⟨j, hj⟩] with z_t hz
      simp [hz, ih (t + 1) (by omega) ht1 (Fin.snoc a_pref a_t) (Fin.snoc h z_t)
        ⟨Fin.castSucc j, by simpa only [Fin.snoc_castSucc] using hj⟩]

/-- Under the no-detection hit condition (`z_t ≠ φ → mmsGospa = 0`), the conditional stage
expectation along `fun _ ↦ φ` reduces to `(step l.1 a (fun _ ↦ φ)).real {φ}` times the
no-detection stage cost. -/
theorem integral_stage_noDet_eq_real_singleton_mul [MeasurableSingletonClass Z]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) (φ : Z) (l : Fin T) (a : Fin (l.1 + 1) → A)
    (hpost_hit : ∀ᵐ z_l ∂(step l.1 a (fun _ ↦ φ)),
      z_l ≠ φ → mmsGospa c (post l (Fin.snoc (fun _ ↦ φ) z_l) a) = 0) :
    ∫ z_l : Z, mmsGospa c (post l (Fin.snoc (fun _ ↦ φ) z_l) a) ∂(step l.1 a (fun _ ↦ φ)) =
      (step l.1 a (fun _ ↦ φ)).real {φ} * mmsGospa c (post l (fun _ ↦ φ) a) := by
  have hae : (fun z_l : Z ↦ mmsGospa c (post l (Fin.snoc (fun _ ↦ φ) z_l) a)) =ᵐ[step l.1 a
      (fun _ ↦ φ)] Set.indicator {φ} (fun _ ↦ mmsGospa c (post l (fun _ ↦ φ) a)) := by
    filter_upwards [hpost_hit] with z_l hz_l; by_cases hz : z_l = φ
    · rw [hz, snoc_const_eq]; simp
    · simp [hz, hz_l hz]
  rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_singleton φ), smul_eq_mul]

/-- One-step no-detection Bellman chain equation: under both `hpost_det` and `hpost_hit`,
`bellmanOptValue` along `fun _ ↦ φ` weights the next stage and continuation strictly by the
no-detection probability `(step t ... (fun _ ↦ φ)).real {φ}`. -/
theorem bellmanOptValue_noDet_eq_real_singleton_chain [MeasurableSingletonClass Z] [Nonempty A]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (φ : Z) (hpost_det : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A) (h : Fin l.1 → Z),
      (∃ j : Fin l.1, h j ≠ φ) →
        ∀ᵐ z_l ∂(step l.1 a h), mmsGospa c (post l (Fin.snoc h z_l) a) = 0)
    (hpost_hit : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A), ∀ᵐ z_l ∂(step l.1 a (fun _ ↦ φ)),
      z_l ≠ φ → mmsGospa c (post l (Fin.snoc (fun _ ↦ φ) z_l) a) = 0)
    (t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) :
    bellmanOptValue step T post c lam t ht a_pref (fun _ ↦ φ) =
      ⨅ a_t : A, (step t (Fin.snoc a_pref a_t) (fun _ ↦ φ)).real {φ} *
        (lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (fun _ ↦ φ) (Fin.snoc a_pref a_t)) +
          bellmanOptValue step T post c lam (t + 1) ht1 (Fin.snoc a_pref a_t) (fun _ ↦ φ)) := by
  rw [bellmanOptValue_succ step T post c lam t ht ht1 a_pref (fun _ ↦ φ)]
  refine iInf_congr fun a_t ↦ ?_
  have hae : (fun z_t : Z ↦ lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc (fun _ ↦ φ) z_t)
        (Fin.snoc a_pref a_t)) + bellmanOptValue step T post c lam (t + 1) ht1
        (Fin.snoc a_pref a_t) (Fin.snoc (fun _ ↦ φ) z_t)) =ᵐ[step t (Fin.snoc a_pref a_t)
        (fun _ ↦ φ)] Set.indicator {φ} (fun _ ↦ lam ^ t * mmsGospa c (post ⟨t, ht1⟩
        (fun _ ↦ φ) (Fin.snoc a_pref a_t)) + bellmanOptValue step T post c lam (t + 1) ht1
        (Fin.snoc a_pref a_t) (fun _ ↦ φ)) := by
    filter_upwards [hpost_hit ⟨t, ht1⟩ (Fin.snoc a_pref a_t)] with z_t hz_t
    by_cases hz : z_t = φ
    · rw [hz, snoc_const_eq]; simp
    · have hne : ∃ j : Fin (t + 1), Fin.snoc (α := fun _ ↦ Z) (fun _ ↦ φ) z_t j ≠ φ :=
        ⟨Fin.last t, by simpa only [Fin.snoc_last] using hz⟩
      simp [hz, hz_t hz, bellmanOptValue_eq_zero_of_exists_ne step T post c lam φ hpost_det
        (t + 1) ht1 (Fin.snoc a_pref a_t) (Fin.snoc (fun _ ↦ φ) z_t) hne]
  rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_singleton φ), smul_eq_mul]

section IdealEquivCore

variable (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
  [∀ k a, IsMarkovKernel (step k a)] (T : ℕ)
  (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α)) (c : ℝ)
  (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
    Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
  (hbdd : ∃ M : ℝ, ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
    mmsGospa c (post l z a) ≤ M) (φ : Z)
  (hpost_det : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A) (h : Fin l.1 → Z),
    (∃ j : Fin l.1, h j ≠ φ) →
      ∀ᵐ z_l ∂(step l.1 a h), mmsGospa c (post l (Fin.snoc h z_l) a) = 0)

include hmeas hbdd hpost_det

/-- If an observed prefix `h` contains at least one detection outcome distinct from `φ`, then the
open-loop cost-to-go `openLoopCost` vanishes identically. -/
theorem openLoopCost_eq_zero_of_exists_ne (lam : ℝ) (t : ℕ) (ht : t ≤ T) (a : Fin T → A)
    (h : Fin t → Z) (hne : ∃ j : Fin t, h j ≠ φ) :
    openLoopCost step T post c lam t ht a h = 0 := by
  suffices H : ∀ (k t : ℕ) (_ : t + k = T) (ht : t ≤ T) (a : Fin T → A) (h : Fin t → Z),
      (∃ j : Fin t, h j ≠ φ) → openLoopCost step T post c lam t ht a h = 0 from
    H (T - t) t (by omega) ht a h hne
  intro k; induction k with
  | zero => intro t hk ht a h _; obtain rfl : t = T := by omega
            exact openLoopCost_self step _ post c lam ht a h
  | succ k ih =>
      intro t hk ht a h ⟨j, hj⟩; have ht1 : t + 1 ≤ T := by omega
      rw [openLoopCost_succ_eq step T post c lam hmeas hbdd t ht ht1 a h]
      have hfst : ∫ z_t : Z, lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t)
          (prefixFun (t + 1) ht1 a)) ∂(step t (prefixFun (t + 1) ht1 a) h) = 0 :=
        integral_eq_zero_of_ae <| by
          filter_upwards [hpost_det ⟨t, ht1⟩ (prefixFun (t + 1) ht1 a) h ⟨j, hj⟩] with z_t hz
          simp [hz]
      simp [hfst, fun z_t ↦ ih (t + 1) (by omega) ht1 a (Fin.snoc h z_t)
        ⟨Fin.castSucc j, by simpa only [Fin.snoc_castSucc] using hj⟩]

/-- If an observed prefix `h` contains at least one outcome distinct from `φ`, then the optimal
open-loop value-to-go `openLoopOptValue` equals `0`. -/
theorem openLoopOptValue_eq_zero_of_exists_ne [Nonempty A] (lam : ℝ) (t : ℕ) (ht : t ≤ T)
    (a_pref : Fin t → A) (h : Fin t → Z) (hne : ∃ j : Fin t, h j ≠ φ) :
    openLoopOptValue step T post c lam t ht a_pref h = 0 := by
  rw [openLoopOptValue_def]; simp_rw [fun b ↦ openLoopCost_eq_zero_of_exists_ne step T post c
    hmeas hbdd φ hpost_det lam t ht (appendVec ht a_pref b) h hne]; exact ciInf_const

private lemma iInf_integral_openLoop_snoc_noDet [Finite A] [Nonempty A] (lam : ℝ) (t : ℕ)
    (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) (a_t : A) :
    (⨅ b : Fin (T - (t + 1)) → A, ∫ z_t : Z, openLoopCost step T post c lam (t + 1) ht1
      (appendVec ht1 (Fin.snoc a_pref a_t) b) (Fin.snoc (fun _ ↦ φ) z_t)
      ∂(step t (Fin.snoc a_pref a_t) (fun _ ↦ φ))) =
      ∫ z_t : Z, openLoopOptValue step T post c lam (t + 1) ht1 (Fin.snoc a_pref a_t)
        (Fin.snoc (fun _ ↦ φ) z_t) ∂(step t (Fin.snoc a_pref a_t) (fun _ ↦ φ)) := by
  classical
  obtain ⟨M, hM⟩ := hbdd; have : Fintype (Fin (T - (t + 1)) → A) := Fintype.ofFinite _
  let Φ : Z → (Fin (T - (t + 1)) → A) → ℝ := fun z_t b ↦ openLoopCost step T post c lam
    (t + 1) ht1 (appendVec ht1 (Fin.snoc a_pref a_t) b) (Fin.snoc (fun _ ↦ φ) z_t)
  have hint_Φ : ∀ b, Integrable (fun z_t ↦ Φ z_t b)
      (step t (Fin.snoc a_pref a_t) (fun _ ↦ φ)) := fun b ↦ by
    let hmb := openLoopCost_measurable_bound step T post c lam hmeas hM (t + 1) ht1
      (appendVec ht1 (Fin.snoc a_pref a_t) b)
    exact integrable_of_measurable_of_bound (hmb.1.comp (measurable_finSnoc_right _)) fun _ ↦
      hmb.2 _
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_min_image Finset.univ (Φ φ) Finset.univ_nonempty
  have hae : ∀ᵐ z_t ∂(step t (Fin.snoc a_pref a_t) (fun _ ↦ φ)), ∀ b, Φ z_t b₀ ≤ Φ z_t b :=
    ae_of_all _ fun z_t b ↦ by
      by_cases hz : z_t = φ
      · rw [hz]; exact hb₀ b (Finset.mem_univ b)
      · have hne : ∃ j : Fin (t + 1), Fin.snoc (α := fun _ ↦ Z) (fun _ ↦ φ) z_t j ≠ φ :=
          ⟨Fin.last t, by simpa only [Fin.snoc_last] using hz⟩
        dsimp only [Φ]; rw [openLoopCost_eq_zero_of_exists_ne step T post c hmeas ⟨M, hM⟩ φ
          hpost_det lam (t + 1) ht1 _ _ hne, openLoopCost_eq_zero_of_exists_ne step T post c
          hmeas ⟨M, hM⟩ φ hpost_det lam (t + 1) ht1 _ _ hne]
  simpa only [openLoopOptValue_def] using
    (iInf_integral_eq_integral_iInf_of_ae_min hint_Φ hae).symm

/-- Along any no-detection history `fun _ ↦ φ`, the closed-loop Bellman value-to-go equals the
open-loop optimal value-to-go at every time step `t ≤ T`. -/
theorem bellmanOptValue_noDet_eq_openLoopOptValue_noDet [Finite A] [Nonempty A] (lam : ℝ)
    (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) :
    bellmanOptValue step T post c lam t ht a_pref (fun _ ↦ φ) =
      openLoopOptValue step T post c lam t ht a_pref (fun _ ↦ φ) := by
  suffices H : ∀ (k t : ℕ) (_ : t + k = T) (ht : t ≤ T) (a_pref : Fin t → A),
      bellmanOptValue step T post c lam t ht a_pref (fun _ ↦ φ) =
        openLoopOptValue step T post c lam t ht a_pref (fun _ ↦ φ) from
    H (T - t) t (by omega) ht a_pref
  intro k; induction k with
  | zero => intro t hk ht a_pref; obtain rfl : t = T := by omega
            rw [bellmanOptValue_self, openLoopOptValue_self]
  | succ k ih =>
      intro t hk ht a_pref; obtain ⟨M, hM⟩ := hbdd; have ht1 : t + 1 ≤ T := by omega
      rw [bellmanOptValue_succ step T post c lam t ht ht1 a_pref (fun _ ↦ φ),
        openLoopOptValue_succ_eq step T post c lam hmeas ⟨M, hM⟩ t ht ht1 a_pref (fun _ ↦ φ)]
      refine iInf_congr fun a_t ↦ ?_
      rw [integral_add
        (stage_snoc_integrable step T post c lam hmeas hM t ht1 a_pref a_t (fun _ ↦ φ))
        (bellmanOptValue_integrable_snoc step T post c lam hmeas hM t ht1 a_pref a_t (fun _ ↦ φ)),
        iInf_integral_openLoop_snoc_noDet step T post c hmeas ⟨M, hM⟩ φ hpost_det lam t ht1
        a_pref a_t]
      have hpt : ∀ z_t : Z, bellmanOptValue step T post c lam (t + 1) ht1 (Fin.snoc a_pref a_t)
            (Fin.snoc (fun _ ↦ φ) z_t) = openLoopOptValue step T post c lam (t + 1) ht1
            (Fin.snoc a_pref a_t) (Fin.snoc (fun _ ↦ φ) z_t) := fun z_t ↦ by
        by_cases hz : z_t = φ
        · rw [hz, snoc_const_eq]; exact ih (t + 1) (by omega) ht1 (Fin.snoc a_pref a_t)
        · have hne : ∃ j : Fin (t + 1), Fin.snoc (α := fun _ ↦ Z) (fun _ ↦ φ) z_t j ≠ φ :=
            ⟨Fin.last t, by simpa only [Fin.snoc_last] using hz⟩
          rw [bellmanOptValue_eq_zero_of_exists_ne step T post c lam φ hpost_det (t + 1) ht1 _ _
              hne, openLoopOptValue_eq_zero_of_exists_ne step T post c hmeas ⟨M, hM⟩ φ hpost_det
              lam (t + 1) ht1 _ _ hne]
      congr 1; exact integral_congr_ae (ae_of_all _ hpt)

/-- Horizon-start equality `\hat{V}_{1:T}^\star = V_{1:T}^\star` in `openLoopOptValue` form under
ideal-measurement detection vanishing (Appendix Proposition). -/
theorem bellmanOptValue_zero_eq_openLoopOptValue_zero_of_ideal [Finite A] [Nonempty A]
    (lam : ℝ) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    bellmanOptValue step T post c lam 0 (Nat.zero_le T) a₀ h₀ =
      openLoopOptValue step T post c lam 0 (Nat.zero_le T) a₀ h₀ := by
  rw [show h₀ = fun _ : Fin 0 ↦ φ from Subsingleton.elim _ _]
  exact bellmanOptValue_noDet_eq_openLoopOptValue_noDet step T post c hmeas hbdd φ hpost_det lam
    0 (Nat.zero_le T) a₀

/-- Horizon-start equality `\hat{V}_{1:T}^\star = V_{1:T}^\star = \inf_a \mathrm{AMMS-GOSPA}(a)`
under ideal-measurement assumptions (Appendix Proposition). -/
theorem bellmanOptValue_eq_openLoopOptValue_of_ideal [Finite A] [Nonempty A]
    {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    bellmanOptValue step T post c lam 0 (Nat.zero_le T) a₀ h₀ =
      ⨅ a : Fin T → A, ammsGospaMulti c lam T step post a := by
  rw [bellmanOptValue_zero_eq_openLoopOptValue_zero_of_ideal step T post c hmeas hbdd φ
    hpost_det lam a₀ h₀, openLoopOptValue_zero_eq step T post c hlam a₀ h₀]

/-- Equality of closed-loop and open-loop first-step action objectives for every `a₁ : A` under
ideal-measurement assumptions (Appendix Proposition). -/
theorem bellmanFirstObj_eq_openLoopFirstObj_of_ideal [Finite A] [Nonempty A]
    (hT : 1 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam) (a₁ : A) :
    bellmanFirstObj step T hT post c lam a₁ = openLoopFirstObj step T hT post c lam a₁ := by
  classical
  have : Fintype (Fin (T - 1) → A) := Fintype.ofFinite _
  obtain ⟨M, hM⟩ := hbdd; rw [openLoopFirstObj_def]
  have hcost : ∀ b : Fin (T - 1) → A, ammsGospaMulti c lam T step post
        (appendVec hT (fun _ : Fin 1 ↦ a₁) b) =
      (∫ z₁ : Z, mmsGospa c (post ⟨0, hT⟩ (fun _ ↦ z₁) (fun _ ↦ a₁))
          ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i))) +
        ∫ z₁ : Z, openLoopCost step T post c lam 1 hT
            (appendVec hT (fun _ : Fin 1 ↦ a₁) b) (fun _ ↦ z₁)
          ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i)) := fun b ↦ by
    rw [← openLoopCost_zero_eq_ammsGospaMulti step T post c hlam _ (fun i ↦ Fin.elim0 i),
      openLoopCost_succ_eq step T post c lam hmeas ⟨M, hM⟩ 0 (Nat.zero_le T) hT _
        (fun i ↦ Fin.elim0 i), prefixFun_appendVec]
    simp_rw [pow_zero, one_mul, snoc_elim0_eq_const]
  simp_rw [hcost]; rw [const_add_ciInf _ (Finite.bddBelow_range _)]
  have helim : (fun _ : Fin 0 ↦ φ) = fun i ↦ Fin.elim0 i := Subsingleton.elim _ _
  have hswap' : (⨅ b : Fin (T - 1) → A, ∫ z₁ : Z, openLoopCost step T post c lam 1 hT
        (appendVec hT (fun _ : Fin 1 ↦ a₁) b) (fun _ ↦ z₁)
        ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i))) =
      ∫ z₁ : Z, openLoopOptValue step T post c lam 1 hT (fun _ ↦ a₁) (fun _ ↦ z₁)
        ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i)) := by
    simpa only [Nat.zero_add, helim, snoc_elim0_eq_const] using
      iInf_integral_openLoop_snoc_noDet step T post c hmeas ⟨M, hM⟩ φ hpost_det lam
        0 hT (fun i ↦ Fin.elim0 i) a₁
  have hpt : ∀ z₁ : Z, openLoopOptValue step T post c lam 1 hT (fun _ ↦ a₁) (fun _ ↦ z₁) =
      bellmanOptValue step T post c lam 1 hT (fun _ ↦ a₁) (fun _ ↦ z₁) := fun z₁ ↦ by
    by_cases hz : z₁ = φ
    · rw [hz]; exact (bellmanOptValue_noDet_eq_openLoopOptValue_noDet step T post c hmeas
        ⟨M, hM⟩ φ hpost_det lam 1 hT (fun _ ↦ a₁)).symm
    · have hne : ∃ j : Fin 1, (fun _ : Fin 1 ↦ z₁) j ≠ φ := ⟨0, hz⟩
      rw [openLoopOptValue_eq_zero_of_exists_ne step T post c hmeas ⟨M, hM⟩ φ hpost_det lam
          1 hT (fun _ ↦ a₁) _ hne, bellmanOptValue_eq_zero_of_exists_ne step T post c lam φ
          hpost_det 1 hT (fun _ ↦ a₁) _ hne]
  rw [hswap']; simp_rw [hpt]
  have hst_int := stage_snoc_integrable step T post c lam hmeas hM 0 hT
    (fun i ↦ Fin.elim0 i) a₁ (fun i ↦ Fin.elim0 i)
  simp only [pow_zero, one_mul, snoc_elim0_eq_const] at hst_int
  have hbell_int := bellmanOptValue_integrable_snoc step T post c lam hmeas hM 0 hT
    (fun i ↦ Fin.elim0 i) a₁ (fun i ↦ Fin.elim0 i)
  simp only [snoc_elim0_eq_const] at hbell_int
  rw [← integral_add hst_int hbell_int, bellmanFirstObj_def]

/-- Equivalence of optimal first-step actions `\hat{a}_1^\star = a_1^\star` under
ideal-measurement assumptions (Appendix Proposition). -/
theorem isMinOnUniv_bellmanFirstObj_iff_openLoopFirstObj_of_ideal [Finite A] [Nonempty A]
    (hT : 1 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam) (a₁ : A) :
    IsMinOnUniv (bellmanFirstObj step T hT post c lam) a₁ ↔
      IsMinOnUniv (openLoopFirstObj step T hT post c lam) a₁ := by
  simp only [isMinOnUniv_iff, bellmanFirstObj_eq_openLoopFirstObj_of_ideal step T post c hmeas
    hbdd φ hpost_det hT hlam]

end IdealEquivCore

end AbstractIdealEquivalence

section IdealBernoulliInstantiation

/-- Ideal single-step measurement likelihood (`Σ = 0`, `λ_FA = 0`, allowing `P_d < 1`) over
`Option α`, where `none` represents an empty measurement and `some y` represents an exact target
detection at `y`. -/
def idealLik {α A : Type*} {n : ℕ} (x : Fin n → α) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : A) : Option α → Option (Fin n) → ℝ
  | none, o => detProbStep Pd fov x a o false
  | some _, none => 0
  | some y, some i => if x i ∈ fov a ∧ x i = y then Pd else 0

/-- Evaluation of `idealLik` at empty measurement `none`. -/
@[simp] lemma idealLik_none {α A : Type*} {n : ℕ} (x : Fin n → α) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : A) (o : Option (Fin n)) :
    idealLik x Pd fov a none o = detProbStep Pd fov x a o false := by rfl

/-- Evaluation of `idealLik` at detection `some y` under the no-target hypothesis `none`. -/
@[simp] lemma idealLik_some_none {α A : Type*} {n : ℕ} (x : Fin n → α) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : A) (y : α) :
    idealLik x Pd fov a (some y) none = 0 := by rfl

/-- Evaluation of `idealLik` at detection `some y` under target hypothesis `some i`. -/
@[simp] lemma idealLik_some_some {α A : Type*} {n : ℕ} (x : Fin n → α) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : A) (y : α) (i : Fin n) :
    idealLik x Pd fov a (some y) (some i) = if x i ∈ fov a ∧ x i = y then Pd else 0 := by rfl

/-- Nonnegativity of `idealLik` whenever `0 ≤ Pd ≤ 1`. -/
lemma idealLik_nonneg {α A : Type*} {n : ℕ} (x : Fin n → α) {Pd : ℝ} (h0 : 0 ≤ Pd) (h1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : A) (z : Option α)
    (o : Option (Fin n)) : 0 ≤ idealLik x Pd fov a z o := by
  cases z with
  | none => exact (isProbDist_detProbStep fov x a o h0 h1).nonneg false
  | some y => cases o <;> simp; split_ifs <;> linarith

/-- Hypothesis-conditional single-step ideal measurement law on `Option α`. -/
noncomputable def idealHypMeas {α A : Type*} {n : ℕ} (x : Fin n → α)
    [MeasurableSpace (Option α)] (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    (a : A) (o : Option (Fin n)) : Measure (Option α) :=
  match o with
  | none => Measure.dirac none
  | some i => if x i ∈ fov a then ENNReal.ofReal (1 - Pd) • Measure.dirac none +
      ENNReal.ofReal Pd • Measure.dirac (some (x i)) else Measure.dirac none

/-- Unfolding of `idealHypMeas`. -/
lemma idealHypMeas_def {α A : Type*} {n : ℕ} (x : Fin n → α) [MeasurableSpace (Option α)]
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (a : A)
    (o : Option (Fin n)) :
    idealHypMeas x Pd fov a o = match o with
      | none => Measure.dirac none
      | some i => if x i ∈ fov a then ENNReal.ofReal (1 - Pd) • Measure.dirac none +
          ENNReal.ofReal Pd • Measure.dirac (some (x i)) else Measure.dirac none := by rfl

/-- `idealHypMeas` is a probability measure whenever `0 ≤ Pd ≤ 1`. -/
lemma isProbabilityMeasure_idealHypMeas {α A : Type*} {n : ℕ} (x : Fin n → α)
    [MeasurableSpace (Option α)] {Pd : ℝ} (h0 : 0 ≤ Pd) (h1 : Pd ≤ 1) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] (a : A) (o : Option (Fin n)) :
    IsProbabilityMeasure (idealHypMeas x Pd fov a o) := by
  refine ⟨?_⟩; cases o with
  | none => simp [idealHypMeas_def]
  | some i =>
      rw [idealHypMeas_def]; dsimp only; split_ifs
      · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0]; simp
      · simp

/-- Integrating any real function against `idealHypMeas` expands as the exact weighted average
over `none` and `some (x i)`. -/
lemma integral_idealHypMeas {α A : Type*} {n : ℕ} (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] {Pd : ℝ} (h0 : 0 ≤ Pd)
    (h1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (a : A)
    (o : Option (Fin n)) (f : Option α → ℝ) :
    ∫ z, f z ∂(idealHypMeas x Pd fov a o) = match o with
      | none => f none
      | some i => if x i ∈ fov a then (1 - Pd) * f none + Pd * f (some (x i)) else f none := by
  cases o with
  | none => rw [idealHypMeas_def]; exact integral_dirac f none
  | some i =>
      rw [idealHypMeas_def]; dsimp only; split_ifs
      · rw [integral_add_measure
            ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
            ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
            smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h1),
            ENNReal.toReal_ofReal h0]
      · exact integral_dirac f none

/-- Exact Bayesian posterior probability distribution over target hypotheses `Option (Fin n)`
for ideal measurements `z : Fin m → Option α` and actions `a : Fin m → A`. -/
noncomputable def idealPostProb {α A : Type*} {n m : ℕ} (x : Fin n → α) (r : ℝ) (w : Fin n → ℝ)
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α]
    (z : Fin m → Option α) (a : Fin m → A) : Option (Fin n) → ℝ :=
  postProb r w (fun j : Fin m ↦ idealLik x Pd fov (a j) (z j))

/-- Unfolding of `idealPostProb`. -/
lemma idealPostProb_def {α A : Type*} {n m : ℕ} (x : Fin n → α) (r : ℝ) (w : Fin n → ℝ)
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α]
    (z : Fin m → Option α) (a : Fin m → A) :
    idealPostProb x r w Pd fov z a =
      postProb r w (fun j : Fin m ↦ idealLik x Pd fov (a j) (z j)) := by rfl

/-- Target-hypothesis posterior mixture measure `idealPost` on `Finset α` induced by ideal
measurements `z : Fin m → Option α` and actions `a : Fin m → A`. -/
noncomputable def idealPost {α A : Type*} {n m : ℕ} [MeasurableSpace (Finset α)]
    (x : Fin n → α) (r : ℝ) (w : Fin n → ℝ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (z : Fin m → Option α) (a : Fin m → A) :
    Measure (Finset α) := hypMeasure (idealPostProb x r w Pd fov z a) x

/-- Unfolding of `idealPost`. -/
lemma idealPost_def {α A : Type*} {n m : ℕ} [MeasurableSpace (Finset α)]
    (x : Fin n → α) (r : ℝ) (w : Fin n → ℝ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (z : Fin m → Option α) (a : Fin m → A) :
    idealPost x r w Pd fov z a = hypMeasure (idealPostProb x r w Pd fov z a) x := by rfl

/-- Whenever at least one measurement `z j` is a detection (`z j ≠ none`), the ideal posterior
`idealPost` has zero MMS-GOSPA error (`mmsGospa c (idealPost ...) = 0`) pointwise. -/
theorem idealPost_mmsGospa_eq_zero_of_exists_some {α A : Type*} {n m : ℕ} [PseudoMetricSpace α]
    [DecidableEq α] [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (x : Fin n → α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w)
    {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    (c : ℝ) {z : Fin m → Option α} (a : Fin m → A) (hz : ∃ j : Fin m, z j ≠ none) :
    mmsGospa c (idealPost x r w Pd fov z a) = 0 := by
  obtain ⟨j₀, hj₀⟩ := hz; rcases Option.ne_none_iff_exists'.mp hj₀ with ⟨y, hy⟩
  let lik : Fin m → Option (Fin n) → ℝ := fun j ↦ idealLik x Pd fov (a j) (z j)
  have hlik : ∀ j o, 0 ≤ lik j o := fun j o ↦ idealLik_nonneg x hPd0 hPd1 fov (a j) (z j) o
  by_cases hγ : gammaNorm r w lik = 0
  · have hp0 : idealPostProb x r w Pd fov z a = 0 := by
      ext o; rw [Pi.zero_apply, idealPostProb_def, postProb_def, hγ, div_zero]
    rw [show idealPost x r w Pd fov z a = 0 by rw [idealPost_def, hp0, hypMeasure_def]; simp,
      mmsGospa_zero_measure]
  · have hp : IsProbDist (idealPostProb x r w Pd fov z a) := isProbDist_postProb hr0 hr1 hw hlik
      (lt_of_le_of_ne (gammaNorm_nonneg hr0 hr1 hw hlik) (Ne.symm hγ))
    have hnone : idealPostProb x r w Pd fov z a none = 0 := by
      rw [idealPostProb_def, postProb_def, unnormPost_def,
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hy]), mul_zero, zero_div]
    have hne : ∀ i : Fin n, x i ≠ y → idealPostProb x r w Pd fov z a (some i) = 0 := fun i hn ↦ by
      rw [idealPostProb_def, postProb_def, unnormPost_def,
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hy, hn]), mul_zero, zero_div]
    have hms : msGospa c (idealPost x r w Pd fov z a) {y} = 0 := by
      rw [idealPost_def, msGospa_hypMeasure c hp x {y}, hnone, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hxy : x i = y
      · by_cases hc : 0 < c <;> simp [hxy, hc, Metric.gospaDist_self, Metric.gospaDist_of_not_pos]
      · rw [hne i hxy, zero_mul]
    exact le_antisymm ((mmsGospa_le_msGospa c _ {y}).trans_eq hms) (mmsGospa_nonneg c _)

/-- Uniform upper bound `mmsGospa c (idealPost ...) ≤ c ^ 2 / 2` everywhere. -/
theorem idealPost_mmsGospa_le {α A : Type*} {n m : ℕ} [PseudoMetricSpace α] [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] (x : Fin n → α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w)
    {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    {c : ℝ} (hc : 0 < c) (z : Fin m → Option α) (a : Fin m → A) :
    mmsGospa c (idealPost x r w Pd fov z a) ≤ c ^ 2 / 2 :=
  bayesPost_mmsGospa_le x hr0 hr1 hw (idealLik x Pd fov)
    (fun b u o ↦ idealLik_nonneg x hPd0 hPd1 fov b u o) hc z a

/-- Measurability of `z ↦ mmsGospa c (idealPost x r w Pd fov z a)` on `Fin m → Option α`. -/
theorem measurable_idealPost_mmsGospa {α A : Type*} {n m : ℕ} [PseudoMetricSpace α]
    [DecidableEq α] [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (x : Fin n → α) [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w) {Pd : ℝ}
    (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    (c : ℝ) (a : Fin m → A) :
    Measurable (fun z : Fin m → Option α ↦ mmsGospa c (idealPost x r w Pd fov z a)) := by
  classical
  rw [show (fun z : Fin m → Option α ↦ mmsGospa c (idealPost x r w Pd fov z a)) = fun z ↦
      if z = fun _ ↦ none then mmsGospa c (idealPost x r w Pd fov (fun _ ↦ none) a) else 0 by
    ext z; split_ifs with hz
    · rw [hz]
    · exact idealPost_mmsGospa_eq_zero_of_exists_some x hr0 hr1 hw hPd0 hPd1 fov c a
        (Function.ne_iff.mp hz)]
  exact Measurable.ite (measurableSet_pi_singleton m (none : Option α))
    measurable_const measurable_const

/-- Causal predictive single-step measurement distribution given history `h : Fin k → Option α`
and actions `a : Fin (k + 1) → A`, defaulting to `Measure.dirac none` on zero-probability
histories (`gammaNorm = 0`). -/
noncomputable def idealStepMeasure {α A : Type*} {n k : ℕ} (x : Fin n → α)
    [MeasurableSpace (Option α)] (r : ℝ) (w : Fin n → ℝ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : Fin (k + 1) → A)
    (h : Fin k → Option α) : Measure (Option α) :=
  if gammaNorm r w (fun j : Fin k ↦ idealLik x Pd fov (a (Fin.castSucc j)) (h j)) = 0 then
    Measure.dirac none
  else Measure.sum fun o : Option (Fin n) ↦
    ENNReal.ofReal (idealPostProb x r w Pd fov h (Fin.init a) o) •
      idealHypMeas x Pd fov (a (Fin.last k)) o

/-- Unfolding of `idealStepMeasure`. -/
lemma idealStepMeasure_def {α A : Type*} {n k : ℕ} (x : Fin n → α)
    [MeasurableSpace (Option α)] (r : ℝ) (w : Fin n → ℝ) (Pd : ℝ) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : Fin (k + 1) → A)
    (h : Fin k → Option α) : idealStepMeasure x r w Pd fov a h =
      if gammaNorm r w (fun j : Fin k ↦ idealLik x Pd fov (a (Fin.castSucc j)) (h j)) = 0 then
        Measure.dirac none
      else Measure.sum fun o : Option (Fin n) ↦
        ENNReal.ofReal (idealPostProb x r w Pd fov h (Fin.init a) o) •
          idealHypMeas x Pd fov (a (Fin.last k)) o := by rfl

/-- `idealStepMeasure` is always a probability measure when `0 ≤ r ≤ 1`, `IsProbDist w`, and
`0 ≤ Pd ≤ 1`. -/
lemma isProbabilityMeasure_idealStepMeasure {α A : Type*} {n k : ℕ} (x : Fin n → α)
    [MeasurableSpace (Option α)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ}
    (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1) (fov : A → Set α)
    [∀ a, DecidablePred (· ∈ fov a)] [DecidableEq α] (a : Fin (k + 1) → A)
    (h : Fin k → Option α) :
    IsProbabilityMeasure (idealStepMeasure x r w Pd fov a h) :=
  idealStepMeasure_def x r w Pd fov a h ▸ bayesStep_isProb hr0 hr1 hw (idealLik x Pd fov)
    (fun b u o ↦ idealLik_nonneg x hPd0 hPd1 fov b u o) (idealHypMeas x Pd fov)
    (fun b o ↦ isProbabilityMeasure_idealHypMeas x hPd0 hPd1 fov b o) none a h

/-- Measurability of `h ↦ idealStepMeasure x r w Pd fov a h` via factoring through the finite
support `{none} ∪ range (some ∘ x)`. -/
lemma measurable_idealStepMeasure {α A : Type*} {n k : ℕ} [DecidableEq α] (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] (r : ℝ) (w : Fin n → ℝ)
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (a : Fin (k + 1) → A) :
    Measurable (idealStepMeasure x r w Pd fov a) := by
  let pts : Finset (Option α) := insert none (Finset.univ.image fun i : Fin n ↦ some (x i))
  refine measurable_of_finiteToken_factor pts k fun h₁ h₂ htok ↦ ?_
  have hzero : ∀ b u o, u ∉ pts → idealLik x Pd fov b u o = 0 := fun b u o hu ↦ by
    rcases u with _ | y; · exact absurd (Finset.mem_insert_self none _) hu
    rcases o with _ | i; · simp
    rw [idealLik_some_some]; split_ifs with h
    · exact absurd (Finset.mem_insert_of_mem <|
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [h.2]⟩) hu
    · rfl
  have hlik := lik_eq_of_finiteToken pts hzero (Fin.init a) htok
  simp only [idealStepMeasure_def, idealPostProb_def]
  rw [hlik, show (fun j : Fin k ↦ idealLik x Pd fov (a (Fin.castSucc j)) (h₁ j)) =
    fun j : Fin k ↦ idealLik x Pd fov (a (Fin.castSucc j)) (h₂ j) from hlik]

/-- Integration against `idealStepMeasure` when `gammaNorm ≠ 0` (for any real-valued function
`f`). -/
lemma integral_idealStepMeasure {α A : Type*} {n k : ℕ} [DecidableEq α] (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (a : Fin (k + 1) → A)
    (h : Fin k → Option α)
    (hγ : gammaNorm r w (fun j : Fin k ↦ idealLik x Pd fov (a (Fin.castSucc j)) (h j)) ≠ 0)
    (f : Option α → ℝ) :
    ∫ z, f z ∂(idealStepMeasure x r w Pd fov a h) =
      ∑ o : Option (Fin n), idealPostProb x r w Pd fov h (Fin.init a) o *
        ∫ z, f z ∂(idealHypMeas x Pd fov (a (Fin.last k)) o) := by
  rw [idealStepMeasure_def]
  refine bayesStep_integral hr0 hr1 hw (idealLik x Pd fov)
    (fun b u o ↦ idealLik_nonneg x hPd0 hPd1 fov b u o) (idealHypMeas x Pd fov) none a h hγ f
    fun o ↦ ?_
  rw [idealHypMeas_def]; rcases o with _ | i
  · exact integrable_dirac eNorm_lt_top
  · dsimp only; split_ifs
    · exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    · exact integrable_dirac eNorm_lt_top

/-- Causal Markov transition kernel for the Bernoulli ideal-measurement model (`Σ = 0`,
`λ_FA = 0`, allowing `0 ≤ Pd ≤ 1`). -/
noncomputable def idealStepKernel {α A : Type*} {n : ℕ} [DecidableEq α] (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] (r : ℝ) (w : Fin n → ℝ)
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (k : ℕ) (a : Fin (k + 1) → A) :
    Kernel (Fin k → Option α) (Option α) :=
  Kernel.mk (idealStepMeasure x r w Pd fov a) (measurable_idealStepMeasure x r w Pd fov a)

/-- Evaluation of `idealStepKernel`. -/
@[simp] lemma idealStepKernel_apply {α A : Type*} {n : ℕ} [DecidableEq α] (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] (r : ℝ) (w : Fin n → ℝ)
    (Pd : ℝ) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (k : ℕ) (a : Fin (k + 1) → A)
    (h : Fin k → Option α) :
    idealStepKernel x r w Pd fov k a h = idealStepMeasure x r w Pd fov a h := by rfl

/-- `idealStepKernel` is a Markov kernel whenever `0 ≤ r ≤ 1`, `IsProbDist w`, and
`0 ≤ Pd ≤ 1`. -/
lemma isMarkovKernel_idealStepKernel {α A : Type*} {n : ℕ} [DecidableEq α] (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (k : ℕ) (a : Fin (k + 1) → A) :
    IsMarkovKernel (idealStepKernel x r w Pd fov k a) :=
  IsMarkovKernel.mk fun h ↦ isProbabilityMeasure_idealStepMeasure x hr0 hr1 hw hPd0 hPd1 fov a h

private lemma idealBernoulli_hdet {α A : Type*} {n T : ℕ} [PseudoMetricSpace α] [DecidableEq α]
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] (x : Fin n → α)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w)
    {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    (c : ℝ) (l : Fin T) (a : Fin (l.1 + 1) → A) (h : Fin l.1 → Option α)
    (hne : ∃ j : Fin l.1, h j ≠ none) :
    ∀ᵐ z_l ∂(idealStepKernel x r w Pd fov l.1 a h),
      mmsGospa c (idealPost x r w Pd fov (Fin.snoc h z_l) a) = 0 :=
  ae_of_all _ fun _ ↦ idealPost_mmsGospa_eq_zero_of_exists_some x hr0 hr1 hw hPd0 hPd1 fov c a
    (let ⟨j, hj⟩ := hne; ⟨Fin.castSucc j, by simpa only [Fin.snoc_castSucc] using hj⟩)

/-- Closed-loop vs. open-loop optimal value equivalence (`\hat{V}_{1:T}^\star = V_{1:T}^\star`)
for the concrete Bernoulli ideal-measurement model (`Σ = 0`, `λ_FA = 0`) for all `T ≥ 1` and all
`0 ≤ Pd ≤ 1` (explicitly allowing `Pd < 1`). -/
theorem idealBernoulli_bellmanOptValue_eq_openLoopOptValue {α A : Type*} {n : ℕ}
    [PseudoMetricSpace α] [DecidableEq α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] [Finite A] [Nonempty A] (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w)
    {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    {c : ℝ} (hc : 0 < c) {lam : ℝ} (hlam : 0 ≤ lam) (T : ℕ) (a₀ : Fin 0 → A)
    (h₀ : Fin 0 → Option α) :
    bellmanOptValue (idealStepKernel x r w Pd fov) T (fun _ ↦ idealPost x r w Pd fov)
        c lam 0 (Nat.zero_le T) a₀ h₀ =
      ⨅ a : Fin T → A, ammsGospaMulti c lam T (idealStepKernel x r w Pd fov)
        (fun _ ↦ idealPost x r w Pd fov) a :=
  let _ := fun k a ↦ isMarkovKernel_idealStepKernel x hr0 hr1 hw hPd0 hPd1 fov k a
  bellmanOptValue_eq_openLoopOptValue_of_ideal (idealStepKernel x r w Pd fov) T
    (fun _ ↦ idealPost x r w Pd fov) c (fun _ a ↦ measurable_idealPost_mmsGospa x hr0 hr1 hw hPd0
      hPd1 fov c a) ⟨c ^ 2 / 2, fun _ z a ↦ idealPost_mmsGospa_le x hr0 hr1 hw hPd0 hPd1 fov hc
      z a⟩ none (idealBernoulli_hdet x hr0 hr1 hw hPd0 hPd1 fov c) hlam a₀ h₀

/-- Equality of closed-loop and open-loop first-step action objectives for all `a₁ : A` in the
concrete Bernoulli ideal-measurement model (`Σ = 0`, `λ_FA = 0`, `T ≥ 1`, `0 ≤ Pd ≤ 1`). -/
theorem idealBernoulli_bellmanFirstObj_eq_openLoopFirstObj {α A : Type*} {n : ℕ}
    [PseudoMetricSpace α] [DecidableEq α] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] [Finite A] [Nonempty A] (x : Fin n → α)
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {w : Fin n → ℝ} (hw : IsProbDist w)
    {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1) (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)]
    {c : ℝ} (hc : 0 < c) {lam : ℝ} (hlam : 0 ≤ lam) (T : ℕ) (hT : 1 ≤ T) (a₁ : A) :
    bellmanFirstObj (idealStepKernel x r w Pd fov) T hT (fun _ ↦ idealPost x r w Pd fov)
        c lam a₁ =
      openLoopFirstObj (idealStepKernel x r w Pd fov) T hT (fun _ ↦ idealPost x r w Pd fov)
        c lam a₁ :=
  let _ := fun k a ↦ isMarkovKernel_idealStepKernel x hr0 hr1 hw hPd0 hPd1 fov k a
  bellmanFirstObj_eq_openLoopFirstObj_of_ideal (idealStepKernel x r w Pd fov) T
    (fun _ ↦ idealPost x r w Pd fov) c (fun _ a ↦ measurable_idealPost_mmsGospa x hr0 hr1 hw hPd0
      hPd1 fov c a) ⟨c ^ 2 / 2, fun _ z a ↦ idealPost_mmsGospa_le x hr0 hr1 hw hPd0 hPd1 fov hc
      z a⟩ none (idealBernoulli_hdet x hr0 hr1 hw hPd0 hPd1 fov c) hT hlam a₁

/-- First-step optimal action equivalence `\hat{a}_1^\star = a_1^\star` for the concrete
Bernoulli ideal-measurement model (`Σ = 0`, `λ_FA = 0`, `T ≥ 1`, `0 ≤ Pd ≤ 1`). -/
theorem idealBernoulli_optFirstAction_iff {α A : Type*} {n : ℕ} [PseudoMetricSpace α]
    [DecidableEq α] [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    [Finite A] [Nonempty A] (x : Fin n → α) [MeasurableSpace (Option α)]
    [MeasurableSingletonClass (Option α)] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w : Fin n → ℝ} (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] {c : ℝ} (hc : 0 < c) {lam : ℝ}
    (hlam : 0 ≤ lam) (T : ℕ) (hT : 1 ≤ T) (a₁ : A) :
    IsMinOnUniv (bellmanFirstObj (idealStepKernel x r w Pd fov) T hT
        (fun _ ↦ idealPost x r w Pd fov) c lam) a₁ ↔
      IsMinOnUniv (openLoopFirstObj (idealStepKernel x r w Pd fov) T hT
        (fun _ ↦ idealPost x r w Pd fov) c lam) a₁ := by
  simp only [isMinOnUniv_iff, idealBernoulli_bellmanFirstObj_eq_openLoopFirstObj x hr0 hr1 hw
    hPd0 hPd1 fov hc hlam T hT]

end IdealBernoulliInstantiation

section Section54ThresholdAndWitnesses

/-- Exact unconstrained `mmsGospa` for a single-hypothesis Bernoulli mixture (`[Unique ι]`):
`(c ^ 2 / 2) * min (1 - p none) (p none)`. -/
theorem mmsGospa_hypMeasure_unique {α ι : Type*} [PseudoMetricSpace α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] [Fintype ι] [Unique ι]
    {c : ℝ} (hc : 0 < c) {p : Option ι → ℝ} (hp : IsProbDist p) (x : ι → α) :
    mmsGospa c (hypMeasure p x) = (c ^ 2 / 2) * min (1 - p none) (p none) := by
  have _ : Nonempty α := ⟨x default⟩
  rw [mmsGospa_eq_min_empty_singleton hc (ae_card_le_one_hypMeasure p x)
    (fun _ ↦ integrable_hypMeasure p x _), msGospa_hypMeasure_empty hc hp x]
  have hsing : (⨅ y : α, msGospa c (hypMeasure p x) {y}) = (c ^ 2 / 2) * p none := by
    refine le_antisymm ((ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact msGospa_nonneg _ _ _⟩
        (x default)).trans_eq ?_) (le_ciInf fun y ↦ ?_)
    · rw [msGospa_hypMeasure_singleton hc hp x (x default), Fintype.sum_unique,
        inCutoff_of_le (by rw [dist_self]; exact hc.le), dist_self]; ring
    · rw [msGospa_hypMeasure_singleton hc hp x y, Fintype.sum_unique]
      have hterm : 0 ≤ (inCutoff c (x default) y * dist (x default) y ^ 2 +
          (1 - inCutoff c (x default) y) * c ^ 2) * p (some default) := mul_nonneg (by
        by_cases hd : dist (x default) y ≤ c
        · rw [inCutoff_of_le hd]; positivity
        · rw [inCutoff_of_gt (lt_of_not_ge hd)]; positivity) (hp.nonneg _)
      linarith
  rw [hsing, mul_min_of_nonneg _ _ (by positivity)]

private lemma idealBernoulli_singleStep_base {α A : Type*} [PseudoMetricSpace α] [DecidableEq α]
    (x : Fin 1 → α) [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin 1 → ℝ} (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] (c lam : ℝ) (a : A) :
    bellmanFirstObj (idealStepKernel x r w Pd fov) 1 le_rfl (fun _ ↦ idealPost x r w Pd fov)
        c lam a = (if x 0 ∈ fov a then 1 - r * Pd else 1) *
      mmsGospa c (idealPost x r w Pd fov (fun _ : Fin 1 ↦ none) (fun _ : Fin 1 ↦ a)) := by
  have hw0 : w 0 = 1 := by simpa [Fin.sum_univ_one] using hw.sum_eq_one
  rw [bellmanFirstObj_def, idealStepKernel_apply]; simp_rw [bellmanOptValue_self, add_zero]
  have hγ0 : gammaNorm r w (fun j : Fin 0 ↦
      idealLik x Pd fov ((fun _ : Fin 1 ↦ a) (Fin.castSucc j)) (Fin.elim0 j)) = 1 := by
    rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_one]; simp [unnormPost_def, hw0]
  have hγ0' : gammaNorm r w
      (fun j : Fin 0 ↦ idealLik x Pd fov (Fin.init (fun _ : Fin 1 ↦ a) j) (Fin.elim0 j)) = 1 :=
    hγ0
  rw [integral_idealStepMeasure x hr0 hr1 hw hPd0 hPd1 fov (fun _ ↦ a) (fun i ↦ Fin.elim0 i)
    (by rw [hγ0]; norm_num), Fintype.sum_option, Fin.sum_univ_one,
    show idealPostProb x r w Pd fov (fun i ↦ Fin.elim0 i) (Fin.init (fun _ ↦ a)) none = 1 - r by
      simp [idealPostProb_def, postProb_def, unnormPost_def, hγ0'],
    show idealPostProb x r w Pd fov (fun i ↦ Fin.elim0 i) (Fin.init (fun _ ↦ a)) (some 0) = r by
      simp [idealPostProb_def, postProb_def, unnormPost_def, hw0, hγ0']]
  have hpost_det := idealPost_mmsGospa_eq_zero_of_exists_some x hr0 hr1 hw hPd0 hPd1 fov c
    (fun _ : Fin 1 ↦ a) (z := fun _ : Fin 1 ↦ some (x 0)) ⟨0, by simp⟩
  simp_rw [integral_idealHypMeas x hPd0 hPd1 fov a]
  by_cases hmem : x 0 ∈ fov a <;> simp [hmem, hpost_det] <;> ring

/-- Single-target (`n = 1, t = 1`) ideal cost when `x 0 ∉ fov a_no` (not observing):
`(c ^ 2 / 2) * min r (1 - r)`. -/
theorem idealBernoulli_singleStep_notMem {α A : Type*} [PseudoMetricSpace α] [DecidableEq α]
    (x : Fin 1 → α) [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin 1 → ℝ} (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] {c : ℝ} (hc : 0 < c) (lam : ℝ) {a_no : A}
    (hno : x 0 ∉ fov a_no) :
    bellmanFirstObj (idealStepKernel x r w Pd fov) 1 le_rfl (fun _ ↦ idealPost x r w Pd fov)
        c lam a_no = (c ^ 2 / 2) * min r (1 - r) := by
  have hw0 : w 0 = 1 := by simpa [Fin.sum_univ_one] using hw.sum_eq_one
  rw [idealBernoulli_singleStep_base x hr0 hr1 hw hPd0 hPd1 fov c lam a_no,
    ite_eq_right_iff.mpr fun h ↦ absurd h hno, one_mul]
  have hγ1 : gammaNorm r w (fun _ : Fin 1 ↦ idealLik x Pd fov a_no none) = 1 := by
    rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_one]
    simp [unnormPost_def, detProbStep_some_of_notMem _ _ _ _ hno, hw0]
  have hp1 : IsProbDist (idealPostProb x r w Pd fov (fun _ : Fin 1 ↦ none)
      (fun _ : Fin 1 ↦ a_no)) := isProbDist_postProb hr0 hr1 hw
    (fun _ o ↦ idealLik_nonneg x hPd0 hPd1 fov a_no none o) (by rw [hγ1]; exact zero_lt_one)
  rw [idealPost_def, mmsGospa_hypMeasure_unique hc hp1 x,
    show idealPostProb x r w Pd fov (fun _ : Fin 1 ↦ none) (fun _ : Fin 1 ↦ a_no) none = 1 - r by
      rw [idealPostProb_def, postProb_def, unnormPost_def, hγ1]; simp, sub_sub_cancel]

/-- Single-target (`n = 1, t = 1`) ideal cost when `x 0 ∈ fov a_obs` (observing):
`(c ^ 2 / 2) * min (r * (1 - Pd)) (1 - r)`. -/
theorem idealBernoulli_singleStep_mem {α A : Type*} [PseudoMetricSpace α] [DecidableEq α]
    (x : Fin 1 → α) [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin 1 → ℝ} (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] {c : ℝ} (hc : 0 < c) (lam : ℝ)
    {a_obs : A} (hobs : x 0 ∈ fov a_obs) :
    bellmanFirstObj (idealStepKernel x r w Pd fov) 1 le_rfl (fun _ ↦ idealPost x r w Pd fov)
        c lam a_obs = (c ^ 2 / 2) * min (r * (1 - Pd)) (1 - r) := by
  have hw0 : w 0 = 1 := by simpa [Fin.sum_univ_one] using hw.sum_eq_one
  rw [idealBernoulli_singleStep_base x hr0 hr1 hw hPd0 hPd1 fov c lam a_obs,
    ite_eq_left_iff.mpr fun h ↦ absurd hobs h]
  by_cases hden : 1 - r * Pd = 0
  · rw [show r = 1 by nlinarith, show Pd = 1 by nlinarith]; simp
  · have hγ1 : gammaNorm r w (fun _ : Fin 1 ↦ idealLik x Pd fov a_obs none) = 1 - r * Pd := by
      rw [gammaNorm_def, Fintype.sum_option, Fin.sum_univ_one]
      simp [unnormPost_def, hw0, detProbStep_some_of_mem _ _ _ _ hobs]; ring
    have hγ1_nn : 0 ≤ 1 - r * Pd := by nlinarith
    have hp1 : IsProbDist (idealPostProb x r w Pd fov (fun _ : Fin 1 ↦ none)
        (fun _ : Fin 1 ↦ a_obs)) := isProbDist_postProb hr0 hr1 hw
      (fun _ o ↦ idealLik_nonneg x hPd0 hPd1 fov a_obs none o)
      (by rw [hγ1]; exact lt_of_le_of_ne hγ1_nn (Ne.symm hden))
    rw [idealPost_def, mmsGospa_hypMeasure_unique hc hp1 x,
      show idealPostProb x r w Pd fov (fun _ : Fin 1 ↦ none) (fun _ : Fin 1 ↦ a_obs) none =
        (1 - r) / (1 - r * Pd) by rw [idealPostProb_def, postProb_def, unnormPost_def, hγ1]; simp,
      show 1 - (1 - r) / (1 - r * Pd) = r * (1 - Pd) / (1 - r * Pd) by field_simp; ring]
    simp only [div_eq_mul_inv, ← min_mul_of_nonneg _ _ (inv_nonneg.mpr hγ1_nn)]; field_simp [hden]

/-- Single-target (`n = 1, t = 1`) exact AMMS-GOSPA reduction from observing:
`(c ^ 2 / 2) * (min r (1 - r) - min (r * (1 - Pd)) (1 - r)) ≥ 0`, strictly positive if and
only if `0 < r`, `0 < Pd`, and `r * (2 - Pd) < 1` (the `s > 0` detection-utility threshold). -/
theorem idealBernoulli_singleStep_reduction {α A : Type*} [PseudoMetricSpace α] [DecidableEq α]
    (x : Fin 1 → α) [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {w : Fin 1 → ℝ} (hw : IsProbDist w) {Pd : ℝ} (hPd0 : 0 ≤ Pd) (hPd1 : Pd ≤ 1)
    (fov : A → Set α) [∀ a, DecidablePred (· ∈ fov a)] {c : ℝ} (hc : 0 < c) (lam : ℝ)
    {a_no a_obs : A} (hno : x 0 ∉ fov a_no) (hobs : x 0 ∈ fov a_obs) :
    let J := fun a : A ↦ bellmanFirstObj (idealStepKernel x r w Pd fov) 1 le_rfl
      (fun _ ↦ idealPost x r w Pd fov) c lam a
    J a_no - J a_obs = (c ^ 2 / 2) * (min r (1 - r) - min (r * (1 - Pd)) (1 - r)) ∧
      0 ≤ J a_no - J a_obs ∧ (0 < J a_no - J a_obs ↔ 0 < r ∧ 0 < Pd ∧ r * (2 - Pd) < 1) ∧
      ∀ s : ℝ, (J a_obs + s < J a_no ↔
        s < (c ^ 2 / 2) * (min r (1 - r) - min (r * (1 - Pd)) (1 - r))) := by
  intro J; have hc2 : 0 < c ^ 2 / 2 := by positivity
  have hdiff : J a_no - J a_obs = (c ^ 2 / 2) * (min r (1 - r) - min (r * (1 - Pd)) (1 - r)) := by
    dsimp only [J]; rw [idealBernoulli_singleStep_notMem x hr0 hr1 hw hPd0 hPd1 fov hc lam hno,
      idealBernoulli_singleStep_mem x hr0 hr1 hw hPd0 hPd1 fov hc lam hobs]; ring
  refine ⟨hdiff, hdiff ▸ mul_nonneg hc2.le (sub_nonneg.mpr (min_le_min (by nlinarith) le_rfl)),
    ?_, fun s ↦ by rw [← hdiff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
  rw [hdiff, mul_pos_iff_of_pos_left hc2, sub_pos, lt_min_iff, min_lt_iff, min_lt_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hrp, hPdp, hb⟩ ↦
    ⟨Or.inl (by nlinarith [mul_pos hrp hPdp]), Or.inl (by nlinarith)⟩⟩
  rcases h2 with h2 | h2
  · rcases h1 with h1 | h1
    · exact ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith, by nlinarith⟩
    · have hlt : r * (1 - Pd) < r := lt_of_le_of_lt (by nlinarith) h1
      exact ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith, by nlinarith⟩
  · exact absurd h2 (lt_irrefl _)

/-- Concrete Section 5.4 demonstration witness (`c = 10, Pd = 3/5`): at `r = 1/2`, observing
strictly reduces AMMS-GOSPA by `15` (so sensing cost `s < 15` strictly prefers observing), whereas
at `r = 4/5`, `r ≥ 1 / (2 - Pd) = 5/7` so the reduction is `0` and both actions tie at `10`. -/
theorem idealBernoulli_section54_demo_values :
    (10 ^ 2 / 2 : ℝ) * (min (1 / 2) (1 - 1 / 2) - min ((1 / 2) * (1 - 3 / 5)) (1 - 1 / 2)) = 15 ∧
      (10 ^ 2 / 2 : ℝ) * (min (4 / 5) (1 - 4 / 5) -
        min ((4 / 5) * (1 - 3 / 5)) (1 - 4 / 5)) = 0 := by norm_num

/-- Concrete `T = 2`, `Pd = 3/5 < 1` witness on `EuclideanSpace ℝ (Fin 2)` instantiating the
Bernoulli ideal-measurement equivalence theorem across two distinct nonzero target hypotheses. -/
theorem idealBernoulli_twoStep_pd_lt_one_witness
    (mO : MeasurableSpace (Option (EuclideanSpace ℝ (Fin 2))))
    [instO : @MeasurableSingletonClass (Option (EuclideanSpace ℝ (Fin 2))) mO]
    (mF : MeasurableSpace (Finset (EuclideanSpace ℝ (Fin 2))))
    [instF : @MeasurableSingletonClass (Finset (EuclideanSpace ℝ (Fin 2))) mF] :
    let α := EuclideanSpace ℝ (Fin 2)
    let x : Fin 2 → α := ![!₂[1, 0], !₂[10, 0]]; let w : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    let fov : Fin 2 → Set α := fun a ↦ Metric.closedBall (x a) 2
    let step := @idealStepKernel α (Fin 2) 2 _ x mO instO (4 / 5) w (3 / 5) fov
      (fun a z ↦ Classical.propDecidable (z ∈ fov a))
    let post : (t : Fin 2) → (Fin (t.1 + 1) → Option α) → (Fin (t.1 + 1) → Fin 2) →
        Measure (Finset α) := fun _ ↦ @idealPost α (Fin 2) 2 _ mF x (4 / 5) w (3 / 5) fov
          (fun a z ↦ Classical.propDecidable (z ∈ fov a)) _
    x 0 ≠ x 1 ∧ x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧
      @bellmanOptValue α (Option α) (Fin 2) _ mF mO step 2 post 10 1 0 (Nat.zero_le 2)
          (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) =
        ⨅ a : Fin 2 → Fin 2, @ammsGospaMulti α (Option α) (Fin 2) _ mF mO 10 1 2 step post a ∧
      (∀ a₁ : Fin 2, @bellmanFirstObj α (Option α) (Fin 2) _ mF mO step 2 (by omega) post 10 1
          a₁ =
        @openLoopFirstObj α (Option α) (Fin 2) _ mF mO step 2 (by omega) post 10 1 a₁) ∧
      (∀ a₁ : Fin 2,
        IsMinOnUniv (@bellmanFirstObj α (Option α) (Fin 2) _ mF mO step 2 (by omega) post 10 1)
          a₁ ↔ IsMinOnUniv
          (@openLoopFirstObj α (Option α) (Fin 2) _ mF mO step 2 (by omega) post 10 1) a₁) := by
  intro α x w fov step post
  have hw : IsProbDist w := by rw [isProbDist_iff, Fin.sum_univ_two]; exact
    ⟨fun i ↦ by fin_cases i <;> norm_num [w], by norm_num [w]⟩
  let _instDec : ∀ a : Fin 2, DecidablePred (· ∈ fov a) :=
    fun a z ↦ Classical.propDecidable (z ∈ fov a)
  have hne : ∀ u v : α, u 0 ≠ v 0 → u ≠ v := fun u v h e ↦ h (congrArg (· 0) e)
  exact ⟨hne _ _ (by norm_num [x]), hne _ _ (by norm_num [x]), hne _ _ (by norm_num [x]),
    by norm_num, by norm_num,
    @idealBernoulli_bellmanOptValue_eq_openLoopOptValue α (Fin 2) 2 _ _ mF instF _ _ x mO
      instO (4 / 5) (by norm_num) (by norm_num) w hw (3 / 5) (by norm_num) (by norm_num) fov _ 10
      (by norm_num) 1 (by norm_num) 2 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i),
    fun a₁ ↦ @idealBernoulli_bellmanFirstObj_eq_openLoopFirstObj α (Fin 2) 2 _ _ mF instF _ _ x
      mO instO (4 / 5) (by norm_num) (by norm_num) w hw (3 / 5) (by norm_num) (by norm_num) fov _
      10 (by norm_num) 1 (by norm_num) 2 (by omega) a₁,
    fun a₁ ↦ @idealBernoulli_optFirstAction_iff α (Fin 2) 2 _ _ mF instF _ _ x mO instO (4 / 5)
      (by norm_num) (by norm_num) w hw (3 / 5) (by norm_num) (by norm_num) fov _ 10 (by norm_num) 1
      (by norm_num) 2 (by omega) a₁⟩

end Section54ThresholdAndWitnesses

end Papers.arxiv_2308_07088
