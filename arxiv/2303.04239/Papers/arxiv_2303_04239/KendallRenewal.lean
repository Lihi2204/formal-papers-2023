module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.RenewalCoupling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantitative Kendall Renewal Theorem (Theorem 2.2 & Appendix B of `arXiv:2303.04239`)

Formalization of the Lyapunov-Foster drift analysis, quantitative petiteness on the coupled
forward-recurrence chain, and the quantitative Kendall-type renewal theorem (Theorem 2.2
`MainKendallTheorem`, L93–99; Appendix B, L172–216) of Christopher DuPre,
*Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* `kendallV`, `kendallEta`, `kendallThreshold`, `kendallDriftSet`, `kendallDriftB`,
  `kendallMC`: explicit Lyapunov function `V(a, b) = (r^a + r^b) / 2`, contraction factor
  `η = (1 + 1/r) / 2`, finite threshold `M ≥ 2`, finite drift set `C`, and drift constant.
* `isFosterDrift_coupledForwardKernel`: verification of `IsFosterDrift` for
  `coupledForwardKernel p` with integrable `kendallV r`.
* `isQuantPetite_coupledForwardKernel`: quantitative petiteness `IsQuantPetite` on
  `kendallDriftSet r B` into `{(0, 0)}` with horizon `kendallThreshold r B ≥ 2` and lower bound
  `β ^ kendallThreshold r B` (fixing the `M = 1` vs `p(1)^2` boundary case).
* `kendallRate`, `kendallConst`, `mainKendallTheorem`: effective rate `ρ > 1` and uniform bound
  `L ≥ 0` depending only on `(r, β, B)` such that `∑' n, |u(n + 1) - π(1)| * r₂ ^ (n + 1) ≤ L`
  for every `r₂ ∈ [0, ρ]`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Lyapunov Function, Threshold, Drift Set, and Effective Constants -/

section KendallDefs

/-- Symmetric geometric Lyapunov function `V(z₁, z₂) = (r^z₁ + r^z₂) / 2` on `ℕ × ℕ`
(Appendix B, L183, in 0-indexed residual-life coordinates). -/
def kendallV (r : ℝ) (z : ℕ × ℕ) : ℝ :=
  (r ^ z.1 + r ^ z.2) / 2

/-- Definitional unfolding of `kendallV`. -/
theorem kendallV_def (r : ℝ) (z : ℕ × ℕ) :
    kendallV r z = (r ^ z.1 + r ^ z.2) / 2 := by rfl

/-- Evaluation of `kendallV` at a pair `z : ℕ × ℕ`. -/
@[simp]
theorem kendallV_apply (r : ℝ) (z : ℕ × ℕ) :
    kendallV r z = (r ^ z.1 + r ^ z.2) / 2 := by rfl

/-- Measurability of `kendallV r` on `ℕ × ℕ`. -/
theorem measurable_kendallV (r : ℝ) : Measurable (kendallV r) :=
  measurable_of_countable _

/-- Lower bound `1 ≤ kendallV r z` for `1 ≤ r`. -/
theorem one_le_kendallV {r : ℝ} (hr : 1 ≤ r) (z : ℕ × ℕ) : 1 ≤ kendallV r z := by
  rw [kendallV_def]
  linarith [one_le_pow₀ hr (n := z.1), one_le_pow₀ hr (n := z.2)]

/-- Along the ray `(0, n)`, `kendallV r (0, n) ≤ r ^ n` whenever `1 ≤ r`. -/
theorem kendallV_zero_le_pow {r : ℝ} (hr : 1 ≤ r) (n : ℕ) : kendallV r (0, n) ≤ r ^ n := by
  rw [kendallV_def, pow_zero]
  linarith [one_le_pow₀ hr (n := n)]

/-- Drift contraction rate `η = (1 + 1 / r) / 2 ∈ (1 / r, 1)` (Appendix B, L193). -/
def kendallEta (r : ℝ) : ℝ :=
  (1 + 1 / r) / 2

/-- Definitional unfolding of `kendallEta`. -/
theorem kendallEta_def (r : ℝ) : kendallEta r = (1 + 1 / r) / 2 := by rfl

/-- Positivity of `kendallEta r` for `1 < r`. -/
theorem kendallEta_pos {r : ℝ} (hr : 1 < r) : 0 < kendallEta r := by
  rw [kendallEta_def]
  have hr0 : 0 < r := zero_lt_one.trans hr
  positivity

/-- Strict upper bound `kendallEta r < 1` for `1 < r`. -/
theorem kendallEta_lt_one {r : ℝ} (hr : 1 < r) : kendallEta r < 1 := by
  rw [kendallEta_def]
  linarith [(div_lt_one (zero_lt_one.trans hr)).mpr hr]

/-- Lower bound `1 / r ≤ kendallEta r` for `1 < r`. -/
theorem inv_le_kendallEta {r : ℝ} (hr : 1 < r) : 1 / r ≤ kendallEta r := by
  rw [kendallEta_def]
  linarith [(div_lt_one (zero_lt_one.trans hr)).mpr hr]

/-- Product identity `kendallEta r * r = (r + 1) / 2` for `r ≠ 0`. -/
theorem kendallEta_mul_eq {r : ℝ} (hr : r ≠ 0) : kendallEta r * r = (r + 1) / 2 := by
  rw [kendallEta_def]
  field_simp [hr]

/-- Strict lower bound `1 < kendallEta r * r` for `1 < r`. -/
theorem one_lt_kendallEta_mul {r : ℝ} (hr : 1 < r) : 1 < kendallEta r * r := by
  rw [kendallEta_mul_eq (zero_lt_one.trans hr).ne']
  linarith

/-- Strict upper bound `kendallEta r * r < r` for `1 < r`. -/
theorem kendallEta_mul_lt {r : ℝ} (hr : 1 < r) : kendallEta r * r < r := by
  rw [kendallEta_mul_eq (zero_lt_one.trans hr).ne']
  linarith

/-- Effective ray cutoff `M ≥ 2` in 0-indexed coordinates (Appendix B, L201, with `max 2 ...`
so that `p(1)^2 ≥ β^M` at `(0, 0)`). -/
def kendallThreshold (r B : ℝ) : ℕ :=
  max 2 (Nat.ceil (Real.log ((max B r - kendallEta r * r) / (kendallEta r * r - 1)) /
    Real.log r))

/-- Definitional unfolding of `kendallThreshold`. -/
theorem kendallThreshold_def (r B : ℝ) :
    kendallThreshold r B =
      max 2 (Nat.ceil (Real.log ((max B r - kendallEta r * r) / (kendallEta r * r - 1)) /
        Real.log r)) := by rfl

/-- `2 ≤ kendallThreshold r B`. -/
theorem two_le_kendallThreshold (r B : ℝ) : 2 ≤ kendallThreshold r B :=
  le_max_left _ _

/-- `1 ≤ kendallThreshold r B`. -/
theorem one_le_kendallThreshold (r B : ℝ) : 1 ≤ kendallThreshold r B :=
  (by norm_num : 1 ≤ 2).trans (two_le_kendallThreshold r B)

/-- Beyond `kendallThreshold r B`, `r ^ k` dominates `(max B r - η r) / (η r - 1)`. -/
theorem le_pow_kendallThreshold {r B : ℝ} (hr : 1 < r) {k : ℕ}
    (hk : kendallThreshold r B ≤ k) :
    (max B r - kendallEta r * r) / (kendallEta r * r - 1) ≤ r ^ k := by
  set X : ℝ := (max B r - kendallEta r * r) / (kendallEta r * r - 1)
  have hden : 0 < kendallEta r * r - 1 := sub_pos.mpr (one_lt_kendallEta_mul hr)
  have hnum : 0 < max B r - kendallEta r * r :=
    sub_pos.mpr (lt_of_lt_of_le (kendallEta_mul_lt hr) (le_max_right B r))
  by_cases hX1 : X ≤ 1
  · exact hX1.trans (one_le_pow₀ hr.le)
  · have hceil : Nat.ceil (Real.log X / Real.log r) ≤ k := by
      rw [kendallThreshold_def] at hk
      exact (le_max_right _ _).trans hk
    have hlog_le : Real.log X ≤ Real.log (r ^ k) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ (Real.log_pos hr)).mp (Nat.ceil_le.mp hceil)
    exact (Real.log_le_log_iff (div_pos hnum hden) (pow_pos (zero_lt_one.trans hr) k)).mp hlog_le

/-- Finite drift set `C` on `ℕ × ℕ` in 0-indexed coordinates (Appendix B, L202). -/
def kendallDriftSet (r B : ℝ) : Set (ℕ × ℕ) :=
  {z | (z.1 = 0 ∧ z.2 ≤ kendallThreshold r B) ∨ (z.2 = 0 ∧ z.1 ≤ kendallThreshold r B)}

/-- Definitional unfolding of `kendallDriftSet`. -/
theorem kendallDriftSet_def (r B : ℝ) :
    kendallDriftSet r B =
      {z | (z.1 = 0 ∧ z.2 ≤ kendallThreshold r B) ∨
        (z.2 = 0 ∧ z.1 ≤ kendallThreshold r B)} := by rfl

/-- Membership characterization for `kendallDriftSet`. -/
@[simp]
theorem mem_kendallDriftSet_iff {r B : ℝ} {z : ℕ × ℕ} :
    z ∈ kendallDriftSet r B ↔
      (z.1 = 0 ∧ z.2 ≤ kendallThreshold r B) ∨ (z.2 = 0 ∧ z.1 ≤ kendallThreshold r B) := by
  rfl

/-- Measurability of `kendallDriftSet r B`. -/
theorem measurableSet_kendallDriftSet (r B : ℝ) : MeasurableSet (kendallDriftSet r B) :=
  (Set.to_countable _).measurableSet

/-- Foster drift additive constant `b` on `kendallDriftSet r B` (Appendix B, L203). -/
def kendallDriftB (r B : ℝ) : ℝ :=
  max (2 * B) (B + r ^ kendallThreshold r B) / (2 * r)

/-- Definitional unfolding of `kendallDriftB`. -/
theorem kendallDriftB_def (r B : ℝ) :
    kendallDriftB r B = max (2 * B) (B + r ^ kendallThreshold r B) / (2 * r) := by rfl

/-- Nonnegativity of `kendallDriftB r B` when `1 < r` and `0 ≤ B`. -/
theorem kendallDriftB_nonneg {r B : ℝ} (hr : 1 < r) (hB : 0 ≤ B) : 0 ≤ kendallDriftB r B := by
  rw [kendallDriftB_def]
  exact div_nonneg (le_trans (mul_nonneg (by norm_num) hB) (le_max_left _ _))
    (mul_nonneg (by norm_num) (zero_le_one.trans hr.le))

/-- Upper bound `M_C` for `kendallV r` on `kendallDriftSet r B`. -/
def kendallMC (r B : ℝ) : ℝ :=
  (1 + r ^ kendallThreshold r B) / 2

/-- Definitional unfolding of `kendallMC`. -/
theorem kendallMC_def (r B : ℝ) :
    kendallMC r B = (1 + r ^ kendallThreshold r B) / 2 := by rfl

/-- Nonnegativity of `kendallMC r B` for `1 < r`. -/
theorem kendallMC_nonneg {r : ℝ} (B : ℝ) (hr : 1 < r) : 0 ≤ kendallMC r B := by
  rw [kendallMC_def]
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  positivity

/-- Uniform bound `kendallV r z ≤ kendallMC r B` for every `z ∈ kendallDriftSet r B`. -/
theorem kendallV_le_kendallMC {r B : ℝ} (hr : 1 < r) {z : ℕ × ℕ}
    (hz : z ∈ kendallDriftSet r B) :
    kendallV r z ≤ kendallMC r B := by
  rw [kendallV_def, kendallMC_def]
  rcases mem_kendallDriftSet_iff.mp hz with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · rw [h1, pow_zero]
    linarith [pow_le_pow_right₀ hr.le h2]
  · rw [h2, pow_zero, add_comm (r ^ z.1) 1]
    linarith [pow_le_pow_right₀ hr.le h1]

/-- Effective exponential convergence rate `ρ > 1` for Theorem 2.2, depending only on
`(r, β, B)` (midpoint strictly between `1` and `mainCorDriftRate ...`, strictly `< r`). -/
def kendallRate (r β B : ℝ) : ℝ :=
  (1 + mainCorDriftRate (kendallEta r) (kendallDriftB r B)
    (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B)) / 2

/-- Definitional unfolding of `kendallRate`. -/
theorem kendallRate_def (r β B : ℝ) :
    kendallRate r β B =
      (1 + mainCorDriftRate (kendallEta r) (kendallDriftB r B)
        (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B)) / 2 := by rfl

/-- Effective uniform bound `L ≥ 0` for Theorem 2.2, depending only on `(r, β, B)`. -/
def kendallConst (r β B : ℝ) : ℝ :=
  let ρ := kendallRate r β B
  let D := mainCorDriftConst (kendallEta r) (kendallDriftB r B)
    (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B) ρ
  (ρ / (ρ - 1)) * ((1 + (ρ - 1) * D) * (B / (r - 1)))

/-- Definitional unfolding of `kendallConst`. -/
theorem kendallConst_def (r β B : ℝ) :
    kendallConst r β B =
      let ρ := kendallRate r β B
      let D := mainCorDriftConst (kendallEta r) (kendallDriftB r B)
        (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B) ρ
      (ρ / (ρ - 1)) * ((1 + (ρ - 1) * D) * (B / (r - 1))) := by rfl

end KendallDefs

/-! ### 2. Foster Drift and Quantitative Petiteness on `coupledForwardKernel` -/

section DriftAndPetiteness

private lemma integrable_pow_predMeasure {p : ℕ → ℝ} (hp : IsIncrementDist p) {r : ℝ}
    (hr : 1 < r) (hsumm : Summable (fun n ↦ p n * r ^ n)) :
    Integrable (fun k : ℕ ↦ r ^ k) (predMeasure p) ∧
      ∫ k, r ^ k ∂(predMeasure p) = (∑' n : ℕ, p n * r ^ n) / r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hsum_succ : Summable (fun k : ℕ ↦ p (k + 1) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hsumm
  have htsum_succ : (∑' k : ℕ, p (k + 1) * r ^ (k + 1)) = ∑' n : ℕ, p n * r ^ n := by
    simpa [hp.zero] using hsumm.tsum_eq_zero_add.symm
  have hterm_eq (k : ℕ) : r ^ k * p (k + 1) = r⁻¹ * (p (k + 1) * r ^ (k + 1)) := by
    rw [pow_succ']
    field_simp [hr_pos.ne']
  have hsum_k : Summable (fun k : ℕ ↦ r ^ k * p (k + 1)) := by
    simpa [hterm_eq] using hsum_succ.mul_left r⁻¹
  have htsum_k : (∑' k : ℕ, r ^ k * p (k + 1)) = (∑' n : ℕ, p n * r ^ n) / r := by
    simp_rw [hterm_eq]
    rw [tsum_mul_left, htsum_succ, div_eq_inv_mul]
  have hlint : ∫⁻ k, ‖r ^ k‖ₑ ∂(predMeasure p) =
      ENNReal.ofReal ((∑' n : ℕ, p n * r ^ n) / r) := by
    simp_rw [Real.eNorm_eq_ofReal (pow_nonneg hr0 _)]
    rw [lintegral_countable']
    have hprod (k : ℕ) : ENNReal.ofReal (r ^ k) * predMeasure p {k} =
        ENNReal.ofReal (r ^ k * p (k + 1)) := by
      rw [predMeasure_singleton hp k, ENNReal.ofReal_mul (pow_nonneg hr0 k)]
    simp_rw [hprod]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (pow_nonneg hr0 k) (hp.nonneg _)) hsum_k, htsum_k]
  have hint : Integrable (fun k : ℕ ↦ r ^ k) (predMeasure p) :=
    ⟨(measurable_of_countable _).aestronglyMeasurable, by rw [HasFiniteIntegral, hlint]; simp⟩
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ k, r ^ k ∂(predMeasure p)) =
      ENNReal.ofReal ((∑' n : ℕ, p n * r ^ n) / r) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun k ↦ pow_nonneg hr0 k)]
    simpa [Real.eNorm_eq_ofReal (pow_nonneg hr0 _)] using hlint
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun k ↦ pow_nonneg hr0 k)
    (div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hp.nonneg n) (pow_nonneg hr0 n))
      hr_pos.le)).mp hofReal

private noncomputable def stepPowMean (p : ℕ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (∑' n : ℕ, p n * r ^ n) / r else r ^ (k - 1)

private lemma integrable_and_integral_countdownKernel {p : ℕ → ℝ} (hp : IsIncrementDist p)
    {r : ℝ} (hr : 1 < r) (hsumm : Summable (fun n ↦ p n * r ^ n)) (k : ℕ) :
    IsProbabilityMeasure ((predMeasure p).countdownKernel k) ∧
      Integrable (fun x : ℕ ↦ r ^ x) ((predMeasure p).countdownKernel k) ∧
      ∫ x, r ^ x ∂((predMeasure p).countdownKernel k) = stepPowMean p r k := by
  have : IsProbabilityMeasure (predMeasure p) := isProbabilityMeasure_predMeasure hp
  rcases k with _ | k
  · obtain ⟨hint, heq⟩ := integrable_pow_predMeasure hp hr hsumm
    refine ⟨by rw [Measure.countdownKernel_zero]; infer_instance, ?_, ?_⟩
    · rwa [Measure.countdownKernel_zero]
    · rw [Measure.countdownKernel_zero, heq]
      simp [stepPowMean]
  · refine ⟨by rw [Measure.countdownKernel_succ]; infer_instance, ?_, ?_⟩
    · rw [Measure.countdownKernel_succ]
      exact integrable_dirac' (measurable_of_countable _).stronglyMeasurable (by simp)
    · rw [Measure.countdownKernel_succ,
        integral_dirac' _ k (measurable_of_countable _).stronglyMeasurable]
      simp [stepPowMean]

/-- **Foster-Lyapunov drift for `coupledForwardKernel p`** (Appendix B, L183–204): under
`IsIncrementDist p`, `1 < r`, and `∑' n, p n * r ^ n ≤ B`, `kendallV r` satisfies
`IsFosterDrift (coupledForwardKernel p) (kendallV r) (kendallEta r) (kendallDriftB r B)
(kendallDriftSet r B)`. -/
theorem isFosterDrift_coupledForwardKernel {p : ℕ → ℝ} (hp : IsIncrementDist p)
    {r B : ℝ} (hr : 1 < r) (hsumm : Summable (fun n ↦ p n * r ^ n))
    (hB : (∑' n : ℕ, p n * r ^ n) ≤ B) :
    IsFosterDrift (coupledForwardKernel p) (kendallV r) (kendallEta r)
      (kendallDriftB r B) (kendallDriftSet r B) := by
  have : IsMarkovKernel (forwardRecurrenceKernel p) := hp.isMarkovKernel_forwardRecurrenceKernel
  have hr_pos : 0 < r := zero_lt_one.trans hr
  set S_p : ℝ := ∑' n : ℕ, p n * r ^ n
  have hSp_nn : 0 ≤ S_p :=
    tsum_nonneg fun n ↦ mul_nonneg (hp.nonneg n) (pow_nonneg hr_pos.le n)
  have hB0 : 0 ≤ B := hSp_nn.trans hB
  have hint_and_eq (z : ℕ × ℕ) :
      Integrable (kendallV r) ((coupledForwardKernel p) z) ∧
        ∫ w, kendallV r w ∂((coupledForwardKernel p) z) =
          (stepPowMean p r z.1 + stepPowMean p r z.2) / 2 := by
    obtain ⟨hP1, hI1, hE1⟩ := integrable_and_integral_countdownKernel hp hr hsumm z.1
    obtain ⟨hP2, hI2, hE2⟩ := integrable_and_integral_countdownKernel hp hr hsumm z.2
    have hlaw : (coupledForwardKernel p) z =
        ((predMeasure p).countdownKernel z.1).prod ((predMeasure p).countdownKernel z.2) := by
      rw [coupledForwardKernel_def, Kernel.parallelComp_apply,
        forwardRecurrenceKernel_eq_countdownKernel]
    have hc := isCoupling_prod ((predMeasure p).countdownKernel z.1)
      ((predMeasure p).countdownKernel z.2)
    have h1 := hc.integrable_comp_fst hI1
    have h2 := hc.integrable_comp_snd hI2
    have hV_eq : kendallV r = fun w : ℕ × ℕ ↦ (r ^ w.1 + r ^ w.2) / 2 := funext (kendallV_def r)
    rw [hlaw, hV_eq]
    refine ⟨(h1.add h2).div_const 2, ?_⟩
    rw [integral_div, integral_add h1 h2, hc.integral_comp_fst hI1.aestronglyMeasurable,
      hc.integral_comp_snd hI2.aestronglyMeasurable, hE1, hE2]
  refine isFosterDrift_iff.mpr ⟨measurable_kendallV r, one_le_kendallV hr.le,
    kendallEta_pos hr, kendallEta_lt_one hr, kendallDriftB_nonneg hr hB0,
    measurableSet_kendallDriftSet r B, fun z ↦ (hint_and_eq z).1, fun z ↦ ?_⟩
  rw [(hint_and_eq z).2]
  have hV_nn (w : ℕ × ℕ) : 0 ≤ kendallEta r * kendallV r w :=
    mul_nonneg (kendallEta_pos hr).le (zero_le_one.trans (one_le_kendallV hr.le w))
  have hcut {k : ℕ} (hk : kendallThreshold r B ≤ k) :
      (S_p + r ^ k) / (2 * r) ≤ kendallEta r * ((1 + r ^ k) / 2) := by
    have h1 : max B r - kendallEta r * r ≤ r ^ k * (kendallEta r * r - 1) :=
      (div_le_iff₀ (sub_pos.mpr (one_lt_kendallEta_mul hr))).mp (le_pow_kendallThreshold hr hk)
    have h2 : S_p + r ^ k ≤ (kendallEta r * r) * (1 + r ^ k) := by
      have hSb : S_p ≤ max B r := hB.trans (le_max_left B r)
      linarith
    have hdiv : (S_p + r ^ k) / (2 * r) ≤ ((kendallEta r * r) * (1 + r ^ k)) / (2 * r) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    exact hdiv.trans_eq (by field_simp [hr_pos.ne'])
  have haxis (m : ℕ) (w : ℕ × ℕ) (hV : kendallV r w = (1 + r ^ (m + 1)) / 2)
      (hmem_iff : w ∈ kendallDriftSet r B ↔ m + 1 ≤ kendallThreshold r B) :
      (S_p + r ^ (m + 1)) / (2 * r) ≤
        kendallEta r * kendallV r w +
          (kendallDriftSet r B).indicator (fun _ ↦ kendallDriftB r B) w := by
    by_cases hm : m + 1 ≤ kendallThreshold r B
    · rw [Set.indicator_of_mem (hmem_iff.mpr hm)]
      have hleB : (S_p + r ^ (m + 1)) / (2 * r) ≤ kendallDriftB r B := by
        rw [kendallDriftB_def]
        exact div_le_div_of_nonneg_right
          ((add_le_add hB (pow_le_pow_right₀ hr.le hm)).trans (le_max_right _ _)) (by positivity)
      linarith [hV_nn w]
    · rw [Set.indicator_of_notMem (mt hmem_iff.mp hm), add_zero, hV]
      exact hcut (Nat.le_of_not_le hm)
  rcases z with ⟨a, b⟩
  rcases a with _ | a <;> rcases b with _ | b
  · have hmem : (0, 0) ∈ kendallDriftSet r B :=
      mem_kendallDriftSet_iff.mpr (Or.inl ⟨rfl, Nat.zero_le _⟩)
    rw [Set.indicator_of_mem hmem]
    have hlhs : (stepPowMean p r 0 + stepPowMean p r 0) / 2 = (2 * S_p) / (2 * r) := by
      simp only [stepPowMean, ↓reduceIte, S_p]; ring
    have hleB : (2 * S_p) / (2 * r) ≤ kendallDriftB r B := by
      rw [kendallDriftB_def]
      exact div_le_div_of_nonneg_right ((by linarith : 2 * S_p ≤ 2 * B).trans (le_max_left _ _))
        (by positivity)
    linarith [hV_nn (0, 0)]
  · have hlhs : (stepPowMean p r 0 + stepPowMean p r (b + 1)) / 2 =
        (S_p + r ^ (b + 1)) / (2 * r) := by
      simp only [stepPowMean, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_one_sub_one, S_p]
      rw [pow_succ']
      field_simp [hr_pos.ne']
    rw [hlhs]
    exact haxis b (0, b + 1) (by rw [kendallV_def, pow_zero]) (by simp)
  · have hlhs : (stepPowMean p r (a + 1) + stepPowMean p r 0) / 2 =
        (S_p + r ^ (a + 1)) / (2 * r) := by
      simp only [stepPowMean, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_one_sub_one, S_p]
      rw [pow_succ']
      field_simp [hr_pos.ne']
      ring
    rw [hlhs]
    exact haxis a (a + 1, 0) (by rw [kendallV_def, pow_zero, add_comm]) (by simp)
  · have hnot : (a + 1, b + 1) ∉ kendallDriftSet r B := by simp [mem_kendallDriftSet_iff]
    rw [Set.indicator_of_notMem hnot, add_zero]
    have hlhs : (stepPowMean p r (a + 1) + stepPowMean p r (b + 1)) / 2 =
        (1 / r) * kendallV r (a + 1, b + 1) := by
      simp only [stepPowMean, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_one_sub_one, kendallV_def]
      rw [pow_succ' r a, pow_succ' r b]
      field_simp [hr_pos.ne']
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (inv_le_kendallEta hr)
      (zero_le_one.trans (one_le_kendallV hr.le (a + 1, b + 1)))

private lemma pow_one_le_renewalSeq {p : ℕ → ℝ} (hp : IsIncrementDist p) :
    ∀ n : ℕ, (p 1) ^ n ≤ renewalSeq p n
  | 0 => by rw [pow_zero, renewalSeq_zero]
  | n + 1 => by
    rw [pow_succ', renewalSeq_succ]
    have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    have hsingle : p (0 + 1) * renewalSeq p (n - 0) ≤
        ∑ k ∈ Finset.range (n + 1), p (k + 1) * renewalSeq p (n - k) :=
      Finset.single_le_sum (f := fun k ↦ p (k + 1) * renewalSeq p (n - k))
        (fun k _ ↦ mul_nonneg (hp.nonneg _) (renewalSeq_nonneg hp _)) h0
    simp only [Nat.zero_add, Nat.sub_zero] at hsingle
    exact (mul_le_mul_of_nonneg_left (pow_one_le_renewalSeq hp n) (hp.nonneg 1)).trans hsingle

/-- **Quantitative petiteness for `coupledForwardKernel p`** (Appendix B, L207, repaired with
`M = kendallThreshold r B ≥ 2` so `p(1)^2 ≥ β^M` at `(0, 0)`): from every `z ∈ kendallDriftSet`,
the coupled chain hits `(0, 0)` within `kendallThreshold r B` steps with probability at least
`β ^ kendallThreshold r B`. -/
theorem isQuantPetite_coupledForwardKernel {p : ℕ → ℝ} (hp : IsIncrementDist p)
    [IsMarkovKernel (coupledForwardKernel p)] {β r B : ℝ} (hβ0 : 0 < β) (hβp : β ≤ p 1) :
    IsQuantPetite (coupledForwardKernel p) (kendallDriftSet r B) ({(0, 0)} : Set (ℕ × ℕ))
      (kendallThreshold r B) (β ^ kendallThreshold r B) := by
  have : IsMarkovKernel (forwardRecurrenceKernel p) := hp.isMarkovKernel_forwardRecurrenceKernel
  set M : ℕ := kendallThreshold r B
  have hM2 : 2 ≤ M := two_le_kendallThreshold r B
  have hM1 : 1 ≤ M := one_le_kendallThreshold r B
  have hβ1 : β ≤ 1 := hβp.trans (hp.le_one 1)
  refine isQuantPetite_iff.mpr ⟨hM1, pow_pos hβ0 M, fun z hz ↦ ?_⟩
  have hit_of_step {w : ℕ × ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
      ((coupledForwardKernel p) ^ k) w {(0, 0)} ≤
        markovChainLaw (Measure.dirac w) (coupledForwardKernel p)
          {ω | firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω ≤ (M : WithTop ℕ)} := by
    have hsub : {ω : ℕ → ℕ × ℕ | ω k = (0, 0)} ⊆
        {ω | firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω ≤ (M : WithTop ℕ)} := fun ω hω ↦
      firstReturnTime_le_iff.mpr ⟨k, ⟨hk1, hkM⟩, hω⟩
    have hev : markovChainLaw (Measure.dirac w) (coupledForwardKernel p)
        {ω : ℕ → ℕ × ℕ | ω k = (0, 0)} = ((coupledForwardKernel p) ^ k) w {(0, 0)} := by
      rw [Measure.markovChainLaw_setOf_apply_eq_comp,
        Measure.dirac_bind ((coupledForwardKernel p) ^ k).measurable]
    exact hev.symm.trans_le (measure_mono hsub)
  have hhit00 : ENNReal.ofReal (β ^ M) ≤
      markovChainLaw (Measure.dirac (0, 0)) (coupledForwardKernel p)
        {ω | firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω ≤ (M : WithTop ℕ)} := by
    have hpow : ((coupledForwardKernel p) ^ 1) (0, 0) {(0, 0)} = ENNReal.ofReal (p 1 ^ 2) := by
      rw [coupledForwardKernel_def, Kernel.parallelComp_pow_apply_singleton, pow_one,
        forwardRecurrenceKernel_eq_countdownKernel, Measure.countdownKernel_zero,
        predMeasure_singleton hp 0, sq, ENNReal.ofReal_mul (hp.nonneg 1)]
    have hβ_le : β ^ M ≤ p 1 ^ 2 :=
      (pow_le_pow_of_le_one hβ0.le hβ1 hM2).trans (pow_le_pow_left₀ hβ0.le hβp 2)
    exact (ENNReal.ofReal_le_ofReal hβ_le).trans (hpow.ge.trans (hit_of_step le_rfl hM1))
  have hbeta_succ {m : ℕ} (hm : m + 1 ≤ M) :
      ENNReal.ofReal (β ^ M) ≤ ENNReal.ofReal (renewalSeq p (m + 1)) :=
    ENNReal.ofReal_le_ofReal
      ((pow_le_pow_of_le_one hβ0.le hβ1 hm).trans
        ((pow_le_pow_left₀ hβ0.le hβp (m + 1)).trans (pow_one_le_renewalSeq hp (m + 1))))
  rcases z with ⟨a, b⟩
  rcases mem_kendallDriftSet_iff.mp hz with ⟨ha0, hbM⟩ | ⟨hb0, haM⟩
  · subst ha0
    rcases b with _ | b
    · exact hhit00
    · have hpow : ((coupledForwardKernel p) ^ (b + 1)) (0, b + 1) {(0, 0)} =
          ENNReal.ofReal (renewalSeq p (b + 1)) := by
        rw [coupledForwardKernel_def, Kernel.parallelComp_pow_apply_singleton,
          ← ennreal_ofReal_renewalSeq_eq_countdownKernel_pow hp (b + 1),
          forwardRecurrenceKernel_eq_countdownKernel,
          Measure.countdownKernel_pow_apply_of_le (predMeasure p) le_rfl,
          Nat.sub_self, Measure.dirac_apply_of_mem (Set.mem_singleton 0), mul_one]
      exact (hbeta_succ hbM).trans (hpow.ge.trans (hit_of_step (Nat.succ_pos b) hbM))
  · subst hb0
    rcases a with _ | a
    · exact hhit00
    · have hpow : ((coupledForwardKernel p) ^ (a + 1)) (a + 1, 0) {(0, 0)} =
          ENNReal.ofReal (renewalSeq p (a + 1)) := by
        rw [coupledForwardKernel_def, Kernel.parallelComp_pow_apply_singleton,
          ← ennreal_ofReal_renewalSeq_eq_countdownKernel_pow hp (a + 1),
          forwardRecurrenceKernel_eq_countdownKernel,
          Measure.countdownKernel_pow_apply_of_le (predMeasure p) le_rfl,
          Nat.sub_self, Measure.dirac_apply_of_mem (Set.mem_singleton 0), one_mul]
      exact (hbeta_succ haM).trans (hpow.ge.trans (hit_of_step (Nat.succ_pos a) haM))

end DriftAndPetiteness

/-! ### 3. Stationary Delay Moment Bound and Theorem 2.2 (`MainKendallTheorem`) -/

section MainTheorem

/-- Effective rate `kendallRate r β B` satisfies `1 < kendallRate r β B`, lies strictly below
`mainCorDriftRate`, and lies strictly below `r`. -/
theorem kendallRate_bounds {r β B : ℝ} (hr : 1 < r) (hβ : 0 < β) :
    1 < kendallRate r β B ∧
      kendallRate r β B < mainCorDriftRate (kendallEta r) (kendallDriftB r B)
        (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B) ∧
      kendallRate r β B < r := by
  set lam := kendallEta r
  set rawRate := mainCorDriftRate lam (kendallDriftB r B)
    (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B)
  have h1_raw : 1 < rawRate :=
    one_lt_mainCorDriftRate (kendallEta_pos hr) (kendallEta_lt_one hr) _
      (pow_pos hβ _) _ (one_le_kendallThreshold r B)
  have h1_rate : 1 < kendallRate r β B := by rw [kendallRate_def]; linarith
  have hrate_lt_raw : kendallRate r β B < rawRate := by rw [kendallRate_def]; linarith
  have hraw_lt_r : rawRate < r := by
    have hx1 : 1 < mainCorDriftR1 lam :=
      one_lt_mainCorDriftR1 (kendallEta_pos hr) (kendallEta_lt_one hr)
    have hinv_lt : lam⁻¹ < r := by
      rw [inv_eq_one_div, div_lt_iff₀ (kendallEta_pos hr)]
      linarith [one_lt_kendallEta_mul hr]
    have hx_lt_r : mainCorDriftR1 lam < r := by rw [mainCorDriftR1_def]; linarith
    have hsqrt_lt : Real.sqrt (mainCorDriftR1 lam) < mainCorDriftR1 lam := by
      rw [Real.sqrt_lt' (zero_lt_one.trans hx1)]
      nlinarith
    have hle_sqrt : rawRate ≤ Real.sqrt (mainCorDriftR1 lam) := by
      dsimp only [rawRate]; rw [mainCorDriftRate_def, mainCorRate_def]; exact min_le_left _ _
    exact hle_sqrt.trans_lt (hsqrt_lt.trans hx_lt_r)
  exact ⟨h1_rate, hrate_lt_raw, hrate_lt_raw.trans hraw_lt_r⟩

/-- Nonnegativity of `kendallConst r β B` whenever `1 < r`, `0 < β`, and `0 ≤ B`. -/
theorem kendallConst_nonneg {r β B : ℝ} (hr : 1 < r) (hβ : 0 < β) (hB : 0 ≤ B) :
    0 ≤ kendallConst r β B := by
  obtain ⟨h1_rate, hrate_lt_raw, _⟩ := kendallRate_bounds hr hβ (B := B)
  set ρ := kendallRate r β B
  have hD_nn : 0 ≤ mainCorDriftConst (kendallEta r) (kendallDriftB r B)
      (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B) ρ := by
    rw [mainCorDriftConst_def]; rw [mainCorDriftRate_def] at hrate_lt_raw
    exact mainCorConst_nonneg (pow_pos hβ _) (one_le_kendallThreshold r B)
      (mainCorDriftM1_nonneg (kendallEta_pos hr) (kendallEta_lt_one hr)
        (kendallDriftB_nonneg hr hB)) h1_rate hrate_lt_raw
  rw [kendallConst_def]; dsimp only
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr h1_rate
  exact mul_nonneg (div_nonneg (zero_le_one.trans h1_rate.le) hρ_sub.le)
    (mul_nonneg (by nlinarith) (div_nonneg hB (sub_pos.mpr hr).le))

/-- Stationary delay geometric moment bound (Appendix B, eq. L213–214):
`∑' n, stationaryDelay p n * r ^ n ≤ B / (r - 1)`. -/
theorem tsum_stationaryDelay_mul_pow_le {p : ℕ → ℝ} (hp : IsIncrementDist p) {r B : ℝ}
    (hr : 1 < r) (hsumm : Summable (fun n ↦ p n * r ^ n))
    (hB : (∑' n : ℕ, p n * r ^ n) ≤ B) :
    Summable (fun n : ℕ ↦ stationaryDelay p n * r ^ n) ∧
      ∑' n : ℕ, stationaryDelay p n * r ^ n ≤ B / (r - 1) := by
  have hmean := (summable_nat_mul_increment hp hr hsumm).1
  have hm_ge1 : 1 ≤ ∑' k : ℕ, (k : ℝ) * p k := one_le_tsum_nat_mul_increment hp hmean
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  have hrm : 0 < r - 1 := sub_pos.mpr hr
  have hB0 : 0 ≤ B :=
    (tsum_nonneg fun n ↦ mul_nonneg (hp.nonneg n) (pow_nonneg hr0 n)).trans hB
  have hdelay_le (n : ℕ) : stationaryDelay p n ≤ ∑' j : ℕ, p (n + 1 + j) := by
    rw [stationaryDelay_def]; exact div_le_self (tsum_nonneg fun j ↦ hp.nonneg _) hm_ge1
  let e : ℕ × ℕ ≃ {q : ℕ × ℕ // q.1 < q.2} :=
    { toFun := fun q ↦ ⟨(q.1, q.1 + 1 + q.2), by omega⟩
      invFun := fun q ↦ (q.1.1, q.1.2 - q.1.1 - 1)
      left_inv := fun q ↦ Prod.ext rfl (by dsimp; omega)
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (Prod.ext rfl (by dsimp at hq ⊢; omega)) }
  have htsum_enn : (∑' n : ℕ, ENNReal.ofReal (stationaryDelay p n * r ^ n)) ≤
      ENNReal.ofReal (B / (r - 1)) := by
    have hstep1 (n : ℕ) :
        ENNReal.ofReal (stationaryDelay p n * r ^ n) ≤
          ∑' j : ℕ, ENNReal.ofReal (p (n + 1 + j) * r ^ n) := by
      have hsumm_j : Summable fun j : ℕ ↦ p (n + 1 + j) * r ^ n :=
        (hp.summable.comp_injective (add_right_injective (n + 1))).mul_right (r ^ n)
      calc ENNReal.ofReal (stationaryDelay p n * r ^ n)
          ≤ ENNReal.ofReal ((∑' j : ℕ, p (n + 1 + j)) * r ^ n) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hdelay_le n) (pow_nonneg hr0 n))
        _ = ENNReal.ofReal (∑' j : ℕ, p (n + 1 + j) * r ^ n) := by rw [← tsum_mul_right]
        _ = ∑' j : ℕ, ENNReal.ofReal (p (n + 1 + j) * r ^ n) :=
            ENNReal.ofReal_tsum_of_nonneg
              (fun j ↦ mul_nonneg (hp.nonneg _) (pow_nonneg hr0 n)) hsumm_j
    have heq_sub :
        (∑' q : ℕ × ℕ, ENNReal.ofReal (p (q.1 + 1 + q.2) * r ^ q.1)) =
          ∑' q : ℕ × ℕ, if q.1 < q.2 then ENNReal.ofReal (p q.2 * r ^ q.1) else 0 := by
      let eS : {q : ℕ × ℕ // q.1 < q.2} ≃ ({q : ℕ × ℕ | q.1 < q.2} : Set (ℕ × ℕ)) :=
        ⟨fun q ↦ ⟨q.1, q.2⟩, fun q ↦ ⟨q.1, q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      calc (∑' q : ℕ × ℕ, ENNReal.ofReal (p (q.1 + 1 + q.2) * r ^ q.1))
          = ∑' q : ({q : ℕ × ℕ | q.1 < q.2} : Set (ℕ × ℕ)),
              ENNReal.ofReal (p q.1.2 * r ^ q.1.1) := by
            rw [← (e.trans eS).tsum_eq]; exact tsum_congr fun q ↦ rfl
        _ = ∑' q : ℕ × ℕ,
              ({q : ℕ × ℕ | q.1 < q.2} : Set (ℕ × ℕ)).indicator
                (fun q ↦ ENNReal.ofReal (p q.2 * r ^ q.1)) q :=
            tsum_subtype {q : ℕ × ℕ | q.1 < q.2}
              (fun q : ℕ × ℕ ↦ ENNReal.ofReal (p q.2 * r ^ q.1))
        _ = ∑' q : ℕ × ℕ, if q.1 < q.2 then ENNReal.ofReal (p q.2 * r ^ q.1) else 0 := by
            refine tsum_congr fun q ↦ ?_; simp [Set.indicator_apply]
    have hinner (m : ℕ) :
        (∑' n : ℕ, if n < m then ENNReal.ofReal (p m * r ^ n) else 0) ≤
          ENNReal.ofReal ((p m * r ^ m) / (r - 1)) := by
      rw [tsum_eq_sum (s := Finset.range m) (fun n hn ↦ by simp [Finset.mem_range.not.mp hn])]
      have hite :
          (∑ n ∈ Finset.range m, if n < m then ENNReal.ofReal (p m * r ^ n) else 0) =
            ∑ n ∈ Finset.range m, ENNReal.ofReal (p m * r ^ n) :=
        Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
      rw [hite, ← ENNReal.ofReal_sum_of_nonneg
          (fun _ _ ↦ mul_nonneg (hp.nonneg m) (pow_nonneg hr0 _)), ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_le : ∑ n ∈ Finset.range m, r ^ n ≤ r ^ m / (r - 1) := by
        rw [le_div_iff₀ hrm]
        linarith [(mul_comm _ _).trans (mul_geom_sum r m)]
      calc p m * ∑ n ∈ Finset.range m, r ^ n
          ≤ p m * (r ^ m / (r - 1)) := mul_le_mul_of_nonneg_left hsum_le (hp.nonneg m)
        _ = (p m * r ^ m) / (r - 1) := by ring
    calc (∑' n : ℕ, ENNReal.ofReal (stationaryDelay p n * r ^ n))
        ≤ ∑' n : ℕ, ∑' j : ℕ, ENNReal.ofReal (p (n + 1 + j) * r ^ n) := tsum_le_tsum hstep1
      _ = ∑' q : ℕ × ℕ, ENNReal.ofReal (p (q.1 + 1 + q.2) * r ^ q.1) :=
          (tsum_prod' (f := fun q : ℕ × ℕ ↦ ENNReal.ofReal (p (q.1 + 1 + q.2) * r ^ q.1))).symm
      _ = ∑' q : ℕ × ℕ, if q.1 < q.2 then ENNReal.ofReal (p q.2 * r ^ q.1) else 0 := heq_sub
      _ = ∑' n : ℕ, ∑' m : ℕ, if n < m then ENNReal.ofReal (p m * r ^ n) else 0 :=
          tsum_prod' (f := fun q : ℕ × ℕ ↦
            if q.1 < q.2 then ENNReal.ofReal (p q.2 * r ^ q.1) else 0)
      _ = ∑' m : ℕ, ∑' n : ℕ, if n < m then ENNReal.ofReal (p m * r ^ n) else 0 :=
          tsum_comm (f := fun n m : ℕ ↦ if n < m then ENNReal.ofReal (p m * r ^ n) else 0)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((p m * r ^ m) / (r - 1)) := tsum_le_tsum hinner
      _ = ENNReal.ofReal (∑' m : ℕ, (p m * r ^ m) / (r - 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ div_nonneg (mul_nonneg (hp.nonneg m) (pow_nonneg hr0 m)) hrm.le)
            (hsumm.div_const (r - 1))).symm
      _ = ENNReal.ofReal ((∑' m : ℕ, p m * r ^ m) / (r - 1)) := by rw [tsum_div_const]
      _ ≤ ENNReal.ofReal (B / (r - 1)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hB hrm.le)
  have ha_nn (n : ℕ) : 0 ≤ stationaryDelay p n * r ^ n :=
    mul_nonneg (stationaryDelay_nonneg hp n) (pow_nonneg hr0 n)
  have hrange (N : ℕ) : ∑ n ∈ Finset.range N, stationaryDelay p n * r ^ n ≤ B / (r - 1) :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg hB0 hrm.le)).mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ha_nn n]
      exact (sum_le_tsum (Finset.range N)).trans htsum_enn
  exact ⟨summable_of_sum_range_le ha_nn hrange, Real.tsum_le_of_sum_range_le ha_nn hrange⟩

/-- **Theorem 2.2 (`MainKendallTheorem`, L93–99)**: given an increment distribution `p` with
`p(1) ≥ β > 0` and `∑_{n ≥ 1} p(n) r^n ≤ B` for some `r > 1`, `eMeasure p` is an invariant
probability measure for `forwardRecurrenceKernel p`, `(e * u)(n) = π(1)` for all `n`, and for
explicit effective constants `kendallRate r β B > 1` and `kendallConst r β B ≥ 0` depending only
on `(r, β, B)`, every `r₂ ∈ [0, kendallRate r β B]` satisfies
`∑' n, |u(n + 1) - π(1)| * r₂ ^ (n + 1) ≤ kendallConst r β B`. -/
theorem mainKendallTheorem {p : ℕ → ℝ} {β r B : ℝ}
    (hp : IsIncrementDist p) (hβ0 : 0 < β) (hβp : β ≤ p 1) (hr : 1 < r)
    (hsumm : Summable (fun n ↦ p n * r ^ n)) (hB : (∑' n : ℕ, p n * r ^ n) ≤ B) :
    1 < kendallRate r β B ∧ 0 ≤ kendallConst r β B ∧
      IsProbabilityMeasure (eMeasure p) ∧
      (forwardRecurrenceKernel p).Invariant (eMeasure p) ∧
      (∀ n : ℕ, delayedRenewalSeq p (stationaryDelay p) n = stationaryLimit p) ∧
      ∀ r₂ ∈ Set.Icc 0 (kendallRate r β B),
        Summable (fun n : ℕ ↦ |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1)) ∧
        ∑' n : ℕ, |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1) ≤
          kendallConst r β B := by
  have : IsMarkovKernel (forwardRecurrenceKernel p) := hp.isMarkovKernel_forwardRecurrenceKernel
  have : IsMarkovKernel (coupledForwardKernel p) := hp.isMarkovKernel_coupledForwardKernel
  have hmean := (summable_nat_mul_increment hp hr hsumm).1
  have : IsProbabilityMeasure (eMeasure p) := isProbabilityMeasure_eMeasure hp hmean
  have hB0 : 0 ≤ B :=
    (tsum_nonneg fun n ↦
      mul_nonneg (hp.nonneg n) (pow_nonneg (zero_le_one.trans hr.le) n)).trans hB
  obtain ⟨h1_rate, hrate_lt_raw, _⟩ := kendallRate_bounds hr hβ0 (B := B)
  refine ⟨h1_rate, kendallConst_nonneg hr hβ0 hB0, inferInstance, invariant_eMeasure hp,
    delayedRenewalSeq_stationaryDelay_eq hp hmean, ?_⟩
  set ρ := kendallRate r β B
  set D := mainCorDriftConst (kendallEta r) (kendallDriftB r B)
    (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B) ρ
  have hD0 : 0 ≤ D := by
    rw [show D = mainCorDriftConst (kendallEta r) (kendallDriftB r B)
      (β ^ kendallThreshold r B) (kendallMC r B) (kendallThreshold r B) ρ from rfl,
      mainCorDriftConst_def]
    rw [mainCorDriftRate_def] at hrate_lt_raw
    exact mainCorConst_nonneg (pow_pos hβ0 _) (one_le_kendallThreshold r B)
      (mainCorDriftM1_nonneg (kendallEta_pos hr) (kendallEta_lt_one hr)
        (kendallDriftB_nonneg hr hB0)) h1_rate hrate_lt_raw
  have hdr := isFosterDrift_coupledForwardKernel hp hr hsumm hB
  have hpet := isQuantPetite_coupledForwardKernel hp hβ0 hβp (r := r) (B := B)
  have hB_meas : MeasurableSet ({(0, 0)} : Set (ℕ × ℕ)) := measurableSet_singleton _
  have hρ0 : 0 ≤ ρ := zero_le_one.trans h1_rate.le
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr h1_rate
  let expWt : WithTop ℕ → ℝ≥0∞ :=
    WithTop.recTopCoe (⊤ : ℝ≥0∞) fun k ↦ (ENNReal.ofReal ρ) ^ k
  have hent_bound (n : ℕ) :
      entryExpMoment (coupledForwardKernel p) {(0, 0)} ρ (0, n) ≤
        ENNReal.ofReal ((1 + (ρ - 1) * D) * r ^ n) := by
    obtain ⟨hfin_ret, _, hint_pow, hlow, hup⟩ :=
      mainCor_of_drift (coupledForwardKernel p) hdr hB_meas hpet (kendallMC_nonneg B hr)
        (fun z hz ↦ kendallV_le_kendallMC hr hz) h1_rate hrate_lt_raw (0, n)
    set Pn := markovChainLaw (Measure.dirac ((0 : ℕ), n)) (coupledForwardKernel p)
    have hpow_int : ∫ ω, ρ ^ (firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω).untopD 0 ∂Pn ≤
        1 + (ρ - 1) * D * kendallV r (0, n) := by
      have hmul := (div_le_iff₀ hρ_sub).mp (hlow.trans hup); linarith
    have hle_rn : 1 + (ρ - 1) * D * kendallV r (0, n) ≤ (1 + (ρ - 1) * D) * r ^ n := by
      have h1 : (ρ - 1) * D * kendallV r (0, n) ≤ (ρ - 1) * D * r ^ n :=
        mul_le_mul_of_nonneg_left (kendallV_zero_le_pow hr.le n) (mul_nonneg hρ_sub.le hD0)
      linarith [one_le_pow₀ hr.le (n := n)]
    have hae_ent :
        (fun ω : ℕ → ℕ × ℕ ↦ expWt (firstEntryTime ({(0, 0)} : Set (ℕ × ℕ)) ω)) ≤ᵐ[Pn]
          fun ω ↦ ENNReal.ofReal (ρ ^ (firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω).untopD 0) := by
      filter_upwards [hfin_ret] with ω hfin
      obtain ⟨k₂, hk₂⟩ := WithTop.ne_top_iff_exists.mp hfin
      have hle_top := firstEntryTime_le_firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω
      obtain ⟨k₁, hk₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top hfin hle_top)
      have hk12 : k₁ ≤ k₂ := WithTop.coe_le_coe.mp (hk₁ ▸ hk₂ ▸ hle_top)
      have hu₂ : (firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω).untopD 0 = k₂ := by
        rw [← hk₂]; rfl
      dsimp only [expWt]
      rw [← hk₁, WithTop.recTopCoe_coe, hu₂, ← ENNReal.ofReal_pow hρ0]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ h1_rate.le hk12)
    calc entryExpMoment (coupledForwardKernel p) {(0, 0)} ρ (0, n)
        ≤ ∫⁻ ω, ENNReal.ofReal (ρ ^ (firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω).untopD 0) ∂Pn :=
          lintegral_mono_ae hae_ent
      _ = ENNReal.ofReal (∫ ω, ρ ^ (firstReturnTime ({(0, 0)} : Set (ℕ × ℕ)) ω).untopD 0 ∂Pn) :=
          (ofReal_integral_eq_lintegral_ofReal hint_pow
            (ae_of_all _ fun ω ↦ pow_nonneg hρ0 _)).symm
      _ ≤ ENNReal.ofReal (1 + (ρ - 1) * D * kendallV r (0, n)) :=
          ENNReal.ofReal_le_ofReal hpow_int
      _ ≤ ENNReal.ofReal ((1 + (ρ - 1) * D) * r ^ n) := ENNReal.ofReal_le_ofReal hle_rn
  obtain ⟨hsumm_delay, hdelay_le⟩ := tsum_stationaryDelay_mul_pow_le hp hr hsumm hB
  have hM1_nn : 0 ≤ 1 + (ρ - 1) * D := by nlinarith
  set M_T : ℝ := (1 + (ρ - 1) * D) * (B / (r - 1))
  have hMT_nn : 0 ≤ M_T := mul_nonneg hM1_nn (div_nonneg hB0 (sub_pos.mpr hr).le)
  set P := markovChainLaw ((Measure.dirac (0 : ℕ)).prod (eMeasure p)) (coupledForwardKernel p)
  have hP_exp : ∫⁻ ω, expWt (couplingTime ω) ∂P ≤ ENNReal.ofReal M_T := by
    have heq_ct : (fun ω : ℕ → ℕ × ℕ ↦ expWt (couplingTime ω)) =
        fun ω ↦ WithTop.recTopCoe (⊤ : ℝ≥0∞) (fun k ↦ (ENNReal.ofReal ρ) ^ k)
          (firstEntryTime ({(0, 0)} : Set (ℕ × ℕ)) ω) := by
      funext ω; rw [couplingTime_def]
    rw [heq_ct, lintegral_entryExpMoment_eq (coupledForwardKernel p)
        ((Measure.dirac 0).prod (eMeasure p)) hB_meas ρ,
      lintegral_prod _
        (measurable_entryExpMoment (coupledForwardKernel p) hB_meas ρ).aemeasurable,
      lintegral_dirac' _ (Measurable.lintegral_prod_right'
        (measurable_entryExpMoment (coupledForwardKernel p) hB_meas ρ)),
      lintegral_countable']
    have hterm (n : ℕ) :
        entryExpMoment (coupledForwardKernel p) {(0, 0)} ρ (0, n) * eMeasure p {n} ≤
          ENNReal.ofReal ((1 + (ρ - 1) * D) * (stationaryDelay p n * r ^ n)) := by
      refine (mul_le_mul' (hent_bound n) (eMeasure_singleton hp hmean n).le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hM1_nn (pow_nonneg (zero_le_one.trans hr.le) n))]
      congr 1; ring
    calc (∑' n : ℕ, entryExpMoment (coupledForwardKernel p) {(0, 0)} ρ (0, n) * eMeasure p {n})
        ≤ ∑' n : ℕ, ENNReal.ofReal ((1 + (ρ - 1) * D) * (stationaryDelay p n * r ^ n)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' n : ℕ, (1 + (ρ - 1) * D) * (stationaryDelay p n * r ^ n)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hM1_nn
            (mul_nonneg (stationaryDelay_nonneg hp n) (pow_nonneg (zero_le_one.trans hr.le) n)))
            (hsumm_delay.mul_left _)).symm
      _ = ENNReal.ofReal ((1 + (ρ - 1) * D) * ∑' n : ℕ, stationaryDelay p n * r ^ n) := by
          rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal M_T :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdelay_le hM1_nn)
  have hct_meas : Measurable couplingTime := by
    rw [show couplingTime = firstEntryTime ({(0, 0)} : Set (ℕ × ℕ)) from funext couplingTime_def]
    exact measurable_firstEntryTime hB_meas
  have hae_fin : ∀ᵐ ω ∂P, couplingTime ω ≠ ⊤ := by
    have hexp_meas : Measurable fun ω : ℕ → ℕ × ℕ ↦ expWt (couplingTime ω) :=
      (measurable_of_countable expWt).comp hct_meas
    filter_upwards [ae_lt_top hexp_meas (hP_exp.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω htop
    rw [htop] at hω; exact lt_irrefl ⊤ hω
  have hae_eq : (fun ω ↦ ENNReal.ofReal (ρ ^ (couplingTime ω).untopD 0)) =ᵐ[P]
      fun ω ↦ expWt (couplingTime ω) := by
    filter_upwards [hae_fin] with ω hfin
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hu : (couplingTime ω).untopD 0 = k := by rw [← hk]; rfl
    dsimp only [expWt]
    rw [hu, ← hk, WithTop.recTopCoe_coe, ENNReal.ofReal_pow hρ0]
  have hint_ct : Integrable (fun ω ↦ ρ ^ (couplingTime ω).untopD 0) P := by
    refine ⟨((measurable_of_countable fun t : WithTop ℕ ↦ ρ ^ t.untopD 0).comp
      hct_meas).aestronglyMeasurable, ?_⟩
    have hae_norm : (fun ω ↦ ‖ρ ^ (couplingTime ω).untopD 0‖ₑ) =ᵐ[P]
        fun ω ↦ expWt (couplingTime ω) :=
      hae_eq.mono fun ω h ↦ by simpa [Real.eNorm_eq_ofReal (pow_nonneg hρ0 _)] using h
    rw [HasFiniteIntegral, lintegral_congr_ae hae_norm]
    exact hP_exp.trans_lt ENNReal.ofReal_lt_top
  have hct_bound : ∫ ω, ρ ^ (couplingTime ω).untopD 0 ∂P ≤ M_T :=
    (ENNReal.ofReal_le_ofReal_iff hMT_nn).mp <| by
      rw [ofReal_integral_eq_lintegral_ofReal hint_ct (ae_of_all _ fun ω ↦ pow_nonneg hρ0 _),
        lintegral_congr_ae hae_eq]
      exact hP_exp
  obtain ⟨hsumm_ρ, htsum_ρ⟩ :=
    tsum_abs_renewalSeq_sub_mul_pow_le hp hmean h1_rate hae_fin hint_ct hct_bound
  rw [show (ρ / (ρ - 1)) * M_T = kendallConst r β B by rw [kendallConst_def]] at htsum_ρ
  intro r₂ hr₂
  have hle_term (n : ℕ) : |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1) ≤
      |renewalSeq p (n + 1) - stationaryLimit p| * ρ ^ (n + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₂.1 hr₂.2 (n + 1)) (abs_nonneg _)
  have hsumm_r₂ := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₂.1 _)) hle_term hsumm_ρ
  exact ⟨hsumm_r₂, (hsumm_r₂.tsum_le_tsum hle_term hsumm_ρ).trans htsum_ρ⟩

end MainTheorem

end

end Papers.arxiv_2303_04239
