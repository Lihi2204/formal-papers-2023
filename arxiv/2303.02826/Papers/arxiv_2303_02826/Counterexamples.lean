module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02826.MixtureShiryaev

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Heavy-Tailed Zero-Rate Counterexample for Periodic Shiryaev Stopping

Concrete probability model on canonical density, filtration, and stopping-time carriers showing
that the finite prior-entropy hypothesis `(A2)` made explicit in `MixtureShiryaev.lean` is necessary
when the change-point prior tail rate vanishes (`d = 0`), under standard Lean axioms.

Specifically, for `T = 1` positive binary densities on `Bool` (`quarterPreDensity`,
`quarterPostDensity`) with `0 < I < ∞` and a heavy-tailed change-point prior
(`heavyZeroRatePrior`) satisfying `d = 0` (`HasPriorTailRate π 0`) with infinite prior entropy
(`¬ HasFinitePriorEntropy π`), the single-threshold periodic Shiryaev stopping rule satisfies the
false-alarm constraint on `(0, 1)` yet incurs average detection delay strictly exceeding
`(1 + 1) |log α| / (I + 0)` for all sufficiently small `α > 0`, failing first-order asymptotic
equivalence `~ |log α| / (I + 0)` (`quarterSingleThresholdShiryaev_not_optimal`,
`exists_priorTailRate_zero_not_singleThresholdShiryaev_optimal`).

See `MultislotCounterexamples.lean` for the companion multislot counterexamples on zero mixing
weights (`p_S = 0`) and empty active slot subsets (`S = ∅`).

## Source correspondence & errata

* `arXiv:2303.02826v1`,  (`main.tex:297-312`).
* In  (`arXiv:2303.02826v1`), when the prior tail rate satisfies `d = 0` (unlike
  the geometric prior where `d > 0`), the single-threshold periodic Shiryaev upper bound requires
  finite prior entropy `(A2)`.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal

section SharedCounterexampleHelpers

private lemma sInf_natCast_image_eq_coe_imp {P : ℕ → Prop} {N : ℕ}
    (heq : sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | P n}) = (N : ℕ∞)) : P N := by
  by_contra hPN
  refine absurd (Nat.cast_le.mp ((le_sInf (a := ((N + 1 : ℕ) : ℕ∞)) ?_).trans heq.le)) (by omega)
  rintro _ ⟨k, hkP, rfl⟩
  have := Nat.cast_le.mp (heq ▸ sInf_le (Set.mem_image_of_mem _ hkP))
  exact Nat.cast_le.mpr (by have : k ≠ N := fun h ↦ hPN (h ▸ hkP); omega)

private lemma eventually_Ioo_nhdsGT {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), α ∈ Ioo 0 b :=
  eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Iio_mem_nhds hb) fun _ h1 h0 ↦ ⟨h0, h1⟩)

private lemma not_isEquivalent_toReal_of_eventually_gt {u : ℝ → ℝ≥0∞} {v : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hv : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), 0 < v α)
    (hgt : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), ENNReal.ofReal ((1 + ε) * v α) < u α) :
    ¬ ((fun α ↦ (u α).toReal) ~[nhdsWithin 0 (Ioi 0)] v) := by
  intro heq
  set c := min (ε / 2) (1 / 2)
  have hc : 0 < c := lt_min (half_pos hε) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hv.and hgt).and (heq.isLittleO.bound hc)))
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  obtain ⟨⟨hv_pos, hu_gt⟩, hbd⟩ := hball hmem (half_pos hδ)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hv_pos] at hbd
  rcases eq_or_ne (u (δ / 2)) ⊤ with htop | hfin
  · rw [htop, ENNReal.toReal_top, zero_sub, abs_neg, abs_of_pos hv_pos] at hbd
    nlinarith [min_le_right (ε / 2) (1 / 2)]
  · have hm := ENNReal.toReal_mono hfin hu_gt.le
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hv_pos.le)] at hm
    nlinarith [min_le_left (ε / 2) (1 / 2), le_abs_self ((u (δ / 2)).toReal - v (δ / 2))]

private lemma measurableSet_lt_natCast_succ {𝒳 : Type*} [MeasurableSpace 𝒳]
    {τ : (ℕ → 𝒳) → ℕ∞} (hτ : IsObsStoppingTime τ) (m : ℕ) :
    MeasurableSet[obsFiltration 𝒳 m] {ω | τ ω < ((m + 1 : ℕ) : ℕ∞)} := by
  convert hτ.isStoppingTime m using 1
  ext ω; simp only [Set.mem_ofPred_eq]
  cases τ ω with
  | top => exact ⟨fun h ↦ absurd h not_top_lt,
      fun h ↦ absurd h (not_le_of_gt (ENat.natCast_lt_top m))⟩
  | coe k => exact ⟨fun h ↦ Nat.cast_le.mpr (by have := Nat.cast_lt.mp h; omega),
      fun h ↦ Nat.cast_lt.mpr (by have := Nat.cast_le.mp h; omega)⟩

private lemma one_sub_ennreal_ofReal {p : ℝ} (hp0 : 0 ≤ p) :
    (1 : ℝ≥0∞) - ENNReal.ofReal p = ENNReal.ofReal (1 - p) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0]

private lemma lintegral_enat_sub_ge_of_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → ℕ∞} {E : Set Ω} (hE : MeasurableSet E) {k d : ℕ}
    (hgt : ∀ ω ∈ E, ((k + d : ℕ) : ℕ∞) < τ ω) :
    P E * (d : ℝ≥0∞) ≤ ∫⁻ ω, (τ ω - (k : ℕ∞)).toENNReal ∂P := by
  rw [mul_comm]
  refine (lintegral_indicator_const hE (d : ℝ≥0∞)).symm.trans_le (lintegral_mono fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
    have h1 := hgt ω hω
    cases hτ_val : τ ω with
    | top => simp
    | coe j =>
      rw [hτ_val] at h1
      have hj : k + d < j := Nat.cast_lt.mp h1
      rw [show ((j : ℕ∞) - (k : ℕ∞)).toENNReal = ((j - k : ℕ) : ℝ≥0∞) by norm_cast]
      exact Nat.cast_le.mpr (by omega)
  · simp [hω]

private lemma isPosDensity_bool_ite {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsPosDensity (Measure.count : Measure Bool) (fun b : Bool ↦ if b then p else 1 - p) := by
  rw [isPosDensity_iff]
  refine ⟨measurable_of_countable _, fun b ↦ by cases b <;> simp [hp0, show 0 < 1 - p by linarith],
    ?_⟩
  rw [lintegral_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte,
    Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_add hp0.le (by linarith), add_sub_cancel, ENNReal.ofReal_one]

private lemma symm_bool_llr_sq_and_abs {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) (b : Bool) :
    let f : Bool → ℝ := fun x ↦ if x then p else 1 - p
    let g : Bool → ℝ := fun x ↦ if x then 1 - p else p
    |Real.log (g b / f b)| = Real.log ((1 - p) / p) ∧
      (Real.log (g b / f b)) ^ 2 = (Real.log ((1 - p) / p)) ^ 2 := by
  dsimp only
  have hlog_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, (inv_div (1 - p) p).symm, Real.log_inv, abs_neg,
      abs_of_pos hlog_pos, neg_sq, and_self]
  · simp only [↓reduceIte, abs_of_pos hlog_pos, and_self]

private lemma hasPosFiniteSecondMomentLLR_symm_bool {T : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) : HasPosFiniteSecondMomentLLR (Measure.count : Measure Bool)
      (fun _ : Fin T ↦ fun b : Bool ↦ if b then p else 1 - p)
      (fun _ : Fin T ↦ fun b : Bool ↦ if b then 1 - p else p) := by
  rw [hasPosFiniteSecondMomentLLR_iff]; intro _
  have hg : IsPosDensity Measure.count (fun b : Bool ↦ if b then 1 - p else p) := by
    simpa only [show 1 - (1 - p) = p by ring] using
      isPosDensity_bool_ite (p := 1 - p) (by linarith) (by linarith)
  let _ := hg.isDensity.isProbabilityMeasure_densityMeasure
  set L := Real.log ((1 - p) / p)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  refine ⟨MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable L
    (Filter.Eventually.of_forall fun b ↦ by
      rw [Real.norm_eq_abs, (symm_bool_llr_sq_and_abs hp0 hp_half b).1]), ?_⟩
  rw [show (fun b : Bool ↦ (Real.log ((if b then 1 - p else p) /
      (if b then p else 1 - p))) ^ 2) = fun _ ↦ L ^ 2 from
      funext fun b ↦ (symm_bool_llr_sq_and_abs hp0 hp_half b).2,
    integral_const, probReal_univ, one_smul]
  exact sq_pos_of_pos hL_pos

private lemma telescoping_hasSum_of_tendsto_zero {ψ : ℕ → ℝ} (hant : Antitone ψ)
    (hlim : Tendsto ψ atTop (nhds 0)) (m : ℕ) :
    HasSum (fun k : ℕ ↦ ψ (m + k) - ψ (m + k + 1)) (ψ m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sub_nonneg.mpr (hant (by omega)))]
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, (ψ (m + k) - ψ (m + k + 1))) = ψ m - ψ (m + n) := by
    simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun k ↦ ψ (m + k)) n
  simp_rw [hsum]
  simpa only [sub_zero, Function.comp_def, Nat.add_comm _ m] using
    tendsto_const_nhds (x := ψ m).sub (hlim.comp (tendsto_add_atTop_nat m))

private lemma tendsto_log_add_two_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
  have hdiv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (nhds 2)).div_atTop
        tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    exact h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only; field_simp [(Nat.cast_pos.mpr hn).ne']⟩)
  have hlim0 : Tendsto (fun n : ℕ ↦ 6 * ((((n : ℝ) + 2) / (n : ℝ)) ^ (1 / 6 : ℝ) *
      (n : ℝ) ^ (-(5 / 6 : ℝ)))) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, Real.one_rpow] using tendsto_const_nhds.mul
      ((hdiv1.rpow_const (Or.inl (by norm_num))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hlim0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hlog6 : Real.log ((n : ℝ) + 2) ≤ 6 * ((n : ℝ) + 2) ^ (1 / 6 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 6 : ℝ))
    rw [Real.log_rpow hx_pos] at h1; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hn_pos.le)]
  refine (div_le_div_of_nonneg_right hlog6 hn_pos.le).trans_eq ?_
  have hnpow : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) ^ (-(5 / 6 : ℝ)) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_neg_one]; congr 1; norm_num
  rw [Real.div_rpow hx_pos.le hn_pos.le, div_eq_mul_inv, div_eq_mul_inv,
    hnpow, Real.rpow_neg hn_pos.le, one_mul, one_div (6 : ℝ),
    div_eq_mul_inv (a := ((n : ℝ) + 2) ^ (6⁻¹ : ℝ)), mul_assoc, mul_assoc]

private lemma pow27_le_exp_nat (n : ℕ) : (2.7 : ℝ) ^ n ≤ Real.exp (n : ℝ) :=
  (pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) n).trans_eq
    (by rw [← Real.exp_nat_mul, mul_one])

end SharedCounterexampleHelpers

section HeavyZeroRateCounterexample

/-- Pre-change `1`-periodic binary probability density `f 0 b = if b then 1 / 4 else 3 / 4` on
`Bool` with respect to `Measure.count`. -/
noncomputable def quarterPreDensity (_ : Fin 1) (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4
/-- Definitional unfolding of `quarterPreDensity`. -/
theorem quarterPreDensity_def :
    quarterPreDensity = fun (_ : Fin 1) (b : Bool) ↦ if b then (1 : ℝ) / 4 else 3 / 4 := rfl
/-- Pointwise evaluation of `quarterPreDensity`. -/
@[simp, grind =]
theorem quarterPreDensity_apply (i : Fin 1) (b : Bool) :
    quarterPreDensity i b = if b then 1 / 4 else 3 / 4 := rfl

/-- Post-change `1`-periodic binary probability density `g 0 b = if b then 3 / 4 else 1 / 4` on
`Bool` with respect to `Measure.count`. -/
noncomputable def quarterPostDensity (_ : Fin 1) (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4
/-- Definitional unfolding of `quarterPostDensity`. -/
theorem quarterPostDensity_def :
    quarterPostDensity = fun (_ : Fin 1) (b : Bool) ↦ if b then (3 : ℝ) / 4 else 1 / 4 := rfl
/-- Pointwise evaluation of `quarterPostDensity`. -/
@[simp, grind =]
theorem quarterPostDensity_apply (i : Fin 1) (b : Bool) :
    quarterPostDensity i b = if b then 3 / 4 else 1 / 4 := rfl

/-- Heavy-tailed survival function `ψ(n) = √(log 2 / log (n + 2))` decaying sub-exponentially with
tail rate `d = 0`. -/
noncomputable def heavyZeroRateTail (n : ℕ) : ℝ := Real.sqrt (Real.log 2 / Real.log ((n : ℝ) + 2))
/-- Definitional unfolding of `heavyZeroRateTail`. -/
theorem heavyZeroRateTail_def :
    heavyZeroRateTail = fun n : ℕ ↦ Real.sqrt (Real.log 2 / Real.log ((n : ℝ) + 2)) := rfl
/-- Pointwise evaluation of `heavyZeroRateTail`. -/
@[simp]
theorem heavyZeroRateTail_apply (n : ℕ) :
    heavyZeroRateTail n = Real.sqrt (Real.log 2 / Real.log ((n : ℝ) + 2)) := rfl

/-- Heavy-tailed change-point prior `π 0 = 0`, `π (n + 1) = heavyZeroRateTail n -
heavyZeroRateTail (n + 1)`. -/
noncomputable def heavyZeroRatePrior (n : ℕ) : ℝ :=
  match n with | 0 => 0 | k + 1 => heavyZeroRateTail k - heavyZeroRateTail (k + 1)
/-- Definitional unfolding of `heavyZeroRatePrior`. -/
theorem heavyZeroRatePrior_def : heavyZeroRatePrior = fun n : ℕ ↦ match n with
      | 0 => 0 | k + 1 => heavyZeroRateTail k - heavyZeroRateTail (k + 1) := rfl
/-- Evaluation of `heavyZeroRatePrior` at `0`. -/
@[simp, grind =]
theorem heavyZeroRatePrior_zero : heavyZeroRatePrior 0 = 0 := rfl
/-- Evaluation of `heavyZeroRatePrior` at `k + 1`. -/
@[simp, grind =]
theorem heavyZeroRatePrior_succ (k : ℕ) :
    heavyZeroRatePrior (k + 1) = heavyZeroRateTail k - heavyZeroRateTail (k + 1) := rfl

/-- For every slot index `i`, `quarterPreDensity i` is a strictly positive probability density
with respect to `Measure.count`. -/
theorem quarterPreDensity_isPosDensity (i : Fin 1) :
    IsPosDensity Measure.count (quarterPreDensity i) := by
  simpa only [quarterPreDensity_def, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
    isPosDensity_bool_ite (p := 1 / 4) (by norm_num) (by norm_num)

/-- For every slot index `i`, `quarterPostDensity i` is a strictly positive probability density
with respect to `Measure.count`. -/
theorem quarterPostDensity_isPosDensity (i : Fin 1) :
    IsPosDensity Measure.count (quarterPostDensity i) := by
  simpa only [quarterPostDensity_def, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using
    isPosDensity_bool_ite (p := 3 / 4) (by norm_num) (by norm_num)

/-- The binary density pair `(quarterPreDensity, quarterPostDensity)` has positive finite
second-moment log-likelihood ratios with respect to `Measure.count`. -/
theorem quarter_hasPosFiniteSecondMomentLLR :
    HasPosFiniteSecondMomentLLR Measure.count quarterPreDensity quarterPostDensity := by
  simpa only [quarterPreDensity_def, quarterPostDensity_def,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
    hasPosFiniteSecondMomentLLR_symm_bool (T := 1) (p := 1 / 4) (by norm_num) (by norm_num)

private lemma quarter_klDiv_pos_and_ne_top :
    0 < periodicKLDiv Measure.count quarterPostDensity quarterPreDensity ∧
      periodicKLDiv Measure.count quarterPostDensity quarterPreDensity ≠ ⊤ := by
  have hM1 := quarter_hasPosFiniteSecondMomentLLR.hasPosFiniteFirstMomentLLR
    fun i ↦ (quarterPostDensity_isPosDensity i).isDensity
  rw [← multislotKLDiv_univ]
  exact ⟨multislotKLDiv_pos quarterPreDensity_isPosDensity quarterPostDensity_isPosDensity hM1
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 1)).Nonempty),
   multislotKLDiv_ne_top quarterPreDensity_isPosDensity quarterPostDensity_isPosDensity hM1
    Finset.univ⟩

private lemma quarter_klDiv_toReal_ge :
    1 / 4 ≤ (periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal := by
  rw [toReal_periodicKLDiv quarterPostDensity_isPosDensity quarterPreDensity_isPosDensity
    quarter_klDiv_pos_and_ne_top.2, Finset.univ_unique, Finset.sum_singleton, Nat.cast_one,
    div_one, integral_fintype Integrable.of_finite]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Measure.real_def,
    Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul, quarterPostDensity_apply,
    quarterPreDensity_apply, ↓reduceIte]
  rw [show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num,
    show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
  linarith [Real.log_exp 1, Real.log_le_log (Real.exp_pos 1)
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])]

private lemma heavyZeroRateTail_pos (n : ℕ) : 0 < heavyZeroRateTail n := by
  rw [heavyZeroRateTail_apply, Real.sqrt_pos]
  exact div_pos (Real.log_pos (by norm_num))
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma heavyZeroRateTail_le_one (n : ℕ) : heavyZeroRateTail n ≤ 1 := by
  rw [heavyZeroRateTail_apply, Real.sqrt_le_one]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (div_le_one (Real.log_pos (by linarith))).mpr (Real.log_le_log (by norm_num) hn2)

private lemma heavyZeroRateTail_antitone : Antitone heavyZeroRateTail := by
  intro m n hmn
  rw [heavyZeroRateTail_apply, heavyZeroRateTail_apply]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.add_le_add_right hmn 2
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num))
    (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hmn'))

private lemma heavyZeroRateTail_tendsto_zero : Tendsto heavyZeroRateTail atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  rw [← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hlog)

private lemma heavyZeroRatePrior_isChangePrior : IsChangePrior heavyZeroRatePrior := by
  rw [isChangePrior_iff]
  refine ⟨rfl, fun n hn ↦ ?_, ?_⟩
  · cases n with
    | zero => omega
    | succ k => exact sub_nonneg.mpr (heavyZeroRateTail_antitone (by omega))
  · have h0 : heavyZeroRateTail 0 = 1 := by
      rw [heavyZeroRateTail_apply, Nat.cast_zero, zero_add,
        div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.sqrt_one]
    simpa only [heavyZeroRatePrior_succ, h0, zero_add] using
      telescoping_hasSum_of_tendsto_zero heavyZeroRateTail_antitone heavyZeroRateTail_tendsto_zero 0

private lemma priorTail_heavyZeroRatePrior (n : ℕ) :
    priorTail heavyZeroRatePrior n = heavyZeroRateTail n := by
  rw [priorTail_def]
  have hsum := telescoping_hasSum_of_tendsto_zero heavyZeroRateTail_antitone
    heavyZeroRateTail_tendsto_zero n
  simp_rw [show ∀ k, n + 1 + k = (n + k) + 1 by intro k; omega, heavyZeroRatePrior_succ]
  exact hsum.tsum_eq

private lemma heavyZeroRatePrior_hasPriorTailRate_zero : HasPriorTailRate heavyZeroRatePrior 0 := by
  rw [hasPriorTailRate_iff]
  refine ⟨le_rfl, fun n ↦ ?_, ?_⟩
  · rw [priorTail_heavyZeroRatePrior]
    exact heavyZeroRateTail_pos n
  · rw [neg_zero]
    have hconst : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (nhds (1 / 2)) := tendsto_const_nhds
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      (by simpa only [mul_zero] using hconst.mul tendsto_log_add_two_div_nat)
    rw [priorTail_heavyZeroRatePrior, Real.norm_eq_abs]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ Real.log 2 * ((n : ℝ) + 2) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 2) / 2 by linarith)
      rw [Real.log_div (by linarith) two_ne_zero] at h1
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hdiv_ge : 1 / ((n : ℝ) + 2) ≤ Real.log 2 / Real.log ((n : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by linarith) (Real.log_pos (by linarith))]
      linarith
    have hψ_ge : Real.sqrt (1 / ((n : ℝ) + 2)) ≤ heavyZeroRateTail n := by
      rw [heavyZeroRateTail_apply]
      exact Real.sqrt_le_sqrt hdiv_ge
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (heavyZeroRateTail_pos n).le (heavyZeroRateTail_le_one n)) hn_pos.le),
      ← neg_div, ← mul_div_assoc]
    have hlog_ge : -(1 / 2 : ℝ) * Real.log ((n : ℝ) + 2) ≤ Real.log (heavyZeroRateTail n) := by
      have hrew : Real.log (Real.sqrt (1 / ((n : ℝ) + 2))) =
          -(1 / 2 : ℝ) * Real.log ((n : ℝ) + 2) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
          one_div ((n : ℝ) + 2), Real.log_inv]
        ring
      rw [← hrew]
      exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hψ_ge
    exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

private lemma heavyZeroRatePrior_succ_le (j : ℕ) :
    heavyZeroRatePrior (j + 1) ≤ 1 / ((j : ℝ) + 1) := by
  rw [heavyZeroRatePrior_succ, heavyZeroRateTail_apply, heavyZeroRateTail_apply]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have ha_le1 : Real.sqrt (Real.log 2 / Real.log ((j : ℝ) + 2)) ≤ 1 := heavyZeroRateTail_le_one j
  set L0 := Real.log ((j : ℝ) + 2)
  set L1 := Real.log (((j + 1 : ℕ) : ℝ) + 2)
  set a := Real.log 2 / L0
  set b := Real.log 2 / L1
  have hL0_pos : 0 < L0 := Real.log_pos (by linarith)
  have hL1_pos : 0 < L1 := Real.log_pos (by push_cast; linarith)
  have hL_le : L0 ≤ L1 := Real.log_le_log (by linarith) (by push_cast; linarith)
  have ha0 : 0 < a := div_pos (Real.log_pos (by norm_num)) hL0_pos
  have hb0 : 0 < b := div_pos (Real.log_pos (by norm_num)) hL1_pos
  have hsum_pos : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos (Real.sqrt_pos.mpr ha0) (Real.sqrt_pos.mpr hb0)
  have hdiff : Real.sqrt a - Real.sqrt b = (a - b) / (Real.sqrt a + Real.sqrt b) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le]
  have hL1_ge : 1 ≤ L1 := by
    have : Real.log 3 ≤ L1 := Real.log_le_log (by norm_num) (by push_cast; linarith)
    linarith [Real.log_exp 1, Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9])]
  have hsub_log : L1 - L0 ≤ 1 / ((j : ℝ) + 1) := by
    rw [← Real.log_div (by push_cast; linarith) (by linarith)]
    have hle := Real.log_le_sub_one_of_pos
      (show 0 < (((j + 1 : ℕ) : ℝ) + 2) / ((j : ℝ) + 2) by positivity)
    have hstep : (((j + 1 : ℕ) : ℝ) + 2) / ((j : ℝ) + 2) - 1 ≤ 1 / ((j : ℝ) + 1) := by
      push_cast
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  have hab : a - b = a * ((L1 - L0) / L1) := by
    have h : Real.log 2 / L0 - Real.log 2 / L1 = (Real.log 2 / L0) * ((L1 - L0) / L1) := by
      rw [div_sub_div _ _ hL0_pos.ne' hL1_pos.ne', div_mul_div_comm]
      congr 1
      ring
    exact h
  have ha_div : a / (Real.sqrt a + Real.sqrt b) ≤ Real.sqrt a := by
    rw [div_le_iff₀ hsum_pos]
    nlinarith [Real.mul_self_sqrt ha0.le, Real.sqrt_pos.mpr ha0, Real.sqrt_pos.mpr hb0]
  have hfrac : (L1 - L0) / L1 ≤ 1 / ((j : ℝ) + 1) :=
    (div_le_div_of_nonneg_right hsub_log hL1_pos.le).trans
      (div_le_self (one_div_nonneg.mpr (by linarith)) hL1_ge)
  have hrew : (a - b) / (Real.sqrt a + Real.sqrt b) =
      (a / (Real.sqrt a + Real.sqrt b)) * ((L1 - L0) / L1) := by rw [hab]; ring
  rw [hdiff, hrew]
  exact (mul_le_mul (ha_div.trans ha_le1) hfrac (div_nonneg (sub_nonneg.mpr hL_le) hL1_pos.le)
    zero_le_one).trans_eq (one_mul _)

private lemma heavyZeroRatePrior_not_hasFinitePriorEntropy :
    ¬ HasFinitePriorEntropy heavyZeroRatePrior := by
  rw [hasFinitePriorEntropy_iff]
  intro hsum
  have hpi_pos (n : ℕ) : 0 < heavyZeroRatePrior (n + 1) :=
    sub_pos.mpr (heavyZeroRateTail_antitone.strictAnti_of_injective (fun a b hab ↦ by
      rw [heavyZeroRateTail_apply, heavyZeroRateTail_apply] at hab
      have h1 := (Real.sqrt_inj
        (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith)))
        (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith)))).mp hab
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at h1
      rw [one_div, one_div, inv_inj] at h1
      have h3 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith [Nat.cast_nonneg (α := ℝ) a]))
        (Set.mem_Ioi.mpr (by linarith [Nat.cast_nonneg (α := ℝ) b])) h1
      exact Nat.cast_injective (add_right_cancel h3)) (Nat.lt_succ_self n))
  have hterm_ge (n : ℕ) (hn : 1 ≤ n) : (Real.sqrt (Real.log 2) / 4) *
        (Real.sqrt (Real.log (((n + 1 : ℕ) : ℝ) + 2)) - Real.sqrt (Real.log ((n : ℝ) + 2))) ≤
      heavyZeroRatePrior (n + 1) * |Real.log (heavyZeroRatePrior (n + 1))| := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    set L0 := Real.log ((n : ℝ) + 2)
    set L1 := Real.log (((n + 1 : ℕ) : ℝ) + 2)
    have hL0_pos : 0 < L0 := Real.log_pos (by linarith)
    have hL1_pos : 0 < L1 := Real.log_pos (by push_cast; linarith)
    have hpi_lt1 : heavyZeroRatePrior (n + 1) ≤ 1 / Real.sqrt ((n : ℝ) + 2) := by
      refine (heavyZeroRatePrior_succ_le n).trans ?_
      rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn
      have hsq : (Real.sqrt ((n : ℝ) + 2)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) + 2)]
    have habs_ge : (1 / 2 : ℝ) * L0 ≤ |Real.log (heavyZeroRatePrior (n + 1))| := by
      have hle1 : heavyZeroRatePrior (n + 1) ≤ 1 :=
        hpi_lt1.trans ((div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr
          (Real.le_sqrt_of_sq_le (by linarith)))
      rw [abs_of_nonpos (Real.log_nonpos (hpi_pos n).le hle1), ← neg_le_neg_iff, neg_neg]
      have hlog_le := Real.log_le_log (hpi_pos n) hpi_lt1
      rw [Real.log_div one_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne', Real.log_one,
        zero_sub, Real.sqrt_eq_rpow, Real.log_rpow (by linarith)] at hlog_le
      linarith
    have hpi_ge : (Real.sqrt (Real.log 2) / (2 * L0)) * (Real.sqrt L1 - Real.sqrt L0) ≤
        heavyZeroRatePrior (n + 1) := by
      rw [heavyZeroRatePrior_succ, heavyZeroRateTail_apply, heavyZeroRateTail_apply,
        Real.sqrt_div (Real.log_nonneg (by norm_num)),
        Real.sqrt_div (Real.log_nonneg (by norm_num)),
        show Real.sqrt (Real.log 2) / Real.sqrt L0 - Real.sqrt (Real.log 2) / Real.sqrt L1 =
          Real.sqrt (Real.log 2) * (Real.sqrt L1 - Real.sqrt L0) / (Real.sqrt L0 * Real.sqrt L1) by
            field_simp [(Real.sqrt_pos.mpr hL0_pos).ne', (Real.sqrt_pos.mpr hL1_pos).ne']]
      have hL1_le : L1 ≤ 2 * L0 := by
        rw [show 2 * L0 = Real.log (((n : ℝ) + 2) ^ 2) by rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (by push_cast; linarith) (by push_cast; nlinarith)
      have hprod_le : Real.sqrt L0 * Real.sqrt L1 ≤ 2 * L0 :=
        (mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hL1_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by linarith))
      have hdiff_nn : 0 ≤ Real.sqrt L1 - Real.sqrt L0 :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by push_cast; linarith)))
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hdiff_nn)
        (mul_pos (Real.sqrt_pos.mpr hL0_pos) (Real.sqrt_pos.mpr hL1_pos)) hprod_le
    exact (show (Real.sqrt (Real.log 2) / 4) * (Real.sqrt L1 - Real.sqrt L0) =
      ((Real.sqrt (Real.log 2) / (2 * L0)) * (Real.sqrt L1 - Real.sqrt L0)) * ((1 / 2 : ℝ) * L0) by
        field_simp [hL0_pos.ne']
        ring).trans_le
      (mul_le_mul hpi_ge habs_ge (by positivity) (hpi_pos n).le)
  set B : ℝ := ∑' n : ℕ, heavyZeroRatePrior (n + 1) * |Real.log (heavyZeroRatePrior (n + 1))|
  have hB_nn : 0 ≤ B := tsum_nonneg fun n ↦ mul_nonneg (hpi_pos n).le (abs_nonneg _)
  set c : ℝ := Real.sqrt (Real.log 2) / 4
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))) (by norm_num)
  set N : ℕ := ⌈Real.exp ((B / c + Real.sqrt (Real.log 3)) ^ 2)⌉₊
  have hsum_le : ∑ n ∈ Finset.Ico 1 (N + 1),
      c * (Real.sqrt (Real.log (((n + 1 : ℕ) : ℝ) + 2)) - Real.sqrt (Real.log ((n : ℝ) + 2))) ≤ B :=
    (Finset.sum_le_sum fun n hn ↦ hterm_ge n (Finset.mem_Ico.mp hn).1).trans
      (hsum.sum_le_tsum (Finset.Ico 1 (N + 1)) fun n _ ↦ mul_nonneg (hpi_pos n).le (abs_nonneg _))
  have htel : ∑ n ∈ Finset.Ico 1 (N + 1),
      (Real.sqrt (Real.log (((n + 1 : ℕ) : ℝ) + 2)) - Real.sqrt (Real.log ((n : ℝ) + 2))) =
      Real.sqrt (Real.log (((N + 1 : ℕ) : ℝ) + 2)) - Real.sqrt (Real.log 3) := by
    rw [show Finset.Ico 1 (N + 1) = Finset.Ico 1 (1 + N) by ring_nf, Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (Real.log (((1 + k : ℕ) : ℝ) + 2))) N
    rw [show 1 + N - 1 = N by omega]
    convert h1 using 2 <;> push_cast <;> ring_nf
  rw [← Finset.mul_sum, htel] at hsum_le
  have hN_ge : Real.exp ((B / c + Real.sqrt (Real.log 3)) ^ 2) ≤ (N : ℝ) := Nat.le_ceil _
  have hsq_lt : (B / c + Real.sqrt (Real.log 3)) ^ 2 < Real.log (((N + 1 : ℕ) : ℝ) + 2) :=
    ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hN_ge)).trans_lt
      (Real.log_lt_log (lt_of_lt_of_le (Real.exp_pos _) hN_ge) (by push_cast; linarith))
  have hgt_sqrt : B / c + Real.sqrt (Real.log 3) < Real.sqrt (Real.log (((N + 1 : ℕ) : ℝ) + 2)) :=
    (Real.sqrt_sq (by positivity)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt)
  have hmul := (div_lt_iff₀ hc_pos).mp (show B / c <
    Real.sqrt (Real.log (((N + 1 : ℕ) : ℝ) + 2)) - Real.sqrt (Real.log 3) by linarith)
  linarith [mul_comm c (Real.sqrt (Real.log (((N + 1 : ℕ) : ℝ) + 2)) - Real.sqrt (Real.log 3))]

private lemma sum_inv_sqrt_mul_nine_tenths_le (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 / Real.sqrt (j : ℝ)) * (9 / 10 : ℝ) ^ (k + 1 - j) ≤
      92 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
  have hber (m : ℕ) : (9 / 10 : ℝ) ^ m ≤ 9 / ((m + 1 : ℕ) : ℝ) := by
    have h1 : 1 + (m : ℝ) * (1 / 9 : ℝ) ≤ (10 / 9 : ℝ) ^ m := by
      simpa only [show (1 : ℝ) + 1 / 9 = 10 / 9 by norm_num] using
        one_add_mul_le_pow (a := (1 / 9 : ℝ)) (by norm_num) m
    have hpow_pos : 0 < (10 / 9 : ℝ) ^ m := pow_pos (by norm_num) m
    rw [show (9 / 10 : ℝ) ^ m = ((10 / 9 : ℝ) ^ m)⁻¹ by rw [← inv_pow]; norm_num,
      le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
    have hlin : ((m + 1 : ℕ) : ℝ) ≤ 9 * (1 + (m : ℝ) * (1 / 9 : ℝ)) := by
      push_cast; linarith
    have hle9 : ((m + 1 : ℕ) : ℝ) * ((10 / 9 : ℝ) ^ m)⁻¹ ≤ 9 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpow_pos]; nlinarith
    linarith [mul_comm ((10 / 9 : ℝ) ^ m)⁻¹ ((m + 1 : ℕ) : ℝ)]
  rw [(Finset.sum_filter_add_sum_filter_not _ (fun j ↦ k + 1 ≤ 2 * j) _).symm]
  have hpart1 : ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ k + 1 ≤ 2 * j),
      (1 / Real.sqrt (j : ℝ)) * (9 / 10 : ℝ) ^ (k + 1 - j) ≤ 20 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum
      (g := fun j : ℕ ↦ (2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) * (9 / 10 : ℝ) ^ (k + 1 - j))
      fun j hj ↦ ?_).trans ?_
    · obtain ⟨hj_mem, hj_ge⟩ := Finset.mem_filter.mp hj
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj_mem).1))
        (by positivity)]
      have hsq : ((k + 1 : ℕ) : ℝ) ≤ (2 * Real.sqrt (j : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j)]
        have : (k + 1 : ℝ) ≤ 2 * (j : ℝ) := by
          exact_mod_cast hj_ge
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (j : ℝ))] at hrt; linarith
    · rw [← Finset.mul_sum]
      have hsub1 : ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ k + 1 ≤ 2 * j),
          (9 / 10 : ℝ) ^ (k + 1 - j) ≤ ∑ j ∈ Finset.Icc 1 k, (9 / 10 : ℝ) ^ (k + 1 - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ pow_nonneg (by norm_num) _
      have hsub2 : ∑ j ∈ Finset.Icc 1 k, (9 / 10 : ℝ) ^ (k + 1 - j) ≤
          ∑ m ∈ Finset.range (k + 1), (9 / 10 : ℝ) ^ m := by
        rw [← Finset.sum_image (f := fun m : ℕ ↦ (9 / 10 : ℝ) ^ m) (g := fun j ↦ k + 1 - j)
          (fun _ h₁ _ h₂ heq ↦ by
            dsimp only at heq
            have := (Finset.mem_Icc.mp h₁).2
            have := (Finset.mem_Icc.mp h₂).2
            omega)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).1; omega))
          (fun _ _ _ ↦ pow_nonneg (by norm_num) _)
      have hsub_sum : ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ k + 1 ≤ 2 * j),
          (9 / 10 : ℝ) ^ (k + 1 - j) ≤ 10 := by
        refine (hsub1.trans hsub2).trans ?_
        rw [geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
        have hpow_nn : 0 ≤ (9 / 10 : ℝ) ^ (k + 1) := pow_nonneg (by norm_num) _
        linarith [show ((9 / 10 : ℝ) ^ (k + 1) - 1) / (9 / 10 - 1) =
          10 * (1 - (9 / 10 : ℝ) ^ (k + 1)) by ring]
      exact (mul_le_mul_of_nonneg_left hsub_sum (by positivity)).trans_eq (by ring)
  have hpart2 : ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ k + 1 ≤ 2 * j),
      (1 / Real.sqrt (j : ℝ)) * (9 / 10 : ℝ) ^ (k + 1 - j) ≤ 72 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum (g := fun j : ℕ ↦ (18 / ((k + 1 : ℕ) : ℝ)) *
        (2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)))) fun j hj ↦ ?_).trans ?_
    · obtain ⟨hj_mem, hj_lt⟩ := Finset.mem_filter.mp hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
      have hpow_le : (9 / 10 : ℝ) ^ (k + 1 - j) ≤ 18 / ((k + 1 : ℕ) : ℝ) := by
        refine (hber (k + 1 - j)).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_ge : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 - j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k + 1 ≤ 2 * (k + 1 - j + 1) by omega)
        nlinarith
      have hinv_sq : 1 / Real.sqrt (j : ℝ) ≤
          2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) := by
        have hsj : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj1)
        have hsub1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub hj1, Nat.cast_one]
        have hdiff_sq : (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ)) *
            (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ)) = 1 := by
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j),
            Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (j - 1))]
        rw [div_le_iff₀ hsj]
        nlinarith [Real.sqrt_nonneg ((j - 1 : ℕ) : ℝ),
          Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega : j - 1 ≤ j))]
      rw [mul_comm]
      exact mul_le_mul hpow_le hinv_sq (by positivity) (by positivity)
    · rw [← Finset.mul_sum]
      have htel_sq : ∑ j ∈ (Finset.Icc 1 k).filter (fun j ↦ ¬ k + 1 ≤ 2 * j),
          (2 * (Real.sqrt (j : ℝ) - Real.sqrt ((j - 1 : ℕ) : ℝ))) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
          mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.sqrt_le_sqrt
            (Nat.cast_le.mpr (by omega))))).trans ?_
        rw [← Finset.mul_sum, show Finset.Icc 1 k = Finset.Ico 1 (1 + k) by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega, Finset.sum_Ico_eq_sum_range]
        have h1 := Finset.sum_range_sub (fun r : ℕ ↦ Real.sqrt (r : ℝ)) k
        have hshift : ∑ r ∈ Finset.range k,
            (Real.sqrt ((1 + r : ℕ) : ℝ) - Real.sqrt ((1 + r - 1 : ℕ) : ℝ)) =
            Real.sqrt (k : ℝ) - Real.sqrt ((0 : ℕ) : ℝ) := by
          convert h1 using 2 with r
          simp [Nat.add_comm 1 r]
        rw [show 1 + k - 1 = k by omega, hshift, Nat.cast_zero, Real.sqrt_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))) (by norm_num)
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      have hne : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hdiv_eq : (18 / ((k + 1 : ℕ) : ℝ)) * (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) =
          36 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) hne]
        calc 18 * (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) * Real.sqrt ((k + 1 : ℕ) : ℝ) =
              36 * (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by ring
          _ = 36 * ((k + 1 : ℕ) : ℝ) := by rw [hsq]
      refine (mul_le_mul_of_nonneg_left htel_sq (by positivity)).trans (hdiv_eq.trans_le ?_)
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  linarith [add_div (20 : ℝ) 72 (Real.sqrt ((k + 1 : ℕ) : ℝ))]

private noncomputable def quarterSqrtLR (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (quarterPostDensity 0 b / quarterPreDensity 0 b))

private lemma quarter_sqrt_lr_lintegral :
    ∫⁻ b : Bool, quarterSqrtLR b ∂densityMeasure Measure.count (quarterPreDensity 0) ≤
      ENNReal.ofReal (9 / 10) := by
  dsimp only [quarterSqrtLR]
  rw [lintegral_densityMeasure (measurable_of_countable _), lintegral_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte,
    Measure.count_singleton, mul_one, quarterPreDensity_apply, quarterPostDensity_apply]
  rw [show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num, show (1 / 4 : ℝ) / (3 / 4) = 1 / 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs3 : Real.sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs13 : Real.sqrt (1 / 3) ≤ 3 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

private lemma quarter_prod_sqrt_lr_lintegral {j k : ℕ} (hj1 : 1 ≤ j) :
    ∫⁻ ω, ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i) ∂preChangeLaw Measure.count quarterPreDensity ≤
      ENNReal.ofReal ((9 / 10 : ℝ) ^ (k + 1 - j)) := by
  obtain ⟨hind, hlaw⟩ :=
    isIPIDWithLaw_preChangeLaw fun i ↦ (quarterPreDensity_isPosDensity i).isDensity
  have hphi_m : Measurable quarterSqrtLR := measurable_of_countable _
  let toPNat : ℕ → ℕ+ := fun i ↦ ⟨max 1 i, by positivity⟩
  let sP : Finset ℕ+ := (Finset.Icc j k).image toPNat
  have hinj : Set.InjOn toPNat (Finset.Icc j k) := by
    intro a ha b hb hab
    have ha1 : (toPNat a : ℕ) = a := Nat.max_eq_right (hj1.trans (Finset.mem_Icc.mp ha).1)
    have hb1 : (toPNat b : ℕ) = b := Nat.max_eq_right (hj1.trans (Finset.mem_Icc.mp hb).1)
    rw [← ha1, ← hb1]
    exact congrArg PNat.val hab
  have hprod_eq (ω : ℕ → Bool) :
      ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i) = ∏ p ∈ sP, quarterSqrtLR (ω (p : ℕ)) := by
    dsimp only [sP]
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    dsimp only [toPNat, PNat.val]
    rw [Nat.max_eq_right (hj1.trans (Finset.mem_Icc.mp hi).1)]
  simp_rw [hprod_eq]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun sP
    (fun (p : ℕ+) (ω : ℕ → Bool) ↦ quarterSqrtLR (ω (p : ℕ)))
    (Kernel.iIndepFun.comp hind (fun _ ↦ quarterSqrtLR) (fun _ ↦ hphi_m))
    (fun p ↦ hphi_m.comp (measurable_pi_apply (p : ℕ)))]
  have hcard : sP.card = k + 1 - j := by
    dsimp only [sP]
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  refine (Finset.prod_le_prod
    (g := fun _ : ℕ+ ↦ ENNReal.ofReal (9 / 10 : ℝ)) fun p _ ↦ ?_).trans_eq ?_
  · have hmap_p : Measure.map (fun ω : ℕ → Bool ↦ ω (p : ℕ))
        (preChangeLaw Measure.count quarterPreDensity) =
        densityMeasure Measure.count (quarterPreDensity (slotIdx 1 (p : ℕ))) :=
      (hlaw p.1 p.2).2.map_eq
    rw [← lintegral_map hphi_m (measurable_pi_apply (p : ℕ)), hmap_p]
    exact quarter_sqrt_lr_lintegral
  · rw [Finset.prod_const, hcard, ENNReal.ofReal_pow (by norm_num)]

private noncomputable def quarterPrefixStat (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, heavyZeroRatePrior j *
    ∏ i ∈ Finset.Icc j k, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i))

private lemma quarterPrefixStat_measurable (k : ℕ) :
    Measurable[obsFiltration Bool k] (quarterPrefixStat k) := by
  let _ : MeasurableSpace (ℕ → Bool) := obsFiltration Bool k
  refine Finset.measurable_sum _ fun j hj ↦ measurable_const.mul
    (Finset.measurable_prod (Finset.Icc j k) fun i hi ↦ ?_)
  have hev := measurable_eval_obsFiltration (𝒳 := Bool)
    ((Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2
  exact (Measurable.comp (measurable_of_countable (quarterPostDensity 0)) hev).div
    (Measurable.comp (measurable_of_countable (quarterPreDensity 0)) hev)

private lemma quarter_sqrt_prefixStat_lintegral (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.sqrt (quarterPrefixStat k ω))
      ∂preChangeLaw Measure.count quarterPreDensity ≤
      ENNReal.ofReal (92 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  have hphi_m : Measurable quarterSqrtLR := measurable_of_countable _
  have hprod_m (j : ℕ) :
      Measurable (fun ω : ℕ → Bool ↦ ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i)) :=
    Finset.measurable_prod (Finset.Icc j k) fun i _ ↦ hphi_m.comp (measurable_pi_apply i)
  have hpt (ω : ℕ → Bool) : ENNReal.ofReal (Real.sqrt (quarterPrefixStat k ω)) ≤
      ∑ j ∈ Finset.Icc 1 k, ENNReal.ofReal (Real.sqrt (heavyZeroRatePrior j)) *
        ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i) := by
    have hsum_le : Real.sqrt (quarterPrefixStat k ω) ≤
        ∑ j ∈ Finset.Icc 1 k, Real.sqrt (heavyZeroRatePrior j *
          ∏ i ∈ Finset.Icc j k, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i))) := by
      dsimp only [quarterPrefixStat]
      induction Finset.Icc 1 k using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Real.sqrt_add_le_add_sqrt _ _).trans (add_le_add le_rfl ih)
    refine (ENNReal.ofReal_le_ofReal hsum_le).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Real.sqrt_mul (heavyZeroRatePrior_isChangePrior.nonneg (Finset.mem_Icc.mp hj).1),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    dsimp only [quarterSqrtLR]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    induction Finset.Icc j k using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_nn : 0 ≤ quarterPostDensity 0 (ω a) / quarterPreDensity 0 (ω a) := by
        cases ω a <;> norm_num [quarterPostDensity_apply, quarterPreDensity_apply]
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul ha_nn]
      exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
  have hlin_all : ∀ s : Finset ℕ,
      (∫⁻ ω, ∑ j ∈ s, ENNReal.ofReal (Real.sqrt (heavyZeroRatePrior j)) *
        ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i) ∂preChangeLaw Measure.count quarterPreDensity) =
      ∑ j ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.sqrt (heavyZeroRatePrior j)) *
        ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i)
        ∂preChangeLaw Measure.count quarterPreDensity := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left ((hprod_m a).const_mul _), ih]
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt (heavyZeroRatePrior j)) *
        ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i) ∂preChangeLaw Measure.count quarterPreDensity ≤
      ENNReal.ofReal ((1 / Real.sqrt (j : ℝ)) * (9 / 10 : ℝ) ^ (k + 1 - j)) := by
    rw [lintegral_const_mul _ (hprod_m j), ENNReal.ofReal_mul (by positivity)]
    have hpi_j : Real.sqrt (heavyZeroRatePrior j) ≤ 1 / Real.sqrt (j : ℝ) := by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = r + 1 := ⟨j - 1, by omega⟩
      have hle := heavyZeroRatePrior_succ_le r
      rw [← show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; ring] at hle
      exact (Real.sqrt_le_sqrt hle).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpi_j)
      (quarter_prod_sqrt_lr_lintegral (Finset.mem_Icc.mp hj).1)
  refine ((lintegral_mono hpt).trans_eq (hlin_all (Finset.Icc 1 k))).trans ?_
  calc ∑ j ∈ Finset.Icc 1 k, ∫⁻ ω, ENNReal.ofReal (Real.sqrt (heavyZeroRatePrior j)) *
        ∏ i ∈ Finset.Icc j k, quarterSqrtLR (ω i) ∂preChangeLaw Measure.count quarterPreDensity
      ≤ ∑ j ∈ Finset.Icc 1 k,
          ENNReal.ofReal ((1 / Real.sqrt (j : ℝ)) * (9 / 10 : ℝ) ^ (k + 1 - j)) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 k,
          (1 / Real.sqrt (j : ℝ)) * (9 / 10 : ℝ) ^ (k + 1 - j)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal (92 / Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_le_ofReal (sum_inv_sqrt_mul_nine_tenths_le k)

private noncomputable def quarterLowerIndex (α : ℝ) : ℕ :=
  ⌊Real.exp (Real.log 2 / (16 * α ^ 2))⌋₊ - 2
private noncomputable def quarterUpperIndex (α : ℝ) : ℕ := ⌈Real.exp (Real.log 2 / (8 * α ^ 2))⌉₊
private noncomputable def quarterDelayHorizon (α : ℝ) : ℕ := ⌊Real.log 2 / (96 * α ^ 2)⌋₊

private lemma quarter_window_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 100) :
    quarterLowerIndex α < quarterUpperIndex α ∧
      α ≤ ∑ k ∈ Finset.Ico (quarterLowerIndex α) (quarterUpperIndex α), heavyZeroRatePrior (k + 1) ∧
      (∀ k ∈ Finset.Ico (quarterLowerIndex α) (quarterUpperIndex α),
        2 * α ≤ priorTail heavyZeroRatePrior k) ∧
      (∀ k ∈ Finset.Ico (quarterLowerIndex α) (quarterUpperIndex α), ∀ m ≤ quarterDelayHorizon α,
          α ≤ priorTail heavyZeroRatePrior (k + 1 + m) ∧
          2 * Real.exp (3 * (m : ℝ) + 19) < ((k + 1 : ℕ) : ℝ)) ∧
      1 / (384 * α ^ 2) ≤ (quarterDelayHorizon α : ℝ) := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_two_lt_d9]
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα0
  have hα2_lt : α ^ 2 < 1 / 10000 := by
    nlinarith
  set M := quarterLowerIndex α
  set K := quarterUpperIndex α
  set E1 := Real.exp (Real.log 2 / (16 * α ^ 2))
  set E2 := Real.exp (Real.log 2 / (8 * α ^ 2))
  have hE1_gt : 100 < E1 :=
    ((by norm_num : (100 : ℝ) < (2.7 : ℝ) ^ 5).trans_le (pow27_le_exp_nat 5)).trans_le
      (Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity)).mpr (by push_cast; nlinarith)))
  have hfl_ge2 : 2 ≤ ⌊E1⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hM_ge : E1 - 3 ≤ (M : ℝ) := by
    dsimp only [M, quarterLowerIndex]
    rw [Nat.cast_sub hfl_ge2]
    push_cast
    linarith [Nat.sub_one_lt_floor E1]
  have hM_le : (M : ℝ) + 2 ≤ E1 := by
    dsimp only [M, quarterLowerIndex]
    rw [Nat.cast_sub hfl_ge2]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ E1)]
  have hK_ge : E2 ≤ (K : ℝ) := Nat.le_ceil E2
  have hK_lt : (K : ℝ) < E2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hE2_gt : 100 < E2 := hE1_gt.trans_le
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)))
  have hMK : M < K := by
    have hdiff : E1 * (Real.exp (Real.log 2 / (16 * α ^ 2)) - 1) = E2 - E1 := by
      dsimp only [E1, E2]
      rw [mul_sub, ← Real.exp_add, mul_one]
      congr 2
      ring
    have : 1 ≤ E1 * (Real.exp (Real.log 2 / (16 * α ^ 2)) - 1) := by
      nlinarith
    exact Nat.cast_lt.mp (by linarith : (M : ℝ) < (K : ℝ))
  have hψM : 4 * α ≤ heavyZeroRateTail M := by
    rw [heavyZeroRateTail_apply]
    have hlogM : Real.log ((M : ℝ) + 2) ≤ Real.log 2 / (16 * α ^ 2) :=
      (Real.log_le_log (by positivity) hM_le).trans_eq (Real.log_exp _)
    have hdiv_ge : (4 * α) ^ 2 ≤ Real.log 2 / Real.log ((M : ℝ) + 2) := by
      rw [le_div_iff₀ (Real.log_pos (by linarith))]
      have hmul := mul_le_mul_of_nonneg_left hlogM (show 0 ≤ (4 * α) ^ 2 by positivity)
      have hcancel : (4 * α) ^ 2 * (Real.log 2 / (16 * α ^ 2)) = Real.log 2 := by
        field_simp [hα0.ne']; ring
      linarith
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hdiv_ge)
  have hψK_le : heavyZeroRateTail K ≤ 3 * α := by
    rw [heavyZeroRateTail_apply]
    have hlogK : Real.log 2 / (8 * α ^ 2) ≤ Real.log ((K : ℝ) + 2) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) (by linarith))
    have hdiv_le : Real.log 2 / Real.log ((K : ℝ) + 2) ≤ (3 * α) ^ 2 := by
      rw [div_le_iff₀ (Real.log_pos (by linarith))]
      have hmul := mul_le_mul_of_nonneg_left hlogK (show 0 ≤ (3 * α) ^ 2 by positivity)
      have hcancel : (3 * α) ^ 2 * (Real.log 2 / (8 * α ^ 2)) = (9 / 8 : ℝ) * Real.log 2 := by
        field_simp [hα0.ne']; ring
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by positivity))
  have hψK_ge : 2 * α ≤ heavyZeroRateTail K := by
    rw [heavyZeroRateTail_apply]
    have hlogK : Real.log ((K : ℝ) + 2) ≤ Real.log 2 / (4 * α ^ 2) :=
      (Real.log_le_log (by positivity) (show (K : ℝ) + 2 ≤ E2 ^ 2 by nlinarith)).trans_eq
        (by rw [Real.log_pow, Real.log_exp]; push_cast; ring)
    have hdiv_ge : (2 * α) ^ 2 ≤ Real.log 2 / Real.log ((K : ℝ) + 2) := by
      rw [le_div_iff₀ (Real.log_pos (by linarith))]
      have hmul := mul_le_mul_of_nonneg_left hlogK (show 0 ≤ (2 * α) ^ 2 by positivity)
      have hcancel : (2 * α) ^ 2 * (Real.log 2 / (4 * α ^ 2)) = Real.log 2 := by
        field_simp [hα0.ne']; ring
      linarith
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hdiv_ge)
  have hsum_tel : ∑ k ∈ Finset.Ico M K, heavyZeroRatePrior (k + 1) =
      heavyZeroRateTail M - heavyZeroRateTail K := by
    rw [show Finset.Ico M K = Finset.Ico M (M + (K - M)) by congr 1; omega,
      Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub' (fun r ↦ heavyZeroRateTail (M + r)) (K - M)
    have hKM : M + (K - M) = K := by
      omega
    rw [Nat.add_zero] at h1
    rw [hKM] at h1 ⊢
    exact (Finset.sum_congr rfl fun r _ ↦ by rw [heavyZeroRatePrior_succ, Nat.add_assoc]).trans h1
  have htail_k : ∀ k ∈ Finset.Ico M K, 2 * α ≤ priorTail heavyZeroRatePrior k := fun k hk ↦ by
    rw [priorTail_heavyZeroRatePrior]
    exact hψK_ge.trans (heavyZeroRateTail_antitone (Finset.mem_Ico.mp hk).2.le)
  have hm_horizon : 1 / (384 * α ^ 2) ≤ (quarterDelayHorizon α : ℝ) := by
    dsimp only [quarterDelayHorizon]
    have hfl := Nat.sub_one_lt_floor (Real.log 2 / (96 * α ^ 2))
    have h1 : 1 / (192 * α ^ 2) ≤ Real.log 2 / (96 * α ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hge1 : 1 ≤ 1 / (384 * α ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [show 1 / (192 * α ^ 2) - 1 / (384 * α ^ 2) = 1 / (384 * α ^ 2) by ring]
  refine ⟨hMK, by linarith, htail_k, fun k hk m hm ↦ ?_, hm_horizon⟩
  have hm_le : (m : ℝ) ≤ Real.log 2 / (96 * α ^ 2) :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
  have hexp_lt : 2 * Real.exp (3 * (m : ℝ) + 19) < ((k + 1 : ℕ) : ℝ) := by
    have hexp_bound : 4 * Real.exp (3 * (m : ℝ) + 19) < E1 := by
      have h32 : 150 < Real.log 2 / (32 * α ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 :=
          (by norm_num : (4 : ℝ) ≤ (2.7 : ℝ) ^ 2).trans (by simpa using pow27_le_exp_nat 2)
        linarith [Real.log_exp 2, Real.log_le_log (by norm_num) h4e]
      have harg : 3 * (m : ℝ) + 19 + Real.log 4 < Real.log 2 / (16 * α ^ 2) := by
        linarith [show 3 * (Real.log 2 / (96 * α ^ 2)) = Real.log 2 / (32 * α ^ 2) by ring,
          show Real.log 2 / (16 * α ^ 2) =
            Real.log 2 / (32 * α ^ 2) + Real.log 2 / (32 * α ^ 2) by ring]
      rw [show (4 : ℝ) = Real.exp (Real.log 4) from (Real.exp_log (by norm_num)).symm,
        ← Real.exp_add, add_comm (Real.log 4)]
      exact Real.exp_lt_exp.mpr harg
    have hMk : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
    push_cast
    linarith
  have htail_km : α ≤ priorTail heavyZeroRatePrior (k + 1 + m) := by
    rw [priorTail_heavyZeroRatePrior, heavyZeroRateTail_apply]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmk_le : m ≤ k + 1 := Nat.cast_le.mp
      ((by linarith [Real.add_one_le_exp (3 * (m : ℝ) + 19)] :
        (m : ℝ) ≤ Real.exp (3 * (m : ℝ) + 19)).trans (by linarith))
    have hlog_le : Real.log (((k + 1 + m : ℕ) : ℝ) + 2) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      rw [show 2 * Real.log ((k : ℝ) + 2) = Real.log (((k : ℝ) + 2) ^ 2) by
        rw [Real.log_pow]
        push_cast
        ring]
      have hm_cast : (m : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast hmk_le
      exact Real.log_le_log (by push_cast; linarith) (by push_cast; nlinarith)
    have hk_ψ : 2 * α ≤ Real.sqrt (Real.log 2 / Real.log ((k : ℝ) + 2)) := by
      simpa only [priorTail_heavyZeroRatePrior, heavyZeroRateTail_apply] using htail_k k hk
    have hk_sq : (2 * α) ^ 2 ≤ Real.log 2 / Real.log ((k : ℝ) + 2) :=
      (pow_le_pow_left₀ (by positivity) hk_ψ 2).trans_eq
        (Real.sq_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))))
    have hdiv_ge : α ^ 2 ≤ Real.log 2 / Real.log (((k + 1 + m : ℕ) : ℝ) + 2) :=
      (show α ^ 2 ≤ (1 / 2 : ℝ) * ((2 * α) ^ 2) by nlinarith).trans
        ((mul_le_mul_of_nonneg_left hk_sq (by norm_num)).trans
          ((show (1 / 2 : ℝ) * (Real.log 2 / Real.log ((k : ℝ) + 2)) =
          Real.log 2 / (2 * Real.log ((k : ℝ) + 2)) by ring).trans_le
          (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num))
            (Real.log_pos (by push_cast; linarith)) hlog_le)))
    exact (Real.sqrt_sq hα0.le).symm.trans_le (Real.sqrt_le_sqrt hdiv_ge)
  exact ⟨htail_km, hexp_lt⟩

private lemma quarter_avgDetectionDelay_eventually_gt : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
      ENNReal.ofReal ((1 + 1) * (|Real.log α| /
        ((periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal + 0))) <
      avgDetectionDelay Measure.count quarterPreDensity quarterPostDensity heavyZeroRatePrior
        (singleThresholdShiryaevStoppingTime quarterPreDensity quarterPostDensity
          heavyZeroRatePrior α) := by
  have hf := quarterPreDensity_isPosDensity
  have hg := quarterPostDensity_isPosDensity
  have hfd := fun i ↦ (hf i).isDensity
  have hgd := fun i ↦ (hg i).isDensity
  have hπ := heavyZeroRatePrior_isChangePrior
  have hA1 := heavyZeroRatePrior_hasPriorTailRate_zero
  let Pinf := preChangeLaw Measure.count quarterPreDensity
  let _ := isProbabilityMeasure_preChangeLaw hfd
  filter_upwards [eventually_Ioo_nhdsGT (by positivity : (0 : ℝ) < 1 / 10 ^ 16)] with α hα
  have hα0 : 0 < α := hα.1
  have hα16 : α < 1 / 10 ^ 16 := hα.2
  have hα100 : α < 1 / 100 := by
    linarith [show (1 : ℝ) / 10 ^ 16 < 1 / 100 by norm_num]
  have hα1 : α < 1 := by
    linarith
  set τ := singleThresholdShiryaevStoppingTime quarterPreDensity quarterPostDensity
    heavyZeroRatePrior α
  have hτ_mem := singleThresholdShiryaevStoppingTime_mem_falseAlarmClass hf hg hπ hA1.2.1 ⟨hα0, hα1⟩
  obtain ⟨_, hsum_M, htail_k, hm_prop, hm_horizon⟩ := quarter_window_bounds hα0 hα100
  set M := quarterLowerIndex α
  set K := quarterUpperIndex α
  set m₀ := quarterDelayHorizon α
  have hk_term (k : ℕ) (hk : k ∈ Finset.Ico M K) :
      ENNReal.ofReal (heavyZeroRatePrior (k + 1) * ((1 / 4 : ℝ) * (m₀ : ℝ))) ≤
      ENNReal.ofReal (heavyZeroRatePrior (k + 1)) * ∫⁻ ω, (τ ω - ((k + 1 : ℕ) : ℕ∞)).toENNReal
          ∂changePointLaw Measure.count quarterPreDensity quarterPostDensity (k + 1) := by
    let Pk := changePointLaw Measure.count quarterPreDensity quarterPostDensity (k + 1)
    let _ := isProbabilityMeasure_changePointLaw hfd hgd (k + 1)
    rw [ENNReal.ofReal_mul (hπ.nonneg (by omega))]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    set B : ℝ := 135424 / ((k + 1 : ℕ) : ℝ)
    set E_early : Set (ℕ → Bool) := {ω | τ ω < ((k + 1 : ℕ) : ℕ∞)}
    set E_large : Set (ℕ → Bool) := {ω | B ≤ quarterPrefixStat k ω}
    have hE_early_obs := measurableSet_lt_natCast_succ hτ_mem.1 k
    have hE_large_obs : MeasurableSet[obsFiltration Bool k] E_large := by
      let _ : MeasurableSpace (ℕ → Bool) := obsFiltration Bool k
      exact measurableSet_le measurable_const (quarterPrefixStat_measurable k)
    have hPk_early : Pk E_early ≤ ENNReal.ofReal (1 / 2) := by
      rw [changePointLaw_apply_of_obsFiltration hfd hgd (Nat.lt_succ_self k) hE_early_obs]
      refine (preChangeLaw_lt_le_div_priorTail hπ (hA1.2.1 k) hτ_mem.2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ (hA1.2.1 k)]
      linarith [htail_k k hk]
    have hPk_large : Pk E_large ≤ ENNReal.ofReal (1 / 4) := by
      rw [changePointLaw_apply_of_obsFiltration hfd hgd (Nat.lt_succ_self k) hE_large_obs]
      have hsub : E_large ⊆ {ω | ENNReal.ofReal (368 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          ENNReal.ofReal (Real.sqrt (quarterPrefixStat k ω))} := fun ω hω ↦ by
        change B ≤ quarterPrefixStat k ω at hω
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (368 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 = B := by
          dsimp only [B]
          rw [div_pow, Real.sq_sqrt (by positivity)]
          norm_num
        exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      have hU_m : Measurable (quarterPrefixStat k) :=
        (quarterPrefixStat_measurable k).mono ((obsFiltration Bool).le k) le_rfl
      have hmk := mul_meas_ge_le_lintegral₀ (μ := Pinf)
        (ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hU_m)).aemeasurable
        (ENNReal.ofReal (368 / Real.sqrt ((k + 1 : ℕ) : ℝ)))
      have hdiv : Pinf {ω | ENNReal.ofReal (368 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          ENNReal.ofReal (Real.sqrt (quarterPrefixStat k ω))} ≤
          ENNReal.ofReal (92 / Real.sqrt ((k + 1 : ℕ) : ℝ)) /
            ENNReal.ofReal (368 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := (ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by simpa only [Function.comp_apply, mul_comm] using
            hmk.trans (quarter_sqrt_prefixStat_lintegral k))
      refine (measure_mono hsub).trans (hdiv.trans ?_)
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hne_s : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne_s]; norm_num
    set Good : Set (ℕ → Bool) := (E_early ∪ E_large)ᶜ
    have hGood_m : MeasurableSet Good :=
      (((obsFiltration Bool).le k) _ (hE_early_obs.union hE_large_obs)).compl
    have hGood_prob : ENNReal.ofReal (1 / 4) ≤ Pk Good := by
      have hunion : Pk (E_early ∪ E_large) ≤ ENNReal.ofReal (3 / 4) :=
        (measure_union_le _ _).trans ((add_le_add hPk_early hPk_large).trans_eq
          (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
      rw [prob_compl_eq_one_sub (((obsFiltration Bool).le k) _ (hE_early_obs.union hE_large_obs)),
        show ENNReal.ofReal (1 / 4) = (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 4) by
          rw [one_sub_ennreal_ofReal (by norm_num)]
          norm_num]
      exact tsub_le_tsub_left hunion 1
    have hGood_gt (ω : ℕ → Bool) (hω : ω ∈ Good) : ((k + 1 + m₀ : ℕ) : ℕ∞) < τ ω := by
      have hnot_early : ((k + 1 : ℕ) : ℕ∞) ≤ τ ω := not_lt.mp fun h ↦ hω (Or.inl h)
      have hU_lt : quarterPrefixStat k ω < B := not_le.mp fun h ↦ hω (Or.inr h)
      by_contra hle
      push Not at hle
      obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, τ ω = (n : ℕ∞) := by
        cases h : τ ω with
        | top =>
          rw [h] at hle
          exact absurd hle (not_le_of_gt (ENat.natCast_lt_top _))
        | coe n => exact ⟨n, rfl⟩
      rw [hn_eq] at hnot_early hle
      have hn_ge : k + 1 ≤ n := Nat.cast_le.mp hnot_early
      have hn_le : n ≤ k + 1 + m₀ := Nat.cast_le.mp hle
      set m := n - (k + 1)
      have hn_split : n = k + 1 + m := by
        omega
      have hn_sInf := hn_eq
      dsimp only [τ] at hn_sInf
      rw [singleThresholdShiryaevStoppingTime_def] at hn_sInf
      have hbel : 1 - α ≤ generalShiryaevBelief quarterPreDensity quarterPostDensity
          heavyZeroRatePrior n ω := (sInf_natCast_image_eq_coe_imp hn_sInf).2
      have hstat_ge : (1 - α) / α ≤ mpsStat quarterPreDensity quarterPostDensity heavyZeroRatePrior
          {Finset.univ} (fun _ ↦ 1) n ω := by
        rw [generalShiryaevBelief_def] at hbel
        have hR_nn : 0 ≤ mpsStat quarterPreDensity quarterPostDensity heavyZeroRatePrior
            {Finset.univ} (fun _ ↦ 1) n ω :=
          mul_nonneg (one_div_nonneg.mpr (hA1.2.1 n).le) (Finset.sum_nonneg fun j hj ↦
            mul_nonneg (hπ.nonneg (Finset.mem_Icc.mp hj).1) (by
              simp only [Finset.sum_singleton, one_mul, multislotDensity_univ]
              refine Finset.prod_nonneg fun i _ ↦ ?_
              cases ω i <;> simp only [quarterPostDensity_apply, quarterPreDensity_apply,
                Bool.false_eq_true, ↓reduceIte] <;> norm_num))
        rw [le_div_iff₀ (by linarith)] at hbel
        rw [div_le_iff₀ hα0]
        nlinarith
      obtain ⟨htail_n, hexp_k⟩ := hm_prop k hk m (by omega)
      rw [← hn_split] at htail_n
      have hlr_le3 (i : ℕ) : quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i) ≤ 3 := by
        cases ω i <;> simp only [quarterPostDensity_apply, quarterPreDensity_apply,
          Bool.false_eq_true, ↓reduceIte] <;> norm_num
      have hlr_pos (i : ℕ) : 0 < quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i) := by
        cases ω i <;> simp only [quarterPostDensity_apply, quarterPreDensity_apply,
          Bool.false_eq_true, ↓reduceIte] <;> norm_num
      have hpost_prod : ∏ i ∈ Finset.Icc (k + 1) n,
          (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) ≤ (3 : ℝ) ^ (m + 1) :=
        (Finset.prod_le_prod₀ (fun i _ ↦ (hlr_pos i).le) (fun i _ ↦ hlr_le3 i)).trans_eq
          (by rw [Finset.prod_const, Nat.card_Icc]; congr 1; omega)
      have hunion_Icc : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hsum_split : ∑ j ∈ Finset.Icc 1 n, heavyZeroRatePrior j *
          ∏ i ∈ Finset.Icc j n, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) =
          (∑ j ∈ Finset.Icc 1 k, heavyZeroRatePrior j *
            ∏ i ∈ Finset.Icc j n, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i))) +
          (∑ j ∈ Finset.Icc (k + 1) n, heavyZeroRatePrior j *
            ∏ i ∈ Finset.Icc j n, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i))) := by
        rw [hunion_Icc, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have := (Finset.mem_Icc.mp h1).2
          have := (Finset.mem_Icc.mp h2).1
          omega)]
      have hpartA : ∑ j ∈ Finset.Icc 1 k, heavyZeroRatePrior j *
          ∏ i ∈ Finset.Icc j n, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) ≤
          B * (3 : ℝ) ^ (m + 1) := by
        have hsum_eq : ∑ j ∈ Finset.Icc 1 k, heavyZeroRatePrior j *
            ∏ i ∈ Finset.Icc j n, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) =
            quarterPrefixStat k ω * ∏ i ∈ Finset.Icc (k + 1) n,
              (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) := by
          dsimp only [quarterPrefixStat]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk := (Finset.mem_Icc.mp hj).2
          have hu : Finset.Icc j n = Finset.Icc j k ∪ Finset.Icc (k + 1) n := by
            ext i
            simp only [Finset.mem_Icc, Finset.mem_union]; omega
          rw [hu, Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
            have := (Finset.mem_Icc.mp h1).2
            have := (Finset.mem_Icc.mp h2).1
            omega), mul_assoc]
        rw [hsum_eq]
        exact mul_le_mul hU_lt.le hpost_prod
          (Finset.prod_nonneg fun i _ ↦ (hlr_pos i).le) (by positivity)
      have hpartB : ∑ j ∈ Finset.Icc (k + 1) n, heavyZeroRatePrior j *
          ∏ i ∈ Finset.Icc j n, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) ≤
          ((m + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) * (3 : ℝ) ^ (m + 1) := by
        refine (Finset.sum_le_sum (s := Finset.Icc (k + 1) n)
          (g := fun _ : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) * (3 : ℝ) ^ (m + 1)) fun j hj ↦ ?_).trans ?_
        · obtain ⟨hjk, hjn⟩ := Finset.mem_Icc.mp hj
          obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = r + 1 := ⟨j - 1, by omega⟩
          have hpi_j : heavyZeroRatePrior (r + 1) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
            (heavyZeroRatePrior_succ_le r).trans (div_le_div_of_nonneg_left zero_le_one
              (by positivity) (by exact_mod_cast (show k + 1 ≤ r + 1 by omega)))
          have hpr_j : ∏ i ∈ Finset.Icc (r + 1) n,
              (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) ≤ (3 : ℝ) ^ (m + 1) :=
            ((Finset.prod_le_prod₀ (fun i _ ↦ (hlr_pos i).le) (fun i _ ↦ hlr_le3 i)).trans_eq
              (by rw [Finset.prod_const, Nat.card_Icc])).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          exact mul_le_mul hpi_j hpr_j (Finset.prod_nonneg fun i _ ↦ (hlr_pos i).le) (by positivity)
        · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show n + 1 - (k + 1) = m + 1 by omega, mul_assoc]
      have hnum_lt : ∑ j ∈ Finset.Icc 1 n, heavyZeroRatePrior j *
          ∏ i ∈ Finset.Icc j n, (quarterPostDensity 0 (ω i) / quarterPreDensity 0 (ω i)) <
          1 / 2 := by
        have h3_exp : (3 : ℝ) ^ (m + 1) ≤ Real.exp (2 * ((m : ℝ) + 1)) :=
          (pow_le_pow_left₀ (by norm_num) ((by norm_num : (3 : ℝ) ≤ (2.7 : ℝ) ^ 2).trans
            (by simpa using pow27_le_exp_nat 2)) (m + 1)).trans_eq
            (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
        have hconst_exp : 135424 + ((m + 1 : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) + 17) := by
          have hexp17 : (135425 : ℝ) ≤ Real.exp 17 :=
            (by norm_num : (135425 : ℝ) ≤ (2.7 : ℝ) ^ 17).trans (by simpa using pow27_le_exp_nat 17)
          have hm_exp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp (m : ℝ) := by
            push_cast
            linarith [Real.add_one_le_exp (m : ℝ)]
          have h1_exp : (1 : ℝ) ≤ Real.exp (m : ℝ) := Real.one_le_exp (Nat.cast_nonneg m)
          have h17m : Real.exp 17 * Real.exp (m : ℝ) = Real.exp ((m : ℝ) + 17) := by
            rw [← Real.exp_add]; ring_nf
          nlinarith [Real.exp_pos (17 : ℝ), Real.exp_pos (m : ℝ)]
        have htot : (B + ((m + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) * (3 : ℝ) ^ (m + 1) ≤
            Real.exp (3 * (m : ℝ) + 19) / ((k + 1 : ℕ) : ℝ) := by
          rw [show (B + ((m + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) * (3 : ℝ) ^ (m + 1) =
              ((135424 + ((m + 1 : ℕ) : ℝ)) * (3 : ℝ) ^ (m + 1)) / ((k + 1 : ℕ) : ℝ) by
            dsimp only [B]
            ring]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact (mul_le_mul hconst_exp h3_exp (pow_nonneg (by norm_num) _)
            (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
        have hdiv_half : Real.exp (3 * (m : ℝ) + 19) / ((k + 1 : ℕ) : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hstat_le : mpsStat quarterPreDensity quarterPostDensity heavyZeroRatePrior
          {Finset.univ} (fun _ ↦ 1) n ω ≤ 1 / (2 * α) := by
        rw [mpsStat_def]
        simp only [Finset.sum_singleton, one_mul, multislotDensity_univ]
        refine (mul_le_mul (one_div_le_one_div_of_le hα0 htail_n) hnum_lt.le
          (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hπ.nonneg (Finset.mem_Icc.mp hj).1)
            (Finset.prod_nonneg fun i _ ↦ (hlr_pos i).le)) (by positivity)).trans_eq (by ring)
      have : 1 / (2 * α) < (1 - α) / α := by rw [div_lt_div_iff₀ (by positivity) hα0]; nlinarith
      linarith
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    exact (mul_le_mul_of_nonneg_right hGood_prob zero_le).trans
      (lintegral_enat_sub_ge_of_event hGood_m hGood_gt)
  have hdelay_ge : ENNReal.ofReal (1 / (1536 * α)) ≤
      avgDetectionDelay Measure.count quarterPreDensity
        quarterPostDensity heavyZeroRatePrior τ := by
    rw [avgDetectionDelay_eq_tsum]
    have hsum_enn : ENNReal.ofReal (∑ k ∈ Finset.Ico M K,
        heavyZeroRatePrior (k + 1) * ((1 / 4 : ℝ) * (m₀ : ℝ))) = ∑ k ∈ Finset.Ico M K,
          ENNReal.ofReal (heavyZeroRatePrior (k + 1) * ((1 / 4 : ℝ) * (m₀ : ℝ))) :=
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hπ.nonneg (Nat.succ_pos k)) (by positivity)
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (hsum_enn.trans_le ((Finset.sum_le_sum hk_term).trans (sum_le_tsum (Finset.Ico M K))))
    exact (show 1 / (1536 * α) = α * ((1 / 4 : ℝ) * (1 / (384 * α ^ 2))) by
      field_simp [hα0.ne']
      ring).trans_le
      ((mul_le_mul hsum_M (mul_le_mul_of_nonneg_left hm_horizon (by norm_num))
        (by positivity) (Finset.sum_nonneg fun k _ ↦ hπ.nonneg (Nat.succ_pos k))).trans_eq
        (Finset.sum_mul _ _ _))
  have hlog_lt : (1 + 1) * (|Real.log α| /
      ((periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal + 0)) <
      1 / (1536 * α) := by
    have habs : |Real.log α| = Real.log (1 / α) := by
      rw [abs_of_neg (Real.log_neg hα0 hα1), one_div, Real.log_inv]
    have hlog_inv : Real.log (1 / α) ≤ 3072 * (1 / α) ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hα0) (1 / 2 : ℝ))
      rw [Real.log_rpow (one_div_pos.mpr hα0)] at h1
      linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / α) (1 / 2 : ℝ)]
    have hsqrt_le : (1 / α) ^ (1 / 2 : ℝ) ≤ 1 / (75497472 * α) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 * (75497472 * α) ^ 2 ≤ (1 : ℝ) ^ 2 * α := by
        nlinarith
      linarith
    have hI_ge := quarter_klDiv_toReal_ge
    have hdiv_le : |Real.log α| /
        ((periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal + 0) ≤
        4 * |Real.log α| := by
      rw [add_zero, div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (Real.log α)]
    have h3072 : 3072 * (1 / (75497472 * α)) = 1 / (24576 * α) := by
      field_simp [hα0.ne']; norm_num
    have hlt1536 : 8 * (1 / (24576 * α)) < 1 / (1536 * α) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlog_lt).trans_le hdelay_ge

/-- Concrete counterexample showing that when `d = 0` (`HasPriorTailRate π 0`) and prior entropy
is infinite (`¬ HasFinitePriorEntropy π`), the single-threshold periodic Shiryaev stopping rule
satisfies the false-alarm constraint on `(0, 1)` yet fails first-order asymptotic optimality. -/
theorem quarterSingleThresholdShiryaev_not_optimal :
    (∀ i, IsPosDensity Measure.count (quarterPreDensity i)) ∧
      (∀ i, IsPosDensity Measure.count (quarterPostDensity i)) ∧
      0 < periodicKLDiv Measure.count quarterPostDensity quarterPreDensity ∧
      periodicKLDiv Measure.count quarterPostDensity quarterPreDensity ≠ ⊤ ∧
      IsChangePrior heavyZeroRatePrior ∧
      (∀ n, priorTail heavyZeroRatePrior n = heavyZeroRateTail n) ∧
      HasPriorTailRate heavyZeroRatePrior 0 ∧ ¬ HasFinitePriorEntropy heavyZeroRatePrior ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, singleThresholdShiryaevStoppingTime quarterPreDensity quarterPostDensity
          heavyZeroRatePrior α ∈
          falseAlarmClass Measure.count quarterPreDensity heavyZeroRatePrior α) ∧
      (∃ ε > 0, ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), ENNReal.ofReal ((1 + ε) * (|Real.log α| /
          ((periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal + 0))) <
        avgDetectionDelay Measure.count quarterPreDensity quarterPostDensity heavyZeroRatePrior
          (singleThresholdShiryaevStoppingTime quarterPreDensity quarterPostDensity
            heavyZeroRatePrior α)) ∧
      ¬ ((fun α : ℝ ↦ (avgDetectionDelay Measure.count quarterPreDensity quarterPostDensity
          heavyZeroRatePrior (singleThresholdShiryaevStoppingTime quarterPreDensity
            quarterPostDensity heavyZeroRatePrior α)).toReal) ~[nhdsWithin 0 (Ioi 0)]
          (fun α : ℝ ↦ |Real.log α| /
            ((periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal + 0))) := by
  have hkl := quarter_klDiv_pos_and_ne_top
  have hI_pos :
      0 < (periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal + 0 := by
    rw [add_zero]
    exact ENNReal.toReal_pos hkl.1.ne' hkl.2
  have hv_pos : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), 0 < |Real.log α| /
        ((periodicKLDiv Measure.count quarterPostDensity quarterPreDensity).toReal + 0) :=
    (eventually_Ioo_nhdsGT zero_lt_one).mono fun α hα ↦
      div_pos (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne) hI_pos
  exact ⟨quarterPreDensity_isPosDensity, quarterPostDensity_isPosDensity, hkl.1, hkl.2,
    heavyZeroRatePrior_isChangePrior, priorTail_heavyZeroRatePrior,
    heavyZeroRatePrior_hasPriorTailRate_zero, heavyZeroRatePrior_not_hasFinitePriorEntropy,
    fun _ hα ↦ singleThresholdShiryaevStoppingTime_mem_falseAlarmClass
      quarterPreDensity_isPosDensity quarterPostDensity_isPosDensity
      heavyZeroRatePrior_isChangePrior heavyZeroRatePrior_hasPriorTailRate_zero.2.1 hα,
    ⟨1, zero_lt_one, quarter_avgDetectionDelay_eventually_gt⟩,
    not_isEquivalent_toReal_of_eventually_gt zero_lt_one hv_pos
      quarter_avgDetectionDelay_eventually_gt⟩

/-- Existential summary showing that `HasPriorTailRate π 0` alone without
`HasFinitePriorEntropy π` does not imply first-order asymptotic optimality of
`singleThresholdShiryaevStoppingTime`. -/
theorem exists_priorTailRate_zero_not_singleThresholdShiryaev_optimal :
    ∃ (f g : Fin 1 → Bool → ℝ) (π : ℕ → ℝ), (∀ i, IsPosDensity Measure.count (f i)) ∧
      (∀ i, IsPosDensity Measure.count (g i)) ∧ 0 < periodicKLDiv Measure.count g f ∧
      periodicKLDiv Measure.count g f ≠ ⊤ ∧ IsChangePrior π ∧ HasPriorTailRate π 0 ∧
      ¬ HasFinitePriorEntropy π ∧ ¬ ((fun α : ℝ ↦ (avgDetectionDelay Measure.count f g π
          (singleThresholdShiryaevStoppingTime f g π α)).toReal) ~[nhdsWithin 0 (Ioi 0)]
          (fun α : ℝ ↦ |Real.log α| / ((periodicKLDiv Measure.count g f).toReal + 0))) := by
  have h := quarterSingleThresholdShiryaev_not_optimal
  exact ⟨quarterPreDensity, quarterPostDensity, heavyZeroRatePrior,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2⟩

end HeavyZeroRateCounterexample

end Papers.arxiv_2303_02826
