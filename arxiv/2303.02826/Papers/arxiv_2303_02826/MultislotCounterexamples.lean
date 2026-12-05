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

public import Papers.arxiv_2303_02826.Counterexamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multislot Counterexamples: Zero Mixing Weight and Empty Active Slot Subset

Concrete probability models on canonical density, filtration, and stopping-time carriers showing
that two multislot hypotheses made explicit in `Multislot.lean` and `MixtureShiryaev.lean` are
necessary under standard Lean axioms:

1. **Zero mixing weight on an active slot subset**: For `T = 2` positive binary densities on `Bool`
   satisfying `f_i ≠ g_i`, `(M1)`, and `(V1)`, geometric prior `ρ = 1 / 2` satisfying `(A1)` and
   `(A2)`, and mixing distribution `p` on `𝒮 = {{0}, {1}}` assigning `p {0} = 1` and `p {1} = 0`,
   the Mixture Periodic Shiryaev (MPS) stopping rule fails the first-order conditional delay upper
   bound `~ |log α| / (I_S + d)` at the nonempty active subset `S = {1} ∈ 𝒮`
   (`degenerateSlotMixing_not_mps_optimal`, `exists_zero_mixingWeight_not_mps_optimal`).
2. **Empty slot subset in a cardinality-bounded family**: For `T = 1` positive binary densities on
   `Bool`, uniform positive mixing on `𝒮 = {S : |S| ≤ 1} = {∅, {0}}`, and inverse-square tail prior
   satisfying `d = 0` (`(A1)`) and finite prior entropy (`(A2)`), the empty subset `S = ∅ ∈ 𝒮` has
   `I_∅ = 0` (`I_∅ + d = 0`) while the conditional detection delay of the MPS rule diverges to `⊤`
   at polynomial rate `≥ (3 / 8) (⌊α^{-1/3}⌋ - 2)` as `α → 0⁺`
   (`emptySlotSet_not_multislot_optimal`, `exists_emptySlotSet_not_multislot_optimal`).

## Source correspondence & errata

* `arXiv:2303.02826v1`, cardinality-bounded slot families `\mathcal{S} = \{S : |S| \le m\}`
  (`main.tex:1076`),  (`main.tex:1214-1222`), and
  (`main.tex:1400-1410`).
* In  (`arXiv:2303.02826v1`), the uniform multislot delay upper bound over `S ∈ 𝒮`
  requires strict positivity `p_S > 0` of the mixing weight on `S`, and both
   and  require `S` to be nonempty so that `I_S > 0` when
  `d = 0` (for instance, excluding `S = ∅` from `{S : |S| ≤ m}`).
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology Asymptotics
open scoped ENNReal NNReal

section MultislotCounterexampleHelpers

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

private lemma avgDetectionDelay_le_condDetectionDelay {T : ℕ} [NeZero T] {𝒳 : Type*}
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsDensity μ (f i))
    (hg : ∀ i, IsDensity μ (g i)) {π : ℕ → ℝ} (hπ : IsChangePrior π) {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) : avgDetectionDelay μ f g π τ ≤ condDetectionDelay μ f g π τ := by
  rw [condDetectionDelay_def]
  set D := jointChangePointLaw μ f g π {p | (p.1 : ℕ∞) ≤ τ p.2}
  have hD1 : D ≤ 1 := by
    dsimp only [D]; rw [jointChangePointLaw_ge_eq_one_sub_falseAlarmProb hπ hτ hf hg]
    exact tsub_le_self
  rcases eq_or_ne D 0 with hD0 | hD0
  · rw [hD0]
    rcases eq_or_ne (avgDetectionDelay μ f g π τ) 0 with h0 | h0
    · simp [h0]
    · rw [ENNReal.div_zero h0]; exact le_top
  · exact (ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl (hD1.trans_lt ENNReal.one_lt_top).ne)).mpr
      ((mul_le_mul_of_nonneg_left hD1 zero_le).trans_eq (mul_one _))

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

private lemma symm_bool_ne {p : ℝ} (hp_half : p < 1 / 2) :
    (fun b : Bool ↦ if b then p else 1 - p) ≠ (fun b : Bool ↦ if b then 1 - p else p) := by
  intro heq; have htrue := congrFun heq true; simp only [↓reduceIte] at htrue; linarith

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

private lemma prob_compl_ge_of_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) {p : ℝ} (hp0 : 0 ≤ p)
    (hP : P S ≤ ENNReal.ofReal p) : ENNReal.ofReal (1 - p) ≤ P Sᶜ := by
  rw [prob_compl_eq_one_sub hS, ← one_sub_ennreal_ofReal hp0]
  exact tsub_le_tsub_left hP 1

private lemma avgDetectionDelay_ge_of_finset {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f g : Fin T → 𝒳 → ℝ} {π : ℕ → ℝ} (hπ : IsChangePrior π)
    (τ : (ℕ → 𝒳) → ℕ∞) (s : Finset ℕ) {c d : ℝ} (hd : 0 ≤ d)
    (hsum : c ≤ ∑ k ∈ s, π (k + 1))
    (hk : ∀ k ∈ s, ENNReal.ofReal (π (k + 1) * d) ≤
      ENNReal.ofReal (π (k + 1)) * ∫⁻ ω, (τ ω - ((k + 1 : ℕ) : ℕ∞)).toENNReal
        ∂changePointLaw μ f g (k + 1)) :
    ENNReal.ofReal (c * d) ≤ avgDetectionDelay μ f g π τ := by
  rw [avgDetectionDelay_eq_tsum]
  have hsum_enn : ENNReal.ofReal (∑ k ∈ s, π (k + 1) * d) =
      ∑ k ∈ s, ENNReal.ofReal (π (k + 1) * d) :=
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hπ.nonneg (Nat.succ_pos k)) hd
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hsum hd).trans_eq
    (Finset.sum_mul _ _ _))).trans (hsum_enn.trans_le ?_)
  exact (Finset.sum_le_sum hk).trans (sum_le_tsum s)

private lemma mul_abs_log_le_six_rpow_two_thirds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t * |Real.log t| ≤ 6 * t ^ (2 / 3 : ℝ) := by
  set s := t ^ (1 / 6 : ℝ)
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht0 _
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1)]
  have hlog : -Real.log t = 6 * Real.log s⁻¹ := by
    rw [Real.log_inv]; dsimp only [s]; rw [Real.log_rpow ht0]; ring
  have h1 : Real.log s⁻¹ ≤ s⁻¹ := by linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)]
  have h2 : t * s⁻¹ = s ^ 5 := by
    dsimp only [s]
    rw [show t * (t ^ (1 / 6 : ℝ))⁻¹ = t ^ (1 : ℝ) * t ^ (-(1 / 6 : ℝ)) by
          rw [Real.rpow_one, ← Real.rpow_neg ht0.le],
      ← Real.rpow_add ht0, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; norm_num
  have h3 : s ^ 5 ≤ t ^ (2 / 3 : ℝ) := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
  calc t * -Real.log t = 6 * (t * Real.log s⁻¹) := by rw [hlog]; ring
    _ ≤ 6 * (t * s⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ht0.le) (by norm_num)
    _ = 6 * s ^ 5 := by rw [h2]
    _ ≤ 6 * t ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left h3 (by norm_num)

end MultislotCounterexampleHelpers

section ZeroMixingWeightCounterexample

/-- Pre-change `2`-periodic binary density `f i b = if b then 1 / 1100 else 1099 / 1100` on `Bool`
with respect to `Measure.count`. -/
noncomputable def skewTwoSlotPreDensity (_ : Fin 2) (b : Bool) : ℝ :=
  if b then 1 / 1100 else 1099 / 1100
/-- Definitional unfolding of `skewTwoSlotPreDensity`. -/
theorem skewTwoSlotPreDensity_def : skewTwoSlotPreDensity =
      fun (_ : Fin 2) (b : Bool) ↦ if b then (1 : ℝ) / 1100 else 1099 / 1100 := rfl
/-- Pointwise evaluation of `skewTwoSlotPreDensity`. -/
@[simp, grind =]
theorem skewTwoSlotPreDensity_apply (i : Fin 2) (b : Bool) :
    skewTwoSlotPreDensity i b = if b then 1 / 1100 else 1099 / 1100 := rfl

/-- Post-change `2`-periodic binary density `g i b = if b then 1099 / 1100 else 1 / 1100` on `Bool`
with respect to `Measure.count`. -/
noncomputable def skewTwoSlotPostDensity (_ : Fin 2) (b : Bool) : ℝ :=
  if b then 1099 / 1100 else 1 / 1100
/-- Definitional unfolding of `skewTwoSlotPostDensity`. -/
theorem skewTwoSlotPostDensity_def : skewTwoSlotPostDensity =
      fun (_ : Fin 2) (b : Bool) ↦ if b then (1099 : ℝ) / 1100 else 1 / 1100 := rfl
/-- Pointwise evaluation of `skewTwoSlotPostDensity`. -/
@[simp, grind =]
theorem skewTwoSlotPostDensity_apply (i : Fin 2) (b : Bool) :
    skewTwoSlotPostDensity i b = if b then 1099 / 1100 else 1 / 1100 := rfl

/-- Candidate singleton slot family `𝒮 = {{0}, {1}}` in `Fin 2`. -/
def singletonTwoSlotFamily : Finset (Finset (Fin 2)) :=
  {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))}
/-- Definitional unfolding of `singletonTwoSlotFamily`. -/
theorem singletonTwoSlotFamily_def :
    singletonTwoSlotFamily = {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} := rfl

/-- Degenerate slot mixing PMF on `Fin 2` assigning mass `1` to `{0}` and `0` to all other sets. -/
noncomputable def degenerateSlotMixingPMF (S : Finset (Fin 2)) : ℝ := if S = {0} then 1 else 0
/-- Definitional unfolding of `degenerateSlotMixingPMF`. -/
theorem degenerateSlotMixingPMF_def :
    degenerateSlotMixingPMF = fun S : Finset (Fin 2) ↦ if S = {0} then (1 : ℝ) else 0 := rfl
/-- Pointwise evaluation of `degenerateSlotMixingPMF`. -/
@[simp, grind =]
theorem degenerateSlotMixingPMF_apply (S : Finset (Fin 2)) :
    degenerateSlotMixingPMF S = if S = {0} then 1 else 0 := rfl

private lemma skewTwoSlotPreDensity_isPosDensity (i : Fin 2) :
    IsPosDensity Measure.count (skewTwoSlotPreDensity i) := by
  simpa only [skewTwoSlotPreDensity_def, show (1 : ℝ) - 1 / 1100 = 1099 / 1100 by norm_num] using
    isPosDensity_bool_ite (p := 1 / 1100) (by norm_num) (by norm_num)

private lemma skewTwoSlotPostDensity_isPosDensity (i : Fin 2) :
    IsPosDensity Measure.count (skewTwoSlotPostDensity i) := by
  simpa only [skewTwoSlotPostDensity_def, show (1 : ℝ) - 1099 / 1100 = 1 / 1100 by norm_num] using
    isPosDensity_bool_ite (p := 1099 / 1100) (by norm_num) (by norm_num)

private lemma skewTwoSlot_hasPosFiniteSecondMomentLLR :
    HasPosFiniteSecondMomentLLR Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity := by
  simpa only [skewTwoSlotPreDensity_def, skewTwoSlotPostDensity_def,
    show (1 : ℝ) - 1 / 1100 = 1099 / 1100 by norm_num] using
    hasPosFiniteSecondMomentLLR_symm_bool (T := 2) (p := 1 / 1100) (by norm_num) (by norm_num)

private lemma degenerateSlotMixingPMF_isSlotMixingPMF :
    IsSlotMixingPMF singletonTwoSlotFamily degenerateSlotMixingPMF := by
  rw [isSlotMixingPMF_iff, singletonTwoSlotFamily_def]
  refine ⟨fun S _ ↦ by dsimp only [degenerateSlotMixingPMF]; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ ({1} : Finset (Fin 2)))]
  simp

private lemma skewTwoSlot_klDiv_singleton_one_gt :
    3 < (multislotKLDiv Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity {1}).toReal := by
  have hM1 := skewTwoSlot_hasPosFiniteSecondMomentLLR.hasPosFiniteFirstMomentLLR
    fun i ↦ (skewTwoSlotPostDensity_isPosDensity i).isDensity
  have hfin := multislotKLDiv_ne_top skewTwoSlotPreDensity_isPosDensity
    skewTwoSlotPostDensity_isPosDensity hM1 ({1} : Finset (Fin 2))
  rw [multislotKLDiv_def, toReal_periodicKLDiv (fun i ↦ IsPosDensity.multislotDensity
      skewTwoSlotPreDensity_isPosDensity skewTwoSlotPostDensity_isPosDensity {1} i)
      skewTwoSlotPreDensity_isPosDensity hfin]
  simp only [Fin.sum_univ_two, Fin.isValue, Nat.cast_ofNat]
  have h0 : ∫ x : Bool, multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1} 0 x *
      Real.log (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1} 0 x /
        skewTwoSlotPreDensity 0 x) ∂Measure.count = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b ↦ ?_)
    simp only [Pi.zero_apply]
    rw [multislotDensity_of_notMem _ _ (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      div_self ((skewTwoSlotPreDensity_isPosDensity 0).pos b).ne', Real.log_one, mul_zero]
  rw [h0, zero_add, integral_fintype Integrable.of_finite]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Measure.real_def,
    Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
    multislotDensity_of_mem _ _ (Finset.mem_singleton_self (1 : Fin 2)),
    skewTwoSlotPostDensity_apply, skewTwoSlotPreDensity_apply, ↓reduceIte]
  rw [show (1099 / 1100 : ℝ) / (1 / 1100) = 1099 by norm_num,
    show (1 / 1100 : ℝ) / (1099 / 1100) = 1099⁻¹ by norm_num, Real.log_inv]
  have hexp7 : Real.exp 7 < 1099 := by
    have h1 : (Real.exp 1) ^ 7 < (2.719 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1
    linarith
  have hlog7 : 7 < Real.log 1099 := by
    linarith [Real.log_exp 7, Real.log_lt_log (Real.exp_pos 7) hexp7]
  have hcomb : (1099 / 1100 * Real.log 1099 + 1 / 1100 * -Real.log 1099) / 2 =
      (549 / 1100 : ℝ) * Real.log 1099 := by ring
  linarith

private def projEvenSlot (ω : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≠ 0 ∧ slotIdx 2 i = 0 then ω i else false

private lemma measurable_projEvenSlot : Measurable projEvenSlot := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [projEvenSlot]
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

private lemma mpsStat_degenerate_projEvenSlot (π : ℕ → ℝ) (n : ℕ) (ω : ℕ → Bool) :
    mpsStat skewTwoSlotPreDensity skewTwoSlotPostDensity π singletonTwoSlotFamily
      degenerateSlotMixingPMF n (projEvenSlot ω) =
    mpsStat skewTwoSlotPreDensity skewTwoSlotPostDensity π singletonTwoSlotFamily
      degenerateSlotMixingPMF n ω := by
  simp only [mpsStat_def, singletonTwoSlotFamily_def]
  have hne : ({0} : Finset (Fin 2)) ≠ ({1} : Finset (Fin 2)) := by
    decide
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  rw [Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [degenerateSlotMixingPMF_apply, ↓reduceIte, hne.symm, one_mul, zero_mul, add_zero]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hi).1; omega
  by_cases hs : slotIdx 2 i = 0
  · rw [show projEvenSlot ω i = ω i from ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi0, hs⟩ h]
  · have hnot : slotIdx 2 i ∉ ({0} : Finset (Fin 2)) := by simpa using hs
    simp only [multislotDensity_of_notMem _ _ hnot]
    rw [div_self ((skewTwoSlotPreDensity_isPosDensity _).pos _).ne',
      div_self ((skewTwoSlotPreDensity_isPosDensity _).pos _).ne']

private lemma changePointLaw_singleton_one_map_projEvenSlot (k : ℕ) :
    (changePointLaw Measure.count skewTwoSlotPreDensity
      (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1}) k).map projEvenSlot =
    (preChangeLaw Measure.count skewTwoSlotPreDensity).map projEvenSlot := by
  have hf := fun i ↦ (skewTwoSlotPreDensity_isPosDensity i).isDensity
  have hg := fun i ↦ IsDensity.multislotDensity hf
    (fun j ↦ (skewTwoSlotPostDensity_isPosDensity j).isDensity) ({1} : Finset (Fin 2)) i
  rw [changePointLaw_def, preChangeLaw_def]
  let fac₁ : ℕ → Measure Bool := fun n ↦
    if n = 0 then densityMeasure Measure.count (skewTwoSlotPreDensity 0)
    else if n < k then densityMeasure Measure.count (skewTwoSlotPreDensity (slotIdx 2 n))
    else densityMeasure Measure.count
      (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1} (slotIdx 2 n))
  let fac₀ : ℕ → Measure Bool := fun n ↦
    if n = 0 then densityMeasure Measure.count (skewTwoSlotPreDensity 0)
    else densityMeasure Measure.count (skewTwoSlotPreDensity (slotIdx 2 n))
  have _ : ∀ n, IsProbabilityMeasure (fac₁ n) := fun n ↦ by
    change IsProbabilityMeasure (if n = 0 then _ else if n < k then _ else _)
    split_ifs
    · exact (hf 0).isProbabilityMeasure_densityMeasure
    · exact (hf _).isProbabilityMeasure_densityMeasure
    · exact (hg _).isProbabilityMeasure_densityMeasure
  have _ : ∀ n, IsProbabilityMeasure (fac₀ n) := fun n ↦ by
    change IsProbabilityMeasure (if n = 0 then _ else _)
    split_ifs
    · exact (hf 0).isProbabilityMeasure_densityMeasure
    · exact (hf _).isProbabilityMeasure_densityMeasure
  let πf : ℕ → Bool → Bool := fun i b ↦ if i ≠ 0 ∧ slotIdx 2 i = 0 then b else false
  change (Measure.infinitePi fac₁).map (fun ω i ↦ πf i (ω i)) =
    (Measure.infinitePi fac₀).map (fun ω i ↦ πf i (ω i))
  rw [Measure.infinitePi_map_pi (μ := fac₁) (f := πf) (fun _ ↦ measurable_of_countable _),
    Measure.infinitePi_map_pi (μ := fac₀) (f := πf) (fun _ ↦ measurable_of_countable _)]
  congr 1
  funext i
  by_cases hi : i ≠ 0 ∧ slotIdx 2 i = 0
  · rw [show πf i = id by
          funext b
          exact ite_eq_left_iff.mpr fun h ↦ absurd hi h, Measure.map_id, Measure.map_id]
    change (if i = 0 then _ else if i < k then _ else _) = (if i = 0 then _ else _)
    split_ifs with h0
    · rfl
    · rfl
    · have hnot : slotIdx 2 i ∉ ({1} : Finset (Fin 2)) := by rw [hi.2]; decide
      rw [multislotDensity_of_notMem _ _ hnot]
  · change Measure.map (fun b : Bool ↦ if i ≠ 0 ∧ slotIdx 2 i = 0 then b else false) (fac₁ i) =
      Measure.map (fun b : Bool ↦ if i ≠ 0 ∧ slotIdx 2 i = 0 then b else false) (fac₀ i)
    simp only [hi, ↓reduceIte, Measure.map_const, measure_univ, one_smul]

private lemma degenerateSlotMixing_eventually_gt : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
    ENNReal.ofReal ((1 + 1 / 10) * (|Real.log α| /
      ((multislotKLDiv Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity {1}).toReal +
        |Real.log (1 - (1 / 2 : ℝ))|))) < condDetectionDelay Measure.count skewTwoSlotPreDensity
      (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1}) (geomPrior (1 / 2 : ℝ))
      (mpsStoppingTime skewTwoSlotPreDensity skewTwoSlotPostDensity (geomPrior (1 / 2 : ℝ))
        singletonTwoSlotFamily degenerateSlotMixingPMF ((1 - α) / α)) := by
  have hf := skewTwoSlotPreDensity_isPosDensity
  have hg := skewTwoSlotPostDensity_isPosDensity
  have hfd := fun i ↦ (hf i).isDensity
  have hgS := fun i ↦ IsDensity.multislotDensity hfd
    (fun j ↦ (hg j).isDensity) ({1} : Finset (Fin 2)) i
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hπ := isChangePrior_geomPrior hρ0 hρ1
  have hA1 := hasPriorTailRate_geomPrior hρ0 hρ1
  have hp := degenerateSlotMixingPMF_isSlotMixingPMF
  filter_upwards [eventually_Ioo_nhdsGT (by positivity : (0 : ℝ) < 1 / 2 ^ 32)] with α hα
  have hα0 : 0 < α := hα.1
  have hα32 : α < 1 / 2 ^ 32 := hα.2
  have hα64 : α < 1 / 64 := by linarith [show (1 : ℝ) / 2 ^ 32 < 1 / 64 by norm_num]
  have hα1 : α < 1 := by linarith
  set τ := mpsStoppingTime skewTwoSlotPreDensity skewTwoSlotPostDensity (geomPrior (1 / 2 : ℝ))
    singletonTwoSlotFamily degenerateSlotMixingPMF ((1 - α) / α)
  have hτ_mem := mps_falseAlarmProb_le hf hg hπ hA1.2.1 hp ⟨hα0, hα1⟩
  have hproj_τ (ω : ℕ → Bool) : τ (projEvenSlot ω) = τ ω := by
    simp only [τ, mpsStoppingTime_def, mpsStat_degenerate_projEvenSlot]
  set M := ⌊|Real.log α| / (2 * Real.log 2)⌋₊
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have habs_gt : 16 < |Real.log α| := by
    rw [abs_of_neg (Real.log_neg hα0 hα1), ← neg_lt_neg_iff, neg_neg]
    have hlog32 : Real.log (1 / 2 ^ 32) = -(32 * Real.log 2) := by
      rw [show (1 / 2 ^ 32 : ℝ) = ((2 : ℝ) ^ 32)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    linarith [Real.log_lt_log hα0 hα32]
  have hM4 : 4 ≤ M := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; nlinarith))
  have hpre_lt : preChangeLaw Measure.count skewTwoSlotPreDensity {ω | τ ω < ((M + 1 : ℕ) : ℕ∞)} ≤
      ENNReal.ofReal (1 / 8) := by
    refine (preChangeLaw_lt_le_div_priorTail hπ (hA1.2.1 M) hτ_mem.2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [priorTail_geomPrior hρ0 hρ1, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
      inv_pow, div_inv_eq_mul]
    have hM_le : (M : ℝ) * Real.log 2 ≤ |Real.log α| / 2 := by
      have hfl : (M : ℝ) ≤ |Real.log α| / (2 * Real.log 2) := Nat.floor_le (by positivity)
      rw [le_div_iff₀ (by positivity)] at hfl; linarith
    have hpow_le : (2 : ℝ) ^ M ≤ α ^ (-(1 / 2 : ℝ)) := by
      refine (Real.log_le_log_iff (pow_pos (by norm_num) M) (Real.rpow_pos_of_pos hα0 _)).mp ?_
      rw [abs_of_neg (Real.log_neg hα0 hα1)] at hM_le
      rw [Real.log_pow, Real.log_rpow hα0]
      linarith
    have hmul_le : α * (2 : ℝ) ^ M ≤ α ^ (1 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow_le hα0.le).trans_eq
        (by rw [show α * α ^ (-(1 / 2 : ℝ)) = α ^ (1 : ℝ) * α ^ (-(1 / 2 : ℝ)) by
              rw [Real.rpow_one], ← Real.rpow_add hα0]
            congr 1; norm_num)
    have hsqrt_lt : α ^ (1 / 2 : ℝ) < 1 / 8 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  have hk_ge (k : ℕ) (hk : k < 3) :
      ENNReal.ofReal (geomPrior (1 / 2 : ℝ) (k + 1) * ((7 / 8 : ℝ) * ((M - 3 : ℕ) : ℝ))) ≤
      ENNReal.ofReal (geomPrior (1 / 2 : ℝ) (k + 1)) * ∫⁻ ω, (τ ω - ((k + 1 : ℕ) : ℕ∞)).toENNReal
          ∂changePointLaw Measure.count skewTwoSlotPreDensity
            (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1}) (k + 1) := by
    let Pk := changePointLaw Measure.count skewTwoSlotPreDensity
      (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1}) (k + 1)
    let _ := isProbabilityMeasure_changePointLaw hfd hgS (k + 1)
    let _ := isProbabilityMeasure_preChangeLaw hfd
    rw [ENNReal.ofReal_mul (hπ.nonneg (by omega))]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    set S_lt : Set (ℕ → Bool) := {ω | τ ω < ((M + 1 : ℕ) : ℕ∞)}
    have hS_m : MeasurableSet S_lt :=
      ((obsFiltration Bool).le M) _ (measurableSet_lt_natCast_succ hτ_mem.1 M)
    have hpreimage : projEvenSlot ⁻¹' S_lt = S_lt := by
      ext ω; simp only [Set.mem_preimage, S_lt, Set.mem_ofPred_eq, hproj_τ]
    have hPk_lt : Pk S_lt = preChangeLaw Measure.count skewTwoSlotPreDensity S_lt := by
      rw [← hpreimage, ← Measure.map_apply measurable_projEvenSlot hS_m,
        ← Measure.map_apply measurable_projEvenSlot hS_m,
        changePointLaw_singleton_one_map_projEvenSlot]
    have hPk_ge : ENNReal.ofReal (7 / 8) ≤ Pk S_ltᶜ := by
      rw [show (7 / 8 : ℝ) = 1 - 1 / 8 by norm_num]
      exact prob_compl_ge_of_le Pk hS_m (by norm_num) (hPk_lt.trans_le hpre_lt)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
    refine (mul_le_mul_of_nonneg_right hPk_ge zero_le).trans
      (lintegral_enat_sub_ge_of_event hS_m.compl fun ω hω ↦ ?_)
    have hge : ((M + 1 : ℕ) : ℕ∞) ≤ τ ω := not_lt.mp hω
    cases hτ_val : τ ω with
    | top => exact ENat.natCast_lt_top _
    | coe j =>
      rw [hτ_val] at hge
      have hj : M + 1 ≤ j := Nat.cast_le.mp hge
      exact Nat.cast_lt.mpr (by omega)
  have hsum3 : (7 / 8 : ℝ) ≤ ∑ k ∈ Finset.range 3, geomPrior (1 / 2 : ℝ) (k + 1) := by
    simp [Finset.sum_range_succ, geomPrior_succ]; norm_num
  have havg_ge : ENNReal.ofReal ((49 / 64 : ℝ) * ((M - 3 : ℕ) : ℝ)) ≤
      avgDetectionDelay Measure.count skewTwoSlotPreDensity
        (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1})
        (geomPrior (1 / 2 : ℝ)) τ := by
    rw [show (49 / 64 : ℝ) * ((M - 3 : ℕ) : ℝ) =
      (7 / 8 : ℝ) * ((7 / 8 : ℝ) * ((M - 3 : ℕ) : ℝ)) by ring]
    exact avgDetectionDelay_ge_of_finset hπ τ (Finset.range 3) (by positivity)
      hsum3 fun k hk ↦ hk_ge k (Finset.mem_range.mp hk)
  have hlog_lt : (1 + 1 / 10 : ℝ) * (|Real.log α| /
      ((multislotKLDiv Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity {1}).toReal +
        |Real.log (1 - (1 / 2 : ℝ))|)) < (49 / 64 : ℝ) * ((M - 3 : ℕ) : ℝ) := by
    have hd_eq : |Real.log (1 - (1 / 2 : ℝ))| = Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, abs_neg,
        abs_of_pos (Real.log_pos (by norm_num))]
    have hM_gt : (2 / 3 : ℝ) * |Real.log α| - 4 ≤ ((M - 3 : ℕ) : ℝ) := by
      have hfl := Nat.sub_one_lt_floor (|Real.log α| / (2 * Real.log 2))
      rw [Nat.cast_sub (by omega)]; push_cast
      have hdiv : (2 / 3 : ℝ) * |Real.log α| ≤ |Real.log α| / (2 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    have hI_gt := skewTwoSlot_klDiv_singleton_one_gt
    have hub : (1 + 1 / 10 : ℝ) * (|Real.log α| /
        ((multislotKLDiv Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity {1}).toReal +
          |Real.log (1 - (1 / 2 : ℝ))|)) ≤ (11 / 35 : ℝ) * |Real.log α| := by
      rw [hd_eq, ← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hrhs_pos : 0 < (49 / 64 : ℝ) * ((M - 3 : ℕ) : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  exact ((ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hlog_lt).trans_le
    (havg_ge.trans (avgDetectionDelay_le_condDetectionDelay hfd hgS hπ hτ_mem.1))

/-- Concrete counterexample showing that when `p S = 0` on a nonempty candidate subset `S ∈ 𝒮`,
the Mixture Periodic Shiryaev (MPS) stopping rule satisfies all standing assumptions yet fails the
first-order conditional detection-delay upper bound at `S`. -/
theorem degenerateSlotMixing_not_mps_optimal :
    (∀ i, IsPosDensity Measure.count (skewTwoSlotPreDensity i)) ∧
      (∀ i, IsPosDensity Measure.count (skewTwoSlotPostDensity i)) ∧
      (∀ i, skewTwoSlotPreDensity i ≠ skewTwoSlotPostDensity i) ∧
      HasPosFiniteFirstMomentLLR Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity ∧
      HasPosFiniteSecondMomentLLR Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity ∧
      IsChangePrior (geomPrior (1 / 2 : ℝ)) ∧
      HasPriorTailRate (geomPrior (1 / 2 : ℝ)) |Real.log (1 - (1 / 2 : ℝ))| ∧
      HasFinitePriorEntropy (geomPrior (1 / 2 : ℝ)) ∧
      IsSlotMixingPMF singletonTwoSlotFamily degenerateSlotMixingPMF ∧
      ({1} : Finset (Fin 2)) ∈ singletonTwoSlotFamily ∧ ({1} : Finset (Fin 2)).Nonempty ∧
      degenerateSlotMixingPMF {1} = 0 ∧ (∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0),
        ENNReal.ofReal ((1 + 1 / 10) * (|Real.log α| /
          ((multislotKLDiv Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity {1}).toReal +
            |Real.log (1 - (1 / 2 : ℝ))|))) < condDetectionDelay Measure.count skewTwoSlotPreDensity
          (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1})
          (geomPrior (1 / 2 : ℝ))
          (mpsStoppingTime skewTwoSlotPreDensity skewTwoSlotPostDensity (geomPrior (1 / 2 : ℝ))
            singletonTwoSlotFamily degenerateSlotMixingPMF ((1 - α) / α))) ∧
      ¬ ((fun α : ℝ ↦ (condDetectionDelay Measure.count skewTwoSlotPreDensity
          (multislotDensity skewTwoSlotPreDensity skewTwoSlotPostDensity {1})
          (geomPrior (1 / 2 : ℝ))
          (mpsStoppingTime skewTwoSlotPreDensity skewTwoSlotPostDensity (geomPrior (1 / 2 : ℝ))
            singletonTwoSlotFamily degenerateSlotMixingPMF ((1 - α) / α))).toReal)
          ~[nhdsWithin 0 (Ioi 0)] (fun α : ℝ ↦ |Real.log α| /
            ((multislotKLDiv Measure.count skewTwoSlotPreDensity
              skewTwoSlotPostDensity {1}).toReal + |Real.log (1 - (1 / 2 : ℝ))|))) := by
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hM1 := skewTwoSlot_hasPosFiniteSecondMomentLLR.hasPosFiniteFirstMomentLLR
    fun i ↦ (skewTwoSlotPostDensity_isPosDensity i).isDensity
  have hI_pos := multislotKLDiv_pos skewTwoSlotPreDensity_isPosDensity
    skewTwoSlotPostDensity_isPosDensity hM1 (Finset.singleton_nonempty (1 : Fin 2))
  have hI_fin := multislotKLDiv_ne_top skewTwoSlotPreDensity_isPosDensity
    skewTwoSlotPostDensity_isPosDensity hM1 ({1} : Finset (Fin 2))
  have hA1 := hasPriorTailRate_geomPrior hρ0 hρ1
  have hc_pos : 0 < (multislotKLDiv Measure.count skewTwoSlotPreDensity
      skewTwoSlotPostDensity {1}).toReal + |Real.log (1 - (1 / 2 : ℝ))| :=
    add_pos_of_pos_of_nonneg (ENNReal.toReal_pos hI_pos.ne' hI_fin) hA1.1
  have hv_pos : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), 0 < |Real.log α| /
      ((multislotKLDiv Measure.count skewTwoSlotPreDensity skewTwoSlotPostDensity {1}).toReal +
        |Real.log (1 - (1 / 2 : ℝ))|) := (eventually_Ioo_nhdsGT zero_lt_one).mono fun α hα ↦
    div_pos (abs_pos.mpr (Real.log_neg hα.1 hα.2).ne) hc_pos
  have hne_fg : ∀ i, skewTwoSlotPreDensity i ≠ skewTwoSlotPostDensity i := fun _ ↦ by
    simpa only [skewTwoSlotPreDensity_def, skewTwoSlotPostDensity_def,
      show (1 : ℝ) - 1 / 1100 = 1099 / 1100 by norm_num] using
      symm_bool_ne (p := 1 / 1100) (by norm_num)
  exact ⟨skewTwoSlotPreDensity_isPosDensity, skewTwoSlotPostDensity_isPosDensity, hne_fg,
    hM1, skewTwoSlot_hasPosFiniteSecondMomentLLR,
    isChangePrior_geomPrior hρ0 hρ1, hA1, (tsum_geomPrior_abs_log hρ0 hρ1).1,
    degenerateSlotMixingPMF_isSlotMixingPMF, by simp [singletonTwoSlotFamily_def],
    Finset.singleton_nonempty 1, by simp, degenerateSlotMixing_eventually_gt,
    not_isEquivalent_toReal_of_eventually_gt (by norm_num) hv_pos
      degenerateSlotMixing_eventually_gt⟩

/-- Existential summary showing that omitting `0 < p S` allows `mpsStoppingTime` to fail first-order
conditional delay optimality on a nonempty candidate subset `S ∈ 𝒮`. -/
theorem exists_zero_mixingWeight_not_mps_optimal : ∃ (f g : Fin 2 → Bool → ℝ) (π : ℕ → ℝ) (d : ℝ)
      (𝒮 : Finset (Finset (Fin 2))) (p : Finset (Fin 2) → ℝ) (S : Finset (Fin 2)),
      (∀ i, IsPosDensity Measure.count (f i)) ∧ (∀ i, IsPosDensity Measure.count (g i)) ∧
      (∀ i, f i ≠ g i) ∧ HasPosFiniteFirstMomentLLR Measure.count f g ∧
      HasPosFiniteSecondMomentLLR Measure.count f g ∧ IsChangePrior π ∧ HasPriorTailRate π d ∧
      HasFinitePriorEntropy π ∧ IsSlotMixingPMF 𝒮 p ∧ S ∈ 𝒮 ∧ S.Nonempty ∧ p S = 0 ∧
      ¬ ((fun α : ℝ ↦ (condDetectionDelay Measure.count f (multislotDensity f g S) π
          (mpsStoppingTime f g π 𝒮 p ((1 - α) / α))).toReal) ~[nhdsWithin 0 (Ioi 0)]
          (fun α : ℝ ↦ |Real.log α| / ((multislotKLDiv Measure.count f g S).toReal + d))) := by
  have h := degenerateSlotMixing_not_mps_optimal
  exact ⟨skewTwoSlotPreDensity, skewTwoSlotPostDensity, geomPrior (1 / 2 : ℝ),
    |Real.log (1 - (1 / 2 : ℝ))|, singletonTwoSlotFamily, degenerateSlotMixingPMF, {1},
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end ZeroMixingWeightCounterexample

section EmptySlotSetCounterexample

/-- Cardinality-bounded candidate family `𝒮 = {∅, {0}} = {S : Finset (Fin 1) | S.card ≤ 1}`. -/
def cardLeOneSlotFamily : Finset (Finset (Fin 1)) := {∅, ({0} : Finset (Fin 1))}
/-- Definitional unfolding of `cardLeOneSlotFamily`. -/
theorem cardLeOneSlotFamily_def : cardLeOneSlotFamily = {∅, ({0} : Finset (Fin 1))} := rfl
/-- Equivalence between `cardLeOneSlotFamily` and `{S : Finset (Fin 1) | S.card ≤ 1}`. -/
theorem cardLeOneSlotFamily_eq_filter :
    cardLeOneSlotFamily = (Finset.univ.filter fun S : Finset (Fin 1) ↦ S.card ≤ 1) := by
  ext S; rw [cardLeOneSlotFamily_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl) <;> simp
  · intro _; rcases Finset.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    · refine Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y _ ↦ by fin_cases y; rfl⟩)
      fin_cases x; exact hx

/-- Uniform positive mixing PMF assigning weight `1 / 2` to both `∅` and `{0}`. -/
noncomputable def uniformCardLeOneMixingPMF (_ : Finset (Fin 1)) : ℝ := 1 / 2
/-- Definitional unfolding of `uniformCardLeOneMixingPMF`. -/
theorem uniformCardLeOneMixingPMF_def :
    uniformCardLeOneMixingPMF = fun _ : Finset (Fin 1) ↦ (1 : ℝ) / 2 := rfl
/-- Pointwise evaluation of `uniformCardLeOneMixingPMF`. -/
@[simp, grind =]
theorem uniformCardLeOneMixingPMF_apply (S : Finset (Fin 1)) :
    uniformCardLeOneMixingPMF S = 1 / 2 := rfl

/-- Heavy-tailed change-point prior `π 0 = 0`, `π (n + 1) = 1 / (n + 1)^2 - 1 / (n + 2)^2` with
tail survival `ψ(n) = 1 / (n + 1)^2`, tail rate `d = 0`, and finite prior entropy. -/
noncomputable def invSqChangePrior (n : ℕ) : ℝ :=
  match n with | 0 => 0 | k + 1 => 1 / (((k : ℝ) + 1) ^ 2) - 1 / (((k : ℝ) + 2) ^ 2)
/-- Definitional unfolding of `invSqChangePrior`. -/
theorem invSqChangePrior_def : invSqChangePrior = fun n : ℕ ↦ match n with
      | 0 => 0 | k + 1 => 1 / (((k : ℝ) + 1) ^ 2) - 1 / (((k : ℝ) + 2) ^ 2) := rfl
/-- Evaluation of `invSqChangePrior` at `0`. -/
@[simp, grind =]
theorem invSqChangePrior_zero : invSqChangePrior 0 = 0 := rfl
/-- Evaluation of `invSqChangePrior` at `k + 1`. -/
@[simp, grind =]
theorem invSqChangePrior_succ (k : ℕ) :
    invSqChangePrior (k + 1) = 1 / (((k : ℝ) + 1) ^ 2) - 1 / (((k : ℝ) + 2) ^ 2) := rfl

private lemma invSqTail_antitone : Antitone (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2)) := by
  intro m n hmn
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma invSqTail_tendsto_zero :
    Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))

private lemma invSqChangePrior_isChangePrior : IsChangePrior invSqChangePrior := by
  rw [isChangePrior_iff]; refine ⟨rfl, fun n hn ↦ ?_, ?_⟩
  · cases n with
    | zero => omega
    | succ k =>
      have hsub := sub_nonneg.mpr (invSqTail_antitone (Nat.le_succ k))
      dsimp only at hsub; rw [invSqChangePrior_succ]
      push_cast at hsub; ring_nf at hsub ⊢; exact hsub
  · have hsum := telescoping_hasSum_of_tendsto_zero invSqTail_antitone invSqTail_tendsto_zero 0
    have heq : (fun k : ℕ ↦ 1 / (((0 + k : ℕ) : ℝ) + 1) ^ 2 -
        1 / (((0 + k + 1 : ℕ) : ℝ) + 1) ^ 2) = fun k : ℕ ↦ invSqChangePrior (k + 1) := by
      ext k; rw [invSqChangePrior_succ]; push_cast; ring_nf
    rw [heq] at hsum; simpa only [Nat.cast_zero, zero_add, one_pow, div_one] using hsum

private lemma priorTail_invSqChangePrior (n : ℕ) :
    priorTail invSqChangePrior n = 1 / (((n : ℝ) + 1) ^ 2) := by
  rw [priorTail_def]
  have hsum := telescoping_hasSum_of_tendsto_zero invSqTail_antitone invSqTail_tendsto_zero n
  have heq : (fun k : ℕ ↦ 1 / (((n + k : ℕ) : ℝ) + 1) ^ 2 -
      1 / (((n + k + 1 : ℕ) : ℝ) + 1) ^ 2) = fun k : ℕ ↦ invSqChangePrior (n + 1 + k) := by
    ext k; rw [show n + 1 + k = (n + k) + 1 by omega, invSqChangePrior_succ]; push_cast; ring_nf
  rw [heq] at hsum; exact hsum.tsum_eq

private lemma invSqChangePrior_hasPriorTailRate_zero : HasPriorTailRate invSqChangePrior 0 := by
  rw [hasPriorTailRate_iff]; refine ⟨le_rfl, fun n ↦ ?_, ?_⟩
  · rw [priorTail_invSqChangePrior]; positivity
  · rw [neg_zero]
    have hconst : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      (by simpa only [mul_zero] using hconst.mul tendsto_log_add_two_div_nat)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [priorTail_invSqChangePrior, Real.norm_eq_abs, one_div, Real.log_inv, Real.log_pow,
      neg_div, abs_neg, abs_of_nonneg (div_nonneg
        (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hn_pos.le), ← mul_div_assoc]
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith)) (by norm_num)) hn_pos.le

private lemma invSqChangePrior_hasFinitePriorEntropy : HasFinitePriorEntropy invSqChangePrior := by
  rw [hasFinitePriorEntropy_iff]
  have htel : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
    have hsum := telescoping_hasSum_of_tendsto_zero
      (fun m n (hmn : m ≤ n) ↦ div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith))
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)) 0
    have heq : (fun k : ℕ ↦ 1 / (((0 + k : ℕ) : ℝ) + 1) - 1 / (((0 + k + 1 : ℕ) : ℝ) + 1)) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by ext k; push_cast; ring_nf
    rw [heq] at hsum; exact hsum.summable
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (invSqChangePrior_isChangePrior.nonneg (by omega)) (abs_nonneg _))
    (fun n ↦ ?_) (htel.mul_left 48)
  set t := invSqChangePrior (n + 1)
  have ht_pos : 0 < t := by
    dsimp only [t]; rw [invSqChangePrior_succ, sub_pos]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have ht_le1 : t ≤ 1 := by
    dsimp only [t]; rw [invSqChangePrior_succ]
    have h1 : 1 / (((n : ℝ) + 1) ^ 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [show 0 ≤ 1 / (((n : ℝ) + 2) ^ 2) by positivity]
  have ht_le_cube : t ≤ 4 / (((n : ℝ) + 1) ^ 3) := by
    dsimp only [t]; rw [invSqChangePrior_succ]
    rw [show 1 / (((n : ℝ) + 1) ^ 2) - 1 / (((n : ℝ) + 2) ^ 2) =
        (2 * (n : ℝ) + 3) / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) by
          field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow23 : t ^ (2 / 3 : ℝ) ≤ 4 / (((n : ℝ) + 1) ^ 2) := by
    refine (Real.rpow_le_rpow ht_pos.le ht_le_cube (by norm_num)).trans ?_
    rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
        (Real.rpow_one 4)) (by positivity)
  have hquad : 1 / (((n : ℝ) + 1) ^ 2) ≤ 2 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
    rw [show 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) by
          field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]; ring,
      mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc t * |Real.log t| ≤ 6 * t ^ (2 / 3 : ℝ) := mul_abs_log_le_six_rpow_two_thirds ht_pos ht_le1
    _ ≤ 6 * (4 / (((n : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left hpow23 (by norm_num)
    _ = 24 * (1 / (((n : ℝ) + 1) ^ 2)) := by ring
    _ ≤ 48 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by linarith

private lemma uniformCardLeOneMixingPMF_isSlotMixingPMF :
    IsSlotMixingPMF cardLeOneSlotFamily uniformCardLeOneMixingPMF := by
  rw [isSlotMixingPMF_iff, cardLeOneSlotFamily_def]
  refine ⟨fun _ _ ↦ by norm_num, ?_⟩
  rw [Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ ({0} : Finset (Fin 1)))]; norm_num

private lemma emptySlotSet_condDetectionDelay_ge {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 8)) :
    ENNReal.ofReal ((3 / 8) * ((⌊α ^ (-(1 : ℝ) / 3)⌋₊ : ℝ) - 2)) ≤
      condDetectionDelay Measure.count quarterPreDensity
        (multislotDensity quarterPreDensity quarterPostDensity ∅) invSqChangePrior
        (mpsStoppingTime quarterPreDensity quarterPostDensity invSqChangePrior
          cardLeOneSlotFamily uniformCardLeOneMixingPMF ((1 - α) / α)) := by
  have hf := quarterPreDensity_isPosDensity
  have hg := quarterPostDensity_isPosDensity
  have hfd := fun i ↦ (hf i).isDensity
  have hπ := invSqChangePrior_isChangePrior
  have hA1 := invSqChangePrior_hasPriorTailRate_zero
  have hα0 : 0 < α := hα.1; have hα8 : α < 1 / 8 := hα.2; have hα1 : α < 1 := by linarith
  set τ := mpsStoppingTime quarterPreDensity quarterPostDensity invSqChangePrior
    cardLeOneSlotFamily uniformCardLeOneMixingPMF ((1 - α) / α)
  have hτ_mem := mps_falseAlarmProb_le hf hg hπ hA1.2.1
    uniformCardLeOneMixingPMF_isSlotMixingPMF ⟨hα0, hα1⟩
  set N := ⌊α ^ (-(1 : ℝ) / 3)⌋₊
  have hN_gt1 : ((1 : ℕ) : ℝ) < (N : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (α ^ (-(1 : ℝ) / 3))
    have h1 : (8 : ℝ) < α⁻¹ := (lt_inv_comm₀ hα0 (by norm_num : (0 : ℝ) < 8)).mp (by linarith)
    have hrp : (2 : ℝ) < α ^ (-(1 : ℝ) / 3) :=
      (by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num : (2 : ℝ) = ((8 : ℝ)) ^ (1 / 3 : ℝ)).trans_lt
        ((Real.rpow_lt_rpow (by norm_num) h1 (by norm_num)).trans_eq
          (by rw [Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le]; congr 1; ring))
    push_cast; dsimp only [N]; linarith
  have hN2 : 2 ≤ N := Nat.cast_lt.mp hN_gt1
  have hpre_lt : preChangeLaw Measure.count quarterPreDensity {ω | τ ω < ((N : ℕ) : ℕ∞)} ≤
      ENNReal.ofReal (1 / 2) := by
    rw [← show ((N - 1 + 1 : ℕ) : ℕ∞) = (N : ℕ∞) by congr 1; omega]
    refine (preChangeLaw_lt_le_div_priorTail hπ (hA1.2.1 (N - 1)) hτ_mem.2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [priorTail_invSqChangePrior, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      sub_add_cancel, one_div, div_inv_eq_mul]
    have hN_le : (N : ℝ) ≤ α ^ (-(1 : ℝ) / 3) := Nat.floor_le (Real.rpow_nonneg hα0.le _)
    have hsq : α * (N : ℝ) ^ 2 ≤ α ^ (1 / 3 : ℝ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2) hα0.le).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le,
              show α * α ^ (-(1 : ℝ) / 3 * ((2 : ℕ) : ℝ)) =
                α ^ (1 : ℝ) * α ^ (-(1 : ℝ) / 3 * ((2 : ℕ) : ℝ)) by rw [Real.rpow_one],
              ← Real.rpow_add hα0]
            congr 1; push_cast; norm_num)
    have hlt_half : α ^ (1 / 3 : ℝ) < 1 / 2 :=
      (Real.rpow_lt_rpow hα0.le hα8 (by norm_num)).trans_eq
        (by rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]; norm_num)
    linarith
  have hg_empty : multislotDensity quarterPreDensity quarterPostDensity ∅ = quarterPreDensity := by
    ext i b; rw [multislotDensity_of_notMem _ _ (Finset.notMem_empty i)]
  have hlaw_empty : changePointLaw Measure.count quarterPreDensity
      (multislotDensity quarterPreDensity quarterPostDensity ∅) 1 =
      preChangeLaw Measure.count quarterPreDensity := by
    rw [hg_empty, changePointLaw_def, preChangeLaw_def]; congr 1; funext n; split_ifs <;> rfl
  let _ := isProbabilityMeasure_preChangeLaw hfd
  set S_lt : Set (ℕ → Bool) := {ω | τ ω < (N : ℕ∞)}
  have hS_m : MeasurableSet S_lt := by
    have hN_eq : ((N - 1 + 1 : ℕ) : ℕ∞) = (N : ℕ∞) := by congr 1; omega
    have h_obs := measurableSet_lt_natCast_succ hτ_mem.1 (N - 1)
    rw [hN_eq] at h_obs; exact ((obsFiltration Bool).le (N - 1)) _ h_obs
  have hP_ge : ENNReal.ofReal (1 / 2) ≤ preChangeLaw Measure.count quarterPreDensity S_ltᶜ := by
    rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
    exact prob_compl_ge_of_le (preChangeLaw Measure.count quarterPreDensity) hS_m
      (by norm_num) hpre_lt
  have havg_ge : ENNReal.ofReal ((3 / 8 : ℝ) * ((N : ℝ) - 2)) ≤
      avgDetectionDelay Measure.count quarterPreDensity
        (multislotDensity quarterPreDensity quarterPostDensity ∅) invSqChangePrior τ := by
    rw [show (3 / 8 : ℝ) * ((N : ℝ) - 2) = (3 / 4 : ℝ) * ((1 / 2 : ℝ) * ((N : ℝ) - 2)) by ring]
    have hd_nn : 0 ≤ (1 / 2 : ℝ) * ((N : ℝ) - 2) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hN2))
    refine avgDetectionDelay_ge_of_finset hπ τ (Finset.range 1) hd_nn
      (by simp [invSqChangePrior_succ]; norm_num) fun k hk ↦ ?_
    simp only [Finset.range_one, Finset.mem_singleton] at hk; subst hk
    rw [hlaw_empty, invSqChangePrior_succ]; norm_num
    have hN2_enn : ENNReal.ofReal ((N : ℝ) - 2) = ((N - 2 : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_two, ← Nat.cast_sub hN2, ENNReal.ofReal_natCast]
    rw [hN2_enn]; refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hsub_eq : ∀ ω, ((τ ω - ((1 : ℕ) : ℕ∞)).toENNReal) = (τ ω).toENNReal - 1 :=
      fun ω ↦ by cases τ ω <;> simp
    simp_rw [← hsub_eq]
    refine (mul_le_mul_of_nonneg_right hP_ge zero_le).trans
      (lintegral_enat_sub_ge_of_event (k := 1) (d := N - 2) hS_m.compl fun ω hω ↦ ?_)
    have hge : (N : ℕ∞) ≤ τ ω := not_lt.mp hω
    cases hτ_val : τ ω with
    | top => exact ENat.natCast_lt_top _
    | coe j =>
      rw [hτ_val] at hge
      have hj : N ≤ j := Nat.cast_le.mp hge
      exact Nat.cast_lt.mpr (by omega)
  exact havg_ge.trans (avgDetectionDelay_le_condDetectionDelay hfd
    (fun i ↦ IsDensity.multislotDensity hfd
      (fun j ↦ (quarterPostDensity_isPosDensity j).isDensity) ∅ i) hπ hτ_mem.1)

/-- Concrete counterexample showing that for `S = ∅ ∈ {S : |S| ≤ 1}` with uniform positive mixing
and inverse-square tail prior (`d = 0` and finite prior entropy), `I_∅ + d = 0` while the
conditional detection delay of the MPS rule diverges to `⊤` as `α → 0⁺`. -/
theorem emptySlotSet_not_multislot_optimal :
    cardLeOneSlotFamily = (Finset.univ.filter fun S : Finset (Fin 1) ↦ S.card ≤ 1) ∧
      (∀ i, IsPosDensity Measure.count (quarterPreDensity i)) ∧
      (∀ i, IsPosDensity Measure.count (quarterPostDensity i)) ∧
      (∀ i, quarterPreDensity i ≠ quarterPostDensity i) ∧
      HasPosFiniteFirstMomentLLR Measure.count quarterPreDensity quarterPostDensity ∧
      HasPosFiniteSecondMomentLLR Measure.count quarterPreDensity quarterPostDensity ∧
      IsChangePrior invSqChangePrior ∧ HasPriorTailRate invSqChangePrior 0 ∧
      HasFinitePriorEntropy invSqChangePrior ∧
      IsSlotMixingPMF cardLeOneSlotFamily uniformCardLeOneMixingPMF ∧
      (∅ : Finset (Fin 1)) ∈ cardLeOneSlotFamily ∧ 0 < uniformCardLeOneMixingPMF ∅ ∧
      multislotKLDiv Measure.count quarterPreDensity quarterPostDensity ∅ = 0 ∧
      (∀ α ∈ Ioo (0 : ℝ) (1 / 8), ENNReal.ofReal ((3 / 8) * ((⌊α ^ (-(1 : ℝ) / 3)⌋₊ : ℝ) - 2)) ≤
        condDetectionDelay Measure.count quarterPreDensity
          (multislotDensity quarterPreDensity quarterPostDensity ∅) invSqChangePrior
          (mpsStoppingTime quarterPreDensity quarterPostDensity invSqChangePrior
            cardLeOneSlotFamily uniformCardLeOneMixingPMF ((1 - α) / α))) ∧
      Tendsto (fun α : ℝ ↦ condDetectionDelay Measure.count quarterPreDensity
        (multislotDensity quarterPreDensity quarterPostDensity ∅) invSqChangePrior
        (mpsStoppingTime quarterPreDensity quarterPostDensity invSqChangePrior
          cardLeOneSlotFamily uniformCardLeOneMixingPMF ((1 - α) / α)))
        (nhdsWithin 0 (Ioi 0)) (nhds ⊤) := by
  have htend : Tendsto (fun α : ℝ ↦ condDetectionDelay Measure.count quarterPreDensity
      (multislotDensity quarterPreDensity quarterPostDensity ∅) invSqChangePrior
      (mpsStoppingTime quarterPreDensity quarterPostDensity invSqChangePrior
        cardLeOneSlotFamily uniformCardLeOneMixingPMF ((1 - α) / α)))
      (nhdsWithin 0 (Ioi 0)) (nhds ⊤) := by
    have hrpow_top : Tendsto (fun α : ℝ ↦ α ^ (-(1 : ℝ) / 3)) (nhdsWithin 0 (Ioi 0)) atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_inv_nhdsGT_zero).congr'
        ((eventually_Ioo_nhdsGT zero_lt_one).mono fun α hα ↦ by
          dsimp only [Function.comp_def]
          rw [Real.inv_rpow hα.1.le, ← Real.rpow_neg hα.1.le]; congr 1; ring)
    have henn_top : Tendsto (fun α : ℝ ↦ ENNReal.ofReal ((3 / 8 : ℝ) *
        ((⌊α ^ (-(1 : ℝ) / 3)⌋₊ : ℝ) - 2))) (nhdsWithin 0 (Ioi 0)) (nhds ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hrpow_top)).atTop_add
          tendsto_const_nhds))
    exact tendsto_order.2 ⟨fun a ha ↦ by
      filter_upwards [eventually_Ioo_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8),
        henn_top.eventually (Ioi_mem_nhds ha)] with α hα hB
      exact hB.trans_le (emptySlotSet_condDetectionDelay_ge hα),
      fun _ ha ↦ (not_lt_of_ge le_top ha).elim⟩
  have hne_fg : ∀ i, quarterPreDensity i ≠ quarterPostDensity i := fun i h ↦ by
    have htrue := congrFun h true
    simp only [quarterPreDensity_apply, quarterPostDensity_apply, ↓reduceIte] at htrue
    norm_num at htrue
  have hkl0 : multislotKLDiv Measure.count quarterPreDensity quarterPostDensity ∅ = 0 := by
    rw [multislotKLDiv_eq_sum_mem (fun i ↦ (quarterPreDensity_isPosDensity i).isDensity) ∅]; simp
  exact ⟨cardLeOneSlotFamily_eq_filter, quarterPreDensity_isPosDensity,
    quarterPostDensity_isPosDensity, hne_fg,
    quarter_hasPosFiniteSecondMomentLLR.hasPosFiniteFirstMomentLLR
      fun i ↦ (quarterPostDensity_isPosDensity i).isDensity,
    quarter_hasPosFiniteSecondMomentLLR, invSqChangePrior_isChangePrior,
    invSqChangePrior_hasPriorTailRate_zero, invSqChangePrior_hasFinitePriorEntropy,
    uniformCardLeOneMixingPMF_isSlotMixingPMF, by simp [cardLeOneSlotFamily_def], by norm_num,
    hkl0, fun _ hα ↦ emptySlotSet_condDetectionDelay_ge hα, htend⟩

/-- Existential summary showing that allowing `S = ∅ ∈ 𝒮` violates the `0 < I_S + d` regime and
yields polynomial divergence of the MPS conditional detection delay to `⊤`. -/
theorem exists_emptySlotSet_not_multislot_optimal : ∃ (f g : Fin 1 → Bool → ℝ) (π : ℕ → ℝ) (d : ℝ)
      (𝒮 : Finset (Finset (Fin 1))) (p : Finset (Fin 1) → ℝ) (S : Finset (Fin 1)),
      (∀ i, IsPosDensity Measure.count (f i)) ∧ (∀ i, IsPosDensity Measure.count (g i)) ∧
      HasPosFiniteFirstMomentLLR Measure.count f g ∧ HasPosFiniteSecondMomentLLR Measure.count f g ∧
      IsChangePrior π ∧ HasPriorTailRate π d ∧ HasFinitePriorEntropy π ∧ IsSlotMixingPMF 𝒮 p ∧
      S ∈ 𝒮 ∧ 0 < p S ∧ multislotKLDiv Measure.count f g S = 0 ∧
      Tendsto (fun α : ℝ ↦ condDetectionDelay Measure.count f (multislotDensity f g S) π
        (mpsStoppingTime f g π 𝒮 p ((1 - α) / α))) (nhdsWithin 0 (Ioi 0)) (nhds ⊤) := by
  have h := emptySlotSet_not_multislot_optimal
  exact ⟨quarterPreDensity, quarterPostDensity, invSqChangePrior, 0, cardLeOneSlotFamily,
    uniformCardLeOneMixingPMF, ∅, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end EmptySlotSetCounterexample

end Papers.arxiv_2303_02826
