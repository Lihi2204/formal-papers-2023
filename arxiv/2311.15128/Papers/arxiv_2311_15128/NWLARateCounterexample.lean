module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.NWLA

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2311_15128.NWLAWald

/-!
# Heavy-Tailed `M₂ = ∞` Counterexample for Theorem IV.1

Explicit counterexample documenting why finite second moment `M₂ = E_1[(log(p₁/p₀))²] < ∞` is
essential for the second-order convergence rate `1 + O(|log α|^{-ρ})` of Theorem IV.1 in
`main.tex` (lines 818–853).

On a discrete measure space with heavy-tailed post-change log-likelihood ratio
`p₁(x_{k+1}) ∝ (k + 1)^{-9/4}` and `p₀(x_{k+1}) = p₁(x_{k+1}) exp(-(k + 1))`, we have
`0 < D(p₁ ‖ p₀) < ∞` while `M₂ = ∞`. Using the exact oracle estimator `T w _ = p₁` (so KL and
`L²` estimation risks are identically `0` of arbitrary polynomial order `β₁, β₂ > 0`), for every
window length `w ≥ 1` and all sufficiently large thresholds `b`,
`E_1[τ̄(b)] ≥ b / I + c₀ * b^{3/4}`, refuting `1 + O(|log α|^{-ρ})` whenever `1/4 < ρ`.

## Main declarations

* `Papers.arxiv_2311_15128.exists_nwla_rate_infinite_M2_counterexample`
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

section RateCounterexample

private noncomputable def natPt (k : ℕ) : ObsSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ))

private lemma natPt_injective : Function.Injective natPt := fun i j h ↦ by
  have h0 := congrArg (fun v : ObsSpace 1 ↦ v.ofLp 0) h
  dsimp only [natPt] at h0; simpa using h0

private noncomputable def natIdx (x : ObsSpace 1) : ℕ := (Int.floor (x.ofLp 0)).toNat

private lemma natIdx_natPt (k : ℕ) : natIdx (natPt k) = k := by
  dsimp only [natIdx, natPt]; simp

private lemma measurable_natIdx : Measurable natIdx := by
  have hc : Measurable fun x : ObsSpace 1 ↦ x.ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hfl : Measurable fun x : ObsSpace 1 ↦ Int.floor (x.ofLp 0) := by
    intro s _
    have heq : (fun x : ObsSpace 1 ↦ Int.floor (x.ofLp 0)) ⁻¹' s =
        ⋃ z ∈ s, {x : ObsSpace 1 | (z : ℝ) ≤ x.ofLp 0 ∧ x.ofLp 0 < (z : ℝ) + 1} := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hx ↦ ⟨Int.floor (x.ofLp 0), hx, Int.floor_le _, Int.lt_floor_add_one _⟩,
        fun ⟨z, hzs, h1, h2⟩ ↦ (Int.floor_eq_iff.mpr ⟨h1, h2⟩) ▸ hzs⟩
    rw [heq]
    exact MeasurableSet.biUnion s.to_countable fun z _ ↦
      (measurableSet_le measurable_const hc).inter (measurableSet_lt hc measurable_const)
  exact (measurable_of_countable Int.toNat).comp hfl

private lemma sigmaFinite_sumDirac :
    SigmaFinite (Measure.sum (fun k : ℕ ↦ Measure.dirac (natPt k))) := by
  refine ⟨⟨{
    set := fun n ↦ if n = 0 then (Set.range natPt)ᶜ else {natPt (n - 1)}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      split_ifs with hn
      · have hs : MeasurableSet (Set.range natPt)ᶜ :=
          (Set.countable_range natPt).measurableSet.compl
        rw [Measure.sum_apply _ hs]
        have hz : ∀ k, Measure.dirac (natPt k) (Set.range natPt)ᶜ = 0 := fun k ↦ by
          rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem]
          exact fun hc ↦ hc (Set.mem_range_self k)
        simp [hz]
      · have hs : MeasurableSet ({natPt (n - 1)} : Set (ObsSpace 1)) := measurableSet_singleton _
        rw [Measure.sum_apply _ hs]
        have hsing : ∀ k, Measure.dirac (natPt k) {natPt (n - 1)} =
            if k = n - 1 then (1 : ℝ≥0∞) else 0 := fun k ↦ by
          by_cases hk : k = n - 1
          · subst hk; simp
          · rw [Measure.dirac_apply' _ hs,
                Set.indicator_of_notMem (by simp [natPt_injective.ne hk]),
                ite_eq_right (fun h ↦ absurd h hk)]
        simp_rw [hsing, tsum_ite_eq]
        exact ENNReal.one_lt_top
    spanning := Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_cases hx : x ∈ Set.range natPt
      · obtain ⟨k, rfl⟩ := hx
        exact Set.mem_iUnion.mpr ⟨k + 1, by simp⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [hx]⟩ }⟩⟩

private lemma isProbDensity_of_natSeq {q : ℕ → ℝ} (hq_nn : ∀ k, 0 ≤ q k) (hq_sum : HasSum q 1) :
    let μ := Measure.sum (fun k : ℕ ↦ Measure.dirac (natPt k))
    let p : ObsSpace 1 → ℝ := fun x ↦ if x = natPt (natIdx x) then q (natIdx x) else 0
    IsProbDensity μ p ∧ ∀ k, p (natPt k) = q k := by
  intro μ p
  have hp_pt (k : ℕ) : p (natPt k) = q k := by simp [p, natIdx_natPt]
  have hpt_m : Measurable natPt := measurable_of_countable natPt
  have hp_m : Measurable p :=
    Measurable.ite (measurableSet_eq_fun measurable_id (hpt_m.comp measurable_natIdx))
      ((measurable_of_countable q).comp measurable_natIdx) measurable_const
  have hlin : ∫⁻ x, ENNReal.ofReal |p x| ∂μ = 1 := by
    rw [lintegral_sum_measure]
    have hdir (k : ℕ) : ∫⁻ x, ENNReal.ofReal |p x| ∂Measure.dirac (natPt k) =
        ENNReal.ofReal (q k) := by
      rw [lintegral_dirac, hp_pt k, abs_of_nonneg (hq_nn k)]
    simp_rw [hdir]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq_nn hq_sum.summable, hq_sum.tsum_eq, ENNReal.ofReal_one]
  have hp_fin : HasFiniteIntegral p μ := by
    change ∫⁻ x, ‖p x‖ₑ ∂μ < ⊤
    simp_rw [Real.eNorm_eq_ofReal_abs, hlin]; exact ENNReal.one_lt_top
  have hp_int : Integrable p μ := ⟨hp_m.aestronglyMeasurable, hp_fin⟩
  have hp_one : ∫ x, p x ∂μ = 1 := by
    rw [integral_sum_measure hp_int]
    simp_rw [integral_dirac, hp_pt]
    exact hq_sum.tsum_eq
  exact ⟨⟨hp_m, fun x ↦ by dsimp [p]; split_ifs <;> [exact hq_nn _; exact le_rfl],
    hp_int, hp_one⟩, hp_pt⟩

private lemma integrable_sumDirac_of_summable {f : ObsSpace 1 → ℝ} (hf : Measurable f)
    (hs : Summable fun k ↦ |f (natPt k)|) :
    let μ := Measure.sum (fun k : ℕ ↦ Measure.dirac (natPt k))
    Integrable f μ ∧ ∫ x, f x ∂μ = ∑' k, f (natPt k) := by
  intro μ
  have hlin : ∫⁻ x, ENNReal.ofReal |f x| ∂μ < ⊤ := by
    rw [lintegral_sum_measure]
    have hdir (k : ℕ) : ∫⁻ x, ENNReal.ofReal |f x| ∂Measure.dirac (natPt k) =
        ENNReal.ofReal |f (natPt k)| := by rw [lintegral_dirac]
    simp_rw [hdir]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  have hf_fin : HasFiniteIntegral f μ := by
    change ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤
    simpa only [Real.eNorm_eq_ofReal_abs] using hlin
  have hint : Integrable f μ := ⟨hf.aestronglyMeasurable, hf_fin⟩
  refine ⟨hint, (integral_sum_measure hint).trans ?_⟩
  simp_rw [integral_dirac]

private lemma ae_range_natPt_of_isProbDensity {p : ObsSpace 1 → ℝ}
    (_hp : IsProbDensity (Measure.sum (fun k : ℕ ↦ Measure.dirac (natPt k))) p) :
    ∀ᵐ x ∂densityMeasure (Measure.sum (fun k : ℕ ↦ Measure.dirac (natPt k))) p,
      x ∈ Set.range natPt := by
  have hs : MeasurableSet (Set.range natPt)ᶜ :=
    (Set.countable_range natPt).measurableSet.compl
  rw [ae_iff, show {a : ObsSpace 1 | ¬ a ∈ Set.range natPt} = (Set.range natPt)ᶜ from rfl,
    densityMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_sum_measure]
  have hzero (k : ℕ) : ∫⁻ x, (Set.range natPt)ᶜ.indicator (fun y ↦ ENNReal.ofReal (p y)) x
      ∂Measure.dirac (natPt k) = 0 := by
    rw [lintegral_dirac, Set.indicator_of_notMem (notMem_compl_iff.mpr (Set.mem_range_self k))]
  simp [hzero]

private lemma cusp_max_nwlaStat_eq {p₀ p₁ : ObsSpace 1 → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ}
    (hT_eq : ∀ w s, T w s = p₁) {w : ℕ} (k : ℕ) {ω : TrajSpace 1}
    (hp1 : ∀ m, 0 < p₁ (ω m)) (hp0 : ∀ m, 0 < p₀ (ω m)) :
    let φ : ObsSpace 1 → ℝ := fun x ↦ Real.log (p₁ x / p₀ x)
    let U : ℕ → ℝ := fun j ↦ ∑ r ∈ Finset.range j, φ (ω (w + r))
    let M : ℕ → ℝ := fun j ↦ (Finset.range (j + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩ (fun r ↦ -U r)
    max (nwlaStat p₀ T w (w + k) ω) 0 = ((U k + M k : ℝ) : EReal) ∧
      (∀ s, nwlaStat p₀ T w (w + s) ω ≤ ((U s + M s : ℝ) : EReal)) := by
  intro φ U M
  have hmax_step : ∀ j, max (nwlaStat p₀ T w (w + j) ω) 0 = ((U j + M j : ℝ) : EReal) := by
    intro j
    induction j with
    | zero =>
      rw [add_zero, nwlaStat_of_le p₀ T le_rfl, max_self]
      simp [U, M]
    | succ j ih =>
      rw [show w + (j + 1) = (w + j) + 1 by omega, nwlaStat_succ_of_gt p₀ T (by omega), ih,
        nwlaErealIncrement_apply, windowEstimate_apply, hT_eq, seqObs_succ,
        erealLogRatio_of_pos (hp1 (w + j)) (hp0 (w + j)), ← EReal.coe_add]
      have hcoe_max (a b : ℝ) : max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) :=
        EReal.coe_strictMono.monotone.map_max.symm
      rw [← EReal.coe_zero, hcoe_max, EReal.coe_eq_coe_iff]
      have hU : U j + Real.log (p₁ (ω (w + j)) / p₀ (ω (w + j))) = U (j + 1) :=
        (Finset.sum_range_succ _ j).symm
      have hM : M (j + 1) = max (M j) (-U (j + 1)) := by
        dsimp only [M]
        refine le_antisymm (Finset.sup'_le _ _ fun r hr ↦ ?_) (max_le
          (Finset.sup'_le _ _ fun r hr ↦ Finset.le_sup' (fun s ↦ -U s)
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))))
          (Finset.le_sup' (fun s ↦ -U s) (Finset.mem_range.mpr (Nat.lt_succ_self (j + 1)))))
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) with hlt | rfl
        · exact le_max_of_le_left (Finset.le_sup' (fun s ↦ -U s) (Finset.mem_range.mpr hlt))
        · exact le_max_right _ _
      have hUM : U j + M j + Real.log (p₁ (ω (w + j)) / p₀ (ω (w + j))) = U (j + 1) + M j := by
        linarith [hU]
      rw [hUM, hM]
      rcases le_total (U (j + 1) + M j) 0 with h | h
      · rw [max_eq_right h, max_eq_right (by linarith : M j ≤ -U (j + 1))]; ring
      · rw [max_eq_left h, max_eq_left (by linarith : -U (j + 1) ≤ M j)]
  exact ⟨hmax_step k, fun s ↦ (le_max_left _ 0).trans_eq (hmax_step s)⟩

private lemma partialSum_seqShift_id {μ : Measure (ObsSpace 1)} {p₁ : ObsSpace 1 → ℝ}
    (hp₁ : IsProbDensity μ p₁) {φ : ObsSpace 1 → ℝ} (hφ : Measurable φ)
    (hφ_int : Integrable (fun ω : TrajSpace 1 ↦ φ (ω 0)) (iidSeqMeasure μ p₁))
    {τ : TrajSpace 1 → WithTop ℕ} (hτ_st : IsStoppingTime (obsFiltration 1) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₁ ≠ ⊤) :
    Integrable (fun ω ↦ stoppedValue (partialSumProcess (fun k ω' ↦ φ (ω' k))) τ ω)
      (iidSeqMeasure μ p₁) ∧
    ∫ ω, stoppedValue (partialSumProcess (fun k ω' ↦ φ (ω' k))) τ ω ∂iidSeqMeasure μ p₁ =
      (∫ ω, φ (ω 0) ∂iidSeqMeasure μ p₁) *
        (∫⁻ ω, ENat.toENNReal (τ ω) ∂iidSeqMeasure μ p₁).toReal := by
  let P₁ := iidSeqMeasure μ p₁; let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  let X : ℕ → TrajSpace 1 → ℝ := fun k ω ↦ φ (ω k)
  have hsm (k : ℕ) := (hφ.comp (measurable_eval_obsFiltration
    (Nat.lt_succ_self k))).stronglyMeasurable
  have hind (k : ℕ) :
      Indep (obsFiltration 1 k) (MeasurableSpace.comap (X k) inferInstance) P₁ := by
    rw [show X k = (fun ω : TrajSpace 1 ↦ φ (ω 0)) ∘ seqShift k from rfl,
      ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_right (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ k)
      (MeasurableSpace.comap_mono (hφ.comp (measurable_pi_apply 0)).comap_le)
  have hid (k : ℕ) : IdentDistrib (X k) (X 0) P₁ P₁ := IdentDistrib.comp
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [map_eval_iidSeqMeasure hp₁ k, map_eval_iidSeqMeasure hp₁ 0]⟩ hφ
  exact ⟨integrable_stoppedValue_partialSumProcess_of_indep hsm hind hid hφ_int hτ_st hτ_int,
    integral_stoppedValue_partialSumProcess_of_indep hsm hind hid hφ_int hτ_st hτ_int⟩

private lemma lintegral_toENNReal_eq_tsum_traj {P : Measure (TrajSpace 1)}
    {τ : TrajSpace 1 → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P =
      ∑' j : ℕ, P {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
  have hpoint (ω : TrajSpace 1) : ENat.toENNReal (τ ω) =
      ∑' j : ℕ, ({ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : TrajSpace 1 → ℝ≥0∞)
        ω := by
    cases h : τ ω with
    | top =>
      have hmem (j : ℕ) : ω ∈ {ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} := by
        simp only [mem_ofPred_eq, h, le_top]
      simp_rw [indicator_of_mem (hmem _), Pi.one_apply]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    | coe n =>
      have hiff (j : ℕ) : ω ∈ {ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'} ↔ j < n := by
        simp only [mem_ofPred_eq, h]
        change ((j + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) ↔ j < n
        rw [Nat.cast_le]; omega
      have hterm (j : ℕ) :
          ({ω' | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : TrajSpace 1 → ℝ≥0∞) ω =
            if j < n then 1 else 0 := by
        split_ifs with hj
        · exact indicator_of_mem ((hiff j).mpr hj) _
        · exact indicator_of_notMem (mt (hiff j).mp hj) _
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦
        ite_eq_right_iff.mpr fun hjlt ↦ absurd (Finset.mem_range.mpr hjlt) hj,
        Finset.sum_boole, Finset.filter_true_of_mem fun j hj ↦ Finset.mem_range.mp hj,
        Finset.card_range]
      exact (ENat.toENNReal_coe n).symm
  simp_rw [hpoint]
  exact (lintegral_tsum fun j ↦
    (measurable_const.indicator (measurableSet_le measurable_const hτ)).aemeasurable).trans
    (tsum_congr fun j ↦ lintegral_indicator_one (measurableSet_le measurable_const hτ))

private lemma tsum_ennreal_add_nat (f : ℕ → ℝ≥0∞) (w : ℕ) :
    ∑' n : ℕ, f n = ∑ j ∈ Finset.range w, f j + ∑' k : ℕ, f (w + k) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_range_succ, add_assoc, ih]
    congr 1
    rw [tsum_eq_zero_add' (f := fun k ↦ f (w + k)) CompleteLattice.summable, add_zero]
    exact congrArg (f w + ·) (tsum_congr fun k ↦ congrArg f (by omega))

/-- **Counterexample to Theorem IV.1 when `M₂ = ∞`**: on a discrete
measure space with heavy-tailed post-change log-likelihood ratio (`p₁(pt (k+1)) ∝ (k+1)^{-9/4}`,
`p₀(pt (k+1)) = p₁(pt (k+1)) * exp(-(k+1))`), we have `0 < D(p₁ ‖ p₀) < ∞` and `M₂ = ∞`.
The exact oracle estimator `T w _ = p₁` satisfies `SatisfiesWindowKLBound` and
`SatisfiesWindowMomentTwoBound` for every `β₁, β₂ > 0`, yet for every `w ≥ 1` and all large `b`,
`E_1[τ̄(b)] ≥ b / I + c₀ * b^{3/4}`, violating `O(|log α|^{-ρ})` whenever `1/4 < ρ`. -/
theorem exists_nwla_rate_infinite_M2_counterexample :
    ∃ (μ : Measure (ObsSpace 1)) (p₀ p₁ : ObsSpace 1 → ℝ)
      (T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ),
      SigmaFinite μ ∧
      IsProbDensity μ p₀ ∧
      IsProbDensity μ p₁ ∧
      densityKLDiv μ p₁ p₀ ≠ ⊤ ∧
      0 < (densityKLDiv μ p₁ p₀).toReal ∧
      ¬ Integrable (fun x ↦ (Real.log (p₁ x / p₀ x)) ^ 2) (densityMeasure μ p₁) ∧
      IsLOODensityEstimator μ T ∧
      (∀ C₁ β₁ : ℝ, 0 ≤ C₁ → SatisfiesWindowKLBound μ p₁ T C₁ β₁) ∧
      (∀ C₂ β₂ : ℝ, 0 ≤ C₂ → SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂) ∧
      (∀ w, 1 ≤ w → nwlaMeanDrift μ p₀ p₁ T w = (densityKLDiv μ p₁ p₀).toReal) ∧
      (∃ c₀ > 0, ∃ B₀ : ℝ, ∀ (w : ℕ), 1 ≤ w → ∀ b ≥ B₀,
        ENNReal.ofReal (b / (densityKLDiv μ p₁ p₀).toReal + c₀ * b ^ (3 / 4 : ℝ)) ≤
          ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂iidSeqMeasure μ p₁) ∧
      ∀ (C κ β₁ : ℝ), 0 < β₁ → κ ∈ Set.Ioo (0 : ℝ) 1 → 1 / 4 < min (κ * β₁) (1 - κ) →
        ¬ ∀ᶠ α in 𝓝[>] (0 : ℝ),
          (wadd μ p₀ p₁
            (nwlaStoppingTime p₀ T (Nat.floor (|Real.log α| ^ κ)) |Real.log α|)).toReal ≤
            (|Real.log α| / (densityKLDiv μ p₁ p₀).toReal) *
              (1 + C * |Real.log α| ^ (-min (κ * β₁) (1 - κ))) := by
  let μ : Measure (ObsSpace 1) := Measure.sum (fun k : ℕ ↦ Measure.dirac (natPt k))
  let _ := sigmaFinite_sumDirac
  let a : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-(9 / 4 : ℝ))
  have ha_pos (k : ℕ) : 0 < a k := by positivity
  have ha_sum : Summable a := by
    have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (9 / 4 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have h1 := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (9 / 4 : ℝ))⁻¹) 1).mpr h0
    refine h1.congr fun k ↦ ?_
    dsimp only [a]; rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  let Z : ℝ := ∑' k, a k
  have hZ_ge1 : 1 ≤ Z := by
    rw [show (1 : ℝ) = a 0 by simp [a]]
    exact ha_sum.le_tsum 0 fun k _ ↦ (ha_pos k).le
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge1
  let q₁ : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else (1 / (2 * Z)) * a (k - 1)
  have hq₁_pos (k : ℕ) : 0 < q₁ k := by
    dsimp only [q₁]; split_ifs with hk
    · norm_num
    · exact mul_pos (by positivity) (ha_pos _)
  have hq₁_tail_sum : HasSum (fun k ↦ q₁ (k + 1)) (1 / 2) := by
    have h1 : HasSum (fun k ↦ (1 / (2 * Z)) * a k) ((1 / (2 * Z)) * Z) :=
      ha_sum.hasSum.mul_left (1 / (2 * Z))
    have heq : (1 / (2 * Z)) * Z = 1 / 2 := by field_simp [hZ_pos.ne']
    rw [heq] at h1
    exact h1.congr_fun fun k ↦ by dsimp only [q₁]; simp
  have hq₁_sum : HasSum q₁ 1 :=
    (hasSum_nat_add_iff' (f := q₁) 1).mp (by
      simpa only [Finset.sum_range_one, q₁, ↓reduceIte, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        using hq₁_tail_sum)
  let q₀_tail : ℕ → ℝ := fun k ↦ q₁ (k + 1) * Real.exp (-((k + 1 : ℕ) : ℝ))
  have hq₀_tail_le (k : ℕ) : 0 < q₀_tail k ∧ q₀_tail k ≤ (1 / 2) * q₁ (k + 1) := by
    refine ⟨mul_pos (hq₁_pos _) (Real.exp_pos _), ?_⟩
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_le : Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h1k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact (inv_anti₀ (by norm_num) (hexp1.trans (Real.exp_le_exp.mpr h1k))).trans (by norm_num)
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hexp_le (hq₁_pos _).le
  have hq₀_tail_summable : Summable q₀_tail :=
    Summable.of_nonneg_of_le (fun k ↦ (hq₀_tail_le k).1.le) (fun k ↦ (hq₀_tail_le k).2)
      (hq₁_tail_sum.summable.mul_left _)
  let S₀ : ℝ := ∑' k, q₀_tail k
  have hS₀_pos : 0 < S₀ :=
    lt_of_lt_of_le (hq₀_tail_le 0).1
      (hq₀_tail_summable.le_tsum 0 fun k _ ↦ (hq₀_tail_le k).1.le)
  have hS₀_le : S₀ ≤ 1 / 4 := by
    have h1 := hq₀_tail_summable.tsum_le_tsum (fun k ↦ (hq₀_tail_le k).2)
      (hq₁_tail_sum.summable.mul_left _)
    rw [tsum_mul_left, hq₁_tail_sum.tsum_eq] at h1
    linarith
  let q₀ : ℕ → ℝ := fun k ↦ if k = 0 then 1 - S₀ else q₀_tail (k - 1)
  have hq₀_pos (k : ℕ) : 0 < q₀ k := by
    dsimp only [q₀]; split_ifs
    · linarith
    · exact (hq₀_tail_le _).1
  have hq₀_sum : HasSum q₀ 1 :=
    (hasSum_nat_add_iff' (f := q₀) 1).mp (by
      have hs' : HasSum (fun n ↦ q₀ (n + 1)) S₀ := by simpa [q₀] using hq₀_tail_summable.hasSum
      have hsub : 1 - ∑ i ∈ Finset.range 1, q₀ i = S₀ := by
        rw [Finset.sum_range_one]; dsimp only [q₀]; simp
      exact hsub ▸ hs')
  let p₀ : ObsSpace 1 → ℝ := fun x ↦ if x = natPt (natIdx x) then q₀ (natIdx x) else 0
  let p₁ : ObsSpace 1 → ℝ := fun x ↦ if x = natPt (natIdx x) then q₁ (natIdx x) else 0
  obtain ⟨hp₀, hp₀_pt'⟩ := isProbDensity_of_natSeq (fun k ↦ (hq₀_pos k).le) hq₀_sum
  obtain ⟨hp₁, hp₁_pt'⟩ := isProbDensity_of_natSeq (fun k ↦ (hq₁_pos k).le) hq₁_sum
  have hp₀_pt (k : ℕ) : p₀ (natPt k) = q₀ k := hp₀_pt' k
  have hp₁_pt (k : ℕ) : p₁ (natPt k) = q₁ k := hp₁_pt' k
  let _ := hp₀.isProbabilityMeasure_densityMeasure
  let _ := hp₁.isProbabilityMeasure_densityMeasure
  have hac : densityMeasure μ p₁ ≪ densityMeasure μ p₀ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    rw [densityMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_sum_measure] at hA0 ⊢
    have h0 (k : ℕ) : ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal (p₀ y)) x
        ∂Measure.dirac (natPt k) = A.indicator (fun y ↦ ENNReal.ofReal (p₀ y)) (natPt k) := by
      rw [lintegral_dirac]
    have h1 (k : ℕ) : ∫⁻ x, A.indicator (fun y ↦ ENNReal.ofReal (p₁ y)) x
        ∂Measure.dirac (natPt k) = A.indicator (fun y ↦ ENNReal.ofReal (p₁ y)) (natPt k) := by
      rw [lintegral_dirac]
    simp_rw [h0] at hA0; simp_rw [h1] at ⊢
    rw [tsum_eq_zero_iff] at hA0 ⊢
    intro k
    by_cases hk : natPt k ∈ A
    · have hk0 := hA0 k
      rw [Set.indicator_of_mem hk, hp₀_pt k] at hk0
      exact absurd hk0 (ENNReal.ofReal_pos.mpr (hq₀_pos k)).ne'
    · rw [Set.indicator_of_notMem hk]
  let φ : ObsSpace 1 → ℝ := fun x ↦ Real.log (p₁ x / p₀ x)
  have hφ_m : Measurable φ := Real.measurable_log.comp (hp₁.measurable.div hp₀.measurable)
  have hφ_succ (k : ℕ) : φ (natPt (k + 1)) = ((k + 1 : ℕ) : ℝ) := by
    dsimp only [φ]; rw [hp₁_pt, hp₀_pt]
    have hdiv : q₁ (k + 1) / q₀ (k + 1) = Real.exp ((k + 1 : ℕ) : ℝ) := by
      dsimp only [q₀, q₀_tail]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [div_mul_cancel_left₀ (hq₁_pos _).ne', Real.exp_neg, inv_inv]
    rw [hdiv, Real.log_exp]
  have hq₁_φ_sum : Summable fun k ↦ |p₁ (natPt k) * φ (natPt k)| := by
    rw [← summable_nat_add_iff 1]
    have hs54 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
      have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      refine ((summable_nat_add_iff 1).mpr h0).congr fun k ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
    refine (hs54.mul_left (1 / (2 * Z))).congr fun k ↦ ?_
    rw [hp₁_pt, hφ_succ]
    have hval : q₁ (k + 1) * ((k + 1 : ℕ) : ℝ) =
        (1 / (2 * Z)) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
      dsimp only [q₁, a]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [mul_assoc]
      congr 1
      nth_rw 2 [← Real.rpow_one ((k + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add hkpos]
      congr 1; norm_num
    rw [hval, abs_of_nonneg (by positivity)]
  have hp₁φ_int_μ := integrable_sumDirac_of_summable (hp₁.measurable.mul hφ_m) hq₁_φ_sum
  have hφ_int_ν₁ : Integrable φ (densityMeasure μ p₁) :=
    (integrable_densityMeasure_iff hp₁).mpr hp₁φ_int_μ.1
  have hlog_ae : φ =ᵐ[densityMeasure μ p₁]
      llr (densityMeasure μ p₁) (densityMeasure μ p₀) := by
    have hp_rn := densityMeasure_absolutelyContinuous μ p₁ |>.ae_le
      (Measure.rnDeriv_withDensity μ hp₁.measurable.ennreal_ofReal)
    have hq_rn := densityMeasure_absolutelyContinuous μ p₁ |>.ae_le
      (Measure.rnDeriv_withDensity μ hp₀.measurable.ennreal_ofReal)
    have hmul := densityMeasure_absolutelyContinuous μ p₁ |>.ae_le
      (Measure.rnDeriv_mul_rnDeriv (κ := μ) hac)
    filter_upwards [ae_range_natPt_of_isProbDensity hp₁, hmul, hp_rn, hq_rn] with
      x ⟨k, hk⟩ hmulx hpx hqx
    subst hk
    have hp1k : 0 < p₁ (natPt k) := hp₁_pt k ▸ hq₁_pos k
    have hp0k : 0 < p₀ (natPt k) := hp₀_pt k ▸ hq₀_pos k
    change (densityMeasure μ p₁).rnDeriv (densityMeasure μ p₀) (natPt k) *
      (densityMeasure μ p₀).rnDeriv μ (natPt k) =
      (densityMeasure μ p₁).rnDeriv μ (natPt k) at hmulx
    rw [show (densityMeasure μ p₀).rnDeriv μ (natPt k) = ENNReal.ofReal (p₀ (natPt k)) from hqx,
      show (densityMeasure μ p₁).rnDeriv μ (natPt k) = ENNReal.ofReal (p₁ (natPt k)) from hpx,
      mul_comm] at hmulx
    have hrn : (densityMeasure μ p₁).rnDeriv (densityMeasure μ p₀) (natPt k) =
        ENNReal.ofReal (p₁ (natPt k) / p₀ (natPt k)) := by
      rw [ENNReal.ofReal_div_of_pos hp0k,
        ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hp0k).ne' ENNReal.ofReal_ne_top]
      exact hmulx
    rw [llr_def]; dsimp only [φ]; rw [hrn, ENNReal.toReal_ofReal (div_pos hp1k hp0k).le]
  have hI_fin : densityKLDiv μ p₁ p₀ ≠ ⊤ := by
    rw [densityKLDiv_def, InformationTheory.klDiv_ne_top_iff]
    exact ⟨hac, hφ_int_ν₁.congr hlog_ae⟩
  let I : ℝ := (densityKLDiv μ p₁ p₀).toReal
  have hI_eq : I = ∑' k, q₁ k * φ (natPt k) := by
    dsimp only [I]
    rw [(toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin).2, integral_densityMeasure hp₁]
    have heq_mul : (fun x ↦ p₁ x • φ x) = (hp₁.measurable.mul hφ_m |> fun _ ↦ p₁ * φ) := rfl
    change ∫ x, (p₁ * φ) x ∂μ = _
    rw [hp₁φ_int_μ.2]
    refine tsum_congr fun k ↦ ?_; exact congrArg (· * φ (natPt k)) (hp₁_pt k)
  have hI_pos : 0 < I := by
    let g : ℕ → ℝ := fun k ↦ q₁ k * φ (natPt k) + q₀ k - q₁ k
    have hg_nn (k : ℕ) : 0 ≤ g k := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq₀_pos k) (hq₁_pos k))
      have hmul := mul_le_mul_of_nonneg_left hlog (hq₁_pos k).le
      have hphi : φ (natPt k) = -Real.log (q₀ k / q₁ k) := by
        dsimp only [φ]; rw [hp₁_pt, hp₀_pt, ← Real.log_inv, inv_div]
      have heq : q₁ k * (q₀ k / q₁ k - 1) = q₀ k - q₁ k := by
        rw [mul_sub, mul_div_cancel₀ _ (hq₁_pos k).ne', mul_one]
      rw [heq] at hmul; dsimp only [g]; rw [hphi]; linarith
    have hg_sum : HasSum g I := by
      have h1 : HasSum (fun k ↦ q₁ k * φ (natPt k)) I := by
        rw [hI_eq]
        exact (hq₁_φ_sum.of_abs.congr fun k ↦ congrArg (· * φ (natPt k)) (hp₁_pt k)).hasSum
      simpa only [g, add_sub_assoc, sub_self, add_zero] using h1.add (hq₀_sum.sub hq₁_sum)
    have hg1 : 0 < g 1 := by
      have heq : g 1 = q₀ 1 := by dsimp only [g]; rw [hφ_succ 0]; simp
      rw [heq]; exact hq₀_pos 1
    exact lt_of_lt_of_le hg1
      ((hg_sum.summable.le_tsum 1 fun k _ ↦ hg_nn k).trans_eq hg_sum.tsum_eq)
  have hM2_not_int : ¬ Integrable (fun x ↦ (φ x) ^ 2) (densityMeasure μ p₁) := by
    intro hsq_int
    have hμ_int := (integrable_densityMeasure_iff hp₁).mp hsq_int
    have hlin : ∫⁻ x, ENNReal.ofReal (p₁ x * (φ x) ^ 2) ∂μ < ⊤ := by
      have heq : (fun x ↦ ENNReal.ofReal (p₁ x * (φ x) ^ 2)) = fun x ↦ ‖p₁ x * (φ x) ^ 2‖ₑ :=
        funext fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hp₁.nonneg x) (sq_nonneg _))]
      rw [heq]; exact hμ_int.hasFiniteIntegral
    rw [lintegral_sum_measure] at hlin
    have hsum_enn : ∑' k : ℕ, ENNReal.ofReal (q₁ k * (φ (natPt k)) ^ 2) < ⊤ := by
      refine hlin.trans_eq' (tsum_congr fun k ↦ ?_)
      rw [lintegral_dirac, hp₁_pt k]
    have hsum_real : Summable fun k : ℕ ↦ q₁ k * (φ (natPt k)) ^ 2 := by
      refine summable_of_sum_le (c := (∑' k : ℕ, ENNReal.ofReal (q₁ k * (φ (natPt k)) ^ 2)).toReal)
        (fun k ↦ mul_nonneg (hq₁_pos k).le (sq_nonneg _)) fun s ↦ ?_
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hq₁_pos k).le (sq_nonneg _)),
        ENNReal.ofReal_toReal hsum_enn.ne]
      exact sum_le_tsum s
    have hsum_shift := (summable_nat_add_iff 1).mpr hsum_real
    have hdiv_sum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) =
          fun k ↦ (2 * Z) * (q₁ (k + 1) * (φ (natPt (k + 1))) ^ 2) := by
        ext k
        rw [hφ_succ k]
        dsimp only [q₁, a]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hcancel : 2 * Z * (1 / (2 * Z) * ((k + 1 : ℕ) : ℝ) ^ (-(9 / 4 : ℝ)) *
            ((k + 1 : ℕ) : ℝ) ^ 2) =
            ((k + 1 : ℕ) : ℝ) ^ (-(9 / 4 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp [hZ_pos.ne']
        rw [hcancel, ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hkpos]
        congr 1; norm_num
      rw [heq]; exact hsum_shift.mul_left (2 * Z)
    have hnsum := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) 1).mp
      (hdiv_sum.congr fun k ↦ by
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)])
    exact Real.summable_nat_rpow_inv.mp hnsum |>.not_ge (by norm_num)
  let T : (w : ℕ) → (Fin w → ObsSpace 1) → ObsSpace 1 → ℝ := fun _ _ ↦ p₁
  have hT : IsLOODensityEstimator μ T := fun _ _ ↦
    ⟨hp₁.measurable.comp measurable_snd, fun _ ↦ hp₁⟩
  have hKL_bound : ∀ C₁ β₁ : ℝ, 0 ≤ C₁ → SatisfiesWindowKLBound μ p₁ T C₁ β₁ := by
    intro C₁ β₁ _
    rw [satisfiesWindowKLBound_iff]
    refine Eventually.of_forall fun w n _ ↦ ?_
    have hkl0 : klLoss μ p₁ T w n = 0 := by
      rw [klLoss_def]
      have hwin : ∀ ω, windowEstimate T w n ω = p₁ := fun _ ↦ rfl
      simp_rw [hwin]
      rw [hp₁.densityKLDiv_self, lintegral_zero]
    rw [hkl0]; exact bot_le
  have hM2_bound : ∀ C₂ β₂ : ℝ, 0 ≤ C₂ → SatisfiesWindowMomentTwoBound μ p₁ T C₂ β₂ := by
    intro C₂ β₂ _
    rw [satisfiesWindowMomentTwoBound_iff]
    refine Eventually.of_forall fun w n _ ↦ ⟨?_, ?_⟩
    · have hp1_ae := ae_pos_of_isProbDensity hp₁
      rw [← map_seqObs_iidSeqMeasure hp₁ n] at hp1_ae
      exact (ae_map_iff (measurable_seqObs 1 n).aemeasurable
        (measurableSet_Ioi.preimage hp₁.measurable)).mp hp1_ae
    · have hzero : (fun ω : TrajSpace 1 ↦
          ENNReal.ofReal ((Real.log (p₁ (seqObs 1 n ω) /
            windowEstimate T w n ω (seqObs 1 n ω))) ^ 2)) = fun _ ↦ 0 := by
        ext ω
        have hwin : windowEstimate T w n ω = p₁ := rfl
        rw [hwin]
        by_cases hpz : p₁ (seqObs 1 n ω) = 0
        · simp [hpz]
        · simp [div_self hpz]
      rw [hzero, lintegral_zero]; exact bot_le
  have hdrift_eq : ∀ w, 1 ≤ w → nwlaMeanDrift μ p₀ p₁ T w = I := by
    intro w _
    rw [nwlaMeanDrift_def]
    have heq : (fun ω : TrajSpace 1 ↦ nwlaIncrement p₀ T w (w + 1) ω) =
        fun ω ↦ φ (seqObs 1 (w + 1) ω) := by
      ext ω; rw [nwlaIncrement_apply]; rfl
    have hmap := integral_map (μ := iidSeqMeasure μ p₁)
      (measurable_seqObs 1 (w + 1)).aemeasurable hφ_m.aestronglyMeasurable
    rw [map_seqObs_iidSeqMeasure hp₁ (w + 1)] at hmap
    rw [heq, ← hmap]
    exact (toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin).2.symm
  let P₁ := iidSeqMeasure μ p₁
  let _ := hp₁.isProbabilityMeasure_iidSeqMeasure
  have hae_range : ∀ᵐ ω ∂P₁, ∀ m : ℕ, ω m ∈ Set.range natPt := by
    rw [ae_all_iff]; intro m
    have hm : MeasurableSet (Set.range natPt) := (Set.countable_range natPt).measurableSet
    rw [← ae_map_iff (measurable_pi_apply m).aemeasurable hm, map_eval_iidSeqMeasure hp₁ m]
    exact ae_range_natPt_of_isProbDensity hp₁
  have hφ_seq0_int : Integrable (fun ω : TrajSpace 1 ↦ φ (ω 0)) P₁ := by
    change Integrable (φ ∘ fun ω : TrajSpace 1 ↦ ω 0) P₁
    rw [← integrable_map_measure hφ_m.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable,
      map_eval_iidSeqMeasure hp₁ 0]
    exact hφ_int_ν₁
  have hφ_seq0_exp : ∫ ω : TrajSpace 1, φ (ω 0) ∂P₁ = I := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hφ_m.aestronglyMeasurable,
      map_eval_iidSeqMeasure hp₁ 0]
    exact (toReal_densityKLDiv_eq_integral hp₁ hp₀ hI_fin).2.symm
  let r_mgf : ℝ := 199 / 200
  have hr_step : ∫⁻ ω : TrajSpace 1, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * φ (ω 0))) ∂P₁ ≤
      ENNReal.ofReal r_mgf := by
    have hm_exp : Measurable fun x : ObsSpace 1 ↦
        ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * φ x)) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hφ_m)).ennreal_ofReal
    rw [← lintegral_map hm_exp (measurable_pi_apply 0), map_eval_iidSeqMeasure hp₁ 0,
      lintegral_densityMeasure hp₁.measurable hm_exp, lintegral_sum_measure]
    have hdir (k : ℕ) :
        ∫⁻ x, ENNReal.ofReal (p₁ x) * ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * φ x))
          ∂Measure.dirac (natPt k) =
        ENNReal.ofReal (q₁ k * Real.exp (-(1 / 4 : ℝ) * φ (natPt k))) := by
      rw [lintegral_dirac, hp₁_pt k, ← ENNReal.ofReal_mul (hq₁_pos k).le]
    rw [tsum_congr hdir]
    have hterm_val (k : ℕ) : q₁ k * Real.exp (-(1 / 4 : ℝ) * φ (natPt k)) =
        (q₁ k) ^ (3 / 4 : ℝ) * (q₀ k) ^ (1 / 4 : ℝ) := by
      have hr : Real.exp (-(1 / 4 : ℝ) * φ (natPt k)) =
          (q₀ k / q₁ k) ^ (1 / 4 : ℝ) := by
        dsimp only [φ]
        rw [hp₁_pt k, hp₀_pt k, Real.rpow_def_of_pos (div_pos (hq₀_pos k) (hq₁_pos k)),
          ← inv_div (q₀ k) (q₁ k), Real.log_inv]
        ring_nf
      rw [hr, Real.div_rpow (hq₀_pos k).le (hq₁_pos k).le]
      have h1 : q₁ k * ((q₀ k) ^ (1 / 4 : ℝ) / (q₁ k) ^ (1 / 4 : ℝ)) =
          (q₁ k / (q₁ k) ^ (1 / 4 : ℝ)) * (q₀ k) ^ (1 / 4 : ℝ) := by ring
      rw [h1]
      congr 1
      nth_rw 1 [← Real.rpow_one (q₁ k)]
      rw [← Real.rpow_sub (hq₁_pos k)]
      congr 1; norm_num
    have h0_le : q₁ 0 * Real.exp (-(1 / 4 : ℝ) * φ (natPt 0)) ≤ 119 / 200 := by
      rw [hterm_val 0]
      have h2_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 119 / 100 := by
        have h4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (119 / 100 : ℝ) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
      have hq1_0 : (q₁ 0) ^ (3 / 4 : ℝ) = (1 / 2) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
        have heq : q₁ 0 = 1 / 2 := rfl
        rw [heq, show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.rpow_sub (by norm_num),
          Real.rpow_one, one_div, Real.inv_rpow zero_le_two, div_inv_eq_mul]
      have hq0_le : (q₀ 0) ^ (1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one (hq₀_pos 0).le (by dsimp only [q₀]; simp; linarith) (by norm_num)
      calc (q₁ 0) ^ (3 / 4 : ℝ) * (q₀ 0) ^ (1 / 4 : ℝ)
          ≤ ((1 / 2) * (2 : ℝ) ^ (1 / 4 : ℝ)) * 1 := by
            rw [hq1_0]; exact mul_le_mul_of_nonneg_left hq0_le (by positivity)
        _ ≤ (1 / 2) * (119 / 100) := by linarith
        _ = 119 / 200 := by norm_num
    have hsucc_le (k : ℕ) : q₁ (k + 1) * Real.exp (-(1 / 4 : ℝ) * φ (natPt (k + 1))) ≤
        (4 / 5 : ℝ) * q₁ (k + 1) := by
      rw [hφ_succ k]
      have hexp : Real.exp (-(1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 4 / 5 := by
        have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        have h2 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) := by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith
        rw [show -(1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) = -((1 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)) by ring,
          Real.exp_neg]
        exact (inv_anti₀ (by norm_num) (h1.trans (Real.exp_le_exp.mpr h2))).trans (by norm_num)
      rw [mul_comm (4 / 5 : ℝ)]
      exact mul_le_mul_of_nonneg_left hexp (hq₁_pos _).le
    have htail_enn :
        ∑' k : ℕ, ENNReal.ofReal (q₁ (k + 1) * Real.exp (-(1 / 4 : ℝ) * φ (natPt (k + 1)))) ≤
        ENNReal.ofReal (2 / 5) := by
      have hs : HasSum (fun k : ℕ ↦ (4 / 5 : ℝ) * q₁ (k + 1)) (2 / 5) := by
        convert hq₁_tail_sum.mul_left (4 / 5 : ℝ); norm_num
      calc ∑' k : ℕ, ENNReal.ofReal (q₁ (k + 1) * Real.exp (-(1 / 4 : ℝ) * φ (natPt (k + 1))))
          ≤ ∑' k : ℕ, ENNReal.ofReal ((4 / 5 : ℝ) * q₁ (k + 1)) :=
            tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hsucc_le k)
        _ = ENNReal.ofReal (2 / 5) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by norm_num)
              (hq₁_pos _).le) hs.summable, hs.tsum_eq]
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    calc ENNReal.ofReal (q₁ 0 * Real.exp (-(1 / 4 : ℝ) * φ (natPt 0))) +
          ∑' k : ℕ, ENNReal.ofReal (q₁ (k + 1) * Real.exp (-(1 / 4 : ℝ) * φ (natPt (k + 1))))
        ≤ ENNReal.ofReal (119 / 200) + ENNReal.ofReal (2 / 5) :=
          add_le_add (ENNReal.ofReal_le_ofReal h0_le) htail_enn
      _ = ENNReal.ofReal r_mgf := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num [r_mgf]
  let c₁ : ℝ := 1 / (2 * Z * (5 : ℝ) ^ (5 / 4 : ℝ))
  have hc₁_pos : 0 < c₁ := by positivity
  have htail_lb (b : ℝ) (hb : 1 ≤ b) :
      c₁ * b ^ (-(1 / 4 : ℝ)) ≤
        ∫ x in {x : ObsSpace 1 | 2 * b ≤ φ x}, φ x ∂densityMeasure μ p₁ := by
    have hb0 : 0 < b := zero_lt_one.trans_le hb
    let S : Set (ObsSpace 1) := {x : ObsSpace 1 | 2 * b ≤ φ x}
    have hS_meas : MeasurableSet S := measurableSet_le measurable_const hφ_m
    have hset_eq : ∫ x in S, φ x ∂densityMeasure μ p₁ =
        ∑' k : ℕ, (if 2 * b ≤ φ (natPt k) then q₁ k * φ (natPt k) else 0) := by
      rw [← integral_indicator hS_meas, integral_densityMeasure hp₁]
      have hμ_int : Integrable (fun x ↦ p₁ x • S.indicator φ x) μ :=
        (integrable_densityMeasure_iff hp₁).mp (hφ_int_ν₁.indicator hS_meas)
      rw [integral_sum_measure hμ_int]
      refine tsum_congr fun k ↦ ?_
      rw [integral_dirac, smul_eq_mul, hp₁_pt k, Set.indicator_apply]
      dsimp only [S]; simp only [Set.mem_ofPred_eq]
      split_ifs <;> simp
    have hterm_nn (k : ℕ) : 0 ≤ if 2 * b ≤ φ (natPt k) then q₁ k * φ (natPt k) else 0 := by
      split_ifs with hk
      · exact mul_nonneg (hq₁_pos k).le ((by linarith : 0 ≤ 2 * b).trans hk)
      · rfl
    have hsum_tail : Summable fun k ↦ if 2 * b ≤ φ (natPt k) then q₁ k * φ (natPt k) else 0 := by
      refine Summable.of_nonneg_of_le hterm_nn (fun k ↦ ?_)
        ((hq₁_φ_sum.congr fun k ↦ by rw [hp₁_pt k]) : Summable fun k ↦ |q₁ k * φ (natPt k)|)
      split_ifs with hk
      · exact le_abs_self (q₁ k * φ (natPt k))
      · exact abs_nonneg _
    let lo : ℕ := Nat.ceil (2 * b)
    let hi : ℕ := Nat.ceil (4 * b)
    have hlo_ge1 : 1 ≤ lo := Nat.ceil_pos.mpr (by linarith)
    have hfin_le : (∑ n ∈ Finset.Icc lo hi, q₁ n * φ (natPt n)) ≤
        ∑' k : ℕ, if 2 * b ≤ φ (natPt k) then q₁ k * φ (natPt k) else 0 := by
      have h1 : (∑ n ∈ Finset.Icc lo hi, q₁ n * φ (natPt n)) ≤
          ∑ n ∈ Finset.Icc lo hi, if 2 * b ≤ φ (natPt n) then q₁ n * φ (natPt n) else 0 :=
        Finset.sum_le_sum fun n hn ↦ by
          have hn_ge : 2 * b ≤ ((n : ℝ)) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
            (Finset.mem_Icc.mp hn).1)
          have hn1 : 1 ≤ n := hlo_ge1.trans (Finset.mem_Icc.mp hn).1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
          split_ifs with h
          · rfl
          · exact absurd (by simpa [hφ_succ m] using hn_ge) h
      exact h1.trans (hsum_tail.sum_le_tsum (Finset.Icc lo hi) fun k _ ↦ hterm_nn k)
    have hterm_lb (n : ℕ) (hn : n ∈ Finset.Icc lo hi) :
        c₁ * b ^ (-(5 / 4 : ℝ)) ≤ q₁ n * φ (natPt n) := by
      have hn1 : 1 ≤ n := hlo_ge1.trans (Finset.mem_Icc.mp hn).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      have hnb : ((m + 1 : ℕ) : ℝ) ≤ 5 * b := by
        have h1 := (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hn).2
        have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * b)
        linarith
      have hval : q₁ (m + 1) * φ (natPt (m + 1)) =
          (1 / (2 * Z)) * ((m + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [hφ_succ m]; dsimp only [q₁, a]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [mul_assoc]; congr 1; nth_rw 2 [← Real.rpow_one ((m + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hmpos]; congr 1; norm_num
      rw [hval]
      have hrp : (5 * b) ^ (-(5 / 4 : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hnb (by norm_num))
      have heq5 : (1 / (2 * Z)) * (5 * b) ^ (-(5 / 4 : ℝ)) = c₁ * b ^ (-(5 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hb0.le, Real.rpow_neg (by norm_num)]
        dsimp only [c₁]; ring
      exact heq5.symm.trans_le (mul_le_mul_of_nonneg_left hrp (by positivity))
    have hcard : b ≤ ((Finset.Icc lo hi).card : ℝ) := by
      rw [Nat.card_Icc]
      have hle_diff : 2 * b ≤ (hi + 1 - lo : ℕ) := by
        have h1 : 4 * b ≤ (hi : ℝ) := Nat.le_ceil _
        have h2 : (lo : ℝ) < 2 * b + 1 := Nat.ceil_lt_add_one (by positivity)
        have hle : lo ≤ hi + 1 := by exact_mod_cast (show (lo : ℝ) ≤ (hi : ℝ) + 1 by linarith)
        have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        linarith
      linarith
    have hsum_lb : c₁ * b ^ (-(1 / 4 : ℝ)) ≤ ∑ n ∈ Finset.Icc lo hi, q₁ n * φ (natPt n) := by
      have h1 : ((Finset.Icc lo hi).card : ℝ) * (c₁ * b ^ (-(5 / 4 : ℝ))) ≤
          ∑ n ∈ Finset.Icc lo hi, q₁ n * φ (natPt n) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_lb
      have hpow : b * b ^ (-(5 / 4 : ℝ)) = b ^ (-(1 / 4 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one b]; rw [← Real.rpow_add hb0]; congr 1; norm_num
      calc c₁ * b ^ (-(1 / 4 : ℝ)) = b * (c₁ * b ^ (-(5 / 4 : ℝ))) := by rw [← hpow]; ring
        _ ≤ ((Finset.Icc lo hi).card : ℝ) * (c₁ * b ^ (-(5 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ ∑ n ∈ Finset.Icc lo hi, q₁ n * φ (natPt n) := h1
    rw [hset_eq]; exact hsum_lb.trans hfin_le
  have hmgf_bound (w : ℕ) :
      let S_sup : TrajSpace 1 → ℝ≥0∞ := fun ω ↦
        ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ∑ r ∈ Finset.range j, φ (ω (w + r))))
      ∫⁻ ω, S_sup ω ∂P₁ ≤ 200 := by
    intro S_sup
    let g : ℕ → TrajSpace 1 → ℝ≥0∞ := fun r ω ↦
      ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * φ (ω (w + r))))
    have hg_meas (r : ℕ) : Measurable (g r) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hφ_m.comp (measurable_pi_apply (w + r))))).ennreal_ofReal)
    have hprod_eq (j : ℕ) (ω : TrajSpace 1) :
        ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ∑ r ∈ Finset.range j, φ (ω (w + r)))) =
          ∏ r ∈ Finset.range j, g r ω := by
      rw [Finset.mul_sum, Real.exp_sum]
      exact ENNReal.ofReal_prod_of_nonneg fun r _ ↦ (Real.exp_pos _).le
    have hprod_int (j : ℕ) :
        ∫⁻ ω, (∏ r ∈ Finset.range j, g r ω) ∂P₁ ≤ (ENNReal.ofReal r_mgf) ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        simp_rw [Finset.prod_range_succ]
        rw [pow_succ]
        let F : TrajSpace 1 → ℝ≥0∞ := fun ω ↦ ∏ r ∈ Finset.range j, g r ω
        have hF_filt : Measurable[obsFiltration 1 (w + j)] F := by
          refine Finset.measurable_prod _ fun r hr ↦ ?_
          have hmem := Finset.mem_range.mp hr
          exact ((Real.continuous_exp.measurable.comp (measurable_const.mul
            (hφ_m.comp (measurable_eval_obsFiltration (by omega : w + r < w + j))))).ennreal_ofReal)
        have hF_meas : Measurable F := hF_filt.mono ((obsFiltration 1).le _) le_rfl
        have hG_shift :
            Measurable[MeasurableSpace.comap (seqShift (w + j)) inferInstance] (g j) := by
          have heq : g j = (fun u : TrajSpace 1 ↦
              ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * φ (u 0)))) ∘ seqShift (w + j) := rfl
          rw [heq]
          exact ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (hφ_m.comp (measurable_pi_apply 0)))).ennreal_ofReal).comp
            (comap_measurable _)
        have hind_fun : IndepFun F (g j) P₁ :=
          indep_of_indep_of_le (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ (w + j))
            hF_filt.comap_le hG_shift.comap_le
        have hmul_int : ∫⁻ ω, F ω * g j ω ∂P₁ = (∫⁻ ω, F ω ∂P₁) * (∫⁻ ω, g j ω ∂P₁) :=
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hF_meas (hg_meas j) hind_fun
        have hstep_j : ∫⁻ ω, g j ω ∂P₁ ≤ ENNReal.ofReal r_mgf := by
          let f₀ : TrajSpace 1 → ℝ≥0∞ :=
            fun u ↦ ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * φ (u 0)))
          have hf₀_m : Measurable f₀ :=
            ((Real.continuous_exp.measurable.comp
              (measurable_const.mul (hφ_m.comp (measurable_pi_apply 0)))).ennreal_ofReal)
          have heq : g j = f₀ ∘ seqShift (w + j) := rfl
          rw [heq]
          change ∫⁻ ω, f₀ (seqShift (w + j) ω) ∂P₁ ≤ ENNReal.ofReal r_mgf
          rw [← lintegral_map hf₀_m (measurable_seqShift (w + j)),
            map_seqShift_iidSeqMeasure hp₁ (w + j)]
          exact hr_step
        rw [hmul_int]
        exact mul_le_mul' ih hstep_j
    have hS_eq : S_sup = fun ω ↦ ∑' j : ℕ, ∏ r ∈ Finset.range j, g r ω := by
      ext ω; exact tsum_congr fun j ↦ hprod_eq j ω
    rw [hS_eq, lintegral_tsum fun j ↦ (Finset.measurable_prod _ fun r _ ↦ hg_meas r).aemeasurable]
    have hgeom : (∑' j : ℕ, (ENNReal.ofReal r_mgf) ^ j) = 200 := by
      rw [ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal r_mgf = ENNReal.ofReal (1 / 200) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num [r_mgf])]
        norm_num [r_mgf]
      rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    exact (tsum_le_tsum hprod_int).trans_eq hgeom
  let c₀ : ℝ := c₁ / (8 * I ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  let B₀ : ℝ := max 1600 ((800 / (c₁ / (8 * I))) ^ (4 / 3 : ℝ) + 1)
  have hmain_lb : ∀ (w : ℕ), 1 ≤ w → ∀ b ≥ B₀,
      ENNReal.ofReal (b / I + c₀ * b ^ (3 / 4 : ℝ)) ≤
        ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T w b ω) ∂P₁ := by
    intro w hw b hb
    have hb1 : 1 ≤ b := le_trans (by norm_num [B₀]) hb
    have hb1600 : 1600 ≤ b := le_trans (le_max_left _ _) hb
    have hb_c₁ : (800 / (c₁ / (8 * I))) ^ (4 / 3 : ℝ) ≤ b := by
      have hmax := le_max_right 1600 ((800 / (c₁ / (8 * I))) ^ (4 / 3 : ℝ) + 1)
      have hb' : max 1600 ((800 / (c₁ / (8 * I))) ^ (4 / 3 : ℝ) + 1) ≤ b := hb
      linarith
    let τ := nwlaStoppingTime p₀ T w b
    let τ_u := nwlaUnreflectedStoppingTime p₀ T w b
    have hτ_st := isStoppingTime_nwlaStoppingTime hp₀.measurable hT hw b
    have hτ_meas := hτ_st.measurable'
    have hint_Zhat : Integrable (nwlaIncrement p₀ T w (w + 1)) P₁ := by
      have heq : nwlaIncrement p₀ T w (w + 1) = φ ∘ (fun ω : TrajSpace 1 ↦ ω w) := by
        ext ω; rw [Function.comp_apply, nwlaIncrement_apply, seqObs_succ]; rfl
      rw [heq, ← integrable_map_measure hφ_m.aestronglyMeasurable
        (measurable_pi_apply w).aemeasurable, map_eval_iidSeqMeasure hp₁ w]
      exact hφ_int_ν₁
    have hdrift_pos : 0 < nwlaMeanDrift μ p₀ p₁ T w := (hdrift_eq w hw).symm ▸ hI_pos
    have hτ_u_int := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw
      hdrift_pos hint_Zhat b
    have hae_pos : ∀ᵐ ω ∂P₁, ∀ n, w < n → 0 < windowEstimate T w n ω (seqObs 1 n ω) :=
      hae_range.mono fun ω hω n _ ↦ by
        obtain ⟨k, hk⟩ := hω (n - 1)
        change 0 < p₁ (ω (n - 1)); rw [← hk, hp₁_pt]; exact hq₁_pos k
    have hτ_le_τu : ∀ᵐ ω ∂P₁, τ ω ≤ τ_u ω := hae_pos.mono fun ω hpos ↦
      nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos p₀ T b hpos
    have hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁ ≠ ⊤ := ne_top_of_le_ne_top hτ_u_int
      (lintegral_mono_ae (hτ_le_τu.mono fun _ h ↦ ENat.toENNReal_mono h))
    have hae_fin : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤ := hτ_st.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
    let S_sup : TrajSpace 1 → ℝ≥0∞ := fun ω ↦
      ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ∑ r ∈ Finset.range j, φ (ω (w + r))))
    have hS_meas : Measurable S_sup := Measurable.tsum fun j ↦
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun r _ ↦
          hφ_m.comp (measurable_pi_apply (w + r))))).ennreal_ofReal)
    have hS_int_le : ∫⁻ ω, S_sup ω ∂P₁ ≤ 200 := hmgf_bound w
    have hS_lt_top : ∀ᵐ ω ∂P₁, S_sup ω < ⊤ :=
      ae_lt_top hS_meas (hS_int_le.trans_lt (by norm_num)).ne
    have hS_real_int : Integrable (fun ω ↦ (S_sup ω).toReal) P₁ :=
      integrable_toReal_of_lintegral_ne_top hS_meas.aemeasurable
        (hS_int_le.trans_lt (by norm_num)).ne
    have hS_real_exp : ∫ ω, (S_sup ω).toReal ∂P₁ ≤ 200 := by
      have h1 : ENNReal.ofReal (∫ ω, (S_sup ω).toReal ∂P₁) = ∫⁻ ω, S_sup ω ∂P₁ := by
        rw [ofReal_integral_eq_lintegral_ofReal hS_real_int (Eventually.of_forall fun _ ↦
          ENNReal.toReal_nonneg), lintegral_congr_ae (hS_lt_top.mono fun ω hω ↦
            ENNReal.ofReal_toReal hω.ne)]
      rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num), h1]
      exact hS_int_le.trans_eq (by norm_num)
    let U : TrajSpace 1 → ℕ → ℝ := fun ω j ↦ ∑ r ∈ Finset.range j, φ (ω (w + r))
    let M : TrajSpace 1 → ℕ → ℝ := fun ω j ↦ (Finset.range (j + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩ (fun r ↦ -U ω r)
    have hM_le_S : ∀ᵐ ω ∂P₁, ∀ j : ℕ, M ω j ≤ 4 * (S_sup ω).toReal := by
      filter_upwards [hS_lt_top] with ω hS j
      refine Finset.sup'_le _ _ fun r _ ↦ ?_
      have hrexp : -U ω r ≤ 4 * Real.exp (-(1 / 4 : ℝ) * U ω r) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ) * U ω r)]
      have hle_S : ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * U ω r)) ≤ S_sup ω :=
        le_tsum (fun r ↦ ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * U ω r))) r
      have hreal : Real.exp (-(1 / 4 : ℝ) * U ω r) ≤ (S_sup ω).toReal :=
        (ENNReal.toReal_mono hS.ne hle_S).trans_eq' (ENNReal.toReal_ofReal (Real.exp_pos _).le)
      linarith
    have hτ_untop_ge (ω : TrajSpace 1) (hω : τ ω ≠ ⊤) : w + 1 ≤ (τ ω).untopA := by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      obtain ⟨j, _, hwj, _⟩ := nwlaStoppingTime_le_iff.mp hm.symm.le
      rw [show (τ ω).untopA = m by rw [← hm]; rfl]; omega
    have hU_tau_eq : ∀ᵐ ω ∂P₁,
        U ω ((τ ω).untopA - w) =
          stoppedValue (partialSumProcess (fun k ω' ↦ φ (ω' k))) τ ω -
          ∑ k ∈ Finset.range w, φ (ω k) := by
      filter_upwards [hae_fin] with ω hω
      have hge := hτ_untop_ge ω hω
      change ∑ r ∈ Finset.range ((τ ω).untopA - w), φ (ω (w + r)) =
        ∑ k ∈ Finset.range (τ ω).untopA, φ (ω k) - ∑ k ∈ Finset.range w, φ (ω k)
      have hsp := Finset.sum_range_add (f := fun k ↦ φ (ω k)) w ((τ ω).untopA - w)
      rw [Nat.add_sub_of_le (by omega)] at hsp
      linarith
    obtain ⟨hPS_int, hPS_eq⟩ := partialSum_seqShift_id hp₁ hφ_m hφ_seq0_int hτ_st hτ_int
    have hφ0_meas : Measurable (fun u : TrajSpace 1 ↦ φ (u 0)) := hφ_m.comp (measurable_pi_apply 0)
    have hφk_int (k : ℕ) : Integrable (fun ω : TrajSpace 1 ↦ φ (ω k)) P₁ := by
      change Integrable ((fun u : TrajSpace 1 ↦ φ (u 0)) ∘ seqShift k) P₁
      rw [← integrable_map_measure hφ0_meas.aestronglyMeasurable
        (measurable_seqShift k).aemeasurable, map_seqShift_iidSeqMeasure hp₁ k]
      exact hφ_seq0_int
    have hφk_exp (k : ℕ) : ∫ ω : TrajSpace 1, φ (ω k) ∂P₁ = I := by
      change ∫ ω, (fun u : TrajSpace 1 ↦ φ (u 0)) (seqShift k ω) ∂P₁ = I
      rw [← integral_map (measurable_seqShift k).aemeasurable hφ0_meas.aestronglyMeasurable,
        map_seqShift_iidSeqMeasure hp₁ k]
      exact hφ_seq0_exp
    have hw_int : Integrable (fun ω : TrajSpace 1 ↦ ∑ k ∈ Finset.range w, φ (ω k)) P₁ :=
      integrable_finsetSum _ fun k _ ↦ hφk_int k
    have hw_exp : ∫ ω : TrajSpace 1, ∑ k ∈ Finset.range w, φ (ω k) ∂P₁ = (w : ℝ) * I := by
      rw [integral_finsetSum _ fun k _ ↦ hφk_int k]
      simp_rw [hφk_exp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hU_tau_int : Integrable (fun ω ↦ U ω ((τ ω).untopA - w)) P₁ :=
      (hPS_int.sub hw_int).congr (hU_tau_eq.mono fun _ h ↦ h.symm)
    let E_real : ℝ := (∫⁻ ω, ENat.toENNReal (τ ω) ∂P₁).toReal
    have hU_tau_exp : ∫ ω, U ω ((τ ω).untopA - w) ∂P₁ = I * (E_real - (w : ℝ)) := by
      rw [integral_congr_ae hU_tau_eq, integral_sub hPS_int hw_int, hPS_eq, hφ_seq0_exp, hw_exp]
      ring
    have hU_cusp_lb : ∀ᵐ ω ∂P₁, b ≤ U ω ((τ ω).untopA - w) + 4 * (S_sup ω).toReal := by
      filter_upwards [hae_range, hae_fin, hM_le_S] with ω hωr hωf hM
      have hge := hτ_untop_ge ω hωf
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hωf
      have hut : (τ ω).untopA = m := by rw [← hm]; rfl
      have hτ_le : τ ω ≤ (m : WithTop ℕ) := hm ▸ le_rfl
      obtain ⟨j, hjm, hwj, hstat_b⟩ := nwlaStoppingTime_le_iff.mp hτ_le
      have hτ_le_j : τ ω ≤ (j : WithTop ℕ) := sInf_le ⟨j, ⟨hwj, hstat_b⟩, rfl⟩
      obtain rfl : m = j := le_antisymm (Nat.cast_le.mp (hm ▸ hτ_le_j)) hjm
      have hp1_all : ∀ t, 0 < p₁ (ω t) := fun t ↦ by
        obtain ⟨k, hk⟩ := hωr t; rw [← hk, hp₁_pt]; exact hq₁_pos k
      have hp0_all : ∀ t, 0 < p₀ (ω t) := fun t ↦ by
        obtain ⟨k, hk⟩ := hωr t; rw [← hk, hp₀_pt]; exact hq₀_pos k
      have hcusp := (cusp_max_nwlaStat_eq (p₀ := p₀) (p₁ := p₁) (T := T) (w := w)
        (fun _ _ ↦ rfl) (m - w) hp1_all hp0_all).2 (m - w)
      rw [show w + (m - w) = m by omega] at hcusp
      have hle_er := hstat_b.trans hcusp
      rw [EReal.coe_le_coe_iff] at hle_er
      rw [hut]; linarith [hM (m - w)]
    have hEw_ge : b / (2 * I) ≤ E_real - (w : ℝ) := by
      have h1 : b ≤ ∫ ω, (U ω ((τ ω).untopA - w) + 4 * (S_sup ω).toReal) ∂P₁ := by
        simpa [probReal_univ] using integral_mono_ae (integrable_const b)
          (hU_tau_int.add (hS_real_int.const_mul 4)) hU_cusp_lb
      rw [integral_add hU_tau_int (hS_real_int.const_mul 4), hU_tau_exp, integral_const_mul] at h1
      have h2 : I * (E_real - (w : ℝ)) ≥ b - 800 := by linarith
      have h3 : b / 2 ≤ I * (E_real - (w : ℝ)) := by linarith
      exact (div_le_iff₀' (by positivity : 0 < 2 * I)).mpr (by linarith)
    let G : TrajSpace 1 → ℝ := fun ω ↦ U ω ((τ ω).untopA - w) - b + 4 * (S_sup ω).toReal
    have hG_int : Integrable G P₁ :=
      (hU_tau_int.sub (integrable_const b)).add (hS_real_int.const_mul 4)
    have hG_nn : ∀ᵐ ω ∂P₁, 0 ≤ G ω := hU_cusp_lb.mono fun ω h ↦ by dsimp only [G]; linarith
    have hG_exp : ∫ ω, G ω ∂P₁ ≤ I * (E_real - (w : ℝ)) - b + 800 := by
      have heq : ∫ ω, G ω ∂P₁ =
          (∫ ω, U ω ((τ ω).untopA - w) ∂P₁ - b) + 4 * ∫ ω, (S_sup ω).toReal ∂P₁ := by
        have h1 := integral_add (hU_tau_int.sub (integrable_const b)) (hS_real_int.const_mul 4)
        have h2 := integral_sub hU_tau_int (integrable_const b)
        have h3 : ∫ _ : TrajSpace 1, b ∂P₁ = b := by simp [probReal_univ]
        have h4 : ∫ ω, 4 * (S_sup ω).toReal ∂P₁ = 4 * ∫ ω, (S_sup ω).toReal ∂P₁ :=
          integral_const_mul 4 _
        have h2' : ∫ ω, ((fun ω' : TrajSpace 1 ↦ U ω' ((τ ω').untopA - w)) -
            (fun _ : TrajSpace 1 ↦ b)) ω ∂P₁ =
            ∫ ω, U ω ((τ ω).untopA - w) ∂P₁ - b := h2.trans (by rw [h3])
        exact h1.trans (by rw [h2', h4])
      rw [heq, hU_tau_exp]; linarith
    let E : ℕ → Set (TrajSpace 1) := fun k ↦ {ω | ((w + k + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
    let J : ℕ → Set (TrajSpace 1) := fun k ↦ {ω | 2 * b ≤ φ (ω (w + k))}
    have hE_filt (k : ℕ) : MeasurableSet[obsFiltration 1 (w + k)] (E k) := by
      have heq : E k = {ω | τ ω ≤ ((w + k : ℕ) : WithTop ℕ)}ᶜ := by
        ext ω; simp only [E, mem_compl_iff, mem_ofPred_eq, not_le]
        cases τ ω with
        | top => simp
        | coe m =>
          change ((w + k + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) ↔
            ((w + k : ℕ) : WithTop ℕ) < (m : WithTop ℕ)
          rw [Nat.cast_le, Nat.cast_lt]; omega
      rw [heq]; exact (hτ_st (w + k)).compl
    have hE_meas (k : ℕ) : MeasurableSet (E k) := (obsFiltration 1).le (w + k) _ (hE_filt k)
    have hJ_meas (k : ℕ) : MeasurableSet (J k) :=
      measurableSet_le measurable_const (hφ_m.comp (measurable_pi_apply (w + k)))
    have hEJ_eq_tau (k : ℕ) :
        ∀ᵐ ω ∂P₁, ω ∈ E k ∩ J k → τ ω = ((w + k + 1 : ℕ) : WithTop ℕ) := by
      filter_upwards [hae_range] with ω hωr ⟨hE_mem, hJ_mem⟩
      obtain ⟨n₀, hn₀⟩ := hωr (w + k)
      have hp1_k : 0 < p₁ (ω (w + k)) := by rw [← hn₀, hp₁_pt]; exact hq₁_pos _
      have hp0_k : 0 < p₀ (ω (w + k)) := by rw [← hn₀, hp₀_pt]; exact hq₀_pos _
      have hstat_eq : nwlaStat p₀ T w (w + k + 1) ω =
          max (nwlaStat p₀ T w (w + k) ω) 0 + (φ (ω (w + k)) : EReal) := by
        rw [nwlaStat_succ_of_gt p₀ T (by omega), nwlaErealIncrement_apply]
        change max (nwlaStat p₀ T w (w + k) ω) 0 +
          erealLogRatio (p₁ (seqObs 1 (w + k + 1) ω)) (p₀ (seqObs 1 (w + k + 1) ω)) = _
        rw [seqObs_succ, erealLogRatio_of_pos hp1_k hp0_k]
      have hstat_ge : (b : EReal) ≤ nwlaStat p₀ T w (w + k + 1) ω := by
        rw [hstat_eq]
        change 2 * b ≤ φ (ω (w + k)) at hJ_mem
        have h1 : (0 : EReal) + (b : EReal) ≤
            max (nwlaStat p₀ T w (w + k) ω) 0 + (φ (ω (w + k)) : EReal) :=
          add_le_add (le_max_right _ _) (EReal.coe_le_coe_iff.mpr (by linarith))
        simpa only [zero_add] using h1
      have hτ_le : τ ω ≤ ((w + k + 1 : ℕ) : WithTop ℕ) :=
        sInf_le ⟨w + k + 1, ⟨by omega, hstat_ge⟩, rfl⟩
      exact le_antisymm hτ_le hE_mem
    have hEJ_G_lb (k : ℕ) :
        ∀ᵐ ω ∂P₁, (E k ∩ J k).indicator (fun ω' ↦ (1 / 2 : ℝ) * φ (ω' (w + k))) ω ≤ G ω := by
      filter_upwards [hae_range, hEJ_eq_tau k, hG_nn, hM_le_S] with ω hωr hτeq hG0 hM
      rw [Set.indicator_apply]
      split_ifs with hmem
      · have hτk : τ ω = ((w + k + 1 : ℕ) : WithTop ℕ) := hτeq hmem
        have hut : (τ ω).untopA = w + k + 1 := by rw [hτk]; rfl
        have hp1_all : ∀ t, 0 < p₁ (ω t) := fun t ↦ by
          obtain ⟨m, hm⟩ := hωr t; rw [← hm, hp₁_pt]; exact hq₁_pos m
        have hp0_all : ∀ t, 0 < p₀ (ω t) := fun t ↦ by
          obtain ⟨m, hm⟩ := hωr t; rw [← hm, hp₀_pt]; exact hq₀_pos m
        have hcusp0 := (cusp_max_nwlaStat_eq (p₀ := p₀) (p₁ := p₁) (T := T) (w := w)
          (fun _ _ ↦ rfl) k hp1_all hp0_all).1
        have hnonneg : (0 : EReal) ≤ max (nwlaStat p₀ T w (w + k) ω) 0 := le_max_right _ _
        rw [hcusp0, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hnonneg
        have hUk_ge : -4 * (S_sup ω).toReal ≤ U ω k := by linarith [hM k]
        have hU_succ : U ω (k + 1) = U ω k + φ (ω (w + k)) := Finset.sum_range_succ _ k
        have hJ_mem : 2 * b ≤ φ (ω (w + k)) := hmem.2
        dsimp only [G]
        rw [hut, show w + k + 1 - w = k + 1 by omega, hU_succ]
        linarith
      · exact hG0
    have hEJ_piece (k : ℕ) :
        P₁.real (E k) *
            ((1 / 2 : ℝ) * ∫ x in {x : ObsSpace 1 | 2 * b ≤ φ x}, φ x ∂densityMeasure μ p₁) =
          ∫ ω, (E k ∩ J k).indicator (fun ω' ↦ (1 / 2 : ℝ) * φ (ω' (w + k))) ω ∂P₁ := by
      let g_x : ObsSpace 1 → ℝ :=
        {x : ObsSpace 1 | 2 * b ≤ φ x}.indicator (fun x ↦ (1 / 2 : ℝ) * φ x)
      have hg_x_m : Measurable g_x :=
        (measurable_const.mul hφ_m).indicator (measurableSet_le measurable_const hφ_m)
      let f_shift : TrajSpace 1 → ℝ := fun u ↦ g_x (u 0)
      have hf_shift_m : Measurable f_shift := hg_x_m.comp (measurable_pi_apply 0)
      have hcomp_eq : (E k ∩ J k).indicator (fun ω' ↦ (1 / 2 : ℝ) * φ (ω' (w + k))) =
          fun ω ↦ (E k).indicator (fun _ ↦ (1 : ℝ)) ω * f_shift (seqShift (w + k) ω) := by
        ext ω
        simp only [Set.indicator_apply, Set.mem_inter_iff, J, f_shift, g_x, seqShift_apply,
          add_zero, Set.mem_ofPred_eq]
        by_cases hE : ω ∈ E k <;> by_cases hJ : 2 * b ≤ φ (ω (w + k)) <;> simp [hE, hJ]
      have hE_ind_meas : Measurable[obsFiltration 1 (w + k)] ((E k).indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator (hE_filt k)
      have hshift_comap :
          Measurable[MeasurableSpace.comap (seqShift (w + k)) inferInstance]
            (fun ω ↦ f_shift (seqShift (w + k) ω)) :=
        hf_shift_m.comp (comap_measurable _)
      have hind := indep_of_indep_of_le (indep_obsFiltration_seqShift_iidSeqMeasure hp₁ (w + k))
        hE_ind_meas.comap_le hshift_comap.comap_le
      have hf_int : Integrable (fun ω ↦ f_shift (seqShift (w + k) ω)) P₁ := by
        change Integrable (f_shift ∘ seqShift (w + k)) P₁
        rw [← integrable_map_measure hf_shift_m.aestronglyMeasurable
          (measurable_seqShift (w + k)).aemeasurable, map_seqShift_iidSeqMeasure hp₁ (w + k)]
        change Integrable (g_x ∘ fun u : TrajSpace 1 ↦ u 0) P₁
        rw [← integrable_map_measure hg_x_m.aestronglyMeasurable
          (measurable_pi_apply 0).aemeasurable, map_eval_iidSeqMeasure hp₁ 0]
        exact (hφ_int_ν₁.const_mul (1 / 2)).indicator (measurableSet_le measurable_const hφ_m)
      have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind
        (hE_ind_meas.mono ((obsFiltration 1).le _) le_rfl).aestronglyMeasurable
        (hshift_comap.mono (measurable_seqShift (w + k)).comap_le le_rfl).aestronglyMeasurable
      have hf_exp : ∫ ω, f_shift (seqShift (w + k) ω) ∂P₁ =
          (1 / 2 : ℝ) * ∫ x in {x : ObsSpace 1 | 2 * b ≤ φ x}, φ x ∂densityMeasure μ p₁ := by
        rw [← integral_map (measurable_seqShift (w + k)).aemeasurable
          hf_shift_m.aestronglyMeasurable, map_seqShift_iidSeqMeasure hp₁ (w + k)]
        change ∫ u, g_x (u 0) ∂P₁ = _
        rw [← integral_map (measurable_pi_apply 0).aemeasurable hg_x_m.aestronglyMeasurable,
          map_eval_iidSeqMeasure hp₁ 0]
        dsimp only [g_x]
        rw [integral_indicator (measurableSet_le measurable_const hφ_m),
          ← smul_eq_mul (1 / 2 : ℝ), ← integral_smul]
        rfl
      have hE_int_eq : ∫ ω, (E k).indicator (fun _ ↦ (1 : ℝ)) ω ∂P₁ = P₁.real (E k) := by
        rw [integral_indicator (hE_meas k), setIntegral_const, smul_eq_mul, mul_one]
      have hmul_fun :
          ∫ ω, (E k).indicator (fun _ ↦ (1 : ℝ)) ω * f_shift (seqShift (w + k) ω) ∂P₁ =
            (∫ ω, (E k).indicator (fun _ ↦ (1 : ℝ)) ω ∂P₁) *
              ∫ ω, f_shift (seqShift (w + k) ω) ∂P₁ :=
        hmul
      rw [hcomp_eq, hmul_fun, hE_int_eq, hf_exp]
    have hdisj_ae : ∀ i j, i ≠ j → P₁ ((E i ∩ J i) ∩ (E j ∩ J j)) = 0 := by
      intro i j hij
      have hsub : (E i ∩ J i) ∩ (E j ∩ J j) ⊆
          {ω | ¬ (ω ∈ E i ∩ J i → τ ω = ((w + i + 1 : ℕ) : WithTop ℕ))} ∪
          {ω | ¬ (ω ∈ E j ∩ J j → τ ω = ((w + j + 1 : ℕ) : WithTop ℕ))} := by
        intro ω ⟨hi, hj⟩
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        have heq := (hnot.1 hi).symm.trans (hnot.2 hj)
        have hcoe : w + i + 1 = w + j + 1 := WithTop.coe_injective heq
        exact hij (by omega)
      exact measure_mono_null hsub
        (measure_union_null (ae_iff.mp (hEJ_eq_tau i)) (ae_iff.mp (hEJ_eq_tau j)))
    have hsum_piece (N : ℕ) :
        (∑ k ∈ Finset.range N, P₁.real (E k)) *
          ((1 / 2 : ℝ) * ∫ x in {x : ObsSpace 1 | 2 * b ≤ φ x}, φ x ∂densityMeasure μ p₁) ≤
        ∫ ω, G ω ∂P₁ := by
      rw [Finset.sum_mul]
      simp_rw [hEJ_piece]
      let g_ind : ℕ → TrajSpace 1 → ℝ := fun k ↦
        (E k ∩ J k).indicator (fun ω' ↦ (1 / 2 : ℝ) * φ (ω' (w + k)))
      have hg_int (k : ℕ) : Integrable (g_ind k) P₁ :=
        ((hφk_int (w + k)).const_mul (1 / 2)).indicator ((hE_meas k).inter (hJ_meas k))
      rw [← integral_finsetSum _ fun k _ ↦ hg_int k]
      refine integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hg_int k) hG_int ?_
      have hae_disj : ∀ᵐ ω ∂P₁, ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
          ω ∉ (E i ∩ J i) ∩ (E j ∩ J j) :=
        (ae_ball_iff (Finset.range N).countable_toSet).mpr fun i _ ↦
          (ae_ball_iff (Finset.range N).countable_toSet).mpr fun j _ ↦ by
            by_cases hij : i = j
            · exact Eventually.of_forall fun _ h ↦ absurd hij h
            · exact (ae_iff.mpr (by
                simpa only [not_not, Set.ofPred_mem_eq] using hdisj_ae i j hij)).mono
                fun _ h _ ↦ h
      have hae_G_k := ae_all_iff.mpr hEJ_G_lb
      filter_upwards [hae_disj, hae_G_k, hG_nn] with ω hdisj hG_k hG0
      by_cases hex : ∃ k ∈ Finset.range N, ω ∈ E k ∩ J k
      · obtain ⟨k₀, hk₀, hmem₀⟩ := hex
        have hsum_eq : ∑ k ∈ Finset.range N, g_ind k ω = g_ind k₀ ω := by
          refine Finset.sum_eq_single k₀ (fun k hk hkne ↦ ?_) fun h ↦ absurd hk₀ h
          have hnot : ω ∉ E k ∩ J k := fun hmem ↦ hdisj k hk k₀ hk₀ hkne ⟨hmem, hmem₀⟩
          exact Set.indicator_of_notMem hnot _
        rw [hsum_eq]; exact hG_k k₀
      · push Not at hex
        have hsum_0 : ∑ k ∈ Finset.range N, g_ind k ω = 0 :=
          Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _
        rw [hsum_0]; exact hG0
    have hE_sum_eq : ∑' k : ℕ, P₁ (E k) = ENNReal.ofReal (E_real - (w : ℝ)) := by
      have hts := lintegral_toENNReal_eq_tsum_traj (P := P₁) hτ_meas
      rw [tsum_ennreal_add_nat _ w] at hts
      have hpre : ∑ j ∈ Finset.range w, P₁ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} = (w : ℝ≥0∞) := by
        have hterm (j : ℕ) (hj : j ∈ Finset.range w) :
            P₁ {ω | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} = 1 := by
          have hall : {ω : TrajSpace 1 | ((j + 1 : ℕ) : WithTop ℕ) ≤ τ ω} = Set.univ := by
            ext ω; simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
            refine le_sInf ?_; rintro _ ⟨n, ⟨hwn, _⟩, rfl⟩
            have := Finset.mem_range.mp hj
            rw [Nat.cast_le]; omega
          rw [hall, measure_univ]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
      have htail_eq : ∑' k : ℕ, P₁ {ω | ((w + k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} =
          ∑' k : ℕ, P₁ (E k) := tsum_congr fun k ↦ by congr 1
      rw [hpre, htail_eq, ← ENNReal.ofReal_toReal hτ_int] at hts
      have hEw_nn : 0 ≤ E_real - (w : ℝ) := hEw_ge.trans' (by positivity)
      have heq_sub : (w : ℝ≥0∞) + ∑' k : ℕ, P₁ (E k) =
          (w : ℝ≥0∞) + ENNReal.ofReal (E_real - (w : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg w) hEw_nn]
        simpa [add_sub_cancel, E_real] using hts.symm
      exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top w)).mp heq_sub
    have hE_real_tsum : HasSum (fun k : ℕ ↦ P₁.real (E k)) (E_real - (w : ℝ)) := by
      have hs : Summable fun k ↦ ENNReal.toReal (P₁ (E k)) := by
        have hlt : ∑' k, P₁ (E k) < ⊤ := hE_sum_eq ▸ ENNReal.ofReal_lt_top
        exact ENNReal.summable_toReal hlt.ne
      have heq : (∑' k, P₁.real (E k)) = E_real - (w : ℝ) := by
        simp only [Measure.real]
        rw [← ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top P₁ _, hE_sum_eq,
          ENNReal.toReal_ofReal (hEw_ge.trans' (by positivity))]
      rw [← heq]; exact hs.hasSum
    have h_lb_all :
        (E_real - (w : ℝ)) *
          ((1 / 2 : ℝ) * ∫ x in {x : ObsSpace 1 | 2 * b ≤ φ x}, φ x ∂densityMeasure μ p₁) ≤
          ∫ ω, G ω ∂P₁ := by
      have hmul_sum := (hE_real_tsum.mul_right
        ((1 / 2 : ℝ) * ∫ x in {x : ObsSpace 1 | 2 * b ≤ φ x}, φ x ∂densityMeasure μ p₁))
        |>.tendsto_sum_nat
      exact le_of_tendsto hmul_sum (Eventually.of_forall fun N ↦
        (Finset.sum_mul (Finset.range N) (fun k ↦ P₁.real (E k)) _).symm ▸ hsum_piece N)
    have hG_lb_final : (c₁ / 4 / I) * b ^ (3 / 4 : ℝ) ≤ ∫ ω, G ω ∂P₁ := by
      have h1 : (b / (2 * I)) * ((1 / 2 : ℝ) * (c₁ * b ^ (-(1 / 4 : ℝ)))) ≤ ∫ ω, G ω ∂P₁ :=
        (mul_le_mul hEw_ge (mul_le_mul_of_nonneg_left (htail_lb b hb1) (by norm_num))
          (by positivity) (hEw_ge.trans' (by positivity))).trans h_lb_all
      have hpow : b * b ^ (-(1 / 4 : ℝ)) = b ^ (3 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one b]; rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
      have heq : (b / (2 * I)) * ((1 / 2 : ℝ) * (c₁ * b ^ (-(1 / 4 : ℝ)))) =
          (c₁ / 4 / I) * b ^ (3 / 4 : ℝ) := by rw [← hpow]; ring
      exact heq ▸ h1
    have h800_le : 800 ≤ (c₁ / (8 * I)) * b ^ (3 / 4 : ℝ) := by
      have hpow : ((800 / (c₁ / (8 * I))) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ b ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hb_c₁ (by norm_num)
      rw [← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hpow
      have h800 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ c₁ / (8 * I))
      simpa [mul_div_cancel₀ _ (by positivity : c₁ / (8 * I) ≠ 0)] using h800
    have hE_real_lb : b / I + c₀ * b ^ (3 / 4 : ℝ) ≤ E_real := by
      have h1 : (c₁ / (8 * I)) * b ^ (3 / 4 : ℝ) ≤ I * (E_real - (w : ℝ)) - b := by
        have heq_mul : (c₁ / 4 / I) * b ^ (3 / 4 : ℝ) = 2 * ((c₁ / (8 * I)) * b ^ (3 / 4 : ℝ)) := by
          ring
        linarith [hG_lb_final, hG_exp, h800_le, heq_mul]
      have hdiv := div_le_div_of_nonneg_right
        (by linarith : b + (c₁ / (8 * I)) * b ^ (3 / 4 : ℝ) ≤ I * (E_real - (w : ℝ))) hI_pos.le
      rw [mul_div_cancel_left₀ _ hI_pos.ne'] at hdiv
      have h2 : b / I + c₀ * b ^ (3 / 4 : ℝ) ≤ E_real - (w : ℝ) :=
        (by dsimp only [c₀]; field_simp [hI_pos.ne'] :
          b / I + c₀ * b ^ (3 / 4 : ℝ) = (b + (c₁ / (8 * I)) * b ^ (3 / 4 : ℝ)) / I).symm ▸ hdiv
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      linarith
    rw [← ENNReal.ofReal_toReal hτ_int]
    exact ENNReal.ofReal_le_ofReal hE_real_lb
  refine ⟨μ, p₀, p₁, T, sigmaFinite_sumDirac, hp₀, hp₁, hI_fin, hI_pos, hM2_not_int, hT,
    hKL_bound, hM2_bound, hdrift_eq, ⟨c₀, hc₀_pos, B₀, hmain_lb⟩, ?_⟩
  intro C κ β₁ hβ₁ hκ hrho hbad
  let ρ : ℝ := min (κ * β₁) (1 - κ)
  have ht_log : Tendsto (fun α : ℝ ↦ |Real.log α|) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ht_w : Tendsto (fun α : ℝ ↦ Nat.floor (|Real.log α| ^ κ)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hκ.1).comp ht_log)
  have ht_rem : Tendsto (fun α : ℝ ↦ (C / I) * |Real.log α| ^ (1 / 4 - ρ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow_neg : Tendsto (fun x : ℝ ↦ x ^ (-(ρ - 1 / 4))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hrho)
    simpa [neg_sub] using (tendsto_const_nhds (x := C / I)).mul (hpow_neg.comp ht_log)
  have hev := ((ht_log.eventually_ge_atTop (max B₀ 1)).and
    ((ht_w.eventually_ge_atTop 1).and (ht_rem.eventually (Iio_mem_nhds hc₀_pos)))).and hbad
  obtain ⟨α, ⟨hB₀_α, hw_α, hrem_α⟩, hle_α⟩ := hev.exists
  let wα : ℕ := Nat.floor (|Real.log α| ^ κ)
  let bα : ℝ := |Real.log α|
  have hlb_α := hmain_lb wα hw_α bα (le_trans (le_max_left _ _) hB₀_α)
  have hτ_st := isStoppingTime_nwlaStoppingTime hp₀.measurable hT hw_α bα
  have hint_Zhat : Integrable (nwlaIncrement p₀ T wα (wα + 1)) P₁ := by
    have heq : nwlaIncrement p₀ T wα (wα + 1) = φ ∘ (fun ω : TrajSpace 1 ↦ ω wα) := by
      ext ω; rw [Function.comp_apply, nwlaIncrement_apply, seqObs_succ]; rfl
    rw [heq, ← integrable_map_measure hφ_m.aestronglyMeasurable
      (measurable_pi_apply wα).aemeasurable, map_eval_iidSeqMeasure hp₁ wα]
    exact hφ_int_ν₁
  have hτ_u_int := lintegral_nwlaUnreflectedStoppingTime_ne_top hp₀.measurable hp₁ hT hw_α
    ((hdrift_eq wα hw_α).symm ▸ hI_pos) hint_Zhat bα
  have hae_pos : ∀ᵐ ω ∂P₁, ∀ n, wα < n → 0 < windowEstimate T wα n ω (seqObs 1 n ω) :=
    hae_range.mono fun ω hω n _ ↦ by
      obtain ⟨k, hk⟩ := hω (n - 1)
      change 0 < p₁ (ω (n - 1)); rw [← hk, hp₁_pt]; exact hq₁_pos k
  have hwadd_eq : wadd μ p₀ p₁ (nwlaStoppingTime p₀ T wα bα) =
      ∫⁻ ω, ENat.toENNReal (nwlaStoppingTime p₀ T wα bα ω) ∂P₁ :=
    le_antisymm (wadd_nwlaStoppingTime_le hp₀ hp₁ hT hw_α bα)
      (lintegral_le_wadd hp₀ hp₁ hτ_st.measurable')
  have hwadd_ne_top : wadd μ p₀ p₁ (nwlaStoppingTime p₀ T wα bα) ≠ ⊤ := by
    rw [hwadd_eq]
    exact ne_top_of_le_ne_top hτ_u_int (lintegral_mono_ae
      (hae_pos.mono fun ω hpos ↦ ENat.toENNReal_mono
        (nwlaStoppingTime_le_nwlaUnreflectedStoppingTime_of_pos p₀ T bα hpos)))
  have hwadd_lb : bα / I + c₀ * bα ^ (3 / 4 : ℝ) ≤
      (wadd μ p₀ p₁ (nwlaStoppingTime p₀ T wα bα)).toReal := by
    rw [hwadd_eq, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ bα / I + c₀ * bα ^ (3 / 4 : ℝ))]
    exact ENNReal.toReal_mono (hwadd_eq ▸ hwadd_ne_top) hlb_α
  have hdiff : c₀ * bα ^ (3 / 4 : ℝ) ≤ (bα / I) * (C * bα ^ (-ρ)) := by
    have h2 : bα / I + c₀ * bα ^ (3 / 4 : ℝ) ≤ bα / I + (bα / I) * (C * bα ^ (-ρ)) := by
      linarith [hwadd_lb, hle_α]
    linarith
  have hb34_pos : 0 < bα ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hB₀_α)) _
  have hmul_pow : bα * bα ^ (-ρ) / bα ^ (3 / 4 : ℝ) = bα ^ (1 / 4 - ρ) := by
    have hb0 : 0 < bα := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hB₀_α)
    nth_rw 1 [← Real.rpow_one bα]
    rw [← Real.rpow_add hb0, ← Real.rpow_sub hb0]
    congr 1; ring
  have hc₀_le : c₀ ≤ (C / I) * bα ^ (1 / 4 - ρ) := by
    have hrw : (bα / I) * (C * bα ^ (-ρ)) = (C / I) * (bα * bα ^ (-ρ)) := by ring
    have hdiv := (le_div_iff₀ hb34_pos).mpr (hdiff.trans_eq hrw)
    rw [mul_div_assoc, hmul_pow] at hdiv
    exact hdiv
  linarith [hrem_α]

end RateCounterexample

end Papers.arxiv_2311_15128

end
