module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2306_16897.Model

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2306_16897.LawInvariance

/-!
# All-Time Walk Maximum and Distributional Fixed-Point Identity

Nonnegative all-time supremum `walkSupEnat` and point-mass distribution `walkMaxPmf` of the
integer-step claim-minus-premium random walk, cumulative survival identities, almost-sure
finiteness under strict net profit, Lindley distributional fixed-point and generating-expectation
identities, and ruin when the net profit condition fails.

## Main declarations

- `walkSupEnat`, `walkMaxPmf`, `walkSupEnat_le_natCast_iff`, `walkSupEnat_lt_top_iff_bddAbove`,
  `measurable_walkSupEnat`, `aemeasurable_walkSupEnat`, `summable_walkMaxPmf`.
- `intSurvProb_succ_eq_measureReal_walkSupEnat_le`, `intSurvProb_succ_eq_sum_walkMaxPmf`,
  `walkMaxPmf_zero_eq`, `walkMaxPmf_succ_eq_sub`.
- `ae_tendsto_walk_atBot`, `ae_walkSupEnat_lt_top`, `probReal_walkSupEnat_lt_top`,
  `tsum_walkMaxPmf_eq_one`, `tendsto_intSurvProb_atTop_one`.
- `lindleyStepEnat`, `walkSupEnat_eq_lindleyStepEnat_tail`, `identDistrib_lindleyStepEnat`,
  `walkMaxPmf_zero_eq_tsum`, `walkMaxPmf_succ_eq_tsum`, `walkMaxPmf_pos_eq_tsum`,
  `integral_walkSupEnat_toNat_eq_tsum`.
- `intSurvProb_eq_zero_of_pos_drift`, `intSurvProb_zero_of_ae_eq`, `intSurvProb_succ_of_ae_eq`,
  `intSurvProb_eq_zero_of_zero_drift`, `intSurvProb_eq_zero_of_nonneg_drift`.

## Source correspondence

References to `sn-article.tex`:
- Eq. `(10)` (line 199): `walkSupEnat`, `walkMaxPmf`.
- Eq. `(11)` (line 203): `intSurvProb_succ_eq_sum_walkMaxPmf`, `walkMaxPmf_zero_eq`,
  `walkMaxPmf_succ_eq_sub`.
- Eqs. `(13)`, `(15)` (lines 213, 221): `lindleyStepEnat`, `walkSupEnat_eq_lindleyStepEnat_tail`,
  `identDistrib_lindleyStepEnat`, `walkMaxPmf_zero_eq_tsum`, `walkMaxPmf_succ_eq_tsum`,
  `integral_walkSupEnat_toNat_eq_tsum`.
- Eq. `(14)` (lines 216–218): `ae_walkSupEnat_lt_top`, `probReal_walkSupEnat_lt_top`,
  `tsum_walkMaxPmf_eq_one`, `tendsto_intSurvProb_atTop_one`.
- Non-positive net-profit ruin remark (line 184): `intSurvProb_eq_zero_of_pos_drift`,
  `intSurvProb_zero_of_ae_eq`, `intSurvProb_succ_of_ae_eq`, `intSurvProb_eq_zero_of_zero_drift`,
  `intSurvProb_eq_zero_of_nonneg_drift`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal MeasureTheory

/-! ### 1. Nonnegative all-time walk maximum and its point masses -/

section WalkSup

variable {Ω : Type*}

private def walkSupSeq (w : ℕ → ℤ) : ℕ∞ :=
  ⨆ n : ℕ, ((max 0 (∑ i ∈ Finset.range (n + 1), w i)).toNat : ℕ∞)

/-- Nonnegative all-time supremum `⨆ n, (max 0 (∑_{i ≤ n} (X_i - Y_i))).toNat` in `ℕ∞`. -/
@[nolint defsWithUnderscore]
def walkSupEnat (X Y : ℕ → Ω → ℕ) (ω : Ω) : ℕ∞ :=
  ⨆ n : ℕ, ((max 0 (∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)))).toNat : ℕ∞)

/-- Definitional expansion of `walkSupEnat`. -/
theorem walkSupEnat_def (X Y : ℕ → Ω → ℕ) (ω : Ω) :
    walkSupEnat X Y ω =
      ⨆ n : ℕ, ((max 0 (∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)))).toNat : ℕ∞) := by
  rfl

private lemma walkSupSeq_le_natCast_iff (w : ℕ → ℤ) (u : ℕ) :
    walkSupSeq w ≤ (u : ℕ∞) ↔ ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), w i < ((u + 1 : ℕ) : ℤ) := by
  simp only [walkSupSeq, iSup_le_iff, Nat.cast_le]; exact forall_congr' fun _ ↦ by omega

/-- `walkSupEnat X Y ω ≤ u` iff all positive-time partial sums are strictly below `u + 1`. -/
@[simp, grind =]
theorem walkSupEnat_le_natCast_iff (X Y : ℕ → Ω → ℕ) (ω : Ω) (u : ℕ) :
    walkSupEnat X Y ω ≤ (u : ℕ∞) ↔
      ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)) < ((u + 1 : ℕ) : ℤ) :=
  walkSupSeq_le_natCast_iff _ u

/-- `walkSupEnat X Y ω` is finite iff the sequence of partial sums is bounded above. -/
theorem walkSupEnat_lt_top_iff_bddAbove (X Y : ℕ → Ω → ℕ) (ω : Ω) :
    walkSupEnat X Y ω < ⊤ ↔
      BddAbove (Set.range fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ))) := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 h.ne
    refine ⟨(u : ℤ), ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
    have hn := (walkSupEnat_le_natCast_iff X Y ω u).1 hu.symm.le n; omega
  · refine lt_of_le_of_lt (b := (((max 0 B).toNat : ℕ) : ℕ∞)) ?_ (WithTop.coe_lt_top _)
    rw [walkSupEnat_le_natCast_iff]; intro n
    have hn : (fun m ↦ ∑ i ∈ Finset.range (m + 1), ((X i ω : ℤ) - (Y i ω : ℤ))) n ≤ B := hB ⟨n, rfl⟩
    dsimp only at hn; omega

private lemma measurableSet_walkSupSeq_le (u : ℕ) :
    MeasurableSet {w : ℕ → ℤ | walkSupSeq w ≤ (u : ℕ∞)} := by
  have heq : {w : ℕ → ℤ | walkSupSeq w ≤ (u : ℕ∞)} =
      ⋂ n : ℕ, {w : ℕ → ℤ | ∑ i ∈ Finset.range (n + 1), w i < ((u + 1 : ℕ) : ℤ)} := by
    ext w; simp [walkSupSeq_le_natCast_iff]
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦
    measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const

private lemma measurable_walkSupSeq : Measurable walkSupSeq := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top =>
    have heq : walkSupSeq ⁻¹' {⊤} = (⋃ u : ℕ, {w : ℕ → ℤ | walkSupSeq w ≤ (u : ℕ∞)})ᶜ := by
      ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      exact ⟨fun h u ↦ by simp [h], fun h ↦ by
        cases hw : walkSupSeq w with | top => rfl | coe u => exact absurd (hw ▸ le_rfl) (h u)⟩
    rw [heq]; exact (MeasurableSet.iUnion measurableSet_walkSupSeq_le).compl
  | coe k =>
    have heq : walkSupSeq ⁻¹' {(k : ℕ∞)} = {w : ℕ → ℤ | walkSupSeq w ≤ (k : ℕ∞)} \
        ⋃ j ∈ Finset.range k, {w : ℕ → ℤ | walkSupSeq w ≤ (j : ℕ∞)} := by
      ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
      cases walkSupSeq w with
      | top => simp
      | coe m =>
        simp only [Nat.cast_inj, Nat.cast_le]
        exact ⟨fun h ↦ ⟨by omega, fun j hj ↦ by omega⟩,
          fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.1 fun hlt ↦ h2 m hlt le_rfl)⟩
    rw [heq]; exact (measurableSet_walkSupSeq_le k).diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_walkSupSeq_le j)

/-- Measurability of `walkSupEnat` for measurable claim and premium step sequences. -/
theorem measurable_walkSupEnat [MeasurableSpace Ω] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) : Measurable (walkSupEnat X Y) := by
  have hm : Measurable (fun n : ℕ ↦ (n : ℤ)) := measurable_of_countable _
  exact measurable_walkSupSeq.comp
    (measurable_pi_iff.2 fun n ↦ (hm.comp (hX n)).sub (hm.comp (hY n)))

/-- Almost-everywhere measurability of `walkSupEnat` for a.e.-measurable step sequences. -/
theorem aemeasurable_walkSupEnat [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) :
    AEMeasurable (walkSupEnat X Y) P := by
  have hm : Measurable (fun n : ℕ ↦ (n : ℤ)) := measurable_of_countable _
  exact measurable_walkSupSeq.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun n ↦ (hm.comp_aemeasurable (hX n)).sub (hm.comp_aemeasurable (hY n)))

/-- Point mass `P(walkSupEnat X Y = i)` of the nonnegative walk maximum at `i : ℕ`. -/
@[nolint defsWithUnderscore]
def walkMaxPmf [MeasurableSpace Ω] (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (i : ℕ) : ℝ :=
  P.real {ω | walkSupEnat X Y ω = (i : ℕ∞)}

/-- Definitional expansion of `walkMaxPmf`. -/
theorem walkMaxPmf_def [MeasurableSpace Ω] (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (i : ℕ) :
    walkMaxPmf P X Y i = P.real {ω | walkSupEnat X Y ω = (i : ℕ∞)} := by rfl

/-- Point masses of `walkSupEnat` are nonnegative. -/
theorem walkMaxPmf_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (i : ℕ) :
    0 ≤ walkMaxPmf P X Y i := measureReal_nonneg

/-- Point masses of `walkSupEnat` are at most `1` under a probability measure. -/
theorem walkMaxPmf_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℕ → Ω → ℕ) (i : ℕ) : walkMaxPmf P X Y i ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma nullMeasurableSet_walkSupEnat_eq [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) (i : ℕ) :
    NullMeasurableSet {ω | walkSupEnat X Y ω = (i : ℕ∞)} P :=
  (aemeasurable_walkSupEnat hX hY).nullMeasurable (measurableSet_singleton (i : ℕ∞))

private lemma measure_walkSupEnat_lt_top_eq_tsum [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) :
    P {ω | walkSupEnat X Y ω < ⊤} = ∑' i : ℕ, P {ω | walkSupEnat X Y ω = (i : ℕ∞)} := by
  have hU : {ω | walkSupEnat X Y ω < ⊤} = ⋃ i : ℕ, {ω | walkSupEnat X Y ω = (i : ℕ∞)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases walkSupEnat X Y ω with
    | top => simp
    | coe k => exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ WithTop.coe_lt_top k⟩
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint {ω | walkSupEnat X Y ω = (i : ℕ∞)} {ω | walkSupEnat X Y ω = (j : ℕ∞)} :=
    fun _ _ hij ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hij (Nat.cast_inj.1 (h1.symm.trans h2))
  rw [hU]; exact measure_iUnion₀ hdisj.aedisjoint (nullMeasurableSet_walkSupEnat_eq hX hY)

/-- Summability of the point masses `walkMaxPmf P X Y` under a finite measure. -/
theorem summable_walkMaxPmf [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) :
    Summable (walkMaxPmf P X Y) := by
  refine ENNReal.summable_toReal ?_
  rw [← measure_walkSupEnat_lt_top_eq_tsum hX hY]; exact measure_ne_top P _

/-- Total mass of `walkMaxPmf P X Y` equals the real measure of `{walkSupEnat X Y < ⊤}`. -/
theorem tsum_walkMaxPmf_eq_measureReal_lt_top [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ} (hX : ∀ n, AEMeasurable (X n) P)
    (hY : ∀ n, AEMeasurable (Y n) P) :
    ∑' i : ℕ, walkMaxPmf P X Y i = P.real {ω | walkSupEnat X Y ω < ⊤} := by
  rw [measureReal_def, measure_walkSupEnat_lt_top_eq_tsum hX hY,
    ENNReal.tsum_toReal_eq (fun i : ℕ ↦ measure_ne_top P {ω | walkSupEnat X Y ω = (i : ℕ∞)})]
  exact tsum_congr fun _ ↦ rfl

end WalkSup

/-! ### 2. Cumulative survival identities -/

section CumulativeIdentity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Ultimate survival probability at initial surplus `u + 1` equals `P(walkSupEnat X Y ≤ u)`. -/
theorem intSurvProb_succ_eq_measureReal_walkSupEnat_le (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (u : ℕ) :
    intSurvProb P X Y (u + 1) = P.real {ω | walkSupEnat X Y ω ≤ (u : ℕ∞)} := by
  rw [intSurvProb_def]; congr 1; ext ω; simp only [Set.mem_ofPred_eq, walkSupEnat_le_natCast_iff]

/-- Ultimate survival probability at `u + 1` equals the finite sum of `walkMaxPmf` up to `u`. -/
theorem intSurvProb_succ_eq_sum_walkMaxPmf (P : Measure Ω) [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) (u : ℕ) :
    intSurvProb P X Y (u + 1) = ∑ i ∈ Finset.range (u + 1), walkMaxPmf P X Y i := by
  let A : ℕ → Set Ω := fun i ↦ {ω | walkSupEnat X Y ω = (i : ℕ∞)}
  have hU : {ω | walkSupEnat X Y ω ≤ (u : ℕ∞)} = ⋃ i ∈ Finset.range (u + 1), A i := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, A]
    cases walkSupEnat X Y ω with
    | top => simp
    | coe k =>
      simp only [Nat.cast_le, Nat.cast_inj]
      exact ⟨fun hk ↦ ⟨k, by omega, rfl⟩, fun ⟨_, hi, hik⟩ ↦ by omega⟩
  have hdisj : Set.Pairwise (Finset.range (u + 1) : Set ℕ) fun a b ↦ AEDisjoint P (A a) (A b) :=
    fun _ _ _ _ hab ↦ (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [A, Set.mem_ofPred_eq] at h1 h2
      exact hab (Nat.cast_inj.1 (h1.symm.trans h2))).aedisjoint
  rw [intSurvProb_succ_eq_measureReal_walkSupEnat_le, hU, measureReal_def,
    measure_biUnion_finset₀ hdisj (fun i _ ↦ nullMeasurableSet_walkSupEnat_eq hX hY i),
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P (A i))]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- At `i = 0`, `walkMaxPmf P X Y 0` equals the ultimate survival probability at reserve `1`. -/
theorem walkMaxPmf_zero_eq (P : Measure Ω) (X Y : ℕ → Ω → ℕ) :
    walkMaxPmf P X Y 0 = intSurvProb P X Y 1 := by
  rw [intSurvProb_succ_eq_measureReal_walkSupEnat_le, walkMaxPmf_def]
  congr 1; ext ω; simp [nonpos_iff_eq_zero]

/-- Forward difference identity `walkMaxPmf P X Y (u + 1) = φ(u + 2) - φ(u + 1)`. -/
theorem walkMaxPmf_succ_eq_sub (P : Measure Ω) [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) (u : ℕ) :
    walkMaxPmf P X Y (u + 1) = intSurvProb P X Y (u + 2) - intSurvProb P X Y (u + 1) := by
  rw [intSurvProb_succ_eq_sum_walkMaxPmf P hX hY (u + 1),
    intSurvProb_succ_eq_sum_walkMaxPmf P hX hY u, Finset.sum_range_succ]; linarith

/-- As `u → ∞`, `intSurvProb P X Y u` converges to `P.real {walkSupEnat X Y < ⊤}`. -/
theorem tendsto_intSurvProb_atTop_measureReal_lt_top (P : Measure Ω) [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) :
    Tendsto (intSurvProb P X Y) atTop (𝓝 (P.real {ω | walkSupEnat X Y ω < ⊤})) := by
  rw [← tendsto_add_atTop_iff_nat 1, ← tsum_walkMaxPmf_eq_measureReal_lt_top hX hY,
    funext (intSurvProb_succ_eq_sum_walkMaxPmf P hX hY)]
  exact (summable_walkMaxPmf hX hY).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end CumulativeIdentity

/-! ### 3. Almost-sure finiteness under strict net profit -/

section NetProfitFiniteness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℕ}

private lemma stepReal_iid (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    iIndepFun (fun n ω ↦ (X n ω : ℝ) - (Y n ω : ℝ)) P ∧
      ∀ n, IdentDistrib (fun ω ↦ (X n ω : ℝ) - (Y n ω : ℝ))
        (fun ω ↦ (X 0 ω : ℝ) - (Y 0 ω : ℝ)) P P := by
  have hm_cast : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  have hm_seq : Measurable (fun (w : ℕ → ℕ) n ↦ (w n : ℝ)) :=
    measurable_pi_iff.2 fun n ↦ hm_cast.comp (measurable_pi_apply n)
  have h := step_iid_of_indep 1 (hX.comp _ fun _ ↦ hm_cast) (hY.comp _ fun _ ↦ hm_cast)
    (hXY.comp hm_seq hm_seq) (fun n ↦ (hidX n).comp hm_cast) (fun n ↦ (hidY n).comp hm_cast)
  dsimp only [Function.comp_def] at h; simpa only [one_mul] using h

/-- Under strict net profit `0 < E[Y_0 - X_0]`, the integer walk diverges a.s. to `-∞`. -/
theorem ae_tendsto_walk_atBot (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ))) atTop atBot := by
  obtain ⟨hD, hidD⟩ := stepReal_iid hY hX hXY.symm hidY hidX
  filter_upwards [ae_tendsto_sum_atTop (fun _ _ hij ↦ hD.indepFun hij) hidD
    (hintY.sub hintX) hnet] with ω hω
  rw [tendsto_atBot]; intro b
  filter_upwards [((tendsto_add_atTop_iff_nat 1).2 hω).eventually_gt_atTop (-(b : ℝ))] with n hn
  have hcast : ((∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)) : ℤ) : ℝ) =
      -(∑ i ∈ Finset.range (n + 1), ((Y i ω : ℝ) - (X i ω : ℝ))) := by
    push_cast; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact (Int.cast_lt.1 (by linarith : (_ : ℝ) < (b : ℝ))).le

private lemma bddAbove_range_of_tendsto_atBot {f : ℕ → ℤ} (hf : Tendsto f atTop atBot) :
    BddAbove (Set.range f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (eventually_le_atBot 0))
  obtain ⟨M, hM⟩ := ((Finset.range N).image f).bddAbove
  refine ⟨max M 0, ?_⟩; rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact (hM (Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_range.2 hn)))).trans
      (le_max_left M 0)
  · exact (hN n (not_lt.1 hn)).trans (le_max_right M 0)

/-- Under strict net profit `0 < E[Y_0 - X_0]`, `walkSupEnat X Y` is almost surely finite. -/
theorem ae_walkSupEnat_lt_top (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) :
    ∀ᵐ ω ∂P, walkSupEnat X Y ω < ⊤ := by
  filter_upwards [ae_tendsto_walk_atBot hX hY hXY hidX hidY hintX hintY hnet] with ω hω
  exact (walkSupEnat_lt_top_iff_bddAbove X Y ω).2 (bddAbove_range_of_tendsto_atBot hω)

/-- Under strict net profit, `{walkSupEnat X Y < ⊤}` has unit probability. -/
theorem probReal_walkSupEnat_lt_top (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) :
    P.real {ω | walkSupEnat X Y ω < ⊤} = 1 := by
  have := hX.isProbabilityMeasure
  have hae : ({ω | walkSupEnat X Y ω < ⊤} : Set Ω) =ᵐ[P] Set.univ := by
    rw [eventuallyEqSet_iff]
    filter_upwards [ae_walkSupEnat_lt_top hX hY hXY hidX hidY hintX hintY hnet] with _ hω
    simp [hω]
  rw [measureReal_congr hae, probReal_univ]

/-- Under strict net profit, the point masses `walkMaxPmf P X Y` sum to `1`. -/
theorem tsum_walkMaxPmf_eq_one (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) :
    ∑' i : ℕ, walkMaxPmf P X Y i = 1 := by
  have := hX.isProbabilityMeasure
  rw [tsum_walkMaxPmf_eq_measureReal_lt_top (fun n ↦ (hidX n).aemeasurable_fst)
      (fun n ↦ (hidY n).aemeasurable_fst),
    probReal_walkSupEnat_lt_top hX hY hXY hidX hidY hintX hintY hnet]

/-- Under strict net profit, ultimate survival probability tends to `1` as `u → ∞`. -/
theorem tendsto_intSurvProb_atTop_one (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) :
    Tendsto (intSurvProb P X Y) atTop (𝓝 1) := by
  have := hX.isProbabilityMeasure
  rw [← probReal_walkSupEnat_lt_top hX hY hXY hidX hidY hintX hintY hnet]
  exact tendsto_intSurvProb_atTop_measureReal_lt_top P (fun n ↦ (hidX n).aemeasurable_fst)
    (fun n ↦ (hidY n).aemeasurable_fst)

end NetProfitFiniteness

/-! ### 4. Lindley fixed-point identity, convolution equations, and generating expectation -/

section LindleyFixedPoint

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℕ}

/-- One-step Lindley update `(m + z)⁺` on `ℕ∞`, preserving `⊤`. -/
@[nolint defsWithUnderscore]
def lindleyStepEnat (m : ℕ∞) (z : ℤ) : ℕ∞ :=
  if m = ⊤ then ⊤ else ((max 0 ((m.toNat : ℤ) + z)).toNat : ℕ∞)

/-- Definitional expansion of `lindleyStepEnat`. -/
theorem lindleyStepEnat_def (m : ℕ∞) (z : ℤ) :
    lindleyStepEnat m z = if m = ⊤ then ⊤ else ((max 0 ((m.toNat : ℤ) + z)).toNat : ℕ∞) := by rfl

/-- `lindleyStepEnat` maps `⊤` to `⊤` for every step `z`. -/
@[simp, grind =]
theorem lindleyStepEnat_top (z : ℤ) : lindleyStepEnat ⊤ z = ⊤ := by simp [lindleyStepEnat]

/-- `lindleyStepEnat` on `(k : ℕ∞)` equals `((max 0 (k + z)).toNat : ℕ∞)`. -/
@[simp, grind =]
theorem lindleyStepEnat_natCast (k : ℕ) (z : ℤ) :
    lindleyStepEnat (k : ℕ∞) z = ((max 0 ((k : ℤ) + z)).toNat : ℕ∞) := by
  simp [lindleyStepEnat, ENat.natCast_ne_top]

/-- Pathwise Lindley shift identity relating `walkSupEnat X Y` to its tail and initial step. -/
theorem walkSupEnat_eq_lindleyStepEnat_tail {Ω₀ : Type*} (X Y : ℕ → Ω₀ → ℕ) (ω : Ω₀) :
    walkSupEnat X Y ω =
      lindleyStepEnat
        (walkSupEnat (fun n ω' ↦ X (n + 1) ω') (fun n ω' ↦ Y (n + 1) ω') ω)
        ((X 0 ω : ℤ) - (Y 0 ω : ℤ)) := by
  let X' : ℕ → Ω₀ → ℕ := fun n ω' ↦ X (n + 1) ω'
  let Y' : ℕ → Ω₀ → ℕ := fun n ω' ↦ Y (n + 1) ω'
  let z₀ : ℤ := (X 0 ω : ℤ) - (Y 0 ω : ℤ)
  cases hM' : walkSupEnat X' Y' ω with
  | top =>
    rw [lindleyStepEnat_top]; by_contra hne
    obtain ⟨B, hB⟩ := (walkSupEnat_lt_top_iff_bddAbove X Y ω).1 (lt_top_iff_ne_top.2 hne)
    refine ((walkSupEnat_lt_top_iff_bddAbove X' Y' ω).2 ⟨B - z₀, ?_⟩).ne hM'
    rintro _ ⟨m, rfl⟩
    have hm : (fun n ↦ ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ))) (m + 1) ≤ B :=
      hB ⟨m + 1, rfl⟩
    dsimp only at hm; rw [Finset.sum_range_succ'] at hm; dsimp [X', Y', z₀] at hm ⊢; omega
  | coe k =>
    rw [lindleyStepEnat_natCast]
    let target : ℕ := (max 0 ((k : ℤ) + z₀)).toNat
    have hle : walkSupEnat X Y ω ≤ (target : ℕ∞) := by
      rw [walkSupEnat_le_natCast_iff]; intro n
      cases n with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton]
        dsimp [target, z₀]; omega
      | succ m =>
        rw [Finset.sum_range_succ']
        have hm := (walkSupEnat_le_natCast_iff X' Y' ω k).1 hM'.le m
        dsimp [X', Y', target, z₀] at hm ⊢; omega
    refine le_antisymm hle ?_
    cases k with
    | zero =>
      rw [walkSupEnat_def]
      refine le_trans ?_ (le_iSup (fun n : ℕ ↦ ((max 0 (∑ i ∈ Finset.range (n + 1),
        ((X i ω : ℤ) - (Y i ω : ℤ)))).toNat : ℕ∞)) 0)
      dsimp [target, z₀]; simp
    | succ k' =>
      have hnot : ¬ walkSupEnat X' Y' ω ≤ (k' : ℕ∞) := by rw [hM', Nat.cast_le]; omega
      rw [walkSupEnat_le_natCast_iff] at hnot; push Not at hnot
      obtain ⟨m, hm_ge⟩ := hnot
      have hm_lt := (walkSupEnat_le_natCast_iff X' Y' ω (k' + 1)).1 hM'.le m
      have hm_eq : ∑ i ∈ Finset.range (m + 1), ((X' i ω : ℤ) - (Y' i ω : ℤ)) =
          ((k' + 1 : ℕ) : ℤ) := by omega
      rw [walkSupEnat_def]
      refine le_trans ?_ (le_iSup (fun n : ℕ ↦ ((max 0 (∑ i ∈ Finset.range (n + 1),
        ((X i ω : ℤ) - (Y i ω : ℤ)))).toNat : ℕ∞)) (m + 1))
      rw [Finset.sum_range_succ']; dsimp [X', Y', target, z₀] at hm_eq ⊢; rw [hm_eq]

/-- Independence of `(X 0, Y 0)` and the shifted walk maximum. -/
theorem indepFun_pair0_walkSupEnat_tail (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    IndepFun (fun ω ↦ (X 0 ω, Y 0 ω))
      (walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω)) P := by
  have hmX : ∀ n, AEMeasurable (X n) P := fun n ↦ (hidX n).aemeasurable_fst
  have hmY : ∀ n, AEMeasurable (Y n) P := fun n ↦ (hidY n).aemeasurable_fst
  have hpair := iIndepFun_comp_of_indepFun (f := Prod.mk) hX hY hXY hmX hmY measurable_id
  have hind := indepFun_head_tail_of_iIndepFun hpair (fun n ↦ (hmX n).prodMk (hmY n))
  have hsub : Measurable (fun q : ℕ × ℕ ↦ (q.1 : ℤ) - (q.2 : ℤ)) := measurable_of_countable _
  exact hind.comp measurable_id
    (measurable_walkSupSeq.comp (measurable_pi_iff.2 fun n ↦ hsub.comp (measurable_pi_apply n)))

/-- Independence of the initial step `X_0 - Y_0` and the shifted walk maximum. -/
theorem indepFun_step0_walkSupEnat_tail (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    IndepFun (fun ω ↦ (X 0 ω : ℤ) - (Y 0 ω : ℤ))
      (walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω)) P :=
  (indepFun_pair0_walkSupEnat_tail hX hY hXY hidX hidY).comp
    (show Measurable fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) from measurable_of_countable _)
    measurable_id

/-- The shifted walk maximum has the same distribution as `walkSupEnat X Y`. -/
theorem identDistrib_walkSupEnat_tail (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    IdentDistrib (walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω))
      (walkSupEnat X Y) P P := by
  obtain ⟨hZ, hidZ⟩ := stepZ_iid hX hY hXY hidX hidY
  have hmZ : ∀ n, AEMeasurable (fun ω ↦ (X n ω : ℤ) - (Y n ω : ℤ)) P :=
    fun n ↦ (hidZ n).aemeasurable_fst
  have hid_seq : IdentDistrib (fun ω n ↦ (X (n + 1) ω : ℤ) - (Y (n + 1) ω : ℤ))
      (fun ω n ↦ (X n ω : ℤ) - (Y n ω : ℤ)) P P :=
    ⟨aemeasurable_pi_iff.2 fun n ↦ hmZ (n + 1), aemeasurable_pi_iff.2 hmZ,
      map_tail_eq_of_iid hZ hidZ⟩
  exact hid_seq.comp measurable_walkSupSeq

/-- Distributional Lindley fixed-point identity for `walkSupEnat X Y`. -/
theorem identDistrib_lindleyStepEnat {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {M : Ω' → ℕ∞} {X₀ Y₀ : Ω' → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hM : IdentDistrib M (walkSupEnat X Y) P' P)
    (hZ₀ : IdentDistrib (fun ω' ↦ (X₀ ω' : ℤ) - (Y₀ ω' : ℤ))
      (fun ω ↦ (X 0 ω : ℤ) - (Y 0 ω : ℤ)) P' P)
    (hind : IndepFun M (fun ω' ↦ (X₀ ω' : ℤ) - (Y₀ ω' : ℤ)) P') :
    IdentDistrib (fun ω' ↦ lindleyStepEnat (M ω') ((X₀ ω' : ℤ) - (Y₀ ω' : ℤ)))
      (walkSupEnat X Y) P' P := by
  have := hX.isProbabilityMeasure
  let M_tail := walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω)
  have hM_tail := identDistrib_walkSupEnat_tail hX hY hXY hidX hidY
  have hind_tail := (indepFun_step0_walkSupEnat_tail hX hY hXY hidX hidY).symm
  have hpair : IdentDistrib (fun ω' ↦ (M ω', (X₀ ω' : ℤ) - (Y₀ ω' : ℤ)))
      (fun ω ↦ (M_tail ω, (X 0 ω : ℤ) - (Y 0 ω : ℤ))) P' P :=
    ⟨hM.aemeasurable_fst.prodMk hZ₀.aemeasurable_fst,
      hM_tail.aemeasurable_fst.prodMk hZ₀.aemeasurable_snd, by
      rw [hind.map_prod_eq_prod_map_map hM.aemeasurable_fst hZ₀.aemeasurable_fst,
        hind_tail.map_prod_eq_prod_map_map hM_tail.aemeasurable_fst hZ₀.aemeasurable_snd,
        hM.map_eq, hM_tail.map_eq, hZ₀.map_eq]⟩
  refine (hpair.comp (measurable_of_countable (Function.uncurry lindleyStepEnat))).trans ?_
  have heq : (Function.uncurry lindleyStepEnat ∘
      fun ω ↦ (M_tail ω, (X 0 ω : ℤ) - (Y 0 ω : ℤ))) = walkSupEnat X Y := by
    ext ω; exact (walkSupEnat_eq_lindleyStepEnat_tail X Y ω).symm
  rw [heq]; exact IdentDistrib.refl hM.aemeasurable_snd

/-- Variant of `identDistrib_lindleyStepEnat` for independent copies `X₀`, `Y₀` of `X 0`, `Y 0`. -/
theorem identDistrib_lindleyStepEnat_of_indep_pair {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {M : Ω' → ℕ∞} {X₀ Y₀ : Ω' → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hM : IdentDistrib M (walkSupEnat X Y) P' P)
    (hX₀ : IdentDistrib X₀ (X 0) P' P) (hY₀ : IdentDistrib Y₀ (Y 0) P' P)
    (hXY₀ : IndepFun X₀ Y₀ P') (hind : IndepFun M (fun ω' ↦ (X₀ ω', Y₀ ω')) P') :
    IdentDistrib (fun ω' ↦ lindleyStepEnat (M ω') ((X₀ ω' : ℤ) - (Y₀ ω' : ℤ)))
      (walkSupEnat X Y) P' P := by
  have := hX.isProbabilityMeasure
  have hsub : Measurable (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) := measurable_of_countable _
  have hp : IdentDistrib (fun ω' ↦ (X₀ ω', Y₀ ω')) (fun ω ↦ (X 0 ω, Y 0 ω)) P' P :=
    ⟨hX₀.aemeasurable_fst.prodMk hY₀.aemeasurable_fst,
      hX₀.aemeasurable_snd.prodMk hY₀.aemeasurable_snd, by
      rw [hXY₀.map_prod_eq_prod_map_map hX₀.aemeasurable_fst hY₀.aemeasurable_fst,
        (hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)).map_prod_eq_prod_map_map
          hX₀.aemeasurable_snd hY₀.aemeasurable_snd, hX₀.map_eq, hY₀.map_eq]⟩
  exact identDistrib_lindleyStepEnat hX hY hXY hidX hidY hM (hp.comp hsub)
    (hind.comp measurable_id hsub)

private lemma measure_tail_step_prod (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (i : ℕ) (S : Set ℤ) :
    P ((fun ω ↦ (walkSupEnat (fun n ω' ↦ X (n + 1) ω') (fun n ω' ↦ Y (n + 1) ω') ω,
        (X 0 ω : ℤ) - (Y 0 ω : ℤ))) ⁻¹' (({(i : ℕ∞)} : Set ℕ∞) ×ˢ S)) =
      P {ω | walkSupEnat X Y ω = (i : ℕ∞)} * P {ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) ∈ S} := by
  have := hX.isProbabilityMeasure
  have hM' := identDistrib_walkSupEnat_tail hX hY hXY hidX hidY
  have hmZ₀ := ((stepZ_iid hX hY hXY hidX hidY).2 0).aemeasurable_fst
  have hind := (indepFun_step0_walkSupEnat_tail hX hY hXY hidX hidY).symm
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [← Measure.map_apply_of_aemeasurable (hM'.aemeasurable_fst.prodMk hmZ₀)
      ((measurableSet_singleton _).prod hS),
    hind.map_prod_eq_prod_map_map hM'.aemeasurable_fst hmZ₀, Measure.prod_prod, hM'.map_eq,
    Measure.map_apply_of_aemeasurable hM'.aemeasurable_snd (measurableSet_singleton _),
    Measure.map_apply_of_aemeasurable hmZ₀ hS]; rfl

private lemma walkMaxPmf_tsum_aux (P : Measure Ω) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) (k : ℕ) :
    walkMaxPmf P X Y k = ∑' i : ℕ, walkMaxPmf P X Y i *
      P.real {ω | (max 0 ((i : ℤ) + ((X 0 ω : ℤ) - (Y 0 ω : ℤ)))).toNat = k} := by
  have := hX.isProbabilityMeasure
  let M' := walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω)
  let Z₀ : Ω → ℤ := fun ω ↦ (X 0 ω : ℤ) - (Y 0 ω : ℤ)
  have hM' := identDistrib_walkSupEnat_tail hX hY hXY hidX hidY
  have hmZ₀ : AEMeasurable Z₀ P := ((stepZ_iid hX hY hXY hidX hidY).2 0).aemeasurable_fst
  let S : ℕ → Set ℤ := fun i ↦ {z : ℤ | (max 0 ((i : ℤ) + z)).toNat = k}
  let E : ℕ → Set Ω := fun i ↦ (fun ω ↦ (M' ω, Z₀ ω)) ⁻¹' (({(i : ℕ∞)} : Set ℕ∞) ×ˢ S i)
  have hU : {ω | walkSupEnat X Y ω = (k : ℕ∞)} = ⋃ i : ℕ, E i := by
    ext ω; simp only [E, S, Set.mem_iUnion, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]; rw [walkSupEnat_eq_lindleyStepEnat_tail]
    change lindleyStepEnat (M' ω) (Z₀ ω) = (k : ℕ∞) ↔ _
    cases M' ω with
    | top => simp
    | coe i =>
      simp only [lindleyStepEnat_natCast, Nat.cast_inj]
      exact ⟨fun hk ↦ ⟨i, rfl, hk⟩, fun ⟨j, hj, hk⟩ ↦ hj ▸ hk⟩
  have hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (E i₁) (E i₂) := fun _ _ hne ↦
    Set.disjoint_left.2 fun _ h1 h2 ↦ hne (Nat.cast_inj.1 (h1.1.symm.trans h2.1))
  have hmE (i : ℕ) : NullMeasurableSet (E i) P := (hM'.aemeasurable_fst.prodMk hmZ₀).nullMeasurable
    ((measurableSet_singleton _).prod MeasurableSet.of_discrete)
  rw [walkMaxPmf_def, measureReal_def, hU, measure_iUnion₀ hdisj.aedisjoint hmE,
    ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top P (E i))]
  refine tsum_congr fun i ↦ ?_
  rw [measure_tail_step_prod hX hY hXY hidX hidY i (S i), ENNReal.toReal_mul]; rfl

/-- Summability of `walkMaxPmf P X Y i * stepCdf P (X 0) (Y 0) (-i)`. -/
theorem summable_walkMaxPmf_mul_stepCdf (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) :
    Summable fun i : ℕ ↦ walkMaxPmf P X Y i * stepCdf P (X 0) (Y 0) (-(i : ℤ)) :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (walkMaxPmf_nonneg P X Y i) (stepCdf_nonneg P (X 0) (Y 0) _))
    (fun i ↦ mul_le_mul_of_nonneg_left (stepCdf_def P (X 0) (Y 0) _ ▸
      measureReal_mono (Set.subset_univ _)) (walkMaxPmf_nonneg P X Y i))
    ((summable_walkMaxPmf hX hY).mul_right (P.real Set.univ))

/-- Discrete convolution identity for `walkMaxPmf` at `0`. -/
theorem walkMaxPmf_zero_eq_tsum (P : Measure Ω) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    walkMaxPmf P X Y 0 = ∑' i : ℕ, walkMaxPmf P X Y i * stepCdf P (X 0) (Y 0) (-(i : ℤ)) := by
  rw [walkMaxPmf_tsum_aux P hX hY hXY hidX hidY 0]; refine tsum_congr fun i ↦ ?_
  congr 1; rw [stepCdf_def]; congr 1; ext ω; simp only [Set.mem_ofPred_eq]; omega

/-- Summability of `walkMaxPmf P X Y i * stepPmf P (X 0) (Y 0) (j - i)`. -/
theorem summable_walkMaxPmf_mul_stepPmf (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) (j : ℤ) :
    Summable fun i : ℕ ↦ walkMaxPmf P X Y i * stepPmf P (X 0) (Y 0) (j - (i : ℤ)) :=
  Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (walkMaxPmf_nonneg P X Y i) (stepPmf_nonneg P (X 0) (Y 0) _))
    (fun i ↦ mul_le_mul_of_nonneg_left (stepPmf_def P (X 0) (Y 0) _ ▸
      measureReal_mono (Set.subset_univ _)) (walkMaxPmf_nonneg P X Y i))
    ((summable_walkMaxPmf hX hY).mul_right (P.real Set.univ))

/-- Discrete convolution identity for `walkMaxPmf` at `k + 1`. -/
theorem walkMaxPmf_succ_eq_tsum (P : Measure Ω) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) (k : ℕ) :
    walkMaxPmf P X Y (k + 1) =
      ∑' i : ℕ, walkMaxPmf P X Y i * stepPmf P (X 0) (Y 0) (((k + 1 : ℕ) : ℤ) - (i : ℤ)) := by
  rw [walkMaxPmf_tsum_aux P hX hY hXY hidX hidY (k + 1)]; refine tsum_congr fun i ↦ ?_
  congr 1; rw [stepPmf_def]; congr 1; ext ω; simp only [Set.mem_ofPred_eq]; omega

/-- Discrete convolution identity for `walkMaxPmf` at any `k ≥ 1`. -/
theorem walkMaxPmf_pos_eq_tsum (P : Measure Ω) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    {k : ℕ} (hk : 1 ≤ k) :
    walkMaxPmf P X Y k =
      ∑' i : ℕ, walkMaxPmf P X Y i * stepPmf P (X 0) (Y 0) ((k : ℤ) - (i : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact walkMaxPmf_succ_eq_tsum P hX hY hXY hidX hidY m

/-- Summability of the complex Lindley-step expectation series for bounded `g : ℕ → ℂ`. -/
theorem summable_walkMaxPmf_mul_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    {g : ℕ → ℂ} (hg : ∃ C : ℝ, ∀ n : ℕ, ‖g n‖ ≤ C) :
    Summable fun i : ℕ ↦ (walkMaxPmf P X Y i : ℂ) *
      ∫ ω, g (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P := by
  obtain ⟨C₀, hC₀⟩ := hg; let C : ℝ := max C₀ 0
  refine Summable.of_norm_bounded ((summable_walkMaxPmf hX hY).mul_right C) fun i ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (walkMaxPmf_nonneg P X Y i)]
  refine mul_le_mul_of_nonneg_left ?_ (walkMaxPmf_nonneg P X Y i)
  exact (norm_integral_le_of_norm_le_const (C := C)
    (Filter.Eventually.of_forall fun _ ↦ (hC₀ _).trans (le_max_left _ _))).trans_eq (by simp)

/-- Bounded complex expectation identity for the almost surely finite walk maximum. -/
theorem integral_walkSupEnat_toNat_eq_tsum (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hfin : ∀ᵐ ω ∂P, walkSupEnat X Y ω < ⊤) {g : ℕ → ℂ} (hg : ∃ C : ℝ, ∀ n : ℕ, ‖g n‖ ≤ C) :
    ∫ ω, g (walkSupEnat X Y ω).toNat ∂P = ∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) *
      ∫ ω, g (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨C₀, hC₀⟩ := hg; let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hgC (n : ℕ) : ‖g n‖ ≤ C := (hC₀ n).trans (le_max_left _ _)
  let M' := walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω)
  let Z₀ : Ω → ℤ := fun ω ↦ (X 0 ω : ℤ) - (Y 0 ω : ℤ)
  have hM' := identDistrib_walkSupEnat_tail hX hY hXY hidX hidY
  have hmZ₀ : AEMeasurable Z₀ P := ((stepZ_iid hX hY hXY hidX hidY).2 0).aemeasurable_fst
  have hind : IndepFun M' Z₀ P := (indepFun_step0_walkSupEnat_tail hX hY hXY hidX hidY).symm
  have hfin' : ∀ᵐ ω ∂P, M' ω < ⊤ := by
    rw [ae_iff]; have hm_top : MeasurableSet ({m : ℕ∞ | ¬ m < ⊤}) := MeasurableSet.of_discrete
    change P (M' ⁻¹' {m : ℕ∞ | ¬ m < ⊤}) = 0
    rw [← Measure.map_apply_of_aemeasurable hM'.aemeasurable_fst hm_top, hM'.map_eq,
      Measure.map_apply_of_aemeasurable hM'.aemeasurable_snd hm_top]
    exact ae_iff.1 hfin
  let indFn : ℕ → ℕ∞ → ℂ := fun i m ↦ if m = (i : ℕ∞) then 1 else 0
  let stepG : ℕ → ℤ → ℂ := fun i z ↦ g (max 0 ((i : ℤ) + z)).toNat
  let term : ℕ → Ω → ℂ := fun i ω ↦ indFn i (M' ω) * stepG i (Z₀ ω)
  have hm_ind (i : ℕ) : AEStronglyMeasurable (fun ω ↦ indFn i (M' ω)) P :=
    ((measurable_of_countable (indFn i)).comp_aemeasurable
      hM'.aemeasurable_fst).aestronglyMeasurable
  have hm_step (i : ℕ) : AEStronglyMeasurable (fun ω ↦ stepG i (Z₀ ω)) P :=
    ((measurable_of_countable (stepG i)).comp_aemeasurable hmZ₀).aestronglyMeasurable
  have hint_term (i : ℕ) : Integrable (term i) P :=
    (integrable_const C).mono' ((hm_ind i).mul (hm_step i)) (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [term, indFn, stepG]; split_ifs <;> simp [hgC, hC0])
  have hint_eq (i : ℕ) : ∫ ω, term i ω ∂P = (walkMaxPmf P X Y i : ℂ) *
      ∫ ω, g (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P := by
    have hind_i := hind.comp (measurable_of_countable (indFn i)) (measurable_of_countable (stepG i))
    change ∫ ω, (indFn i ∘ M') ω * (stepG i ∘ Z₀) ω ∂P = _
    rw [hind_i.integral_fun_mul_eq_mul_integral (hm_ind i) (hm_step i)]; congr 1
    · dsimp only [Function.comp_def]
      rw [← integral_map hM'.aemeasurable_fst
        (measurable_of_countable (indFn i)).aestronglyMeasurable, hM'.map_eq]
      have heq_ind : indFn i = ({(i : ℕ∞)} : Set ℕ∞).indicator (fun _ ↦ (1 : ℂ)) := by
        ext m; by_cases hm : m = (i : ℕ∞) <;> simp [indFn, hm]
      rw [heq_ind, integral_indicator_const (1 : ℂ) (measurableSet_singleton (i : ℕ∞)),
        measureReal_def, Measure.map_apply_of_aemeasurable hM'.aemeasurable_snd
          (measurableSet_singleton (i : ℕ∞)),
        walkMaxPmf_def, measureReal_def, Complex.real_smul, mul_one]; rfl
    · refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
      dsimp only [Function.comp_def, stepG, Z₀]; rw [Int.add_sub_assoc]
  let F : ℕ → Ω → ℂ := fun N ω ↦ ∑ i ∈ Finset.range N, term i ω
  have hmF (N : ℕ) : AEStronglyMeasurable (F N) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hint_term i).aestronglyMeasurable
  have hboundF (N : ℕ) : ∀ᵐ ω ∂P, ‖F N ω‖ ≤ C := Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [F, term, indFn]; cases M' ω with
    | top => simp [hC0]
    | coe k =>
      by_cases hk : k < N
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
          (fun hk' ↦ absurd (Finset.mem_range.2 hk) hk')]; simp [stepG, hgC]
      · rw [Finset.sum_eq_zero fun j hj ↦ ?_]; · simp [hC0]
        have hjk : k ≠ j := by have := Finset.mem_range.1 hj; omega
        simp [hjk]
  have htendF : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop (𝓝 (g (walkSupEnat X Y ω).toNat)) := by
    filter_upwards [hfin'] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hω.ne
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦ ?_
    dsimp only [F, term, indFn]
    rw [← hk, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hk' ↦ absurd (Finset.mem_range.2 (by omega)) hk')]
    simp only [↓reduceIte, one_mul, stepG]
    have hshift := walkSupEnat_eq_lindleyStepEnat_tail X Y ω
    change walkSupEnat X Y ω = lindleyStepEnat (M' ω) (Z₀ ω) at hshift
    rw [← hk, lindleyStepEnat_natCast] at hshift; rw [hshift, ENat.toNat_natCast]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hmF (integrable_const C)
    hboundF htendF
  have hintF : ∀ N : ℕ, Integrable (F N) P ∧ ∫ ω, F N ω ∂P = ∑ i ∈ Finset.range N,
      (walkMaxPmf P X Y i : ℂ) *
        ∫ ω, g (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P := by
    intro N; induction N with
    | zero => simp [F]
    | succ N ih =>
      have hadd : F (N + 1) = fun ω ↦ F N ω + term N ω := by ext ω; simp [F, Finset.sum_range_succ]
      rw [hadd]; exact ⟨ih.1.add (hint_term N), by
        rw [integral_add ih.1 (hint_term N), ih.2, hint_eq N, Finset.sum_range_succ]⟩
  simp_rw [fun N ↦ (hintF N).2] at hdct
  exact tendsto_nhds_unique hdct
    (summable_walkMaxPmf_mul_integral P (fun n ↦ (hidX n).aemeasurable_fst)
      (fun n ↦ (hidY n).aemeasurable_fst) ⟨C₀, hC₀⟩).hasSum.tendsto_sum_nat

end LindleyFixedPoint

/-! ### 5. Ruin when the net profit condition fails -/

section NonPositiveNetProfitRuin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℕ}

/-- Under strictly positive claim-minus-premium drift `0 < E[X_0 - Y_0]`, the integer walk diverges
almost surely to `+∞`. -/
theorem ae_tendsto_walk_atTop_of_pos_drift (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hdrift : 0 < ∫ ω, ((X 0 ω : ℝ) - (Y 0 ω : ℝ)) ∂P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ))) atTop atTop := by
  obtain ⟨hD, hidD⟩ := stepReal_iid hX hY hXY hidX hidY
  filter_upwards [ae_tendsto_sum_atTop (fun _ _ hij ↦ hD.indepFun hij) hidD
    (hintX.sub hintY) hdrift] with ω hω
  rw [tendsto_atTop]; intro b
  filter_upwards [((tendsto_add_atTop_iff_nat 1).2 hω).eventually_gt_atTop (b : ℝ)] with n hn
  have hcast : ((∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)) : ℤ) : ℝ) =
      ∑ i ∈ Finset.range (n + 1), ((X i ω : ℝ) - (Y i ω : ℝ)) := by push_cast; rfl
  rw [← hcast] at hn; exact (Int.cast_lt.1 hn).le

/-- Under `0 < E[X_0 - Y_0]`, `walkSupEnat X Y = ⊤` almost surely. -/
theorem ae_walkSupEnat_eq_top_of_pos_drift (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hdrift : 0 < ∫ ω, ((X 0 ω : ℝ) - (Y 0 ω : ℝ)) ∂P) :
    ∀ᵐ ω ∂P, walkSupEnat X Y ω = ⊤ := by
  filter_upwards [ae_tendsto_walk_atTop_of_pos_drift hX hY hXY hidX hidY hintX hintY hdrift]
    with ω hω
  by_contra hne
  obtain ⟨B, hB⟩ := (walkSupEnat_lt_top_iff_bddAbove X Y ω).1 (lt_top_iff_ne_top.2 hne)
  obtain ⟨n, hn⟩ := (hω.eventually_gt_atTop B).exists
  have hle : (fun m ↦ ∑ i ∈ Finset.range (m + 1), ((X i ω : ℤ) - (Y i ω : ℤ))) n ≤ B := hB ⟨n, rfl⟩
  dsimp only at hle; omega

/-- Under `0 < E[X_0 - Y_0]`, ultimate survival probability vanishes for every surplus `u`. -/
theorem intSurvProb_eq_zero_of_pos_drift (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hdrift : 0 < ∫ ω, ((X 0 ω : ℝ) - (Y 0 ω : ℝ)) ∂P) (u : ℕ) :
    intSurvProb P X Y u = 0 := by
  have := hX.isProbabilityMeasure
  have hsucc : intSurvProb P X Y (u + 1) = 0 := by
    rw [intSurvProb_succ_eq_measureReal_walkSupEnat_le]
    have h0 : P {ω | walkSupEnat X Y ω ≤ (u : ℕ∞)} = 0 := measure_mono_null
      (fun _ (hω : walkSupEnat X Y _ ≤ (u : ℕ∞)) ↦ by
        intro htop; exact (lt_of_le_of_lt hω (WithTop.coe_lt_top u)).ne htop)
      (ae_iff.1 (ae_walkSupEnat_eq_top_of_pos_drift hX hY hXY hidX hidY hintX hintY hdrift))
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  exact le_antisymm ((intSurvProb_mono P X Y (Nat.le_succ u)).trans_eq hsucc)
    (intSurvProb_nonneg P X Y u)

private lemma ae_all_step_eq_zero_of_ae_eq (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hzero : ∀ᵐ ω ∂P, (X 0 ω : ℤ) = (Y 0 ω : ℤ)) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (X n ω : ℤ) - (Y n ω : ℤ) = 0 := by
  obtain ⟨_, hidZ⟩ := stepZ_iid hX hY hXY hidX hidY
  rw [ae_all_iff]; intro n; rw [ae_iff]
  have hm0 : MeasurableSet ({z : ℤ | z ≠ 0}) := MeasurableSet.of_discrete
  change P ((fun ω ↦ (X n ω : ℤ) - (Y n ω : ℤ)) ⁻¹' {z : ℤ | z ≠ 0}) = 0
  rw [← Measure.map_apply_of_aemeasurable (hidZ n).aemeasurable_fst hm0, (hidZ n).map_eq,
    Measure.map_apply_of_aemeasurable (hidZ n).aemeasurable_snd hm0]
  exact measure_mono_null (fun _ (hω : (X 0 _ : ℤ) - (Y 0 _ : ℤ) ≠ 0) ↦ by intro h0; omega)
    (ae_iff.1 hzero)

/-- In the degenerate zero-step case `X_0 = Y_0` a.s., ultimate survival at reserve `0` is `0`. -/
theorem intSurvProb_zero_of_ae_eq (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hzero : ∀ᵐ ω ∂P, (X 0 ω : ℤ) = (Y 0 ω : ℤ)) : intSurvProb P X Y 0 = 0 := by
  rw [intSurvProb_def]; simp only [Nat.cast_zero]
  have h0 : P {ω | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)) < 0} = 0 :=
    measure_mono_null (fun _ (hω : ∀ n : ℕ, _) ↦ by
      intro hstep; have h00 := hω 0; simp [hstep 0] at h00)
      (ae_iff.1 (ae_all_step_eq_zero_of_ae_eq hX hY hXY hidX hidY hzero))
  rw [measureReal_def, h0, ENNReal.toReal_zero]

/-- In the degenerate zero-step case `X_0 = Y_0` a.s., ultimate survival at `u + 1` is `1`. -/
theorem intSurvProb_succ_of_ae_eq (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hzero : ∀ᵐ ω ∂P, (X 0 ω : ℤ) = (Y 0 ω : ℤ)) (u : ℕ) : intSurvProb P X Y (u + 1) = 1 := by
  have := hX.isProbabilityMeasure; rw [intSurvProb_def]
  have hae : ({ω | ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - (Y i ω : ℤ)) < ((u + 1 : ℕ) : ℤ)} : Set Ω) =ᵐ[P]
      Set.univ := by
    rw [eventuallyEqSet_iff]
    filter_upwards [ae_all_step_eq_zero_of_ae_eq hX hY hXY hidX hidY hzero] with _ hstep
    simp only [Set.mem_univ, iff_true]; intro n; rw [Finset.sum_eq_zero fun i _ ↦ hstep i]; omega
  rw [measureReal_congr hae, probReal_univ]

private def truncEnat (N : ℕ) (m : ℕ∞) : ℝ := ((min m (N : ℕ∞)).toNat : ℝ)

private def deficitFn (m : ℕ∞) (z : ℤ) : ℝ :=
  if m = ⊤ then 0 else ((max 0 (-((m.toNat : ℤ) + z))).toNat : ℝ)

private lemma truncEnat_top (N : ℕ) : truncEnat N ⊤ = (N : ℝ) := by simp [truncEnat]

private lemma truncEnat_coe (N k : ℕ) : truncEnat N (k : ℕ∞) = ((min k N : ℕ) : ℝ) := by
  have hmin : min (k : ℕ∞) (N : ℕ∞) = ((min k N : ℕ) : ℕ∞) := by
    rcases le_total k N with h | h <;> simp [h]
  rw [truncEnat, hmin, ENat.toNat_natCast]

private lemma ae_deficitFn_eq_zero_of_zero_drift (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hmean : ∫ ω, ((X 0 ω : ℝ) - (Y 0 ω : ℝ)) ∂P = 0) :
    ∀ᵐ ω ∂P, deficitFn (walkSupEnat (fun n ω' ↦ X (n + 1) ω') (fun n ω' ↦ Y (n + 1) ω') ω)
      ((X 0 ω : ℤ) - (Y 0 ω : ℤ)) = 0 := by
  have := hX.isProbabilityMeasure
  let M' := walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω)
  let Z₀ : Ω → ℤ := fun ω ↦ (X 0 ω : ℤ) - (Y 0 ω : ℤ)
  let Zℝ : Ω → ℝ := fun ω ↦ (X 0 ω : ℝ) - (Y 0 ω : ℝ)
  have hZ_cast (ω : Ω) : (Z₀ ω : ℝ) = Zℝ ω := by dsimp [Z₀, Zℝ]; push_cast; rfl
  have hintZ : Integrable Zℝ P := hintX.sub hintY
  have hM' := identDistrib_walkSupEnat_tail hX hY hXY hidX hidY
  have hmZ₀ : AEMeasurable Z₀ P := ((stepZ_iid hX hY hXY hidX hidY).2 0).aemeasurable_fst
  have hind : IndepFun M' Z₀ P := (indepFun_step0_walkSupEnat_tail hX hY hXY hidX hidY).symm
  let D : ℕ → Ω → ℝ := fun N ω ↦ truncEnat N (M' ω) - truncEnat N (lindleyStepEnat (M' ω) (Z₀ ω))
  have hint_trunc (N : ℕ) {f : Ω → ℕ∞} (hf : AEMeasurable f P) :
      Integrable (fun ω ↦ truncEnat N (f ω)) P :=
    (integrable_const (N : ℝ)).mono'
      (((measurable_of_countable (truncEnat N)).comp_aemeasurable hf).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        cases f ω with
        | top => simp [truncEnat_top]
        | coe k =>
          rw [truncEnat_coe, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.2 (Nat.min_le_right k N))
  have hintD_zero (N : ℕ) : ∫ ω, D N ω ∂P = 0 := by
    have heq_M (ω : Ω) : truncEnat N (lindleyStepEnat (M' ω) (Z₀ ω)) =
        truncEnat N (walkSupEnat X Y ω) := by rw [← walkSupEnat_eq_lindleyStepEnat_tail]
    simp_rw [D, heq_M]; have hmap := hM'.comp (measurable_of_countable (truncEnat N))
    dsimp only [Function.comp_def] at hmap
    rw [integral_sub (hint_trunc N hM'.aemeasurable_fst) (hint_trunc N hM'.aemeasurable_snd),
      hmap.integral_eq, sub_self]
  let indFin : ℕ∞ → ℝ := fun m ↦ if m = ⊤ then 0 else 1
  let Dlim : Ω → ℝ := fun ω ↦ -(indFin (M' ω) * Zℝ ω) - deficitFn (M' ω) (Z₀ ω)
  have hmD (N : ℕ) : AEStronglyMeasurable (D N) P :=
    ((hint_trunc N hM'.aemeasurable_fst).aestronglyMeasurable).sub
      ((hint_trunc N ((measurable_of_countable (Function.uncurry lindleyStepEnat)).comp_aemeasurable
        (hM'.aemeasurable_fst.prodMk hmZ₀))).aestronglyMeasurable)
  have hboundD (N : ℕ) : ∀ᵐ ω ∂P, ‖D N ω‖ ≤ ‖Zℝ ω‖ := Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [D]; cases M' ω with
    | top => simp [truncEnat_top]
    | coe k =>
      rw [lindleyStepEnat_natCast, truncEnat_coe, truncEnat_coe, ← hZ_cast ω]
      have habs : |((min k N : ℕ) : ℤ) - ((min (max 0 ((k : ℤ) + Z₀ ω)).toNat N : ℕ) : ℤ)| ≤
          |Z₀ ω| := by
        rcases le_total 0 (Z₀ ω) with hz | hz <;>
          [rw [abs_of_nonneg hz]; rw [abs_of_nonpos hz]] <;> exact abs_le.2 ⟨by omega, by omega⟩
      have hcast_le := Int.cast_le (R := ℝ).2 habs
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] at hcast_le
      simpa only [Real.norm_eq_abs] using hcast_le
  have htendD : ∀ᵐ ω ∂P, Tendsto (fun N ↦ D N ω) atTop (𝓝 (Dlim ω)) :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [D, Dlim, indFin]; cases M' ω with
      | top => simp [truncEnat_top, deficitFn]
      | coe k =>
        let k' : ℕ := (max 0 ((k : ℤ) + Z₀ ω)).toNat
        refine tendsto_atTop_of_eventually_const (i₀ := max k k') fun N hN ↦ ?_
        rw [lindleyStepEnat_natCast, truncEnat_coe, truncEnat_coe,
          Nat.min_eq_left ((le_max_left k k').trans hN),
          Nat.min_eq_left ((le_max_right k k').trans hN)]
        simp only [ENat.natCast_ne_top, ↓reduceIte, one_mul, deficitFn, ENat.toNat_natCast,
          ← hZ_cast ω]
        have hid : (k : ℤ) - ((max 0 ((k : ℤ) + Z₀ ω)).toNat : ℤ) =
            -Z₀ ω - ((max 0 (-((k : ℤ) + Z₀ ω))).toNat : ℤ) := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hid; push_cast at hR; linarith
  have hdct := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Zℝ ω‖) hmD hintZ.norm
    hboundD htendD
  simp_rw [hintD_zero] at hdct
  have hint_Dlim_zero : ∫ ω, Dlim ω ∂P = 0 := tendsto_nhds_unique hdct tendsto_const_nhds
  have hm_ind : AEStronglyMeasurable (fun ω ↦ indFin (M' ω)) P :=
    ((measurable_of_countable indFin).comp_aemeasurable hM'.aemeasurable_fst).aestronglyMeasurable
  have hint_mul : Integrable (fun ω ↦ indFin (M' ω) * Zℝ ω) P :=
    hintZ.norm.mono' (hm_ind.mul hintZ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [indFin]; split_ifs <;> simp)
  have hind_mul : IndepFun (fun ω ↦ indFin (M' ω)) Zℝ P := by
    have heqZ : Zℝ = (fun z : ℤ ↦ (z : ℝ)) ∘ Z₀ := by ext ω; exact (hZ_cast ω).symm
    rw [heqZ]; exact hind.comp (measurable_of_countable indFin) (measurable_of_countable _)
  have hint_mul_zero : ∫ ω, indFin (M' ω) * Zℝ ω ∂P = 0 := by
    rw [hind_mul.integral_fun_mul_eq_mul_integral hm_ind hintZ.aestronglyMeasurable, hmean,
      mul_zero]
  have hm_def : AEStronglyMeasurable (fun ω ↦ deficitFn (M' ω) (Z₀ ω)) P :=
    (((measurable_of_countable (Function.uncurry deficitFn)).comp_aemeasurable
      (hM'.aemeasurable_fst.prodMk hmZ₀)).aestronglyMeasurable)
  have hint_def : Integrable (fun ω ↦ deficitFn (M' ω) (Z₀ ω)) P := by
    refine hintZ.norm.mono' hm_def (Filter.Eventually.of_forall fun ω ↦ ?_)
    cases M' ω with
    | top => simp [deficitFn]
    | coe k =>
      simp only [deficitFn, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hle : ((max 0 (-((k : ℤ) + Z₀ ω))).toNat : ℤ) ≤ |Z₀ ω| := by
        rcases le_total 0 (Z₀ ω) with hz | hz <;>
          [rw [abs_of_nonneg hz]; rw [abs_of_nonpos hz]] <;> omega
      have hR := Int.cast_le (R := ℝ).2 hle
      simp only [Int.cast_natCast, Int.cast_abs, ← Real.norm_eq_abs, hZ_cast ω] at hR; exact hR
  have hint_def_zero : ∫ ω, deficitFn (M' ω) (Z₀ ω) ∂P = 0 := by
    have hneg_int : Integrable (fun ω ↦ -(indFin (M' ω) * Zℝ ω)) P := hint_mul.neg
    have hneg0 : ∫ ω, -(indFin (M' ω) * Zℝ ω) ∂P = 0 := by
      rw [integral_neg, hint_mul_zero, neg_zero]
    change ∫ ω, (-(indFin (M' ω) * Zℝ ω) - deficitFn (M' ω) (Z₀ ω)) ∂P = 0 at hint_Dlim_zero
    rw [integral_sub hneg_int hint_def, hneg0] at hint_Dlim_zero; linarith
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ deficitFn (M' ω) (Z₀ ω) :=
    Filter.Eventually.of_forall fun _ ↦ by dsimp only [deficitFn]; split_ifs <;> positivity
  exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_def).1 hint_def_zero

/-- For a nondegenerate zero-drift integer walk, ultimate survival vanishes for every `u`. -/
theorem intSurvProb_eq_zero_of_zero_drift (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hmean : ∫ ω, ((X 0 ω : ℝ) - (Y 0 ω : ℝ)) ∂P = 0)
    (hnondeg : ¬ ∀ᵐ ω ∂P, (X 0 ω : ℤ) = (Y 0 ω : ℤ)) (u : ℕ) :
    intSurvProb P X Y u = 0 := by
  have := hX.isProbabilityMeasure
  let M' := walkSupEnat (fun n ω ↦ X (n + 1) ω) (fun n ω ↦ Y (n + 1) ω)
  let Z₀ : Ω → ℤ := fun ω ↦ (X 0 ω : ℤ) - (Y 0 ω : ℤ)
  have hdef0 := ae_deficitFn_eq_zero_of_zero_drift hX hY hXY hidX hidY hintX hintY hmean
  have hneg_ne : P {ω | Z₀ ω ≤ -1} ≠ 0 := by
    intro h0; apply hnondeg
    have heq_neg : {ω | ¬ 0 ≤ Z₀ ω} = {ω | Z₀ ω ≤ -1} := by
      ext ω; simp only [Set.mem_ofPred_eq]; omega
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (X 0 ω : ℝ) - (Y 0 ω : ℝ) := by
      filter_upwards [ae_iff.2 (heq_neg.symm ▸ h0 : P {ω | ¬ 0 ≤ Z₀ ω} = 0)] with ω hω
      have hR : ((0 : ℤ) : ℝ) ≤ (Z₀ ω : ℝ) := Int.cast_le.2 hω
      simpa [Z₀] using hR
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (hintX.sub hintY)).1 hmean] with ω hω
    have hZ : (((X 0 ω : ℤ) - (Y 0 ω : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; exact hω
    have := Int.cast_inj.1 hZ; omega
  have hpmf0 : ∀ k : ℕ, P {ω | walkSupEnat X Y ω = (k : ℕ∞)} = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      let B : Set Ω := (fun ω ↦ (M' ω, Z₀ ω)) ⁻¹' (({(k : ℕ∞)} : Set ℕ∞) ×ˢ {z : ℤ | z ≤ -1})
      have hPB := measure_tail_step_prod hX hY hXY hidX hidY k {z : ℤ | z ≤ -1}
      have hPB0 : P B = 0 := by
        cases k with
        | zero =>
          refine measure_mono_null (fun ω ⟨hMω, hZω⟩ ↦ by
            intro hdefω
            simp only [Set.mem_singleton_iff] at hMω; simp only [Set.mem_ofPred_eq] at hZω
            dsimp only [M'] at hMω; rw [hMω] at hdefω; simp [deficitFn] at hdefω
            dsimp only [Z₀] at hZω; omega) (ae_iff.1 hdef0)
        | succ k' =>
          have hsub : B ⊆ ⋃ j ∈ Finset.range (k' + 1), {ω | walkSupEnat X Y ω = (j : ℕ∞)} := by
            rintro ω ⟨hMω, hZω⟩
            simp only [Set.mem_singleton_iff] at hMω; simp only [Set.mem_ofPred_eq] at hZω
            simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
            have hsh := walkSupEnat_eq_lindleyStepEnat_tail X Y ω
            change walkSupEnat X Y ω = lindleyStepEnat (M' ω) (Z₀ ω) at hsh
            rw [hMω, lindleyStepEnat_natCast] at hsh
            exact ⟨(max 0 (((k' + 1 : ℕ) : ℤ) + Z₀ ω)).toNat, by omega, hsh⟩
          exact measure_mono_null hsub
            ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun j hj ↦
              ih j (Finset.mem_range.1 hj))
      exact (mul_eq_zero.1 (hPB.symm.trans hPB0)).resolve_right hneg_ne
  have hsucc : intSurvProb P X Y (u + 1) = 0 := by
    rw [intSurvProb_succ_eq_sum_walkMaxPmf P
      (fun n ↦ (hidX n).aemeasurable_fst) (fun n ↦ (hidY n).aemeasurable_fst) u]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [walkMaxPmf_def, measureReal_def, hpmf0 i, ENNReal.toReal_zero]
  exact le_antisymm ((intSurvProb_mono P X Y (Nat.le_succ u)).trans_eq hsucc)
    (intSurvProb_nonneg P X Y u)

/-- Whenever `0 ≤ E[X_0 - Y_0]` and `¬(X_0 = Y_0` a.s.), ultimate survival vanishes for all `u`. -/
theorem intSurvProb_eq_zero_of_nonneg_drift (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hdrift : 0 ≤ ∫ ω, ((X 0 ω : ℝ) - (Y 0 ω : ℝ)) ∂P)
    (hnondeg : ¬ ∀ᵐ ω ∂P, (X 0 ω : ℤ) = (Y 0 ω : ℤ)) (u : ℕ) :
    intSurvProb P X Y u = 0 := by
  rcases hdrift.eq_or_lt with hzero | hpos
  · exact intSurvProb_eq_zero_of_zero_drift hX hY hXY hidX hidY hintX hintY hzero.symm hnondeg u
  · exact intSurvProb_eq_zero_of_pos_drift hX hY hXY hidX hidY hintX hintY hpos u

end NonPositiveNetProfitRuin

end Papers.arxiv_2306_16897
