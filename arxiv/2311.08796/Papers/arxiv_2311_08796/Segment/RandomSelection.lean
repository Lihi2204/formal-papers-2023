module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2311_08796.Segment.CanonicalLaw
public import Papers.arxiv_2311_08796.Segment.RandomStopping

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampled Meeting-Time Martingale and Almost Sure Convergence for Random-Selection LERRW on $P_3$

Sampled left-edge weight proportion `randMartingale` ($M_n^{\mathrm{rd}} = N_{\tau_n}$), its
stopped-history and natural filtrations (`randStoppedHistory`, `randNaturalFiltration`), its
almost sure limit `randLimit` ($M_\infty^{\mathrm{rd}}$), the bounded martingale property and
almost sure convergence of $(M_n^{\mathrm{rd}})_{n \ge 0}$ (Lemma `lem:two_pl_urn_mart_rand` and
Theorem `thm:randwalkersmain` (i)), almost sure convergence $\lim_{n \to \infty} N_n =
M_\infty^{\mathrm{rd}}$ via the exponential return-time tail and first Borel--Cantelli lemma
(Theorem `thm:randwalkersmain` (iii)), and unconditional specializations to
`(multiCoord, randomSegmentMeasure)`, formalized from Gantert--Michel--Reis
(`arXiv:2311.08796v1`, §3.2 & §3.4).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Sampled Proportion $M_n^{\mathrm{rd}} = N_{\tau_n}$, Filtrations, and Limit Candidate -/

/-- Sampled left-edge weight proportion `M_n^{\mathrm{rd}} = N_{\tau_n}` evaluated at the `n`-th
simultaneous center-return time (`main.tex`, lines 790--792, 1088--1090). -/
noncomputable def randMartingale {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  leftProportion X (randMeetingTime X n ω) ω
/-- Unfolding identity for `randMartingale`. -/
theorem randMartingale_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randMartingale X n ω = leftProportion X (randMeetingTime X n ω) ω := by rfl
/-- At `n = 0`, `M_0^{\mathrm{rd}} = N_0 = 1 / 2`. -/
@[simp] theorem randMartingale_zero {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    randMartingale X 0 ω = 1 / 2 := by simp [randMartingale_def]
/-- Strict positivity `0 < randMartingale X n ω`. -/
theorem randMartingale_pos {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    0 < randMartingale X n ω := leftProportion_pos X _ ω
/-- Strict upper bound `randMartingale X n ω < 1`. -/
theorem randMartingale_lt_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randMartingale X n ω < 1 := leftProportion_lt_one X _ ω
/-- Membership of `randMartingale X n ω` in `(0, 1)`. -/
theorem randMartingale_mem_Ioo {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randMartingale X n ω ∈ Set.Ioo 0 1 := leftProportion_mem_Ioo X _ ω
/-- Nonnegativity `0 ≤ randMartingale X n ω`. -/
theorem randMartingale_nonneg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    0 ≤ randMartingale X n ω := leftProportion_nonneg X _ ω
/-- Upper bound `randMartingale X n ω ≤ 1`. -/
theorem randMartingale_le_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randMartingale X n ω ≤ 1 := leftProportion_le_one X _ ω

/-- Filtration `(ℋ_{\tau_n})_{n ≥ 0}` of stopped σ-algebras associated with `randMeetingENat X`. -/
noncomputable def randStoppedHistory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ where
  seq n := (isStoppingTime_randMeetingENat X hX n).measurableSpace
  mono' _ _ hij := IsStoppingTime.measurableSpace_mono _ _ (randMeetingENat_mono X hij)
  le' n := (isStoppingTime_randMeetingENat X hX n).measurableSpace_le

/-- Evaluation of `randStoppedHistory` at index `n`. -/
@[simp] theorem randStoppedHistory_apply {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    randStoppedHistory X hX n = (isStoppingTime_randMeetingENat X hX n).measurableSpace := by rfl

/-- Measurability of `randMartingale X n` with respect to `randStoppedHistory X hX n`. -/
theorem measurable_randMartingale_stoppedHistory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable[randStoppedHistory X hX n] (randMartingale X n) := by
  intro t ht; rw [randStoppedHistory_apply]
  have hpiece : ∀ m : ℕ, MeasurableSet[segmentHistory X hX m]
      (randMartingale X n ⁻¹' t ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}) := fun m ↦ by
    have heq : randMartingale X n ⁻¹' t ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)} =
        leftProportion X m ⁻¹' t ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, randMartingale_def,
        randMeetingTime_def]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩⟩
    rw [heq]; exact (measurable_leftProportion_history hX m ht).inter
      (measurableSet_randMeetingENat_eq X hX n m)
  refine ⟨?_, fun i ↦ ?_⟩
  · have htop_meas : MeasurableSet[⨆ m, segmentHistory X hX m]
        {ω | randMeetingENat X n ω = (⊤ : ℕ∞)} := by
      have heq : {ω | randMeetingENat X n ω = (⊤ : ℕ∞)} =
          (⋃ m : ℕ, {ω | randMeetingENat X n ω = (m : ℕ∞)})ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
        cases randMeetingENat X n ω using ENat.recTopCoe with
        | top => simp
        | coe m => simp
      rw [heq]; exact (MeasurableSet.iUnion fun m ↦
        le_iSup (segmentHistory X hX) m _ (measurableSet_randMeetingENat_eq X hX n m)).compl
    have hsplit : randMartingale X n ⁻¹' t =
        (⋃ m : ℕ, randMartingale X n ⁻¹' t ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}) ∪
        (leftProportion X 0 ⁻¹' t ∩ {ω | randMeetingENat X n ω = (⊤ : ℕ∞)}) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      cases hτ : randMeetingENat X n ω using ENat.recTopCoe with
      | top => simp [randMartingale_def, randMeetingTime_def, hτ]
      | coe m =>
        simp only [ENat.natCast_inj, ENat.natCast_ne_top, and_false, or_false]
        exact ⟨fun htω ↦ ⟨m, htω, rfl⟩, fun ⟨_, htω, _⟩ ↦ htω⟩
    rw [hsplit]
    exact (MeasurableSet.iUnion fun m ↦ le_iSup (segmentHistory X hX) m _ (hpiece m)).union
      ((le_iSup (segmentHistory X hX) 0 _ (measurable_leftProportion_history hX 0 ht)).inter
        htop_meas)
  · have hle_eq : randMartingale X n ⁻¹' t ∩ {ω | randMeetingENat X n ω ≤ (i : WithTop ℕ)} =
        ⋃ m ∈ Finset.range (i + 1),
          (randMartingale X n ⁻¹' t ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_range]
      cases randMeetingENat X n ω using ENat.recTopCoe with
      | top =>
        change (_ ∧ (⊤ : ℕ∞) ≤ (i : ℕ∞)) ↔ _
        simp
      | coe m =>
        change (_ ∧ (m : ℕ∞) ≤ (i : ℕ∞)) ↔ _
        simp only [Nat.cast_le, ENat.natCast_inj]
        exact ⟨fun ⟨htω, hmi⟩ ↦ ⟨m, Nat.lt_succ_of_le hmi, htω, rfl⟩,
          fun ⟨k, hki, htω, hmk⟩ ↦ ⟨htω, hmk ▸ Nat.le_of_lt_succ hki⟩⟩
    exact hle_eq ▸ Finset.measurableSet_biUnion _ fun m hm ↦
      ((segmentHistory X hX).mono (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) _ (hpiece m)

/-- Strong measurability of `randMartingale X n` with respect to `randStoppedHistory X hX n`. -/
theorem stronglyMeasurable_randMartingale_stoppedHistory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    StronglyMeasurable[randStoppedHistory X hX n] (randMartingale X n) :=
  (measurable_randMartingale_stoppedHistory hX n).stronglyMeasurable

/-- Ambient measurability of `randMartingale X n`. -/
theorem measurable_randMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable (randMartingale X n) :=
  (measurable_randMartingale_stoppedHistory hX n).mono ((randStoppedHistory X hX).le n) le_rfl

/-- Integrability of `randMartingale X n` under any finite measure `P`. -/
theorem integrable_randMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (P : Measure Ω)
    [IsFiniteMeasure P] (n : ℕ) :
    Integrable (randMartingale X n) P :=
  Integrable.of_bound (measurable_randMartingale hX n).aestronglyMeasurable 1 <|
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (randMartingale_nonneg X n ω)]
      exact randMartingale_le_one X n ω

/-- Natural filtration `ℱ_n^{\mathrm{rd}} = σ(M_0^{\mathrm{rd}}, …, M_n^{\mathrm{rd}})` generated
by `randMartingale X` (`main.tex`, line 1093). -/
noncomputable def randNaturalFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ :=
  Filtration.natural (randMartingale X) fun n ↦ (measurable_randMartingale hX n).stronglyMeasurable
/-- Unfolding identity for `randNaturalFiltration`. -/
theorem randNaturalFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) :
    randNaturalFiltration X hX = Filtration.natural (randMartingale X)
      (fun n ↦ (measurable_randMartingale hX n).stronglyMeasurable) := by rfl
/-- Inclusion `randNaturalFiltration X hX n ≤ randStoppedHistory X hX n` for every `n`. -/
theorem randNaturalFiltration_le_stoppedHistory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    randNaturalFiltration X hX n ≤ randStoppedHistory X hX n := by
  rw [randNaturalFiltration_def]; exact iSup₂_le fun k hk ↦ Measurable.comap_le
    ((measurable_randMartingale_stoppedHistory hX k).mono
      ((randStoppedHistory X hX).mono hk) le_rfl)

/-- Pointwise limit candidate `M_∞^{\mathrm{rd}}(ω) := (limsup_n ENNReal.ofReal (M_n^{\mathrm{rd}}
(ω))).toReal` (`main.tex`, lines 797--799, 1111--1113). -/
noncomputable def randLimit {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) : ℝ :=
  (Filter.limsup (fun n ↦ ENNReal.ofReal (randMartingale X n ω)) atTop).toReal
/-- Unfolding identity for `randLimit`. -/
theorem randLimit_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    randLimit X ω =
      (Filter.limsup (fun n ↦ ENNReal.ofReal (randMartingale X n ω)) atTop).toReal := by rfl
/-- Measurability of `randLimit X`. -/
theorem measurable_randLimit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    Measurable (randLimit X) :=
  (Measurable.limsup fun n ↦ (measurable_randMartingale hX n).ennreal_ofReal).ennreal_toReal
/-- Nonnegativity `0 ≤ randLimit X ω`. -/
theorem randLimit_nonneg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    0 ≤ randLimit X ω := ENNReal.toReal_nonneg
/-- Upper bound `randLimit X ω ≤ 1`. -/
theorem randLimit_le_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    randLimit X ω ≤ 1 := by
  rw [randLimit_def, ← ENNReal.toReal_one]; refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
  rw [Filter.limsup_eq]
  exact sInf_le (eventually_atTop.mpr ⟨0, fun n _ ↦
    ENNReal.ofReal_le_one.mpr (randMartingale_le_one X n ω)⟩)
/-- Whenever `M_n^{\mathrm{rd}}(ω) → L`, `randLimit X ω = L`. -/
theorem randLimit_eq_of_tendsto {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {ω : Ω} {L : ℝ}
    (ht : Tendsto (fun n ↦ randMartingale X n ω) atTop (𝓝 L)) :
    randLimit X ω = L := by
  have hL0 : 0 ≤ L := ge_of_tendsto' ht fun n ↦ randMartingale_nonneg X n ω
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (randMartingale X n ω)) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp ht
  rw [randLimit_def, hof.limsup_eq, ENNReal.toReal_ofReal hL0]

/-! ### Martingale Property and Convergence (`lem:two_pl_urn_mart_rand`, `thm:randwalkersmain`) -/

private theorem stepProb_mem_Icc_sel (pos : Fin 2 → ℤ) (wL wR : ℕ) (s : SegmentStep) :
    0 ≤ stepProb pos wL wR s ∧ stepProb pos wL wR s ≤ 1 := by
  rw [stepProb_def]; split_ifs with h1 h2 h3 h4
  · norm_num
  · refine ⟨by positivity, ?_⟩
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) wR] :
      (wL : ℝ) ≤ (wL : ℝ) + wR) (by positivity)]
  · refine ⟨by positivity, ?_⟩
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) wL] :
      (wR : ℝ) ≤ (wL : ℝ) + wR) (by positivity)]
  · norm_num
  · norm_num

private theorem pathProbFrom_mem_Icc_sel (pos : Fin 2 → ℤ) (wL wR : ℕ) (ρ : List SegmentStep) :
    0 ≤ pathProbFrom pos wL wR ρ ∧ pathProbFrom pos wL wR ρ ≤ 1 := by
  induction ρ generalizing pos wL wR with
  | nil => simp [pathProbFrom_nil]
  | cons s ρ ih =>
    rw [pathProbFrom_cons]
    rcases stepProb_mem_Icc_sel pos wL wR s with ⟨hs0, hs1⟩
    rcases ih (applyStep pos s) (if isLeftEdgeStep pos s then wL + 1 else wL)
      (if stepValid pos s && !isLeftEdgeStep pos s then wR + 1 else wR) with ⟨hρ0, hρ1⟩
    exact ⟨mul_nonneg hs0 hρ0, by nlinarith⟩

private theorem pathRatio_mem_Icc (a b : ℕ) (ρ : List SegmentStep) :
    0 ≤ pathRatio a b ρ ∧ pathRatio a b ρ ≤ 1 := by
  rw [pathRatio_def]
  have hle : (leftCrossings ρ : ℝ) ≤ (ρ.length : ℝ) := by
    exact_mod_cast leftCrossings_le_length ρ
  by_cases hden : (a : ℝ) + b + ρ.length = 0
  · rw [hden, div_zero]; norm_num
  · have hpos : 0 < (a : ℝ) + b + ρ.length := lt_of_le_of_ne (by positivity) (Ne.symm hden)
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) b]) hpos.le⟩

private theorem hasSum_half_pow_succ_sel : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    (1 / 2 : ℝ)
  norm_num at hgeom; simpa [pow_succ'] using hgeom

private theorem setLIntegral_ofReal_eq_ofReal_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hnn : ∀ ω, 0 ≤ f ω) (hle1 : ∀ ω, f ω ≤ 1) (S : Set Ω) :
    ∫⁻ ω in S, ENNReal.ofReal (f ω) ∂P = ENNReal.ofReal (∫ ω in S, f ω ∂P) := by
  have hlt : ∫⁻ ω in S, ENNReal.ofReal (f ω) ∂P < (⊤ : ℝ≥0∞) := by
    calc ∫⁻ ω in S, ENNReal.ofReal (f ω) ∂P
        ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P :=
          (setLIntegral_le_lintegral S _).trans
            (lintegral_mono fun ω ↦ ENNReal.ofReal_le_one.mpr (hle1 ω))
      _ = 1 := by simp
      _ < (⊤ : ℝ≥0∞) := ENNReal.one_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hf.aestronglyMeasurable,
    ENNReal.ofReal_toReal hlt.ne]

namespace IsRandomSegmentERRW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem setIntegral_randMartingale_succ_inter_return (h : IsRandomSegmentERRW X P)
    {n m l : ℕ} {A : Set Ω}
    (hA : MeasurableSet[randStoppedHistory X h.measurable_X n] A) (hl : 1 ≤ l) :
    ∫ ω in (A ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}) ∩
        {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)},
        randMartingale X (n + 1) ω ∂P =
      (1 / 2 : ℝ) ^ l *
        ∫ ω in A ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}, randMartingale X n ω ∂P := by
  let Am : Set Ω := A ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}
  let F : Set Ω := {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)}
  let Cyl (ρ : List SegmentStep) : Set Ω := {ω | followsStepsFrom X m ρ ω}
  have hAm_hm : MeasurableSet[segmentHistory X h.measurable_X m] Am := by
    have heq : Am = (A ∩ {ω | randMeetingENat X n ω ≤ (m : ℕ∞)}) ∩
        {ω | randMeetingENat X n ω = (m : ℕ∞)} := by
      ext ω; simp only [Am, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact (hA.2 m).inter (measurableSet_randMeetingENat_eq X h.measurable_X n m)
  have hAm_meas : MeasurableSet Am := ((segmentHistory X h.measurable_X).le m) _ hAm_hm
  have hF_meas : MeasurableSet F :=
    ((segmentHistory X h.measurable_X).le (m + 2 * l)) _
      (measurableSet_randMeetingENat_eq X h.measurable_X (n + 1) (m + 2 * l))
  have hCyl_meas : ∀ ρ, MeasurableSet (Cyl ρ) := fun ρ ↦
    ((segmentHistory X h.measurable_X).le (m + ρ.length)) _ (h.measurableSet_followsStepsFrom m ρ)
  let gRatio (ρ : List SegmentStep) (ω : Ω) : ℝ :=
    pathRatio (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ
  have hgRatio_sm : ∀ ρ, StronglyMeasurable[segmentHistory X h.measurable_X m] (gRatio ρ) :=
    fun ρ ↦ ((measurable_of_countable (f := fun p : ℕ × ℕ ↦ pathRatio p.1 p.2 ρ)).comp
      ((measurable_segmentNatWeight_history h.measurable_X m (-1)).prodMk
        (measurable_segmentNatWeight_history h.measurable_X m 0))).stronglyMeasurable
  have hgRatio_int : ∀ ρ, Integrable (gRatio ρ) P := fun ρ ↦
    Integrable.of_bound ((hgRatio_sm ρ).mono
      ((segmentHistory X h.measurable_X).le m)).aestronglyMeasurable 1 <| ae_of_all _ fun ω ↦ by
        rcases pathRatio_mem_Icc (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ with
          ⟨h0, h1⟩
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hind_ae : (Am ∩ F).indicator (randMartingale X (n + 1)) =ᵐ[P]
      fun ω ↦ ∑ ρ ∈ excursionPaths l, gRatio ρ ω * (Am ∩ Cyl ρ).indicator (1 : Ω → ℝ) ω := by
    filter_upwards [h.init_pos, h.mem_segment_ae, h.exists_followsStepsFrom_ae] with ω hinit hmem
      hex
    by_cases hωAm : ω ∈ Am
    · have horig := origin_of_randMeetingENat_eq_natCast hinit hωAm.2
      have h0 : (fun j ↦ X j m ω) = fun _ ↦ 0 := fin2_fun_ext horig.1 horig.2
      have hiff := randMeetingENat_succ_eq_add_iff_followsStepsFrom h0 hωAm.2 (hex m (2 * l)) hl
      by_cases hωF : ω ∈ F
      · rcases hiff.mp hωF with ⟨ρ₀, hρ₀, hf₀⟩
        rcases (isExcursionPath_eq_true_iff l ρ₀).mp (mem_excursionPaths.mp hρ₀) with
          ⟨_, hlen₀, hval₀, _, _⟩
        have hmemF : ω ∈ Am ∩ F := ⟨hωAm, hωF⟩; have hmem₀ : ω ∈ Am ∩ Cyl ρ₀ := ⟨hωAm, hf₀⟩
        rw [Set.indicator_of_mem hmemF, Finset.sum_eq_single ρ₀]
        · rw [Set.indicator_of_mem hmem₀, Pi.one_apply, mul_one]
          have htn1 : randMeetingTime X (n + 1) ω = m + ρ₀.length := by
            have hF' : randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞) := hωF
            rw [randMeetingTime_def, hF', ENat.toNat_natCast, hlen₀]
          have hval₀' : allStepsValidFrom (fun j ↦ X j m ω) ρ₀ = true := by
            rwa [h0, ← allStepsValid_def]
          rcases segmentNatWeight_of_followsStepsFrom (hmem m) hval₀' hf₀ with ⟨hwL, hwR⟩
          rw [h0, ← leftCrossings_def] at hwL hwR
          have hd_le : leftCrossings ρ₀ ≤ ρ₀.length := leftCrossings_le_length ρ₀
          rw [randMartingale_def, htn1, leftProportion_def, ← cast_segmentNatWeight,
            ← cast_segmentNatWeight, hwL, hwR]
          simp only [gRatio, pathRatio_def]
          refine congrArg₂ (· / ·) (by push_cast; ring) ?_
          have hnat : (segmentNatWeight X m (-1) ω + leftCrossings ρ₀) +
              (segmentNatWeight X m 0 ω + (ρ₀.length - leftCrossings ρ₀)) =
              segmentNatWeight X m (-1) ω + segmentNatWeight X m 0 ω + ρ₀.length := by omega
          exact_mod_cast hnat
        · intro ρ hρ hne
          have hlen := ((isExcursionPath_eq_true_iff l ρ).mp (mem_excursionPaths.mp hρ)).2.1
          have hnmem : ω ∉ Am ∩ Cyl ρ := fun ⟨_, hf⟩ ↦
            hne (eq_of_followsStepsFrom (hlen.trans hlen₀.symm) hf hf₀)
          simp [hnmem]
        · intro habs; exact (habs hρ₀).elim
      · have hnmem : ω ∉ Am ∩ F := fun ⟨_, hf⟩ ↦ hωF hf
        rw [Set.indicator_of_notMem hnmem, eq_comm]; refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        have hnρ : ω ∉ Am ∩ Cyl ρ := fun ⟨_, hf⟩ ↦ hωF (hiff.mpr ⟨ρ, hρ, hf⟩); simp [hnρ]
    · have hnmem : ω ∉ Am ∩ F := fun ⟨ha, _⟩ ↦ hωAm ha
      rw [Set.indicator_of_notMem hnmem, eq_comm]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      have hnρ : ω ∉ Am ∩ Cyl ρ := fun ⟨ha, _⟩ ↦ hωAm ha; simp [hnρ]
  have hterm_int : ∀ ρ ∈ excursionPaths l,
      Integrable (fun ω ↦ gRatio ρ ω * (Am ∩ Cyl ρ).indicator (1 : Ω → ℝ) ω) P := fun ρ _ ↦ by
    rw [show (fun ω ↦ gRatio ρ ω * (Am ∩ Cyl ρ).indicator (1 : Ω → ℝ) ω) =
      (Am ∩ Cyl ρ).indicator (gRatio ρ) from by ext ω; by_cases hω : ω ∈ Am ∩ Cyl ρ <;> simp [hω]]
    exact (hgRatio_int ρ).indicator (hAm_meas.inter (hCyl_meas ρ))
  have hterm_eq : ∀ ρ ∈ excursionPaths l,
      ∫ ω, gRatio ρ ω * (Am ∩ Cyl ρ).indicator (1 : Ω → ℝ) ω ∂P =
        ∫ ω in Am, pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ *
          gRatio ρ ω ∂P := fun ρ _ ↦ by
    have heq_ind : (fun ω ↦ gRatio ρ ω * (Am ∩ Cyl ρ).indicator (1 : Ω → ℝ) ω) =
        Am.indicator (gRatio ρ * (Cyl ρ).indicator (1 : Ω → ℝ)) := by
      ext ω; by_cases h1 : ω ∈ Am <;> by_cases h2 : ω ∈ Cyl ρ <;> simp [h1, h2]
    have hprod_int : Integrable (gRatio ρ * (Cyl ρ).indicator (1 : Ω → ℝ)) P := by
      rw [show gRatio ρ * (Cyl ρ).indicator (1 : Ω → ℝ) = (Cyl ρ).indicator (gRatio ρ) from by
        ext ω; by_cases hω : ω ∈ Cyl ρ <;> simp [hω]]
      exact (hgRatio_int ρ).indicator (hCyl_meas ρ)
    have hpull := condExp_mul_of_stronglyMeasurable_left (hgRatio_sm ρ) hprod_int
      ((integrable_const (1 : ℝ)).indicator (hCyl_meas ρ))
    rw [heq_ind, integral_indicator hAm_meas,
      ← setIntegral_condExp ((segmentHistory X h.measurable_X).le m) hprod_int hAm_hm]
    refine setIntegral_congr_ae hAm_meas ?_
    filter_upwards [hpull, h.condProb_followsStepsFrom m ρ, h.init_pos] with ω h1 h2 hinit hωAm
    have horig := origin_of_randMeetingENat_eq_natCast hinit hωAm.2
    have h0 : (fun j ↦ X j m ω) = fun _ ↦ 0 := fin2_fun_ext horig.1 horig.2
    simp only [Pi.mul_apply] at h1
    rw [h1, h2, h0, ← pathProb_def, mul_comm]
  have hpr_int : ∀ ρ ∈ excursionPaths l, IntegrableOn
      (fun ω ↦ pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ * gRatio ρ ω)
      Am P := fun ρ _ ↦ by
    have hp_meas : Measurable (fun ω ↦
        pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ * gRatio ρ ω) :=
      ((measurable_of_countable (f := fun p : ℕ × ℕ ↦ pathProb p.1 p.2 ρ)).comp
        (((measurable_segmentNatWeight_history h.measurable_X m (-1)).mono
            ((segmentHistory X h.measurable_X).le m) le_rfl).prodMk
          ((measurable_segmentNatWeight_history h.measurable_X m 0).mono
            ((segmentHistory X h.measurable_X).le m) le_rfl))).mul
        (((hgRatio_sm ρ).mono ((segmentHistory X h.measurable_X).le m)).measurable)
    refine (Integrable.of_bound hp_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    rcases pathProbFrom_mem_Icc_sel (fun _ ↦ 0) (segmentNatWeight X m (-1) ω)
      (segmentNatWeight X m 0 ω) ρ with ⟨hp0, hp1⟩
    rcases pathRatio_mem_Icc (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ with
      ⟨hr0, hr1⟩
    rw [pathProb_def, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 hr0)]; nlinarith
  rw [← integral_indicator (hAm_meas.inter hF_meas), integral_congr_ae hind_ae,
    integral_finsetSum _ hterm_int, Finset.sum_congr rfl hterm_eq, ← integral_finsetSum _ hpr_int]
  have hexp : ∀ ω ∈ Am,
      (∑ ρ ∈ excursionPaths l,
        pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ * gRatio ρ ω) =
      (1 / 2 : ℝ) ^ l * randMartingale X n ω := fun ω hωAm ↦ by
    have htn : randMeetingTime X n ω = m := by
      rw [randMeetingTime_def, hωAm.2, ENat.toNat_natCast]
    calc (∑ ρ ∈ excursionPaths l,
          pathProb (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ * gRatio ρ ω)
        = pathExpectation (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) l := by
          rw [pathExpectation_def]
      _ = (1 / 2 : ℝ) ^ l * ((segmentNatWeight X m (-1) ω : ℝ) /
            ((segmentNatWeight X m (-1) ω : ℝ) + segmentNatWeight X m 0 ω)) :=
          pathExpectation_eq (Nat.add_pos_left (segmentNatWeight_pos X m (-1) ω) _) hl
      _ = (1 / 2 : ℝ) ^ l * randMartingale X n ω := by
          rw [randMartingale_def, htn, leftProportion_def, cast_segmentNatWeight,
            cast_segmentNatWeight]
  rw [setIntegral_congr_fun hAm_meas hexp, integral_const_mul]

private theorem setLIntegral_randMartingale_succ_inter_sub (h : IsRandomSegmentERRW X P)
    {n l : ℕ} {A : Set Ω}
    (hA : MeasurableSet[randStoppedHistory X h.measurable_X n] A) (hl : 1 ≤ l) :
    ∫⁻ ω in A ∩ {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l},
        ENNReal.ofReal (randMartingale X (n + 1) ω) ∂P =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ l) *
        ∫⁻ ω in A, ENNReal.ofReal (randMartingale X n ω) ∂P := by
  let Dl : Set Ω := {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l}
  let Bm (m : ℕ) : Set Ω := (A ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}) ∩
    {ω | randMeetingENat X (n + 1) ω = ((m + 2 * l : ℕ) : ℕ∞)}
  let Am (m : ℕ) : Set Ω := A ∩ {ω | randMeetingENat X n ω = (m : ℕ∞)}
  have hA_meas : MeasurableSet A := ((randStoppedHistory X h.measurable_X).le n) _ hA
  have hAm_meas : ∀ m, MeasurableSet (Am m) := fun m ↦
    hA_meas.inter (((segmentHistory X h.measurable_X).le m) _
      (measurableSet_randMeetingENat_eq X h.measurable_X n m))
  have hBm_meas : ∀ m, MeasurableSet (Bm m) := fun m ↦
    (hAm_meas m).inter (((segmentHistory X h.measurable_X).le (m + 2 * l)) _
      (measurableSet_randMeetingENat_eq X h.measurable_X (n + 1) (m + 2 * l)))
  have hAm_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (Am m₁) (Am m₂) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (ENat.natCast_inj.mp (h1.2.symm.trans h2.2))
  have hBm_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (Bm m₁) (Bm m₂) :=
    fun _ _ hne ↦ (hAm_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hA_ae : (A : Set Ω) =ᵐ[P] ⋃ m : ℕ, Am m := by
    filter_upwards [h.randMeetingENat_lt_top_ae] with ω hlt
    simp only [Am, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    lift randMeetingENat X n ω to ℕ using (hlt n).ne with m
    exact ⟨fun hωA ↦ ⟨m, hωA, rfl⟩, fun ⟨_, hωA, _⟩ ↦ hωA⟩
  have hAD_ae : (A ∩ Dl : Set Ω) =ᵐ[P] ⋃ m : ℕ, Bm m := by
    filter_upwards [h.randMeetingENat_lt_top_ae, h.randMeetingTime_props_ae] with ω hlt hprops
    simp only [Dl, Bm, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hlt_t : randMeetingTime X n ω < randMeetingTime X (n + 1) ω := (hprops n).2.1
    lift randMeetingENat X n ω to ℕ using (hlt n).ne with m hm
    lift randMeetingENat X (n + 1) ω to ℕ using (hlt (n + 1)).ne with m1 hm1
    have htm : randMeetingTime X n ω = m := by rw [randMeetingTime_def, ← hm, ENat.toNat_natCast]
    have htm1 : randMeetingTime X (n + 1) ω = m1 := by
      rw [randMeetingTime_def, ← hm1, ENat.toNat_natCast]
    rw [htm, htm1] at hlt_t ⊢; simp only [ENat.natCast_inj]
    exact ⟨fun ⟨hωA, hsub⟩ ↦ ⟨m, ⟨hωA, rfl⟩, by omega⟩,
      fun ⟨k, ⟨hωA, hmk⟩, hm1k⟩ ↦ ⟨hωA, by omega⟩⟩
  rw [setLIntegral_congr hAD_ae, lintegral_iUnion hBm_meas hBm_disj]
  have hpiece : ∀ m : ℕ, ∫⁻ ω in Bm m, ENNReal.ofReal (randMartingale X (n + 1) ω) ∂P =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ l) *
        ∫⁻ ω in Am m, ENNReal.ofReal (randMartingale X n ω) ∂P := fun m ↦ by
    rw [setLIntegral_ofReal_eq_ofReal_setIntegral (measurable_randMartingale h.measurable_X (n + 1))
        (randMartingale_nonneg X (n + 1)) (randMartingale_le_one X (n + 1)) (Bm m),
      setLIntegral_ofReal_eq_ofReal_setIntegral (measurable_randMartingale h.measurable_X n)
        (randMartingale_nonneg X n) (randMartingale_le_one X n) (Am m),
      h.setIntegral_randMartingale_succ_inter_return hA hl, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hpiece]
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hAm_meas hAm_disj, ← setLIntegral_congr hA_ae]

/-- Excursion-length conditional expectation (`main.tex`, lines 1248--1249): conditioned on
`ℋ_{\tau_n}`, `𝔼[M_{n+1}^{\mathrm{rd}} · 1_{\{\tau_{n+1} - \tau_n = 2l\}} | ℋ_{\tau_n}] =
2^{-l} M_n^{\mathrm{rd}}` for all `l ≥ 1`. -/
theorem condExp_randMartingale_mul_indicator_eq (h : IsRandomSegmentERRW X P) (n : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    P[(fun ω ↦ randMartingale X (n + 1) ω *
        {ω' | randMeetingTime X (n + 1) ω' - randMeetingTime X n ω' = 2 * l}.indicator
          (1 : Ω → ℝ) ω) | randStoppedHistory X h.measurable_X n] =ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) ^ l * randMartingale X n ω := by
  let Dl : Set Ω := {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l}
  have hDl_meas : MeasurableSet Dl :=
    ((measurable_randMeetingTime h.measurable_X (n + 1)).sub
      (measurable_randMeetingTime h.measurable_X n)) (MeasurableSet.singleton _)
  let f : Ω → ℝ := fun ω ↦ randMartingale X (n + 1) ω * Dl.indicator (1 : Ω → ℝ) ω
  let g : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) ^ l * randMartingale X n ω
  have hf_eq : f = Dl.indicator (randMartingale X (n + 1)) := by
    ext ω; by_cases hω : ω ∈ Dl <;> simp [f, hω]
  have hf_int : Integrable f P := by
    rw [hf_eq]; exact (integrable_randMartingale h.measurable_X P (n + 1)).indicator hDl_meas
  have hg_sm : StronglyMeasurable[randStoppedHistory X h.measurable_X n] g :=
    stronglyMeasurable_const.mul (stronglyMeasurable_randMartingale_stoppedHistory h.measurable_X n)
  have hg_int : Integrable g P :=
    (integrable_randMartingale h.measurable_X P n).const_mul ((1 / 2 : ℝ) ^ l)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((randStoppedHistory X h.measurable_X).le n)
    hf_int (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
  intro A hA _
  have hA_meas : MeasurableSet A := ((randStoppedHistory X h.measurable_X).le n) _ hA
  have hlin := h.setLIntegral_randMartingale_succ_inter_sub hA hl
  rw [setLIntegral_ofReal_eq_ofReal_setIntegral (measurable_randMartingale h.measurable_X (n + 1))
      (randMartingale_nonneg X (n + 1)) (randMartingale_le_one X (n + 1)) (A ∩ Dl),
    setLIntegral_ofReal_eq_ofReal_setIntegral (measurable_randMartingale h.measurable_X n)
      (randMartingale_nonneg X n) (randMartingale_le_one X n) A,
    ← ENNReal.ofReal_mul (by positivity)] at hlin
  have hnn_lhs : 0 ≤ ∫ ω in A ∩ Dl, randMartingale X (n + 1) ω ∂P :=
    setIntegral_nonneg (hA_meas.inter hDl_meas) fun ω _ ↦ randMartingale_nonneg X (n + 1) ω
  have hnn_rhs : 0 ≤ (1 / 2 : ℝ) ^ l * ∫ ω in A, randMartingale X n ω ∂P :=
    mul_nonneg (by positivity) (setIntegral_nonneg hA_meas fun ω _ ↦ randMartingale_nonneg X n ω)
  have hreal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs] at hreal
  rw [integral_const_mul, show ∫ ω in A, f ω ∂P = ∫ ω in A ∩ Dl, randMartingale X (n + 1) ω ∂P
    from by rw [hf_eq, ← integral_indicator hA_meas, Set.indicator_indicator,
      integral_indicator (hA_meas.inter hDl_meas)], hreal]

private theorem setIntegral_randMartingale_eq_succ (h : IsRandomSegmentERRW X P) (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet[randStoppedHistory X h.measurable_X n] A) :
    ∫ ω in A, randMartingale X n ω ∂P = ∫ ω in A, randMartingale X (n + 1) ω ∂P := by
  let Dk (k : ℕ) : Set Ω := A ∩
    {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (k + 1)}
  have hA_meas : MeasurableSet A := ((randStoppedHistory X h.measurable_X).le n) _ hA
  have hDk_meas : ∀ k, MeasurableSet (Dk k) := fun k ↦
    hA_meas.inter (((measurable_randMeetingTime h.measurable_X (n + 1)).sub
      (measurable_randMeetingTime h.measurable_X n)) (MeasurableSet.singleton _))
  have hDk_disj : Pairwise fun k₁ k₂ : ℕ ↦ Disjoint (Dk k₁) (Dk k₂) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
      change randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (k₁ + 1) at h1
      change randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * (k₂ + 1) at h2
      exact hne (by omega)
  have hA_ae : (A : Set Ω) =ᵐ[P] ⋃ k : ℕ, Dk k := by
    filter_upwards [h.randMeetingTime_props_ae] with ω hprops
    rcases hprops n with ⟨_, hlt, ⟨l, hl_eq⟩, _, _⟩
    simp only [Dk, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hωA ↦ ⟨l - 1, hωA, by omega⟩, fun ⟨_, hωA, _⟩ ↦ hωA⟩
  have hlin : ∫⁻ ω in A, ENNReal.ofReal (randMartingale X (n + 1) ω) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (randMartingale X n ω) ∂P := by
    rw [setLIntegral_congr hA_ae, lintegral_iUnion hDk_meas hDk_disj]
    simp_rw [Dk, h.setLIntegral_randMartingale_succ_inter_sub hA (Nat.succ_pos _)]
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hasSum_half_pow_succ_sel.summable,
      hasSum_half_pow_succ_sel.tsum_eq, ENNReal.ofReal_one, one_mul]
  rw [setLIntegral_ofReal_eq_ofReal_setIntegral (measurable_randMartingale h.measurable_X (n + 1))
      (randMartingale_nonneg X (n + 1)) (randMartingale_le_one X (n + 1)) A,
    setLIntegral_ofReal_eq_ofReal_setIntegral (measurable_randMartingale h.measurable_X n)
      (randMartingale_nonneg X n) (randMartingale_le_one X n) A] at hlin
  have hreal := congrArg ENNReal.toReal hlin
  rwa [ENNReal.toReal_ofReal
      (setIntegral_nonneg hA_meas fun ω _ ↦ randMartingale_nonneg X (n + 1) ω),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA_meas fun ω _ ↦ randMartingale_nonneg X n ω),
    eq_comm] at hreal

/-- `(M_n^{\mathrm{rd}})_{n ≥ 0}` is a martingale with respect to the stopped history filtration
`randStoppedHistory` (`main.tex`, lines 1245--1255). -/
theorem martingale_randMartingale_stoppedHistory (h : IsRandomSegmentERRW X P) :
    Martingale (randMartingale X) (randStoppedHistory X h.measurable_X) P :=
  martingale_of_setIntegral_eq_succ
    (fun n ↦ stronglyMeasurable_randMartingale_stoppedHistory h.measurable_X n)
    (integrable_randMartingale h.measurable_X P)
    fun n _ hs ↦ h.setIntegral_randMartingale_eq_succ n hs

/-- **Lemma `lem:two_pl_urn_mart_rand` / Theorem `thm:randwalkersmain` (i)**
(`main.tex`, lines 796--799, 1091--1094): `(M_n^{\mathrm{rd}})_{n ≥ 0}` is a bounded martingale
with respect to its natural filtration `randNaturalFiltration`. -/
theorem martingale_randMartingale (h : IsRandomSegmentERRW X P) :
    Martingale (randMartingale X) (randNaturalFiltration X h.measurable_X) P :=
  martingale_of_setIntegral_eq_succ
    (Filtration.stronglyAdapted_natural fun n ↦
      (measurable_randMartingale h.measurable_X n).stronglyMeasurable)
    (integrable_randMartingale h.measurable_X P)
    fun n s hs ↦ h.setIntegral_randMartingale_eq_succ n
      (randNaturalFiltration_le_stoppedHistory X h.measurable_X n s hs)

/-- **Theorem `thm:randwalkersmain` (i)** (`main.tex`, lines 796--799, 1110--1113):
`M_n^{\mathrm{rd}}` converges almost surely to `randLimit X` as `n → ∞`. -/
theorem ae_tendsto_randMartingale (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ randMartingale X n ω) atTop (𝓝 (randLimit X ω)) := by
  have hbdd : ⨆ n, eLpNorm (randMartingale X n) 1 P < ⊤ :=
    (iSup_le fun n ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm
        (measurable_randMartingale h.measurable_X n).aestronglyMeasurable]
      calc ∫⁻ ω, ‖randMartingale X n ω‖ₑ ∂P
          ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω ↦ by
            rw [Real.eNorm_eq_ofReal (randMartingale_nonneg X n ω)]
            exact ENNReal.ofReal_le_one.mpr (randMartingale_le_one X n ω)
        _ = 1 := by simp).trans_lt ENNReal.one_lt_top
  filter_upwards [h.martingale_randMartingale.submartingale.exists_ae_tendsto_of_bdd hbdd] with ω
    ⟨L, hL⟩
  rwa [randLimit_eq_of_tendsto hL]

private theorem ae_eventually_abs_leftProportion_sub_randLimit_le (h : IsRandomSegmentERRW X P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, |leftProportion X m ω - randLimit X ω| ≤ ε := by
  let C (n : ℕ) : Set Ω :=
    {ω | ε * (n : ℝ) ≤ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ)}
  have hsum_ne_top : (∑' n : ℕ, P (C n)) ≠ (⊤ : ℝ≥0∞) := by
    let r : ℝ := (2 : ℝ) ^ (-(ε / 2))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hgeom : Summable (fun n : ℕ ↦ 2 * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left 2
    have hle : ∀ n : ℕ, P (C n) ≤ ENNReal.ofReal (2 * r ^ n) := fun n ↦ by
      refine (h.measure_randMeetingTime_sub_ge_le n (ε * (n : ℝ))).trans ?_
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hexp : 1 - ε * (n : ℝ) / 2 = (1 : ℝ) + (-(ε / 2)) * (n : ℝ) := by ring
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (by norm_num) (pow_nonneg hr0 n))
      hgeom]
    exact ENNReal.ofReal_lt_top
  filter_upwards [h.validSegmentStep_ae, h.randMeetingTime_props_ae, h.ae_tendsto_randMartingale,
    ae_eventually_notMem hsum_ne_top] with ω hv hprops hM hBC
  rcases Metric.tendsto_atTop.mp hM (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
  rcases eventually_atTop.mp hBC with ⟨N₂, hN₂⟩
  let N : ℕ := max (max N₁ N₂) 1
  have hbracket : ∀ d : ℕ, ∃ n ≥ N,
      randMeetingTime X n ω ≤ randMeetingTime X N ω + d ∧
      randMeetingTime X N ω + d ≤ randMeetingTime X (n + 1) ω := fun d ↦ by
    induction d with
    | zero => exact ⟨N, le_rfl, by omega, (hprops N).2.1.le⟩
    | succ d ih =>
      rcases ih with ⟨n, hnN, hlo, hhi⟩
      by_cases hlt : randMeetingTime X N ω + d < randMeetingTime X (n + 1) ω
      · exact ⟨n, hnN, by omega, by omega⟩
      · have hn1lt : randMeetingTime X (n + 1) ω < randMeetingTime X (n + 1 + 1) ω :=
          (hprops (n + 1)).2.1
        exact ⟨n + 1, by omega, by omega, by omega⟩
  refine eventually_atTop.mpr ⟨randMeetingTime X N ω, fun m hm ↦ ?_⟩
  rcases hbracket (m - randMeetingTime X N ω) with ⟨n, hnN, hlo, hhi⟩
  have hm_eq : randMeetingTime X N ω + (m - randMeetingTime X N ω) = m := by omega
  rw [hm_eq] at hlo hhi
  have hn1 : 1 ≤ n := le_trans (le_max_right _ 1) hnN
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hnN
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hnN
  let k : ℕ := m - randMeetingTime X n ω
  have hmk : randMeetingTime X n ω + k = m := by omega
  have hk_le : k ≤ randMeetingTime X (n + 1) ω - randMeetingTime X n ω := by omega
  have hBn : |leftProportion X m ω - randMartingale X n ω| ≤ ε / 2 := by
    have hstep_bd := abs_leftProportion_add_sub_le_div_sum (X := X)
      (n := randMeetingTime X n ω) (k := k) (ω := ω) fun j _ ↦ hv _
    rw [hmk, segmentWeight_sum_eq fun j _ ↦ hv j, ← randMartingale_def] at hstep_bd
    have hτ_ge : 2 * (n : ℝ) < (randMeetingTime X n ω : ℝ) + 2 := by
      have h2n_r : 2 * (n : ℝ) ≤ (randMeetingTime X n ω : ℝ) := by exact_mod_cast (hprops n).1
      linarith
    have h2n_pos : 0 < 2 * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hk_lt : (k : ℝ) < ε * (n : ℝ) := by
      have hk_r : (k : ℝ) ≤ ((randMeetingTime X (n + 1) ω - randMeetingTime X n ω : ℕ) : ℝ) := by
        exact_mod_cast hk_le
      exact lt_of_le_of_lt hk_r (lt_of_not_ge (hN₂ n hnN₂))
    calc |leftProportion X m ω - randMartingale X n ω|
        ≤ (k : ℝ) / ((randMeetingTime X n ω : ℝ) + 2) := hstep_bd
      _ ≤ (ε * (n : ℝ)) / (2 * (n : ℝ)) := div_le_div₀ (by positivity) hk_lt.le h2n_pos hτ_ge.le
      _ = ε / 2 := by have hn_ne : (n : ℝ) ≠ 0 := by linarith
                      field_simp
  have hMn : |randMartingale X n ω - randLimit X ω| < ε / 2 := by
    simpa [Real.dist_eq] using hN₁ n hnN₁
  linarith [abs_sub_le (leftProportion X m ω) (randMartingale X n ω) (randLimit X ω)]

/-- **Theorem `thm:randwalkersmain` (iii)** (`main.tex`, lines 805, 1104--1147): for the two-walker
LERRW on `P_3` with random walker selection, `leftProportion X n` converges almost surely to
`randLimit X` as `n → ∞`. -/
theorem ae_tendsto_leftProportion (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ leftProportion X n ω) atTop (𝓝 (randLimit X ω)) := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ∀ᶠ m in atTop, |leftProportion X m ω - randLimit X ω| ≤ 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦ h.ae_eventually_abs_leftProportion_sub_randLimit_le (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hinv_lt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
    linarith [(div_lt_iff₀ hε).mp hk]
  rcases eventually_atTop.mp (hω k) with ⟨M, hM⟩
  exact ⟨M, fun m hm ↦ by rw [Real.dist_eq]; exact lt_of_le_of_lt (hM m hm) hinv_lt⟩

/-- Combined **Theorem `thm:randwalkersmain`** (`main.tex`, lines 794--807):
(i) `(M_n^{\mathrm{rd}})_{n ≥ 0}` is a bounded martingale in `[0, 1]` converging a.s. to
`randLimit X`;
(ii) `ℙ(τ_{n+1} - τ_n = 2l) = 2^{-l}` for all `l ≥ 1` and `𝔼[τ_{n+1} - τ_n] = 4`;
(iii) `lim_{n → ∞} N_n = M_∞^{\mathrm{rd}}` almost surely. -/
theorem randWalkersMain (h : IsRandomSegmentERRW X P) :
    Martingale (randMartingale X) (randNaturalFiltration X h.measurable_X) P ∧
    (∀ n ω, 0 ≤ randMartingale X n ω ∧ randMartingale X n ω ≤ 1) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ randMartingale X n ω) atTop (𝓝 (randLimit X ω))) ∧
    (∀ n {l : ℕ}, 1 ≤ l →
      P.real {ω | randMeetingTime X (n + 1) ω - randMeetingTime X n ω = 2 * l} =
        (2 : ℝ) ^ (-(l : ℤ))) ∧
    (∀ n, ∫ ω, ((randMeetingTime X (n + 1) ω : ℝ) - (randMeetingTime X n ω : ℝ)) ∂P = 4) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ leftProportion X n ω) atTop (𝓝 (randLimit X ω))) :=
  ⟨h.martingale_randMartingale,
    fun n ω ↦ ⟨randMartingale_nonneg X n ω, randMartingale_le_one X n ω⟩,
    h.ae_tendsto_randMartingale,
    fun n _ hl ↦ h.prob_randMeetingTime_sub_eq n hl,
    h.integral_randMeetingTime_sub_eq_four,
    h.ae_tendsto_leftProportion⟩

end IsRandomSegmentERRW

/-! ### Unconditional Canonical Specializations on `(multiCoord, randomSegmentMeasure)` -/

/-- Unconditional canonical Lemma `lem:two_pl_urn_mart_rand` / Theorem `thm:randwalkersmain` (i):
`randMartingale multiCoord` is a martingale under `randomSegmentMeasure`. -/
theorem martingale_randMartingale_canonical :
    Martingale (randMartingale (multiCoord (K := 2)))
      (randNaturalFiltration (multiCoord (K := 2)) measurable_multiCoord) randomSegmentMeasure :=
  isRandomSegmentERRW_canonical.martingale_randMartingale
/-- Unconditional almost sure convergence of `randMartingale multiCoord` under
`randomSegmentMeasure`. -/
theorem ae_tendsto_randMartingale_canonical :
    ∀ᵐ ω ∂randomSegmentMeasure,
      Tendsto (fun n ↦ randMartingale multiCoord n ω) atTop (𝓝 (randLimit multiCoord ω)) :=
  isRandomSegmentERRW_canonical.ae_tendsto_randMartingale
/-- Unconditional canonical return-time distribution `ℙ(τ_{n+1} - τ_n = 2l) = 2^{-l}` under
`randomSegmentMeasure` (Theorem `thm:randwalkersmain` (ii)). -/
theorem prob_randMeetingTime_sub_eq_canonical (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    randomSegmentMeasure.real
        {ω | randMeetingTime multiCoord (n + 1) ω - randMeetingTime multiCoord n ω = 2 * l} =
      (2 : ℝ) ^ (-(l : ℤ)) :=
  isRandomSegmentERRW_canonical.prob_randMeetingTime_sub_eq n hl
/-- Unconditional canonical expected meeting gap `𝔼[τ_{n+1} - τ_n] = 4` under
`randomSegmentMeasure` (Theorem `thm:randwalkersmain` (ii)). -/
theorem integral_randMeetingTime_sub_eq_four_canonical (n : ℕ) :
    ∫ ω, ((randMeetingTime multiCoord (n + 1) ω : ℝ) -
        (randMeetingTime multiCoord n ω : ℝ)) ∂randomSegmentMeasure = 4 :=
  isRandomSegmentERRW_canonical.integral_randMeetingTime_sub_eq_four n
/-- Unconditional canonical Theorem `thm:randwalkersmain` (iii): `leftProportion multiCoord n`
converges almost surely to `randLimit multiCoord` under `randomSegmentMeasure`. -/
theorem ae_tendsto_leftProportion_random_canonical :
    ∀ᵐ ω ∂randomSegmentMeasure,
      Tendsto (fun n ↦ leftProportion multiCoord n ω) atTop (𝓝 (randLimit multiCoord ω)) :=
  isRandomSegmentERRW_canonical.ae_tendsto_leftProportion
/-- Unconditional combined **Theorem `thm:randwalkersmain`** on `(multiCoord,
randomSegmentMeasure)`. -/
theorem randWalkersMain_canonical :
    Martingale (randMartingale (multiCoord (K := 2)))
      (randNaturalFiltration (multiCoord (K := 2)) measurable_multiCoord) randomSegmentMeasure ∧
    (∀ n ω, 0 ≤ randMartingale multiCoord n ω ∧ randMartingale multiCoord n ω ≤ 1) ∧
    (∀ᵐ ω ∂randomSegmentMeasure,
      Tendsto (fun n ↦ randMartingale multiCoord n ω) atTop (𝓝 (randLimit multiCoord ω))) ∧
    (∀ n {l : ℕ}, 1 ≤ l →
      randomSegmentMeasure.real
        {ω | randMeetingTime multiCoord (n + 1) ω - randMeetingTime multiCoord n ω = 2 * l} =
        (2 : ℝ) ^ (-(l : ℤ))) ∧
    (∀ n, ∫ ω, ((randMeetingTime multiCoord (n + 1) ω : ℝ) -
        (randMeetingTime multiCoord n ω : ℝ)) ∂randomSegmentMeasure = 4) ∧
    (∀ᵐ ω ∂randomSegmentMeasure,
      Tendsto (fun n ↦ leftProportion multiCoord n ω) atTop (𝓝 (randLimit multiCoord ω))) :=
  isRandomSegmentERRW_canonical.randWalkersMain

end Papers.arxiv_2311_08796
end
