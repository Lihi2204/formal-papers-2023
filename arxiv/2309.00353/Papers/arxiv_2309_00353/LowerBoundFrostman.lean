module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Papers.arxiv_2309_00353.LowerBoundHolder
public import Papers.arxiv_2309_00353.UpperBound

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Papers.arxiv_2309_00353.PressureThreshold

/-!
# General-Ball Frostman Bound and Hausdorff Dimension Lower Bound (`§4.4` and Theorem 1.4)

Formalization of Section `4.4` and Theorem `1.4` of `arXiv:2309.00353` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **General-ball Frostman bound (`exists_isFrostmanMeasure_cantorMeasure`)**: upgrades the
   fundamental-interval Hölder bound `cantorMeasure_fundInterval_holder` to an explicit Frostman
   estimate `IsFrostmanMeasure μ (s - holderLoss d t B N) (ENNReal.ofReal C) r₀` on arbitrary
   closed balls via the repaired sibling gap `(1 / (6 * M)) * diam J_len` and a unified
   cylinder-packing estimate.
2. **Cantor set dimension lower bound (`le_dimH_lowerCantorSet`)**: applies the Mass Distribution
   Principle (`IsFrostmanMeasure.ofReal_le_dimH`) to `lowerCantorSet`.
3. **Cofinal lower bound (`le_dimH_constBaseSet_cofinal`)**: for every cofinal set `S ⊆ ℕ` and
   every `1 < B`, proves `ENNReal.ofReal (critDim (Ici 1) B) ≤ dimH` of the restricted limsup set
   along `S`.
4. **Theorem 1.4 (`le_dimH_constBaseSet`, `dimH_constBaseSet_eq`)**: proves
   `dimH (constBaseSet d t B) = ENNReal.ofReal (critDim (Ici 1) B)` for all `1 ≤ d` and `1 ≤ B`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Initial Gap Scale, Support Reduction, and Sibling Diameter Ratios -/

private lemma admissiblePrefix_update {d t M N : ℕ} {B s : ℝ} {n : ℕ → ℕ} {len b : ℕ}
    {a : ℕ → ℕ} (ha : admissiblePrefix d t B s M N n len a)
    (hb : stepConstraint d t B s M N n (len + 1) b) :
    admissiblePrefix d t B s M N n (len + 1) (Function.update a (len + 1) b) :=
  (admissiblePrefix_iff d t B s M N n (len + 1) (Function.update a (len + 1) b)).mpr
    fun idx h1 h2 ↦ by
      by_cases hidx : idx = len + 1
      · subst hidx; simpa using hb
      · rw [Function.update_of_ne hidx]
        exact (admissiblePrefix_iff d t B s M N n len a).mp ha idx h1 (by omega)

private lemma stepSpec_zero_eq_uBlock {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ}
    {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) :
    stepSpec d t N n 0 = .uBlock 0 := by
  have hfN : 2 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
  have hr1 : 1 ≤ rBlock d t N n 1 := le_trans (by nlinarith) (h.sq_le_rBlock hd le_rfl)
  have h0_lt : 0 < cumSteps d t N n 2 := by
    rw [cumSteps_succ, cumSteps_one, zero_add, stageSteps_eq_expanded d t N n le_rfl h.valid,
      firstUCount_def]
    simp only [↓reduceIte]; omega
  have hst : stageOfStep d t N n 0 = 1 :=
    (stageOfStep_eq_iff (N := N) h.valid le_rfl).mpr ⟨by simp, h0_lt⟩
  rw [stepSpec_def, hst]; dsimp only
  rw [cumSteps_one, Nat.sub_zero, firstUCount_def]
  simp only [↓reduceIte]
  rw [ite_eq_left_iff.mpr (fun hno ↦ by omega), zero_mul]

private lemma classifyIndex_one_two_uBlock {d t N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) {B s : ℝ}
    {n : ℕ → ℕ} (h : IsRapidSchedule d t N B s n) :
    classifyIndex d t N n 1 = .uBlock 0 0 ∧ classifyIndex d t N n 2 = .uBlock 0 1 := by
  have hfN : 2 ≤ linearGap d t N := by rw [linearGap_apply]; nlinarith
  have hsp0 := stepSpec_zero_eq_uBlock hd hN h
  exact ⟨by simpa using classifyIndex_uBlock_of_stepSpec hd (by omega) h.valid hsp0 ⟨0, by omega⟩,
    by simpa using classifyIndex_uBlock_of_stepSpec hd (by omega) h.valid hsp0 ⟨1, by omega⟩⟩

private lemma diam_fundInterval_one_ge {d t M N : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) (hM : 2 ≤ M) (hN : 2 ≤ N) {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) {y : ℝ} (hy : y ∈ lowerCantorSet d t B s M N n) :
    1 / (6 * (M : ℝ) ^ 2) ≤ Metric.diam (fundInterval d t B s M N n 1 (cfDigit y)) := by
  obtain ⟨hcls1, hcls2⟩ := classifyIndex_one_two_uBlock hd hN h
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ cfDigit y j :=
    admissiblePrefix_one_le hd hB.le (by linarith) hs1 h.valid
      (cfDigit_admissiblePrefix_of_mem_lowerCantorSet hy 1)
  have hcon1 := (mem_lowerCantorSet_iff.mp hy).2 1 le_rfl
  rw [stepConstraint_def, hcls1] at hcon1
  have hq1_le : (cfDenSeq (cfDigit y) 1 : ℝ) ≤ M := by
    rw [cfDenSeq_one]; exact_mod_cast hcon1.2
  have hq1_pos : (0 : ℝ) < cfDenSeq (cfDigit y) 1 := Nat.cast_pos.mpr (cfDenSeq_pos ha1)
  have hlo := (diam_fundInterval_uBlock_bounds (M := M) hd hB.le (by linarith) hs1 (by omega)
    h.valid le_rfl ha1 hcls2).1
  exact (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans hlo

private lemma measurableSet_lowerCantorSet (d t : ℕ) (B s : ℝ) (M N : ℕ) (n : ℕ → ℕ) :
    MeasurableSet (lowerCantorSet d t B s M N n) := by
  have heq : lowerCantorSet d t B s M N n =
      Ico (0 : ℝ) 1 ∩ ⋂ (idx : ℕ) (_ : 1 ≤ idx),
        (fun x : ℝ ↦ cfDigit x idx) ⁻¹' {b : ℕ | stepConstraint d t B s M N n idx b} := by
    ext x; simp [mem_lowerCantorSet_iff]
  rw [heq]
  exact measurableSet_Ico.inter (MeasurableSet.iInter fun idx ↦ MeasurableSet.iInter fun _ ↦
    (measurable_cfDigit idx) MeasurableSet.of_discrete)

private lemma cantorMeasure_le_inter_lowerCantorSet {d t M N : ℕ} (hd : 1 ≤ d) {B s : ℝ}
    (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N) {n : ℕ → ℕ}
    (h : IsValidSchedule d t n) (A : Set ℝ) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h A ≤
      cantorMeasure d t B s M N n hB hs0 hs1 hM h (A ∩ lowerCantorSet d t B s M N n) := by
  let μ := cantorMeasure d t B s M N n hB hs0 hs1 hM h
  let F := lowerCantorSet d t B s M N n
  have hF_meas : MeasurableSet F := measurableSet_lowerCantorSet d t B s M N n
  have hF_one : μ F = 1 := cantorMeasure_lowerCantorSet_eq_one hd hB hs0 hs1 hM hN h
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_cantorMeasure d t B s M N n hd hB hs0 hs1 hM hN h
  have hFc_zero : μ Fᶜ = 0 := by
    rw [measure_compl hF_meas (measure_ne_top μ F), measure_univ, hF_one, tsub_self]
  calc μ A ≤ μ (A ∩ F ∪ Fᶜ) := measure_mono fun z hz ↦ by
        by_cases hzf : z ∈ F
        · exact Or.inl ⟨hz, hzf⟩
        · exact Or.inr hzf
    _ ≤ μ (A ∩ F) + μ Fᶜ := measure_union_le _ _
    _ = μ (A ∩ F) := by rw [hFc_zero, add_zero]

private lemma stepHi_le_mul_stepLo {d t M N : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (hM : 2 ≤ M) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {idx : ℕ} (hidx : 1 ≤ idx) :
    stepHi d t B s M N n idx ≤ M * stepLo d t B s N n idx := by
  rw [stepHi_def, stepLo_def]
  cases hcls : classifyIndex d t N n idx with
  | uBlock _ _ => simp
  | pad2 => nlinarith
  | largeDigit k i =>
    obtain ⟨hk, -, -, -, -⟩ := classifyIndex_eq_largeDigit_imp hd h hidx hcls
    set X : ℝ := optA B d (n k) s i ^ (n k)
    have hX1 : 1 ≤ X := one_le_pow₀ (one_le_optA hB d (h.one_le hk) hs0 hs1 i)
    have hXL : X ≤ digitLo B d s n k i := by rw [digitLo_def]; exact Nat.le_ceil X
    have hUX : (digitHi B d s n k i : ℝ) ≤ 2 * X := by
      rw [digitHi_def]; exact Nat.floor_le (by linarith)
    have h2L : (digitHi B d s n k i : ℝ) ≤ 2 * (digitLo B d s n k i : ℝ) := by linarith
    have hnat : digitHi B d s n k i ≤ 2 * digitLo B d s n k i := by exact_mod_cast h2L
    exact hnat.trans (Nat.mul_le_mul_right _ hM)

private lemma diam_fundInterval_update_le {d t M N : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) (hM : 2 ≤ M) {n : ℕ → ℕ} (h : IsValidSchedule d t n)
    {len b : ℕ} (hlen : 1 ≤ len) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n (len + 1) a)
    (hb : stepConstraint d t B s M N n (len + 1) b) :
    Metric.diam (fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b)) ≤
      16 * (M : ℝ) ^ 2 * Metric.diam (fundInterval d t B s M N n (len + 1) a) := by
  have hM1 : 1 ≤ M := by omega
  let a_b := Function.update a (len + 1) b
  have ha_ext : admissiblePrefix d t B s M N n (len + 1) a_b :=
    admissiblePrefix_update (admissiblePrefix_mono (Nat.le_succ len) ha) hb
  have ha1 := admissiblePrefix_one_le hd hB hs0 hs1 h ha
  have hab1 := admissiblePrefix_one_le hd hB hs0 hs1 h ha_ext
  have hda := diam_fundInterval_eq (N := N) hd hB hs0 hs1 hM1 h (by omega : 1 ≤ len + 1) ha1
  have hdb := diam_fundInterval_eq (N := N) hd hB hs0 hs1 hM1 h (by omega : 1 ≤ len + 1) hab1
  have hqlen_eq : cfDenSeq a_b len = cfDenSeq a len :=
    cfDenSeq_congr fun j _ hj2 ↦ Function.update_of_ne (by omega : j ≠ len + 1) b a
  have hqprev_eq : cfDenPrev a_b len = cfDenPrev a len :=
    cfDenPrev_congr fun j _ hj2 ↦ Function.update_of_ne (by omega : j ≠ len + 1) b a
  have hqlen_pos : (0 : ℝ) < cfDenSeq a len :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 h2 ↦ ha1 j h1 (by omega))
  have hqprev_nn : (0 : ℝ) ≤ cfDenPrev a len := Nat.cast_nonneg _
  have hqprev_le : (cfDenPrev a len : ℝ) ≤ cfDenSeq a len := by
    exact_mod_cast cfDenPrev_le_cfDenSeq fun j h1 h2 ↦ ha1 j h1 (by omega)
  have hqa_rec : (cfDenSeq a (len + 1) : ℝ) =
      (a (len + 1) : ℝ) * cfDenSeq a len + cfDenPrev a len := by
    exact_mod_cast cfDenSeq_succ_eq_mul_add_prev a len
  have hqb_rec : (cfDenSeq a_b (len + 1) : ℝ) =
      (b : ℝ) * cfDenSeq a len + cfDenPrev a len := by
    have hrec := cfDenSeq_succ_eq_mul_add_prev a_b len
    rw [hqlen_eq, hqprev_eq] at hrec
    dsimp only [a_b] at hrec
    rw [Function.update_self] at hrec
    exact_mod_cast hrec
  set L1 := stepLo d t B s N n (len + 1)
  set U1 := stepHi d t B s M N n (len + 1)
  have hL1 : 1 ≤ L1 := one_le_stepLo hd hB hs0 hs1 h (by omega)
  have hLU1 : L1 ≤ U1 := stepLo_le_stepHi hd hB hs0 hs1 hM1 h (by omega)
  have hUM : (U1 : ℝ) ≤ (M : ℝ) * (L1 : ℝ) := by
    exact_mod_cast stepHi_le_mul_stepLo hd hB hs0 hs1 hM h (by omega : 1 ≤ len + 1)
  have ha_mem := (stepConstraint_iff_mem_Icc d t B s M N n (len + 1) (a (len + 1))).mp
    ((admissiblePrefix_iff d t B s M N n (len + 1) a).mp ha (len + 1) (by omega) le_rfl)
  have hb_mem := (stepConstraint_iff_mem_Icc d t B s M N n (len + 1) b).mp hb
  have ha_le_U1 : (a (len + 1) : ℝ) ≤ U1 := by exact_mod_cast ha_mem.2
  have hL1_le_b : (L1 : ℝ) ≤ b := by exact_mod_cast hb_mem.1
  have hU1_ge1 : (1 : ℝ) ≤ U1 := by exact_mod_cast hL1.trans hLU1
  have hqa_le_qb : (cfDenSeq a (len + 1) : ℝ) ≤ 2 * (M : ℝ) * (cfDenSeq a_b (len + 1) : ℝ) := by
    have h1 : (cfDenSeq a (len + 1) : ℝ) ≤ 2 * (U1 : ℝ) * cfDenSeq a len := by
      rw [hqa_rec]; nlinarith
    have h2 : (L1 : ℝ) * cfDenSeq a len ≤ cfDenSeq a_b (len + 1) := by
      rw [hqb_rec]; nlinarith
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have hqlen_le_qa : (cfDenSeq a len : ℝ) ≤ cfDenSeq a (len + 1) := by
    exact_mod_cast cfDenSeq_mono ha1 (Nat.le_succ len)
  set L2 := stepLo d t B s N n (len + 2)
  set U2 := stepHi d t B s M N n (len + 2)
  have hL2 : (1 : ℝ) ≤ L2 := by exact_mod_cast one_le_stepLo (N := N) hd hB hs0 hs1 h (by omega)
  have hU2 : (1 : ℝ) ≤ (U2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) U2]
  have hqb_pos : (0 : ℝ) < cfDenSeq a_b (len + 1) := Nat.cast_pos.mpr (cfDenSeq_pos hab1)
  have hqa_pos : (0 : ℝ) < cfDenSeq a (len + 1) := Nat.cast_pos.mpr (cfDenSeq_pos ha1)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hf1 : ((U2 : ℝ) + 1) * cfDenSeq a (len + 1) + cfDenSeq a len ≤
      4 * (M : ℝ) * (((U2 : ℝ) + 1) * cfDenSeq a_b (len + 1) + cfDenSeq a len) := by
    nlinarith
  have hf2 : (L2 : ℝ) * cfDenSeq a (len + 1) + cfDenSeq a len ≤
      4 * (M : ℝ) * ((L2 : ℝ) * cfDenSeq a_b (len + 1) + cfDenSeq a len) := by
    nlinarith
  have hden_a_pos : 0 < (((U2 : ℝ) + 1) * cfDenSeq a (len + 1) + cfDenSeq a len) *
      ((L2 : ℝ) * cfDenSeq a (len + 1) + cfDenSeq a len) := by positivity
  have hden_b_pos : 0 < (((U2 : ℝ) + 1) * cfDenSeq a_b (len + 1) + cfDenSeq a len) *
      ((L2 : ℝ) * cfDenSeq a_b (len + 1) + cfDenSeq a len) := by positivity
  have hden_le : (((U2 : ℝ) + 1) * cfDenSeq a (len + 1) + cfDenSeq a len) *
        ((L2 : ℝ) * cfDenSeq a (len + 1) + cfDenSeq a len) ≤
      16 * (M : ℝ) ^ 2 * ((((U2 : ℝ) + 1) * cfDenSeq a_b (len + 1) + cfDenSeq a len) *
        ((L2 : ℝ) * cfDenSeq a_b (len + 1) + cfDenSeq a len)) := by
    have hmul := mul_le_mul hf1 hf2 (by positivity) (by positivity)
    linarith
  rw [hdb, hda, Nat.add_sub_cancel, hqlen_eq, mul_div_assoc']
  change ((U2 + 1 - L2 : ℕ) : ℝ) /
      ((((U2 : ℝ) + 1) * cfDenSeq a_b (len + 1) + cfDenSeq a len) *
        ((L2 : ℝ) * cfDenSeq a_b (len + 1) + cfDenSeq a len)) ≤
    16 * (M : ℝ) ^ 2 * ((U2 + 1 - L2 : ℕ) : ℝ) /
      ((((U2 : ℝ) + 1) * cfDenSeq a (len + 1) + cfDenSeq a len) *
        ((L2 : ℝ) * cfDenSeq a (len + 1) + cfDenSeq a len))
  rw [div_le_div_iff₀ hden_b_pos hden_a_pos]
  have hnum_nn : (0 : ℝ) ≤ ((U2 + 1 - L2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hden_le hnum_nn
  linarith

/-! ### Cylinder-Packing Bound and Large-Digit Child Mass Ratio -/

private lemma card_hitting_children_le {a : ℕ → ℕ} {len : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j) {y R L_min : ℝ} (hR : 0 < R) (hL : 0 < L_min)
    (S : Finset ℕ)
    (hS : ∀ b ∈ S, 1 ≤ b ∧
      (Metric.closedBall y R ∩ closedCylinder (Function.update a (len + 1) b) (len + 1)).Nonempty ∧
      L_min ≤ Metric.diam (closedCylinder (Function.update a (len + 1) b) (len + 1))) :
    (2 * R < L_min → S.card ≤ 2) ∧ (L_min ≤ 2 * R → (S.card : ℝ) ≤ 6 * R / L_min) := by
  have hupd_pos : ∀ b, 1 ≤ b → ∀ j, 1 ≤ j → j ≤ len + 1 →
      1 ≤ Function.update a (len + 1) b j := fun b hb j h1 h2 ↦
    if hj : j = len + 1 then by subst hj; simpa using hb
    else by simpa [hj] using ha j h1 (by omega)
  by_cases hcard : S.card ≤ 2
  · refine ⟨fun _ ↦ hcard, fun hle ↦ ?_⟩
    have hSc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have h2 : (2 : ℝ) ≤ 6 * R / L_min := by rw [le_div_iff₀ hL]; linarith
    exact hSc.trans h2
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let bMin := S.min' hSne
    let bMax := S.max' hSne
    have hbMin_mem : bMin ∈ S := Finset.min'_mem S hSne
    have hbMax_mem : bMax ∈ S := Finset.max'_mem S hSne
    obtain ⟨hbMin1, ⟨zMin, hzMin_ball, hzMin_cyl⟩, -⟩ := hS bMin hbMin_mem
    obtain ⟨hbMax1, ⟨zMax, hzMax_ball, hzMax_cyl⟩, -⟩ := hS bMax hbMax_mem
    rw [Real.closedBall_eq_Icc] at hzMin_ball hzMax_ball
    rw [closedCylinder_def] at hzMin_cyl hzMax_cyl
    let Smid := (S.erase bMin).erase bMax
    have hcard_le : S.card ≤ Smid.card + 2 := by
      have h1 : (S.erase bMin).card = S.card - 1 := Finset.card_erase_of_mem hbMin_mem
      have h2 : (S.erase bMin).card ≤ Smid.card + 1 := by
        by_cases hmem : bMax ∈ S.erase bMin
        · have := Finset.card_erase_of_mem hmem; dsimp only [Smid]; omega
        · rw [show Smid = S.erase bMin from Finset.erase_eq_of_notMem hmem]; omega
      omega
    have hmid_sub : (⋃ b ∈ Smid, cylinder (Function.update a (len + 1) b) (len + 1)) ⊆
        Icc (y - R) (y + R) := by
      refine iUnion₂_subset fun b hb z hz ↦ ?_
      have hb_notMax : b ≠ bMax := (Finset.mem_erase.mp hb).1
      have hb_er : b ∈ S.erase bMin := (Finset.mem_erase.mp hb).2
      have hb_notMin : b ≠ bMin := (Finset.mem_erase.mp hb_er).1
      have hb_mem : b ∈ S := (Finset.mem_erase.mp hb_er).2
      have hlt_min : bMin < b := lt_of_le_of_ne (Finset.min'_le S b hb_mem) hb_notMin.symm
      have hlt_max : b < bMax := lt_of_le_of_ne (Finset.le_max' S b hb_mem) hb_notMax
      have hz_cl := cylinder_subset_closedCylinder _ _ hz
      rw [closedCylinder_def] at hz_cl
      rcases Nat.even_or_odd len with he | ho
      · have h1 := cylinderRight_update_le_cylinderLeft_update_of_even ha he (hS b hb_mem).1 hlt_max
        have h2 := cylinderRight_update_le_cylinderLeft_update_of_even ha he hbMin1 hlt_min
        exact ⟨by linarith [hzMax_ball.1, hzMax_cyl.2, hz_cl.1],
          by linarith [hzMin_ball.2, hzMin_cyl.1, hz_cl.2]⟩
      · have h1 := cylinderRight_update_le_cylinderLeft_update_of_odd ha ho hbMin1 hlt_min
        have h2 := cylinderRight_update_le_cylinderLeft_update_of_odd ha ho (hS b hb_mem).1 hlt_max
        exact ⟨by linarith [hzMin_ball.1, hzMin_cyl.2, hz_cl.1],
          by linarith [hzMax_ball.2, hzMax_cyl.1, hz_cl.2]⟩
    have hdisj : (Smid : Set ℕ).PairwiseDisjoint
        fun b ↦ cylinder (Function.update a (len + 1) b) (len + 1) := by
      intro b₁ hb₁ b₂ hb₂ hne
      have h1 : b₁ ∈ Ici (1 : ℕ) := (hS b₁ (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hb₁))).1
      have h2 : b₂ ∈ Ici (1 : ℕ) := (hS b₂ (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hb₂))).1
      exact pairwise_disjoint_cylinder_update ha h1 h2 hne
    have hvol_le : (Smid.card : ℝ≥0∞) * ENNReal.ofReal L_min ≤ ENNReal.ofReal (2 * R) := calc
      (Smid.card : ℝ≥0∞) * ENNReal.ofReal L_min
          = ∑ _b ∈ Smid, ENNReal.ofReal L_min := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Smid, volume (cylinder (Function.update a (len + 1) b) (len + 1)) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hb_mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
            have hpos := hupd_pos b (hS b hb_mem).1
            rw [volume_cylinder hpos, ← diam_closedCylinder hpos]
            exact ENNReal.ofReal_le_ofReal (hS b hb_mem).2.2
      _ = volume (⋃ b ∈ Smid, cylinder (Function.update a (len + 1) b) (len + 1)) :=
            (measure_biUnion_finset hdisj fun b _ ↦ measurableSet_cylinder _ _).symm
      _ ≤ volume (Icc (y - R) (y + R)) := measure_mono hmid_sub
      _ = ENNReal.ofReal (2 * R) := by rw [Real.volume_Icc]; congr 1; ring
    have hmul_le : (Smid.card : ℝ) * L_min ≤ 2 * R := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by linarith)] at hvol_le
      exact hvol_le
    refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · exfalso
      have h1 : (1 : ℝ) ≤ Smid.card := by exact_mod_cast (by omega : 1 ≤ Smid.card)
      nlinarith
    · have hmid_div : (Smid.card : ℝ) ≤ 2 * R / L_min := (le_div_iff₀ hL).mpr hmul_le
      have hSc_le : (S.card : ℝ) ≤ (Smid.card : ℝ) + 2 := by exact_mod_cast hcard_le
      have h2_le : (2 : ℝ) ≤ 4 * R / L_min := by rw [le_div_iff₀ hL]; linarith
      have hsum : 2 * R / L_min + 4 * R / L_min = 6 * R / L_min := by ring
      linarith

private lemma cantorMeasure_fundInterval_largeDigit_child_le {d t M N : ℕ} (hd : 1 ≤ d)
    {B s : ℝ} (hB : 1 ≤ B) (hs0 : 0 < s) (hs1 : s < 1) (hM : 1 ≤ M) (hN : 1 ≤ N)
    {n : ℕ → ℕ} (h : IsValidSchedule d t n) {len k i b : ℕ} (hlen : 1 ≤ len)
    (hcls : classifyIndex d t N n (len + 1) = .largeDigit k i) {a : ℕ → ℕ}
    (ha : admissiblePrefix d t B s M N n len a)
    (hb : stepConstraint d t B s M N n (len + 1) b) :
    cantorMeasure d t B s M N n hB hs0 hs1 hM h
        (fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b)) ≤
      cantorMeasure d t B s M N n hB hs0 hs1 hM h (fundInterval d t B s M N n len a) *
        ENNReal.ofReal (2 / (optA B d (n k) s i ^ (n k))) := by
  obtain ⟨hk, hi1, hin, hlen_eq, hsp⟩ := classifyIndex_eq_largeDigit_imp hd h (by omega) hcls
  let a_b := Function.update a (len + 1) b
  have ha_ext : admissiblePrefix d t B s M N n (len + 1) a_b := admissiblePrefix_update ha hb
  have hsub_eq : i * linearGap d t (n k) - 1 = len := by omega
  have hmeas_parent := cantorMeasure_fundInterval_mul_linearGap_sub_one hd hB hs0 hs1 hM hN h
    hk hi1 hin (by omega) (hsub_eq.symm ▸ ha)
  rw [hsub_eq] at hmeas_parent
  have hmeas_child := cantorMeasure_fundInterval_mul_linearGap hd hB hs0 hs1 hM hN h
    hk hi1 hin (hlen_eq ▸ ha_ext)
  rw [← hlen_eq] at hmeas_child
  have hprod_eq : ∏ p ∈ Finset.range (largeStepIdx d t N n k i),
        cantorStepWeight d t B s M N hM n p a_b =
      ∏ p ∈ Finset.range (largeStepIdx d t N n k i),
        cantorStepWeight d t B s M N hM n p a := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_lt : p < largeStepIdx d t N n k i := Finset.mem_range.mp hp
    have hmax_lt : stepMaxIdx d t N n p < len + 1 := by
      have hlt := stepMaxIdx_lt_stepMinIdx hd hN h hp_lt
      rw [stepMinIdx_def, hsp] at hlt
      dsimp only at hlt
      rwa [← hlen_eq] at hlt
    cases hspp : stepSpec d t N n p with
    | largeDigit k' i' =>
      rw [cantorStepWeight_largeDigit hM hspp, cantorStepWeight_largeDigit hM hspp]
    | uBlock base =>
      rw [stepMaxIdx_def, hspp] at hmax_lt
      dsimp only at hmax_lt
      rw [cantorStepWeight_uBlock hM hspp, cantorStepWeight_uBlock hM hspp]
      congr 2; ext pos
      have hpos_le : base + pos.1 + 1 ≤ base + linearGap d t N := by have := pos.2; omega
      have hne : base + pos.1 + 1 ≠ len + 1 := ne_of_lt (hpos_le.trans_lt hmax_lt)
      simp [a_b, Function.update_of_ne hne]
  have hw_le := cantorStepWeight_largeDigit_le hB hs0 hs1 hM (h.one_le hk) hsp a_b
  have hApos : 0 < optA B d (n k) s i :=
    lt_of_lt_of_le zero_lt_one (one_le_optA hB d (h.one_le hk) hs0 hs1 i)
  have hpow_eq : 2 * optA B d (n k) s i ^ (-(n k : ℝ)) = 2 / optA B d (n k) s i ^ (n k) := by
    rw [Real.rpow_neg hApos.le, Real.rpow_natCast, div_eq_mul_inv]
  rw [hpow_eq] at hw_le
  rw [hmeas_child, Finset.prod_range_succ, hprod_eq, ← hmeas_parent]
  exact mul_le_mul_of_nonneg_left hw_le zero_le

private lemma min_one_le_rpow {σ Z : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hZ : 0 ≤ Z) :
    min 1 Z ≤ Z ^ σ := by
  rcases le_or_gt Z 1 with hle | hgt
  · rw [min_eq_right hle]
    rcases eq_or_lt_of_le hZ with rfl | hZpos
    · rw [Real.zero_rpow hσ0.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hZpos hle hσ1
  · rw [min_eq_left hgt.le]
    exact Real.one_le_rpow hgt.le hσ0.le

/-! ### General-Ball Frostman Bound and Dimension of `lowerCantorSet` (`§4.4`) -/

/-- General-ball Frostman bound for `cantorMeasure` (`§4.4` of `arXiv:2309.00353`): for any rapid
schedule `n` and supercritical parameters `1 < levelCritSum d t (Icc 1 M) B s N` with positive
exponent `σ = s - holderLoss d t B N > 0`, `cantorMeasure` is a `σ`-Frostman measure on `ℝ`. -/
theorem exists_isFrostmanMeasure_cantorMeasure {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hu : 1 < levelCritSum d t (Icc 1 M) B s N) {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) (hsδ : 0 < s - holderLoss d t B N) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℝ≥0, 0 < r₀ ∧
      IsFrostmanMeasure (cantorMeasure d t B s M N n hB.le (by linarith) hs1 (by omega) h.valid)
        (s - holderLoss d t B N) (ENNReal.ofReal C) r₀ := by
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hs_pos : 0 < s := by linarith
  set σ : ℝ := s - holderLoss d t B N
  have hσ_le1 : σ ≤ 1 := by linarith [holderLoss_nonneg d t hB.le N]
  let μ := cantorMeasure d t B s M N n hB.le hs_pos hs1 hM1 h.valid
  let F := lowerCantorSet d t B s M N n
  obtain ⟨C_H, hCH_pos, hHolder⟩ := cantorMeasure_fundInterval_holder hd hB hs0 hs1 hM hN hu h
  let C_ball : ℝ := 192 * C_H * (M : ℝ) ^ 3
  let C_F : ℝ := 2 * C_ball
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hCball_pos : 0 < C_ball := by positivity
  have hCF_pos : 0 < C_F := by positivity
  let r₀ : ℝ≥0 := ⟨1 / (144 * (M : ℝ) ^ 3), by positivity⟩
  have hr₀_pos : 0 < r₀ := by
    change (0 : ℝ) < 1 / (144 * (M : ℝ) ^ 3); positivity
  have hM3 : (8 : ℝ) ≤ (M : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hMr 3
  have hM2_le3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
    have hM2_nn : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
    have : (M : ℝ) ^ 3 = (M : ℝ) ^ 2 * (M : ℝ) := by ring
    nlinarith only [hMr, hM2_nn, this]
  refine ⟨C_F, hCF_pos, r₀, hr₀_pos, isFrostmanMeasure_of_closedBall_le hr₀_pos
    ENNReal.ofReal_ne_top fun x r hr ↦ ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp only [NNReal.coe_zero, Metric.closedBall_zero]
    rw [cantorMeasure_singleton_eq_zero hd hB.le hs_pos hs1 hM hN1 h.valid x]
    exact zero_le
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  by_cases hinter : (Metric.closedBall x (r : ℝ) ∩ F).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    have h0 : μ (Metric.closedBall x (r : ℝ)) = 0 :=
      nonpos_iff_eq_zero.mp ((cantorMeasure_le_inter_lowerCantorSet hd hB.le hs_pos hs1 hM1 hN1
        h.valid _).trans (by rw [hinter, measure_empty]))
    rw [h0]; exact zero_le
  obtain ⟨y, hy_ball, hyF⟩ := hinter
  let R : ℝ := 2 * (r : ℝ)
  have hR_pos : 0 < R := by dsimp [R]; exact mul_pos two_pos hr_pos
  have hsub_ball : Metric.closedBall x (r : ℝ) ⊆ Metric.closedBall y R := by
    intro z hz
    rw [Metric.mem_closedBall] at hz hy_ball ⊢
    calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ = dist z x + dist y x := by rw [dist_comm x y]
      _ ≤ (r : ℝ) + (r : ℝ) := add_le_add hz hy_ball
      _ = R := by dsimp [R]; ring
  suffices hball : μ (Metric.closedBall y R) ≤ ENNReal.ofReal C_ball * ENNReal.ofReal R ^ σ by
    calc μ (Metric.closedBall x (r : ℝ))
        ≤ μ (Metric.closedBall y R) := measure_mono hsub_ball
      _ ≤ ENNReal.ofReal C_ball * ENNReal.ofReal R ^ σ := hball
      _ = ENNReal.ofReal C_ball * (ENNReal.ofReal 2 ^ σ * (r : ℝ≥0∞) ^ σ) := by
            rw [show R = 2 * (r : ℝ) from rfl, ENNReal.ofReal_mul two_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hsδ.le, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal C_ball * (ENNReal.ofReal 2 * (r : ℝ≥0∞) ^ σ) := by
            gcongr
            rw [ENNReal.ofReal_rpow_of_pos two_pos]
            exact ENNReal.ofReal_le_ofReal
              ((Real.rpow_le_rpow_of_exponent_le one_le_two hσ_le1).trans_eq (Real.rpow_one 2))
      _ = ENNReal.ofReal C_F * (r : ℝ≥0∞) ^ σ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hCball_pos.le,
              show C_ball * 2 = C_F by dsimp [C_F]; ring]
  let a := cfDigit y
  let g : ℕ → ℝ := fun m ↦ (1 / (6 * (M : ℝ))) * Metric.diam (fundInterval d t B s M N n m a)
  have hg1_gt : R < g 1 := by
    have hR_le : R ≤ 1 / (72 * (M : ℝ) ^ 3) := by
      have hr' : (r : ℝ) ≤ 1 / (144 * (M : ℝ) ^ 3) := hr
      have hmul : 2 * (1 / (144 * (M : ℝ) ^ 3)) = 1 / (72 * (M : ℝ) ^ 3) := by ring
      dsimp [R]; linarith only [hr', hmul]
    have hd1 := diam_fundInterval_one_ge hd hB hs0 hs1 hM hN h hyF
    have hg1_ge : 1 / (36 * (M : ℝ) ^ 3) ≤ g 1 := by
      calc 1 / (36 * (M : ℝ) ^ 3)
          = (1 / (6 * (M : ℝ))) * (1 / (6 * (M : ℝ) ^ 2)) := by ring
        _ ≤ g 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
    have hlt : 1 / (72 * (M : ℝ) ^ 3) < 1 / (36 * (M : ℝ) ^ 3) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith only [hM3])
    linarith only [hR_le, hg1_ge, hlt]
  have ha_all_pos : ∀ j, 1 ≤ j → 1 ≤ a j := fun j hj ↦
    one_le_of_stepConstraint hd hB.le hs_pos hs1 h.valid hj ((mem_lowerCantorSet_iff.mp hyF).2 j hj)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_diam_fundInterval_zero hd hB.le hs_pos hs1 M N h.valid ha_all_pos).const_mul
        (1 / (6 * (M : ℝ)))
  have hex_m : ∃ m, 1 ≤ m ∧ g m ≤ R := by
    obtain ⟨m, hm1, hmg⟩ :=
      ((eventually_ge_atTop 1).and (hg_tend.eventually (eventually_lt_nhds hR_pos))).exists
    exact ⟨m, hm1, hmg.le⟩
  classical
  let m₀ := Nat.find hex_m
  have hm₀_spec : 1 ≤ m₀ ∧ g m₀ ≤ R := Nat.find_spec hex_m
  have hm₀_ge2 : 2 ≤ m₀ := by
    have hm1 := hm₀_spec.1
    have hne1 : m₀ ≠ 1 := fun h1 ↦ by
      have hg1_le : g 1 ≤ R := h1 ▸ hm₀_spec.2
      linarith only [hg1_le, hg1_gt]
    omega
  let len := m₀ - 1
  have hlen : 1 ≤ len := by omega
  have hlen_succ : len + 1 = m₀ := by omega
  have hg_succ_le : g (len + 1) ≤ R := hlen_succ ▸ hm₀_spec.2
  have hR_lt_g : R < g len := by
    by_contra hle; push Not at hle
    exact Nat.find_min hex_m (by omega : len < m₀) ⟨hlen, hle⟩
  have ha_pref : ∀ m, admissiblePrefix d t B s M N n m a :=
    cfDigit_admissiblePrefix_of_mem_lowerCantorSet hyF
  have ha_len1 : ∀ j, 1 ≤ j → j ≤ len → 1 ≤ a j := fun j hj _ ↦ ha_all_pos j hj
  have hparent_sub : Metric.closedBall y R ∩ F ⊆ fundInterval d t B s M N n len a :=
    fun z ⟨hzb, hzF⟩ ↦
      (cfDigit_eq_of_mem_lowerCantorSet_of_dist_lt hd hB.le hs_pos hs1 hM h.valid hlen hyF hzF
        (lt_of_le_of_lt (by simpa [dist_comm] using Metric.mem_closedBall.mp hzb) hR_lt_g)).2
  have hmeas_parent_le : μ (Metric.closedBall y R) ≤ μ (fundInterval d t B s M N n len a) :=
    (cantorMeasure_le_inter_lowerCantorSet hd hB.le hs_pos hs1 hM1 hN1 h.valid _).trans
      (measure_mono hparent_sub)
  set L1 := stepLo d t B s N n (len + 1)
  set U1 := stepHi d t B s M N n (len + 1)
  have hL1 : 1 ≤ L1 := one_le_stepLo hd hB.le hs_pos hs1 h.valid (by omega)
  have hLU1 : L1 ≤ U1 := stepLo_le_stepHi hd hB.le hs_pos hs1 hM1 h.valid (by omega)
  have hU1_pos : (0 : ℝ) < U1 := Nat.cast_pos.mpr (hL1.trans hLU1)
  have hqlen_pos : (0 : ℝ) < cfDenSeq a len := Nat.cast_pos.mpr (cfDenSeq_pos ha_len1)
  let S_hit := (Finset.Icc L1 U1).filter fun b ↦
    (Metric.closedBall y R ∩ closedCylinder (Function.update a (len + 1) b) (len + 1)).Nonempty
  have hchild_cov : Metric.closedBall y R ∩ F ⊆
      ⋃ b ∈ S_hit, fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b) := by
    intro z ⟨hzb, hzF⟩
    have hagree := (cfDigit_eq_of_mem_lowerCantorSet_of_dist_lt hd hB.le hs_pos hs1 hM h.valid
      hlen hyF hzF
      (lt_of_le_of_lt (by simpa [dist_comm] using Metric.mem_closedBall.mp hzb) hR_lt_g)).1
    let b := cfDigit z (len + 1)
    have hb_con : stepConstraint d t B s M N n (len + 1) b :=
      (mem_lowerCantorSet_iff.mp hzF).2 (len + 1) (by omega)
    have hb_Icc : b ∈ Finset.Icc L1 U1 :=
      Finset.mem_Icc.mpr ((stepConstraint_iff_mem_Icc d t B s M N n (len + 1) b).mp hb_con)
    have hcongr_z : ∀ j, 1 ≤ j → j ≤ len + 1 →
        cfDigit z j = Function.update a (len + 1) b j := fun j hj1 hj2 ↦ by
      by_cases hj : j = len + 1
      · subst hj; simp [b]
      · rw [Function.update_of_ne hj]; exact hagree j hj1 (by omega)
    have hz_fund : z ∈ fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b) := by
      rw [← fundInterval_congr hcongr_z]
      exact mem_fundInterval_of_mem_lowerCantorSet hd hB.le hs_pos hs1 h.valid hzF (len + 1)
        (by omega)
    have hz_cyl : z ∈ closedCylinder (Function.update a (len + 1) b) (len + 1) :=
      fundInterval_subset_closedCylinder hd hB.le hs_pos hs1 M N h.valid (by omega)
        (fun j h1 h2 ↦ hcongr_z j h1 h2 ▸ one_le_of_stepConstraint hd hB.le hs_pos hs1 h.valid h1
          ((mem_lowerCantorSet_iff.mp hzF).2 j h1)) hz_fund
    exact mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_Icc, ⟨z, hzb, hz_cyl⟩⟩, hz_fund⟩
  have hmeas_sum_le : μ (Metric.closedBall y R) ≤
      ∑ b ∈ S_hit, μ (fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b)) :=
    (cantorMeasure_le_inter_lowerCantorSet hd hB.le hs_pos hs1 hM1 hN1 h.valid _).trans
      ((measure_mono hchild_cov).trans (measure_biUnion_finset_le _ _))
  let L_min : ℝ := 1 / (8 * (U1 : ℝ) ^ 2 * (cfDenSeq a len : ℝ) ^ 2)
  have hLmin_pos : 0 < L_min := by positivity
  have hS_props : ∀ b ∈ S_hit, 1 ≤ b ∧
      (Metric.closedBall y R ∩ closedCylinder (Function.update a (len + 1) b) (len + 1)).Nonempty ∧
      L_min ≤ Metric.diam (closedCylinder (Function.update a (len + 1) b) (len + 1)) := by
    intro b hb
    obtain ⟨hb_Icc, hb_ne⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Icc.mp hb_Icc
    have hb1 : 1 ≤ b := hL1.trans hb_lo
    refine ⟨hb1, hb_ne, ?_⟩
    have hupd_pos : ∀ j, 1 ≤ j → j ≤ len + 1 → 1 ≤ Function.update a (len + 1) b j := fun j h1 h2 ↦
      if hj : j = len + 1 then by subst hj; simpa using hb1
      else by simpa [hj] using ha_len1 j h1 (by omega)
    have hq_eq : cfDenSeq (Function.update a (len + 1) b) len = cfDenSeq a len :=
      cfDenSeq_congr fun j _ hj2 ↦ Function.update_of_ne (by omega : j ≠ len + 1) b a
    have hqp_eq : cfDenPrev (Function.update a (len + 1) b) len = cfDenPrev a len :=
      cfDenPrev_congr fun j _ hj2 ↦ Function.update_of_ne (by omega : j ≠ len + 1) b a
    have hq_rec : (cfDenSeq (Function.update a (len + 1) b) (len + 1) : ℝ) =
        (b : ℝ) * cfDenSeq a len + cfDenPrev a len := by
      have h1 := cfDenSeq_succ_eq_mul_add_prev (Function.update a (len + 1) b) len
      rw [Function.update_self, hq_eq, hqp_eq] at h1
      exact_mod_cast h1
    have hqprev_le : (cfDenPrev a len : ℝ) ≤ cfDenSeq a len := by
      exact_mod_cast cfDenPrev_le_cfDenSeq ha_len1
    have hU1_ge1 : (1 : ℝ) ≤ U1 := by exact_mod_cast hL1.trans hLU1
    have hb_le_U1 : (b : ℝ) ≤ U1 := by exact_mod_cast hb_hi
    have hqb_le : (cfDenSeq (Function.update a (len + 1) b) (len + 1) : ℝ) ≤
        2 * (U1 : ℝ) * cfDenSeq a len := by
      rw [hq_rec]; nlinarith only [hqprev_le, hU1_ge1, hb_le_U1, hqlen_pos]
    have hqb_pos : (0 : ℝ) < cfDenSeq (Function.update a (len + 1) b) (len + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos hupd_pos)
    exact (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hqb_le, hqb_pos])).trans
      (one_div_two_mul_sq_le_diam_closedCylinder hupd_pos)
  obtain ⟨hcard_small, hcard_large⟩ := card_hitting_children_le ha_len1 hR_pos hLmin_pos S_hit
    hS_props
  rcases lt_or_ge (2 * R) L_min with hsmall | hlarge
  · have hScard2 : S_hit.card ≤ 2 := hcard_small hsmall
    have hterm : ∀ b ∈ S_hit,
        μ (fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b)) ≤
          ENNReal.ofReal (96 * C_H * (M : ℝ) ^ 3) * ENNReal.ofReal R ^ σ := by
      intro b hb
      have hb_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have hb_con := (stepConstraint_iff_mem_Icc d t B s M N n (len + 1) b).mpr hb_Icc
      have ha_ext : admissiblePrefix d t B s M N n (len + 1) (Function.update a (len + 1) b) :=
        admissiblePrefix_update (ha_pref len) hb_con
      have hdb_le : Metric.diam (fundInterval d t B s M N n (len + 1)
            (Function.update a (len + 1) b)) ≤ 96 * (M : ℝ) ^ 3 * R := by
        have h1 := diam_fundInterval_update_le hd hB.le hs_pos hs1 hM h.valid hlen
          (ha_pref (len + 1)) hb_con
        have h2 : Metric.diam (fundInterval d t B s M N n (len + 1) a) ≤ 6 * (M : ℝ) * R := by
          have := mul_le_mul_of_nonneg_left hg_succ_le (by positivity : (0 : ℝ) ≤ 6 * (M : ℝ))
          dsimp only [g] at this
          field_simp [(by positivity : (6 * (M : ℝ)) ≠ 0)] at this
          linarith only [this]
        have hM2_nn : (0 : ℝ) ≤ 16 * (M : ℝ) ^ 2 := by positivity
        have h3 := mul_le_mul_of_nonneg_left h2 hM2_nn
        linarith only [h1, h3, show 16 * (M : ℝ) ^ 2 * (6 * (M : ℝ) * R) = 96 * (M : ℝ) ^ 3 * R by
          ring]
      calc μ (fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b))
          ≤ ENNReal.ofReal C_H *
              ENNReal.ofReal (Metric.diam (fundInterval d t B s M N n (len + 1)
                (Function.update a (len + 1) b))) ^ σ :=
            hHolder (len + 1) (by omega) _ ha_ext
        _ ≤ ENNReal.ofReal C_H * ENNReal.ofReal (96 * (M : ℝ) ^ 3 * R) ^ σ := by
            gcongr
        _ = ENNReal.ofReal C_H *
              (ENNReal.ofReal (96 * (M : ℝ) ^ 3) ^ σ * ENNReal.ofReal R ^ σ) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hsδ.le]
        _ ≤ ENNReal.ofReal C_H * (ENNReal.ofReal (96 * (M : ℝ) ^ 3) * ENNReal.ofReal R ^ σ) := by
            gcongr
            rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hM3] :
                (1 : ℝ) ≤ 96 * (M : ℝ) ^ 3) hσ_le1).trans_eq (Real.rpow_one _))
        _ = ENNReal.ofReal (96 * C_H * (M : ℝ) ^ 3) * ENNReal.ofReal R ^ σ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hCH_pos.le]
            congr 2; ring
    calc μ (Metric.closedBall y R)
        ≤ ∑ b ∈ S_hit, μ (fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b)) :=
          hmeas_sum_le
      _ ≤ ∑ _b ∈ S_hit, ENNReal.ofReal (96 * C_H * (M : ℝ) ^ 3) * ENNReal.ofReal R ^ σ :=
          Finset.sum_le_sum hterm
      _ = (S_hit.card : ℝ≥0∞) * (ENNReal.ofReal (96 * C_H * (M : ℝ) ^ 3) * ENNReal.ofReal R ^ σ) :=
          by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (ENNReal.ofReal (96 * C_H * (M : ℝ) ^ 3) * ENNReal.ofReal R ^ σ) := by
          gcongr; exact_mod_cast hScard2
      _ = ENNReal.ofReal C_ball * ENNReal.ofReal R ^ σ := by
          rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul two_pos.le]
          congr 2; dsimp [C_ball]; ring
  · have hq_inv_le : 1 / (cfDenSeq a len : ℝ) ^ 2 ≤ 16 * (U1 : ℝ) ^ 2 * R := by
      have h1 : 1 ≤ 16 * (U1 : ℝ) ^ 2 * (cfDenSeq a len : ℝ) ^ 2 * R := by
        dsimp [L_min] at hlarge
        rw [div_le_iff₀ (by positivity)] at hlarge
        linarith only [hlarge]
      rw [div_le_iff₀ (sq_pos_of_pos hqlen_pos)]
      linarith only [h1]
    have hcls_cases : U1 ≤ M ∨ ∃ k i, classifyIndex d t N n (len + 1) = .largeDigit k i := by
      dsimp only [U1]; rw [stepHi_def]
      cases hcls : classifyIndex d t N n (len + 1) with
      | uBlock _ _ => exact Or.inl le_rfl
      | pad2 => exact Or.inl hM
      | largeDigit k i => exact Or.inr ⟨k, i, rfl⟩
    rcases hcls_cases with hU1_nat | ⟨k, i, hcls⟩
    · have hU1_le_M : (U1 : ℝ) ≤ M := by exact_mod_cast hU1_nat
      have hU2_le : (U1 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ hU1_pos.le hU1_le_M 2
      have hdiam_le : Metric.diam (fundInterval d t B s M N n len a) ≤ 16 * (M : ℝ) ^ 2 * R := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hU2_le (by norm_num : (0 : ℝ) ≤ 16)) hR_pos.le
        exact (diam_fundInterval_le hd hB.le hs_pos hs1 M N h.valid hlen ha_len1).trans
          (hq_inv_le.trans hstep)
      have hC_le : C_H * (16 * (M : ℝ) ^ 2) ≤ C_ball := by
        dsimp [C_ball]; nlinarith only [hCH_pos, hM2_le3, hM3]
      have h16M2_ge1 : (1 : ℝ) ≤ 16 * (M : ℝ) ^ 2 := by nlinarith only [hMr]
      calc μ (Metric.closedBall y R)
          ≤ μ (fundInterval d t B s M N n len a) := hmeas_parent_le
        _ ≤ ENNReal.ofReal C_H *
              ENNReal.ofReal (Metric.diam (fundInterval d t B s M N n len a)) ^ σ :=
            hHolder len hlen a (ha_pref len)
        _ ≤ ENNReal.ofReal C_H * ENNReal.ofReal (16 * (M : ℝ) ^ 2 * R) ^ σ := by gcongr
        _ = ENNReal.ofReal C_H *
              (ENNReal.ofReal (16 * (M : ℝ) ^ 2) ^ σ * ENNReal.ofReal R ^ σ) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hsδ.le]
        _ ≤ ENNReal.ofReal C_H * (ENNReal.ofReal (16 * (M : ℝ) ^ 2) * ENNReal.ofReal R ^ σ) := by
            gcongr
            rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              ((Real.rpow_le_rpow_of_exponent_le h16M2_ge1 hσ_le1).trans_eq (Real.rpow_one _))
        _ = ENNReal.ofReal (C_H * (16 * (M : ℝ) ^ 2)) * ENNReal.ofReal R ^ σ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hCH_pos.le]
        _ ≤ ENNReal.ofReal C_ball * ENNReal.ofReal R ^ σ := by gcongr
    · obtain ⟨hk, -, -, -, -⟩ := classifyIndex_eq_largeDigit_imp hd h.valid (by omega) hcls
      set X : ℝ := optA B d (n k) s i ^ (n k)
      have hX1 : 1 ≤ X := one_le_pow₀ (one_le_optA hB.le d (h.valid.one_le hk) hs_pos hs1 i)
      have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
      have hU1_le : (U1 : ℝ) ≤ 2 * X := by
        dsimp [U1]; rw [stepHi_def, hcls]; dsimp only; rw [digitHi_def]
        exact Nat.floor_le (by linarith only [hX1])
      have hScard_le : (S_hit.card : ℝ) ≤ 192 * X ^ 2 * (cfDenSeq a len : ℝ) ^ 2 * R := by
        have h1 := hcard_large hlarge
        have h2 : 6 * R / L_min = 48 * (U1 : ℝ) ^ 2 * (cfDenSeq a len : ℝ) ^ 2 * R := by
          dsimp [L_min]; field_simp [hU1_pos.ne', hqlen_pos.ne']; ring
        rw [h2] at h1
        have hU2 : (U1 : ℝ) ^ 2 ≤ 4 * X ^ 2 := by nlinarith only [hU1_le, hU1_pos, hXpos]
        have hfac : 0 ≤ (cfDenSeq a len : ℝ) ^ 2 * R := mul_nonneg (sq_nonneg _) hR_pos.le
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hU2 (by norm_num : (0 : ℝ) ≤ 48)) hfac
        linarith only [h1, h3]
      set Z : ℝ := 384 * X * (cfDenSeq a len : ℝ) ^ 2 * R
      have hZ_pos : 0 < Z := by positivity
      have hball_Z : μ (Metric.closedBall y R) ≤
          ENNReal.ofReal Z * μ (fundInterval d t B s M N n len a) := by
        have hsum_le : μ (Metric.closedBall y R) ≤
            (S_hit.card : ℝ≥0∞) * (μ (fundInterval d t B s M N n len a) *
              ENNReal.ofReal (2 / X)) := by
          refine hmeas_sum_le.trans ?_
          calc ∑ b ∈ S_hit,
                μ (fundInterval d t B s M N n (len + 1) (Function.update a (len + 1) b))
              ≤ ∑ _b ∈ S_hit,
                  μ (fundInterval d t B s M N n len a) * ENNReal.ofReal (2 / X) :=
                Finset.sum_le_sum fun b hb ↦ cantorMeasure_fundInterval_largeDigit_child_le
                  hd hB.le hs_pos hs1 hM1 hN1 h.valid hlen hcls (ha_pref len)
                  ((stepConstraint_iff_mem_Icc d t B s M N n (len + 1) b).mpr
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1))
            _ = (S_hit.card : ℝ≥0∞) *
                  (μ (fundInterval d t B s M N n len a) * ENNReal.ofReal (2 / X)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        refine hsum_le.trans ?_
        calc (S_hit.card : ℝ≥0∞) *
              (μ (fundInterval d t B s M N n len a) * ENNReal.ofReal (2 / X))
            = ((S_hit.card : ℝ≥0∞) * ENNReal.ofReal (2 / X)) *
                μ (fundInterval d t B s M N n len a) := by ring
          _ ≤ ENNReal.ofReal Z * μ (fundInterval d t B s M N n len a) := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hmul := mul_le_mul_of_nonneg_right hScard_le (by positivity : 0 ≤ 2 / X)
              refine hmul.trans_eq ?_
              dsimp [Z]; field_simp [hXpos.ne']; ring
      have hball_min : μ (Metric.closedBall y R) ≤
          ENNReal.ofReal (min 1 Z) * μ (fundInterval d t B s M N n len a) := by
        rcases le_or_gt 1 Z with h1Z | hZ1
        · rw [min_eq_left h1Z, ENNReal.ofReal_one, one_mul]; exact hmeas_parent_le
        · rw [min_eq_right hZ1.le]; exact hball_Z
      have hdiam_ub : Metric.diam (fundInterval d t B s M N n len a) ≤
          1 / (X * (cfDenSeq a len : ℝ) ^ 2) :=
        (diam_fundInterval_largeDigit_bounds hd hB.le hs_pos hs1 hM1 h.valid hlen ha_len1 hcls).2
      have hcancel : Z * (1 / (X * (cfDenSeq a len : ℝ) ^ 2)) = 384 * R := by
        dsimp [Z]; field_simp [hXpos.ne', hqlen_pos.ne']
      have h384_le : 384 * C_H ≤ C_ball := by dsimp [C_ball]; nlinarith only [hCH_pos, hM3]
      calc μ (Metric.closedBall y R)
          ≤ ENNReal.ofReal (min 1 Z) * μ (fundInterval d t B s M N n len a) := hball_min
        _ ≤ ENNReal.ofReal (Z ^ σ) *
              (ENNReal.ofReal C_H *
                ENNReal.ofReal (Metric.diam (fundInterval d t B s M N n len a)) ^ σ) :=
            mul_le_mul (ENNReal.ofReal_le_ofReal (min_one_le_rpow hsδ hσ_le1 hZ_pos.le))
              (hHolder len hlen a (ha_pref len)) zero_le zero_le
        _ ≤ ENNReal.ofReal (Z ^ σ) *
              (ENNReal.ofReal C_H * ENNReal.ofReal (1 / (X * (cfDenSeq a len : ℝ) ^ 2)) ^ σ) := by
            gcongr
        _ = ENNReal.ofReal C_H *
              (ENNReal.ofReal Z ^ σ * ENNReal.ofReal (1 / (X * (cfDenSeq a len : ℝ) ^ 2)) ^ σ) :=
            by rw [ENNReal.ofReal_rpow_of_pos hZ_pos]; ring
        _ = ENNReal.ofReal C_H * ENNReal.ofReal (384 * R) ^ σ := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hsδ.le, ← ENNReal.ofReal_mul hZ_pos.le, hcancel]
        _ = ENNReal.ofReal C_H * (ENNReal.ofReal 384 ^ σ * ENNReal.ofReal R ^ σ) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hsδ.le]
        _ ≤ ENNReal.ofReal C_H * (ENNReal.ofReal 384 * ENNReal.ofReal R ^ σ) := by
            gcongr
            rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
            exact ENNReal.ofReal_le_ofReal
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_le1).trans_eq (Real.rpow_one _))
        _ = ENNReal.ofReal (384 * C_H) * ENNReal.ofReal R ^ σ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hCH_pos.le]; congr 2; ring
        _ ≤ ENNReal.ofReal C_ball * ENNReal.ofReal R ^ σ := by gcongr

/-- Hausdorff dimension lower bound for the Euclidean-division Cantor subset `lowerCantorSet`. -/
theorem le_dimH_lowerCantorSet {d t : ℕ} (hd : 1 ≤ d) {B s : ℝ} (hB : 1 < B)
    (hs0 : 1 / 2 < s) (hs1 : s < 1) {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hu : 1 < levelCritSum d t (Icc 1 M) B s N) {n : ℕ → ℕ}
    (h : IsRapidSchedule d t N B s n) :
    ENNReal.ofReal (s - holderLoss d t B N) ≤ dimH (lowerCantorSet d t B s M N n) := by
  rcases le_or_gt (s - holderLoss d t B N) 0 with hle | hgt
  · rw [ENNReal.ofReal_of_nonpos hle]; exact zero_le
  · obtain ⟨_, _, _, _, hfrost⟩ :=
      exists_isFrostmanMeasure_cantorMeasure hd hB hs0 hs1 hM hN hu h hgt
    exact hfrost.ofReal_le_dimH
      (cantorMeasure_lowerCantorSet_ne_zero hd hB.le (by linarith) hs1 (by omega) (by omega)
        h.valid)

/-! ### Cofinal Lower Bound and Theorem 1.4 (`dimH (constBaseSet d t B) = s_B`) -/

/-- Cofinal Hausdorff dimension lower bound: for any `1 ≤ d`, `t : ℕ`, `1 < B`, and cofinal
subset `S ⊆ ℕ`, the constant-base limsup set restricted to `n ∈ S` has Hausdorff dimension at
least `critDim (Ici 1) B`. -/
theorem le_dimH_constBaseSet_cofinal {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 < B)
    {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S) :
    ENNReal.ofReal (critDim (Ici 1) B) ≤
      dimH {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop, n ∈ S ∧
          B ^ (d * n ^ 2) ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)} := by
  let T : Set ℝ := {x ∈ Ico (0 : ℝ) 1 |
    ∃ᶠ n in atTop, n ∈ S ∧
      B ^ (d * n ^ 2) ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)}
  have hsub_le : ∀ t₀ : ℝ, 1 / 2 < t₀ → t₀ < critDim (Ici 1) B → ENNReal.ofReal t₀ ≤ dimH T := by
    intro t₀ ht₀_half ht₀_lt
    obtain ⟨M, hM, hM_gt⟩ := ((eventually_ge_atTop 2).and
      ((tendsto_critDim_Icc hB.le).eventually (eventually_gt_nhds ht₀_lt))).exists
    set s : ℝ := (t₀ + critDim (Icc 1 M) B) / 2
    have hs_half : 1 / 2 < s := by dsimp [s]; linarith
    have ht₀_s : t₀ < s := by dsimp [s]; linarith
    have hs_lt_M : s < critDim (Icc 1 M) B := by dsimp [s]; linarith
    have hs_lt_one : s < 1 := hs_lt_M.trans (critDim_Icc_lt_one M hB)
    obtain ⟨N, hN, hs_lt_N, hloss_lt⟩ := ((eventually_ge_atTop 2).and
      (((tendsto_levelCritDim_Icc hd t M hB.le).eventually (eventually_gt_nhds hs_lt_M)).and
        ((tendsto_holderLoss_zero hd t B).eventually
          (eventually_lt_nhds (sub_pos.mpr ht₀_s))))).exists
    have hu : 1 < levelCritSum d t (Icc 1 M) B s N :=
      one_lt_levelCritSum_of_nonneg_of_lt_levelCritDim (by linarith) hs_lt_N
    obtain ⟨n, hrap, hnS⟩ :=
      exists_isRapidSchedule_in_cofinal hd t hB hs_half hs_lt_one hN (Filter.frequently_atTop.mp hS)
    have hF_sub : lowerCantorSet d t B s M N n ⊆ T := by
      intro x hx
      refine ⟨(mem_lowerCantorSet_iff.mp hx).1, Filter.frequently_atTop.mpr fun K ↦ ?_⟩
      refine ⟨n (K + 1), le_trans (Nat.le_succ K) (hrap.valid.le_self hd (K + 1)),
        hnS (K + 1) (Nat.succ_pos K), ?_⟩
      have hnk : 1 ≤ n (K + 1) := hrap.valid.one_le (Nat.succ_pos K)
      have hprod_opt := prod_optA_eq_pow hB.le d hnk (by linarith) hs_lt_one
      calc B ^ (d * n (K + 1) ^ 2)
          = (B ^ (d * n (K + 1))) ^ (n (K + 1)) := by rw [← pow_mul]; congr 1; ring
        _ = (∏ i ∈ Finset.Icc 1 (n (K + 1)), optA B d (n (K + 1)) s i) ^ (n (K + 1)) := by
              rw [hprod_opt]
        _ = ∏ i ∈ Finset.Icc 1 (n (K + 1)), optA B d (n (K + 1)) s i ^ (n (K + 1)) :=
              (Finset.prod_pow _ _ _).symm
        _ ≤ ∏ i ∈ Finset.Icc 1 (n (K + 1)),
              (cfDigit x (i * linearGap d t (n (K + 1))) : ℝ) := by
              refine Finset.prod_le_prod₀ (fun i _ ↦ by
                have := one_le_optA hB.le d hnk (by linarith) hs_lt_one i; positivity)
                fun i hi ↦ ?_
              obtain ⟨hi1, hink⟩ := Finset.mem_Icc.mp hi
              have hcon := (mem_lowerCantorSet_iff.mp hx).2 (i * linearGap d t (n (K + 1)))
                (Nat.mul_pos hi1 (one_le_linearGap hd t hnk))
              rw [stepConstraint_def,
                classifyIndex_largeDigit hd hrap.valid (Nat.succ_pos K) hi1 hink] at hcon
              exact ((mem_Icc_digitLo_digitHi_iff hB.le d (by linarith) hs_lt_one hnk i _).mp
                hcon).1
    exact (ENNReal.ofReal_le_ofReal (by linarith : t₀ ≤ s - holderLoss d t B N)).trans
      ((le_dimH_lowerCantorSet hd hB hs_half hs_lt_one hM hN hu hrap).trans (dimH_mono hF_sub))
  have hdim_ne_top : dimH T ≠ ⊤ := ((Dynamics.dimH_le_one T).trans_lt ENNReal.one_lt_top).ne
  have hreal_ge : critDim (Ici 1) B ≤ (dimH T).toReal := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let t₀ : ℝ := max ((1 / 2 + critDim (Ici 1) B) / 2) (critDim (Ici 1) B - ε)
    have hhalf := one_half_lt_critDim hB.le
    have ht₀_half : 1 / 2 < t₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₀_lt : t₀ < critDim (Ici 1) B := max_lt (by linarith) (by linarith)
    have htr := ENNReal.toReal_mono hdim_ne_top (hsub_le t₀ ht₀_half ht₀_lt)
    rw [ENNReal.toReal_ofReal (by linarith)] at htr
    linarith [le_max_right ((1 / 2 + critDim (Ici 1) B) / 2) (critDim (Ici 1) B - ε)]
  rw [← ENNReal.ofReal_toReal hdim_ne_top]
  exact ENNReal.ofReal_le_ofReal hreal_ge

/-- Hausdorff dimension lower bound `ENNReal.ofReal (critDim (Ici 1) B) ≤ dimH (constBaseSet d t B)`
for all `1 ≤ d` and `1 ≤ B`. -/
theorem le_dimH_constBaseSet {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ENNReal.ofReal (critDim (Ici 1) B) ≤ dimH (constBaseSet d t B) := by
  rcases eq_or_lt_of_le hB with rfl | hB1
  · rw [critDim_Ici_one_one, ENNReal.ofReal_one]
    have hsub : Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ) ⊆ constBaseSet d t 1 := by
      intro x ⟨hx01, hxrat⟩
      have hdig : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k :=
        (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx01)).mp fun h ↦ hxrat h
      rw [mem_constBaseSet_iff]
      refine ⟨Ioo_subset_Ico_self hx01, (eventually_ge_atTop 1).frequently.mono fun n hn ↦ ?_⟩
      rw [one_pow]
      exact Finset.one_le_prod₀ fun i hi ↦ by
        exact_mod_cast hdig _ (Nat.mul_pos (Finset.mem_Icc.mp hi).1 (one_le_linearGap hd t hn))
    have hvol_ne : volume (constBaseSet d t 1) ≠ 0 := by
      have hzero := (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
      have h1 : (1 : ℝ≥0∞) ≤ volume (constBaseSet d t 1) := by
        calc (1 : ℝ≥0∞) = volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
          _ = volume (Ioo (0 : ℝ) 1 \ Set.range ((↑) : ℚ → ℝ)) := (measure_sdiff_null hzero).symm
          _ ≤ volume (constBaseSet d t 1) := measure_mono hsub
      exact (zero_lt_one.trans_le h1).ne'
    rw [Dynamics.dimH_eq_one_of_volume_ne_zero hvol_ne]
  · have hEq : {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop, n ∈ (Set.univ : Set ℕ) ∧
          B ^ (d * n ^ 2) ≤ ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ)} =
        constBaseSet d t B := by
      ext x; simp [mem_constBaseSet_iff]
    rw [← hEq]
    exact le_dimH_constBaseSet_cofinal hd t hB1 (Filter.Frequently.of_forall fun _ ↦ Set.mem_univ _)

/-- For every linear gap `f(n) = d * n + t` with `1 ≤ d` and every constant base `1 ≤ B`, the
Hausdorff dimension of `constBaseSet d t B` equals `critDim (Ici 1) B`. -/
theorem dimH_constBaseSet_eq {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    dimH (constBaseSet d t B) = ENNReal.ofReal (critDim (Ici 1) B) :=
  le_antisymm (dimH_constBaseSet_le hd t hB) (le_dimH_constBaseSet hd t hB)

end Papers.arxiv_2309_00353
