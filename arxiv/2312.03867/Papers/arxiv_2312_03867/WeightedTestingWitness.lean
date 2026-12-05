module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.WeightedTestingUpper

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint-Hypothesis Non-Vacuity Witness for Weighted Testing (`arXiv:2312.03867v2`)

Concrete, non-degenerate joint-hypothesis non-vacuity witness `thm_weighted_upper_nonvacuous`
for Theorem 1 (`thm_weighted_upper`, `thm_weighted_upper_small_nv`) and Corollary 1
(`cor_sample_complexity_weighted`) in `WeightedTestingUpper.lean`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section WeightedTestingWitness

private noncomputable def fin4AuditDist (p : Fin 4 → ℝ)
    (z : AuditOutcome Unit (Fin 4)) : ℝ :=
  if z.label = false then (1 / 4 : ℝ) * (if z.pred then p z.group else 1 - p z.group) else 0

private lemma isProbDist_fin4AuditDist (p : Fin 4 → ℝ)
    (hp : ∀ g : Fin 4, p g ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (fin4AuditDist p) := by
  refine isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩
  · rcases z with ⟨_, g, y, yHat⟩
    cases y <;> cases yHat <;> simp [fin4AuditDist] <;> linarith [(hp g).1, (hp g).2]
  · rw [Fintype.sum_prod_type,
      Fintype.sum_eq_single () (fun x hx ↦ absurd (Subsingleton.elim x ()) hx),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Fin.sum_univ_four]
    simp [fin4AuditDist]
    ring

private lemma groupMarginal_fin4AuditPMF (p : Fin 4 → ℝ)
    (hp : ∀ g : Fin 4, p g ∈ Set.Icc (0 : ℝ) 1) (g : Fin 4) :
    groupMarginal (isProbDist_fin4AuditDist p hp).toPMF AuditOutcome.group g = 1 / 4 := by
  rw [groupMarginal_apply]
  simp_rw [(isProbDist_fin4AuditDist p hp).toReal_toPMF_apply]
  rw [Fintype.sum_prod_type,
    Fintype.sum_eq_single () (fun x hx ↦ absurd (Subsingleton.elim x ()) hx),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, AuditOutcome.group_apply]
  rw [Fintype.sum_eq_single g (fun g' hg' ↦ by simp [hg'])]
  simp [fin4AuditDist]
  ring

private lemma condGroupQoS_fin4AuditPMF (p : Fin 4 → ℝ)
    (hp : ∀ g : Fin 4, p g ∈ Set.Icc (0 : ℝ) 1) (g : Fin 4) :
    condGroupQoS (isProbDist_fin4AuditDist p hp).toPMF AuditOutcome.group predIndicator g =
      p g := by
  have hmarg : groupMarginal (isProbDist_fin4AuditDist p hp).toPMF AuditOutcome.group g ≠ 0 := by
    rw [groupMarginal_fin4AuditPMF p hp g]; norm_num
  rw [condGroupQoS_eq_div hmarg, groupMarginal_fin4AuditPMF p hp g]
  simp_rw [(isProbDist_fin4AuditDist p hp).toReal_toPMF_apply]
  rw [Fintype.sum_prod_type,
    Fintype.sum_eq_single () (fun x hx ↦ absurd (Subsingleton.elim x ()) hx),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, AuditOutcome.group_apply]
  rw [Fintype.sum_eq_single g (fun g' hg' ↦ by simp [hg'])]
  simp [fin4AuditDist]
  ring

/-- Joint-hypothesis non-vacuity witness for `thm_weighted_upper`, `thm_weighted_upper_small_nv`,
and `cor_sample_complexity_weighted` on `G = Fin 4`, `X = Unit`, `α = 1 / 2`, `ε = 1 / 2`,
uniform weights `w = v = fun _ ↦ 1 / 4`, `n = 2` for the fixed-`n` bounds, and explicit sample
sizes meeting both sample-complexity thresholds of `cor_sample_complexity_weighted`. -/
theorem thm_weighted_upper_nonvacuous :
    let X := Unit
    let G := Fin 4
    let Z := AuditOutcome X G
    let group : Z → G := AuditOutcome.group
    let L : Z → ℝ := predIndicator
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let w : G → ℝ := fun _ ↦ 1 / 4
    let v : G → ℝ := fun _ ↦ 1 / 4
    let n : ℕ := 2
    let nGen : ℕ := max 2 ⌈200 * weightedUpperConst *
      ((∑ g : G, w g ^ 2 / v g ^ 2).sqrt / (ε ^ 2 * (1 - α)) +
        (∑ g : G, w g ^ 2 / v g) / (ε ^ 4 * (1 - α) ^ 2))⌉₊
    let nTilted : ℕ := max 2 ⌈200 * weightedUpperConst *
      ((2 : ℝ) ^ ((1 / 2 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) / (ε ^ 2 * (1 - α)) +
        (2 : ℝ) ^ ((1 / 3 : ℝ) * renyiEntropyBaseTwo (2 / 3) w) / (ε ^ 4 * (1 - α) ^ 2))⌉₊
    Fintype.card G = 4 ∧ 2 ≤ Fintype.card G ∧ 0 < α ∧ α < 1 ∧ 0 < ε ∧
      IsProbDist w ∧ IsProbDist v ∧ (∀ g : G, 0 < w g) ∧ (∀ g : G, 0 < v g) ∧
      (∀ g : G, w g ≤ 1 - α) ∧ v = tiltedGroupDist w ∧ (∀ z : Z, L z = 0 ∨ L z = 1) ∧
      2 ≤ n ∧ (∀ g : G, (n : ℝ) * v g ≤ 1) ∧ 2 ≤ nGen ∧ 2 ≤ nTilted ∧
      ∃ P₀ P₁ : PMF Z,
        P₀ ≠ P₁ ∧
        groupMarginal P₀ group = v ∧
        groupMarginal P₁ group = v ∧
        P₀ ∈ nullRegion (fun P ↦ cvarFairness α w P group L) ∧
        P₁ ∈ altRegion (fun P ↦ cvarFairness α w P group L) ε ∧
        (let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n
         let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ n - (n : ℝ) * v g * (1 - v g) ^ (n - 1)
         testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤
           weightedUpperConst *
             ((1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ) ^ 2)) * ∑ g : G, w g ^ 2 / v g ^ 2 +
               (1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ))) * ∑ g : G, w g ^ 2 / v g) ∧
         testErrorProb P₀ P₁ n (iidCVaRDecisionRule group α ε w p₁ p₂ L n) ≤
           (256 * Real.exp 1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ) ^ 2)) * ∑ g : G, w g ^ 2 / v g ^ 2 +
             (128 * Real.exp 1 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ))) * ∑ g : G, w g ^ 2 / v g) ∧
        (∀ {m : ℕ}, nGen ≤ m →
          let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ m
          let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ m - (m : ℝ) * v g * (1 - v g) ^ (m - 1)
          testErrorProb P₀ P₁ m (iidCVaRDecisionRule group α ε w p₁ p₂ L m) ≤ 1 / 100) ∧
        (∀ {m : ℕ}, nTilted ≤ m →
          let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ m
          let p₂ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ m - (m : ℝ) * v g * (1 - v g) ^ (m - 1)
          testErrorProb P₀ P₁ m (iidCVaRDecisionRule group α ε w p₁ p₂ L m) ≤ 1 / 100) ∧
        (let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ nGen
         let p₂ : G → ℝ := fun g ↦
           1 - (1 - v g) ^ nGen - (nGen : ℝ) * v g * (1 - v g) ^ (nGen - 1)
         testErrorProb P₀ P₁ nGen (iidCVaRDecisionRule group α ε w p₁ p₂ L nGen) ≤ 1 / 100) ∧
        (let p₁ : G → ℝ := fun g ↦ 1 - (1 - v g) ^ nTilted
         let p₂ : G → ℝ := fun g ↦
           1 - (1 - v g) ^ nTilted - (nTilted : ℝ) * v g * (1 - v g) ^ (nTilted - 1)
         testErrorProb P₀ P₁ nTilted
           (iidCVaRDecisionRule group α ε w p₁ p₂ L nTilted) ≤ 1 / 100) := by
  intro X G Z group L α ε w v n nGen nTilted
  have hcard : Fintype.card G = 4 := Fintype.card_fin 4
  have hcard2 : 2 ≤ Fintype.card G := by rw [hcard]; norm_num
  have hα0 : 0 ≤ α := by dsimp [α]; norm_num
  have hα_pos : 0 < α := by dsimp [α]; norm_num
  have hα1 : α < 1 := by dsimp [α]; norm_num
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hw : IsProbDist w := isProbDist_iff.mpr ⟨fun _ ↦ by dsimp [w]; norm_num, by
    dsimp [G, w]; rw [Fin.sum_univ_four]; norm_num⟩
  have hv : IsProbDist v := hw
  have hw_pos : ∀ g : G, 0 < w g := fun _ ↦ by dsimp [w]; norm_num
  have hv_pos : ∀ g : G, 0 < v g := fun _ ↦ by dsimp [v]; norm_num
  have hw_le : ∀ g : G, w g ≤ 1 - α := fun _ ↦ by dsimp [w, α]; norm_num
  have hv_tilted : v = tiltedGroupDist w := by
    funext g
    rw [tiltedGroupDist_apply]
    dsimp [G, w, v]
    rw [Fin.sum_univ_four]
    have hsum_pos : 0 < (1 / 4 : ℝ) ^ (2 / 3 : ℝ) + (1 / 4 : ℝ) ^ (2 / 3 : ℝ) +
        (1 / 4 : ℝ) ^ (2 / 3 : ℝ) + (1 / 4 : ℝ) ^ (2 / 3 : ℝ) := by positivity
    rw [eq_div_iff hsum_pos.ne']
    ring
  have hL : ∀ z : Z, L z = 0 ∨ L z = 1 := fun z ↦ predIndicator_mem_zero_one z
  have hn : 2 ≤ n := by dsimp [n]; norm_num
  have hnv : ∀ g : G, (n : ℝ) * v g ≤ 1 := fun _ ↦ by dsimp [n, v]; norm_num
  have hnGen : 2 ≤ nGen := by dsimp [nGen]; exact le_max_left _ _
  have hnTilted : 2 ≤ nTilted := by dsimp [nTilted]; exact le_max_left _ _
  let q₀ : Fin 4 → ℝ := fun _ ↦ 1 / 2
  have hq₀ : ∀ g : Fin 4, q₀ g ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by dsimp [q₀]; norm_num
  let P₀ : PMF Z := (isProbDist_fin4AuditDist q₀ hq₀).toPMF
  let q₁ : Fin 4 → ℝ := fun g ↦ if g = 0 ∨ g = 1 then 1 else 0
  have hq₁ : ∀ g : Fin 4, q₁ g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦ by
    dsimp [q₁]; split_ifs <;> norm_num
  let P₁ : PMF Z := (isProbDist_fin4AuditDist q₁ hq₁).toPMF
  have hq1_0 : q₁ 0 = 1 := by simp [q₁]
  have hq1_1 : q₁ 1 = 1 := by simp [q₁]
  have hq1_2 : q₁ 2 = 0 := by simp [q₁]
  have hq1_3 : q₁ 3 = 0 := by simp [q₁]
  have hv₀ : groupMarginal P₀ group = v :=
    funext fun g ↦ groupMarginal_fin4AuditPMF q₀ hq₀ g
  have hv₁ : groupMarginal P₁ group = v :=
    funext fun g ↦ groupMarginal_fin4AuditPMF q₁ hq₁ g
  have hP₀ : P₀ ∈ nullRegion (fun P ↦ cvarFairness α w P group L) := by
    rw [mem_nullRegion_iff]
    have hqos (g : G) : condGroupQoS P₀ group L g = 1 / 2 :=
      condGroupQoS_fin4AuditPMF q₀ hq₀ g
    have havg : avgQualityOfService P₀ group L w = 1 / 2 := by
      rw [avgQualityOfService_def]
      simp_rw [hqos]
      dsimp [G, w]
      rw [Fin.sum_univ_four]
      norm_num
    refine le_antisymm ?_ (cvarFairness_nonneg _ _ _ _ _)
    refine (cvarFairness_le_maxGapFairness (P := P₀) (group := group) hα1 hw
      (fun z ↦ predIndicator_mem_Icc z)).2.1.trans ?_
    rw [maxGapFairness_le_iff]
    intro g
    exact (by rw [groupFairnessGap_def, hqos g, havg, sub_self, abs_zero] :
      groupFairnessGap P₀ group L w g = 0).le
  have hP₁ : P₁ ∈ altRegion (fun P ↦ cvarFairness α w P group L) ε := by
    rw [mem_altRegion_iff, cvarFairness_eq_of_lt_one hα1]
    have hqos (g : Fin 4) : condGroupQoS P₁ group L g = q₁ g :=
      condGroupQoS_fin4AuditPMF q₁ hq₁ g
    have havg : avgQualityOfService P₁ group L w = 1 / 2 := by
      rw [avgQualityOfService_def]
      simp_rw [hqos]
      dsimp [G]
      rw [Fin.sum_univ_four, hq1_0, hq1_1, hq1_2, hq1_3]
      dsimp [w]
      norm_num
    let Q : Finset (Fin 4) := {0, 1}
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have hQ_mem : Q ∈ cvarFeasibleSubsets w α := by
      rw [mem_cvarFeasibleSubsets_iff]
      dsimp [Q]
      rw [Finset.sum_pair h01]
      dsimp [w, α]
      norm_num
    have hle_sup := Finset.le_sup'
      (fun S : Finset G ↦ ∑ g ∈ S, w g * groupFairnessGap P₁ group L w g) hQ_mem
    have hsum_Q : ∑ g ∈ Q, w g * groupFairnessGap P₁ group L w g = 1 / 4 := by
      dsimp [Q]
      rw [Finset.sum_pair h01]
      simp_rw [groupFairnessGap_def]
      rw [hqos 0, hqos 1, havg, hq1_0, hq1_1]
      dsimp [w]
      rw [show |(1 : ℝ) - 1 / 2| = 1 / 2 by rw [abs_of_nonneg (by norm_num)]; norm_num]
      norm_num
    rw [hsum_Q] at hle_sup
    have h1α : (1 - α)⁻¹ = 2 := by dsimp [α]; norm_num
    rw [h1α]
    dsimp [ε]
    linarith
  have hne : P₀ ≠ P₁ := fun h ↦ by
    have h0 : cvarFairness α w P₀ group L = 0 := mem_nullRegion_iff.mp hP₀
    have h1 : ε ≤ cvarFairness α w P₁ group L := mem_altRegion_iff.mp hP₁
    rw [← h, h0] at h1
    linarith
  have hthm := thm_weighted_upper hα0 hα1 hε hw hw_le hL hv₀ hv₁ hv_pos hP₀ hP₁ hn
  have hsmall :=
    thm_weighted_upper_small_nv hα0 hα1 hε hw hw_le hL hv₀ hv₁ hv_pos hP₀ hP₁ hn hnv
  have hcor := cor_sample_complexity_weighted hα0 hα1 hε hw hw_le hL hv₀ hv₁ hv_pos hP₀ hP₁
  exact ⟨hcard, hcard2, hα_pos, hα1, hε, hw, hv, hw_pos, hv_pos, hw_le, hv_tilted, hL, hn, hnv,
    hnGen, hnTilted, P₀, P₁, hne, hv₀, hv₁, hP₀, hP₁, ⟨hthm, hsmall⟩, hcor.1,
    hcor.2 hv_tilted, hcor.1 (n := nGen) le_rfl, hcor.2 hv_tilted (n := nTilted) le_rfl⟩

end WeightedTestingWitness

end Papers.arxiv_2312_03867
