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

public import Papers.arxiv_2312_03867.CVaRTestingConverse

/-!
# Boundary Counterexamples and `v2` Explicit Error Lower Bound (`arXiv:2312.03867v2`)

Boundary / parameter-range counterexamples for Section 6 and
Appendix D of `arXiv:2312.03867v2`, the sharp Cauchy–Schwarz
upper bounds `cvarFairness ≤ 1 / (2 √(1 - α))` and `cvarFairness ≤ 1 / (2 (1 - α))`, and the
`v2` explicit error lower bound (`\label{thm:converse_CVaR}`, Statistical Parity and Equal
Opportunity) together with a joint-hypothesis non-vacuity witness for `lem_main_chi_bound_cvar`.
-/

public section

namespace Papers.arxiv_2312_03867

open ProbabilityTheory Finset

section ConverseCounterexamples

/-- Sharp Cauchy–Schwarz bound `cvarFairness α w P group L ≤ 1 / (2 * √(1 - α))` for `α < 1`,
`w ∈ Δ^{|𝒢|}`, and `L ∈ [0, 1]`. -/
theorem cvarFairness_le_half_inv_sqrt_one_sub {Z G : Type*} [Fintype Z] [Fintype G]
    {α : ℝ} (hα : α < 1) {w : G → ℝ} (hw : IsProbDist w) (P : PMF Z) (group : Z → G)
    {L : Z → ℝ} (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) :
    cvarFairness α w P group L ≤ 1 / (2 * Real.sqrt (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  obtain ⟨Q, hQ_mem, hQ_eq⟩ := Finset.exists_mem_eq_sup' (cvarFeasibleSubsets_nonempty w hα.le)
    (fun Q : Finset G ↦ ∑ g ∈ Q, w g * groupFairnessGap P group L w g)
  have hQ_sub : ∑ g ∈ Q, w g ≤ 1 - α := mem_cvarFeasibleSubsets_iff.mp hQ_mem
  have hcs : (∑ g ∈ Q, w g * groupFairnessGap P group L w g) ^ 2 ≤
      (∑ g ∈ Q, w g) * ∑ g ∈ Q, w g * groupFairnessGap P group L w g ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Q
      (fun g ↦ Real.sqrt (w g)) (fun g ↦ Real.sqrt (w g) * groupFairnessGap P group L w g)
    simpa [Finset.sum_congr rfl fun g _ ↦ show Real.sqrt (w g) *
            (Real.sqrt (w g) * groupFairnessGap P group L w g) =
          w g * groupFairnessGap P group L w g by
          rw [← mul_assoc, Real.mul_self_sqrt (hw.nonneg g)],
      Finset.sum_congr rfl fun g _ ↦ Real.sq_sqrt (hw.nonneg g),
      Finset.sum_congr rfl fun g _ ↦ show (Real.sqrt (w g) * groupFairnessGap P group L w g) ^ 2 =
        w g * groupFairnessGap P group L w g ^ 2 by rw [mul_pow, Real.sq_sqrt (hw.nonneg g)]]
      using h1
  have hexpand : ∑ g : G, w g * groupFairnessGap P group L w g ^ 2 =
      ∑ g : G, w g * condGroupQoS P group L g ^ 2 - avgQualityOfService P group L w ^ 2 := by
    rw [Finset.sum_congr rfl fun g _ ↦ show w g * groupFairnessGap P group L w g ^ 2 =
        w g * condGroupQoS P group L g ^ 2 - (2 * avgQualityOfService P group L w) *
          (w g * condGroupQoS P group L g) + avgQualityOfService P group L w ^ 2 * w g by
        rw [groupFairnessGap_def, sq_abs]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← avgQualityOfService_def, hw.sum_eq_one]; ring
  have hvar_le : ∑ g : G, w g * groupFairnessGap P group L w g ^ 2 ≤ 1 / 4 := by
    rw [hexpand]
    have hsq_le : ∑ g : G, w g * condGroupQoS P group L g ^ 2 ≤
        avgQualityOfService P group L w := by
      rw [avgQualityOfService_def]
      refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.nonneg g)
      have hmem := condGroupQoS_mem_Icc (P := P) (group := group) hL g
      nlinarith [hmem.1, hmem.2]
    linarith [sq_nonneg (avgQualityOfService P group L w - 1 / 2)]
  have hQ_var : ∑ g ∈ Q, w g * groupFairnessGap P group L w g ^ 2 ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) fun g _ _ ↦
      mul_nonneg (hw.nonneg g) (sq_nonneg _)).trans hvar_le
  have hS_sq : (∑ g ∈ Q, w g * groupFairnessGap P group L w g) ^ 2 ≤ (1 - α) * (1 / 4) :=
    hcs.trans (mul_le_mul hQ_sub hQ_var
      (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hw.nonneg g) (sq_nonneg _)) h1α.le)
  have hcvar_sq : cvarFairness α w P group L ^ 2 ≤ (1 / (2 * Real.sqrt (1 - α))) ^ 2 := by
    rw [cvarFairness_eq_of_lt_one hα, hQ_eq, mul_pow, div_pow, mul_pow,
      Real.sq_sqrt h1α.le, show (1 : ℝ) ^ 2 = 1 by ring]
    calc (1 - α)⁻¹ ^ 2 * (∑ g ∈ Q, w g * groupFairnessGap P group L w g) ^ 2
        ≤ (1 - α)⁻¹ ^ 2 * ((1 - α) * (1 / 4)) :=
          mul_le_mul_of_nonneg_left hS_sq (sq_nonneg _)
      _ = 1 / (2 ^ 2 * (1 - α)) := by field_simp [h1α.ne']; ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcvar_sq

/-- Linear-denominator upper bound `cvarFairness α w P group L ≤ 1 / (2 * (1 - α))` for
`0 ≤ α < 1`, `w ∈ Δ^{|𝒢|}`, and `L ∈ [0, 1]`. -/
theorem cvarFairness_le_half_inv_one_sub {Z G : Type*} [Fintype Z] [Fintype G]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {w : G → ℝ} (hw : IsProbDist w) (P : PMF Z)
    (group : Z → G) {L : Z → ℝ} (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) :
    cvarFairness α w P group L ≤ 1 / (2 * (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsqrt_le : Real.sqrt (1 - α) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsq : 1 - α ≤ Real.sqrt (1 - α) := by
    nlinarith [Real.sq_sqrt h1α.le, Real.sqrt_nonneg (1 - α)]
  exact (cvarFairness_le_half_inv_sqrt_one_sub hα1 hw P group hL).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))

/-- Boundary / parameter-range counterexample 1 (`main.tex` lines 1342, 1358; `theoretical.tex`
line 1189): for `|𝒢| = 512`, `α = 3 / 4`, `ε = 3 / 2`, the condition
`0 < ε ≤ α |𝒢|^{1/3} / 4` holds, yet `altRegion (cvarFairness α w · ...) ε = ∅` because
`F_CVaR ≤ F_MaxGap ≤ 1 < 3 / 2`. -/
theorem erratum_converse_eps_exceeds_one (X : Type*) [Fintype X] :
    let G := Fin 512; let w := uniformGroupWeights G; let α : ℝ := 3 / 4; let ε : ℝ := 3 / 2
    0 < α ∧ α < 1 ∧ 0 < ε ∧ ε ≤ α * (Fintype.card G : ℝ) ^ (1 / 3 : ℝ) / 4 ∧
      altRegion (fun P : PMF (AuditOutcome X G) ↦
        cvarFairness α w P AuditOutcome.group predIndicator) ε = ∅ := by
  intro G w α ε; have h512 : (Fintype.card G : ℝ) ^ (1 / 3 : ℝ) = 8 := by
    have hcast : (Fintype.card G : ℝ) = (8 : ℝ) ^ (3 : ℕ) := by simp [G]; norm_num
    rw [hcast, ← Real.rpow_natCast 8 3, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [h512]; norm_num, ?_⟩
  ext P; simp only [mem_altRegion_iff, Set.mem_empty_iff_false, iff_false, not_le]
  have hle := cvarFairness_le_maxGapFairness (P := P) (group := AuditOutcome.group)
    (show α < 1 by norm_num) (isProbDist_uniformGroupWeights G) (fun z ↦ predIndicator_mem_Icc z)
  dsimp [w, ε]; linarith [hle.2.1, hle.2.2]

/-- Boundary / parameter-range counterexample 2 (`main.tex` lines 1342, 1358): even for `ε < 1`,
`cvarFairness ≤ 1 / (2 * (1 - α))` forces `altRegion ε = ∅` inside `0 < ε ≤ α |𝒢|^{1/3} / 4`:
at `|𝒢| = 256^3`, `α = 1 / 100`, `ε = 3 / 5 < 1`, the parameter inequalities hold
(`ε ≤ α |𝒢|^{1/3} / 4 = 16 / 25`), yet `1 / (2 * (1 - α)) = 50 / 99 < ε`, so
`altRegion ε = ∅`. -/
theorem erratum_converse_eps_exceeds_half_inv_one_sub (X : Type*) [Fintype X] :
    let G := Fin (256 ^ 3); let w := uniformGroupWeights G; let α : ℝ := 1 / 100
    let ε : ℝ := 3 / 5
    0 < α ∧ α ≤ 1 - (Fintype.card G : ℝ)⁻¹ ∧ 0 < ε ∧ ε < 1 ∧
      ε ≤ α * (Fintype.card G : ℝ) ^ (1 / 3 : ℝ) / 4 ∧ 1 / (2 * (1 - α)) < ε ∧
      altRegion (fun P : PMF (AuditOutcome X G) ↦
        cvarFairness α w P AuditOutcome.group predIndicator) ε = ∅ := by
  intro G w α ε
  have hrt : (Fintype.card G : ℝ) ^ (1 / 3 : ℝ) = 256 := by
    have hcast : (Fintype.card G : ℝ) = (256 : ℝ) ^ (3 : ℕ) := by simp [G]; norm_num
    rw [hcast, ← Real.rpow_natCast 256 3, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by rw [hrt]; norm_num, by norm_num, ?_⟩
  · simp [G, α]; norm_num
  · ext P; simp only [mem_altRegion_iff, Set.mem_empty_iff_false, iff_false, not_le]
    have hle := cvarFairness_le_half_inv_one_sub (P := P) (group := AuditOutcome.group)
      (by norm_num : 0 ≤ α) (by norm_num : α < 1) (isProbDist_uniformGroupWeights G)
      (fun z ↦ predIndicator_mem_Icc z)
    exact lt_of_le_of_lt hle (by dsimp [α, ε]; norm_num)

/-- Boundary / parameter-range counterexample 3 (`theoretical.tex` lines 1137, 1189): for
`|𝒢| = 2`, `α = 3 / 4`, `ε = 1 / 8`, we have `0 < α < 1` and `0 < ε ≤ 1 / 4`, yet
`(1 - α) |𝒢| = 1 / 2 < 1`, so `⌊(1 - α) |𝒢|⌋ = 0` and only `Q = ∅` is feasible for CVaR.
Adding `α ≤ 1 - |𝒢|⁻¹` ensures `1 ≤ ⌊(1 - α) |𝒢|⌋` and avoids division by zero in
`eq:def_epsilon_g`. -/
theorem erratum_converse_small_group_empty_Q :
    let G := Fin 2; let w := uniformGroupWeights G; let α : ℝ := 3 / 4; let ε : ℝ := 1 / 8
    0 < α ∧ α < 1 ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ ⌊(1 - α) * (Fintype.card G : ℝ)⌋₊ = 0 ∧
      ∀ Q ∈ cvarFeasibleSubsets w α, Q = ∅ := by
  intro G w α ε; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    Nat.floor_eq_zero.mpr (by simp [G, α]; norm_num), fun Q hQ ↦ ?_⟩
  rw [mem_cvarFeasibleSubsets_iff] at hQ
  simp only [w, uniformGroupWeights_apply, Finset.sum_const, nsmul_eq_mul] at hQ
  dsimp [G, α] at hQ; norm_num at hQ
  refine Finset.card_eq_zero.mp <| by_contra fun hne ↦ ?_
  have : (1 : ℝ) ≤ Q.card := by exact_mod_cast Nat.pos_of_ne_zero hne
  linarith

/-- Boundary / parameter-range counterexample 4 (`theoretical.tex` lines 1170, 1189): in
Appendix D, `τ ε_g / w_g` with `|Q| = ⌊(1 - α) |𝒢|⌋` can cause the unbalanced profile
`1 / 2 ± τ ε_g / w_g` to exit `[0, 1]` whenever `ε > α / 2`. At `|𝒢| = 512`, `α = 1 / 4`,
`ε = 1 / 4` (satisfying `ε ≤ 1 / 4`, `ε ≤ α |𝒢|^{1/3} / 4 = 1 / 2`, and `α ≤ 1 - |𝒢|⁻¹`),
`|Q| = 384` gives `3 / 2 > 1` and `-1 / 2 < 0` on `g ∈ Q`. The balanced perturbation in
`lem_main_chi_bound_cvar` avoids this restriction. -/
theorem erratum_converse_unbalanced_profile_out_of_range :
    let G := Fin 512; let w := uniformGroupWeights G; let α : ℝ := 1 / 4; let ε : ℝ := 1 / 4
    let Q := Finset.univ.filter fun g : G ↦ g.1 < ⌊(1 - α) * (Fintype.card G : ℝ)⌋₊
    0 < α ∧ α ≤ 1 - (Fintype.card G : ℝ)⁻¹ ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      ε ≤ α * (Fintype.card G : ℝ) ^ (1 / 3 : ℝ) / 4 ∧ Q.card = 384 ∧
      ∀ g ∈ Q, 1 < 1 / 2 + cvarTau α * cvarEpsGroup ε Q / w g ∧
        1 / 2 - cvarTau α * cvarEpsGroup ε Q / w g < 0 := by
  intro G w α ε Q
  have h512 : (Fintype.card G : ℝ) ^ (1 / 3 : ℝ) = 8 := by
    have hcast : (Fintype.card G : ℝ) = (8 : ℝ) ^ (3 : ℕ) := by simp [G]; norm_num
    rw [hcast, ← Real.rpow_natCast 8 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hfl : ⌊(1 - α) * (Fintype.card G : ℝ)⌋₊ = 384 := by
    have hval : (1 - α) * (Fintype.card G : ℝ) = ((384 : ℕ) : ℝ) := by simp [G, α]; norm_num
    rw [hval, Nat.floor_natCast]
  have hQ_card : Q.card = 384 := by
    have himg : Q = Finset.univ.image (Fin.castLE (by omega : 384 ≤ 512)) := by
      ext g; simp only [Q, hfl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hg ↦ ⟨⟨g.1, hg⟩, Fin.ext rfl⟩, by rintro ⟨i, -, rfl⟩; exact i.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  refine ⟨by norm_num, by simp [G, α]; norm_num, by norm_num, by norm_num,
    by rw [h512]; norm_num, hQ_card, fun g _ ↦ ?_⟩
  dsimp [w]; rw [cvarTau_def, cvarEpsGroup_def, hQ_card, uniformGroupWeights_apply]
  dsimp [G, α, ε]; norm_num

end ConverseCounterexamples

section ExplicitErrorLowerBound

open scoped BigOperators ENNReal
open MeasureTheory InformationTheory

private lemma error_lower_bound_of_chi_bound {X G : Type*}
    [Fintype X] [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹) (n : ℕ)
    (P₀ : PMF (AuditOutcome X G)) (k : ℕ) (P : (Fin k → Bool) → PMF (AuditOutcome X G))
    (ψ : DecisionRule (AuditOutcome X G) n)
    (hχ_ne : let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
      chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure ≠ ∞)
    (hχ_128 : let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
      (chiSqDiv (mixProductPMF P n).toMeasure (iidProductPMF P₀ n).toMeasure).toReal ≤
        Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) - 1) :
    1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
          (α ^ 4 * Fintype.card G)) - 1) ≤
      2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
        (∑ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ) ∧
    1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
          (α ^ 4 * Fintype.card G)) - 1) ≤
      2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
        (∑ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ) ∧
    ∃ u : Fin k → Bool,
      1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
            (α ^ 4 * Fintype.card G)) - 1) ≤
        2 * testErrorProb P₀ (P u) n ψ := by
  let _ : MeasurableSpace (Fin n → AuditOutcome X G) := ⊤
  have hle_cam := two_mul_inf_error_ge_one_sub_half_sqrt_chiSqDiv P₀ P n ψ hχ_ne
  dsimp only at hle_cam hχ_128
  have h128 : 1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
        (α ^ 4 * Fintype.card G)) - 1) ≤
      2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
        (∑ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ) := by
    have hsqrt := Real.sqrt_le_sqrt hχ_128
    linarith
  have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have h1α : 0 ≤ 1 - α := by
    have : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.mpr hcard_pos.le
    linarith
  have hexp_mono : Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
      (α ^ 4 * Fintype.card G)) - 1 ≤
      Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) - 1 := by
    refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
    have hnn : 0 ≤ (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) := by
      have hα4 : 0 ≤ α ^ 4 := by rw [show α ^ 4 = (α ^ 2) ^ 2 by ring]; exact sq_nonneg _
      have hε4 : 0 ≤ ε ^ 4 := by rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]; exact sq_nonneg _
      exact div_nonneg (mul_nonneg (mul_nonneg h1α (sq_nonneg _)) hε4)
        (mul_nonneg hα4 hcard_pos.le)
    rw [show 128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) =
        128 * ((1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) by ring,
      show 1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G) =
        1024 * ((1 - α) * (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  have h1024 : 1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
        (α ^ 4 * Fintype.card G)) - 1) ≤
      2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
        (∑ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ) := by
    have hsqrt := Real.sqrt_le_sqrt hexp_mono
    linarith
  refine ⟨h128, h1024, ?_⟩
  by_contra hlt
  have hlt' : ∀ u ∈ (Finset.univ : Finset (Fin k → Bool)),
      2 * testErrorProb P₀ (P u) n ψ < 1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) *
        (n : ℝ) ^ 2 * ε ^ 4 / (α ^ 4 * Fintype.card G)) - 1) :=
    fun u _ ↦ lt_of_not_ge fun hle ↦ hlt ⟨u, hle⟩
  have hcardU_pos : (0 : ℝ) < Fintype.card (Fin k → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum_lt
  have havg_lt := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcardU_pos)
  rw [mul_left_comm (Fintype.card (Fin k → Bool) : ℝ)⁻¹ 2, inv_mul_cancel_left₀ hcardU_pos.ne',
    ← mul_assoc] at havg_lt
  linarith

/-- **Explicit Error Lower Bound (`thm:converse_CVaR`, Statistical Parity)**:
For uniform group weights `w_g = |𝒢|⁻¹`, `α ∈ (0, 1 - |𝒢|⁻¹]`, `ε ∈ (0, 1 / 4]`, and `n : ℕ`,
there exist `P₀ ∈ nullRegion` and `{P_u} ⊂ altRegion · ε` with uniform group marginals such
that every decision rule `ψ` satisfies both the sharp `128`-constant average error lower bound, the
explicit `1024`-constant lower bound from `main.tex`, and a
pointwise worst-case alternative `u` meeting the `1024`-constant bound. -/
theorem thm_converse_cvar_error_lower_bound {X G : Type*}
    [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (n : ℕ) :
    ∃ (P₀ : PMF (AuditOutcome X G)) (k : ℕ) (P : (Fin k → Bool) → PMF (AuditOutcome X G)),
      (∀ g : G, groupMarginal P₀ AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      (∀ (u : Fin k → Bool) (g : G),
        groupMarginal (P u) AuditOutcome.group g = (Fintype.card G : ℝ)⁻¹) ∧
      P₀ ∈ nullRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
        AuditOutcome.group predIndicator) ∧
      (∀ u : Fin k → Bool, P u ∈ altRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
        AuditOutcome.group predIndicator) ε) ∧
      ∀ ψ : DecisionRule (AuditOutcome X G) n,
        1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
              (α ^ 4 * Fintype.card G)) - 1) ≤
          2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
            (∑ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ) ∧
        1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
              (α ^ 4 * Fintype.card G)) - 1) ≤
          2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ *
            (∑ u : Fin k → Bool, testErrorProb P₀ (P u) n ψ) ∧
        ∃ u : Fin k → Bool,
          1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
                (α ^ 4 * Fintype.card G)) - 1) ≤
            2 * testErrorProb P₀ (P u) n ψ := by
  obtain ⟨P₀, k, P, hm₀, hm₁, hP₀, hP₁, _, _, _, _, hχ_ne, hχ_128⟩ :=
    lem_main_chi_bound_cvar (X := X) (G := G) hα_pos hα_le hε_pos hε_le n
  exact ⟨P₀, k, P, hm₀, hm₁, hP₀, hP₁,
    fun ψ ↦ error_lower_bound_of_chi_bound hα_le n P₀ k P ψ hχ_ne hχ_128⟩

/-- **Explicit Error Lower Bound (`thm:converse_CVaR`, Equal Opportunity)**:
Conditioned formulation via `condLabelPMF · false` (`P_{· | Y = 0}`, matching
`eg:equal_opportunity` and `thm_converse_cvar_sample_complexity_eo`). -/
theorem thm_converse_cvar_error_lower_bound_eo {X G : Type*}
    [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
    {α ε : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (n : ℕ) :
    ∃ (P₀ : PMF (AuditOutcome X G)) (k : ℕ) (P : (Fin k → Bool) → PMF (AuditOutcome X G))
      (hy₀ : 0 < ∑ z : AuditOutcome X G, if z.label = false then (P₀ z).toReal else 0)
      (hy₁ : ∀ u : Fin k → Bool,
        0 < ∑ z : AuditOutcome X G, if z.label = false then (P u z).toReal else 0),
      (∀ g : G, groupMarginal (condLabelPMF P₀ false hy₀) AuditOutcome.group g =
        (Fintype.card G : ℝ)⁻¹) ∧
      (∀ (u : Fin k → Bool) (g : G),
        groupMarginal (condLabelPMF (P u) false (hy₁ u)) AuditOutcome.group g =
          (Fintype.card G : ℝ)⁻¹) ∧
      condLabelPMF P₀ false hy₀ ∈ nullRegion (fun μ ↦
        cvarFairness α (uniformGroupWeights G) μ AuditOutcome.group predIndicator) ∧
      (∀ u : Fin k → Bool, condLabelPMF (P u) false (hy₁ u) ∈ altRegion (fun μ ↦
        cvarFairness α (uniformGroupWeights G) μ AuditOutcome.group predIndicator) ε) ∧
      ∀ ψ : DecisionRule (AuditOutcome X G) n,
        1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (128 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
              (α ^ 4 * Fintype.card G)) - 1) ≤
          2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ * (∑ u : Fin k → Bool,
            testErrorProb (condLabelPMF P₀ false hy₀) (condLabelPMF (P u) false (hy₁ u)) n ψ) ∧
        1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
              (α ^ 4 * Fintype.card G)) - 1) ≤
          2 * (Fintype.card (Fin k → Bool) : ℝ)⁻¹ * (∑ u : Fin k → Bool,
            testErrorProb (condLabelPMF P₀ false hy₀) (condLabelPMF (P u) false (hy₁ u)) n ψ) ∧
        ∃ u : Fin k → Bool,
          1 - (1 / 2 : ℝ) * Real.sqrt (Real.exp (1024 * (1 - α) * (n : ℝ) ^ 2 * ε ^ 4 /
                (α ^ 4 * Fintype.card G)) - 1) ≤
            2 * testErrorProb (condLabelPMF P₀ false hy₀)
              (condLabelPMF (P u) false (hy₁ u)) n ψ := by
  obtain ⟨P₀, k, P, hm₀, hm₁, hP₀, hP₁, hy₁, hy₀, hcond₀, hcond₁, hχ_ne, hχ_128⟩ :=
    lem_main_chi_bound_cvar (X := X) (G := G) hα_pos hα_le hε_pos hε_le n
  refine ⟨P₀, k, P, hy₀, hy₁, ?_⟩
  rw [hcond₀ hy₀]
  simp_rw [hcond₁]
  exact ⟨hm₀, hm₁, hP₀, hP₁,
    fun ψ ↦ error_lower_bound_of_chi_bound hα_le n P₀ k P ψ hχ_ne hχ_128⟩

/-- Joint-hypothesis non-vacuity witness for `lem_main_chi_bound_cvar` on `G = Fin 4`,
`X = Unit`, `α = 1 / 2`, `ε = 1 / 4`, instantiated at `n = 1`. -/
theorem thm_converse_cvar_witness :
    let G := Fin 4; let X := Unit; let α : ℝ := 1 / 2; let ε : ℝ := 1 / 4
    0 < α ∧ α ≤ 1 - (Fintype.card G : ℝ)⁻¹ ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∃ P₀ P₁ : PMF (AuditOutcome X G),
        (∀ g : G, groupMarginal P₀ AuditOutcome.group g = 1 / 4) ∧
        (∀ g : G, groupMarginal P₁ AuditOutcome.group g = 1 / 4) ∧
        P₀ ∈ nullRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
          AuditOutcome.group predIndicator) ∧
        P₁ ∈ altRegion (fun μ ↦ cvarFairness α (uniformGroupWeights G) μ
          AuditOutcome.group predIndicator) ε := by
  intro G X α ε
  have hα_pos : 0 < α := by norm_num
  have hα_le : α ≤ 1 - (Fintype.card G : ℝ)⁻¹ := by
    dsimp [G, α]; rw [Fintype.card_fin]; norm_num
  have hε_pos : 0 < ε := by norm_num
  have hε_le : ε ≤ 1 / 4 := by norm_num
  obtain ⟨P₀, k, P, hm₀, hm₁, hP₀, hP₁, -⟩ :=
    lem_main_chi_bound_cvar (X := X) (G := G) hα_pos hα_le hε_pos hε_le 1
  let u₀ : Fin k → Bool := fun _ ↦ true
  have hinv : (Fintype.card G : ℝ)⁻¹ = 1 / 4 := by
    dsimp [G]; rw [Fintype.card_fin]; norm_num
  exact ⟨hα_pos, hα_le, hε_pos, hε_le, P₀, P u₀,
    fun g ↦ (hm₀ g).trans hinv, fun g ↦ (hm₁ u₀ g).trans hinv, hP₀, hP₁ u₀⟩

end ExplicitErrorLowerBound

end Papers.arxiv_2312_03867
