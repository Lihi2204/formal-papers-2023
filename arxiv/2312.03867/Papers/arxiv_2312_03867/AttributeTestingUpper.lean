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

public import Papers.arxiv_2312_03867.MultiGroupTesting

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Attribute-Specific Sampling Upper Bounds (`arXiv:2312.03867v2`)

Formalization of Section 5.3 (`thm:att_upper_new`, `cor:samplecomplexityalg_att`), Appendix C,
and the Theorem 2 upper-bound counterexample for `arXiv:2312.03867v2` (see `AttributeTestingNotes`
for Corollary 2 counterexample `erratum_cor2_missing_one_sub_alpha_sq`):

1. **Attribute-specific sampling (`thm:att_upper_new`, `cor:samplecomplexityalg_att`)**:
   `attrCountPMF` (`γ = n / 2`), `attrCountPMF_toMeasure_map_cast`, `thm_attr_upper`
   (`O(1 / ((1 - α)^2 ε^4 n))`), and `cor_attr_sample_complexity` (`O(1 / ((1 - α)^2 ε^4))`).
2. **Compiled-source discrepancy counterexample**:
   `erratum_thm2_unbounded_n_nonvanishing_error`.

## Source correspondence
* `main.tex`: `\label{thm:att_upper_new}`,
  `\label{cor:samplecomplexityalg_att}`.
* `theoretical.tex`: `\label{sec:upper_bound_CVaR}`.

## Formalization notes
* Theorem 2 (`thm:att_upper_new`) requires `(n / 2) * w g ≤ 1` for all `g` (the bound fails
  to vanish as `n → ∞` for fixed `w`).
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section AttributeSamplingAndTheorem2

private lemma L_mem_Icc {Z : Type*} {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) (z : Z) :
    L z ∈ Set.Icc (0 : ℝ) 1 := by rcases hL z with h | h <;> rw [h] <;> norm_num

/-- Attribute-specific sampling count PMF `Q_g`: `M_g = 2` w.p. `min 1 ((n/2) * w_g)` and `0`
otherwise (`thm:att_upper_new`, `γ = n / 2`). -/
noncomputable def attrCountPMF {G : Type*} [Fintype G] (n : ℕ) (w : G → ℝ) (hw : IsProbDist w)
    (g : G) : PMF ℕ :=
  let p : ℝ := min 1 ((n : ℝ) / 2 * w g)
  let f : ℕ → ℝ≥0∞ := fun k ↦ if k = 2 then ENNReal.ofReal p
    else if k = 0 then ENNReal.ofReal (1 - p) else 0
  PMF.ofFinset f {0, 2} (by
    rw [Finset.sum_pair (by decide)]; simp only [f, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hp0 : 0 ≤ p := le_min zero_le_one (mul_nonneg (by positivity) (hw.nonneg g))
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (min_le_left _ _)) hp0, sub_add_cancel,
      ENNReal.ofReal_one])
    fun k hk ↦ by simp [f, show k ≠ 0 from fun h ↦ hk (h ▸ Finset.mem_insert_self _ _),
      show k ≠ 2 from fun h ↦ hk (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _))]

lemma attrCountPMF_apply {G : Type*} [Fintype G] (n : ℕ) (w : G → ℝ) (hw : IsProbDist w) (g : G)
    (k : ℕ) : attrCountPMF n w hw g k = if k = 2 then ENNReal.ofReal (min 1 ((n : ℝ) / 2 * w g))
      else if k = 0 then ENNReal.ofReal (1 - min 1 ((n : ℝ) / 2 * w g)) else 0 := by rfl

/-- Support and tail probabilities `p₁ = p₂ = min 1 ((n / 2) * w g)` for `attrCountPMF`. -/
lemma attrCountPMF_support {G : Type*} [Fintype G] (n : ℕ) (w : G → ℝ) (hw : IsProbDist w)
    (g : G) : (∀ m, 2 < m → attrCountPMF n w hw g m = 0) ∧
    (1 - (attrCountPMF n w hw g 0).toReal = min 1 ((n : ℝ) / 2 * w g)) ∧
    (1 - (attrCountPMF n w hw g 0).toReal - (attrCountPMF n w hw g 1).toReal =
      min 1 ((n : ℝ) / 2 * w g)) := by
  have hp1 : min 1 ((n : ℝ) / 2 * w g) ≤ 1 := min_le_left _ _
  refine ⟨fun m hm ↦ by simp [attrCountPMF_apply, show m ≠ 2 by omega, show m ≠ 0 by omega],
    ?_, ?_⟩
  · rw [attrCountPMF_apply, ite_eq_right (by omega), ite_eq_left rfl,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]; ring
  · rw [attrCountPMF_apply, ite_eq_right (by omega), ite_eq_left rfl,
      attrCountPMF_apply, ite_eq_right (by omega), ite_eq_right (by omega), ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]; ring

/-- Bridge identifying the real pushforward of `attrCountPMF` with
`attrSampleDist n (n / 2) w g`. -/
lemma attrCountPMF_toMeasure_map_cast {G : Type*} [Fintype G] {n : ℕ} (hn : 0 < n)
    {w : G → ℝ} (hw : IsProbDist w) (g : G) :
    (attrCountPMF n w hw g).toMeasure.map (Nat.cast : ℕ → ℝ) =
      attrSampleDist n ((n : ℝ) / 2) w g := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hγ_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
  have hval : (if (0 : ℝ) < (n : ℝ) / 2 then (n : ℝ) / ((n : ℝ) / 2) else 0) = 2 := by
    rw [ite_eq_left hγ_pos]; field_simp [hn_pos.ne']
  have hp_eq : min (max ((n : ℝ) / 2 * w g) 0) 1 = min 1 ((n : ℝ) / 2 * w g) := by
    rw [max_eq_left (mul_nonneg hγ_pos.le (hw.nonneg g)), min_comm]
  let p : unitInterval :=
    ⟨min (max ((n : ℝ) / 2 * w g) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  have hp_val : ((unitInterval.toNNReal p : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal (min 1 ((n : ℝ) / 2 * w g)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact congrArg ENNReal.ofReal hp_eq
  have hpsymm_val : ((unitInterval.toNNReal (unitInterval.symm p) : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal (1 - min 1 ((n : ℝ) / 2 * w g)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact congrArg (fun x ↦ ENNReal.ofReal (1 - x)) hp_eq
  have hattr : attrSampleDist n ((n : ℝ) / 2) w g = ProbabilityTheory.bernoulliMeasure 2 0 p := by
    rw [attrSampleDist_def, hval]
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs,
    PMF.toMeasure_apply (hs := hs.preimage Measurable.of_discrete),
    tsum_eq_sum (s := ({0, 2} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [attrCountPMF_apply, hk.1, hk.2],
    Finset.sum_pair (by decide), hattr, bernoulliMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    ENNReal.smul_def, ENNReal.smul_def, hp_val, hpsymm_val, smul_eq_mul, smul_eq_mul, add_comm]
  congr 1
  · by_cases h2 : (2 : ℝ) ∈ s
    · rw [Set.indicator_of_mem (by simpa using h2), Set.indicator_of_mem h2]
      simp [attrCountPMF_apply]
    · rw [Set.indicator_of_notMem (by simpa using h2), Set.indicator_of_notMem h2, mul_zero]
  · by_cases h0 : (0 : ℝ) ∈ s
    · rw [Set.indicator_of_mem (by simpa using h0), Set.indicator_of_mem h0]
      simp [attrCountPMF_apply]
    · rw [Set.indicator_of_notMem (by simpa using h0), Set.indicator_of_notMem h0, mul_zero]

/-- **Theorem 2 (`thm:att_upper_new`, repaired)**: under attribute-specific sampling with
`γ = n / 2` (`attrCountPMF`), assuming `0 < n`, `0 ≤ α < 1`, `0 < ε`, `∀ g, 0 < w g`,
`∀ g, (n / 2) * w g ≤ 1`, and `∀ g, w g ≤ 1 - α`, both type-I and type-II error probabilities are
at most `384 / ((1 - α)^2 ε^4 n)`, and the average error probability `(typeI + typeII) / 2` is at
most `256 / ((1 - α)^2 ε^4 n)`. -/
theorem thm_attr_upper {G Z : Type*} [Fintype G] [Fintype Z] {n : ℕ} (hn : 0 < n)
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) {w : G → ℝ} (hw : IsProbDist w)
    (hw_pos : ∀ g : G, 0 < w g) (hw_cap : ∀ g : G, (n : ℝ) / 2 * w g ≤ 1)
    (hw_le : ∀ g : G, w g ≤ 1 - α) {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1)
    {group : Z → G} {P₀ P₁ : PMF Z} (hg₀ : ∀ g, 0 < groupMarginal P₀ group g)
    (hg₁ : ∀ g, 0 < groupMarginal P₁ group g) (hP₀ : cvarFairness α w P₀ group L = 0)
    (hP₁ : ε ≤ cvarFairness α w P₁ group L) :
    let Q : G → PMF ℕ := attrCountPMF n w hw
    let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    let e₀ := ∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = true
      then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₀ group g (hg₀ g)) ω).toReal else 0
    let e₁ := ∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = false
      then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₁ group g (hg₁ g)) ω).toReal else 0
    e₀ ≤ 384 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) ∧
    e₁ ≤ 384 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) ∧
    (e₀ + e₁) / 2 ≤ 256 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) := by
  intro Q p₁ p₂ e₀ e₁; have hn_pos : (0 : ℝ) < (n : ℝ) := mod_cast hn
  have hp_eq (g : G) : p₁ g = (n : ℝ) / 2 * w g ∧ p₂ g = (n : ℝ) / 2 * w g :=
    ⟨(attrCountPMF_support n w hw g).2.1.trans (min_eq_right (hw_cap g)),
      (attrCountPMF_support n w hw g).2.2.trans (min_eq_right (hw_cap g))⟩
  have hp₁ (g : G) : 0 < p₁ g := by rw [(hp_eq g).1]; exact mul_pos (by positivity) (hw_pos g)
  have hp₂ (g : G) : 0 < p₂ g := by rw [(hp_eq g).2]; exact mul_pos (by positivity) (hw_pos g)
  have hsum_inv (f : G → ℝ) (hf : ∀ g, f g = (n : ℝ) / 2 * w g) :
      ∑ g : G, w g ^ 2 / f g = 2 / (n : ℝ) := by
    rw [Finset.sum_congr rfl fun g _ ↦ by
      rw [hf g, show w g ^ 2 / ((n : ℝ) / 2 * w g) = w g * (2 / (n : ℝ)) by
        field_simp [hn_pos.ne', (hw_pos g).ne']], ← Finset.sum_mul, hw.sum_eq_one, one_mul]
  have hsum1 := hsum_inv p₁ fun g ↦ (hp_eq g).1
  have hsum2 := hsum_inv p₂ fun g ↦ (hp_eq g).2
  have he₀ := cvar_upper_general_null_sharp Q hα1 hε hw hw_le hL hg₀ hp₁ hp₂ hP₀
  have he₁ := cvar_upper_general_alt_sharp Q hα0 hα1 hε hw hL hg₁ hp₁ hp₂ hP₁
  dsimp only at he₀ he₁; rw [hsum1, hsum2] at he₀ he₁
  have hden : 0 < (1 - α) ^ 2 * ε ^ 4 * (n : ℝ) := by positivity [sub_pos.mpr hα1]
  have h₀ : e₀ ≤ 200 / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) := he₀.trans_eq (by field_simp; ring)
  have h₁ : e₁ ≤ (585 / 2 : ℝ) / ((1 - α) ^ 2 * ε ^ 4 * (n : ℝ)) :=
    he₁.trans_eq (by field_simp; ring)
  refine ⟨h₀.trans (div_le_div_of_nonneg_right (by norm_num) hden.le),
    h₁.trans (div_le_div_of_nonneg_right (by norm_num) hden.le), ?_⟩
  rw [le_div_iff₀ hden]; linarith [(le_div_iff₀ hden).mp h₀, (le_div_iff₀ hden).mp h₁]

/-- **Corollary 2 (`cor:samplecomplexityalg_att`, repaired)**: when
`∀ g, w g ≤ (1 / 38400) * ε ^ 4 * (1 - α) ^ 2`, choosing `n = ⌈25600 / ((1 - α)^2 ε^4)⌉₊`
satisfies `(n / 2) * w g ≤ 1`, `w g ≤ 1 - α`, and average error `≤ 1 / 100`. -/
theorem cor_attr_sample_complexity {G Z : Type*} [Fintype G] [Fintype Z]
    {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 < ε)
    {w : G → ℝ} (hw : IsProbDist w) (hw_pos : ∀ g : G, 0 < w g)
    (hw_small : ∀ g : G, w g ≤ (1 / 38400 : ℝ) * ε ^ 4 * (1 - α) ^ 2)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {group : Z → G}
    {P₀ P₁ : PMF Z} (hg₀ : ∀ g, 0 < groupMarginal P₀ group g)
    (hg₁ : ∀ g, 0 < groupMarginal P₁ group g) (hP₀ : cvarFairness α w P₀ group L = 0)
    (hP₁ : ε ≤ cvarFairness α w P₁ group L) :
    let n : ℕ := ⌈25600 / ((1 - α) ^ 2 * ε ^ 4)⌉₊
    let Q : G → PMF ℕ := attrCountPMF n w hw
    let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    let e₀ := ∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = true
      then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₀ group g (hg₀ g)) ω).toReal else 0
    let e₁ := ∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = false
      then (multiGroupSamplePMF Q (fun g ↦ condGroupPMF P₁ group g (hg₁ g)) ω).toReal else 0
    1 ≤ n ∧ (e₀ + e₁) / 2 ≤ 1 / 100 := by
  intro n Q p₁ p₂ e₀ e₁; have hα_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hε1 : ε ≤ 1 := hP₁.trans (cvarFairness_le_one hα1 hw (L_mem_Icc hL))
  have hden : 0 < (1 - α) ^ 2 * ε ^ 4 := by positivity
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 25600 / ((1 - α) ^ 2 * ε ^ 4))
  have hle_ceil : 25600 / ((1 - α) ^ 2 * ε ^ 4) ≤ (n : ℝ) := Nat.le_ceil _
  have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hden_le1 : (1 - α) ^ 2 * ε ^ 4 ≤ 1 := by nlinarith
  have hw_le (g : G) : w g ≤ 1 - α := (hw_small g).trans (by nlinarith)
  have hw_cap (g : G) : (n : ℝ) / 2 * w g ≤ 1 := by
    have hn_le : (n : ℝ) ≤ 25601 / ((1 - α) ^ 2 * ε ^ 4) := by
      have h1 : (1 : ℝ) ≤ 1 / ((1 - α) ^ 2 * ε ^ 4) := (one_le_div hden).mpr hden_le1
      linarith [show 25600 / ((1 - α) ^ 2 * ε ^ 4) + 1 / ((1 - α) ^ 2 * ε ^ 4) =
        25601 / ((1 - α) ^ 2 * ε ^ 4) by ring]
    calc (n : ℝ) / 2 * w g ≤ (25601 / ((1 - α) ^ 2 * ε ^ 4)) / 2 *
          ((1 / 38400 : ℝ) * ε ^ 4 * (1 - α) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hn_le zero_le_two) (hw_small g)
            (hw_pos g).le (by positivity)
      _ = 25601 / 76800 := by field_simp [hα_pos.ne', hε0.ne']; ring
      _ ≤ 1 := by norm_num
  have hthm := (thm_attr_upper hn_pos hα0 hα1 hε0 hw hw_pos hw_cap hw_le hL hg₀ hg₁ hP₀ hP₁).2.2
  refine ⟨hn_pos, hthm.trans ?_⟩
  rw [div_le_iff₀ (mul_pos hden (mod_cast hn_pos))]; nlinarith [(div_le_iff₀ hden).mp hle_ceil]

end AttributeSamplingAndTheorem2

section Counterexamples

/-- Uniform weights `1 / K` on `Fin K` form a probability distribution for `0 < K`. -/
lemma isProbDist_unifFin {K : ℕ} (hK : 0 < K) :
    IsProbDist (fun _ : Fin K ↦ 1 / (K : ℝ)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    simp [(Nat.cast_ne_zero.mpr hK.ne' : (K : ℝ) ≠ 0)]⟩

/-- Uniform audit distribution on `Fin K × Bool` used in counterexample constructions. -/
noncomputable def unifAuditPMF (K : ℕ) (hK : 0 < K) : PMF (Fin K × Bool) :=
  PMF.ofFintype (fun _ : Fin K × Bool ↦ ((2 * K : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_comm K 2]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _))

/-- Each group has marginal `1 / K` under `unifAuditPMF K hK`. -/
lemma groupMarginal_unifAuditPMF {K : ℕ} (hK : 0 < K) (g : Fin K) :
    groupMarginal (unifAuditPMF K hK) Prod.fst g = 1 / (K : ℝ) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [groupMarginal_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [hg']) (by simp)]
  simp only [↓reduceIte, Fintype.sum_bool, unifAuditPMF, PMF.ofFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; field_simp [hK0]; ring

private lemma condGroupQoS_unifAuditPMF {K : ℕ} (hK : 0 < K) (g : Fin K) :
    condGroupQoS (unifAuditPMF K hK) Prod.fst (fun z ↦ if z.2 then 1 else 0) g = 1 / 2 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hm := groupMarginal_unifAuditPMF hK g
  rw [condGroupQoS_eq_sum_condGroupPMF (by rw [hm]; positivity), Fintype.sum_prod_type,
    Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [condGroupPMF_apply, hg']) (by simp)]
  simp only [condGroupPMF_apply, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, mul_one,
    mul_zero, add_zero]
  rw [hm]
  simp only [unifAuditPMF, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; field_simp [hK0]

/-- Under `unifAuditPMF K hK`, `cvarFairness` equals `0` for every `α < 1`. -/
lemma cvarFairness_unifAuditPMF {K : ℕ} (hK : 0 < K) {α : ℝ} (hα : α < 1) :
    cvarFairness α (fun _ : Fin K ↦ 1 / (K : ℝ)) (unifAuditPMF K hK) Prod.fst
      (fun z ↦ if z.2 then 1 else 0) = 0 := by
  have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have havg : avgQualityOfService (unifAuditPMF K hK) Prod.fst (fun z ↦ if z.2 then 1 else 0)
      (fun _ : Fin K ↦ 1 / (K : ℝ)) = 1 / 2 := by
    rw [avgQualityOfService_def]; simp_rw [condGroupQoS_unifAuditPMF hK]
    simp [(Nat.cast_ne_zero.mpr hK.ne' : (K : ℝ) ≠ 0)]
  refine le_antisymm ((cvarFairness_le_maxGapFairness hα (isProbDist_unifFin hK)
    (L_mem_Icc fun _ ↦ by split_ifs <;> simp)).2.1.trans
      ((maxGapFairness_le_iff _ _ _ _ _).mpr fun g ↦ by
        rw [groupFairnessGap_def, condGroupQoS_unifAuditPMF hK g, havg, sub_self, abs_zero]))
    (cvarFairness_nonneg _ _ _ _ _)

/-- For `2 * K ≤ n`, `attrCountPMF n` with uniform weights saturates to `PMF.pure 2`. -/
lemma attrCountPMF_eq_pure_two {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 2 * K ≤ n) (g : Fin K) :
    attrCountPMF n (fun _ : Fin K ↦ 1 / (K : ℝ)) (isProbDist_unifFin hK) g = PMF.pure 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hn_ge : 2 * (K : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hmin : min 1 ((n : ℝ) / 2 * (1 / (K : ℝ))) = 1 :=
    min_eq_left ((le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mpr (by linarith) |>.trans_eq
      (by ring))
  ext k
  simp only [attrCountPMF_apply, hmin, sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero,
    PMF.pure_apply]
  split_ifs <;> simp_all

/-- Real-valued pointwise evaluation of `condGroupPMF (unifAuditPMF K hK)`. -/
lemma condGroupPMF_unifAuditPMF_toReal {K : ℕ} (hK : 0 < K)
    (g : Fin K) (hg : 0 < groupMarginal (unifAuditPMF K hK) Prod.fst g)
    (z : Fin K × Bool) :
    (condGroupPMF (unifAuditPMF K hK) Prod.fst g hg z).toReal =
      if z.1 = g then 1 / 2 else 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [condGroupPMF_apply, groupMarginal_unifAuditPMF hK g]
  by_cases hz : z.1 = g
  · rw [ite_eq_left hz, ite_eq_left hz]
    simp [unifAuditPMF, PMF.ofFintype_apply]; field_simp [hK0]
  · rw [ite_eq_right hz, ite_eq_right hz]

/-- **Counterexample 2 (`thm:att_upper_new`, missing `(n/2) * max_g w_g ≤ 1` cap)**:
for every `c > 0`, taking `m := max 1 ⌈8 / c⌉₊`, `K := 2 * m`, uniform weights `w g = 1 / K`,
`α := 0`, `ε := 1 / 2`, and `P₀` uniform on `Fin K × Bool` with `L(g, b) = if b then 1 else 0`,
we satisfy `∀ g, w g ≤ c * ε^4`, `∀ g, w g ≤ 1 - α`, `∀ g, 0 < groupMarginal P₀ Prod.fst g`, and
`cvarFairness α w P₀ Prod.fst L = 0`, yet for every `n ≥ 2 * K`,
`attrCountPMF n w hw g = PMF.pure 2` and type-I rejection error is at least `(1 / 4 : ℝ)^K > 0`
(independent of `n`), disproving `e₀ ≤ C / ((1 - α)^2 ε^4 n)` for every `C : ℝ`. -/
theorem erratum_thm2_unbounded_n_nonvanishing_error {c : ℝ} (hc : 0 < c) :
    let m : ℕ := max 1 ⌈8 / c⌉₊
    let K : ℕ := 2 * m
    let w : Fin K → ℝ := fun _ ↦ 1 / (K : ℝ)
    let hw : IsProbDist w := isProbDist_unifFin (by dsimp [K, m]; positivity)
    let L : Fin K × Bool → ℝ := fun z ↦ if z.2 then 1 else 0
    let P₀ : PMF (Fin K × Bool) := unifAuditPMF K (by dsimp [K, m]; positivity)
    (∀ g, w g ≤ c * (1 / 2 : ℝ) ^ 4) ∧ (∀ g, w g ≤ 1 - 0) ∧
      (∀ g, 0 < groupMarginal P₀ Prod.fst g) ∧ cvarFairness 0 w P₀ Prod.fst L = 0 ∧
      (∀ {n : ℕ}, 2 * K ≤ n →
        let Q : Fin K → PMF ℕ := attrCountPMF n w hw
        let p₁ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal
        let p₂ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
        let P_cond : Fin K → PMF (Fin K × Bool) := fun g ↦
          condGroupPMF P₀ Prod.fst g (by rw [groupMarginal_unifAuditPMF]; positivity)
        (1 / 4 : ℝ) ^ K ≤ ∑' ω : MultiGroupSample (Fin K) (Fin K × Bool),
          if cvarThresholdDecision 0 (1 / 2) w p₁ p₂ L ω = true
          then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ∧
      (¬ ∃ C : ℝ, ∀ n : ℕ, 2 * K ≤ n →
        let Q : Fin K → PMF ℕ := attrCountPMF n w hw
        let p₁ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal
        let p₂ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
        let P_cond : Fin K → PMF (Fin K × Bool) := fun g ↦
          condGroupPMF P₀ Prod.fst g (by rw [groupMarginal_unifAuditPMF]; positivity)
        (∑' ω : MultiGroupSample (Fin K) (Fin K × Bool),
          if cvarThresholdDecision 0 (1 / 2) w p₁ p₂ L ω = true
          then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ≤
          C / ((1 - 0) ^ 2 * (1 / 2 : ℝ) ^ 4 * (n : ℝ))) := by
  intro m K w hw L P₀
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_pos : 0 < K := by dsimp [K]; omega
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := mod_cast (by dsimp [K]; omega : 2 ≤ K)
  have hw_small : ∀ g : Fin K, w g ≤ c * (1 / 2 : ℝ) ^ 4 := fun g ↦ by
    have hm_ceil : 8 / c ≤ (m : ℝ) := (Nat.le_ceil (8 / c)).trans (mod_cast le_max_right 1 ⌈8 / c⌉₊)
    have hK_ceil : 16 / c ≤ (K : ℝ) := by
      dsimp [K]; push_cast; rw [show 16 / c = 2 * (8 / c) by ring]; linarith
    have hmul : 16 ≤ c * (K : ℝ) := (div_le_iff₀ hc).mp hK_ceil |>.trans_eq (mul_comm _ _)
    dsimp [w]; rw [div_le_iff₀ (by linarith : (0 : ℝ) < K)]; nlinarith
  have hw_le : ∀ g : Fin K, w g ≤ 1 - 0 := fun g ↦ by
    dsimp [w]; rw [sub_zero, div_le_one (by linarith)]; linarith
  have hg₀ (g : Fin K) : 0 < groupMarginal P₀ Prod.fst g := by
    rw [groupMarginal_unifAuditPMF]; positivity
  have hcvar : cvarFairness 0 w P₀ Prod.fst L = 0 :=
    cvarFairness_unifAuditPMF hK_pos (by norm_num : (0 : ℝ) < 1)
  have herr_ge : ∀ {n : ℕ}, 2 * K ≤ n →
      let Q : Fin K → PMF ℕ := attrCountPMF n w hw
      let p₁ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal
      let p₂ : Fin K → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
      let P_cond : Fin K → PMF (Fin K × Bool) := fun g ↦
        condGroupPMF P₀ Prod.fst g (by rw [groupMarginal_unifAuditPMF]; positivity)
      (1 / 4 : ℝ) ^ K ≤ ∑' ω : MultiGroupSample (Fin K) (Fin K × Bool),
        if cvarThresholdDecision 0 (1 / 2) w p₁ p₂ L ω = true
        then (multiGroupSamplePMF Q P_cond ω).toReal else 0 := fun {n} hn ↦ by
    intro Q p₁ p₂ P_cond
    have hQ_pure (g : Fin K) : Q g = PMF.pure 2 := attrCountPMF_eq_pure_two hK_pos hn g
    have hp (g : Fin K) : p₁ g = 1 ∧ p₂ g = 1 := by simp [p₁, p₂, hQ_pure g]
    let ω₀ : MultiGroupSample (Fin K) (Fin K × Bool) := fun g ↦ ⟨2, fun _ ↦ (g, decide (g.1 < m))⟩
    have hcard : (Finset.univ.filter fun g : Fin K ↦ g.1 < m).card = m := by
      have himg : Finset.univ.filter (fun g : Fin K ↦ g.1 < m) =
          Finset.univ.image (Fin.castLE (by dsimp [K]; omega : m ≤ K)) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hg ↦ ⟨⟨g.1, hg⟩, Fin.ext rfl⟩, by rintro ⟨i, -, rfl⟩; exact i.2⟩
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
        Fintype.card_fin]
    have hsum_half : (∑ g : Fin K, w g * if g.1 < m then (1 : ℝ) else 0) = 1 / 2 := by
      rw [← Finset.mul_sum, Finset.sum_boole, hcard]
      dsimp [w, K]; push_cast; field_simp [(Nat.cast_ne_zero.mpr hm_pos.ne' : (m : ℝ) ≠ 0)]
    have hdec : cvarThresholdDecision 0 (1 / 2) w p₁ p₂ L ω₀ = true := by
      rw [cvarThresholdDecision_apply, decide_eq_true_eq, cvarTestEstimator_def,
        secondOrderSumEst_def, firstOrderSumEst_def]
      have he1 (g : Fin K) : firstOrderGroupEst L 2 (ω₀ g).2 = if g.1 < m then 1 else 0 := by
        rw [firstOrderGroupEst_eq_div L (by omega)]
        dsimp [ω₀, L]; by_cases hg : g.1 < m <;> simp [hg]
      have he2 (g : Fin K) : secondOrderGroupEst L 2 (ω₀ g).2 = if g.1 < m then 1 else 0 := by
        rw [secondOrderGroupEst_eq_div L (by omega)]
        dsimp [ω₀, L]; by_cases hg : g.1 < m <;> simp [hg]; norm_num
      simp_rw [fun g ↦ (hp g).1, fun g ↦ (hp g).2, div_one]
      change (1 - 0) * (1 / 2 : ℝ) ^ 2 / 2 ≤
        (∑ g : Fin K, w g * secondOrderGroupEst L 2 (ω₀ g).2) -
          (∑ g : Fin K, w g * firstOrderGroupEst L 2 (ω₀ g).2) ^ 2
      simp_rw [he1, he2, hsum_half]; norm_num
    have hprob : (multiGroupSamplePMF Q P_cond ω₀).toReal = (1 / 4 : ℝ) ^ K := by
      rw [multiGroupSamplePMF_toReal_apply]
      have hpt (g : Fin K) : (groupSamplePMF (Q g) (P_cond g) (ω₀ g)).toReal = 1 / 4 := by
        rw [groupSamplePMF_toReal_apply, hQ_pure g, PMF.pure_apply, ite_eq_left rfl,
          ENNReal.toReal_one, one_mul, iidProductPMF_toReal_apply, Fin.prod_univ_two]
        dsimp [P_cond, P₀, ω₀]; rw [condGroupPMF_unifAuditPMF_toReal _]; simp; norm_num
      simp [hpt]
    have hsum : Summable fun ω : MultiGroupSample (Fin K) (Fin K × Bool) ↦
        if cvarThresholdDecision 0 (1 / 2) w p₁ p₂ L ω = true
        then (multiGroupSamplePMF Q P_cond ω).toReal else 0 :=
      .of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
        (pmf_summable_toReal _)
    calc (1 / 4 : ℝ) ^ K = if cvarThresholdDecision 0 (1 / 2) w p₁ p₂ L ω₀ = true
            then (multiGroupSamplePMF Q P_cond ω₀).toReal else 0 := by rw [ite_eq_left hdec, hprob]
      _ ≤ _ := hsum.le_tsum ω₀ fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  refine ⟨hw_small, hw_le, hg₀, hcvar, herr_ge, ?_⟩
  rintro ⟨C, hC⟩
  let N : ℕ := max (2 * K) (⌈16 * max C 0 * (4 : ℝ) ^ K⌉₊ + 1)
  have hle := (herr_ge (n := N) (le_max_left _ _)).trans (hC N (le_max_left _ _))
  have hN_pos : (0 : ℝ) < (N : ℝ) := mod_cast (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  have h16 : (16 * max C 0 * (4 : ℝ) ^ K : ℝ) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_of_succ_le (le_max_right _ _)))
  have hC_le : C / ((1 - 0) ^ 2 * (1 / 2 : ℝ) ^ 4 * (N : ℝ)) ≤
      (16 * max C 0) / (N : ℝ) := by
    rw [show (1 - 0 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4 * (N : ℝ) = (N : ℝ) / 16 by ring, div_div_eq_mul_div,
      mul_comm C 16]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      hN_pos.le
  have hlt : 16 * max C 0 / (N : ℝ) < (1 / 4 : ℝ) ^ K := by
    rw [div_lt_iff₀ hN_pos, one_div, inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
    exact h16
  linarith

end Counterexamples

end Papers.arxiv_2312_03867
