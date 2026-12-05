module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2301_04736.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2301_04736.Convergence
import Papers.arxiv_2301_04736.Divergence

/-!
# Main Theorems for Twisted Recurrence on `[0, 1]`

Completion of the main theorems of Jiajie Zheng's paper
*"Twisted recurrence for dynamical systems with exponential decay of correlations"*
(`arXiv:2301.04736`), formalized on the canonical unit interval `I := Set.Icc (0 : ℝ) 1` under
standard Lean axioms.

## Main declarations

- **Monotone-Lipschitz extension and reduction**:
  `exists_lipschitz_monotone_extension`, `twistedRecurrenceSet_inter_eq_of_eqOn`,
  `lemma1_monotone_lipschitz`.
- **Main convergence and divergence theorems**: `measure_twistedRecurrenceSet_eq_zero`,
  `measure_twistedRecurrenceSet_eq_one`.
- **Ahlfors regular corollaries**: `measure_metricRecurrenceSet_eq_zero_of_ahlfors`,
  `measure_metricRecurrenceSet_eq_one_of_ahlfors`.
- **Counterexample without mixing**: `exists_irrational_rotation_metricRecurrenceSet_eq_one`.

## Source correspondence

- `main.tex`:
  - Section 1 (`thm1`, `thm2`, `cor1`, and Remark 2): `measure_twistedRecurrenceSet_eq_zero`,
    `measure_twistedRecurrenceSet_eq_one`, `measure_metricRecurrenceSet_eq_zero_of_ahlfors`,
    `measure_metricRecurrenceSet_eq_one_of_ahlfors`,
    `exists_irrational_rotation_metricRecurrenceSet_eq_one`.
  - Section 2 (`lemm1` and the piecewise-to-monotone-Lipschitz reduction):
    `exists_lipschitz_monotone_extension`, `twistedRecurrenceSet_inter_eq_of_eqOn`,
    `lemma1_monotone_lipschitz`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Monotone-Lipschitz Extension and Reduction -/

section ExtensionAndReduction

private lemma exists_lipschitz_monotone_extension_of_monotoneOn {u : Set I} (hu_ne : u.Nonempty)
    (hu_conn : u.OrdConnected) {C : ℝ≥0} {f : I → I} (hf_lip : LipschitzOnWith C f u)
    (hf_mono : MonotoneOn f u) :
    ∃ g : I → I, LipschitzWith C g ∧ Monotone g ∧ ∀ x ∈ u, g x = f x := by
  classical
  let gVal : I → ℝ := fun x ↦
    if ∃ y ∈ u, y ≤ x then sSup ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x})
    else sInf ((Subtype.val ∘ f) '' u)
  have hgVal_pos : ∀ {x : I}, (∃ y ∈ u, y ≤ x) →
      gVal x = sSup ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x}) := fun h ↦ by
    dsimp only [gVal]
    split_ifs
    rfl
  have hgVal_neg : ∀ {x : I}, ¬ (∃ y ∈ u, y ≤ x) →
      gVal x = sInf ((Subtype.val ∘ f) '' u) := fun h ↦ by
    dsimp only [gVal]
    split_ifs
    rfl
  have hmem_Icc : ∀ x : I, gVal x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : ∃ y ∈ u, y ≤ x
    · rw [hgVal_pos hx]
      obtain ⟨y₀, hy₀u, hy₀le⟩ := hx
      let S : Set ℝ := (Subtype.val ∘ f) '' {y ∈ u | y ≤ x}
      have hS_ne : S.Nonempty := ⟨(f y₀ : ℝ), y₀, ⟨hy₀u, hy₀le⟩, rfl⟩
      have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (f y).2.2⟩
      refine ⟨?_, csSup_le hS_ne ?_⟩
      · exact le_csSup_of_le hS_bdd ⟨y₀, ⟨hy₀u, hy₀le⟩, rfl⟩ (f y₀).2.1
      · rintro _ ⟨y, _, rfl⟩
        exact (f y).2.2
    · rw [hgVal_neg hx]
      let S : Set ℝ := (Subtype.val ∘ f) '' u
      obtain ⟨y₀, hy₀u⟩ := hu_ne
      have hS_ne : S.Nonempty := ⟨(f y₀ : ℝ), y₀, hy₀u, rfl⟩
      have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (f y).2.1⟩
      refine ⟨le_csInf hS_ne ?_, ?_⟩
      · rintro _ ⟨y, _, rfl⟩
        exact (f y).2.1
      · exact csInf_le_of_le hS_bdd ⟨y₀, hy₀u, rfl⟩ (f y₀).2.2
  let g : I → I := fun x ↦ ⟨gVal x, hmem_Icc x⟩
  have hg_eq : ∀ x ∈ u, g x = f x := by
    intro x hx
    apply Subtype.ext
    change gVal x = (f x : ℝ)
    rw [hgVal_pos ⟨x, hx, le_rfl⟩]
    let S : Set ℝ := (Subtype.val ∘ f) '' {y ∈ u | y ≤ x}
    have hS_ne : S.Nonempty := ⟨(f x : ℝ), x, ⟨hx, le_rfl⟩, rfl⟩
    have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (f y).2.2⟩
    refine le_antisymm (csSup_le hS_ne ?_) (le_csSup hS_bdd ⟨x, ⟨hx, le_rfl⟩, rfl⟩)
    rintro _ ⟨y, ⟨hyu, hyle⟩, rfl⟩
    exact hf_mono hyu hx hyle
  have hg_mono : Monotone g := by
    intro x₁ x₂ hx₁₂
    rw [← Subtype.coe_le_coe]
    change gVal x₁ ≤ gVal x₂
    by_cases h₁ : ∃ y ∈ u, y ≤ x₁
    · obtain ⟨y₁, hy₁u, hy₁le⟩ := h₁
      have h₂ : ∃ y ∈ u, y ≤ x₂ := ⟨y₁, hy₁u, hy₁le.trans hx₁₂⟩
      rw [hgVal_pos ⟨y₁, hy₁u, hy₁le⟩, hgVal_pos h₂]
      refine csSup_le_csSup ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (f y).2.2⟩
        ⟨(f y₁ : ℝ), y₁, ⟨hy₁u, hy₁le⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨hyu, hyle⟩, rfl⟩
      exact ⟨y, ⟨hyu, hyle.trans hx₁₂⟩, rfl⟩
    · by_cases h₂ : ∃ y ∈ u, y ≤ x₂
      · obtain ⟨y₂, hy₂u, hy₂le⟩ := h₂
        rw [hgVal_neg h₁, hgVal_pos ⟨y₂, hy₂u, hy₂le⟩]
        have hS₁_bdd : BddBelow ((Subtype.val ∘ f) '' u) :=
          ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (f y).2.1⟩
        have hS₂_bdd : BddAbove ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x₂}) :=
          ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (f y).2.2⟩
        exact (csInf_le hS₁_bdd ⟨y₂, hy₂u, rfl⟩).trans
          (le_csSup hS₂_bdd ⟨y₂, ⟨hy₂u, hy₂le⟩, rfl⟩)
      · rw [hgVal_neg h₁, hgVal_neg h₂]
  have hg_lip : LipschitzWith C g := by
    rw [lipschitzWith_iff_dist_le_mul]
    suffices hle : ∀ x₁ x₂ : I, x₁ ≤ x₂ → gVal x₂ - gVal x₁ ≤ (C : ℝ) * ((x₂ : ℝ) - x₁) by
      intro x₁ x₂
      rcases le_total x₁ x₂ with h12 | h21
      · have hg12 : gVal x₁ ≤ gVal x₂ := hg_mono h12
        have hcoe12 : (x₁ : ℝ) ≤ x₂ := Subtype.coe_le_coe.mpr h12
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm (gVal x₁),
          abs_of_nonneg (sub_nonneg.mpr hg12), Subtype.dist_eq, Real.dist_eq,
          abs_sub_comm (x₁ : ℝ), abs_of_nonneg (sub_nonneg.mpr hcoe12)]
        exact hle x₁ x₂ h12
      · have hg21 : gVal x₂ ≤ gVal x₁ := hg_mono h21
        have hcoe21 : (x₂ : ℝ) ≤ x₁ := Subtype.coe_le_coe.mpr h21
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hg21),
          Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcoe21)]
        exact hle x₂ x₁ h21
    intro x₁ x₂ hx₁₂
    have hcoe12 : (x₁ : ℝ) ≤ x₂ := Subtype.coe_le_coe.mpr hx₁₂
    by_cases h₁ : ∃ y ∈ u, y ≤ x₁
    · obtain ⟨y₁, hy₁u, hy₁le⟩ := h₁
      have h₂ : ∃ y ∈ u, y ≤ x₂ := ⟨y₁, hy₁u, hy₁le.trans hx₁₂⟩
      have hS₂_ne : ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x₂}).Nonempty :=
        ⟨(f y₁ : ℝ), y₁, ⟨hy₁u, hy₁le.trans hx₁₂⟩, rfl⟩
      have hsub : sSup ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x₂}) ≤
          gVal x₁ + (C : ℝ) * ((x₂ : ℝ) - x₁) := by
        refine csSup_le hS₂_ne ?_
        rintro _ ⟨y₂, ⟨hy₂u, hy₂le⟩, rfl⟩
        dsimp only [Function.comp_def]
        by_cases hy₂₁ : y₂ ≤ x₁
        · have hS₁_bdd : BddAbove ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x₁}) :=
            ⟨1, by rintro _ ⟨y, _, rfl⟩; exact (f y).2.2⟩
          have hle1 : (f y₂ : ℝ) ≤ gVal x₁ := by
            rw [hgVal_pos ⟨y₁, hy₁u, hy₁le⟩]
            exact le_csSup hS₁_bdd ⟨y₂, ⟨hy₂u, hy₂₁⟩, rfl⟩
          have hnn : 0 ≤ (C : ℝ) * ((x₂ : ℝ) - x₁) :=
            mul_nonneg C.coe_nonneg (sub_nonneg.mpr hcoe12)
          linarith
        · have hx₁_lt : x₁ < y₂ := lt_of_not_ge hy₂₁
          have hx₁_u : x₁ ∈ u := hu_conn.out hy₁u hy₂u ⟨hy₁le, hx₁_lt.le⟩
          have hg_x₁ : gVal x₁ = (f x₁ : ℝ) := congrArg Subtype.val (hg_eq x₁ hx₁_u)
          have hdist := hf_lip.dist_le_mul y₂ hy₂u x₁ hx₁_u
          rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
          have hfy_le : (f y₂ : ℝ) - (f x₁ : ℝ) ≤ |(f y₂ : ℝ) - (f x₁ : ℝ)| := le_abs_self _
          have hxy_eq : |(y₂ : ℝ) - (x₁ : ℝ)| = (y₂ : ℝ) - (x₁ : ℝ) :=
            abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hx₁_lt.le))
          rw [hxy_eq] at hdist
          have hyx_le : (y₂ : ℝ) - (x₁ : ℝ) ≤ (x₂ : ℝ) - (x₁ : ℝ) := by
            linarith [Subtype.coe_le_coe.mpr hy₂le]
          have hmul_le : (C : ℝ) * ((y₂ : ℝ) - (x₁ : ℝ)) ≤ (C : ℝ) * ((x₂ : ℝ) - (x₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hyx_le C.coe_nonneg
          linarith
      rw [hgVal_pos h₂]
      linarith
    · by_cases h₂ : ∃ y ∈ u, y ≤ x₂
      · obtain ⟨y₂, hy₂u, hy₂le⟩ := h₂
        have hS₂_ne : ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x₂}).Nonempty :=
          ⟨(f y₂ : ℝ), y₂, ⟨hy₂u, hy₂le⟩, rfl⟩
        have hS_ne : ((Subtype.val ∘ f) '' u).Nonempty := by
          obtain ⟨y₀, hy₀u⟩ := hu_ne
          exact ⟨(f y₀ : ℝ), y₀, hy₀u, rfl⟩
        have hsub : sSup ((Subtype.val ∘ f) '' {y ∈ u | y ≤ x₂}) ≤
            sInf ((Subtype.val ∘ f) '' u) + (C : ℝ) * ((x₂ : ℝ) - x₁) := by
          refine csSup_le hS₂_ne ?_
          rintro _ ⟨y, ⟨hyu, hyle⟩, rfl⟩
          have hle_inf : (f y : ℝ) - (C : ℝ) * ((x₂ : ℝ) - x₁) ≤
              sInf ((Subtype.val ∘ f) '' u) := by
            refine le_csInf hS_ne ?_
            rintro _ ⟨y₁, hy₁u, rfl⟩
            dsimp only [Function.comp_def]
            have hx₁_lt : x₁ < y₁ := by
              by_contra! hle1
              exact h₁ ⟨y₁, hy₁u, hle1⟩
            rcases le_or_gt y y₁ with hyy₁ | hy₁y
            · have hfy : (f y : ℝ) ≤ (f y₁ : ℝ) := Subtype.coe_le_coe.mpr (hf_mono hyu hy₁u hyy₁)
              have hnn : 0 ≤ (C : ℝ) * ((x₂ : ℝ) - x₁) :=
                mul_nonneg C.coe_nonneg (sub_nonneg.mpr hcoe12)
              linarith
            · have hdist := hf_lip.dist_le_mul y hyu y₁ hy₁u
              rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
              have hfy_le : (f y : ℝ) - (f y₁ : ℝ) ≤ |(f y : ℝ) - (f y₁ : ℝ)| := le_abs_self _
              have hxy_eq : |(y : ℝ) - (y₁ : ℝ)| = (y : ℝ) - (y₁ : ℝ) :=
                abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hy₁y.le))
              rw [hxy_eq] at hdist
              have hyx_le : (y : ℝ) - (y₁ : ℝ) ≤ (x₂ : ℝ) - (x₁ : ℝ) := by
                linarith [Subtype.coe_le_coe.mpr hyle, Subtype.coe_lt_coe.mpr hx₁_lt]
              have hmul_le : (C : ℝ) * ((y : ℝ) - (y₁ : ℝ)) ≤ (C : ℝ) * ((x₂ : ℝ) - (x₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left hyx_le C.coe_nonneg
              linarith
          exact sub_le_iff_le_add.mp hle_inf
        rw [hgVal_neg h₁, hgVal_pos ⟨y₂, hy₂u, hy₂le⟩]
        exact sub_le_iff_le_add'.mpr hsub
      · rw [hgVal_neg h₁, hgVal_neg h₂, sub_self]
        exact mul_nonneg C.coe_nonneg (sub_nonneg.mpr hcoe12)
  exact ⟨g, hg_lip, hg_mono, hg_eq⟩

private lemma lipschitzWith_unitInterval_symm : LipschitzWith 1 (unitInterval.symm) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, Real.dist_eq, Real.dist_eq]
  have heq : (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - y) := by ring
  rw [heq, abs_neg]

/-- Any function `f : I → I` that is `C`-Lipschitz and monotone (or antitone) on a nonempty
order-connected subset `u ⊆ I` extends to a global `C`-Lipschitz monotone (or antitone) map
`g : I → I`. -/
theorem exists_lipschitz_monotone_extension {u : Set I} (hu_ne : u.Nonempty)
    (hu_conn : u.OrdConnected) {C : ℝ≥0} {f : I → I} (hf_lip : LipschitzOnWith C f u)
    (hf_mono : MonotoneOn f u ∨ AntitoneOn f u) :
    ∃ g : I → I, LipschitzWith C g ∧ (Monotone g ∨ Antitone g) ∧ ∀ x ∈ u, g x = f x := by
  rcases hf_mono with hmono | hanti
  · obtain ⟨g, hg_lip, hg_mono, hg_eq⟩ :=
      exists_lipschitz_monotone_extension_of_monotoneOn hu_ne hu_conn hf_lip hmono
    exact ⟨g, hg_lip, Or.inl hg_mono, hg_eq⟩
  · let f' : I → I := unitInterval.symm ∘ f
    have hf'_lip : LipschitzOnWith C f' u := by
      simpa [f', one_mul] using lipschitzWith_unitInterval_symm.lipschitzOnWith.comp hf_lip
        (Set.mapsTo_univ f u)
    have hf'_mono : MonotoneOn f' u := by
      intro x hx y hy hxy
      exact unitInterval.symm_le_symm.mpr (hanti hx hy hxy)
    obtain ⟨g', hg'_lip, hg'_mono, hg'_eq⟩ :=
      exists_lipschitz_monotone_extension_of_monotoneOn hu_ne hu_conn hf'_lip hf'_mono
    let g : I → I := unitInterval.symm ∘ g'
    have hg_lip : LipschitzWith C g := by
      simpa [g, one_mul] using lipschitzWith_unitInterval_symm.comp hg'_lip
    have hg_anti : Antitone g := by
      intro x y hxy
      exact unitInterval.symm_le_symm.mpr (hg'_mono hxy)
    have hg_eq : ∀ x ∈ u, g x = f x := by
      intro x hx
      change unitInterval.symm (g' x) = f x
      rw [hg'_eq x hx]
      exact unitInterval.symm_symm (f x)
    exact ⟨g, hg_lip, Or.inr hg_anti, hg_eq⟩

/-- The twisted recurrence set agrees on any subset where the twisting maps coincide pointwise. -/
theorem twistedRecurrenceSet_inter_eq_of_eqOn {T : I → I} {μ : Measure I} {M : ℕ → ℝ}
    {f g : I → I} {u : Set I} (hfg : Set.EqOn f g u) :
    twistedRecurrenceSet T μ M f ∩ u = twistedRecurrenceSet T μ M g ∩ u := by
  ext x
  simp only [Set.mem_inter_iff, mem_twistedRecurrenceSet_iff]
  constructor <;> rintro ⟨hx_rec, hxu⟩ <;> refine ⟨?_, hxu⟩
  · simpa [hfg hxu] using hx_rec
  · simpa [hfg hxu] using hx_rec

/-- Monotone Lipschitz reduction: both the convergence zero-measure theorem and the divergence
full-measure theorem hold when `f : I → I` is Lipschitz and either monotone or antitone. -/
theorem lemma1_monotone_lipschitz {μ : Measure I} [IsProbabilityMeasure μ] {T : I → I}
    (hT : MeasurePreserving T μ μ) {M : ℕ → ℝ} (hM : ∀ n, M n ∈ Set.Ioo 0 1)
    {L : ℝ≥0} {f : I → I} (hf_lip : LipschitzWith L f) (hf_mono : Monotone f ∨ Antitone f) :
    (∀ {p : ℕ → ℝ}, HasL1BVCorrelationDecay μ T p → Summable p → HasBallRadiusProperty μ →
      Summable M → μ (twistedRecurrenceSet T μ M f) = 0) ∧
    (∀ {C γ : ℝ}, 0 < C → γ ∈ Set.Ioo 0 1 → HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n) →
      ∀ {s : ℝ}, IsUpperAhlforsRegular μ s →
        (∀ q > 0, Filter.limsup (fun N : ℕ ↦
          ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal)) Filter.atTop = ⊤) →
        μ (twistedRecurrenceSet T μ M f) = 1) :=
  ⟨fun hp hp_sum hμ hM_sum ↦
    measure_twistedRecurrenceSet_eq_zero_of_lipschitz_monotone hT hp hp_sum hμ hM hf_lip hf_mono
      hM_sum,
   fun {_ _} hC hγ hp {_} hμ_reg hdiv ↦
    measure_twistedRecurrenceSet_eq_one_of_lipschitz_monotone hT hC hγ hp hμ_reg hM hf_lip hf_mono
      hdiv⟩

end ExtensionAndReduction

/-! ### Main Convergence and Divergence Theorems for Piecewise Regular Twists -/

section PiecewiseTheorems

private lemma exists_countable_refined_extensions {f : I → I} (hf_lip : IsPiecewiseLipschitz f)
    (hf_mono : IsPiecewiseMonotone f) :
    ∃ S : Set (Set I), S.Countable ∧ ⋃₀ S = Set.univ ∧
      ∀ u ∈ S, ∃ C : ℝ≥0, ∃ g : I → I,
        LipschitzWith C g ∧ (Monotone g ∨ Antitone g) ∧ Set.EqOn f g u := by
  obtain ⟨S₁, hS₁_count, -, hS₁_union, hS₁_prop⟩ := hf_lip
  obtain ⟨S₂, hS₂_count, -, hS₂_union, hS₂_prop⟩ := hf_mono
  let S₀ : Set (Set I) := (fun p : Set I × Set I ↦ p.1 ∩ p.2) '' (S₁ ×ˢ S₂)
  let S : Set (Set I) := {u ∈ S₀ | u.Nonempty}
  have hS₀_count : S₀.Countable := (hS₁_count.prod hS₂_count).image _
  have hS_count : S.Countable := hS₀_count.mono fun _ h ↦ h.1
  have hS_union : ⋃₀ S = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx₁ : x ∈ ⋃₀ S₁ := by rw [hS₁_union]; trivial
    have hx₂ : x ∈ ⋃₀ S₂ := by rw [hS₂_union]; trivial
    obtain ⟨s₁, hs₁, hxs₁⟩ := hx₁
    obtain ⟨s₂, hs₂, hxs₂⟩ := hx₂
    refine Set.mem_sUnion.mpr ⟨s₁ ∩ s₂, ⟨⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩, ⟨x, hxs₁, hxs₂⟩⟩,
      ⟨hxs₁, hxs₂⟩⟩
  refine ⟨S, hS_count, hS_union, fun u hu ↦ ?_⟩
  rcases hu with ⟨⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩, hu_ne⟩
  obtain ⟨hs₁_conn, C, hC_lip⟩ := hS₁_prop s₁ hs₁
  obtain ⟨hs₂_conn, hs₂_mono⟩ := hS₂_prop s₂ hs₂
  have hu_conn : (s₁ ∩ s₂).OrdConnected := hs₁_conn.inter hs₂_conn
  have hu_lip : LipschitzOnWith C f (s₁ ∩ s₂) := hC_lip.mono Set.inter_subset_left
  have hu_mono : MonotoneOn f (s₁ ∩ s₂) ∨ AntitoneOn f (s₁ ∩ s₂) := by
    rcases hs₂_mono with hm | ha
    · exact Or.inl (hm.mono Set.inter_subset_right)
    · exact Or.inr (ha.mono Set.inter_subset_right)
  obtain ⟨g, hg_lip, hg_mono, hg_eq⟩ :=
    exists_lipschitz_monotone_extension hu_ne hu_conn hu_lip hu_mono
  exact ⟨C, g, hg_lip, hg_mono, fun x hx ↦ (hg_eq x hx).symm⟩

/-- Convergence theorem for piecewise Lipschitz and piecewise monotone twists: if `p` and `M` are
summable, then the twisted recurrence set has `μ`-measure `0`. -/
theorem measure_twistedRecurrenceSet_eq_zero {μ : Measure I} [IsProbabilityMeasure μ] {T : I → I}
    (hT : MeasurePreserving T μ μ) {p : ℕ → ℝ} (hp : HasL1BVCorrelationDecay μ T p)
    (hp_sum : Summable p) (hμ : HasBallRadiusProperty μ) {M : ℕ → ℝ}
    (hM : ∀ n, M n ∈ Set.Ioo 0 1) {f : I → I} (hf_lip : IsPiecewiseLipschitz f)
    (hf_mono : IsPiecewiseMonotone f) (hM_sum : Summable M) :
    μ (twistedRecurrenceSet T μ M f) = 0 := by
  obtain ⟨S, hS_count, hS_union, hS_ext⟩ := exists_countable_refined_extensions hf_lip hf_mono
  have hcover : twistedRecurrenceSet T μ M f = ⋃ u ∈ S, twistedRecurrenceSet T μ M f ∩ u := by
    rw [← Set.inter_iUnion₂, ← Set.sUnion_eq_biUnion, hS_union, Set.inter_univ]
  rw [hcover, measure_biUnion_null_iff hS_count]
  intro u hu
  obtain ⟨C, g, hg_lip, hg_mono, hfg⟩ := hS_ext u hu
  have hsub : twistedRecurrenceSet T μ M f ∩ u ⊆ twistedRecurrenceSet T μ M g := by
    rw [twistedRecurrenceSet_inter_eq_of_eqOn hfg]
    exact Set.inter_subset_left
  have hzero : μ (twistedRecurrenceSet T μ M g) = 0 :=
    measure_twistedRecurrenceSet_eq_zero_of_lipschitz_monotone hT hp hp_sum hμ hM hg_lip hg_mono
      hM_sum
  exact measure_mono_null hsub hzero

/-- Divergence theorem for piecewise Lipschitz and piecewise monotone twists: under exponential
`L¹`-against-`BV` correlation decay, upper Ahlfors regularity, and the logarithmic-tail divergence
condition, the twisted recurrence set has `μ`-measure `1`. -/
theorem measure_twistedRecurrenceSet_eq_one {μ : Measure I} [IsProbabilityMeasure μ] {T : I → I}
    (hT : MeasurePreserving T μ μ) {C γ : ℝ} (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    (hp : HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n)) {s : ℝ}
    (hμ_reg : IsUpperAhlforsRegular μ s) {M : ℕ → ℝ} (hM : ∀ n, M n ∈ Set.Ioo 0 1)
    {f : I → I} (hf_lip : IsPiecewiseLipschitz f) (hf_mono : IsPiecewiseMonotone f)
    (hdiv : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal)) Filter.atTop = ⊤) :
    μ (twistedRecurrenceSet T μ M f) = 1 := by
  have hns : NullSingletonClass μ := hμ_reg.nullSingletonClass
  have hμ_ball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  have hmeas_f : MeasurableSet (twistedRecurrenceSet T μ M f) :=
    measurableSet_twistedRecurrenceSet hT.measurable hf_lip hμ_ball hM
  apply (prob_compl_eq_zero_iff (μ := μ) hmeas_f).mp
  obtain ⟨S, hS_count, hS_union, hS_ext⟩ := exists_countable_refined_extensions hf_lip hf_mono
  have hcover : (twistedRecurrenceSet T μ M f)ᶜ =
      ⋃ u ∈ S, (twistedRecurrenceSet T μ M f)ᶜ ∩ u := by
    rw [← Set.inter_iUnion₂, ← Set.sUnion_eq_biUnion, hS_union, Set.inter_univ]
  rw [hcover, measure_biUnion_null_iff hS_count]
  intro u hu
  obtain ⟨L, g, hg_lip, hg_mono, hfg⟩ := hS_ext u hu
  have hg_pwl : IsPiecewiseLipschitz g :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
      Set.sUnion_singleton _, fun _ ht ↦ by
        rw [Set.mem_singleton_iff.mp ht]
        exact ⟨Set.ordConnected_univ, L, hg_lip.lipschitzOnWith⟩⟩
  have hmeas_g : MeasurableSet (twistedRecurrenceSet T μ M g) :=
    measurableSet_twistedRecurrenceSet hT.measurable hg_pwl hμ_ball hM
  have hone_g : μ (twistedRecurrenceSet T μ M g) = 1 :=
    measure_twistedRecurrenceSet_eq_one_of_lipschitz_monotone hT hC hγ hp hμ_reg hM hg_lip
      hg_mono hdiv
  have hcompl_g : μ (twistedRecurrenceSet T μ M g)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (μ := μ) hmeas_g).mpr hone_g
  have hsub : (twistedRecurrenceSet T μ M f)ᶜ ∩ u ⊆ (twistedRecurrenceSet T μ M g)ᶜ := by
    intro x ⟨hxf, hxu⟩ hxg
    have hx_inter : x ∈ twistedRecurrenceSet T μ M g ∩ u := ⟨hxg, hxu⟩
    rw [← twistedRecurrenceSet_inter_eq_of_eqOn hfg] at hx_inter
    exact hxf hx_inter.1
  exact measure_mono_null hsub hcompl_g

end PiecewiseTheorems

/-! ### Ahlfors Regular Corollaries -/

section AhlforsCorollaries

private lemma measurableSet_metricRecurrenceSet {T : I → I} {ψ : ℕ → ℝ} {f : I → I}
    (hT : Measurable T) (hf : Measurable f) :
    MeasurableSet (metricRecurrenceSet T ψ f) := by
  have hlim : metricRecurrenceSet T ψ f =
      Filter.limsup (fun n : ℕ ↦ {x : I | dist (T^[n] x) (f x) < ψ n}) Filter.atTop := by
    ext x
    rw [mem_metricRecurrenceSet_iff, Filter.mem_limsup_iff_frequently_mem]
    rfl
  rw [hlim, Filter.limsup_eq_iInf_iSup_of_nat]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ ?_
  have hdist : Measurable (fun x : I ↦ dist (T^[m] x) (f x)) :=
    continuous_dist.measurable.comp ((hT.iterate m).prodMk hf)
  exact measurableSet_lt hdist measurable_const

/-- Convergence dichotomy for Ahlfors `δ`-regular measures: if `∑ ψ(n)^δ < ∞`, then the metric
twisted recurrence set `metricRecurrenceSet T ψ f` has `μ`-measure `0`. -/
theorem measure_metricRecurrenceSet_eq_zero_of_ahlfors {μ : Measure I} [IsProbabilityMeasure μ]
    {T : I → I} (hT : MeasurePreserving T μ μ) {C γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 1) (hp : HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n)) {δ : ℝ}
    (hμ_reg : IsAhlforsRegular μ δ) {f : I → I} (hf_lip : IsPiecewiseLipschitz f)
    (hf_mono : IsPiecewiseMonotone f) {ψ : ℕ → ℝ} (hψ_pos : ∀ n, 0 < ψ n)
    (hψ_sum : Summable (fun n ↦ ψ n ^ δ)) :
    μ (metricRecurrenceSet T ψ f) = 0 := by
  have hμ_upper : IsUpperAhlforsRegular μ δ := hμ_reg.isUpperAhlforsRegular
  have hns : NullSingletonClass μ := hμ_upper.nullSingletonClass
  have hμ_ball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  obtain ⟨hδ, c, hc, hball⟩ := hμ_reg
  have hp_sum : Summable (fun n : ℕ ↦ C * γ ^ n) :=
    (summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left C
  have htend_pow : Tendsto (fun n : ℕ ↦ ψ n ^ δ) atTop (𝓝 0) := hψ_sum.tendsto_atTop_zero
  have htend_ψ : Tendsto ψ atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / δ)) 0 :=
      (Real.continuous_rpow_const (one_div_pos.mpr hδ).le).continuousAt
    have ht : Tendsto (fun n : ℕ ↦ (ψ n ^ δ) ^ (1 / δ)) atTop (𝓝 ((0 : ℝ) ^ (1 / δ))) :=
      hcont.tendsto.comp htend_pow
    rw [Real.zero_rpow (one_div_pos.mpr hδ).ne'] at ht
    refine ht.congr fun n ↦ ?_
    rw [← Real.rpow_mul (hψ_pos n).le, mul_one_div_cancel hδ.ne', Real.rpow_one]
  have htend_M : Tendsto (fun n : ℕ ↦ c * (2 : ℝ) ^ δ * ψ n ^ δ + (1 / 2 : ℝ) ^ (n + 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ c * (2 : ℝ) ^ δ * ψ n ^ δ) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul htend_pow
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 2)
    simpa [add_zero] using h1.add h2
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (htend_ψ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend_M.eventually (gt_mem_nhds zero_lt_one))
  let N₀ : ℕ := max N₁ N₂
  let M : ℕ → ℝ := fun n ↦
    if n < N₀ then 1 / 2 else c * (2 : ℝ) ^ δ * ψ n ^ δ + (1 / 2 : ℝ) ^ (n + 2)
  have hM_tail : ∀ n, N₀ ≤ n →
      M n = c * (2 : ℝ) ^ δ * ψ n ^ δ + (1 / 2 : ℝ) ^ (n + 2) := fun n hn ↦ by
    dsimp only [M]
    split_ifs with hlt
    · exact absurd hn (not_le.mpr hlt)
    · rfl
  have hM : ∀ n, M n ∈ Set.Ioo 0 1 := by
    intro n
    dsimp only [M]
    split_ifs with hn
    · exact ⟨by norm_num, by norm_num⟩
    · have hge : N₂ ≤ n := (le_max_right N₁ N₂).trans (not_lt.mp hn)
      have hpos_ψ : 0 < ψ n ^ δ := Real.rpow_pos_of_pos (hψ_pos n) δ
      have hpos_c : 0 < c * (2 : ℝ) ^ δ * ψ n ^ δ := by positivity
      have hpos_two : 0 < (1 / 2 : ℝ) ^ (n + 2) := by positivity
      exact ⟨add_pos hpos_c hpos_two, hN₂ n hge⟩
  have hM_sum : Summable M := by
    have htail_sum : Summable (fun n : ℕ ↦ c * (2 : ℝ) ^ δ * ψ n ^ δ + (1 / 2 : ℝ) ^ (n + 2)) :=
      (hψ_sum.mul_left _).add
        ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).comp_injective (add_left_injective 2))
    rw [← summable_nat_add_iff N₀] at htail_sum ⊢
    refine htail_sum.congr fun n ↦ ?_
    exact (hM_tail (n + N₀) (Nat.le_add_left N₀ n)).symm
  have hball_lt : ∀ n ≥ N₀, ∀ x : I, μ (Metric.ball (f x) (ψ n)) < ENNReal.ofReal (M n) := by
    intro n hn x
    have hψ_half : ψ n ≤ 1 / 2 := (hN₁ n ((le_max_left N₁ N₂).trans hn)).le
    have hMn_eq : M n = c * (2 : ℝ) ^ δ * ψ n ^ δ + (1 / 2 : ℝ) ^ (n + 2) := hM_tail n hn
    by_cases hne : (Metric.ball (f x) (ψ n) ∩ μ.support).Nonempty
    · obtain ⟨y, hy_ball, hy_supp⟩ := hne
      have hsub : Metric.ball (f x) (ψ n) ⊆ Metric.ball y (2 * ψ n) := by
        intro z hz
        rw [Metric.mem_ball] at hz hy_ball ⊢
        calc
          dist z y ≤ dist z (f x) + dist (f x) y := dist_triangle _ _ _
          _ = dist z (f x) + dist y (f x) := by rw [dist_comm (f x) y]
          _ < ψ n + ψ n := add_lt_add hz hy_ball
          _ = 2 * ψ n := by ring
      have hr : 2 * ψ n ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hψ_pos n], by linarith⟩
      have hupper := (measure_mono hsub).trans (hball y hy_supp (2 * ψ n) hr).2
      have hpow_eq : c * (2 * ψ n) ^ δ = c * (2 : ℝ) ^ δ * ψ n ^ δ := by
        rw [Real.mul_rpow (by norm_num) (hψ_pos n).le]
        ring
      have hlt_real : c * (2 * ψ n) ^ δ < M n := by
        rw [hpow_eq, hMn_eq]
        have hpos_two : 0 < (1 / 2 : ℝ) ^ (n + 2) := by positivity
        linarith
      exact hupper.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hM n).1).mpr hlt_real)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hsub : Metric.ball (f x) (ψ n) ⊆ μ.supportᶜ := fun z hz hzs ↦ by
        have hmem : z ∈ Metric.ball (f x) (ψ n) ∩ μ.support := ⟨hz, hzs⟩
        rw [hne] at hmem
        exact hmem
      have hzero : μ (Metric.ball (f x) (ψ n)) = 0 :=
        measure_mono_null hsub Measure.support_mem_ae
      rw [hzero]
      exact ENNReal.ofReal_pos.mpr (hM n).1
  have hrad_gt : ∀ n ≥ N₀, ∀ x : I, ψ n < targetRadius μ (M n) (f x) := by
    intro n hn x
    by_contra! hle
    have hsub : Metric.ball (f x) (targetRadius μ (M n) (f x)) ⊆ Metric.ball (f x) (ψ n) :=
      Metric.ball_subset_ball hle
    have heq := measure_ball_targetRadius hμ_ball (hM n) (f x)
    have hcontr : ENNReal.ofReal (M n) ≤ μ (Metric.ball (f x) (ψ n)) :=
      heq.symm.le.trans (measure_mono hsub)
    exact (hball_lt n hn x).not_ge hcontr
  have hset_sub : metricRecurrenceSet T ψ f ⊆ twistedRecurrenceSet T μ M f := by
    intro x hx
    rw [mem_metricRecurrenceSet_iff] at hx
    rw [mem_twistedRecurrenceSet_iff]
    refine (hx.and_eventually (eventually_ge_atTop N₀)).mono fun n ⟨hd, hn⟩ ↦ ?_
    rw [Metric.mem_ball]
    exact hd.trans (hrad_gt n hn x)
  have hnull : μ (twistedRecurrenceSet T μ M f) = 0 :=
    measure_twistedRecurrenceSet_eq_zero hT hp hp_sum hμ_ball hM hf_lip hf_mono hM_sum
  exact measure_mono_null hset_sub hnull

private lemma limsup_ereal_eq_top_of_eventually_mul_le {A B : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hle : ∀ᶠ N in atTop, k * A N ≤ B N)
    (hA : Filter.limsup (fun N : ℕ ↦ (A N : EReal)) atTop = ⊤) :
    Filter.limsup (fun N : ℕ ↦ (B N : EReal)) atTop = ⊤ := by
  by_contra hne
  have hlt : Filter.limsup (fun N : ℕ ↦ (B N : EReal)) atTop < ⊤ := lt_top_iff_ne_top.mpr hne
  rw [Filter.limsup_eq, sInf_lt_iff] at hlt
  obtain ⟨a, ha_ev, ha_lt⟩ := hlt
  change ∀ᶠ N in atTop, (B N : EReal) ≤ a at ha_ev
  have hex_b : ∃ b : ℝ, ∀ᶠ N in atTop, B N ≤ b := by
    induction a using EReal.rec with
    | bot =>
      refine ⟨0, ha_ev.mono fun N hN ↦ ?_⟩
      exact absurd hN (EReal.bot_lt_coe (B N)).not_ge
    | coe r =>
      exact ⟨r, ha_ev.mono fun N hN ↦ EReal.coe_le_coe_iff.mp hN⟩
    | top =>
      exact absurd ha_lt (lt_irrefl ⊤)
  obtain ⟨b, hb⟩ := hex_b
  have hA_ev : ∀ᶠ N in atTop, (A N : EReal) ≤ ((b / k : ℝ) : EReal) := by
    refine (hle.and hb).mono fun N ⟨hkA, hBb⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    exact (le_div_iff₀' hk).mpr (hkA.trans hBb)
  have hbd : IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ ↦ (A N : EReal)) :=
    isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩
  have hle_top := limsup_le_of_le hbd.isCobounded_le hA_ev
  rw [hA] at hle_top
  exact (EReal.coe_lt_top (b / k)).not_ge hle_top

/-- Divergence dichotomy for Ahlfors `δ`-regular measures (repaired with the almost-everywhere
support assumption `f x ∈ μ.support` and `ψ(n)^δ` in the logarithmic-tail divergence condition):
under exponential `L¹`-against-`BV` correlation decay, `metricRecurrenceSet T ψ f` has
`μ`-measure `1`. -/
theorem measure_metricRecurrenceSet_eq_one_of_ahlfors {μ : Measure I} [IsProbabilityMeasure μ]
    {T : I → I} (hT : MeasurePreserving T μ μ) {C γ : ℝ} (hC : 0 < C)
    (hγ : γ ∈ Set.Ioo 0 1) (hp : HasL1BVCorrelationDecay μ T (fun n ↦ C * γ ^ n)) {δ : ℝ}
    (hμ_reg : IsAhlforsRegular μ δ) {f : I → I} (hf_lip : IsPiecewiseLipschitz f)
    (hf_mono : IsPiecewiseMonotone f) (hf_supp : ∀ᵐ x ∂μ, f x ∈ μ.support) {ψ : ℕ → ℝ}
    (hψ_pos : ∀ n, 0 < ψ n)
    (hψ_div : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, ψ n ^ δ : ℝ) : EReal)) Filter.atTop = ⊤) :
    μ (metricRecurrenceSet T ψ f) = 1 := by
  have hμ_upper : IsUpperAhlforsRegular μ δ := hμ_reg.isUpperAhlforsRegular
  have hns : NullSingletonClass μ := hμ_upper.nullSingletonClass
  have hμ_ball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  obtain ⟨hδ, c, hc, hball⟩ := hμ_reg
  have hmeas_rec : MeasurableSet (metricRecurrenceSet T ψ f) :=
    measurableSet_metricRecurrenceSet hT.measurable hf_lip.measurable
  by_cases hfreq : ∃ᶠ n in atTop, 1 ≤ ψ n
  · let E : Set I := ⋃ n : ℕ, T^[n] ⁻¹' ({(0 : I), 1} : Set I)
    have h01_null : μ ({(0 : I), 1} : Set I) = 0 := (Set.toFinite _).measure_zero μ
    have hE_null : μ E = 0 := by
      refine measure_iUnion_null fun n ↦ ?_
      have hpre : μ (T^[n] ⁻¹' ({(0 : I), 1} : Set I)) = μ ({(0 : I), 1} : Set I) :=
        (hT.iterate n).measure_preimage
          ((Set.toFinite ({(0 : I), 1} : Set I)).measurableSet.nullMeasurableSet)
      rw [hpre, h01_null]
    have hcompl_sub : (metricRecurrenceSet T ψ f)ᶜ ⊆ E := by
      intro x hx
      by_contra hxE
      apply hx
      rw [mem_metricRecurrenceSet_iff]
      refine hfreq.mono fun n hn ↦ ?_
      have hne01 : T^[n] x ≠ 0 ∧ T^[n] x ≠ 1 :=
        ⟨fun h0 ↦ hxE (Set.mem_iUnion.mpr ⟨n, Or.inl h0⟩),
         fun h1 ↦ hxE (Set.mem_iUnion.mpr ⟨n, Or.inr h1⟩)⟩
      have hpos : (0 : ℝ) < (T^[n] x : ℝ) :=
        lt_of_le_of_ne (T^[n] x).2.1 (fun h ↦ hne01.1 (Subtype.ext h.symm))
      have hlt1 : (T^[n] x : ℝ) < 1 :=
        lt_of_le_of_ne (T^[n] x).2.2 (fun h ↦ hne01.2 (Subtype.ext h))
      have hdist_lt1 : dist (T^[n] x) (f x) < 1 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(f x).2.2], by linarith [(f x).2.1]⟩
      exact hdist_lt1.trans_le hn
    apply (prob_compl_eq_zero_iff (μ := μ) hmeas_rec).mp
    exact measure_mono_null hcompl_sub hE_null
  · rw [Filter.not_frequently] at hfreq
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfreq
    let c' : ℝ := max c 1
    have hc'_ge1 : 1 ≤ c' := le_max_right c 1
    have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
    let M : ℕ → ℝ := fun n ↦ if n < N₀ then 1 / 2 else min (1 / 2) (c'⁻¹ * ψ n ^ δ)
    have hM_tail : ∀ n, N₀ ≤ n → M n = min (1 / 2) (c'⁻¹ * ψ n ^ δ) := fun n hn ↦ by
      dsimp only [M]
      split_ifs with hlt
      · exact absurd hn (not_le.mpr hlt)
      · rfl
    have hM : ∀ n, M n ∈ Set.Ioo 0 1 := by
      intro n
      dsimp only [M]
      split_ifs with hn
      · exact ⟨by norm_num, by norm_num⟩
      · have hpos_ψ : 0 < ψ n ^ δ := Real.rpow_pos_of_pos (hψ_pos n) δ
        have hpos_m : 0 < c'⁻¹ * ψ n ^ δ := mul_pos (inv_pos.mpr hc'_pos) hpos_ψ
        exact ⟨lt_min (by norm_num) hpos_m, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hM_ge : ∀ n ≥ N₀, (1 / (2 * c')) * ψ n ^ δ ≤ M n := by
      intro n hn
      have hψ_lt1 : ψ n < 1 := not_le.mp (hN₀ n hn)
      have hpow_le1 : ψ n ^ δ ≤ 1 :=
        Real.rpow_le_one (hψ_pos n).le hψ_lt1.le hδ.le
      rw [hM_tail n hn]
      refine le_min ?_ ?_
      · have h1 : (1 / (2 * c')) * ψ n ^ δ ≤ (1 / (2 * c')) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
        have h2 : 1 / (2 * c') ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      · have heq : (1 / (2 * c')) * ψ n ^ δ = (1 / 2) * (c'⁻¹ * ψ n ^ δ) := by ring
        rw [heq]
        have hpos_m : 0 ≤ c'⁻¹ * ψ n ^ δ :=
          mul_nonneg (inv_nonneg.mpr hc'_pos.le) (Real.rpow_nonneg (hψ_pos n).le δ)
        linarith
    have hM_div : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n : ℝ) : EReal)) Filter.atTop = ⊤ := by
      intro q hq
      have htend_log : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hfloor_ev : ∀ᶠ N : ℕ in atTop, N₀ ≤ ⌊q * Real.log N⌋₊ := by
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend_log.eventually_ge_atTop ((N₀ : ℝ) / q))
        refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ Nat.le_floor ?_⟩
        exact (div_le_iff₀' hq).mp (hN₁ N hN)
      have hsum_ev : ∀ᶠ N : ℕ in atTop,
          (1 / (2 * c')) * (∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, ψ n ^ δ) ≤
            ∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, M n := by
        refine hfloor_ev.mono fun N hN ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ hM_ge n (hN.trans (Finset.mem_Icc.mp hn).1)
      exact limsup_ereal_eq_top_of_eventually_mul_le (by positivity) hsum_ev (hψ_div q hq)
    have htw_one : μ (twistedRecurrenceSet T μ M f) = 1 :=
      measure_twistedRecurrenceSet_eq_one hT hC hγ hp hμ_upper hM hf_lip hf_mono hM_div
    have hmeas_tw : MeasurableSet (twistedRecurrenceSet T μ M f) :=
      measurableSet_twistedRecurrenceSet hT.measurable hf_lip hμ_ball hM
    have htw_compl : μ (twistedRecurrenceSet T μ M f)ᶜ = 0 :=
      (prob_compl_eq_zero_iff (μ := μ) hmeas_tw).mpr htw_one
    have hsupp_compl : μ {x : I | f x ∈ μ.support}ᶜ = 0 := ae_iff.mp hf_supp
    have hrad_le : ∀ n ≥ N₀, ∀ x : I, f x ∈ μ.support → targetRadius μ (M n) (f x) ≤ ψ n := by
      intro n hn x hfx
      have hψ_lt1 : ψ n < 1 := not_le.mp (hN₀ n hn)
      have hr_mem : ψ n ∈ Set.Ioc (0 : ℝ) 1 := ⟨hψ_pos n, hψ_lt1.le⟩
      have hlower := (hball (f x) hfx (ψ n) hr_mem).1
      have hc_inv : c'⁻¹ ≤ c⁻¹ := inv_anti₀ hc (le_max_left c 1)
      have hMn_le : M n ≤ c'⁻¹ * ψ n ^ δ := by
        rw [hM_tail n hn]
        exact min_le_right _ _
      have hM_le_ball : ENNReal.ofReal (M n) ≤ μ (Metric.ball (f x) (ψ n)) := by
        calc
          ENNReal.ofReal (M n) ≤ ENNReal.ofReal (c'⁻¹ * ψ n ^ δ) := ENNReal.ofReal_le_ofReal hMn_le
          _ ≤ ENNReal.ofReal (c⁻¹ * ψ n ^ δ) := ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hc_inv (Real.rpow_nonneg (hψ_pos n).le δ))
          _ ≤ μ (Metric.ball (f x) (ψ n)) := hlower
      exact targetRadius_le_of_le_measure_ball hμ_ball (hM n) hM_le_ball
    have hcompl_sub : (metricRecurrenceSet T ψ f)ᶜ ⊆
        (twistedRecurrenceSet T μ M f)ᶜ ∪ {x : I | f x ∈ μ.support}ᶜ := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      apply hx
      rw [mem_metricRecurrenceSet_iff]
      rw [mem_twistedRecurrenceSet_iff] at hnot
      refine (hnot.1.and_eventually (eventually_ge_atTop N₀)).mono fun n ⟨hx_ball, hn⟩ ↦ ?_
      rw [Metric.mem_ball] at hx_ball
      exact hx_ball.trans_le (hrad_le n hn x hnot.2)
    apply (prob_compl_eq_zero_iff (μ := μ) hmeas_rec).mp
    exact measure_mono_null hcompl_sub (measure_union_null htw_compl hsupp_compl)

end AhlforsCorollaries

/-! ### Counterexample Without Mixing: Irrational Circle Rotation -/

section IrrationalRotationExample

private lemma comap_subtype_val_volume_apply {s : Set I} (hs : MeasurableSet s) :
    Measure.comap Subtype.val volume s = volume (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ h ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr h)
    volume hs

private lemma isProbabilityMeasure_comap_volume :
    IsProbabilityMeasure (Measure.comap Subtype.val volume : Measure I) := ⟨by
  rw [comap_subtype_val_volume_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe,
    Real.volume_Icc]
  norm_num⟩

private lemma nullSingletonClass_comap_volume :
    NullSingletonClass (Measure.comap Subtype.val volume : Measure I) := ⟨fun x ↦ by
  rw [comap_subtype_val_volume_apply (MeasurableSet.singleton x), Set.image_singleton,
    measure_singleton]⟩

private lemma half_le_targetRadius_comap_volume {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (x : I) :
    m / 2 ≤ targetRadius (Measure.comap Subtype.val volume) m x := by
  let μ : Measure I := Measure.comap Subtype.val volume
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_comap_volume
  have hns : NullSingletonClass μ := nullSingletonClass_comap_volume
  have hμ_ball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  let r : ℝ := targetRadius μ m x
  have hr_pos : 0 < r := (targetRadius_mem_Ioo hμ_ball hm x).1
  have hmeas_ball : μ (Metric.ball x r) = ENNReal.ofReal m :=
    measure_ball_targetRadius hμ_ball hm x
  have hball_le : μ (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) := by
    rw [comap_subtype_val_volume_apply Metric.isOpen_ball.measurableSet]
    have hsub : Subtype.val '' Metric.ball x r ⊆ Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (measure_mono hsub).trans (by rw [Real.volume_Ioo]; ring_nf; rfl)
  have hle_ofReal : ENNReal.ofReal m ≤ ENNReal.ofReal (2 * r) := by
    rwa [← hmeas_ball]
  have hle_real : m ≤ 2 * r := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_ofReal
  linarith

private lemma measurePreserving_fract_add {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    MeasurePreserving
      (fun x : I ↦ (⟨Int.fract ((x : ℝ) + α), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I))
      (Measure.comap Subtype.val volume) (Measure.comap Subtype.val volume) := by
  let T : I → I := fun x ↦ ⟨Int.fract ((x : ℝ) + α), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hT_meas : Measurable T :=
    (measurable_fract.comp (measurable_subtype_coe.add measurable_const)).subtype_mk
  refine ⟨hT_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hT_meas hs, comap_subtype_val_volume_apply (hs.preimage hT_meas),
    comap_subtype_val_volume_apply hs]
  let A : Set ℝ := Subtype.val '' s
  have hA_meas : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
  have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hpre_eq : Subtype.val '' (T ⁻¹' s) ∩ Set.Ico (0 : ℝ) 1 =
      ((· + α) ⁻¹' (A ∩ Set.Ico α 1)) ∪ ((· + (α - 1)) ⁻¹' (A ∩ Set.Ico 0 α)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨⟨x, hxs, rfl⟩, hx0, hx1⟩
      have hfx : Int.fract ((x : ℝ) + α) ∈ A := ⟨T x, hxs, rfl⟩
      rcases lt_or_ge (x : ℝ) (1 - α) with hlt | hge
      · left
        have hfract : Int.fract ((x : ℝ) + α) = (x : ℝ) + α :=
          Int.fract_eq_self.mpr ⟨by linarith [x.2.1, hα.1], by linarith⟩
        rw [hfract] at hfx
        exact ⟨hfx, by linarith [x.2.1], by linarith⟩
      · right
        have hfract : Int.fract ((x : ℝ) + α) = (x : ℝ) + (α - 1) := by
          have heq : (x : ℝ) + α = ((x : ℝ) + (α - 1)) + 1 := by ring
          rw [heq, Int.fract_add_one,
            Int.fract_eq_self.mpr ⟨by linarith, by linarith [x.2.2, hα.2]⟩]
        rw [hfract] at hfx
        exact ⟨hfx, by linarith, by linarith⟩
    · rintro (⟨hA_mem, h1, h2⟩ | ⟨hA_mem, h1, h2⟩)
      · have ht0 : 0 ≤ t := by
          have htA : t + α ∈ Set.Icc (0 : ℝ) 1 := hA_sub hA_mem
          linarith [hα.2, htA.1, h1]
        have ht1 : t < 1 := by linarith [hα.1]
        let x : I := ⟨t, ht0, ht1.le⟩
        have hfract : Int.fract ((x : ℝ) + α) = t + α :=
          Int.fract_eq_self.mpr ⟨by linarith [hα.1], h2⟩
        obtain ⟨y, hys, hy_eq⟩ := hA_mem
        have hTx : T x = y := Subtype.ext (by change Int.fract (t + α) = y; rw [hfract, hy_eq])
        refine ⟨⟨x, ?_, rfl⟩, ht0, ht1⟩
        change T x ∈ s
        rw [hTx]
        exact hys
      · have ht0 : 0 ≤ t := by linarith [hα.2]
        have ht1 : t < 1 := by linarith
        let x : I := ⟨t, ht0, ht1.le⟩
        have hfract : Int.fract ((x : ℝ) + α) = t + (α - 1) := by
          have heq : (x : ℝ) + α = (t + (α - 1)) + 1 := by ring
          rw [heq, Int.fract_add_one, Int.fract_eq_self.mpr ⟨h1, h2.trans hα.2⟩]
        obtain ⟨y, hys, hy_eq⟩ := hA_mem
        have hTx : T x = y := Subtype.ext (by change Int.fract (t + α) = y; rw [hfract, hy_eq])
        refine ⟨⟨x, ?_, rfl⟩, ht0, ht1⟩
        change T x ∈ s
        rw [hTx]
        exact hys
  have hdisj : Disjoint ((· + α) ⁻¹' (A ∩ Set.Ico α 1))
      ((· + (α - 1)) ⁻¹' (A ∩ Set.Ico 0 α)) := by
    rw [Set.disjoint_left]
    intro t ⟨_, _, ht2⟩ ⟨_, ht1, _⟩
    linarith
  have hpre_sub : Subtype.val '' (T ⁻¹' s) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hvol_pre : volume (Subtype.val '' (T ⁻¹' s)) =
      volume (Subtype.val '' (T ⁻¹' s) ∩ Set.Ico (0 : ℝ) 1) := by
    have hdiff : Subtype.val '' (T ⁻¹' s) \ Set.Ico (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
      intro t ⟨ht, hnot⟩
      have ht_icc := hpre_sub ht
      rw [Set.mem_Ico, not_and_or] at hnot
      rcases hnot with h1 | h1
      · exfalso; exact h1 ht_icc.1
      · exact Set.mem_singleton_iff.mpr (le_antisymm ht_icc.2 (not_lt.mp h1))
    have hnull : volume (Subtype.val '' (T ⁻¹' s) \ Set.Ico (0 : ℝ) 1) = 0 :=
      measure_mono_null hdiff (measure_singleton 1)
    have hunion : Subtype.val '' (T ⁻¹' s) =
        (Subtype.val '' (T ⁻¹' s) ∩ Set.Ico (0 : ℝ) 1) ∪
          (Subtype.val '' (T ⁻¹' s) \ Set.Ico (0 : ℝ) 1) :=
      (Set.inter_union_sdiff _ _).symm
    have hdisj_sdiff : Disjoint (Subtype.val '' (T ⁻¹' s) ∩ Set.Ico (0 : ℝ) 1)
        (Subtype.val '' (T ⁻¹' s) \ Set.Ico (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    conv_lhs => rw [hunion]
    have hpre_meas : MeasurableSet (Subtype.val '' (T ⁻¹' s)) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
        (hs.preimage hT_meas)
    rw [measure_union hdisj_sdiff (hpre_meas.diff measurableSet_Ico), hnull, add_zero]
  have hvol_A : volume A = volume (A ∩ Set.Ico (0 : ℝ) 1) := by
    have hdiff : A \ Set.Ico (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
      intro t ⟨ht, hnot⟩
      have ht_icc := hA_sub ht
      rw [Set.mem_Ico, not_and_or] at hnot
      rcases hnot with h1 | h1
      · exfalso; exact h1 ht_icc.1
      · exact Set.mem_singleton_iff.mpr (le_antisymm ht_icc.2 (not_lt.mp h1))
    have hnull : volume (A \ Set.Ico (0 : ℝ) 1) = 0 := measure_mono_null hdiff (measure_singleton 1)
    have hunion : A = (A ∩ Set.Ico (0 : ℝ) 1) ∪ (A \ Set.Ico (0 : ℝ) 1) :=
      (Set.inter_union_sdiff _ _).symm
    have hdisj_sdiff : Disjoint (A ∩ Set.Ico (0 : ℝ) 1) (A \ Set.Ico (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    conv_lhs => rw [hunion]
    rw [measure_union hdisj_sdiff (hA_meas.diff measurableSet_Ico), hnull, add_zero]
  have hA_split : A ∩ Set.Ico (0 : ℝ) 1 = (A ∩ Set.Ico 0 α) ∪ (A ∩ Set.Ico α 1) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨htA, ht0, ht1⟩
      rcases lt_or_ge t α with hlt | hge
      · exact Or.inl ⟨htA, ht0, hlt⟩
      · exact Or.inr ⟨htA, hge, ht1⟩
    · rintro (⟨htA, ht0, hlt⟩ | ⟨htA, hge, ht1⟩)
      · exact ⟨htA, ht0, hlt.trans hα.2⟩
      · exact ⟨htA, hα.1.le.trans hge, ht1⟩
  have hA_disj : Disjoint (A ∩ Set.Ico 0 α) (A ∩ Set.Ico α 1) := by
    rw [Set.disjoint_left]
    intro t ⟨_, _, ht1⟩ ⟨_, ht2, _⟩
    linarith
  have hm1 : volume ((· + α) ⁻¹' (A ∩ Set.Ico α 1)) = volume (A ∩ Set.Ico α 1) :=
    (measurePreserving_add_right volume α).measure_preimage
      (hA_meas.inter measurableSet_Ico).nullMeasurableSet
  have hm2 : volume ((· + (α - 1)) ⁻¹' (A ∩ Set.Ico 0 α)) = volume (A ∩ Set.Ico 0 α) :=
    (measurePreserving_add_right volume (α - 1)).measure_preimage
      (hA_meas.inter measurableSet_Ico).nullMeasurableSet
  change _ = volume A
  rw [hvol_pre, hpre_eq,
    measure_union hdisj
      ((hA_meas.inter measurableSet_Ico).preimage (measurable_id.add_const _)),
    hm1, hm2, add_comm, ← measure_union hA_disj (hA_meas.inter measurableSet_Ico), ← hA_split,
    ← hvol_A]

private lemma coe_iterate_fract_add (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : I) :
    ((fun y : I ↦
      (⟨Int.fract ((y : ℝ) + α), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I))^[n] x : ℝ) =
      Int.fract ((x : ℝ) + (n : ℝ) * α) := by
  let T : I → I := fun y ↦ ⟨Int.fract ((y : ℝ) + α), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  change (T^[n] x : ℝ) = Int.fract ((x : ℝ) + (n : ℝ) * α)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    simp [T]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have ih' := ih (Nat.succ_pos m)
    change Int.fract ((T^[m + 1] x : ℝ) + α) = Int.fract ((x : ℝ) + ((m + 1 + 1 : ℕ) : ℝ) * α)
    rw [ih', Int.fract_fract_add, add_assoc]
    have hmul : ((m + 1 : ℕ) : ℝ) * α + α = ((m + 1 + 1 : ℕ) : ℝ) * α := by
      push_cast
      ring
    rw [hmul]

private lemma exists_lacunary_gap {ψ : ℕ → ℝ} (hψ : ∀ n, 0 < ψ n) (k N_prev : ℕ) :
    ∃ m : ℕ, k + 2 ≤ m ∧
      2 * (1 / 2 : ℝ) ^ m <
        min (ψ (2 ^ N_prev)) (min (1 / ((k : ℝ) + 2)) ((1 / 2 : ℝ) ^ (2 ^ N_prev + 3))) := by
  let B : ℝ := min (ψ (2 ^ N_prev)) (min (1 / ((k : ℝ) + 2)) ((1 / 2 : ℝ) ^ (2 ^ N_prev + 3)))
  have hB : 0 < B :=
    lt_min (hψ _) (lt_min (by positivity) (by positivity))
  have htend : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hB))
  refine ⟨max m₀ (k + 2), le_max_right _ _, hm₀ _ (le_max_left _ _)⟩

private lemma tsum_alt_pos {b : ℕ → ℝ} (hb_pos : ∀ i, 0 < b i) (hb_anti : StrictAnti b)
    (hb_sum : Summable b) :
    0 < ∑' i : ℕ, (-1 : ℝ) ^ i * b i := by
  let g : ℕ → ℝ := fun i ↦ (-1 : ℝ) ^ i * b i
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded hb_sum fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (hb_pos i)]
  let p : ℕ → ℝ := fun m ↦ b (2 * m) - b (2 * m + 1)
  have hp_pos : ∀ m, 0 < p m := fun m ↦ sub_pos.mpr (hb_anti (by omega))
  have hp_sum : Summable p :=
    (hb_sum.comp_injective fun _ _ h ↦ by omega).sub
      (hb_sum.comp_injective fun _ _ h ↦ by omega)
  have hpart : ∀ M : ℕ, ∑ i ∈ Finset.range (2 * M), g i = ∑ m ∈ Finset.range M, p m := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [g, p, pow_add, pow_mul]
      norm_num
      ring
  have htend1 :
      Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (2 * M), g i) atTop (𝓝 (∑' i, g i)) :=
    hg_sum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun M hM ↦ by omega⟩)
  have htend2 : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, p m) atTop (𝓝 (∑' m, p m)) :=
    hp_sum.hasSum.tendsto_sum_nat
  have htsum_eq : ∑' i : ℕ, g i = ∑' m : ℕ, p m :=
    tendsto_nhds_unique (by simpa [hpart] using htend1) htend2
  rw [htsum_eq]
  exact (hp_pos 0).trans_le (hp_sum.le_tsum 0 fun m _ ↦ (hp_pos m).le)

/-- Counterexample without mixing: for every positive sequence `ψ : ℕ → ℝ`, there exists an
irrational `α ∈ (0, 1)` such that the irrational rotation `x ↦ fract (x + α)` preserves the
Lebesgue measure `μ` on `[0, 1]`, `metricRecurrenceSet T ψ id = Set.univ` (so
`μ (metricRecurrenceSet T ψ id) = 1`), and there exists a summable sequence `M : ℕ → (0, 1)` with
`twistedRecurrenceSet T μ M id = Set.univ` (so `μ (twistedRecurrenceSet T μ M id) = 1`). -/
theorem exists_irrational_rotation_metricRecurrenceSet_eq_one {ψ : ℕ → ℝ}
    (hψ : ∀ n, 0 < ψ n) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, Irrational α ∧
      let μ : Measure I := Measure.comap Subtype.val volume
      let T : I → I := fun x ↦
        ⟨Int.fract ((x : ℝ) + α), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      MeasurePreserving T μ μ ∧
        metricRecurrenceSet T ψ id = Set.univ ∧
        μ (metricRecurrenceSet T ψ id) = 1 ∧
        ∃ M : ℕ → ℝ, (∀ n, M n ∈ Set.Ioo 0 1) ∧ Summable M ∧
          twistedRecurrenceSet T μ M id = Set.univ ∧
          μ (twistedRecurrenceSet T μ M id) = 1 := by
  let gap : ℕ → ℕ → ℕ := fun k prev ↦ Classical.choose (exists_lacunary_gap hψ k prev)
  have hgap_ge : ∀ k prev, k + 2 ≤ gap k prev := fun k prev ↦
    (Classical.choose_spec (exists_lacunary_gap hψ k prev)).1
  have hgap_lt : ∀ k prev, 2 * (1 / 2 : ℝ) ^ (gap k prev) <
      min (ψ (2 ^ prev)) (min (1 / ((k : ℝ) + 2)) ((1 / 2 : ℝ) ^ (2 ^ prev + 3))) :=
    fun k prev ↦ (Classical.choose_spec (exists_lacunary_gap hψ k prev)).2
  let N : ℕ → ℕ := Nat.rec 2 (fun k prev ↦ prev + gap k prev)
  have hN0 : N 0 = 2 := rfl
  have hN_step : ∀ k, N (k + 1) = N k + gap k (N k) := fun k ↦ rfl
  have hN_diff : ∀ k, k + 2 ≤ N (k + 1) - N k := fun k ↦ by
    rw [hN_step, Nat.add_sub_cancel_left]
    exact hgap_ge k (N k)
  have hN_ge_add : ∀ k, k + 2 ≤ N k := by
    intro k
    induction k with
    | zero => simp [hN0]
    | succ k ih =>
      have hd := hN_diff k
      omega
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ by
    have hd := hN_diff k
    omega
  have hN_iter_le : ∀ k i, N (k + 1) + i ≤ N (k + 1 + i) := by
    intro k i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show k + 1 + (i + 1) = k + 1 + i + 1 by omega]
      have hd := hN_diff (k + 1 + i)
      omega
  let α : ℝ := ∑' j : ℕ, (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ N j
  have hα_abs_sum : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ N j) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp_injective (add_left_injective 2))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hN_ge_add j)
  have hα_sum : Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ N j) := by
    refine Summable.of_norm_bounded hα_abs_sum fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  have hα_pos : 0 < α :=
    tsum_alt_pos (fun _ ↦ by positivity)
      (fun _ _ h ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (hN_strict h))
      hα_abs_sum
  have hα_lt1 : α < 1 := by
    have hdom : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2) = 1 / 2 := by
      have hgeom : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
        rw [tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
        norm_num
      have hshift : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 2)) =
          fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
        ext j
        ring
      rw [hshift, tsum_mul_left, hgeom]
      norm_num
    have hle_abs : α ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ N j :=
      hα_sum.tsum_le_tsum (fun j ↦ by
        rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;>
          linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N j)]) hα_abs_sum
    have hle : ∑' j : ℕ, (1 / 2 : ℝ) ^ N j ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2) :=
      hα_abs_sum.tsum_le_tsum
        (fun j ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (hN_ge_add j))
        ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).comp_injective (add_left_injective 2))
    linarith
  have hpow_split : ∀ k : ℕ, ∃ z_k : ℤ, ∃ R_k : ℝ,
      (2 : ℝ) ^ N k * α = (z_k : ℝ) + (-1 : ℝ) ^ (k + 1) * R_k ∧
      0 < R_k ∧ R_k ≤ 2 * (1 / 2 : ℝ) ^ (N (k + 1) - N k) := by
    intro k
    have hsum_mul : Summable (fun j : ℕ ↦ (2 : ℝ) ^ N k * ((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ N j)) :=
      hα_sum.mul_left _
    have heq_tsum : (2 : ℝ) ^ N k * α =
        (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ N k * ((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ N j)) +
          ∑' i : ℕ, (2 : ℝ) ^ N k * ((-1 : ℝ) ^ (i + (k + 1)) * (1 / 2 : ℝ) ^ N (i + (k + 1))) := by
      rw [← hα_sum.tsum_mul_left, ← hsum_mul.sum_add_tsum_nat_add (k + 1)]
    let z_k : ℤ := ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (2 : ℤ) ^ (N k - N j)
    let R_k : ℝ := ∑' i : ℕ, (-1 : ℝ) ^ i * (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k)
    have hfin_eq :
        (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ N k * ((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ N j)) =
          (z_k : ℝ) := by
      dsimp only [z_k]
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : N j ≤ N k := hN_strict.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hadd : N k = (N k - N j) + N j := (Nat.sub_add_cancel hjk).symm
      nth_rw 1 [hadd]
      rw [pow_add]
      calc
        ((2 : ℝ) ^ (N k - N j) * (2 : ℝ) ^ N j) * ((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ N j)
            = (-1 : ℝ) ^ j * (2 : ℝ) ^ (N k - N j) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ N j := by
              rw [mul_pow]; ring
        _ = (-1 : ℝ) ^ j * (2 : ℝ) ^ (N k - N j) := by norm_num
    have htail_eq :
        (∑' i : ℕ, (2 : ℝ) ^ N k * ((-1 : ℝ) ^ (i + (k + 1)) * (1 / 2 : ℝ) ^ N (i + (k + 1)))) =
          (-1 : ℝ) ^ (k + 1) * R_k := by
      dsimp only [R_k]
      rw [← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      have hik : N k ≤ N (k + 1 + i) := (hN_strict (by omega : k < k + 1 + i)).le
      have hadd : N (i + (k + 1)) = N k + (N (k + 1 + i) - N k) := by
        rw [add_comm i (k + 1), Nat.add_sub_cancel' hik]
      rw [pow_add (-1 : ℝ) i (k + 1), hadd, pow_add (1 / 2 : ℝ)]
      calc
        (2 : ℝ) ^ N k * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (k + 1) *
            ((1 / 2 : ℝ) ^ N k * (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k)))
            = (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ i * (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k)) *
                ((2 : ℝ) * (1 / 2 : ℝ)) ^ N k := by rw [mul_pow]; ring
        _ = (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ i * (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k)) := by
              norm_num
    have hR_sum : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k)) := by
      have hdom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (N (k + 1) - N k) * (1 / 2 : ℝ) ^ i) :=
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) hdom
      have hle_exp : N (k + 1) - N k + i ≤ N (k + 1 + i) - N k := by
        have h1 := hN_iter_le k i
        have h2 : N k ≤ N (k + 1) := (hN_strict (Nat.lt_succ_self k)).le
        omega
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
    have hR_alt_sum :
        Summable (fun i : ℕ ↦ (-1 : ℝ) ^ i * (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k)) := by
      refine Summable.of_norm_bounded hR_sum fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
    have hR_anti : StrictAnti (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k)) := by
      intro i j hij
      have h1 : N (k + 1 + i) < N (k + 1 + j) := hN_strict (by omega)
      have h2 : N k ≤ N (k + 1 + i) := (hN_strict (by omega : k < k + 1 + i)).le
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hR_pos : 0 < R_k := tsum_alt_pos (fun _ ↦ by positivity) hR_anti hR_sum
    have hR_le_abs : R_k ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k) :=
      hR_alt_sum.tsum_le_tsum (fun i ↦ by
        rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;>
          linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N (k + 1 + i) - N k))]) hR_sum
    have hR_le : R_k ≤ 2 * (1 / 2 : ℝ) ^ (N (k + 1) - N k) := by
      refine hR_le_abs.trans ?_
      have hdom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (N (k + 1) - N k) * (1 / 2 : ℝ) ^ i) :=
        (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
      have hle := hR_sum.tsum_le_tsum (fun i ↦ ?_) hdom
      · rw [tsum_mul_left] at hle
        have hgeom : ∑' i : ℕ, (1 / 2 : ℝ) ^ i = 2 := by
          rw [tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
          norm_num
        rw [hgeom, mul_comm] at hle
        exact hle
      · have hle_exp : N (k + 1) - N k + i ≤ N (k + 1 + i) - N k := by
          have h1 := hN_iter_le k i
          have h2 : N k ≤ N (k + 1) := (hN_strict (Nat.lt_succ_self k)).le
          omega
        rw [← pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
    exact ⟨z_k, R_k, by rw [heq_tsum, hfin_eq, htail_eq], hR_pos, hR_le⟩
  have hα_irr : Irrational α := by
    rw [irrational_iff_ne_rational]
    intro a b hb hrat
    have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
    let k : ℕ := b.natAbs
    obtain ⟨z_k, R_k, heq_k, hR_pos, hR_le⟩ := hpow_split k
    have hgap_pow : 2 * (b.natAbs : ℝ) < (2 : ℝ) ^ (N (k + 1) - N k) := by
      have h1 : (b.natAbs : ℝ) < (2 : ℝ) ^ b.natAbs := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) * (b.natAbs : ℝ) < (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ']
        linarith
      have h3 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N (k + 1) - N k) := by
        gcongr
        · norm_num
        · have hd := hN_diff k
          omega
      exact h2.trans_le h3
    have hbR_lt1 : (b.natAbs : ℝ) * R_k < 1 := by
      have hinv : 2 * (1 / 2 : ℝ) ^ (N (k + 1) - N k) = 2 / (2 : ℝ) ^ (N (k + 1) - N k) := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (N (k + 1) - N k) := by positivity
      calc
        (b.natAbs : ℝ) * R_k ≤ (b.natAbs : ℝ) * (2 * (1 / 2 : ℝ) ^ (N (k + 1) - N k)) :=
          mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg _)
        _ = (2 * (b.natAbs : ℝ)) / (2 : ℝ) ^ (N (k + 1) - N k) := by rw [hinv]; ring
        _ < 1 := (div_lt_one hpos_pow).mpr hgap_pow
    have hbR_pos : 0 < (b.natAbs : ℝ) * R_k := mul_pos (by exact_mod_cast hb_pos) hR_pos
    have hba : (b : ℝ) * α = (a : ℝ) := by
      rw [hrat]
      have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      field_simp [hb_ne]
    let z : ℤ := (2 : ℤ) ^ N k * a - b * z_k
    have hz_eq : (z : ℝ) = (-1 : ℝ) ^ (k + 1) * ((b : ℝ) * R_k) := by
      have h1 : (b : ℝ) * ((2 : ℝ) ^ N k * α) = (2 : ℝ) ^ N k * (a : ℝ) := by
        rw [mul_left_comm, hba]
      have h2 : (b : ℝ) * ((2 : ℝ) ^ N k * α) =
          (b : ℝ) * (z_k : ℝ) + (-1 : ℝ) ^ (k + 1) * ((b : ℝ) * R_k) := by
        rw [heq_k, mul_add]
        ring
      dsimp only [z]
      push_cast
      linarith
    have hz_abs : |(z : ℝ)| = (b.natAbs : ℝ) * R_k := by
      have hb_abs : |(b : ℝ)| = (b.natAbs : ℝ) := by
        rcases le_or_gt 0 b with hb0 | hb0
        · have heq : b = (b.natAbs : ℤ) := (Int.natAbs_of_nonneg hb0).symm
          calc
            |(b : ℝ)| = (b : ℝ) := abs_of_nonneg (by exact_mod_cast hb0)
            _ = ((b.natAbs : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) heq
            _ = (b.natAbs : ℝ) := Int.cast_natCast _
        · have hpos : -b = (b.natAbs : ℤ) := by
            rw [← Int.natAbs_neg b]
            exact (Int.natAbs_of_nonneg (by omega)).symm
          calc
            |(b : ℝ)| = -(b : ℝ) := abs_of_neg (by exact_mod_cast hb0)
            _ = ((-b : ℤ) : ℝ) := (Int.cast_neg b).symm
            _ = ((b.natAbs : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hpos
            _ = (b.natAbs : ℝ) := Int.cast_natCast _
      rw [hz_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        abs_of_pos hR_pos, hb_abs]
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero, abs_zero] at hz_abs
      linarith
    have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      exact_mod_cast Int.one_le_abs hz_ne
    linarith
  let μ : Measure I := Measure.comap Subtype.val volume
  let T : I → I := fun x ↦ ⟨Int.fract ((x : ℝ) + α), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_comap_volume
  have hns : NullSingletonClass μ := nullSingletonClass_comap_volume
  have hμ_ball : HasBallRadiusProperty μ := NullSingletonClass.hasBallRadiusProperty
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt1⟩
  have hT_pres : MeasurePreserving T μ μ := measurePreserving_fract_add hα_mem
  let M : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  have hM : ∀ n, M n ∈ Set.Ioo 0 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hM_sum : Summable M :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 2)
  have hrec_both : ∀ x : I,
      x ∈ metricRecurrenceSet T ψ id ∧ x ∈ twistedRecurrenceSet T μ M id := by
    intro x
    have hstep_lt1 : (x : ℝ) < 1 → ∀ m : ℕ, ∃ n ≥ m,
        dist (T^[n] x) (id x) < ψ n ∧
          T^[n] x ∈ Metric.ball (id x) (targetRadius μ (M n) (id x)) := by
      intro hx1 m
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hx1)
      let k : ℕ := 2 * max K m + 1
      obtain ⟨z_k, R_k, heq_k, hR_pos, hR_le⟩ := hpow_split k
      have hgap_b := hgap_lt k (N k)
      rw [← Nat.add_sub_cancel_left (N k) (gap k (N k)), ← hN_step k] at hgap_b
      have hR_lt_min : R_k <
          min (ψ (2 ^ N k)) (min (1 / ((k : ℝ) + 2)) ((1 / 2 : ℝ) ^ (2 ^ N k + 3))) :=
        hR_le.trans_lt hgap_b
      have hR_lt_ψ : R_k < ψ (2 ^ N k) := lt_of_lt_of_le hR_lt_min (min_le_left _ _)
      have hR_lt_k : R_k < 1 / ((k : ℝ) + 2) :=
        lt_of_lt_of_le hR_lt_min ((min_le_right _ _).trans (min_le_left _ _))
      have hR_lt_M : R_k < M (2 ^ N k) / 2 := by
        have hM_half : M (2 ^ N k) / 2 = (1 / 2 : ℝ) ^ (2 ^ N k + 3) := by
          dsimp only [M]
          rw [pow_succ']
          ring
        rw [hM_half]
        exact lt_of_lt_of_le hR_lt_min ((min_le_right _ _).trans (min_le_right _ _))
      have hR_lt_x : R_k < 1 - (x : ℝ) := by
        have hK_le_k : (K : ℝ) + 1 ≤ (k : ℝ) + 2 := by
          have : K ≤ k := (le_max_left K m).trans (by omega : max K m ≤ 2 * max K m + 1)
          exact_mod_cast (by omega : K + 1 ≤ k + 2)
        have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hK_le_k
        exact hR_lt_k.trans (hdiv_le.trans_lt hK)
      let n : ℕ := 2 ^ N k
      have hn_ge_N : N k ≤ n := Nat.lt_two_pow_self.le
      have hn_ge_k : k ≤ n := (Nat.le_add_right k 2 |>.trans (hN_ge_add k)).trans hn_ge_N
      have hn_ge_m : m ≤ n := ((le_max_right K m).trans (by omega : max K m ≤ k)).trans hn_ge_k
      have hn_ge_1 : 1 ≤ n := Nat.one_le_two_pow
      have hsign : (-1 : ℝ) ^ (k + 1) = 1 := by
        rw [show k + 1 = 2 * (max K m + 1) by omega, pow_mul]
        norm_num
      have hcoe_Tn : (T^[n] x : ℝ) = (x : ℝ) + R_k := by
        rw [coe_iterate_fract_add α hn_ge_1 x]
        have hsum_eq : (x : ℝ) + (n : ℝ) * α = ((x : ℝ) + R_k) + (z_k : ℝ) := by
          have hn_cast : (n : ℝ) = (2 : ℝ) ^ N k := by push_cast [n]; rfl
          rw [hn_cast, heq_k, hsign, one_mul]
          ring
        rw [hsum_eq, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith [x.2.1, hR_pos], by linarith⟩
      have hdist_eq : dist (T^[n] x) (id x) = R_k := by
        rw [id_eq, Subtype.dist_eq, Real.dist_eq, hcoe_Tn]
        have hdiff : (x : ℝ) + R_k - (x : ℝ) = R_k := by ring
        rw [hdiff, abs_of_pos hR_pos]
      refine ⟨n, hn_ge_m, ?_, ?_⟩
      · rw [hdist_eq]
        exact hR_lt_ψ
      · rw [Metric.mem_ball, hdist_eq]
        exact hR_lt_M.trans_le (half_le_targetRadius_comap_volume (hM n) (id x))
    have hstep_pos : (0 : ℝ) < (x : ℝ) → ∀ m : ℕ, ∃ n ≥ m,
        dist (T^[n] x) (id x) < ψ n ∧
          T^[n] x ∈ Metric.ball (id x) (targetRadius μ (M n) (id x)) := by
      intro hx0 m
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hx0
      let k : ℕ := 2 * max K m
      obtain ⟨z_k, R_k, heq_k, hR_pos, hR_le⟩ := hpow_split k
      have hgap_b := hgap_lt k (N k)
      rw [← Nat.add_sub_cancel_left (N k) (gap k (N k)), ← hN_step k] at hgap_b
      have hR_lt_min : R_k <
          min (ψ (2 ^ N k)) (min (1 / ((k : ℝ) + 2)) ((1 / 2 : ℝ) ^ (2 ^ N k + 3))) :=
        hR_le.trans_lt hgap_b
      have hR_lt_ψ : R_k < ψ (2 ^ N k) := lt_of_lt_of_le hR_lt_min (min_le_left _ _)
      have hR_lt_k : R_k < 1 / ((k : ℝ) + 2) :=
        lt_of_lt_of_le hR_lt_min ((min_le_right _ _).trans (min_le_left _ _))
      have hR_lt_M : R_k < M (2 ^ N k) / 2 := by
        have hM_half : M (2 ^ N k) / 2 = (1 / 2 : ℝ) ^ (2 ^ N k + 3) := by
          dsimp only [M]
          rw [pow_succ']
          ring
        rw [hM_half]
        exact lt_of_lt_of_le hR_lt_min ((min_le_right _ _).trans (min_le_right _ _))
      have hR_lt_x : R_k < (x : ℝ) := by
        have hK_le_k : (K : ℝ) + 1 ≤ (k : ℝ) + 2 := by
          have : K ≤ k := (le_max_left K m).trans (by omega : max K m ≤ 2 * max K m)
          exact_mod_cast (by omega : K + 1 ≤ k + 2)
        have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hK_le_k
        exact hR_lt_k.trans (hdiv_le.trans_lt hK)
      let n : ℕ := 2 ^ N k
      have hn_ge_N : N k ≤ n := Nat.lt_two_pow_self.le
      have hn_ge_k : k ≤ n := (Nat.le_add_right k 2 |>.trans (hN_ge_add k)).trans hn_ge_N
      have hn_ge_m : m ≤ n := ((le_max_right K m).trans (by omega : max K m ≤ k)).trans hn_ge_k
      have hn_ge_1 : 1 ≤ n := Nat.one_le_two_pow
      have hsign : (-1 : ℝ) ^ (k + 1) = -1 := by
        rw [pow_succ, show k = 2 * max K m by rfl, pow_mul]
        norm_num
      have hcoe_Tn : (T^[n] x : ℝ) = (x : ℝ) - R_k := by
        rw [coe_iterate_fract_add α hn_ge_1 x]
        have hsum_eq : (x : ℝ) + (n : ℝ) * α = ((x : ℝ) - R_k) + (z_k : ℝ) := by
          have hn_cast : (n : ℝ) = (2 : ℝ) ^ N k := by push_cast [n]; rfl
          rw [hn_cast, heq_k, hsign]
          ring
        rw [hsum_eq, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [x.2.2, hR_pos]⟩
      have hdist_eq : dist (T^[n] x) (id x) = R_k := by
        rw [id_eq, Subtype.dist_eq, Real.dist_eq, hcoe_Tn]
        have hdiff : (x : ℝ) - R_k - (x : ℝ) = -R_k := by ring
        rw [hdiff, abs_neg, abs_of_pos hR_pos]
      refine ⟨n, hn_ge_m, ?_, ?_⟩
      · rw [hdist_eq]
        exact hR_lt_ψ
      · rw [Metric.mem_ball, hdist_eq]
        exact hR_lt_M.trans_le (half_le_targetRadius_comap_volume (hM n) (id x))
    have hstep : ∀ m : ℕ, ∃ n ≥ m,
        dist (T^[n] x) (id x) < ψ n ∧
          T^[n] x ∈ Metric.ball (id x) (targetRadius μ (M n) (id x)) := by
      rcases lt_or_ge (x : ℝ) 1 with hx1 | hx1
      · exact hstep_lt1 hx1
      · exact hstep_pos (lt_of_lt_of_le zero_lt_one hx1)
    refine ⟨?_, ?_⟩
    · rw [mem_metricRecurrenceSet_iff, Filter.frequently_atTop]
      intro m
      obtain ⟨n, hn, hψ_lt, _⟩ := hstep m
      exact ⟨n, hn, hψ_lt⟩
    · rw [mem_twistedRecurrenceSet_iff, Filter.frequently_atTop]
      intro m
      obtain ⟨n, hn, _, hball_mem⟩ := hstep m
      exact ⟨n, hn, hball_mem⟩
  have h_met_univ : metricRecurrenceSet T ψ id = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (hrec_both x).1
  have h_tw_univ : twistedRecurrenceSet T μ M id = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ (hrec_both x).2
  have hμ_met : μ (metricRecurrenceSet T ψ id) = 1 := by
    rw [h_met_univ, measure_univ]
  have hμ_tw : μ (twistedRecurrenceSet T μ M id) = 1 := by
    rw [h_tw_univ, measure_univ]
  exact ⟨α, hα_mem, hα_irr, hT_pres, h_met_univ, hμ_met, M, hM, hM_sum, h_tw_univ, hμ_tw⟩

end IrrationalRotationExample

end Papers.arxiv_2301_04736
