module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, Vladik Kreinovich, Olga Kosheleva, "Correlation-Based And-Operations
   Can Be Copulas: A Proof", arXiv:2301.05507 (v1), https://arxiv.org/abs/2301.05507v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05507.BoundaryNeg
public import Papers.arxiv_2301_05507.BoundaryPos

/-!
# Main Result: Correlation-Based And-Operations Are Copulas

This module combines Parts 5°–7° of Miralles-Dolz, Gray, Patelli, Ferson, Kreinovich, and
Kosheleva (`arXiv:2301.05507v1`) with the `ρ = 0` independence case (Part 2°) to complete
Part 8° and the main proposition: for every `ρ ∈ [-1, 1]`, the correlation-based and-operation
`corrAnd ρ` satisfies `ProbabilityTheory.IsCopula` and defines a bundled
`ProbabilityTheory.Copula` (`corrCopula ρ hρ`), proved completely under standard Lean axioms.

It also records symmetry (`swap`), survival self-duality (`survival`), exact identifications at
`ρ = -1`, `0`, `1`, and nontrivial separation witnesses from `Copula.frechetLower`,
`Copula.indep`, and `Copula.frechetUpper`.

## Main declarations

* `Papers.arxiv_2301_05507.rectVolOn_corrAnd_nonneg`: two-increasingness of `corrAnd ρ` on
  `[0, 1]²` for every `ρ ∈ [-1, 1]`.
* `Papers.arxiv_2301_05507.isCopula_corrAnd`: main proposition (`IsCopula` for `corrAnd ρ`
  whenever `ρ ∈ [-1, 1]`).
* `Papers.arxiv_2301_05507.corrCopula`, `Papers.arxiv_2301_05507.corrCopula_apply`:
  bundled `ProbabilityTheory.Copula` for the correlation-based and-operation.
* `Papers.arxiv_2301_05507.swap_corrCopula`,
  `Papers.arxiv_2301_05507.survival_corrCopula`,
  `Papers.arxiv_2301_05507.corrCopula_zero`,
  `Papers.arxiv_2301_05507.corrCopula_one`,
  `Papers.arxiv_2301_05507.corrCopula_neg_one`: structural dualities and boundary
  identifications.
* `Papers.arxiv_2301_05507.exists_corrCopula_distinct`: non-vacuity witness separating
  `corrCopula` at interior correlation values from `frechetLower`, `indep`, and `frechetUpper`.

## Source correspondence

* Section 2, Proposition and Part 8° (`main.tex:55,541`, `arXiv:2301.05507v1`):
  `Papers.arxiv_2301_05507.rectVolOn_corrAnd_nonneg`,
  `Papers.arxiv_2301_05507.isCopula_corrAnd`, `Papers.arxiv_2301_05507.corrCopula`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2301_05507

open ProbabilityTheory

/-! ### 1. Part 8° and the Main Proposition -/

/-- Part 8° (`main.tex:541`): for every `ρ ∈ [-1, 1]`, `corrAnd ρ` is two-increasing on all of
`[0, 1]²`. -/
theorem rectVolOn_corrAnd_nonneg {ρ a₁ a₂ b₁ b₂ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha : a₁ ≤ a₂) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) 1) (hb : b₁ ≤ b₂) (hb₂ : b₂ ∈ Icc (0 : ℝ) 1) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · exact rectVolOn_corrAnd_nonneg_of_neg hρ.1 hneg ha₁ ha ha₂ hb₁ hb hb₂
  · rw [rectVolOn_def,
      corrAnd_eq_indep ha₂ hb₂, corrAnd_eq_indep ha₂ hb₁,
      corrAnd_eq_indep ha₁ hb₂, corrAnd_eq_indep ha₁ hb₁]
    have hfac : a₂ * b₂ - a₂ * b₁ - a₁ * b₂ + a₁ * b₁ = (a₂ - a₁) * (b₂ - b₁) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  · exact rectVolOn_corrAnd_nonneg_of_pos hpos hρ.2 ha₁ ha ha₂ hb₁ hb hb₂

/-- Main Proposition (`main.tex:55`, `arXiv:2301.05507v1`): for every `ρ ∈ [-1, 1]`, the
correlation-based and-operation `corrAnd ρ` restricted to `unitInterval` is a bivariate
copula. -/
theorem isCopula_corrAnd {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    IsCopula (fun u v : unitInterval ↦ corrAnd ρ u v) := by
  refine isCopula_iff_rectVolOn.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u; exact corrAnd_zero_right ρ u.2
  · intro v; exact corrAnd_zero_left ρ v.2
  · intro u; exact corrAnd_one_right ρ u.2
  · intro v; exact corrAnd_one_left ρ v.2
  · intro u₁ u₂ v₁ v₂ hu hv
    simpa only [rectVolOn_def] using
      rectVolOn_corrAnd_nonneg hρ u₁.2 hu u₂.2 v₁.2 hv v₂.2

/-- The **correlation-based copula** `C_ρ : ProbabilityTheory.Copula` constructed from
`corrAnd ρ` for `ρ ∈ [-1, 1]`. -/
def corrCopula (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) : Copula :=
  Copula.ofIsCopula (fun u v : unitInterval ↦ corrAnd ρ u v) (isCopula_corrAnd hρ)

/-- Definitional unfolding of `corrCopula`. -/
theorem corrCopula_def (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    corrCopula ρ hρ =
      Copula.ofIsCopula (fun u v : unitInterval ↦ corrAnd ρ u v) (isCopula_corrAnd hρ) := (rfl)

/-- Pointwise evaluation of `corrCopula`. -/
@[simp, grind =] theorem corrCopula_apply (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (u v : unitInterval) :
    corrCopula ρ hρ u v = corrAnd ρ u v := by
  rw [corrCopula_def, Copula.ofIsCopula_apply]

/-! ### 2. Structural Dualities, Special Cases, and Non-Vacuity Witnesses -/

/-- Every correlation-based copula is symmetric under coordinate transposition. -/
@[simp] theorem swap_corrCopula (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (corrCopula ρ hρ).swap = corrCopula ρ hρ := by
  ext u v
  simp only [Copula.swap_apply, corrCopula_apply]
  exact corrAnd_comm ρ v u

private lemma rawCorrAnd_symm_eq (ρ a b : ℝ) :
    rawCorrAnd ρ (1 - a) (1 - b) = (1 - a - b) + rawCorrAnd ρ a b := by
  rw [rawCorrAnd_def, rawCorrAnd_def]
  have hprod : (1 - a) * (1 - (1 - a)) * (1 - b) * (1 - (1 - b)) =
      a * (1 - a) * b * (1 - b) := by ring
  rw [hprod]
  ring

private lemma corrAnd_symm_eq (ρ : ℝ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    corrAnd ρ (1 - a) (1 - b) = (1 - a - b) + corrAnd ρ a b := by
  have ha' : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, by linarith [ha.1]⟩
  have hb' : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb.2, by linarith [hb.1]⟩
  rw [corrAnd_def, corrAnd_def,
    truncOp_eq_min_max (frechetLower_le_frechetUpper ha' hb'),
    truncOp_eq_min_max (frechetLower_le_frechetUpper ha hb),
    rawCorrAnd_symm_eq]
  have hlo : max ((1 - a) + (1 - b) - 1) 0 = (1 - a - b) + max (a + b - 1) 0 := by
    rcases le_total (a + b) 1 with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hhi : min (1 - a) (1 - b) = (1 - a - b) + min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_right (by linarith), min_eq_left h]; ring
    · rw [min_eq_left (by linarith), min_eq_right h]; ring
  rw [hlo, hhi]
  simp only [add_max, add_min]

/-- Every correlation-based copula is self-dual with respect to survival duality. -/
@[simp] theorem survival_corrCopula (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (corrCopula ρ hρ).survival = corrCopula ρ hρ := by
  ext u v
  simp only [Copula.survival_apply, corrCopula_apply, unitInterval.coe_symm_eq]
  rw [corrAnd_symm_eq ρ u.2 v.2]
  ring

/-- At `ρ = 0`, `corrCopula` recovers the independence copula `Copula.indep`. -/
@[simp] theorem corrCopula_zero (h : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    corrCopula 0 h = Copula.indep := by
  ext u v
  rw [corrCopula_apply, Copula.indep_apply]
  exact corrAnd_eq_indep u.2 v.2

/-- At `ρ = 1`, `corrCopula` recovers the Fréchet–Hoeffding upper-bound copula
`Copula.frechetUpper`. -/
@[simp] theorem corrCopula_one (h : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    corrCopula 1 h = Copula.frechetUpper := by
  ext u v
  rw [corrCopula_apply, Copula.frechetUpper_apply]
  exact corrAnd_eq_frechetUpper u.2 v.2

/-- At `ρ = -1`, `corrCopula` recovers the Fréchet–Hoeffding lower-bound copula
`Copula.frechetLower`. -/
@[simp] theorem corrCopula_neg_one (h : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) :
    corrCopula (-1) h = Copula.frechetLower := by
  ext u v
  rw [corrCopula_apply, Copula.frechetLower_apply]
  exact corrAnd_eq_frechetLower u.2 v.2

/-- Non-vacuity and nontriviality witness: at `ρ = 1 / 2`, `corrCopula` is distinct from all
three canonical copulas `Copula.frechetLower`, `Copula.indep`, and `Copula.frechetUpper`. -/
theorem exists_corrCopula_distinct :
    ∃ (ρ : ℝ) (hρ : ρ ∈ Icc (-1 : ℝ) 1),
      corrCopula ρ hρ ≠ Copula.frechetLower ∧
      corrCopula ρ hρ ≠ Copula.indep ∧
      corrCopula ρ hρ ≠ Copula.frechetUpper := by
  have h12 : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨1 / 2, h12, ?_⟩
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval : corrCopula (1 / 2) h12 p p = 3 / 8 := by
    rw [corrCopula_apply, corrAnd_def, rawCorrAnd_def]
    have hsq : (p : ℝ) * (1 - p) * p * (1 - p) = (1 / 4 : ℝ) ^ 2 := by
      change (1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2) * (1 - 1 / 2) = (1 / 4 : ℝ) ^ 2
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    have hraw : (p : ℝ) * p + 1 / 2 * (1 / 4 : ℝ) = 3 / 8 := by
      change (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * (1 / 4) = 3 / 8
      norm_num
    rw [hraw, truncOp_of_mem]
    · change max ((1 / 2 : ℝ) + 1 / 2 - 1) 0 ≤ 3 / 8; norm_num
    · change (3 / 8 : ℝ) ≤ min (1 / 2) (1 / 2); norm_num
  refine ⟨?_, ?_, ?_⟩ <;> intro heq
  · have := congrArg (fun C : Copula ↦ C p p) heq
    rw [hval, Copula.frechetLower_apply] at this
    change (3 / 8 : ℝ) = max ((1 / 2 : ℝ) + 1 / 2 - 1) 0 at this
    norm_num at this
  · have := congrArg (fun C : Copula ↦ C p p) heq
    rw [hval, Copula.indep_apply] at this
    change (3 / 8 : ℝ) = (1 / 2 : ℝ) * (1 / 2) at this
    norm_num at this
  · have := congrArg (fun C : Copula ↦ C p p) heq
    rw [hval, Copula.frechetUpper_apply] at this
    change (3 / 8 : ℝ) = min (1 / 2 : ℝ) (1 / 2) at this
    norm_num at this

end Papers.arxiv_2301_05507
