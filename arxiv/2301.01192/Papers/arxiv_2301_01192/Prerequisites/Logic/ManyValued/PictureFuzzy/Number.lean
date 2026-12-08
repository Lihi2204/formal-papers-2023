/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lantian Liu, Xinxing Wu, Guanrong Chen,
   "Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and
   Applications to Multi-Criteria Decision Making", arXiv:2301.01192 (v1),
   https://arxiv.org/abs/2301.01192, DOI: https://doi.org/10.1109/TFUZZ.2023.3234589. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.PictureFuzzy.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Picture Fuzzy Numbers, Wu Linear Order, and Picture Fuzzy Set Bridges

This module develops the foundational theory of picture fuzzy numbers (PFNs), the Wu et al.
score, accuracy functions, and total linear order, the Cuong--Kreinovich componentwise partial
order, and pointwise bridges to `PictureFuzzy.PFS` (from
`PaperLib.Logic.ManyValued.PictureFuzzy.Basic`):

1. **Picture fuzzy numbers** (`PictureFuzzy.PFN`): triples `(μ, η, ν)` of positive, neutral, and
   negative membership degrees in `[0, 1]` satisfying `μ + η + ν ≤ 1`, together with the refusal
   degree `PFN.refusal`, `unitInterval` projections, the involutive complement `PFN.compl`,
   canonical extremes `PFN.zero` and `PFN.one`, the intuitionistic predicate
   `PFN.IsIntuitionistic`, and the interior locus `PFN.IsInterior`.
2. **Bridges with `PictureFuzzy.PFS`**: involutive complement `PFS.compl`, pointwise evaluation
   and packaging `PFS.toPFN`, `PFS.ofFun`, the canonical bijection `PFS.equivFunPFN`, complement
   and refusal compatibility of `PFS.ofAIFS`, and characterization of the image of `PFS.ofAIFS`
   as the zero-neutrality locus `PFS.IsIntuitionistic`.
3. **Score, accuracy, and Wu linear order** (`PFN.score`, `PFN.acc₁`, `PFN.acc₂`, `PFN.wuLT`,
   `PFN.wuLE`, `PFN.WuOrder`): identification via `(score, acc₁, acc₂)`, equivalence of `wuLE` and
   `wuLT` with the lexicographic order on `Lex (ℝ × Lex (ℝ × ℝ))`, full linear-order laws, least
   and greatest elements `PFN.zero` and `PFN.one`, and the `LinearOrder` / `BoundedOrder` wrapper
   `PFN.WuOrder`.
4. **Componentwise partial order** (`PFN.compLE`): Cuong--Kreinovich coordinatewise ordering
   `α.μ ≤ β.μ ∧ α.η ≤ β.η ∧ β.ν ≤ α.ν`, partial-order laws, and refinement into `PFN.wuLE`.

All results are proved from standard Lean axioms.

## Main definitions

- `PictureFuzzy.PFN`, `PictureFuzzy.PFN.μUnit` (`μUnit_def`), `PictureFuzzy.PFN.ηUnit`
  (`ηUnit_def`), `PictureFuzzy.PFN.νUnit` (`νUnit_def`), `PictureFuzzy.PFN.ηAddνUnit`
  (`ηAddνUnit_def`), `PictureFuzzy.PFN.ηAddμUnit` (`ηAddμUnit_def`), `PictureFuzzy.PFN.refusal`,
  `PictureFuzzy.PFN.compl`, `PictureFuzzy.PFN.zero`, `PictureFuzzy.PFN.one`,
  `PictureFuzzy.PFN.IsIntuitionistic`, `PictureFuzzy.PFN.IsInterior`.
- `PictureFuzzy.PFS.compl`, `PictureFuzzy.PFS.toPFN`, `PictureFuzzy.PFS.ofFun`,
  `PictureFuzzy.PFS.equivFunPFN`, `PictureFuzzy.PFS.IsIntuitionistic`.
- `PictureFuzzy.PFN.score`, `PictureFuzzy.PFN.acc₁` (`acc₁_def`), `PictureFuzzy.PFN.acc₂`
  (`acc₂_def`), `PictureFuzzy.PFN.wuLT`, `PictureFuzzy.PFN.wuLE`, `PictureFuzzy.PFN.WuOrder`,
  `PictureFuzzy.PFN.toWuOrder`, `PictureFuzzy.PFN.ofWuOrder`, `PictureFuzzy.PFN.equivWuOrder`.
- `PictureFuzzy.PFN.compLE`.

## Main results

- `PictureFuzzy.PFN.μ_le_one`, `PictureFuzzy.PFN.η_le_one`, `PictureFuzzy.PFN.ν_le_one`,
  `PictureFuzzy.PFN.refusal_nonneg`, `PictureFuzzy.PFN.refusal_le_one`,
  `PictureFuzzy.PFN.sum_add_refusal`, `PictureFuzzy.PFN.compl_compl`,
  `PictureFuzzy.PFN.refusal_compl`.
- `PictureFuzzy.PFS.ofAIFS_compl`, `PictureFuzzy.PFS.refusal_ofAIFS`,
  `PictureFuzzy.PFS.exists_ofAIFS_eq_iff`, `PictureFuzzy.PFS.range_ofAIFS`.
- `PictureFuzzy.PFN.ext_of_score_acc`, `PictureFuzzy.PFN.wuLE_iff_lex`,
  `PictureFuzzy.PFN.wuLT_iff_lex`, `PictureFuzzy.PFN.zero_wuLE`, `PictureFuzzy.PFN.wuLE_one`,
  `PictureFuzzy.PFN.WuOrder.instLinearOrder`, `PictureFuzzy.PFN.WuOrder.instBoundedOrder`.
- `PictureFuzzy.PFN.compLE_refl`, `PictureFuzzy.PFN.compLE_trans`,
  `PictureFuzzy.PFN.compLE_antisymm`, `PictureFuzzy.PFN.compLE_imp_wuLE`.

## References

- S. Khan, S. Abdullah, L. Abdullah, and S. Ashraf, *Logarithmic Aggregation Operators of Picture
  Fuzzy Numbers for Multi-Attribute Decision Making Problems*, Mathematics (2019),
  `doi:10.3390/math7070608`.
- P. Singh, *Correlation coefficients for picture fuzzy sets*, Journal of Intelligent & Fuzzy
  Systems (2015), `doi:10.3233/ifs-141338`.
- G. Wei, *Some similarity measures for picture fuzzy sets and their applications*, Iranian Journal
  of Fuzzy Systems (2018), `doi:10.22111/ijfs.2018.3579`.
- L. H. Sơn, P. Van Viet, and P. Van Hai, *Picture inference system: a new fuzzy inference system
  on picture fuzzy set*, Applied Intelligence (2016), `doi:10.1007/s10489-016-0856-1`.
-/

public section

namespace PictureFuzzy

/-- A picture fuzzy number (PFN) consisting of positive (`μ`), neutral (`η`), and negative (`ν`)
membership degrees in `ℝ` satisfying nonnegativity and `μ + η + ν ≤ 1`. -/
@[ext]
structure PFN where
  /-- Degree of positive membership `μ ∈ [0, 1]`. -/
  μ : ℝ
  /-- Degree of neutral membership `η ∈ [0, 1]`. -/
  η : ℝ
  /-- Degree of negative membership `ν ∈ [0, 1]`. -/
  ν : ℝ
  /-- Positive membership is nonnegative. -/
  μ_nonneg : 0 ≤ μ
  /-- Neutral membership is nonnegative. -/
  η_nonneg : 0 ≤ η
  /-- Negative membership is nonnegative. -/
  ν_nonneg : 0 ≤ ν
  /-- Sum of positive, neutral, and negative memberships is at most `1`. -/
  sum_le_one : μ + η + ν ≤ 1

namespace PFN

/-! ### Basic bounds and unit-interval projections -/

/-- The positive membership degree of a PFN is at most `1`. -/
theorem μ_le_one (α : PFN) : α.μ ≤ 1 := by linarith [α.η_nonneg, α.ν_nonneg, α.sum_le_one]

/-- The neutral membership degree of a PFN is at most `1`. -/
theorem η_le_one (α : PFN) : α.η ≤ 1 := by linarith [α.μ_nonneg, α.ν_nonneg, α.sum_le_one]

/-- The negative membership degree of a PFN is at most `1`. -/
theorem ν_le_one (α : PFN) : α.ν ≤ 1 := by linarith [α.μ_nonneg, α.η_nonneg, α.sum_le_one]

/-- The positive membership degree of a PFN lies in `[0, 1]`. -/
theorem μ_mem_Icc (α : PFN) : α.μ ∈ Set.Icc (0 : ℝ) 1 := ⟨α.μ_nonneg, α.μ_le_one⟩

/-- The neutral membership degree of a PFN lies in `[0, 1]`. -/
theorem η_mem_Icc (α : PFN) : α.η ∈ Set.Icc (0 : ℝ) 1 := ⟨α.η_nonneg, α.η_le_one⟩

/-- The negative membership degree of a PFN lies in `[0, 1]`. -/
theorem ν_mem_Icc (α : PFN) : α.ν ∈ Set.Icc (0 : ℝ) 1 := ⟨α.ν_nonneg, α.ν_le_one⟩

/-- The sum `η + ν` of neutral and negative degrees is nonnegative. -/
theorem η_add_ν_nonneg (α : PFN) : 0 ≤ α.η + α.ν := add_nonneg α.η_nonneg α.ν_nonneg

/-- The sum `η + ν` of neutral and negative degrees is at most `1`. -/
theorem η_add_ν_le_one (α : PFN) : α.η + α.ν ≤ 1 := by linarith [α.μ_nonneg, α.sum_le_one]

/-- The sum `η + μ` of neutral and positive degrees is nonnegative. -/
theorem η_add_μ_nonneg (α : PFN) : 0 ≤ α.η + α.μ := add_nonneg α.η_nonneg α.μ_nonneg

/-- The sum `η + μ` of neutral and positive degrees is at most `1`. -/
theorem η_add_μ_le_one (α : PFN) : α.η + α.μ ≤ 1 := by linarith [α.ν_nonneg, α.sum_le_one]

/-- The positive membership degree `μ` packaged as an element of `unitInterval`. -/
def μUnit (α : PFN) : unitInterval := ⟨α.μ, α.μ_mem_Icc⟩

/-- Definitional unfolding of `PFN.μUnit`. -/
lemma μUnit_def : μUnit = fun α ↦ ⟨α.μ, α.μ_mem_Icc⟩ := by rfl

/-- Coercion of `α.μUnit` to `ℝ` equals `α.μ`. -/
@[simp, grind =] lemma coe_μUnit (α : PFN) : (α.μUnit : ℝ) = α.μ := by rfl

/-- The neutral membership degree `η` packaged as an element of `unitInterval`. -/
def ηUnit (α : PFN) : unitInterval := ⟨α.η, α.η_mem_Icc⟩

/-- Definitional unfolding of `PFN.ηUnit`. -/
lemma ηUnit_def : ηUnit = fun α ↦ ⟨α.η, α.η_mem_Icc⟩ := by rfl

/-- Coercion of `α.ηUnit` to `ℝ` equals `α.η`. -/
@[simp, grind =] lemma coe_ηUnit (α : PFN) : (α.ηUnit : ℝ) = α.η := by rfl

/-- The negative membership degree `ν` packaged as an element of `unitInterval`. -/
def νUnit (α : PFN) : unitInterval := ⟨α.ν, α.ν_mem_Icc⟩

/-- Definitional unfolding of `PFN.νUnit`. -/
lemma νUnit_def : νUnit = fun α ↦ ⟨α.ν, α.ν_mem_Icc⟩ := by rfl

/-- Coercion of `α.νUnit` to `ℝ` equals `α.ν`. -/
@[simp, grind =] lemma coe_νUnit (α : PFN) : (α.νUnit : ℝ) = α.ν := by rfl

/-- The sum `η + ν` packaged as an element of `unitInterval`. -/
def ηAddνUnit (α : PFN) : unitInterval := ⟨α.η + α.ν, α.η_add_ν_nonneg, α.η_add_ν_le_one⟩

/-- Definitional unfolding of `PFN.ηAddνUnit`. -/
lemma ηAddνUnit_def :
    ηAddνUnit = fun α ↦ ⟨α.η + α.ν, α.η_add_ν_nonneg, α.η_add_ν_le_one⟩ := by rfl

/-- Coercion of `α.ηAddνUnit` to `ℝ` equals `α.η + α.ν`. -/
@[simp, grind =] lemma coe_ηAddνUnit (α : PFN) : (α.ηAddνUnit : ℝ) = α.η + α.ν := by rfl

/-- The sum `η + μ` packaged as an element of `unitInterval`. -/
def ηAddμUnit (α : PFN) : unitInterval := ⟨α.η + α.μ, α.η_add_μ_nonneg, α.η_add_μ_le_one⟩

/-- Definitional unfolding of `PFN.ηAddμUnit`. -/
lemma ηAddμUnit_def :
    ηAddμUnit = fun α ↦ ⟨α.η + α.μ, α.η_add_μ_nonneg, α.η_add_μ_le_one⟩ := by rfl

/-- Coercion of `α.ηAddμUnit` to `ℝ` equals `α.η + α.μ`. -/
@[simp, grind =] lemma coe_ηAddμUnit (α : PFN) : (α.ηAddμUnit : ℝ) = α.η + α.μ := by rfl

/-- In `unitInterval`, `ν` is at most `η + ν`. -/
theorem νUnit_le_ηAddνUnit (α : PFN) : α.νUnit ≤ α.ηAddνUnit := by
  change (α.νUnit : ℝ) ≤ α.ηAddνUnit
  rw [coe_νUnit, coe_ηAddνUnit]
  linarith [α.η_nonneg]

/-- In `unitInterval`, `η + ν` is at most `1 - μ = unitInterval.symm μUnit`. -/
theorem ηAddνUnit_le_symm_μUnit (α : PFN) : α.ηAddνUnit ≤ unitInterval.symm α.μUnit := by
  change (α.ηAddνUnit : ℝ) ≤ (unitInterval.symm α.μUnit : ℝ)
  rw [coe_ηAddνUnit, unitInterval.coe_symm_eq, coe_μUnit]
  linarith [α.sum_le_one]

/-- In `unitInterval`, `μ` is at most `η + μ`. -/
theorem μUnit_le_ηAddμUnit (α : PFN) : α.μUnit ≤ α.ηAddμUnit := by
  change (α.μUnit : ℝ) ≤ α.ηAddμUnit
  rw [coe_μUnit, coe_ηAddμUnit]
  linarith [α.η_nonneg]

/-- In `unitInterval`, `η + μ` is at most `1 - ν = unitInterval.symm νUnit`. -/
theorem ηAddμUnit_le_symm_νUnit (α : PFN) : α.ηAddμUnit ≤ unitInterval.symm α.νUnit := by
  change (α.ηAddμUnit : ℝ) ≤ (unitInterval.symm α.νUnit : ℝ)
  rw [coe_ηAddμUnit, unitInterval.coe_symm_eq, coe_νUnit]
  linarith [α.sum_le_one]

/-! ### Refusal, complement, canonical constants, and predicates -/

/-- The refusal degree `ρ = 1 - (μ + η + ν)` of a picture fuzzy number. -/
def refusal (α : PFN) : ℝ := 1 - (α.μ + α.η + α.ν)

/-- Definitional unfolding of `PFN.refusal`. -/
lemma refusal_def : refusal = fun α ↦ 1 - (α.μ + α.η + α.ν) := by rfl

/-- Evaluation of `PFN.refusal`. -/
@[simp, grind =] lemma refusal_apply (α : PFN) : α.refusal = 1 - (α.μ + α.η + α.ν) := by rfl

/-- The refusal degree of a PFN is nonnegative. -/
theorem refusal_nonneg (α : PFN) : 0 ≤ α.refusal := by rw [refusal_apply]; linarith [α.sum_le_one]

/-- The refusal degree of a PFN is at most `1`. -/
theorem refusal_le_one (α : PFN) : α.refusal ≤ 1 := by
  rw [refusal_apply]; linarith [α.μ_nonneg, α.η_nonneg, α.ν_nonneg]

/-- The refusal degree of a PFN lies in `[0, 1]`. -/
theorem refusal_mem_Icc (α : PFN) : α.refusal ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.refusal_nonneg, α.refusal_le_one⟩

/-- Positive, neutral, negative, and refusal degrees sum to `1`. -/
theorem sum_add_refusal (α : PFN) : α.μ + α.η + α.ν + α.refusal = 1 := by
  rw [refusal_apply]; ring

/-- The standard picture fuzzy complement swapping positive and negative degrees. -/
def compl (α : PFN) : PFN where
  μ := α.ν
  η := α.η
  ν := α.μ
  μ_nonneg := α.ν_nonneg
  η_nonneg := α.η_nonneg
  ν_nonneg := α.μ_nonneg
  sum_le_one := by linarith [α.sum_le_one]

/-- Definitional unfolding of `PFN.compl`. -/
lemma compl_def : compl = fun α ↦
    { μ := α.ν, η := α.η, ν := α.μ, μ_nonneg := α.ν_nonneg,
      η_nonneg := α.η_nonneg, ν_nonneg := α.μ_nonneg,
      sum_le_one := by linarith [α.sum_le_one] } := by rfl

/-- Positive degree of `α.compl` equals `α.ν`. -/
@[simp, grind =] lemma compl_μ (α : PFN) : α.compl.μ = α.ν := by rfl

/-- Neutral degree of `α.compl` equals `α.η`. -/
@[simp, grind =] lemma compl_η (α : PFN) : α.compl.η = α.η := by rfl

/-- Negative degree of `α.compl` equals `α.μ`. -/
@[simp, grind =] lemma compl_ν (α : PFN) : α.compl.ν = α.μ := by rfl

/-- Picture fuzzy complement is an involution on `PFN`. -/
@[simp, grind =] theorem compl_compl (α : PFN) : α.compl.compl = α := by ext <;> simp

/-- Complement preserves the refusal degree. -/
theorem refusal_compl (α : PFN) : α.compl.refusal = α.refusal := by
  simp only [refusal_apply, compl_μ, compl_η, compl_ν]; ring

/-- The least PFN `(0, 0, 1)`. -/
def zero : PFN where
  μ := 0
  η := 0
  ν := 1
  μ_nonneg := le_rfl
  η_nonneg := le_rfl
  ν_nonneg := zero_le_one
  sum_le_one := by norm_num

/-- Definitional unfolding of `PFN.zero`. -/
lemma zero_def : zero =
    { μ := 0, η := 0, ν := 1, μ_nonneg := le_rfl, η_nonneg := le_rfl,
      ν_nonneg := zero_le_one, sum_le_one := by norm_num } := by rfl

/-- Positive degree of `PFN.zero` is `0`. -/
@[simp, grind =] lemma zero_μ : zero.μ = 0 := by rfl

/-- Neutral degree of `PFN.zero` is `0`. -/
@[simp, grind =] lemma zero_η : zero.η = 0 := by rfl

/-- Negative degree of `PFN.zero` is `1`. -/
@[simp, grind =] lemma zero_ν : zero.ν = 1 := by rfl

/-- Refusal degree of `PFN.zero` is `0`. -/
lemma refusal_zero : zero.refusal = 0 := by norm_num [refusal_apply]

/-- The greatest PFN `(1, 0, 0)`. -/
def one : PFN where
  μ := 1
  η := 0
  ν := 0
  μ_nonneg := zero_le_one
  η_nonneg := le_rfl
  ν_nonneg := le_rfl
  sum_le_one := by norm_num

/-- Definitional unfolding of `PFN.one`. -/
lemma one_def : one =
    { μ := 1, η := 0, ν := 0, μ_nonneg := zero_le_one, η_nonneg := le_rfl,
      ν_nonneg := le_rfl, sum_le_one := by norm_num } := by rfl

/-- Positive degree of `PFN.one` is `1`. -/
@[simp, grind =] lemma one_μ : one.μ = 1 := by rfl

/-- Neutral degree of `PFN.one` is `0`. -/
@[simp, grind =] lemma one_η : one.η = 0 := by rfl

/-- Negative degree of `PFN.one` is `0`. -/
@[simp, grind =] lemma one_ν : one.ν = 0 := by rfl

/-- Refusal degree of `PFN.one` is `0`. -/
lemma refusal_one : one.refusal = 0 := by norm_num [refusal_apply]

/-- Complement maps `PFN.zero` to `PFN.one`. -/
@[simp, grind =] theorem compl_zero : zero.compl = one := by ext <;> simp

/-- Complement maps `PFN.one` to `PFN.zero`. -/
@[simp, grind =] theorem compl_one : one.compl = zero := by ext <;> simp

instance instInhabited : Inhabited PFN := ⟨zero⟩

instance instNontrivial : Nontrivial PFN :=
  ⟨⟨zero, one, fun h ↦ by
    have hμ := congr_arg PFN.μ h
    norm_num at hμ⟩⟩

/-- Predicate identifying PFNs with zero neutral membership (`η = 0`), i.e., Atanassov
intuitionistic fuzzy numbers. -/
def IsIntuitionistic (α : PFN) : Prop := α.η = 0

/-- Definitional unfolding of `PFN.IsIntuitionistic`. -/
lemma isIntuitionistic_def : IsIntuitionistic = fun α : PFN ↦ α.η = 0 := by rfl

/-- Unfolding characterization of `PFN.IsIntuitionistic`. -/
@[simp, grind =] lemma isIntuitionistic_iff {α : PFN} : α.IsIntuitionistic ↔ α.η = 0 := by rfl

/-- `PFN.zero` is intuitionistic. -/
theorem isIntuitionistic_zero : zero.IsIntuitionistic := by rw [isIntuitionistic_iff, zero_η]

/-- `PFN.one` is intuitionistic. -/
theorem isIntuitionistic_one : one.IsIntuitionistic := by rw [isIntuitionistic_iff, one_η]

/-- Complement preserves `IsIntuitionistic`. -/
theorem isIntuitionistic_compl_iff {α : PFN} :
    α.compl.IsIntuitionistic ↔ α.IsIntuitionistic := by rfl

/-- Predicate identifying interior PFNs with strictly positive `μ` and `ν`. -/
def IsInterior (α : PFN) : Prop := 0 < α.μ ∧ 0 < α.ν

/-- Definitional unfolding of `PFN.IsInterior`. -/
lemma isInterior_def : IsInterior = fun α : PFN ↦ 0 < α.μ ∧ 0 < α.ν := by rfl

/-- Unfolding characterization of `PFN.IsInterior`. -/
@[simp, grind =] lemma isInterior_iff {α : PFN} : α.IsInterior ↔ 0 < α.μ ∧ 0 < α.ν := by rfl

/-- Equivalent characterization of `PFN.IsInterior` including `α.μ + α.η < 1`. -/
theorem isInterior_iff_pos_and_sum_lt_one {α : PFN} :
    α.IsInterior ↔ 0 < α.μ ∧ 0 < α.ν ∧ α.μ + α.η < 1 := by
  rw [isInterior_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2, by linarith [α.sum_le_one]⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩

namespace IsInterior

/-- Positive membership of an interior PFN is strictly positive. -/
theorem μ_pos {α : PFN} (h : α.IsInterior) : 0 < α.μ := h.1

/-- Negative membership of an interior PFN is strictly positive. -/
theorem ν_pos {α : PFN} (h : α.IsInterior) : 0 < α.ν := h.2

/-- Positive membership of an interior PFN is strictly less than `1`. -/
theorem μ_lt_one {α : PFN} (h : α.IsInterior) : α.μ < 1 := by
  linarith [α.η_nonneg, α.sum_le_one, h.ν_pos]

/-- Negative membership of an interior PFN is strictly less than `1`. -/
theorem ν_lt_one {α : PFN} (h : α.IsInterior) : α.ν < 1 := by
  linarith [α.η_nonneg, α.sum_le_one, h.μ_pos]

/-- Neutral membership of an interior PFN is strictly less than `1`. -/
theorem η_lt_one {α : PFN} (h : α.IsInterior) : α.η < 1 := by
  linarith [α.sum_le_one, h.μ_pos, h.ν_pos]

/-- The sum `μ + η` of an interior PFN is strictly positive. -/
theorem μ_add_η_pos {α : PFN} (h : α.IsInterior) : 0 < α.μ + α.η := by
  linarith [α.η_nonneg, h.μ_pos]

/-- The sum `μ + η` of an interior PFN is strictly less than `1`. -/
theorem μ_add_η_lt_one {α : PFN} (h : α.IsInterior) : α.μ + α.η < 1 := by
  linarith [α.sum_le_one, h.ν_pos]

/-- The sum `η + ν` of an interior PFN is strictly positive. -/
theorem η_add_ν_pos {α : PFN} (h : α.IsInterior) : 0 < α.η + α.ν := by
  linarith [α.η_nonneg, h.ν_pos]

/-- The sum `η + ν` of an interior PFN is strictly less than `1`. -/
theorem η_add_ν_lt_one {α : PFN} (h : α.IsInterior) : α.η + α.ν < 1 := by
  linarith [α.sum_le_one, h.μ_pos]

/-- For an interior PFN, `1 - μ` is strictly positive. -/
theorem one_sub_μ_pos {α : PFN} (h : α.IsInterior) : 0 < 1 - α.μ := sub_pos.mpr h.μ_lt_one

/-- For an interior PFN, `1 - ν` is strictly positive. -/
theorem one_sub_ν_pos {α : PFN} (h : α.IsInterior) : 0 < 1 - α.ν := sub_pos.mpr h.ν_lt_one

/-- Complement preserves `IsInterior`. -/
theorem compl {α : PFN} (h : α.IsInterior) : α.compl.IsInterior := by
  rw [isInterior_iff, compl_μ, compl_ν]
  exact ⟨h.ν_pos, h.μ_pos⟩

end IsInterior

/-- There exists an interior PFN (witnessed by `(1/3, 1/3, 1/3)`). -/
theorem exists_isInterior : ∃ α : PFN, α.IsInterior := by
  refine ⟨⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  norm_num [isInterior_iff]

/-- `PFN.zero` is not interior. -/
theorem not_isInterior_zero : ¬ zero.IsInterior := by norm_num [isInterior_iff]

/-- `PFN.one` is not interior. -/
theorem not_isInterior_one : ¬ one.IsInterior := by norm_num [isInterior_iff]

end PFN

/-! ### Pointwise Bridges with Picture Fuzzy Sets -/

namespace PFS

variable {X : Type*}

/-- The standard picture fuzzy complement `Pᶜ` swapping positive and negative grades. -/
def compl (P : PFS X) : PFS X where
  pos := P.neg
  neu := P.neu
  neg := P.pos
  pos_nonneg := P.neg_nonneg
  neu_nonneg := P.neu_nonneg
  neg_nonneg := P.pos_nonneg
  pos_add_neu_add_neg_le_one x := by linarith [P.pos_add_neu_add_neg_le_one x]

/-- Definitional unfolding of `PFS.compl`. -/
lemma compl_def : compl = fun (P : PFS X) ↦
    { pos := P.neg, neu := P.neu, neg := P.pos, pos_nonneg := P.neg_nonneg,
      neu_nonneg := P.neu_nonneg, neg_nonneg := P.pos_nonneg,
      pos_add_neu_add_neg_le_one := fun x ↦ by linarith [P.pos_add_neu_add_neg_le_one x] } := by rfl

/-- Positive membership grade of `P.compl` equals `P.neg`. -/
@[simp, grind =] lemma compl_pos (P : PFS X) (x : X) : P.compl.pos x = P.neg x := by rfl

/-- Neutral membership grade of `P.compl` equals `P.neu`. -/
@[simp, grind =] lemma compl_neu (P : PFS X) (x : X) : P.compl.neu x = P.neu x := by rfl

/-- Negative membership grade of `P.compl` equals `P.pos`. -/
@[simp, grind =] lemma compl_neg (P : PFS X) (x : X) : P.compl.neg x = P.pos x := by rfl

/-- Picture fuzzy complement is an involution on `PFS X`. -/
@[simp, grind =] theorem compl_compl (P : PFS X) : P.compl.compl = P := by ext x <;> simp

/-- Picture fuzzy complement preserves refusal pointwise. -/
theorem refusal_compl (P : PFS X) (x : X) : P.compl.refusal x = P.refusal x := by
  simp only [refusal_apply, compl_pos, compl_neu, compl_neg]; ring

/-- Evaluate a picture fuzzy set `P : PFS X` at `x : X` as a `PFN`. -/
def toPFN (P : PFS X) (x : X) : PFN where
  μ := P.pos x
  η := P.neu x
  ν := P.neg x
  μ_nonneg := P.pos_nonneg x
  η_nonneg := P.neu_nonneg x
  ν_nonneg := P.neg_nonneg x
  sum_le_one := P.pos_add_neu_add_neg_le_one x

/-- Definitional unfolding of `PFS.toPFN`. -/
lemma toPFN_def : toPFN = fun (P : PFS X) x ↦
    { μ := P.pos x, η := P.neu x, ν := P.neg x, μ_nonneg := P.pos_nonneg x,
      η_nonneg := P.neu_nonneg x, ν_nonneg := P.neg_nonneg x,
      sum_le_one := P.pos_add_neu_add_neg_le_one x } := by rfl

/-- The `μ` coordinate of `P.toPFN x` is `P.pos x`. -/
@[simp, grind =] lemma toPFN_μ (P : PFS X) (x : X) : (P.toPFN x).μ = P.pos x := by rfl

/-- The `η` coordinate of `P.toPFN x` is `P.neu x`. -/
@[simp, grind =] lemma toPFN_η (P : PFS X) (x : X) : (P.toPFN x).η = P.neu x := by rfl

/-- The `ν` coordinate of `P.toPFN x` is `P.neg x`. -/
@[simp, grind =] lemma toPFN_ν (P : PFS X) (x : X) : (P.toPFN x).ν = P.neg x := by rfl

/-- Pointwise evaluation commutes with complement. -/
theorem toPFN_compl (P : PFS X) (x : X) : P.compl.toPFN x = (P.toPFN x).compl := by
  ext <;> simp

/-- Pointwise evaluation preserves refusal. -/
theorem toPFN_refusal (P : PFS X) (x : X) : (P.toPFN x).refusal = P.refusal x := by
  simp [PFN.refusal_apply, refusal_apply]

/-- Construct a `PFS X` from a `PFN`-valued function `X → PFN`. -/
def ofFun (f : X → PFN) : PFS X where
  pos x := (f x).μ
  neu x := (f x).η
  neg x := (f x).ν
  pos_nonneg x := (f x).μ_nonneg
  neu_nonneg x := (f x).η_nonneg
  neg_nonneg x := (f x).ν_nonneg
  pos_add_neu_add_neg_le_one x := (f x).sum_le_one

/-- Definitional unfolding of `PFS.ofFun`. -/
lemma ofFun_def : ofFun = fun (f : X → PFN) ↦
    { pos := fun x ↦ (f x).μ, neu := fun x ↦ (f x).η, neg := fun x ↦ (f x).ν,
      pos_nonneg := fun x ↦ (f x).μ_nonneg, neu_nonneg := fun x ↦ (f x).η_nonneg,
      neg_nonneg := fun x ↦ (f x).ν_nonneg,
      pos_add_neu_add_neg_le_one := fun x ↦ (f x).sum_le_one } := by rfl

/-- Positive degree of `ofFun f` at `x` is `(f x).μ`. -/
@[simp, grind =] lemma ofFun_pos (f : X → PFN) (x : X) : (ofFun f).pos x = (f x).μ := by rfl

/-- Neutral degree of `ofFun f` at `x` is `(f x).η`. -/
@[simp, grind =] lemma ofFun_neu (f : X → PFN) (x : X) : (ofFun f).neu x = (f x).η := by rfl

/-- Negative degree of `ofFun f` at `x` is `(f x).ν`. -/
@[simp, grind =] lemma ofFun_neg (f : X → PFN) (x : X) : (ofFun f).neg x = (f x).ν := by rfl

/-- `toPFN` is a left inverse to `ofFun`. -/
@[simp, grind =] theorem toPFN_ofFun (f : X → PFN) (x : X) : (ofFun f).toPFN x = f x := by
  ext <;> simp

/-- `ofFun` is a left inverse to `toPFN`. -/
@[simp, grind =] theorem ofFun_toPFN (P : PFS X) : ofFun P.toPFN = P := by ext x <;> simp

/-- Canonical bijection between picture fuzzy sets `PFS X` and functions `X → PFN`. -/
def equivFunPFN : PFS X ≃ (X → PFN) where
  toFun := toPFN
  invFun := ofFun
  left_inv := ofFun_toPFN
  right_inv f := funext (toPFN_ofFun f)

/-- Definitional unfolding of `PFS.equivFunPFN`. -/
lemma equivFunPFN_def : equivFunPFN =
    (⟨toPFN, ofFun, ofFun_toPFN, fun f ↦ funext (toPFN_ofFun f)⟩ : PFS X ≃ (X → PFN)) := by rfl

/-- Evaluation of `equivFunPFN` coincides with `toPFN`. -/
@[simp, grind =] lemma equivFunPFN_apply (P : PFS X) : equivFunPFN P = P.toPFN := by rfl

/-- Evaluation of `equivFunPFN.symm` coincides with `ofFun`. -/
@[simp, grind =] lemma equivFunPFN_symm_apply (f : X → PFN) :
    equivFunPFN.symm f = ofFun f := by rfl

/-- `ofAIFS` intertwines Atanassov complement with picture fuzzy complement. -/
theorem ofAIFS_compl (A : IntuitionisticFuzzy.AIFS X) : ofAIFS A.compl = (ofAIFS A).compl := by
  ext x <;> simp

/-- Pointwise refusal of `ofAIFS A` equals the Atanassov hesitancy of `A`. -/
theorem refusal_ofAIFS (A : IntuitionisticFuzzy.AIFS X) (x : X) :
    (ofAIFS A).refusal x = A.hesitancy x := by
  simp only [refusal_apply, pos_ofAIFS, neu_ofAIFS, neg_ofAIFS, add_zero,
    IntuitionisticFuzzy.AIFS.hesitancy_apply]

/-- Predicate stating that a PFS has identically zero neutral membership. -/
def IsIntuitionistic (P : PFS X) : Prop := ∀ x, P.neu x = 0

/-- Definitional unfolding of `PFS.IsIntuitionistic`. -/
lemma isIntuitionistic_def : IsIntuitionistic = fun (P : PFS X) ↦ ∀ x, P.neu x = 0 := by rfl

/-- Unfolding characterization of `PFS.IsIntuitionistic`. -/
@[simp, grind =] lemma isIntuitionistic_iff {P : PFS X} :
    P.IsIntuitionistic ↔ ∀ x, P.neu x = 0 := by rfl

/-- A picture fuzzy set lies in the image of `ofAIFS` if and only if its neutral membership
vanishes identically. -/
theorem exists_ofAIFS_eq_iff {P : PFS X} :
    (∃ A : IntuitionisticFuzzy.AIFS X, ofAIFS A = P) ↔ ∀ x, P.neu x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, rfl⟩ x
    exact neu_ofAIFS A x
  · intro hneu
    refine ⟨⟨P.pos, P.neg, P.pos_nonneg, P.neg_nonneg, fun x ↦ ?_⟩, ?_⟩
    · linarith [P.pos_add_neu_add_neg_le_one x, hneu x]
    · ext x
      · exact pos_ofAIFS _ x
      · rw [neu_ofAIFS]; exact (hneu x).symm
      · exact neg_ofAIFS _ x

/-- Characterization of the range of `PFS.ofAIFS`. -/
theorem range_ofAIFS :
    Set.range (ofAIFS (U := X)) = {P : PFS X | ∀ x, P.neu x = 0} := by
  ext P
  exact exists_ofAIFS_eq_iff

end PFS

/-! ### Score, accuracy functions, and Wu linear order -/

namespace PFN

/-- The Wu et al. score function `S(α) = μ - ν` of a picture fuzzy number. -/
def score (α : PFN) : ℝ := α.μ - α.ν

/-- Definitional unfolding of `PFN.score`. -/
lemma score_def : score = fun α ↦ α.μ - α.ν := by rfl

/-- Evaluation of `PFN.score`. -/
@[simp, grind =] lemma score_apply (α : PFN) : α.score = α.μ - α.ν := by rfl

/-- The score function takes values in `[-1, 1]`. -/
theorem score_mem_Icc (α : PFN) : α.score ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [score_apply]
  exact ⟨by linarith [α.μ_nonneg, α.ν_le_one], by linarith [α.μ_le_one, α.ν_nonneg]⟩

/-- Score of `PFN.zero` is `-1`. -/
lemma score_zero : zero.score = -1 := by norm_num [score_apply]

/-- Score of `PFN.one` is `1`. -/
lemma score_one : one.score = 1 := by norm_num [score_apply]

/-- Complement negates the score function. -/
theorem score_compl (α : PFN) : α.compl.score = -α.score := by
  simp only [score_apply, compl_μ, compl_ν]; ring

/-- First accuracy function `H₁(α) = μ + ν` of a picture fuzzy number. -/
def acc₁ (α : PFN) : ℝ := α.μ + α.ν

/-- Definitional unfolding of `PFN.acc₁`. -/
lemma acc₁_def : acc₁ = fun α ↦ α.μ + α.ν := by rfl

/-- Evaluation of `PFN.acc₁`. -/
@[simp, grind =] lemma acc₁_apply (α : PFN) : α.acc₁ = α.μ + α.ν := by rfl

/-- The first accuracy function takes values in `[0, 1]`. -/
theorem acc₁_mem_Icc (α : PFN) : α.acc₁ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [acc₁_apply]
  exact ⟨add_nonneg α.μ_nonneg α.ν_nonneg, by linarith [α.η_nonneg, α.sum_le_one]⟩

/-- First accuracy of `PFN.zero` is `1`. -/
lemma acc₁_zero : zero.acc₁ = 1 := by norm_num [acc₁_apply]

/-- First accuracy of `PFN.one` is `1`. -/
lemma acc₁_one : one.acc₁ = 1 := by norm_num [acc₁_apply]

/-- Complement preserves `acc₁`. -/
theorem acc₁_compl (α : PFN) : α.compl.acc₁ = α.acc₁ := by
  simp only [acc₁_apply, compl_μ, compl_ν, add_comm]

/-- Second accuracy function `H₂(α) = μ + η + ν` of a picture fuzzy number. -/
def acc₂ (α : PFN) : ℝ := α.μ + α.η + α.ν

/-- Definitional unfolding of `PFN.acc₂`. -/
lemma acc₂_def : acc₂ = fun α ↦ α.μ + α.η + α.ν := by rfl

/-- Evaluation of `PFN.acc₂`. -/
@[simp, grind =] lemma acc₂_apply (α : PFN) : α.acc₂ = α.μ + α.η + α.ν := by rfl

/-- The second accuracy function takes values in `[0, 1]`. -/
theorem acc₂_mem_Icc (α : PFN) : α.acc₂ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [acc₂_apply]
  exact ⟨add_nonneg (add_nonneg α.μ_nonneg α.η_nonneg) α.ν_nonneg, α.sum_le_one⟩

/-- Second accuracy of `PFN.zero` is `1`. -/
lemma acc₂_zero : zero.acc₂ = 1 := by norm_num [acc₂_apply]

/-- Second accuracy of `PFN.one` is `1`. -/
lemma acc₂_one : one.acc₂ = 1 := by norm_num [acc₂_apply]

/-- Complement preserves `acc₂`. -/
theorem acc₂_compl (α : PFN) : α.compl.acc₂ = α.acc₂ := by
  simp only [acc₂_apply, compl_μ, compl_η, compl_ν]; ring

/-- The first accuracy function is always at most the second accuracy function. -/
theorem acc₁_le_acc₂ (α : PFN) : α.acc₁ ≤ α.acc₂ := by
  simp only [acc₁_apply, acc₂_apply]; linarith [α.η_nonneg]

/-- Two PFNs are equal if and only if they have the same score and both accuracy values. -/
theorem ext_of_score_acc {α β : PFN} (hs : α.score = β.score)
    (h1 : α.acc₁ = β.acc₁) (h2 : α.acc₂ = β.acc₂) : α = β := by
  simp only [score_apply, acc₁_apply, acc₂_apply] at hs h1 h2
  ext <;> linarith

/-- Strict Wu lexicographic order `α ≺_W β` on picture fuzzy numbers. -/
def wuLT (α β : PFN) : Prop :=
  α.score < β.score ∨
    (α.score = β.score ∧ (α.acc₁ < β.acc₁ ∨ (α.acc₁ = β.acc₁ ∧ α.acc₂ < β.acc₂)))

/-- Definitional unfolding of `PFN.wuLT`. -/
lemma wuLT_def : wuLT = fun α β ↦
    α.score < β.score ∨
      (α.score = β.score ∧ (α.acc₁ < β.acc₁ ∨ (α.acc₁ = β.acc₁ ∧ α.acc₂ < β.acc₂))) := by rfl

/-- Unfolding characterization of `PFN.wuLT`. -/
@[simp] lemma wuLT_iff {α β : PFN} :
    α.wuLT β ↔
      α.score < β.score ∨
        (α.score = β.score ∧ (α.acc₁ < β.acc₁ ∨ (α.acc₁ = β.acc₁ ∧ α.acc₂ < β.acc₂))) := by rfl

/-- Non-strict Wu linear order `α ≼_W β` on picture fuzzy numbers. -/
def wuLE (α β : PFN) : Prop := α.wuLT β ∨ α = β

/-- Definitional unfolding of `PFN.wuLE`. -/
lemma wuLE_def : wuLE = fun α β ↦ α.wuLT β ∨ α = β := by rfl

/-- Unfolding characterization of `PFN.wuLE`. -/
@[simp] lemma wuLE_iff {α β : PFN} : α.wuLE β ↔ α.wuLT β ∨ α = β := by rfl

/-- Equivalence of `PFN.wuLT` with strict lexicographic order on `(score, acc₁, acc₂)`. -/
theorem wuLT_iff_lex {α β : PFN} :
    α.wuLT β ↔
      toLex (α.score, toLex (α.acc₁, α.acc₂)) < toLex (β.score, toLex (β.acc₁, β.acc₂)) := by
  rw [wuLT_iff, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]

/-- Equivalence of `PFN.wuLE` with non-strict lexicographic order on `(score, acc₁, acc₂)`. -/
theorem wuLE_iff_lex {α β : PFN} :
    α.wuLE β ↔
      toLex (α.score, toLex (α.acc₁, α.acc₂)) ≤ toLex (β.score, toLex (β.acc₁, β.acc₂)) := by
  rw [wuLE_iff, wuLT_iff, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | rfl)
    · rcases h with hs | ⟨hs, h1 | ⟨h1, h2⟩⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hs, Or.inl h1⟩
      · exact Or.inr ⟨hs, Or.inr ⟨h1, h2.le⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
  · rintro (hs | ⟨hs, h1 | ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr ⟨hs, Or.inl h1⟩)
    · rcases lt_or_eq_of_le h2 with h2' | h2'
      · exact Or.inl (Or.inr ⟨hs, Or.inr ⟨h1, h2'⟩⟩)
      · exact Or.inr (ext_of_score_acc hs h1 h2')

/-- Reflexivity of `PFN.wuLE`. -/
@[refl] theorem wuLE_refl (α : PFN) : α.wuLE α := by rw [wuLE_iff]; exact Or.inr rfl

/-- Transitivity of `PFN.wuLE`. -/
theorem wuLE_trans {α β γ : PFN} (h₁ : α.wuLE β) (h₂ : β.wuLE γ) : α.wuLE γ :=
  wuLE_iff_lex.mpr ((wuLE_iff_lex.mp h₁).trans (wuLE_iff_lex.mp h₂))

/-- Antisymmetry of `PFN.wuLE`. -/
theorem wuLE_antisymm {α β : PFN} (h₁ : α.wuLE β) (h₂ : β.wuLE α) : α = β := by
  have heq := le_antisymm (wuLE_iff_lex.mp h₁) (wuLE_iff_lex.mp h₂)
  simp only [toLex.apply_eq_iff_eq, Prod.mk.injEq] at heq
  exact ext_of_score_acc heq.1 heq.2.1 heq.2.2

/-- Totality of `PFN.wuLE`. -/
theorem wuLE_total (α β : PFN) : α.wuLE β ∨ β.wuLE α := by
  simpa only [wuLE_iff_lex] using le_total
    (toLex (α.score, toLex (α.acc₁, α.acc₂)))
    (toLex (β.score, toLex (β.acc₁, β.acc₂)))

/-- Irreflexivity of `PFN.wuLT`. -/
theorem wuLT_irrefl (α : PFN) : ¬ α.wuLT α := by
  rw [wuLT_iff_lex]; exact lt_irrefl _

/-- Transitivity of `PFN.wuLT`. -/
theorem wuLT_trans {α β γ : PFN} (h₁ : α.wuLT β) (h₂ : β.wuLT γ) : α.wuLT γ :=
  wuLT_iff_lex.mpr ((wuLT_iff_lex.mp h₁).trans (wuLT_iff_lex.mp h₂))

/-- Strict Wu order holds iff non-strict Wu order holds and the arguments are distinct. -/
theorem wuLT_iff_wuLE_and_ne {α β : PFN} : α.wuLT β ↔ α.wuLE β ∧ α ≠ β := by
  rw [wuLT_iff_lex, wuLE_iff_lex, lt_iff_le_and_ne]
  refine and_congr_right fun _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [toLex.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact ext_of_score_acc h.1 h.2.1 h.2.2
  · subst h; rfl

/-- Strict Wu order holds iff `α.wuLE β` and `¬ β.wuLE α`. -/
theorem wuLT_iff_wuLE_and_not_wuLE {α β : PFN} : α.wuLT β ↔ α.wuLE β ∧ ¬ β.wuLE α := by
  rw [wuLT_iff_lex, wuLE_iff_lex, wuLE_iff_lex, lt_iff_le_not_ge]

/-- Negation of `wuLE` characterizes reversed `wuLT`. -/
theorem not_wuLE_iff_wuLT {α β : PFN} : ¬ α.wuLE β ↔ β.wuLT α := by
  rw [wuLE_iff_lex, wuLT_iff_lex, not_le]

/-- Negation of `wuLT` characterizes reversed `wuLE`. -/
theorem not_wuLT_iff_wuLE {α β : PFN} : ¬ α.wuLT β ↔ β.wuLE α := by
  rw [wuLT_iff_lex, wuLE_iff_lex, not_lt]

/-- Strict score inequality implies strict Wu order. -/
theorem wuLT_of_score_lt {α β : PFN} (h : α.score < β.score) : α.wuLT β := by
  rw [wuLT_iff]; exact Or.inl h

/-- Strict score inequality implies non-strict Wu order. -/
theorem wuLE_of_score_lt {α β : PFN} (h : α.score < β.score) : α.wuLE β := by
  rw [wuLE_iff]; exact Or.inl (wuLT_of_score_lt h)

/-- Coordinate monotonicity with equal neutral degree implies `wuLE`. -/
theorem wuLE_of_μ_le_ν_ge_of_eq {α β : PFN}
    (hμ : α.μ ≤ β.μ) (hν : β.ν ≤ α.ν) (hη : α.η = β.η) : α.wuLE β := by
  have hscore : α.score ≤ β.score := by simp only [score_apply]; linarith
  rcases lt_or_eq_of_le hscore with hs | hs
  · exact wuLE_of_score_lt hs
  · simp only [score_apply] at hs
    have heq : α = β := by ext <;> linarith
    rw [wuLE_iff]; exact Or.inr heq

/-- `PFN.zero` is the least element under `PFN.wuLE`. -/
theorem zero_wuLE (α : PFN) : zero.wuLE α := by
  have hscore : zero.score ≤ α.score := by
    rw [score_zero, score_apply]; linarith [α.μ_nonneg, α.ν_le_one]
  rcases lt_or_eq_of_le hscore with hs | hs
  · exact wuLE_of_score_lt hs
  · rw [score_zero, score_apply] at hs
    have hμ : α.μ = 0 := by linarith [α.μ_nonneg, α.ν_le_one]
    have hν : α.ν = 1 := by linarith [α.μ_nonneg, α.ν_le_one]
    have hη : α.η = 0 := by linarith [α.η_nonneg, α.sum_le_one]
    rw [wuLE_iff]; exact Or.inr (by ext <;> simp [hμ, hη, hν])

/-- `PFN.one` is the greatest element under `PFN.wuLE`. -/
theorem wuLE_one (α : PFN) : α.wuLE one := by
  have hscore : α.score ≤ one.score := by
    rw [score_one, score_apply]; linarith [α.μ_le_one, α.ν_nonneg]
  rcases lt_or_eq_of_le hscore with hs | hs
  · exact wuLE_of_score_lt hs
  · rw [score_one, score_apply] at hs
    have hμ : α.μ = 1 := by linarith [α.μ_le_one, α.ν_nonneg]
    have hν : α.ν = 0 := by linarith [α.μ_le_one, α.ν_nonneg]
    have hη : α.η = 0 := by linarith [α.η_nonneg, α.sum_le_one]
    rw [wuLE_iff]; exact Or.inr (by ext <;> simp [hμ, hη, hν])

/-- Wrapper type equipping `PFN` with the Wu linear order (`PFN.wuLE`) as a `LinearOrder` and
`BoundedOrder`. -/
@[ext]
structure WuOrder where
  /-- The underlying picture fuzzy number. -/
  val : PFN

/-- Embed a `PFN` into `PFN.WuOrder`. -/
def toWuOrder (α : PFN) : WuOrder := ⟨α⟩

/-- Definitional unfolding of `PFN.toWuOrder`. -/
lemma toWuOrder_def : toWuOrder = WuOrder.mk := by rfl

/-- Unwrapping `toWuOrder α` recovers `α`. -/
@[simp, grind =] lemma val_toWuOrder (α : PFN) : (toWuOrder α).val = α := by rfl

/-- Re-wrapping `x.val` recovers `x`. -/
@[simp, grind =] lemma toWuOrder_val (x : WuOrder) : toWuOrder x.val = x := by rfl

/-- Project a `PFN.WuOrder` element to `PFN`. -/
def ofWuOrder (x : WuOrder) : PFN := x.val

/-- Definitional unfolding of `PFN.ofWuOrder`. -/
lemma ofWuOrder_def : ofWuOrder = WuOrder.val := by rfl

/-- Evaluation of `PFN.ofWuOrder`. -/
@[simp, grind =] lemma ofWuOrder_apply (x : WuOrder) : ofWuOrder x = x.val := by rfl

/-- `ofWuOrder` is left inverse to `toWuOrder`. -/
theorem ofWuOrder_toWuOrder (α : PFN) : ofWuOrder (toWuOrder α) = α := by rfl

/-- `toWuOrder` is left inverse to `ofWuOrder`. -/
theorem toWuOrder_ofWuOrder (x : WuOrder) : toWuOrder (ofWuOrder x) = x := by rfl

/-- `toWuOrder` is injective. -/
theorem toWuOrder_injective : Function.Injective toWuOrder := by
  intro α β h
  have hv := congr_arg WuOrder.val h
  simpa only [val_toWuOrder] using hv

/-- `ofWuOrder` is injective. -/
theorem ofWuOrder_injective : Function.Injective ofWuOrder := by
  intro x y h
  exact WuOrder.ext (by simpa only [ofWuOrder_apply] using h)

/-- Order-forgetting equivalence between `PFN` and `PFN.WuOrder`. -/
def equivWuOrder : PFN ≃ WuOrder where
  toFun := toWuOrder
  invFun := ofWuOrder
  left_inv := ofWuOrder_toWuOrder
  right_inv := toWuOrder_ofWuOrder

/-- Definitional unfolding of `PFN.equivWuOrder`. -/
lemma equivWuOrder_def : equivWuOrder =
    ⟨toWuOrder, ofWuOrder, ofWuOrder_toWuOrder, toWuOrder_ofWuOrder⟩ := by rfl

/-- Evaluation of `equivWuOrder` coincides with `toWuOrder`. -/
@[simp, grind =] lemma equivWuOrder_apply (α : PFN) : equivWuOrder α = toWuOrder α := by rfl

/-- Evaluation of `equivWuOrder.symm` coincides with `WuOrder.val`. -/
@[simp, grind =] lemma equivWuOrder_symm_apply (x : WuOrder) :
    equivWuOrder.symm x = x.val := by rfl

namespace WuOrder

noncomputable instance instLinearOrder : LinearOrder WuOrder where
  le x y := x.val.wuLE y.val
  lt x y := x.val.wuLT y.val
  le_refl x := wuLE_refl x.val
  le_trans _ _ _ := wuLE_trans
  le_antisymm _ _ hxy hyx := WuOrder.ext (wuLE_antisymm hxy hyx)
  le_total x y := wuLE_total x.val y.val
  lt_iff_le_not_ge _ _ := wuLT_iff_wuLE_and_not_wuLE
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

noncomputable instance instBoundedOrder : BoundedOrder WuOrder where
  bot := toWuOrder zero
  bot_le x := by
    change (toWuOrder zero).val.wuLE x.val
    rw [val_toWuOrder]
    exact zero_wuLE x.val
  top := toWuOrder one
  le_top x := by
    change x.val.wuLE (toWuOrder one).val
    rw [val_toWuOrder]
    exact wuLE_one x.val

instance instInhabited : Inhabited WuOrder := ⟨toWuOrder zero⟩

instance instNontrivial : Nontrivial WuOrder :=
  ⟨⟨toWuOrder zero, toWuOrder one, fun h ↦ by
    have hμ := congr_arg (fun x : WuOrder ↦ x.val.μ) h
    norm_num at hμ⟩⟩

/-- Characterization of `(≤)` on `PFN.WuOrder` via `PFN.wuLE`. -/
@[simp, grind =] lemma le_iff {x y : WuOrder} : x ≤ y ↔ x.val.wuLE y.val := by rfl

/-- Characterization of `(<)` on `PFN.WuOrder` via `PFN.wuLT`. -/
@[simp, grind =] lemma lt_iff {x y : WuOrder} : x < y ↔ x.val.wuLT y.val := by rfl

/-- Bottom element of `PFN.WuOrder` is `toWuOrder PFN.zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : WuOrder) = toWuOrder zero := by rfl

/-- Top element of `PFN.WuOrder` is `toWuOrder PFN.one`. -/
@[simp, grind =] lemma top_eq : (⊤ : WuOrder) = toWuOrder one := by rfl

end WuOrder

/-- `toWuOrder` reflects and preserves `wuLE`. -/
theorem toWuOrder_le_toWuOrder {α β : PFN} : toWuOrder α ≤ toWuOrder β ↔ α.wuLE β := by
  simp only [WuOrder.le_iff, val_toWuOrder]

/-- `toWuOrder` reflects and preserves `wuLT`. -/
theorem toWuOrder_lt_toWuOrder {α β : PFN} : toWuOrder α < toWuOrder β ↔ α.wuLT β := by
  simp only [WuOrder.lt_iff, val_toWuOrder]

/-! ### Componentwise partial order -/

/-- Cuong–Kreinovich componentwise partial order on `PFN`: `α.μ ≤ β.μ ∧ α.η ≤ β.η ∧ β.ν ≤ α.ν`. -/
def compLE (α β : PFN) : Prop := α.μ ≤ β.μ ∧ α.η ≤ β.η ∧ β.ν ≤ α.ν

/-- Definitional unfolding of `PFN.compLE`. -/
lemma compLE_def : compLE = fun α β ↦ α.μ ≤ β.μ ∧ α.η ≤ β.η ∧ β.ν ≤ α.ν := by rfl

/-- Unfolding characterization of `PFN.compLE`. -/
@[simp, grind =] lemma compLE_iff {α β : PFN} :
    α.compLE β ↔ α.μ ≤ β.μ ∧ α.η ≤ β.η ∧ β.ν ≤ α.ν := by rfl

/-- Reflexivity of `PFN.compLE`. -/
@[refl] theorem compLE_refl (α : PFN) : α.compLE α := by
  rw [compLE_iff]; exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- Transitivity of `PFN.compLE`. -/
theorem compLE_trans {α β γ : PFN} (h₁ : α.compLE β) (h₂ : β.compLE γ) : α.compLE γ := by
  rw [compLE_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₂.2.2.trans h₁.2.2⟩

/-- Antisymmetry of `PFN.compLE`. -/
theorem compLE_antisymm {α β : PFN} (h₁ : α.compLE β) (h₂ : β.compLE α) : α = β := by
  rw [compLE_iff] at h₁ h₂
  ext
  · exact le_antisymm h₁.1 h₂.1
  · exact le_antisymm h₁.2.1 h₂.2.1
  · exact le_antisymm h₂.2.2 h₁.2.2

/-- `PFN.zero` is least under `PFN.compLE`. -/
theorem zero_compLE (α : PFN) : zero.compLE α := by
  rw [compLE_iff, zero_μ, zero_η, zero_ν]
  exact ⟨α.μ_nonneg, α.η_nonneg, α.ν_le_one⟩

/-- The Wu linear order refines the componentwise partial order (`α.compLE β → α.wuLE β`). -/
theorem compLE_imp_wuLE {α β : PFN} (h : α.compLE β) : α.wuLE β := by
  rw [compLE_iff] at h
  rcases h with ⟨hμ, hη, hν⟩
  have hscore : α.score ≤ β.score := by simp only [score_apply]; linarith
  rcases lt_or_eq_of_le hscore with hs | hs
  · exact wuLE_of_score_lt hs
  · simp only [score_apply] at hs
    have hμeq : α.μ = β.μ := by linarith
    have hνeq : α.ν = β.ν := by linarith
    rcases lt_or_eq_of_le hη with hηlt | hηeq
    · rw [wuLE_iff, wuLT_iff]
      refine Or.inl (Or.inr ⟨by simp [score_apply, hμeq, hνeq], Or.inr ⟨?_, ?_⟩⟩)
      · simp [acc₁_apply, hμeq, hνeq]
      · simp [acc₂_apply, hμeq, hνeq, hηlt]
    · rw [wuLE_iff]
      exact Or.inr (by ext <;> simp [hμeq, hηeq, hνeq])

end PFN

end PictureFuzzy
