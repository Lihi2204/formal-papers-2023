module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.ResolutionScheme
public import PaperLib.Combinatorics.Design.Resolvable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cyclic-Shift Resolutions of Subset Selection Schemes

This module formalizes Subsection `\ref{subsec:cyclic}`
(`Dec_SS.tex`) and the appendix proof
(`appendix.tex`):

1. **Concrete `(4, 2)` cyclic-shift example** (`Dec_SS.tex:73-94`): explicit orbit partition
   `{Z₁, Z₂}` with `Z₁ = {M¹, M⁴, M⁶, M³}` and `Z₂ = {M², M⁵}`, sub-mechanisms `Q₁` and `Q₂`,
   shared-randomness prior `(2/3, 1/3)`, optimal PUT, and `5/3`-bit communication cost.
2. **Transitive orbit resolution**: via the transitive cyclic-shift group
   action of `ℤ / v ℤ` on `(Fin v, HammingWeightVec (Fin v) k)`, achieving optimal PUT with
   communication cost at most `log₂ v` bits.
3. **Exact communication cost formula** (`\label{prop:cyclicShiftComCost}`, `appendix.tex`):
   `log₂ v - (1 / choose v k) ∑_{p ∣ gcd(v, k) prime} ∑_{i=1}^{β_p} choose (v/p^i) (k/p^i) log₂ p`
   derived via stabilizer classification, Möbius inversion, and the von Mangoldt function.

## Main declarations

- `Papers.arxiv_2307_03962.ex42CycPart`, `Papers.arxiv_2307_03962.ex42CycResolution`,
  `Papers.arxiv_2307_03962.ex42CycSubMechMat₁`, `Papers.arxiv_2307_03962.ex42CycSubMechMat₂`,
  `Papers.arxiv_2307_03962.ex42CycPrior`, `Papers.arxiv_2307_03962.ex42CycMech`,
  `Papers.arxiv_2307_03962.ex42CycEstimator`, `Papers.arxiv_2307_03962.commCost_ex42CycMech`:
  concrete `(4, 2)` cyclic-shift example achieving `5/3`-bit communication cost.
- `Papers.arxiv_2307_03962.orbitResolution_isResolution_completeDesign`,
  `Papers.arxiv_2307_03962.cyclicShiftResolution`,
  `Papers.arxiv_2307_03962.cyclicShiftMech`, `Papers.arxiv_2307_03962.cyclicShiftEstimator`:
  general transitive orbit resolution and cyclic-shift SS resolution.
- `Papers.arxiv_2307_03962.cycSubgroup`, `Papers.arxiv_2307_03962.cycStabFixCount`,
  `Papers.arxiv_2307_03962.cycStabExactCount`,
  `Papers.arxiv_2307_03962.cycStabFixCount_eq_sum_cycStabExactCount`,
  `Papers.arxiv_2307_03962.cycStabFixCount_eq`,
  `Papers.arxiv_2307_03962.commCost_cyclicShiftMech`,
  `Papers.arxiv_2307_03962.commCost_cyclicShiftMech_four_two`: exact communication cost formula
  for cyclic-shift SS.

## Source correspondence

From `Dec_SS.tex` and `appendix.tex`:

- `(4, 2)` cyclic-shift example (`Dec_SS.tex:73-94`):
  `Papers.arxiv_2307_03962.ex42CycPart`, `Papers.arxiv_2307_03962.ex42CycResolution`,
  `Papers.arxiv_2307_03962.ex42CycSubMechMat₁`, `Papers.arxiv_2307_03962.ex42CycSubMechMat₂`,
  `Papers.arxiv_2307_03962.ex42CycPrior`, `Papers.arxiv_2307_03962.ex42CycMech`,
  `Papers.arxiv_2307_03962.ex42CycEstimator`, `Papers.arxiv_2307_03962.commCost_ex42CycMech`.
- `\label{prop:cyc_res}` (`Dec_SS.tex:106-109`):
  `Papers.arxiv_2307_03962.inducedGroupAction_vec_eq`,
  `Papers.arxiv_2307_03962.orbitResolution_isResolution_completeDesign`,
  `Papers.arxiv_2307_03962.isResolution_cyclicShiftResolution`,
  `Papers.arxiv_2307_03962.cyclicShiftMech_isMechanismDecomposition`,
  `Papers.arxiv_2307_03962.cyclicShiftEstimator_unbiased_and_loss`,
  `Papers.arxiv_2307_03962.commCost_cyclicShiftMech_le_logb_v`.
- `\label{prop:cyclicShiftComCost}` (`Dec_SS.tex:149-155`, `appendix.tex:1-83`):
  `Papers.arxiv_2307_03962.commCost_cyclicShiftMech`,
  `Papers.arxiv_2307_03962.commCost_cyclicShiftMech_four_two`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_03962

open InformationTheory ProbabilityTheory Configuration

/-! ### Concrete `(4, 2)` cyclic-shift resolution example (`Dec_SS.tex:73-94`) -/

section ExampleFourTwoCyclic

/-- Cyclic-shift orbit parts of `(Fin 4, Ex42Block)` from `Dec_SS.tex:75-76`:
`Z₁ = {M¹, M⁴, M⁶, M³}` (0-based `{0, 3, 5, 2}`) and `Z₂ = {M², M⁵}` (0-based `{1, 4}`). -/
@[expose] def ex42CycPart : Fin 2 → Finset Ex42Block
  | 0 => {⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨2⟩}
  | 1 => {⟨1⟩, ⟨4⟩}

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42CycPart`. -/
lemma ex42CycPart_def (u : Fin 2) :
    ex42CycPart u = match u with | 0 => {⟨0⟩, ⟨3⟩, ⟨5⟩, ⟨2⟩} | 1 => {⟨1⟩, ⟨4⟩} := by
  fin_cases u <;> rfl

private lemma mem_ex42CycPart_iff (u : Fin 2) (b : Ex42Block) :
    b ∈ ex42CycPart u ↔ match u with
      | 0 => b.col = 0 ∨ b.col = 3 ∨ b.col = 5 ∨ b.col = 2
      | 1 => b.col = 1 ∨ b.col = 4 := by
  fin_cases u <;>
    simp only [ex42CycPart_def, Finset.mem_insert, Finset.mem_singleton, Ex42Block.ext_iff]

/-- Cardinalities of the two cyclic-shift orbits of `(4, 2)`-SS (`|Z₁| = 4`, `|Z₂| = 2`). -/
@[simp]
lemma card_ex42CycPart (u : Fin 2) : (ex42CycPart u).card = match u with | 0 => 4 | 1 => 2 := by
  fin_cases u <;> rw [ex42CycPart_def]
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [Ex42Block.ext_iff, Fin.ext_iff]
  · rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [Ex42Block.ext_iff, Fin.ext_iff]

private lemma ex42CycPart_inj : Function.Injective ex42CycPart := by
  intro u₁ u₂ h
  fin_cases u₁ <;> fin_cases u₂
  · rfl
  · exact absurd ((mem_ex42CycPart_iff 1 ⟨0⟩).mp (h ▸ (mem_ex42CycPart_iff 0 ⟨0⟩).mpr (by decide)))
      (by decide)
  · exact absurd ((mem_ex42CycPart_iff 0 ⟨1⟩).mp (h ▸ (mem_ex42CycPart_iff 1 ⟨1⟩).mpr (by decide)))
      (by decide)
  · rfl

/-- Cyclic-shift `Finpartition` `{Z₁, Z₂}` of `Ex42Block` (`Dec_SS.tex:75-77`). -/
@[expose] def ex42CycResolution : Finpartition (Finset.univ : Finset Ex42Block) where
  parts := Finset.univ.image ex42CycPart
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨u₂, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    rintro ⟨j⟩ hb₁ hb₂
    simp only [id_eq, mem_ex42CycPart_iff] at hb₁ hb₂
    rcases (by fin_cases u₁ <;> simp : u₁ = 0 ∨ u₁ = 1) with rfl | rfl <;>
      rcases (by fin_cases u₂ <;> simp : u₂ = 0 ∨ u₂ = 1) with rfl | rfl <;>
      first | exact hne rfl | (fin_cases j <;> simp at hb₁ hb₂)
  sup_parts := by
    ext ⟨j⟩
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, id_eq, iff_true]
    fin_cases j <;> first
      | exact ⟨_, ⟨0, rfl⟩, (mem_ex42CycPart_iff 0 _).mpr (by decide)⟩
      | exact ⟨_, ⟨1, rfl⟩, (mem_ex42CycPart_iff 1 _).mpr (by decide)⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u heq
    rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1) with rfl | rfl
    · exact Finset.notMem_empty (⟨0⟩ : Ex42Block)
        (heq ▸ (mem_ex42CycPart_iff 0 ⟨0⟩).mpr (by decide))
    · exact Finset.notMem_empty (⟨1⟩ : Ex42Block)
        (heq ▸ (mem_ex42CycPart_iff 1 ⟨1⟩).mpr (by decide))

/-- Parts of `ex42CycResolution` equal the image of `ex42CycPart`. -/
@[simp]
lemma ex42CycResolution_parts : ex42CycResolution.parts = Finset.univ.image ex42CycPart := rfl

/-- `ex42CycResolution` has `2` parts. -/
lemma card_ex42CycResolution_parts : ex42CycResolution.parts.card = 2 := by
  rw [ex42CycResolution_parts, Finset.card_image_of_injective _ ex42CycPart_inj, Finset.card_fin]

/-- Equivalence between `Fin 2` and `ex42CycResolution.parts`. -/
@[expose] def ex42CycResolutionEquiv : Fin 2 ≃ ex42CycResolution.parts where
  toFun u :=
    ⟨ex42CycPart u, ex42CycResolution_parts ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  invFun C := if C.1 = ex42CycPart 0 then 0 else 1
  left_inv u := by fin_cases u <;> simp [ex42CycPart_inj.eq_iff]
  right_inv C := by
    rcases C with ⟨C, hC⟩
    rw [ex42CycResolution_parts] at hC
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    fin_cases u <;> simp [ex42CycPart_inj.eq_iff]

/-- Pointwise evaluation of `ex42CycResolutionEquiv`. -/
lemma ex42CycResolutionEquiv_apply (u : Fin 2) :
    (ex42CycResolutionEquiv u : Finset Ex42Block) = ex42CycPart u := rfl

/-- Resolution class index `α(C)` for `ex42CycResolution`: `α(Z₁) = 2` and `α(Z₂) = 1`. -/
@[expose] def ex42CycAlpha (C : Finset Ex42Block) : ℕ := if C = ex42CycPart 0 then 2 else 1

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42CycAlpha`. -/
lemma ex42CycAlpha_def (C : Finset Ex42Block) :
    ex42CycAlpha C = if C = ex42CycPart 0 then 2 else 1 := by rfl

/-- Evaluation of `ex42CycAlpha` on `ex42CycPart u`. -/
@[simp]
lemma ex42CycAlpha_part (u : Fin 2) :
    ex42CycAlpha (ex42CycPart u) = match u with | 0 => 2 | 1 => 1 := by
  fin_cases u <;> simp [ex42CycAlpha_def, ex42CycPart_inj.eq_iff]

/-- `{Z₁, Z₂}` is a resolution of `(Fin 4, Ex42Block)` with `α(Z₁) = 2` and `α(Z₂) = 1`. -/
theorem isResolution_ex42CycResolution :
    (∀ C ∈ ex42CycResolution.parts, IsResolutionClass (Fin 4) C (ex42CycAlpha C)) ∧
      IsResolution (Fin 4) ex42CycResolution := by
  classical
  have hcls : ∀ C ∈ ex42CycResolution.parts, IsResolutionClass (Fin 4) C (ex42CycAlpha C) := by
    intro C hC; rw [ex42CycResolution_parts] at hC; rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    rw [isResolutionClass_iff_filter, ex42CycAlpha_part]
    rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1) with rfl | rfl
    · refine ⟨⟨⟨0⟩, (mem_ex42CycPart_iff 0 _).mpr (by decide)⟩, by decide, fun x ↦ ?_⟩
      have hcard : ((ex42CycPart 0).filter (fun b : Ex42Block ↦ x ∈ b)).card =
          (if ex42Matrix x 0 = 1 then 1 else 0) + (if ex42Matrix x 3 = 1 then 1 else 0) +
          (if ex42Matrix x 5 = 1 then 1 else 0) + (if ex42Matrix x 2 = 1 then 1 else 0) := by
        rw [Finset.card_filter, ex42CycPart_def,
          Finset.sum_insert (by simp [Ex42Block.ext_iff, Fin.ext_iff]),
          Finset.sum_insert (by simp [Ex42Block.ext_iff, Fin.ext_iff]),
          Finset.sum_insert (by simp [Ex42Block.ext_iff, Fin.ext_iff]), Finset.sum_singleton]
        simp only [mem_ex42Block_iff]; ring
      rw [hcard]; fin_cases x <;> simp [ex42Matrix_def]
    · refine ⟨⟨⟨1⟩, (mem_ex42CycPart_iff 1 _).mpr (by decide)⟩, by decide, fun x ↦ ?_⟩
      have hcard : ((ex42CycPart 1).filter (fun b : Ex42Block ↦ x ∈ b)).card =
          (if ex42Matrix x 1 = 1 then 1 else 0) + (if ex42Matrix x 4 = 1 then 1 else 0) := by
        rw [Finset.card_filter, ex42CycPart_def,
          Finset.sum_insert (by simp [Ex42Block.ext_iff, Fin.ext_iff]), Finset.sum_singleton]
        simp only [mem_ex42Block_iff]
      rw [hcard]; fin_cases x <;> simp [ex42Matrix_def]
  rw [isResolution_iff]; exact ⟨hcls, fun C hC ↦ ⟨ex42CycAlpha C, hcls C hC⟩⟩

/-- Explicit `4 × 4` row-stochastic matrix $Q_1$ from `Dec_SS.tex:80-85`. -/
@[expose] noncomputable def ex42CycSubMechMat₁ (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (2 * (Real.exp ε + 1))) •
    ![![Real.exp ε, 1, 1, Real.exp ε], ![Real.exp ε, Real.exp ε, 1, 1],
      ![1, Real.exp ε, Real.exp ε, 1], ![1, 1, Real.exp ε, Real.exp ε]]

private lemma ex42CycSubMechMat₁_def (ε : ℝ) :
    ex42CycSubMechMat₁ ε = (1 / (2 * (Real.exp ε + 1))) •
      ![![Real.exp ε, 1, 1, Real.exp ε], ![Real.exp ε, Real.exp ε, 1, 1],
        ![1, Real.exp ε, Real.exp ε, 1], ![1, 1, Real.exp ε, Real.exp ε]] := by rfl

/-- Explicit `4 × 2` row-stochastic matrix $Q_2$ from `Dec_SS.tex:86-91`. -/
@[expose] noncomputable def ex42CycSubMechMat₂ (ε : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  (1 / (Real.exp ε + 1)) •
    ![![Real.exp ε, 1], ![1, Real.exp ε], ![Real.exp ε, 1], ![1, Real.exp ε]]

private lemma ex42CycSubMechMat₂_def (ε : ℝ) :
    ex42CycSubMechMat₂ ε = (1 / (Real.exp ε + 1)) •
      ![![Real.exp ε, 1], ![1, Real.exp ε], ![Real.exp ε, 1], ![1, Real.exp ε]] := by rfl

/-- Shared-randomness distribution $P_U(1) = 2/3$, $P_U(2) = 1/3$ from `Dec_SS.tex:93`. -/
@[expose] noncomputable def ex42CycPrior : Fin 2 → ℝ | 0 => 2 / 3 | 1 => 1 / 3

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42CycPrior`. -/
lemma ex42CycPrior_def (u : Fin 2) :
    ex42CycPrior u = match u with | 0 => 2 / 3 | 1 => 1 / 3 := by fin_cases u <;> rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_03962.ex42CycPrior`. -/
@[simp, grind =]
lemma ex42CycPrior_apply (u : Fin 2) :
    ex42CycPrior u = if u = 0 then (2 : ℝ) / 3 else 1 / 3 := by
  fin_cases u <;> simp [ex42CycPrior_def]

/-- Shared-randomness conditional mechanism $Q(y \mid u, x)$ on `Fin 2 → Fin 4 → Fin 6 → ℝ`
supported on `Y₁ = {0, 3, 5, 2}` (`{1, 4, 6, 3}`) via `Q₁` and `Y₂ = {1, 4}` (`{2, 5}`) via
`Q₂` (`Dec_SS.tex:79-94`). -/
@[expose] noncomputable def ex42CycMech (ε : ℝ) (u : Fin 2) (x : Fin 4) (y : Fin 6) : ℝ :=
  match u with
  | 0 => if y = 0 then ex42CycSubMechMat₁ ε x 0 else if y = 3 then ex42CycSubMechMat₁ ε x 1
      else if y = 5 then ex42CycSubMechMat₁ ε x 2 else if y = 2 then ex42CycSubMechMat₁ ε x 3
      else 0
  | 1 => if y = 1 then ex42CycSubMechMat₂ ε x 0
      else if y = 4 then ex42CycSubMechMat₂ ε x 1 else 0

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42CycMech`. -/
lemma ex42CycMech_def (ε : ℝ) :
    ex42CycMech ε = fun u x y ↦ match u with
      | 0 => if y = 0 then ex42CycSubMechMat₁ ε x 0 else if y = 3 then ex42CycSubMechMat₁ ε x 1
          else if y = 5 then ex42CycSubMechMat₁ ε x 2 else if y = 2 then ex42CycSubMechMat₁ ε x 3
          else 0
      | 1 => if y = 1 then ex42CycSubMechMat₂ ε x 0
          else if y = 4 then ex42CycSubMechMat₂ ε x 1 else 0 := by rfl

private lemma ex42CycPrior_eq_blockResPrior (u : Fin 2) :
    ex42CycPrior u = blockResPrior ex42CycResolution (ex42CycResolutionEquiv u) := by
  rw [blockResPrior_apply, Fintype.card_congr ex42BlockEquiv, Fintype.card_fin]
  rw [ex42CycResolutionEquiv_apply]; change ex42CycPrior u = ((ex42CycPart u).card : ℝ) / (6 : ℝ)
  fin_cases u <;> simp <;> norm_num

private def ex42CycColIdx₁ : Fin 4 → Fin 6 | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 2
private def ex42CycColIdx₂ : Fin 2 → Fin 6 | 0 => 1 | 1 => 4

private lemma ex42CycSubMechMat₁_apply_eq (ε : ℝ) (x : Fin 4) (b : Fin 4) :
    ex42CycSubMechMat₁ ε x b =
      (if ex42Matrix x (ex42CycColIdx₁ b) = 1 then Real.exp ε else 1) / (2 * (Real.exp ε + 1)) := by
  fin_cases x <;> fin_cases b <;>
    simp [ex42CycSubMechMat₁_def, ex42Matrix_def, ex42CycColIdx₁, div_eq_mul_inv, mul_comm]

private lemma ex42CycSubMechMat₂_apply_eq (ε : ℝ) (x : Fin 4) (b : Fin 2) :
    ex42CycSubMechMat₂ ε x b =
      (if ex42Matrix x (ex42CycColIdx₂ b) = 1 then Real.exp ε else 1) / (Real.exp ε + 1) := by
  fin_cases x <;> fin_cases b <;>
    simp [ex42CycSubMechMat₂_def, ex42Matrix_def, ex42CycColIdx₂, div_eq_mul_inv, mul_comm]

private lemma ex42CycMech_eq_blockResMech (ε : ℝ) (u : Fin 2) (x : Fin 4) (y : Fin 6) :
    ex42CycMech ε u x y =
      blockResMech (Fin 4) Ex42Block ex42CycResolution ex42CycAlpha ε
        (ex42CycResolutionEquiv u) x (ex42BlockEquiv.symm y) := by
  classical
  have hD0 : ((ex42CycAlpha (ex42CycResolutionEquiv 0).1 : ℕ) : ℝ) * (Real.exp ε - 1) +
      ((ex42CycResolutionEquiv 0).1.card : ℝ) = 2 * (Real.exp ε + 1) := by
    rw [ex42CycResolutionEquiv_apply, ex42CycAlpha_part, card_ex42CycPart]; norm_num; ring
  have hD1 : ((ex42CycAlpha (ex42CycResolutionEquiv 1).1 : ℕ) : ℝ) * (Real.exp ε - 1) +
      ((ex42CycResolutionEquiv 1).1.card : ℝ) = Real.exp ε + 1 := by
    rw [ex42CycResolutionEquiv_apply, ex42CycAlpha_part, card_ex42CycPart]; norm_num; ring
  rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1) with rfl | rfl <;>
    rcases (by fin_cases y <;> simp :
      y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (rw [blockResMech_apply_of_notMem _ _ _ x (fun h ↦ by
         have := (mem_ex42CycPart_iff _ _).mp h; revert this; decide)]
       simp [ex42CycMech_def])
    | (rw [blockResMech_apply_of_mem _ _ _ x ((mem_ex42CycPart_iff 0 _).mpr (by decide)), hD0]
       simp [ex42CycMech_def, ex42CycSubMechMat₁_apply_eq, ex42CycColIdx₁, mem_ex42Block_iff]
       split_ifs with h <;> simp [h])
    | (rw [blockResMech_apply_of_mem _ _ _ x ((mem_ex42CycPart_iff 1 _).mpr (by decide)), hD1]
       simp [ex42CycMech_def, ex42CycSubMechMat₂_apply_eq, ex42CycColIdx₂, mem_ex42Block_iff]
       split_ifs with h <;> simp [h])

/-- Active output sets of `ex42CycMech ε` match `Y₁ = {0, 3, 5, 2}` and `Y₂ = {1, 4}`
(`Dec_SS.tex:93`). -/
@[simp]
lemma activeOutputs_ex42CycMech {ε : ℝ} (hε : 0 ≤ ε) (u : Fin 2) :
    activeOutputs (ex42CycMech ε) u = match u with | 0 => {0, 3, 5, 2} | 1 => {1, 4} := by
  ext y; rw [mem_activeOutputs_iff]
  simp_rw [fun x ↦ ex42CycMech_eq_blockResMech ε u x y]
  rw [← mem_activeOutputs_iff, activeOutputs_blockResMech ex42CycResolution ex42CycAlpha hε]
  rw [ex42CycResolutionEquiv_apply, ex42BlockEquiv_symm_apply, mem_ex42CycPart_iff]
  fin_cases u <;> simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Active output cardinalities of `ex42CycMech ε`: `|Y₁| = 4` and `|Y₂| = 2`. -/
lemma card_activeOutputs_ex42CycMech {ε : ℝ} (hε : 0 ≤ ε) (u : Fin 2) :
    (activeOutputs (ex42CycMech ε) u).card = match u with | 0 => 4 | 1 => 2 := by
  rw [activeOutputs_ex42CycMech hε u]; fin_cases u <;> decide

/-- `(ex42CycPrior, ex42CycMech ε)` satisfies `IsSharedLDP` for `ε > 0`. -/
theorem isSharedLDP_ex42CycMech {ε : ℝ} (hε : 0 < ε) :
    IsSharedLDP ex42CycPrior (ex42CycMech ε) ε := by
  have heqP : ex42CycPrior = blockResPrior ex42CycResolution ∘ ex42CycResolutionEquiv :=
    funext ex42CycPrior_eq_blockResPrior
  have heqQ : ex42CycMech ε = fun u x y ↦
      blockResMech (Fin 4) Ex42Block ex42CycResolution ex42CycAlpha ε
        (ex42CycResolutionEquiv u) x (ex42BlockEquiv.symm y) := by
    ext u x y; exact ex42CycMech_eq_blockResMech ε u x y
  rw [heqP, heqQ]
  exact (isSharedLDP_blockResMech isResolution_ex42CycResolution.1 hε).comp_equiv
    ex42CycResolutionEquiv ex42BlockEquiv.symm

private lemma isDecompositionMap_ex42CycMech {ε : ℝ} (hε : 0 ≤ ε) :
    IsDecompositionMap ex42CycPrior (ex42CycMech ε) (fun x j ↦ ex42StochasticMatrix ε x j)
      (fun (_ : Fin 2) (y : Fin 6) ↦ y) := by
  classical
  rw [isDecompositionMap_iff]
  refine ⟨fun _ y₁ _ y₂ _ h ↦ h, fun x j ↦ ?_⟩
  rw [ex42StochasticMatrix_apply_eq_blockDesignMech, ← ex42BlockEquiv_symm_apply j]
  have hmap := isDecompositionMap_blockResMech (P := Fin 4) (L := Ex42Block) (r := 3) (k := 2)
    isResolution_ex42CycResolution.1 hε
  rw [hmap.eq_sum x (ex42BlockEquiv.symm j), ← ex42CycResolutionEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hact : ((activeOutputs (ex42CycMech ε) u).filter (fun y ↦ y = j)).map
        ex42BlockEquiv.symm.toEmbedding =
      (activeOutputs (blockResMech (Fin 4) Ex42Block ex42CycResolution ex42CycAlpha ε)
          (ex42CycResolutionEquiv u)).filter (fun y ↦ y = ex42BlockEquiv.symm j) := by
    ext ⟨b⟩
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
      activeOutputs_ex42CycMech hε u, activeOutputs_blockResMech ex42CycResolution ex42CycAlpha hε,
      ex42BlockEquiv_symm_apply, ex42CycResolutionEquiv_apply, mem_ex42CycPart_iff,
      Ex42Block.ext_iff]
    fin_cases u <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;>
      exact ⟨by rintro ⟨_, ⟨hy, rfl⟩, rfl⟩; exact ⟨hy, rfl⟩,
        by rintro ⟨hb, rfl⟩; exact ⟨b, ⟨hb, rfl⟩, rfl⟩⟩
  rw [← hact, Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ex42CycMech_eq_blockResMech, ex42CycPrior_eq_blockResPrior]; rfl

/-- `(ex42CycPrior, ex42CycMech ε)` is a decomposition of `ex42StochasticMatrix ε`
(`Dec_SS.tex:93`). -/
theorem isMechanismDecomposition_ex42CycMech {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition ex42CycPrior (ex42CycMech ε)
      (fun x j ↦ ex42StochasticMatrix ε x j) ε := by
  rw [isMechanismDecomposition_iff]
  exact ⟨isSharedLDP_ex42CycMech hε, isNoSharedLDP_ex42StochasticMatrix hε,
    _, isDecompositionMap_ex42CycMech hε.le⟩

/-- `(ex42CycPrior, ex42CycMech ε)` is also a decomposition of `subsetSelectionMech 4 2 ε`
via `ex42IsoHammingWeightVec.lineEquiv`. -/
theorem isMechanismDecomposition_ex42CycMech_subsetSelection {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition ex42CycPrior (ex42CycMech ε) (subsetSelectionMech 4 2 ε) ε := by
  classical
  rw [isMechanismDecomposition_iff]
  refine ⟨isSharedLDP_ex42CycMech hε, isNoSharedLDP_subsetSelection (by decide) (by decide) hε,
    fun _ y ↦ ex42IsoHammingWeightVec.lineEquiv ⟨y⟩, ?_⟩
  have hmap := isDecompositionMap_ex42CycMech hε.le
  rw [isDecompositionMap_iff]
  refine ⟨fun _ _ _ _ _ h ↦ Ex42Block.ext_iff.mp
    (ex42IsoHammingWeightVec.lineEquiv.injective h), fun x z ↦ ?_⟩
  obtain ⟨⟨j⟩, rfl⟩ := ex42IsoHammingWeightVec.lineEquiv.surjective z
  rw [← ex42StochasticMatrix_apply_eq_subsetSelectionMech, hmap.eq_sum x j]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y; simp [ex42IsoHammingWeightVec.lineEquiv.injective.eq_iff, Ex42Block.ext_iff]

/-- Induced estimator for the `(4, 2)` cyclic-shift resolution scheme. -/
noncomputable def ex42CycEstimator (n : ℕ) (ε : ℝ) : (Fin n → Fin 2 × Fin 6) → Fin 4 → ℝ :=
  decompEstimator (fun (_ : Fin 2) (y : Fin 6) ↦ y)
    (fun z x ↦ blockDesignEstimator n 4 2 Ex42Block ε (fun i ↦ ex42BlockEquiv.symm (z i)) x)

/-- Unfolding formula for `Papers.arxiv_2307_03962.ex42CycEstimator`. -/
lemma ex42CycEstimator_def (n : ℕ) (ε : ℝ) :
    ex42CycEstimator n ε = decompEstimator (fun (_ : Fin 2) (y : Fin 6) ↦ y)
      (fun z x ↦ blockDesignEstimator n 4 2 Ex42Block ε (fun i ↦ ex42BlockEquiv.symm (z i)) x) :=
  by rfl

/-- The `(4, 2)` cyclic-shift resolution estimator is unbiased and preserves the exact worst-case
loss `blockDesignRisk n 4 2 ε`. -/
theorem ex42Cyc_unbiased_and_loss {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedShared ex42CycPrior (ex42CycMech ε) (ex42CycEstimator n ε) ∧
      schemeLoss ex42CycPrior (ex42CycMech ε) (ex42CycEstimator n ε) =
        blockDesignRisk n 4 2 ε := by
  have hdec := isMechanismDecomposition_ex42CycMech hε
  have hmap := isDecompositionMap_ex42CycMech hε.le
  have hQnn : ∀ u x y, 0 ≤ ex42CycMech ε u x y :=
    fun u x y ↦ (hdec.isSharedLDP.isProbDist_Q u x).nonneg y
  rw [ex42CycEstimator_def, isUnbiasedShared_decompEstimator_iff hQnn hmap,
    schemeLoss_decompEstimator hQnn hmap]
  exact ⟨isUnbiasedNoShared_ex42StochasticMatrix hn hε,
    noSharedSchemeLoss_ex42StochasticMatrix hn hε⟩

/-- Communication cost of the `(4, 2)` cyclic-shift resolution scheme equals `5/3` bits, strictly
improving on `Real.logb 2 6` (`Dec_SS.tex:93`). -/
theorem commCost_ex42CycMech {ε : ℝ} (hε : 0 ≤ ε) :
    commCost ex42CycPrior (ex42CycMech ε) = 5 / 3 ∧
      commCost ex42CycPrior (ex42CycMech ε) < Real.logb 2 6 := by
  have hlog4 : Real.logb 2 (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hlog2 : Real.logb 2 (2 : ℕ) = 1 := by norm_num [Real.logb_self_eq_one]
  have heq : commCost ex42CycPrior (ex42CycMech ε) = 5 / 3 := by
    rw [commCost_def, Fin.sum_univ_two, card_activeOutputs_ex42CycMech hε 0,
      card_activeOutputs_ex42CycMech hε 1, ex42CycPrior_apply, ex42CycPrior_apply]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, hlog4, hlog2]; norm_num
  refine ⟨heq, heq ▸ (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr ?_⟩
  rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_mul (by positivity)]
  norm_num

end ExampleFourTwoCyclic

/-! ### General orbit resolution and cyclic-shift SS (`prop:cyc_res`) -/

section CyclicShiftResolution

/-- Pointwise coordinate formula (`\eqref{eq:induced_g_act}`) for the induced action of `G` on
`HammingWeightVec V k`: `(g • z)_x = z_{g⁻¹ • x}`. -/
theorem inducedGroupAction_vec_eq {G V : Type*} [Group G] [MulAction G V] [Fintype V] {k : ℕ}
    (g : G) (z : HammingWeightVec V k) (x : V) :
    (g • z).vec x = z.vec (g⁻¹ • x) :=
  smul_hammingWeightVec_vec g z x

/-- **Transitive orbit resolution**: whenever a finite group `G` acts
transitively on `V`, the orbit partition `orbitResolution G` of the induced action
`\eqref{eq:induced_g_act}` is a resolution of the complete `(v, k)`-design
`(V, HammingWeightVec V k)` (`1 ≤ k`), and each orbit `C` containing `z` has cardinality
`|G| / |G_z|` and index `α` satisfying `|V| * α = k * |C|`. -/
theorem orbitResolution_isResolution_completeDesign (G V : Type*) [Group G] [Fintype G]
    [MulAction G V] [MulAction.IsPretransitive G V] [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 1 ≤ k) :
    let R := orbitResolution G (L := HammingWeightVec V k)
    IsResolution V R ∧
      ∀ C ∈ R.parts, ∀ z ∈ C,
        C.card = Fintype.card G / Nat.card (MulAction.stabilizer G z) ∧
        ∃ α : ℕ, IsResolutionClass V C α ∧ Fintype.card V * α = k * C.card := by
  intro R
  have hres : IsResolution V R := orbitResolution_isResolution_hammingWeightVec G V hk
  have : IsLineRegular V (HammingWeightVec V k) k := isLineRegular_hammingWeightVec V k
  refine ⟨hres, fun C hC z hz ↦ ?_⟩
  obtain ⟨α, hα⟩ := hres.exists_isResolutionClass hC
  exact ⟨card_orbit_eq_card_div_stabilizer hC hz, α, hα,
    (hα.card_mul_eq_card_mul_alpha (k := k)).symm⟩

/-- The cyclic-shift action of `Multiplicative (Fin v)` on `Fin v` (`g • x = g.toAdd + x`) is
transitive for any `[NeZero v]`. -/
lemma isPretransitive_multiplicative_fin (v : ℕ) [NeZero v] :
    MulAction.IsPretransitive (Multiplicative (Fin v)) (Fin v) where
  exists_smul_eq x y := ⟨Multiplicative.ofAdd (y - x), by
    change (y - x) +ᵥ x = y
    simp [vadd_eq_add]⟩

/-- The cyclic-shift action of `Multiplicative (ZMod v)` on `ZMod v` (`g • x = g.toAdd + x`) is
transitive for any `v : ℕ`. -/
lemma isPretransitive_multiplicative_zmod (v : ℕ) :
    MulAction.IsPretransitive (Multiplicative (ZMod v)) (ZMod v) where
  exists_smul_eq x y := ⟨Multiplicative.ofAdd (y - x), by
    change (y - x) +ᵥ x = y
    simp [vadd_eq_add]⟩

/-- Cyclic-shift resolution `orbitResolution (Multiplicative (Fin v))` of the complete
`(v, k)`-design `(Fin v, HammingWeightVec (Fin v) k)`. -/
noncomputable def cyclicShiftResolution (v k : ℕ) [NeZero v] :
    Finpartition (Finset.univ : Finset (HammingWeightVec (Fin v) k)) :=
  orbitResolution (Multiplicative (Fin v))

/-- Unfolding formula for `Papers.arxiv_2307_03962.cyclicShiftResolution`. -/
lemma cyclicShiftResolution_def (v k : ℕ) [NeZero v] :
    cyclicShiftResolution v k =
      orbitResolution (Multiplicative (Fin v)) (L := HammingWeightVec (Fin v) k) := by rfl

/-- `cyclicShiftResolution v k` is a resolution of `(Fin v, HammingWeightVec (Fin v) k)` for
all `1 ≤ k` (`[NeZero v]`). -/
theorem isResolution_cyclicShiftResolution (v k : ℕ) [NeZero v] (hk : 1 ≤ k) :
    IsResolution (Fin v) (cyclicShiftResolution v k) := by
  have := isPretransitive_multiplicative_fin v
  exact orbitResolution_isResolution_hammingWeightVec (Multiplicative (Fin v)) (Fin v) hk

/-- Class index function `α(C)` chosen for `cyclicShiftResolution v k`. -/
noncomputable def cyclicShiftAlpha (v k : ℕ) [NeZero v] (hk : 1 ≤ k)
    (C : Finset (HammingWeightVec (Fin v) k)) : ℕ := by
  classical
  exact if h : C ∈ (cyclicShiftResolution v k).parts then
    ((isResolution_cyclicShiftResolution v k hk).exists_isResolutionClass h).choose
  else 1

/-- Unfolding formula for `Papers.arxiv_2307_03962.cyclicShiftAlpha`. -/
lemma cyclicShiftAlpha_def (v k : ℕ) [NeZero v] (hk : 1 ≤ k)
    (C : Finset (HammingWeightVec (Fin v) k)) :
    cyclicShiftAlpha v k hk C = by
      classical
      exact if h : C ∈ (cyclicShiftResolution v k).parts then
        ((isResolution_cyclicShiftResolution v k hk).exists_isResolutionClass h).choose
      else 1 := by rfl

/-- Every part `C ∈ (cyclicShiftResolution v k).parts` is a resolution class with index
`cyclicShiftAlpha v k hk C`. -/
lemma isResolutionClass_cyclicShiftAlpha (v k : ℕ) [NeZero v] (hk : 1 ≤ k) :
    ∀ C ∈ (cyclicShiftResolution v k).parts,
      IsResolutionClass (Fin v) C (cyclicShiftAlpha v k hk C) := fun C hC ↦ by
  classical
  simpa [cyclicShiftAlpha_def, hC] using
    ((isResolution_cyclicShiftResolution v k hk).exists_isResolutionClass hC).choose_spec

/-- Shared-randomness distribution `P_U` of the cyclic-shift resolution of `(v, k)`-SS. -/
noncomputable def cyclicShiftPrior (v k : ℕ) [NeZero v] :
    (cyclicShiftResolution v k).parts → ℝ :=
  blockResPrior (cyclicShiftResolution v k)

/-- Unfolding formula for `Papers.arxiv_2307_03962.cyclicShiftPrior`. -/
lemma cyclicShiftPrior_def (v k : ℕ) [NeZero v] :
    cyclicShiftPrior v k = blockResPrior (cyclicShiftResolution v k) := by rfl

/-- Shared-randomness channel `Q` of the cyclic-shift resolution of `(v, k, ε)`-SS. -/
noncomputable def cyclicShiftMech (v k : ℕ) [NeZero v] (hk : 1 ≤ k) (ε : ℝ) :
    (cyclicShiftResolution v k).parts → Fin v → HammingWeightVec (Fin v) k → ℝ :=
  blockResMech (Fin v) (HammingWeightVec (Fin v) k) (cyclicShiftResolution v k)
    (cyclicShiftAlpha v k hk) ε

/-- Unfolding formula for `Papers.arxiv_2307_03962.cyclicShiftMech`. -/
lemma cyclicShiftMech_def (v k : ℕ) [NeZero v] (hk : 1 ≤ k) (ε : ℝ) :
    cyclicShiftMech v k hk ε =
      blockResMech (Fin v) (HammingWeightVec (Fin v) k) (cyclicShiftResolution v k)
        (cyclicShiftAlpha v k hk) ε := by rfl

/-- Canonical estimator for the cyclic-shift resolution of `(n, v, k, ε)`-SS. -/
noncomputable def cyclicShiftEstimator (n v k : ℕ) [NeZero v] (ε : ℝ) :
    (Fin n → (cyclicShiftResolution v k).parts × HammingWeightVec (Fin v) k) → Fin v → ℝ :=
  blockResEstimator n v k (HammingWeightVec (Fin v) k) (cyclicShiftResolution v k) ε

/-- Unfolding formula for `Papers.arxiv_2307_03962.cyclicShiftEstimator`. -/
lemma cyclicShiftEstimator_def (n v k : ℕ) [NeZero v] (ε : ℝ) :
    cyclicShiftEstimator n v k ε =
      blockResEstimator n v k (HammingWeightVec (Fin v) k) (cyclicShiftResolution v k) ε :=
  by rfl

/-- `(cyclicShiftPrior v k, cyclicShiftMech v k hk ε)` is a mechanism decomposition of
`subsetSelectionMech v k ε` for all `1 ≤ k ≤ v` and `ε > 0`. -/
theorem cyclicShiftMech_isMechanismDecomposition (v k : ℕ) [NeZero v] (hk : 1 ≤ k) (hkv : k ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    IsMechanismDecomposition (cyclicShiftPrior v k) (cyclicShiftMech v k hk ε)
      (subsetSelectionMech v k ε) ε := by
  have : Nonempty (Fin v) := ⟨⟨0, NeZero.pos v⟩⟩
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv
  have : IsTactical (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) k :=
    hammingWeightVec_isTactical v hk
  rw [cyclicShiftPrior_def, cyclicShiftMech_def, subsetSelectionMech_def]
  exact isMechanismDecomposition_blockResMech (P := Fin v) (L := HammingWeightVec (Fin v) k)
    (r := (v - 1).choose (k - 1)) (k := k) (isResolutionClass_cyclicShiftAlpha v k hk) hε

/-- `cyclicShiftEstimator` is unbiased and achieves `blockDesignRisk n v k ε` (and
`unbiasedOptimalPUT n v ε` when `k = kStar v ε`) for `0 < n`, `1 ≤ k < v`, `ε > 0`. -/
theorem cyclicShiftEstimator_unbiased_and_loss (n v k : ℕ) [NeZero v] (hn : 0 < n) (hk : 1 ≤ k)
    (hkv : k < v) {ε : ℝ} (hε : 0 < ε) :
    IsUnbiasedShared (cyclicShiftPrior v k) (cyclicShiftMech v k hk ε)
        (cyclicShiftEstimator n v k ε) ∧
      schemeLoss (cyclicShiftPrior v k) (cyclicShiftMech v k hk ε)
          (cyclicShiftEstimator n v k ε) = blockDesignRisk n v k ε := by
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv.le
  have : IsTactical (Fin v) (HammingWeightVec (Fin v) k) ((v - 1).choose (k - 1)) k :=
    hammingWeightVec_isTactical v hk
  have : IsPairwiseBalanced (Fin v) (HammingWeightVec (Fin v) k)
      (if 2 ≤ k then (v - 2).choose (k - 2) else 0) :=
    (hammingWeightVec_isBlockDesign hk hkv.le).toIsPairwiseBalanced
  have hcls := isResolutionClass_cyclicShiftAlpha v k hk
  rw [cyclicShiftPrior_def, cyclicShiftMech_def, cyclicShiftEstimator_def]
  exact ⟨isUnbiasedShared_blockResMech (r := (v - 1).choose (k - 1)) (k := k)
      (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hn hk hkv hcls hε,
    schemeLoss_blockResMech (r := (v - 1).choose (k - 1)) (k := k)
      (m := if 2 ≤ k then (v - 2).choose (k - 2) else 0) hn hk hkv hcls hε⟩

/-- Upper bound (`Dec_SS.tex:147`): the communication cost of the cyclic-shift resolution of
`(v, k, ε)`-SS is at most `Real.logb 2 v` bits. -/
theorem commCost_cyclicShiftMech_le_logb_v (v k : ℕ) [NeZero v] (hk : 1 ≤ k) (hkv : k ≤ v)
    {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (cyclicShiftPrior v k) (cyclicShiftMech v k hk ε) ≤ Real.logb 2 (v : ℝ) := by
  have : Nonempty (Fin v) := ⟨⟨0, NeZero.pos v⟩⟩
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv
  have hPU := isProbDist_blockResPrior (cyclicShiftResolution v k)
  rw [cyclicShiftPrior_def, cyclicShiftMech_def, commCost_blockResMech_eq_sum _ _ hε]
  calc ∑ C ∈ (cyclicShiftResolution v k).parts,
        (C.card : ℝ) / (Fintype.card (HammingWeightVec (Fin v) k) : ℝ) * Real.logb 2 (C.card : ℝ)
      ≤ ∑ C ∈ (cyclicShiftResolution v k).parts,
          (C.card : ℝ) / (Fintype.card (HammingWeightVec (Fin v) k) : ℝ) * Real.logb 2 (v : ℝ) := by
        refine Finset.sum_le_sum fun C hC ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain ⟨z, hz⟩ := (cyclicShiftResolution v k).nonempty_of_mem_parts hC
        have hle_v : C.card ≤ v := by
          rw [card_orbit_eq_card_div_stabilizer hC hz, Fintype.card_multiplicative,
            Fintype.card_fin]
          exact Nat.div_le_self v _
        have hcpos : 0 < C.card := ((cyclicShiftResolution v k).nonempty_of_mem_parts hC).card_pos
        exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hcpos)
          (by exact_mod_cast hle_v)
    _ = Real.logb 2 (v : ℝ) := by
        rw [← Finset.sum_mul]
        have hsum1 : ∑ C ∈ (cyclicShiftResolution v k).parts,
            (C.card : ℝ) / (Fintype.card (HammingWeightVec (Fin v) k) : ℝ) = 1 := by
          rw [← Finset.sum_coe_sort (cyclicShiftResolution v k).parts
            (fun C ↦ (C.card : ℝ) / (Fintype.card (HammingWeightVec (Fin v) k) : ℝ))]
          simpa [blockResPrior_apply] using hPU.sum_eq_one
        rw [hsum1, one_mul]

private lemma smul_one_ex42Iso (j : Fin 6) :
    Multiplicative.ofAdd (1 : Fin 4) • ex42IsoHammingWeightVec.lineEquiv ⟨j⟩ =
      ex42IsoHammingWeightVec.lineEquiv
        ⟨match j with | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 2⟩ := by
  ext x
  rw [smul_hammingWeightVec_vec]
  change (ex42IsoHammingWeightVec.lineEquiv ⟨j⟩).vec ((-1 : Fin 4) + x) = _
  fin_cases j <;> fin_cases x <;> decide

private lemma smul_one_ex42Iso_mem (u : Fin 2) {b : Ex42Block} (hb : b ∈ ex42CycPart u) :
    ex42IsoHammingWeightVec.symm.lineEquiv
      (Multiplicative.ofAdd (1 : Fin 4) • ex42IsoHammingWeightVec.lineEquiv b) ∈
        ex42CycPart u := by
  rcases b with ⟨j⟩
  rw [mem_ex42CycPart_iff] at hb ⊢
  fin_cases u <;> fin_cases j <;>
    first
    | exact False.elim (by revert hb; decide)
    | (rw [smul_one_ex42Iso]
       simp only [Iso.symm_lineEquiv, Equiv.symm_apply_apply]
       decide)

private lemma smul_ex42Iso_mem_cycPart (g : Fin 4) (u : Fin 2) {b : Ex42Block}
    (hb : b ∈ ex42CycPart u) :
    ex42IsoHammingWeightVec.symm.lineEquiv
      (Multiplicative.ofAdd g • ex42IsoHammingWeightVec.lineEquiv b) ∈ ex42CycPart u := by
  have hpow : ∀ n : ℕ, ex42IsoHammingWeightVec.symm.lineEquiv
      ((Multiplicative.ofAdd (1 : Fin 4)) ^ n • ex42IsoHammingWeightVec.lineEquiv b) ∈
        ex42CycPart u := by
    intro n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [pow_succ', mul_smul]
      simpa [Iso.symm_lineEquiv] using smul_one_ex42Iso_mem u ih
  have hgn : Multiplicative.ofAdd g = (Multiplicative.ofAdd (1 : Fin 4)) ^ g.val := by
    rw [← ofAdd_nsmul]; congr 1; fin_cases g <;> decide
  rw [hgn]
  exact hpow g.val

/-- The `(4, 2)` cyclic-shift partition `ex42CycResolution` coincides with the transported
orbit partition of `cyclicShiftResolution 4 2` along `ex42IsoHammingWeightVec.symm`. -/
theorem ex42CycResolution_eq_orbitResolution :
    ex42IsoHammingWeightVec.symm.mapFinpartition (cyclicShiftResolution 4 2) =
      ex42CycResolution := by
  let P := ex42IsoHammingWeightVec.symm.mapFinpartition (cyclicShiftResolution 4 2)
  have hpart_mem : ∀ u : Fin 2, ex42CycPart u ∈ P.parts := by
    intro u
    let b₀ : Ex42Block := if u = 0 then ⟨0⟩ else ⟨1⟩
    let z₀ := ex42IsoHammingWeightVec.lineEquiv b₀
    let C₀ := (cyclicShiftResolution 4 2).part z₀
    have hC₀ : C₀ ∈ (cyclicShiftResolution 4 2).parts :=
      (cyclicShiftResolution 4 2).part_mem.mpr (Finset.mem_univ z₀)
    have hmap_eq : C₀.map ex42IsoHammingWeightVec.symm.lineEquiv.toEmbedding = ex42CycPart u := by
      ext b
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp only [C₀, cyclicShiftResolution_def, mem_part_orbitResolution_iff] at hz
        obtain ⟨g, rfl⟩ := hz
        obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
        refine smul_ex42Iso_mem_cycPart g u ?_
        rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1) with rfl | rfl <;>
          exact (mem_ex42CycPart_iff _ _).mpr (by decide)
      · intro hb
        refine ⟨ex42IsoHammingWeightVec.lineEquiv b, ?_, by simp⟩
        simp only [C₀, cyclicShiftResolution_def, mem_part_orbitResolution_iff]
        rw [mem_ex42CycPart_iff] at hb
        rcases b with ⟨j⟩
        rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1) with rfl | rfl <;>
          rcases (by fin_cases j <;> simp :
            j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl <;>
          solve
          | (exfalso; revert hb; decide)
          | (refine ⟨1, ?_⟩; simp [z₀, b₀])
          | (refine ⟨Multiplicative.ofAdd 1, ?_⟩; simp [z₀, b₀, smul_one_ex42Iso])
          | (refine ⟨Multiplicative.ofAdd 1 ^ 2, ?_⟩
             simp [z₀, b₀, pow_two, mul_smul, smul_one_ex42Iso])
          | (refine ⟨Multiplicative.ofAdd 1 ^ 3, ?_⟩
             simp [z₀, b₀, pow_succ, mul_smul, smul_one_ex42Iso])
    rw [← hmap_eq]
    simp only [P, Iso.parts_mapFinpartition, Finset.mem_map]
    refine ⟨C₀, hC₀, ?_⟩
    change ex42IsoHammingWeightVec.symm.lineFinsetOrderIso C₀ = _
    rw [Iso.lineFinsetOrderIso_apply]
  apply Finpartition.ext
  ext C
  constructor
  · intro hC
    obtain ⟨b, hb⟩ := P.nonempty_of_mem_parts hC
    have hcov : b ∈ ex42CycPart 0 ∨ b ∈ ex42CycPart 1 := by
      rw [mem_ex42CycPart_iff, mem_ex42CycPart_iff]; rcases b with ⟨j⟩; fin_cases j <;> decide
    rcases hcov with hb0 | hb1
    · have heq := P.eq_of_mem_parts hC (hpart_mem 0) hb hb0
      rw [heq, ex42CycResolution_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    · have heq := P.eq_of_mem_parts hC (hpart_mem 1) hb hb1
      rw [heq, ex42CycResolution_parts]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  · intro hC
    rw [ex42CycResolution_parts] at hC
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC
    exact hpart_mem u

end CyclicShiftResolution

/-! ### Exact communication cost of cyclic-shift SS (`prop:cyclicShiftComCost`) -/

section CyclicShiftCommCost

private lemma nsmul_one_fin_val (v : ℕ) [NeZero v] (n : ℕ) :
    (n • (1 : Fin v)).val = n % v := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_nsmul, one_nsmul, Fin.val_add, ih, Fin.val_one']; simp [Nat.add_mod]

private lemma nsmul_one_fin_self {v : ℕ} [NeZero v] (a : Fin v) : a.val • (1 : Fin v) = a :=
  Fin.ext (by rw [nsmul_one_fin_val, Nat.mod_eq_of_lt a.2])

private lemma zpowers_ofAdd_one_eq_top (v : ℕ) [NeZero v] :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : Fin v)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  refine ⟨(a.val : ℤ), ?_⟩
  change Multiplicative.ofAdd (1 : Fin v) ^ (a.val : ℤ) = Multiplicative.ofAdd a
  rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one_fin_self]

private lemma orderOf_ofAdd_one (v : ℕ) [NeZero v] :
    orderOf (Multiplicative.ofAdd (1 : Fin v)) = v := by
  rw [orderOf_eq_card_of_zpowers_eq_top (zpowers_ofAdd_one_eq_top v),
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fin]

/-- Canonical subgroup `⟨d⟩` of `Multiplicative (Fin v)` generated by `(ofAdd 1) ^ d`. -/
def cycSubgroup (v : ℕ) [NeZero v] (d : ℕ) : Subgroup (Multiplicative (Fin v)) :=
  Subgroup.zpowers ((Multiplicative.ofAdd (1 : Fin v)) ^ d)

/-- Unfolding formula for `Papers.arxiv_2307_03962.cycSubgroup`. -/
lemma cycSubgroup_def (v : ℕ) [NeZero v] (d : ℕ) :
    cycSubgroup v d = Subgroup.zpowers ((Multiplicative.ofAdd (1 : Fin v)) ^ d) := by rfl

private lemma card_cycSubgroup {v d : ℕ} [NeZero v] (hd : d ∣ v) :
    Nat.card (cycSubgroup v d) = v / d := by
  rw [cycSubgroup_def, Nat.card_zpowers, orderOf_pow, orderOf_ofAdd_one, Nat.gcd_eq_right hd]

private lemma cycSubgroup_le_iff {v d₁ d₂ : ℕ} [NeZero v] (hd₁ : d₁ ∣ v) (hd₂ : d₂ ∣ v) :
    cycSubgroup v d₁ ≤ cycSubgroup v d₂ ↔ d₂ ∣ d₁ := by
  refine ⟨fun hle ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hc := Subgroup.card_dvd_of_le hle
    rw [card_cycSubgroup hd₁, card_cycSubgroup hd₂] at hc
    obtain ⟨m, hm⟩ := hc
    refine ⟨m, Nat.mul_left_cancel (NeZero.pos v) ?_⟩
    calc v * d₁ = d₁ * (d₂ * (v / d₂)) := by rw [mul_comm, Nat.mul_div_cancel' hd₂]
      _ = d₂ * (d₁ * (v / d₁) * m) := by rw [hm]; ring
      _ = v * (d₂ * m) := by rw [Nat.mul_div_cancel' hd₁]; ring
  · rw [cycSubgroup_def, cycSubgroup_def, hm, pow_mul]
    exact Subgroup.zpowers_le_of_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m)

private lemma cycSubgroup_injOn (v : ℕ) [NeZero v] :
    Set.InjOn (cycSubgroup v) (v.divisors : Set ℕ) := fun _ h₁ _ h₂ heq ↦
  Nat.dvd_antisymm
    ((cycSubgroup_le_iff (Nat.dvd_of_mem_divisors h₂) (Nat.dvd_of_mem_divisors h₁)).mp heq.ge)
    ((cycSubgroup_le_iff (Nat.dvd_of_mem_divisors h₁) (Nat.dvd_of_mem_divisors h₂)).mp heq.le)

private lemma exists_unique_cycSubgroup (v : ℕ) [NeZero v]
    (H : Subgroup (Multiplicative (Fin v))) :
    ∃! d ∈ v.divisors, H = cycSubgroup v d := by
  obtain ⟨n, rfl⟩ := (Subgroup.le_zpowers_iff (Multiplicative.ofAdd (1 : Fin v)) H).mp
    (by rw [zpowers_ofAdd_one_eq_top]; exact le_top)
  let d := Nat.gcd v n
  have hdv : d ∣ v := Nat.gcd_dvd_left v n
  have hle : Subgroup.zpowers ((Multiplicative.ofAdd (1 : Fin v)) ^ n) ≤ cycSubgroup v d := by
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right v n
    rw [hm, pow_mul, cycSubgroup_def]
    exact Subgroup.zpowers_le_of_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m)
  have hcard : Nat.card (cycSubgroup v d) ≤
      Nat.card (Subgroup.zpowers ((Multiplicative.ofAdd (1 : Fin v)) ^ n)) := by
    rw [card_cycSubgroup hdv, Nat.card_zpowers, orderOf_pow, orderOf_ofAdd_one]
  have heq := Subgroup.eq_of_le_of_card_ge hle hcard
  have hd_mem : d ∈ v.divisors := Nat.mem_divisors.mpr ⟨hdv, NeZero.ne v⟩
  exact ⟨d, ⟨hd_mem, heq⟩, fun d' ⟨hd', heq'⟩ ↦
    cycSubgroup_injOn v hd' hd_mem (heq'.symm.trans heq)⟩

/-- Number `s_d` of weight-`k` binary vectors of length `v` stabilized by `cycSubgroup v d`. -/
noncomputable def cycStabFixCount (v : ℕ) [NeZero v] (k d : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (HammingWeightVec (Fin v) k)).filter
    fun z ↦ cycSubgroup v d ≤ MulAction.stabilizer (Multiplicative (Fin v)) z).card

/-- Unfolding formula for `Papers.arxiv_2307_03962.cycStabFixCount`. -/
lemma cycStabFixCount_def (v : ℕ) [NeZero v] (k d : ℕ) :
    cycStabFixCount v k d = by
      classical
      exact ((Finset.univ : Finset (HammingWeightVec (Fin v) k)).filter
        fun z ↦ cycSubgroup v d ≤ MulAction.stabilizer (Multiplicative (Fin v)) z).card := by rfl

/-- Number `n_d` of weight-`k` binary vectors of length `v` whose exact stabilizer is
`cycSubgroup v d`. -/
noncomputable def cycStabExactCount (v : ℕ) [NeZero v] (k d : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (HammingWeightVec (Fin v) k)).filter
    fun z ↦ MulAction.stabilizer (Multiplicative (Fin v)) z = cycSubgroup v d).card

/-- Unfolding formula for `Papers.arxiv_2307_03962.cycStabExactCount`. -/
lemma cycStabExactCount_def (v : ℕ) [NeZero v] (k d : ℕ) :
    cycStabExactCount v k d = by
      classical
      exact ((Finset.univ : Finset (HammingWeightVec (Fin v) k)).filter
        fun z ↦ MulAction.stabilizer (Multiplicative (Fin v)) z = cycSubgroup v d).card := by rfl

/-- Divisor-sum identity relating `s_d` and `n_e`: for every divisor `d` of `v`,
`cycStabFixCount v k d = ∑ e ∈ d.divisors, cycStabExactCount v k e`. -/
theorem cycStabFixCount_eq_sum_cycStabExactCount {v k d : ℕ} [NeZero v] (hd : d ∈ v.divisors) :
    cycStabFixCount v k d = ∑ e ∈ d.divisors, cycStabExactCount v k e := by
  classical
  have hdv : d ∣ v := Nat.dvd_of_mem_divisors hd
  have hd_ne : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  let stab : HammingWeightVec (Fin v) k → Subgroup (Multiplicative (Fin v)) :=
    fun z ↦ MulAction.stabilizer (Multiplicative (Fin v)) z
  have hpart :
      (Finset.univ : Finset (HammingWeightVec (Fin v) k)).filter
          (fun z ↦ cycSubgroup v d ≤ stab z) =
        d.divisors.biUnion (fun e ↦
          (Finset.univ : Finset (HammingWeightVec (Fin v) k)).filter
            (fun z ↦ stab z = cycSubgroup v e)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Nat.mem_divisors]
    obtain ⟨e₀, he₀, hze₀⟩ := (exists_unique_cycSubgroup v (stab z)).exists
    refine ⟨fun hle ↦ ⟨e₀, ⟨?_, hd_ne⟩, hze₀⟩, fun ⟨e, ⟨hed, _⟩, hze⟩ ↦ ?_⟩
    · rw [hze₀] at hle; exact (cycSubgroup_le_iff hdv (Nat.dvd_of_mem_divisors he₀)).mp hle
    · rw [hze]; exact (cycSubgroup_le_iff hdv (hed.trans hdv)).mpr hed
  have hdisj : (d.divisors : Set ℕ).PairwiseDisjoint (fun e ↦
      (Finset.univ : Finset (HammingWeightVec (Fin v) k)).filter
        (fun z ↦ stab z = cycSubgroup v e)) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_filter] at hz₁ hz₂
    exact hne (cycSubgroup_injOn v
      (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors he₁).trans hdv, NeZero.ne v⟩)
      (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors he₂).trans hdv, NeZero.ne v⟩)
      (hz₁.2.symm.trans hz₂.2))
  rw [cycStabFixCount_def, hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun e _ ↦ (cycStabExactCount_def v k e).symm

private lemma cycSubgroup_le_stabilizer_iff_modEq {v k d : ℕ} [NeZero v] (hd : d ∣ v)
    (z : HammingWeightVec (Fin v) k) :
    cycSubgroup v d ≤ MulAction.stabilizer (Multiplicative (Fin v)) z ↔
      ∀ x y : Fin v, x.1 % d = y.1 % d → z.vec x = z.vec y := by
  have hd_eq : (Multiplicative.ofAdd (1 : Fin v)) ^ d = Multiplicative.ofAdd (d • (1 : Fin v)) :=
    (ofAdd_nsmul d (1 : Fin v)).symm
  have hstep : cycSubgroup v d ≤ MulAction.stabilizer (Multiplicative (Fin v)) z ↔
      ∀ x : Fin v, z.vec x = z.vec (x + d • (1 : Fin v)) := by
    rw [cycSubgroup_def, hd_eq]
    constructor
    · intro h x
      have hmem := h (Subgroup.mem_zpowers (Multiplicative.ofAdd (d • (1 : Fin v))))
      rw [MulAction.mem_stabilizer_iff] at hmem
      have hvec := congrArg (fun w : HammingWeightVec (Fin v) k ↦ w.vec (x + d • 1)) hmem
      rw [smul_hammingWeightVec_vec] at hvec
      change z.vec ((-(d • (1 : Fin v))) +ᵥ (x + d • 1)) = z.vec (x + d • 1) at hvec
      simpa [vadd_eq_add] using hvec
    · intro h
      refine Subgroup.zpowers_le_of_mem ?_
      rw [MulAction.mem_stabilizer_iff]
      ext x
      rw [smul_hammingWeightVec_vec]
      change z.vec ((-(d • (1 : Fin v))) +ᵥ x) = z.vec x
      simpa [vadd_eq_add, sub_eq_neg_add] using h (x - d • 1)
  rw [hstep]
  refine ⟨fun h x y hxy ↦ ?_, fun h x ↦ h x (x + d • 1) ?_⟩
  · have hm_step : ∀ m : ℕ, ∀ x₀ : Fin v, z.vec x₀ = z.vec (x₀ + (m * d) • (1 : Fin v)) := by
      intro m x₀
      induction m with
      | zero => simp
      | succ m ih => rw [add_mul, one_mul, add_nsmul, ← add_assoc, ← h, ih]
    let r : Fin v := ⟨x.1 % d, lt_of_le_of_lt (Nat.mod_le x.1 d) x.2⟩
    have hdecomp : ∀ w : Fin v, w.1 % d = x.1 % d →
        w = r + (w.1 / d * d) • (1 : Fin v) := fun w hw ↦ Fin.ext (by
      rw [Fin.val_add]
      dsimp only [r]
      rw [nsmul_one_fin_val, Nat.add_mod_mod, ← hw, mul_comm (w.1 / d), Nat.mod_add_div,
        Nat.mod_eq_of_lt w.2])
    rw [hdecomp x rfl, hdecomp y hxy.symm, ← hm_step, ← hm_step]
  · rw [Fin.val_add, nsmul_one_fin_val, Nat.mod_mod_of_dvd _ hd, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_mod_iff hd).mpr dvd_rfl), add_zero, Nat.mod_mod]

private def finDivProdEquiv {v d : ℕ} [NeZero v] (hd : d ∣ v) :
    Fin d × Fin (v / d) ≃ Fin v where
  toFun p := ⟨p.1.1 + d * p.2.1, by
    calc p.1.1 + d * p.2.1 < d + d * p.2.1 := Nat.add_lt_add_right p.1.2 _
      _ = d * (p.2.1 + 1) := by ring
      _ ≤ d * (v / d) := Nat.mul_le_mul_left d p.2.2
      _ = v := Nat.mul_div_cancel' hd⟩
  invFun x := (⟨x.1 % d, Nat.mod_lt x.1 (Nat.pos_of_dvd_of_pos hd (NeZero.pos v))⟩,
    ⟨x.1 / d, Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hd]; exact x.2)⟩)
  left_inv p := by
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos v)
    ext <;> dsimp only
    · rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]
    · rw [Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt p.1.2, zero_add]
  right_inv x := Fin.ext (Nat.mod_add_div x.1 d)

private lemma finDivProdEquiv_mod {v d : ℕ} [NeZero v] (hd : d ∣ v) (p : Fin d × Fin (v / d)) :
    (finDivProdEquiv hd p).1 % d = p.1.1 := by
  change (p.1.1 + d * p.2.1) % d = p.1.1
  rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]

/-- Closed-form formula for `s_d` (`cycStabFixCount v k d`): for `d ∣ v`,
`cycStabFixCount v k d = if v / d ∣ k then d.choose (k / (v / d)) else 0`. -/
theorem cycStabFixCount_eq {v k d : ℕ} [NeZero v] (hd : d ∣ v) :
    cycStabFixCount v k d = if v / d ∣ k then d.choose (k / (v / d)) else 0 := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos v)
  have hvd_pos : 0 < v / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos v) hd) hd_pos
  let φ := finDivProdEquiv hd
  let i₀ : Fin (v / d) := ⟨0, hvd_pos⟩
  have hcard_pull : ∀ (f : Fin d → Bool),
      (Finset.univ.filter (fun x : Fin v ↦ f (φ.symm x).1 = true)).card =
        (Finset.univ.filter (fun j : Fin d ↦ f j = true)).card * (v / d) := fun f ↦ by
    have hbij : (Finset.univ.filter (fun x : Fin v ↦ f (φ.symm x).1 = true)).card =
        ((Finset.univ.filter fun j : Fin d ↦ f j = true) ×ˢ
          (Finset.univ : Finset (Fin (v / d)))).card :=
      Finset.card_bij (fun x _ ↦ φ.symm x)
        (fun x hx ↦ by
          rw [Finset.mem_filter] at hx
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩,
            Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ φ.symm.injective h)
        (fun p hp ↦ by
          rw [Finset.mem_product, Finset.mem_filter] at hp
          exact ⟨φ p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [φ.symm_apply_apply] using hp.1.2⟩, φ.symm_apply_apply p⟩)
    rw [hbij, Finset.card_product, Finset.card_fin]
  have hwt : ∀ z : HammingWeightVec (Fin v) k,
      cycSubgroup v d ≤ MulAction.stabilizer (Multiplicative (Fin v)) z →
      (Finset.univ.filter (fun j : Fin d ↦ z.vec (φ (j, i₀)) = true)).card * (v / d) = k := by
    intro z hz
    have hmod := (cycSubgroup_le_stabilizer_iff_modEq hd z).mp hz
    have hfilt : Finset.univ.filter (fun x : Fin v ↦ z.vec (φ ((φ.symm x).1, i₀)) = true) =
        Finset.univ.filter (fun x : Fin v ↦ z.vec x = true) :=
      Finset.filter_congr fun x _ ↦ by
        rw [hmod (φ ((φ.symm x).1, i₀)) x
          (by rw [finDivProdEquiv_mod, ← finDivProdEquiv_mod hd (φ.symm x), φ.apply_symm_apply])]
    rw [← hcard_pull (fun j ↦ z.vec (φ (j, i₀))), hfilt, z.card_eq]
  split_ifs with hdvd
  · let Sub := {z : HammingWeightVec (Fin v) k //
      cycSubgroup v d ≤ MulAction.stabilizer (Multiplicative (Fin v)) z}
    let e : Sub ≃ HammingWeightVec (Fin d) (k / (v / d)) :=
      { toFun := fun z ↦ ⟨fun j ↦ z.1.vec (φ (j, i₀)),
          Nat.mul_right_cancel hvd_pos ((hwt z.1 z.2).trans (Nat.div_mul_cancel hdvd).symm)⟩
        invFun := fun w ↦
          ⟨⟨fun x ↦ w.vec (φ.symm x).1, by
            rw [hcard_pull w.vec, w.card_eq, Nat.div_mul_cancel hdvd]⟩,
          (cycSubgroup_le_stabilizer_iff_modEq hd _).mpr fun x y hxy ↦
            congrArg w.vec (Fin.ext (by
              rw [← finDivProdEquiv_mod hd (φ.symm x), ← finDivProdEquiv_mod hd (φ.symm y),
                φ.apply_symm_apply, φ.apply_symm_apply, hxy]))⟩
        left_inv := fun z ↦ Subtype.ext (Configuration.HammingWeightVec.ext fun x ↦ by
          have hmod := (cycSubgroup_le_stabilizer_iff_modEq hd z.1).mp z.2
          exact hmod (φ ((φ.symm x).1, i₀)) x (by
            rw [finDivProdEquiv_mod, ← finDivProdEquiv_mod hd (φ.symm x), φ.apply_symm_apply]))
        right_inv := fun w ↦ Configuration.HammingWeightVec.ext fun j ↦ by
          dsimp only; rw [φ.symm_apply_apply] }
    rw [cycStabFixCount_def, ← Fintype.card_subtype, Fintype.card_congr e,
      card_hammingWeightVec, Fintype.card_fin]
  · rw [cycStabFixCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    exact hdvd ⟨(Finset.univ.filter fun j : Fin d ↦ z.vec (φ (j, i₀)) = true).card,
      by rw [mul_comm, hwt z hz]⟩

private lemma cycStabFixCount_div_eq {v k e : ℕ} [NeZero v] (he : e ∣ v) :
    cycStabFixCount v k (v / e) = if e ∣ k then (v / e).choose (k / e) else 0 := by
  rw [cycStabFixCount_eq (Nat.div_dvd_of_dvd he), Nat.div_div_self he (NeZero.ne v)]

private lemma cycStabExactCount_eq_moebius_sum {v k d : ℕ} [NeZero v] (hd : d ∈ v.divisors) :
    (cycStabExactCount v k d : ℝ) =
      ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℝ) * (cycStabFixCount v k e : ℝ) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := fun e ↦ (cycStabExactCount v k e : ℝ)) (g := fun e ↦ (cycStabFixCount v k e : ℝ))
    {m : ℕ | m ∣ v} (fun _ _ hmn hn ↦ hmn.trans hn)).mp fun m _ hmv ↦ by
      have h := cycStabFixCount_eq_sum_cycStabExactCount (k := k)
        (Nat.mem_divisors.mpr ⟨hmv, NeZero.ne v⟩)
      simpa [Nat.cast_sum] using (congrArg (Nat.cast (R := ℝ)) h).symm
  have hraw := hinv d (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦
    (ArithmeticFunction.moebius x : ℝ) * (cycStabFixCount v k y : ℝ))] at hraw
  exact hraw.symm

private lemma sum_divisors_moebius_mul_logb_eq {t : ℕ} :
    ∑ d' ∈ t.divisors, (ArithmeticFunction.moebius (t / d') : ℝ) * Real.logb 2 (d' : ℝ) =
      ArithmeticFunction.vonMangoldt t / Real.log 2 := by
  simp_rw [Real.logb, mul_div_assoc', ← Finset.sum_div]
  congr 1
  have hmul := congrArg (fun f : ArithmeticFunction ℝ ↦ f t)
    ArithmeticFunction.log_mul_moebius_eq_vonMangoldt
  rw [ArithmeticFunction.mul_apply] at hmul
  simp_rw [ArithmeticFunction.intCoe_apply] at hmul
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦
    ArithmeticFunction.log x * (ArithmeticFunction.moebius y : ℝ))] at hmul
  simpa [ArithmeticFunction.log_apply, mul_comm] using hmul

private lemma sum_divisors_double_swap {v : ℕ} (hv : v ≠ 0) (A B C : ℕ → ℝ) :
    ∑ d ∈ v.divisors, (∑ e ∈ d.divisors, A (d / e) * B e) * C (v / d) =
      ∑ e ∈ v.divisors, B e * ∑ d' ∈ (v / e).divisors, A ((v / e) / d') * C d' := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ ↦ ⟨x.2, v / x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ hx
    rw [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisors] at hx ⊢
    dsimp only at *
    have hev : e ∣ v := hx.2.1.trans hx.1.1
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hev (Nat.pos_of_ne_zero hv)
    refine ⟨⟨hev, hv⟩, (Nat.dvd_div_iff_mul_dvd hev).mpr
      ((Nat.mul_dvd_mul_right hx.2.1 (v / d)).trans (Nat.mul_div_cancel' hx.1.1).dvd),
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hev) he_pos).ne'⟩
  · rintro ⟨d₁, e₁⟩ hx₁ ⟨d₂, e₂⟩ hx₂ h
    rw [Finset.mem_sigma] at hx₁ hx₂
    have he : e₁ = e₂ := congrArg Sigma.fst h
    have hd' : v / d₁ = v / d₂ := by simpa using congrArg Sigma.snd h
    have hd : d₁ = d₂ := by
      have h1 := congrArg (v / ·) hd'
      rwa [Nat.div_div_self (Nat.dvd_of_mem_divisors hx₁.1) hv,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hx₂.1) hv] at h1
    subst he; subst hd; rfl
  · rintro ⟨e, d'⟩ hy
    rw [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisors] at hy
    dsimp only at hy
    have hed' : e * d' ∣ v := (Nat.dvd_div_iff_mul_dvd hy.1.1).mp hy.2.1
    have hd'v : d' ∣ v := dvd_trans (dvd_mul_left d' e) hed'
    have hdiv_ne : v / d' ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd'v)
      (Nat.pos_of_dvd_of_pos hd'v (Nat.pos_of_ne_zero hv))).ne'
    refine ⟨⟨v / d', e⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hd'v, hv⟩, Nat.mem_divisors.mpr
      ⟨(Nat.dvd_div_iff_mul_dvd hd'v).mpr (mul_comm d' e ▸ hed'), hdiv_ne⟩⟩, ?_⟩
    dsimp only; rw [Nat.div_div_self hd'v hv]
  · rintro ⟨d, e⟩ hx
    rw [Finset.mem_sigma] at hx
    dsimp only at *
    have hdv : d ∣ v := Nat.dvd_of_mem_divisors hx.1
    have hed : e ∣ d := Nat.dvd_of_mem_divisors hx.2
    have hev : e ∣ v := hed.trans hdv
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hev (Nat.pos_of_ne_zero hv)
    have hvd_pos : 0 < v / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hdv)
      (Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hv))
    obtain ⟨m, hm⟩ := hed
    have hve : v / e = m * (v / d) := Nat.mul_left_cancel he_pos (by
      calc e * (v / e) = v := Nat.mul_div_cancel' hev
        _ = d * (v / d) := (Nat.mul_div_cancel' hdv).symm
        _ = e * (m * (v / d)) := by rw [hm]; ring)
    have hA : d / e = (v / e) / (v / d) := by
      nth_rw 1 [hm]
      rw [Nat.mul_div_cancel_left m he_pos, hve, Nat.mul_div_cancel m hvd_pos]
    rw [hA]; ring

private lemma sum_cycStabExactCount_mul_logb_eq (v k : ℕ) [NeZero v] (hk : 1 ≤ k) :
    ∑ d ∈ v.divisors, (cycStabExactCount v k d : ℝ) * Real.logb 2 ((v / d : ℕ) : ℝ) =
      ∑ p ∈ (Nat.gcd v k).primeFactors,
        ∑ i ∈ Finset.Icc 1 ((Nat.gcd v k).factorization p),
          ((v / p ^ i).choose (k / p ^ i) : ℝ) * Real.logb 2 (p : ℝ) := by
  let g := Nat.gcd v k
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_right v hk).ne'
  have hv_ne : v ≠ 0 := NeZero.ne v
  calc ∑ d ∈ v.divisors, (cycStabExactCount v k d : ℝ) * Real.logb 2 ((v / d : ℕ) : ℝ)
      = ∑ d ∈ v.divisors, (∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℝ) *
          (cycStabFixCount v k e : ℝ)) * Real.logb 2 ((v / d : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun d hd ↦ by rw [cycStabExactCount_eq_moebius_sum hd]
    _ = ∑ e ∈ v.divisors, (cycStabFixCount v k e : ℝ) * ∑ d' ∈ (v / e).divisors,
          (ArithmeticFunction.moebius ((v / e) / d') : ℝ) * Real.logb 2 (d' : ℝ) :=
        sum_divisors_double_swap hv_ne (fun t ↦ (ArithmeticFunction.moebius t : ℝ))
          (fun e ↦ (cycStabFixCount v k e : ℝ)) (fun t ↦ Real.logb 2 (t : ℝ))
    _ = ∑ e ∈ v.divisors, (cycStabFixCount v k e : ℝ) *
          (ArithmeticFunction.vonMangoldt (v / e) / Real.log 2) := by
        simp_rw [sum_divisors_moebius_mul_logb_eq]
    _ = ∑ e ∈ v.divisors, (cycStabFixCount v k (v / e) : ℝ) *
          (ArithmeticFunction.vonMangoldt e / Real.log 2) :=
        Finset.sum_bij (fun e _ ↦ v / e)
          (fun e he ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hv_ne⟩)
          (fun e₁ he₁ e₂ he₂ h ↦ by
            have h1 := congrArg (v / ·) h
            rwa [Nat.div_div_self (Nat.dvd_of_mem_divisors he₁) hv_ne,
              Nat.div_div_self (Nat.dvd_of_mem_divisors he₂) hv_ne] at h1)
          (fun e he ↦ ⟨v / e, Nat.mem_divisors.mpr
            ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hv_ne⟩,
            Nat.div_div_self (Nat.dvd_of_mem_divisors he) hv_ne⟩)
          (fun e he ↦ by rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hv_ne])
    _ = ∑ e ∈ g.divisors,
          ((v / e).choose (k / e) : ℝ) * (ArithmeticFunction.vonMangoldt e / Real.log 2) := by
        refine (Finset.sum_subset (Nat.divisors_subset_of_dvd hv_ne (Nat.gcd_dvd_left v k))
          fun e he he_g ↦ ?_).symm.trans (Finset.sum_congr rfl fun e he_g ↦ ?_)
        · have hev := Nat.dvd_of_mem_divisors he
          rw [cycStabFixCount_div_eq hev]
          split_ifs with h
          · exact absurd (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hev h, hg_ne⟩) he_g
          · simp
        · have he_dvd := Nat.dvd_of_mem_divisors he_g
          rw [cycStabFixCount_div_eq (he_dvd.trans (Nat.gcd_dvd_left v k))]
          split_ifs with h
          · rfl
          · exact absurd (he_dvd.trans (Nat.gcd_dvd_right v k)) h
    _ = ∑ e ∈ g.divisors.filter IsPrimePow,
          ((v / e).choose (k / e) : ℝ) * (ArithmeticFunction.vonMangoldt e / Real.log 2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
        rw [Finset.mem_filter] at he
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp ↦ he ⟨‹_›, hpp⟩),
          zero_div, mul_zero]
    _ = ∑ p ∈ g.primeFactors, ∑ i ∈ Finset.Icc 1 (g.factorization p),
          ((v / p ^ i).choose (k / p ^ i) : ℝ) * Real.logb 2 (p : ℝ) := by
        rw [Finset.sum_sigma']
        refine (Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ ↦ x.1 ^ x.2) ?_ ?_ ?_ ?_).symm
        · rintro ⟨p, i⟩ hx
          rw [Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc] at hx
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨(hx.1.1.pow_dvd_iff_le_factorization hg_ne).mpr hx.2.2, hg_ne⟩,
            hx.1.1.isPrimePow.pow (by omega)⟩
        · rintro ⟨p₁, i₁⟩ hx₁ ⟨p₂, i₂⟩ hx₂ heq
          rw [Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc] at hx₁ hx₂
          have hp_eq : p₁ = p₂ := ((Nat.dvd_prime hx₂.1.1).mp
            (hx₁.1.1.dvd_of_dvd_pow (heq ▸ dvd_pow_self p₁ (by omega)))).resolve_left
              hx₁.1.1.ne_one
          subst hp_eq
          have hi_eq : i₁ = i₂ := Nat.pow_right_injective hx₁.1.1.two_le heq
          subst hi_eq; rfl
        · rintro e he
          rw [Finset.mem_filter, Nat.mem_divisors] at he
          obtain ⟨p, i, hp, hi, rfl⟩ := (isPrimePow_nat_iff e).mp he.2
          exact ⟨⟨p, i⟩, Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
            dvd_trans (dvd_pow_self p hi.ne') he.1.1, hg_ne⟩,
            Finset.mem_Icc.mpr ⟨hi, (hp.pow_dvd_iff_le_factorization hg_ne).mp he.1.1⟩⟩, rfl⟩
        · rintro ⟨p, i⟩ hx
          rw [Finset.mem_sigma, Nat.mem_primeFactors, Finset.mem_Icc] at hx
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hx.1.1, Real.logb]

/-- **Exact communication cost of cyclic-shift subset selection**: for `[NeZero v]`, `1 ≤ k ≤
v`, and `0 ≤ ε`,
`commCost (cyclicShiftPrior v k) (cyclicShiftMech v k hk ε) =`
`Real.logb 2 v - (1 / choose v k) * ∑_{p ∣ gcd v k} ∑_{i=1}^{β_p} choose (v/p^i) (k/p^i) log₂ p`. -/
theorem commCost_cyclicShiftMech (v k : ℕ) [NeZero v] (hk : 1 ≤ k) (hkv : k ≤ v)
    {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (cyclicShiftPrior v k) (cyclicShiftMech v k hk ε) =
      Real.logb 2 (v : ℝ) -
        (1 / (Nat.choose v k : ℝ)) *
          ∑ p ∈ (Nat.gcd v k).primeFactors,
            ∑ i ∈ Finset.Icc 1 ((Nat.gcd v k).factorization p),
              ((v / p ^ i).choose (k / p ^ i) : ℝ) * Real.logb 2 (p : ℝ) := by
  classical
  have : Nonempty (Fin v) := ⟨⟨0, NeZero.pos v⟩⟩
  have : Nonempty (HammingWeightVec (Fin v) k) := hammingWeightVec_nonempty hkv
  let R := cyclicShiftResolution v k
  have hcard_L : Fintype.card (HammingWeightVec (Fin v) k) = v.choose k :=
    card_hammingWeightVec_fin v k
  have hb_pos : (0 : ℝ) < v.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkv)
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  let stab : HammingWeightVec (Fin v) k → Subgroup (Multiplicative (Fin v)) :=
    fun z ↦ MulAction.stabilizer (Multiplicative (Fin v)) z
  have hpart_sum :
      (∑ C ∈ R.parts, (C.card : ℝ) * Real.logb 2 (C.card : ℝ)) =
        (v.choose k : ℝ) * Real.logb 2 (v : ℝ) -
          ∑ z : HammingWeightVec (Fin v) k, Real.logb 2 (Nat.card (stab z) : ℝ) := by
    have h1 : ∀ C ∈ R.parts, (C.card : ℝ) * Real.logb 2 (C.card : ℝ) =
        ∑ z ∈ C, (Real.logb 2 (v : ℝ) - Real.logb 2 (Nat.card (stab z) : ℝ)) := fun C hC ↦ by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hC_card : C.card = v / Nat.card (stab z) := by
        have h0 := card_orbit_eq_card_div_stabilizer hC hz
        rwa [Fintype.card_multiplicative, Fintype.card_fin] at h0
      have hdvd : Nat.card (stab z) ∣ v := by
        simpa using Subgroup.card_subgroup_dvd_card (stab z)
      have hs_ne : (Nat.card (stab z) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdvd (NeZero.pos v)).ne'
      rw [hC_card, Nat.cast_div hdvd hs_ne, Real.logb_div hv_ne hs_ne]
    rw [Finset.sum_congr rfl h1]
    have hdisj : (R.parts : Set (Finset (HammingWeightVec (Fin v) k))).PairwiseDisjoint id :=
      Finset.supIndep_iff_pairwiseDisjoint.mp R.supIndep
    change (∑ C ∈ R.parts, ∑ z ∈ id C,
        (Real.logb 2 (v : ℝ) - Real.logb 2 (Nat.card (stab z) : ℝ))) = _
    rw [← Finset.sum_biUnion hdisj, ← Finset.sup_eq_biUnion, R.sup_parts,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_L, nsmul_eq_mul]
  have hfib :
      (∑ z : HammingWeightVec (Fin v) k, Real.logb 2 (Nat.card (stab z) : ℝ)) =
        ∑ d ∈ v.divisors, (cycStabExactCount v k d : ℝ) * Real.logb 2 ((v / d : ℕ) : ℝ) := by
    let dOf : HammingWeightVec (Fin v) k → ℕ := fun z ↦
      (exists_unique_cycSubgroup v (stab z)).choose
    have hdOf_spec : ∀ z, dOf z ∈ v.divisors ∧ stab z = cycSubgroup v (dOf z) := fun z ↦
      (exists_unique_cycSubgroup v (stab z)).choose_spec.1
    have hdOf_eq : ∀ z {d}, d ∈ v.divisors → stab z = cycSubgroup v d → dOf z = d :=
      fun z _ hd hzd ↦ ((exists_unique_cycSubgroup v (stab z)).choose_spec.2 _ ⟨hd, hzd⟩).symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := v.divisors) (fun z _ ↦ (hdOf_spec z).1)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hfilt_eq :
        Finset.univ.filter (fun z : HammingWeightVec (Fin v) k ↦ dOf z = d) =
          Finset.univ.filter (fun z : HammingWeightVec (Fin v) k ↦ stab z = cycSubgroup v d) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h ▸ (hdOf_spec z).2, fun h ↦ hdOf_eq z hd h⟩
    have hterm : ∀ z ∈ Finset.univ.filter (fun z : HammingWeightVec (Fin v) k ↦ dOf z = d),
        Real.logb 2 (Nat.card (stab z) : ℝ) = Real.logb 2 ((v / d : ℕ) : ℝ) := fun z hz ↦ by
      rw [hfilt_eq, Finset.mem_filter] at hz
      rw [hz.2, card_cycSubgroup (Nat.dvd_of_mem_divisors hd)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfilt_eq, ← cycStabExactCount_def,
      nsmul_eq_mul]
  rw [cyclicShiftPrior_def, cyclicShiftMech_def, commCost_blockResMech_eq_sum _ _ hε]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hcard_L]
  rw [hpart_sum, hfib, sum_cycStabExactCount_mul_logb_eq v k hk]
  field_simp [hb_pos.ne']

/-- Verification on `(4, 2)`: `commCost_cyclicShiftMech` evaluates to `5 / 3` bits, matching
`commCost_ex42CycMech`. -/
theorem commCost_cyclicShiftMech_four_two {ε : ℝ} (hε : 0 ≤ ε) :
    commCost (cyclicShiftPrior 4 2) (cyclicShiftMech 4 2 (by decide) ε) = 5 / 3 := by
  rw [commCost_cyclicShiftMech 4 2 (by decide) (by decide) hε,
    show Nat.gcd 4 2 = 2 by decide, Nat.Prime.primeFactors Nat.prime_two, Finset.sum_singleton,
    Nat.Prime.factorization_self Nat.prime_two, Finset.Icc_self, Finset.sum_singleton, pow_one]
  have hch : Nat.choose 4 2 = 6 := by decide
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  norm_num [hch, hlog4, Real.logb_self_eq_one]

end CyclicShiftCommCost

end Papers.arxiv_2307_03962
