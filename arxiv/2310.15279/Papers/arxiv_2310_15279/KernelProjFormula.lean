module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Dukes, Kate Nimegeers,
   "The linear system for Sudoku and a fractional completion threshold",
   arXiv:2310.15279 (arXiv:2310.15279v3), https://arxiv.org/abs/2310.15279,
   DOI: https://doi.org/10.5802/alco.375. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15279.RelationCalculus
public import Papers.arxiv_2310_15279.RankAndKernel

import Papers.arxiv_2310_15279.SpectralEigenvalues
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 69-Relation Formula for the Kernel Orthogonal Projector

Explicit coherent-configuration expansion for `K = kernelProj h w` (`arXiv:2310.15279v3`,
Section 4.3), together with the eigenvector criterion `relMat_mulVec_of_gen` on the kernel
generators of `normalMatrix h w`, proved under standard Lean axioms:

- `relMat_mulVec_kerVecRow`, `relMat_mulVec_kerVecCol`, `relMat_mulVec_kerVecSym`,
  `relMat_mulVec_kerVecBox`, `relMat_mulVec_kerVecRowBundle`, `relMat_mulVec_kerVecColBundle`,
  `relMat_mulVec_of_gen`: characterization of `relMat c` acting on `ker (normalMatrix h w)`.
- `kCoeff`: the 69 exact polynomial coefficients of `12 * (h * w)^2 * kernelProj h w`.
- `kernelProj_eq_sum_edgeRelAdj`, `kernelProj_apply`: exact formula for `kernelProj h w`.
-/

public section

namespace Papers.arxiv_2310_15279

open scoped Matrix

/-! ### Cleared-denominator coefficients of `kernelProj h w` -/

/-- Cleared-denominator coefficient `12 * (h * w)^2 * c_r` of `kernelProj h w` on relation
`r : Fin 69`. -/
def kCoeff (h w : ℕ) (r : Fin 69) : ℝ :=
  let hr : ℝ := h; let wr : ℝ := w
  match r.1 with
  | 0 => 18 * hr * wr - 4 * hr - 4 * wr - 1
  | 1 | 3 => 12 * hr * wr - 4 * hr - 4 * wr - 1
  | 2 | 16 => 6 * hr * wr - 4 * wr - 1
  | 4 => 6 * hr * wr - 4 * hr - 4 * wr - 1
  | 5 | 18 => -4 * wr - 1
  | 6 | 32 => 6 * hr * wr - 4 * hr - 1
  | 7 | 34 => -4 * hr - 1
  | 8 | 20 | 36 | 40 | 44 | 48 | 52 | 56 | 60 => -1
  | 9 | 12 => -6 * hr * wr + 2 * wr + 1
  | 10 | 13 => 2 * wr + 1
  | 11 | 14 | 23 | 26 | 28 | 30 => 1
  | 15 => 6 * hr * wr ^ 2 + 8 * hr * wr - 4 * wr - 1
  | 17 => 6 * hr * wr ^ 2 + 2 * hr * wr - 4 * wr - 1
  | 19 | 35 | 47 | 51 | 55 | 59 => 2 * hr * wr - 1
  | 21 | 24 => -6 * hr * wr + 2 * hr + 1
  | 22 | 25 => 2 * hr + 1
  | 27 | 29 => -4 * hr * wr + 1
  | 31 => 6 * hr ^ 2 * wr + 8 * hr * wr - 4 * hr - 1
  | 33 => 6 * hr ^ 2 * wr + 2 * hr * wr - 4 * hr - 1
  | 37 | 41 => -6 * hr * wr + 2 * hr + 2 * wr - 1
  | 38 | 42 | 46 | 50 => 2 * wr - 1
  | 39 | 43 | 54 | 58 => 2 * hr - 1
  | 45 | 49 => -6 * hr * wr ^ 2 + 2 * hr * wr + 2 * wr - 1
  | 53 | 57 => -6 * hr ^ 2 * wr + 2 * hr * wr + 2 * hr - 1
  | 61 => 6 * hr ^ 2 * wr + 6 * hr * wr ^ 2 + 2 * hr * wr - 4 * hr - 4 * wr + 3
  | 62 => 6 * hr * wr - 4 * hr - 4 * wr + 3
  | 63 => 6 * hr * wr ^ 2 - 4 * hr * wr - 4 * wr + 3
  | 64 => 3 - 4 * wr
  | 65 => 6 * hr ^ 2 * wr - 4 * hr * wr - 4 * hr + 3
  | 66 => 3 - 4 * hr
  | 67 => -4 * hr * wr + 3
  | _ => 3

/-- Definitional expansion of `kCoeff`. -/
lemma kCoeff_def (h w : ℕ) (r : Fin 69) :
    kCoeff h w r =
      let hr : ℝ := h; let wr : ℝ := w
      match r.1 with
      | 0 => 18 * hr * wr - 4 * hr - 4 * wr - 1
      | 1 | 3 => 12 * hr * wr - 4 * hr - 4 * wr - 1
      | 2 | 16 => 6 * hr * wr - 4 * wr - 1
      | 4 => 6 * hr * wr - 4 * hr - 4 * wr - 1
      | 5 | 18 => -4 * wr - 1
      | 6 | 32 => 6 * hr * wr - 4 * hr - 1
      | 7 | 34 => -4 * hr - 1
      | 8 | 20 | 36 | 40 | 44 | 48 | 52 | 56 | 60 => -1
      | 9 | 12 => -6 * hr * wr + 2 * wr + 1
      | 10 | 13 => 2 * wr + 1
      | 11 | 14 | 23 | 26 | 28 | 30 => 1
      | 15 => 6 * hr * wr ^ 2 + 8 * hr * wr - 4 * wr - 1
      | 17 => 6 * hr * wr ^ 2 + 2 * hr * wr - 4 * wr - 1
      | 19 | 35 | 47 | 51 | 55 | 59 => 2 * hr * wr - 1
      | 21 | 24 => -6 * hr * wr + 2 * hr + 1
      | 22 | 25 => 2 * hr + 1
      | 27 | 29 => -4 * hr * wr + 1
      | 31 => 6 * hr ^ 2 * wr + 8 * hr * wr - 4 * hr - 1
      | 33 => 6 * hr ^ 2 * wr + 2 * hr * wr - 4 * hr - 1
      | 37 | 41 => -6 * hr * wr + 2 * hr + 2 * wr - 1
      | 38 | 42 | 46 | 50 => 2 * wr - 1
      | 39 | 43 | 54 | 58 => 2 * hr - 1
      | 45 | 49 => -6 * hr * wr ^ 2 + 2 * hr * wr + 2 * wr - 1
      | 53 | 57 => -6 * hr ^ 2 * wr + 2 * hr * wr + 2 * hr - 1
      | 61 => 6 * hr ^ 2 * wr + 6 * hr * wr ^ 2 + 2 * hr * wr - 4 * hr - 4 * wr + 3
      | 62 => 6 * hr * wr - 4 * hr - 4 * wr + 3
      | 63 => 6 * hr * wr ^ 2 - 4 * hr * wr - 4 * wr + 3
      | 64 => 3 - 4 * wr
      | 65 => 6 * hr ^ 2 * wr - 4 * hr * wr - 4 * hr + 3
      | 66 => 3 - 4 * hr
      | 67 => -4 * hr * wr + 3
      | _ => 3 := by rfl

private lemma fin2_val_zero : (0 : Fin 2).1 = 0 := by rfl
private lemma fin2_val_one : (1 : Fin 2).1 = 1 := by rfl
private lemma fin3_val_zero : (0 : Fin 3).1 = 0 := by rfl
private lemma fin3_val_one : (1 : Fin 3).1 = 1 := by rfl
private lemma fin3_val_two : (2 : Fin 3).1 = 2 := by rfl
private lemma fin4_val_zero : (0 : Fin 4).1 = 0 := by rfl
private lemma fin4_val_one : (1 : Fin 4).1 = 1 := by rfl
private lemma fin4_val_two : (2 : Fin 4).1 = 2 := by rfl
private lemma fin4_val_three : (3 : Fin 4).1 = 3 := by rfl

/-- Lookup lemma evaluating `kCoeff h w ⟨n, hp⟩` for concrete numerals `0..68` without expanding
the full 69-branch pattern match. -/
lemma kCoeff_val_eq (h w : ℕ) :
    (∀ hp : 0 < 69, kCoeff h w ⟨0, hp⟩ = 18 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 1 < 69, kCoeff h w ⟨1, hp⟩ = 12 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 2 < 69, kCoeff h w ⟨2, hp⟩ = 6 * (h : ℝ) * w - 4 * w - 1) ∧
    (∀ hp : 3 < 69, kCoeff h w ⟨3, hp⟩ = 12 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 4 < 69, kCoeff h w ⟨4, hp⟩ = 6 * (h : ℝ) * w - 4 * h - 4 * w - 1) ∧
    (∀ hp : 5 < 69, kCoeff h w ⟨5, hp⟩ = -4 * (w : ℝ) - 1) ∧
    (∀ hp : 6 < 69, kCoeff h w ⟨6, hp⟩ = 6 * (h : ℝ) * w - 4 * h - 1) ∧
    (∀ hp : 7 < 69, kCoeff h w ⟨7, hp⟩ = -4 * (h : ℝ) - 1) ∧
    (∀ hp : 8 < 69, kCoeff h w ⟨8, hp⟩ = -1) ∧
    (∀ hp : 9 < 69, kCoeff h w ⟨9, hp⟩ = -6 * (h : ℝ) * w + 2 * w + 1) ∧
    (∀ hp : 10 < 69, kCoeff h w ⟨10, hp⟩ = 2 * (w : ℝ) + 1) ∧
    (∀ hp : 11 < 69, kCoeff h w ⟨11, hp⟩ = 1) ∧
    (∀ hp : 12 < 69, kCoeff h w ⟨12, hp⟩ = -6 * (h : ℝ) * w + 2 * w + 1) ∧
    (∀ hp : 13 < 69, kCoeff h w ⟨13, hp⟩ = 2 * (w : ℝ) + 1) ∧
    (∀ hp : 14 < 69, kCoeff h w ⟨14, hp⟩ = 1) ∧
    (∀ hp : 15 < 69, kCoeff h w ⟨15, hp⟩ = 6 * (h : ℝ) * (w : ℝ) ^ 2 + 8 * h * w - 4 * w - 1) ∧
    (∀ hp : 16 < 69, kCoeff h w ⟨16, hp⟩ = 6 * (h : ℝ) * w - 4 * w - 1) ∧
    (∀ hp : 17 < 69, kCoeff h w ⟨17, hp⟩ = 6 * (h : ℝ) * (w : ℝ) ^ 2 + 2 * h * w - 4 * w - 1) ∧
    (∀ hp : 18 < 69, kCoeff h w ⟨18, hp⟩ = -4 * (w : ℝ) - 1) ∧
    (∀ hp : 19 < 69, kCoeff h w ⟨19, hp⟩ = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 20 < 69, kCoeff h w ⟨20, hp⟩ = -1) ∧
    (∀ hp : 21 < 69, kCoeff h w ⟨21, hp⟩ = -6 * (h : ℝ) * w + 2 * h + 1) ∧
    (∀ hp : 22 < 69, kCoeff h w ⟨22, hp⟩ = 2 * (h : ℝ) + 1) ∧
    (∀ hp : 23 < 69, kCoeff h w ⟨23, hp⟩ = 1) ∧
    (∀ hp : 24 < 69, kCoeff h w ⟨24, hp⟩ = -6 * (h : ℝ) * w + 2 * h + 1) ∧
    (∀ hp : 25 < 69, kCoeff h w ⟨25, hp⟩ = 2 * (h : ℝ) + 1) ∧
    (∀ hp : 26 < 69, kCoeff h w ⟨26, hp⟩ = 1) ∧
    (∀ hp : 27 < 69, kCoeff h w ⟨27, hp⟩ = -4 * (h : ℝ) * w + 1) ∧
    (∀ hp : 28 < 69, kCoeff h w ⟨28, hp⟩ = 1) ∧
    (∀ hp : 29 < 69, kCoeff h w ⟨29, hp⟩ = -4 * (h : ℝ) * w + 1) ∧
    (∀ hp : 30 < 69, kCoeff h w ⟨30, hp⟩ = 1) ∧
    (∀ hp : 31 < 69, kCoeff h w ⟨31, hp⟩ = 6 * (h : ℝ) ^ 2 * w + 8 * h * w - 4 * h - 1) ∧
    (∀ hp : 32 < 69, kCoeff h w ⟨32, hp⟩ = 6 * (h : ℝ) * w - 4 * h - 1) ∧
    (∀ hp : 33 < 69, kCoeff h w ⟨33, hp⟩ = 6 * (h : ℝ) ^ 2 * w + 2 * h * w - 4 * h - 1) ∧
    (∀ hp : 34 < 69, kCoeff h w ⟨34, hp⟩ = -4 * (h : ℝ) - 1) ∧
    (∀ hp : 35 < 69, kCoeff h w ⟨35, hp⟩ = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 36 < 69, kCoeff h w ⟨36, hp⟩ = -1) ∧
    (∀ hp : 37 < 69, kCoeff h w ⟨37, hp⟩ = -6 * (h : ℝ) * w + 2 * h + 2 * w - 1) ∧
    (∀ hp : 38 < 69, kCoeff h w ⟨38, hp⟩ = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 39 < 69, kCoeff h w ⟨39, hp⟩ = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 40 < 69, kCoeff h w ⟨40, hp⟩ = -1) ∧
    (∀ hp : 41 < 69, kCoeff h w ⟨41, hp⟩ = -6 * (h : ℝ) * w + 2 * h + 2 * w - 1) ∧
    (∀ hp : 42 < 69, kCoeff h w ⟨42, hp⟩ = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 43 < 69, kCoeff h w ⟨43, hp⟩ = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 44 < 69, kCoeff h w ⟨44, hp⟩ = -1) ∧
    (∀ hp : 45 < 69, kCoeff h w ⟨45, hp⟩ = -6 * (h : ℝ) * (w : ℝ) ^ 2 + 2 * h * w + 2 * w - 1) ∧
    (∀ hp : 46 < 69, kCoeff h w ⟨46, hp⟩ = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 47 < 69, kCoeff h w ⟨47, hp⟩ = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 48 < 69, kCoeff h w ⟨48, hp⟩ = -1) ∧
    (∀ hp : 49 < 69, kCoeff h w ⟨49, hp⟩ = -6 * (h : ℝ) * (w : ℝ) ^ 2 + 2 * h * w + 2 * w - 1) ∧
    (∀ hp : 50 < 69, kCoeff h w ⟨50, hp⟩ = 2 * (w : ℝ) - 1) ∧
    (∀ hp : 51 < 69, kCoeff h w ⟨51, hp⟩ = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 52 < 69, kCoeff h w ⟨52, hp⟩ = -1) ∧
    (∀ hp : 53 < 69, kCoeff h w ⟨53, hp⟩ = -6 * (h : ℝ) ^ 2 * w + 2 * h * w + 2 * h - 1) ∧
    (∀ hp : 54 < 69, kCoeff h w ⟨54, hp⟩ = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 55 < 69, kCoeff h w ⟨55, hp⟩ = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 56 < 69, kCoeff h w ⟨56, hp⟩ = -1) ∧
    (∀ hp : 57 < 69, kCoeff h w ⟨57, hp⟩ = -6 * (h : ℝ) ^ 2 * w + 2 * h * w + 2 * h - 1) ∧
    (∀ hp : 58 < 69, kCoeff h w ⟨58, hp⟩ = 2 * (h : ℝ) - 1) ∧
    (∀ hp : 59 < 69, kCoeff h w ⟨59, hp⟩ = 2 * (h : ℝ) * w - 1) ∧
    (∀ hp : 60 < 69, kCoeff h w ⟨60, hp⟩ = -1) ∧
    (∀ hp : 61 < 69, kCoeff h w ⟨61, hp⟩ =
      6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w - 4 * h - 4 * w + 3) ∧
    (∀ hp : 62 < 69, kCoeff h w ⟨62, hp⟩ = 6 * (h : ℝ) * w - 4 * h - 4 * w + 3) ∧
    (∀ hp : 63 < 69, kCoeff h w ⟨63, hp⟩ = 6 * (h : ℝ) * (w : ℝ) ^ 2 - 4 * h * w - 4 * w + 3) ∧
    (∀ hp : 64 < 69, kCoeff h w ⟨64, hp⟩ = 3 - 4 * (w : ℝ)) ∧
    (∀ hp : 65 < 69, kCoeff h w ⟨65, hp⟩ = 6 * (h : ℝ) ^ 2 * w - 4 * h * w - 4 * h + 3) ∧
    (∀ hp : 66 < 69, kCoeff h w ⟨66, hp⟩ = 3 - 4 * (h : ℝ)) ∧
    (∀ hp : 67 < 69, kCoeff h w ⟨67, hp⟩ = -4 * (h : ℝ) * w + 3) ∧
    (∀ hp : 68 < 69, kCoeff h w ⟨68, hp⟩ = 3) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Action of `relMat c` on kernel generators -/

private lemma sum_ite_eq_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) (f : α → β → ℝ) :
    (∑ x : α, ∑ y : β, if x = a then f x y else 0) = ∑ y : β, f a y := by
  rw [Finset.sum_comm]; simp

private lemma sum_ite_neg {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] (f : α → β → ℝ) :
    (∑ x : α, ∑ y : β, if P x y then -f x y else 0) =
      -(∑ x : α, ∑ y : β, if P x y then f x y else 0) := by
  simp_rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring

private lemma sum_ite_and_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : α → Prop) [DecidablePred P] (b : β) (f : α → β → ℝ) :
    (∑ x : α, ∑ y : β, if P x ∧ y = b then f x y else 0) =
      ∑ x ∈ Finset.univ.filter P, f x b := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : P x <;> simp [h]

private lemma c_eq_congr (c : Fin 69 → ℝ) {m n : ℕ} (hm : m < 69) (hn : n < 69) (h : m = n) :
    c ⟨m, hm⟩ = c ⟨n, hn⟩ :=
  congrArg c (Fin.ext h)

/-- Criterion for `relMat c *ᵥ kerVecRow i = α • kerVecRow i`. -/
lemma relMat_mulVec_kerVecRow {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (c : Fin 69 → ℝ) (α : ℝ)
    (h1a : ∀ a : Fin 3, (c ⟨3 * a.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨3 * a.1 + 1, by omega⟩ +
      (w : ℝ) * ((h : ℝ) - 1) * c ⟨3 * a.1 + 2, by omega⟩) -
      (h * w : ℝ) * c ⟨9 + a.1, by omega⟩ = if a = 0 then α else 0)
    (h1b : ∀ a : Fin 3, (h * w : ℝ) * c ⟨12 + a.1, by omega⟩ -
      (c ⟨15 + 2 * a.1, by omega⟩ + ((h * w : ℝ) - 1) * c ⟨15 + 2 * a.1 + 1, by omega⟩) =
      if a = 0 then -α else 0)
    (h1c : (c 24 + ((w : ℝ) - 1) * c 25 + (w : ℝ) * ((h : ℝ) - 1) * c 26) -
      (c 29 + ((h * w : ℝ) - 1) * c 30) = 0)
    (h1d : (w : ℝ) * (c 41 + ((h : ℝ) - 1) * c 42) - (c 49 + ((h * w : ℝ) - 1) * c 50) = 0)
    (h1e : (w : ℝ) * (c 43 + ((h : ℝ) - 1) * c 44) - (c 51 + ((h * w : ℝ) - 1) * c 52) = 0)
    (i : Fin (h * w)) :
    relMat (h := h) (w := w) c *ᵥ kerVecRow i = α • kerVecRow i := by
  have hn : 1 ≤ h * w := Nat.mul_pos hh hw
  ext e; rw [Matrix.mulVec, dotProduct, sum_sudokuEdge, Pi.smul_apply, smul_eq_mul]
  simp only [relMat_apply, kerVecRow_rc, kerVecRow_rs, kerVecRow_cs, kerVecRow_bs,
    mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_neg,
    sum_ite_neg (P := fun x _ ↦ x = i), sum_ite_eq_fst, ← sub_eq_add_neg]
  rcases e with ⟨i₀, j₀⟩ | ⟨i₀, k₀⟩ | ⟨j₀, k₀⟩ | ⟨ℓ₀, k₀⟩
  · simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_rs]
    rw [sum_colRel hh hw j₀ (fun b ↦ c ⟨3 * (rowRel i₀ i).1 + b.1, by omega⟩)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    by_cases hi : i₀ = i
    · subst hi; simpa [rowRel_self] using h1a 0
    · have hrb : rowRel i₀ i ≠ 0 := by rw [rowRel_def, ite_eq_right hi]; split_ifs <;> simp
      simpa [hi, hrb] using h1a (rowRel i₀ i)
  · simp only [edgeRelIdx_rs_rc, edgeRelIdx_rs_rs]
    rw [sum_eqBit hn k₀ (fun s ↦ c ⟨15 + 2 * (rowRel i₀ i).1 + s.1, by omega⟩)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    by_cases hi : i₀ = i
    · subst hi; simpa [rowRel_self] using h1b 0
    · have hrb : rowRel i₀ i ≠ 0 := by rw [rowRel_def, ite_eq_right hi]; split_ifs <;> simp
      simpa [hi, hrb] using h1b (rowRel i₀ i)
  · simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_rs]
    rw [sum_colRel hh hw j₀ (fun b ↦ c ⟨24 + b.1, by omega⟩),
      sum_eqBit hn k₀ (fun s ↦ c ⟨29 + s.1, by omega⟩)]
    simpa [Nat.cast_mul] using h1c
  · simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_rs]
    rw [sum_boxRel_sudokuBox_right hh ℓ₀ i (fun b ↦ c ⟨41 + b.1, by omega⟩),
      sum_eqBit hn k₀
        (fun s ↦ c ⟨49 + 2 * (eqBit (boxRowBundle ℓ₀) (rowBundle i)).1 + s.1, by omega⟩)]
    by_cases hb : boxRowBundle ℓ₀ = rowBundle i
    · simpa [hb, eqBit_self, Nat.cast_mul] using h1d
    · have hbit : eqBit (boxRowBundle ℓ₀) (rowBundle i) = 1 := eqBit_eq_one hb
      simpa [hb, hbit, Nat.cast_mul] using h1e

/-- Criterion for `relMat c *ᵥ kerVecCol j = α • kerVecCol j`. -/
lemma relMat_mulVec_kerVecCol {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (c : Fin 69 → ℝ) (α : ℝ)
    (h2a : ∀ b : Fin 3, (c ⟨b.1, by omega⟩ + ((h : ℝ) - 1) * c ⟨3 + b.1, by omega⟩ +
      (h : ℝ) * ((w : ℝ) - 1) * c ⟨6 + b.1, by omega⟩) -
      (h * w : ℝ) * c ⟨21 + b.1, by omega⟩ = if b = 0 then α else 0)
    (h2b : (c 12 + ((h : ℝ) - 1) * c 13 + (h : ℝ) * ((w : ℝ) - 1) * c 14) -
      (c 27 + ((h * w : ℝ) - 1) * c 28) = 0)
    (h2c : ∀ b : Fin 3, (h * w : ℝ) * c ⟨24 + b.1, by omega⟩ -
      (c ⟨31 + 2 * b.1, by omega⟩ + ((h * w : ℝ) - 1) * c ⟨31 + 2 * b.1 + 1, by omega⟩) =
      if b = 0 then -α else 0)
    (h2d : (h : ℝ) * (c 41 + ((w : ℝ) - 1) * c 43) - (c 57 + ((h * w : ℝ) - 1) * c 58) = 0)
    (h2e : (h : ℝ) * (c 42 + ((w : ℝ) - 1) * c 44) - (c 59 + ((h * w : ℝ) - 1) * c 60) = 0)
    (j : Fin (h * w)) :
    relMat (h := h) (w := w) c *ᵥ kerVecCol j = α • kerVecCol j := by
  have hn : 1 ≤ h * w := Nat.mul_pos hh hw
  ext e; rw [Matrix.mulVec, dotProduct, sum_sudokuEdge, Pi.smul_apply, smul_eq_mul]
  simp only [relMat_apply, kerVecCol_rc, kerVecCol_rs, kerVecCol_cs, kerVecCol_bs,
    mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_neg, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sum_ite_neg (P := fun x _ ↦ x = j), sum_ite_eq_fst,
    ← sub_eq_add_neg]
  rcases e with ⟨i₀, j₀⟩ | ⟨i₀, k₀⟩ | ⟨j₀, k₀⟩ | ⟨ℓ₀, k₀⟩
  · simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_cs]
    rw [sum_rowRel hh hw i₀ (fun a ↦ c ⟨3 * a.1 + (colRel j₀ j).1, by omega⟩)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    by_cases hj : j₀ = j
    · subst hj; simpa [colRel_self] using h2a 0
    · have hcb : colRel j₀ j ≠ 0 := by rw [colRel_def, ite_eq_right hj]; split_ifs <;> simp
      simpa [hj, hcb] using h2a (colRel j₀ j)
  · simp only [edgeRelIdx_rs_rc, edgeRelIdx_rs_cs]
    rw [sum_rowRel hh hw i₀ (fun a ↦ c ⟨12 + a.1, by omega⟩),
      sum_eqBit hn k₀ (fun s ↦ c ⟨27 + s.1, by omega⟩)]
    simpa [Nat.cast_mul] using h2b
  · simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_cs]
    rw [sum_eqBit hn k₀ (fun s ↦ c ⟨31 + 2 * (colRel j₀ j).1 + s.1, by omega⟩)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    by_cases hj : j₀ = j
    · subst hj; simpa [colRel_self] using h2c 0
    · have hcb : colRel j₀ j ≠ 0 := by rw [colRel_def, ite_eq_right hj]; split_ifs <;> simp
      simpa [hj, hcb] using h2c (colRel j₀ j)
  · simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_cs]
    rw [sum_boxRel_sudokuBox_left hw ℓ₀ j (fun b ↦ c ⟨41 + b.1, by omega⟩),
      sum_eqBit hn k₀
        (fun s ↦ c ⟨57 + 2 * (eqBit (boxColBundle ℓ₀) (colBundle j)).1 + s.1, by omega⟩)]
    by_cases hb : boxColBundle ℓ₀ = colBundle j
    · simpa [hb, eqBit_self, Nat.cast_mul] using h2d
    · have hbit : eqBit (boxColBundle ℓ₀) (colBundle j) = 1 := eqBit_eq_one hb
      simpa [hb, hbit, Nat.cast_mul] using h2e

/-- Criterion for `relMat c *ᵥ kerVecSym k = α • kerVecSym k`. -/
lemma relMat_mulVec_kerVecSym {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (c : Fin 69 → ℝ) (α : ℝ)
    (h3a : (c 9 + ((h : ℝ) - 1) * c 10 + (h : ℝ) * ((w : ℝ) - 1) * c 11) -
      (c 21 + ((w : ℝ) - 1) * c 22 + (w : ℝ) * ((h : ℝ) - 1) * c 23) = 0)
    (h3b : ∀ s : Fin 2, (c ⟨15 + s.1, by omega⟩ + ((h : ℝ) - 1) * c ⟨17 + s.1, by omega⟩ +
      (h : ℝ) * ((w : ℝ) - 1) * c ⟨19 + s.1, by omega⟩) -
      (h * w : ℝ) * c ⟨27 + s.1, by omega⟩ = if s = 0 then α else 0)
    (h3c : ∀ s : Fin 2, (h * w : ℝ) * c ⟨29 + s.1, by omega⟩ -
      (c ⟨31 + s.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨33 + s.1, by omega⟩ +
        (w : ℝ) * ((h : ℝ) - 1) * c ⟨35 + s.1, by omega⟩) = if s = 0 then -α else 0)
    (h3d : ∀ s : Fin 2,
      ((h : ℝ) * c ⟨49 + s.1, by omega⟩ + (h : ℝ) * ((w : ℝ) - 1) * c ⟨51 + s.1, by omega⟩) -
      ((w : ℝ) * c ⟨57 + s.1, by omega⟩ + (w : ℝ) * ((h : ℝ) - 1) * c ⟨59 + s.1, by omega⟩) = 0)
    (k : Fin (h * w)) :
    relMat (h := h) (w := w) c *ᵥ kerVecSym k = α • kerVecSym k := by
  ext e; rw [Matrix.mulVec, dotProduct, sum_sudokuEdge, Pi.smul_apply, smul_eq_mul]
  simp only [relMat_apply, kerVecSym_rc, kerVecSym_rs, kerVecSym_cs, kerVecSym_bs,
    mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, mul_neg,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rcases e with ⟨i₀, j₀⟩ | ⟨i₀, k₀⟩ | ⟨j₀, k₀⟩ | ⟨ℓ₀, k₀⟩
  · simp only [edgeRelIdx_rc_rs, edgeRelIdx_rc_cs]
    rw [sum_rowRel hh hw i₀ (fun a ↦ c ⟨9 + a.1, by omega⟩),
      sum_colRel hh hw j₀ (fun b ↦ c ⟨21 + b.1, by omega⟩)]; simpa using h3a
  · simp only [edgeRelIdx_rs_rs, edgeRelIdx_rs_cs]
    rw [sum_rowRel hh hw i₀ (fun a ↦ c ⟨15 + 2 * a.1 + (eqBit k₀ k).1, by omega⟩)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    by_cases hk : k₀ = k
    · subst hk; simpa [eqBit_self] using h3b 0
    · have hb : eqBit k₀ k = 1 := eqBit_eq_one hk
      simpa [hk, hb] using h3b 1
  · simp only [edgeRelIdx_cs_rs, edgeRelIdx_cs_cs]
    rw [sum_colRel hh hw j₀ (fun b ↦ c ⟨31 + 2 * b.1 + (eqBit k₀ k).1, by omega⟩)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    by_cases hk : k₀ = k
    · subst hk; simpa [eqBit_self] using h3c 0
    · have hb : eqBit k₀ k = 1 := eqBit_eq_one hk
      simpa [hk, hb] using h3c 1
  · simp only [edgeRelIdx_bs_rs, edgeRelIdx_bs_cs]
    rw [sum_eqBit_rowBundle hw (boxRowBundle ℓ₀)
        (fun u ↦ c ⟨49 + 2 * u.1 + (eqBit k₀ k).1, by omega⟩),
      sum_eqBit_colBundle hh (boxColBundle ℓ₀)
        (fun v ↦ c ⟨57 + 2 * v.1 + (eqBit k₀ k).1, by omega⟩)]
    simpa using h3d (eqBit k₀ k)

/-- Criterion for `relMat c *ᵥ kerVecBox ℓ = α • kerVecBox ℓ`. -/
lemma relMat_mulVec_kerVecBox {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) (c : Fin 69 → ℝ) (α : ℝ)
    (h4a : (c 0 + ((w : ℝ) - 1) * c 1 + ((h : ℝ) - 1) * (c 3 + ((w : ℝ) - 1) * c 4)) -
      (h * w : ℝ) * c 37 = α)
    (h4b : ((w : ℝ) * c 2 + ((h : ℝ) - 1) * ((w : ℝ) * c 5)) - (h * w : ℝ) * c 38 = 0)
    (h4c : (h : ℝ) * (c 6 + ((w : ℝ) - 1) * c 7) - (h * w : ℝ) * c 39 = 0)
    (h4d : (h : ℝ) * ((w : ℝ) * c 8) - (h * w : ℝ) * c 40 = 0)
    (h4e : (w : ℝ) * (c 12 + ((h : ℝ) - 1) * c 13) - (c 45 + ((h * w : ℝ) - 1) * c 46) = 0)
    (h4f : (w : ℝ) * ((h : ℝ) * c 14) - (c 47 + ((h * w : ℝ) - 1) * c 48) = 0)
    (h4g : (h : ℝ) * (c 24 + ((w : ℝ) - 1) * c 25) - (c 53 + ((h * w : ℝ) - 1) * c 54) = 0)
    (h4h : (h : ℝ) * ((w : ℝ) * c 26) - (c 55 + ((h * w : ℝ) - 1) * c 56) = 0)
    (h4i : ∀ b : Fin 4, (h * w : ℝ) * c ⟨41 + b.1, by omega⟩ -
      (c ⟨61 + 2 * b.1, by omega⟩ + ((h * w : ℝ) - 1) * c ⟨61 + 2 * b.1 + 1, by omega⟩) =
      if b = 0 then -α else 0)
    (ℓ : Fin (h * w)) :
    relMat (h := h) (w := w) c *ᵥ kerVecBox ℓ = α • kerVecBox ℓ := by
  have hn : 1 ≤ h * w := Nat.mul_pos hh hw
  ext e; rw [Matrix.mulVec, dotProduct, sum_sudokuEdge, Pi.smul_apply, smul_eq_mul]
  simp only [relMat_apply, kerVecBox_rc, kerVecBox_rs, kerVecBox_cs, kerVecBox_bs,
    mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_neg,
    sum_ite_neg (P := fun x _ ↦ x = ℓ), sum_ite_eq_fst, ← sub_eq_add_neg]
  rw [show (∑ i, ∑ j, if sudokuBox i j = ℓ then c (edgeRelIdx e (.rc i j)) else 0) =
      ∑ p ∈ boxCells ℓ, c (edgeRelIdx e (.rc p.1 p.2)) by
    rw [← Fintype.sum_prod_type (f := fun p : Fin (h * w) × Fin (h * w) ↦
      if sudokuBox p.1 p.2 = ℓ then c (edgeRelIdx e (.rc p.1 p.2)) else 0),
      ← Finset.sum_filter, ← boxCells_def]]
  rcases e with ⟨i₀, j₀⟩ | ⟨i₀, k₀⟩ | ⟨j₀, k₀⟩ | ⟨ℓ₀, k₀⟩
  · simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_bs, kerVecBox_rc, sudokuBox_eq_iff]
    rw [sum_boxCells_prod, Finset.sum_congr rfl fun i _ ↦ sum_colRel_inBundle hw j₀
      (boxColBundle ℓ) (fun b ↦ c ⟨3 * (rowRel i₀ i).1 + b.1, by omega⟩)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      boxRel_eq_ite, boxRowBundle_sudokuBox, boxColBundle_sudokuBox, fin3_val_zero, fin3_val_one,
      fin3_val_two, add_zero]
    by_cases hb1 : rowBundle i₀ = boxRowBundle ℓ <;> by_cases hb2 : colBundle j₀ = boxColBundle ℓ
    · simp only [hb1, hb2, and_self, ite_true, mul_one]
      rw [sum_rowRel_inBundle hh i₀ (boxRowBundle ℓ)
        (fun a ↦ c ⟨3 * a.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨3 * a.1 + 1, by omega⟩)]
      simpa [hb1] using h4a
    · simp only [hb1, hb2, and_false, ite_false, mul_zero]
      rw [sum_rowRel_inBundle hh i₀ (boxRowBundle ℓ) (fun a ↦ (w : ℝ) * c ⟨3 * a.1 + 2, by omega⟩)]
      simpa [hb1] using h4b
    · simp only [hb1, hb2, false_and, ite_true, ite_false, mul_zero]
      rw [sum_rowRel_inBundle hh i₀ (boxRowBundle ℓ)
        (fun a ↦ c ⟨3 * a.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨3 * a.1 + 1, by omega⟩)]
      simpa [hb1] using h4c
    · simp only [hb1, hb2, and_self, ite_false, mul_zero]
      rw [sum_rowRel_inBundle hh i₀ (boxRowBundle ℓ) (fun a ↦ (w : ℝ) * c ⟨3 * a.1 + 2, by omega⟩)]
      simpa [hb1] using h4d
  · simp only [edgeRelIdx_rs_rc, edgeRelIdx_rs_bs]
    rw [sum_boxCells_prod]
    have hsum1 : ∑ i ∈ rowsInBundle h (boxRowBundle ℓ),
        ∑ _j ∈ colsInBundle w (boxColBundle ℓ), c ⟨12 + (rowRel i₀ i).1, by omega⟩ =
        (w : ℝ) * ∑ i ∈ rowsInBundle h (boxRowBundle ℓ), c ⟨12 + (rowRel i₀ i).1, by omega⟩ := by
      rw [Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_const, card_colsInBundle, nsmul_eq_mul],
        ← Finset.mul_sum]
    rw [hsum1, sum_rowRel_inBundle hh i₀ (boxRowBundle ℓ) (fun a ↦ c ⟨12 + a.1, by omega⟩),
      sum_eqBit hn k₀
        (fun s ↦ c ⟨45 + 2 * (eqBit (rowBundle i₀) (boxRowBundle ℓ)).1 + s.1, by omega⟩)]
    by_cases hb1 : rowBundle i₀ = boxRowBundle ℓ
    · simpa [hb1, eqBit_self, Nat.cast_mul] using h4e
    · have hb : eqBit (rowBundle i₀) (boxRowBundle ℓ) = 1 := eqBit_eq_one hb1
      simpa [hb1, hb, Nat.cast_mul] using h4f
  · simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_bs]
    rw [sum_boxCells_prod, Finset.sum_comm]
    have hsum1 : ∑ j ∈ colsInBundle w (boxColBundle ℓ),
        ∑ _i ∈ rowsInBundle h (boxRowBundle ℓ), c ⟨24 + (colRel j₀ j).1, by omega⟩ =
        (h : ℝ) * ∑ j ∈ colsInBundle w (boxColBundle ℓ), c ⟨24 + (colRel j₀ j).1, by omega⟩ := by
      rw [Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_const, card_rowsInBundle, nsmul_eq_mul],
        ← Finset.mul_sum]
    rw [hsum1, sum_colRel_inBundle hw j₀ (boxColBundle ℓ) (fun b ↦ c ⟨24 + b.1, by omega⟩),
      sum_eqBit hn k₀
        (fun s ↦ c ⟨53 + 2 * (eqBit (colBundle j₀) (boxColBundle ℓ)).1 + s.1, by omega⟩)]
    by_cases hb2 : colBundle j₀ = boxColBundle ℓ
    · simpa [hb2, eqBit_self, Nat.cast_mul] using h4g
    · have hb : eqBit (colBundle j₀) (boxColBundle ℓ) = 1 := eqBit_eq_one hb2
      simpa [hb2, hb, Nat.cast_mul] using h4h
  · simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_bs]
    have hrc : ∑ p ∈ boxCells ℓ, c ⟨41 + (boxRel ℓ₀ (sudokuBox p.1 p.2)).1, by omega⟩ =
        (h * w : ℝ) * c ⟨41 + (boxRel ℓ₀ ℓ).1, by omega⟩ := by
      rw [show ∑ p ∈ boxCells ℓ, c ⟨41 + (boxRel ℓ₀ (sudokuBox p.1 p.2)).1, by omega⟩ =
          ∑ _p ∈ boxCells ℓ, c ⟨41 + (boxRel ℓ₀ ℓ).1, by omega⟩ from
        Finset.sum_congr rfl fun p hp ↦
          c_eq_congr c _ _ (by rw [mem_boxCells_iff.mp hp]),
        Finset.sum_const, card_boxCells, nsmul_eq_mul, Nat.cast_mul]
    rw [hrc, sum_eqBit hn k₀ (fun s ↦ c ⟨61 + 2 * (boxRel ℓ₀ ℓ).1 + s.1, by omega⟩)]
    by_cases hℓ : ℓ₀ = ℓ
    · subst hℓ; simpa [boxRel_self] using h4i 0
    · have hrb : boxRel ℓ₀ ℓ ≠ 0 := by rw [boxRel_def, ite_eq_right hℓ]; split_ifs <;> simp
      simpa [hℓ, hrb] using h4i (boxRel ℓ₀ ℓ)

/-- Criterion for `relMat c *ᵥ kerVecRowBundle p k = α • kerVecRowBundle p k`. -/
lemma relMat_mulVec_kerVecRowBundle {h w : ℕ} (hh : 1 ≤ h) (c : Fin 69 → ℝ) (α : ℝ)
    (h5a : (c 9 + ((h : ℝ) - 1) * c 10) - (c 37 + ((h : ℝ) - 1) * c 38) = 0)
    (h5b : (h : ℝ) * c 11 - (c 39 + ((h : ℝ) - 1) * c 40) = 0)
    (h5c : ∀ u s : Fin 2,
      (if u = 0 then c ⟨15 + s.1, by omega⟩ + ((h : ℝ) - 1) * c ⟨17 + s.1, by omega⟩
        else (h : ℝ) * c ⟨19 + s.1, by omega⟩) -
      (h : ℝ) * c ⟨45 + 2 * u.1 + s.1, by omega⟩ = if u = 0 ∧ s = 0 then α else 0)
    (h5d : ∀ s : Fin 2, (h : ℝ) * c ⟨29 + s.1, by omega⟩ -
      (c ⟨53 + s.1, by omega⟩ + ((h : ℝ) - 1) * c ⟨55 + s.1, by omega⟩) = 0)
    (h5e : ∀ u s : Fin 2, (h : ℝ) * c ⟨49 + 2 * u.1 + s.1, by omega⟩ -
      (if u = 0 then c ⟨61 + s.1, by omega⟩ + ((h : ℝ) - 1) * c ⟨63 + s.1, by omega⟩
        else c ⟨65 + s.1, by omega⟩ + ((h : ℝ) - 1) * c ⟨67 + s.1, by omega⟩) =
      if u = 0 ∧ s = 0 then -α else 0)
    (p : Fin w) (k : Fin (h * w)) :
    relMat (h := h) (w := w) c *ᵥ kerVecRowBundle p k = α • kerVecRowBundle p k := by
  ext e; rw [Matrix.mulVec, dotProduct, sum_sudokuEdge, Pi.smul_apply, smul_eq_mul]
  simp only [relMat_apply, kerVecRowBundle_rc, kerVecRowBundle_rs,
    kerVecRowBundle_cs, kerVecRowBundle_bs, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, mul_ite, mul_one, mul_neg,
    sum_ite_neg (P := fun x y ↦ boxRowBundle x = p ∧ y = k), sum_ite_and_snd,
    ← rowsInBundle_def, ← sub_eq_add_neg]
  rcases e with ⟨i₀, j₀⟩ | ⟨i₀, k₀⟩ | ⟨j₀, k₀⟩ | ⟨ℓ₀, k₀⟩
  · simp only [edgeRelIdx_rc_rs, edgeRelIdx_rc_bs]
    rw [sum_rowRel_inBundle hh i₀ p (fun a ↦ c ⟨9 + a.1, by omega⟩),
      sum_boxRel_inRowBundle hh (sudokuBox i₀ j₀) p (fun b ↦ c ⟨37 + b.1, by omega⟩),
      boxRowBundle_sudokuBox]
    by_cases hp : rowBundle i₀ = p
    · simpa [hp] using h5a
    · simpa [hp] using h5b
  · simp only [edgeRelIdx_rs_rs, edgeRelIdx_rs_bs]
    have hsum : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p),
        c ⟨45 + 2 * (eqBit (rowBundle i₀) (boxRowBundle ℓ)).1 + (eqBit k₀ k).1, by omega⟩ =
        (h : ℝ) * c ⟨45 + 2 * (eqBit (rowBundle i₀) p).1 + (eqBit k₀ k).1, by omega⟩ := by
      rw [show ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p),
          c ⟨45 + 2 * (eqBit (rowBundle i₀) (boxRowBundle ℓ)).1 + (eqBit k₀ k).1, by omega⟩ =
          ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxRowBundle ℓ = p),
            c ⟨45 + 2 * (eqBit (rowBundle i₀) p).1 + (eqBit k₀ k).1, by omega⟩ from
          Finset.sum_congr rfl fun ℓ hℓ ↦
            c_eq_congr c _ _ (by rw [(Finset.mem_filter.mp hℓ).2]),
        Finset.sum_const, card_filter_boxRowBundle, nsmul_eq_mul]
    rw [sum_rowRel_inBundle hh i₀ p (fun a ↦ c ⟨15 + 2 * a.1 + (eqBit k₀ k).1, by omega⟩), hsum]
    by_cases hp : rowBundle i₀ = p <;> by_cases hk : k₀ = k
    · subst hk; simpa [hp, eqBit_self] using h5c 0 0
    · have hb2 := eqBit_eq_one hk; simpa [hp, hk, eqBit_self, hb2] using h5c 0 1
    · subst hk; have hb1 := eqBit_eq_one hp; simpa [hp, eqBit_self, hb1] using h5c 1 0
    · have hb1 := eqBit_eq_one hp; have hb2 := eqBit_eq_one hk
      simpa [hp, hk, hb1, hb2] using h5c 1 1
  · simp only [edgeRelIdx_cs_rs, edgeRelIdx_cs_bs]
    rw [sum_boxes_inRowBundle (h := h) p
      (fun v ↦ c ⟨53 + 2 * (eqBit (colBundle j₀) v).1 + (eqBit k₀ k).1, by omega⟩)]
    simp only [Finset.sum_const, card_rowsInBundle, nsmul_eq_mul]
    rw [sum_eqBit hh (colBundle j₀) (fun v ↦ c ⟨53 + 2 * v.1 + (eqBit k₀ k).1, by omega⟩)]
    simpa using h5d (eqBit k₀ k)
  · simp only [edgeRelIdx_bs_rs, edgeRelIdx_bs_bs]
    have hsum : ∑ i ∈ rowsInBundle h p,
        c ⟨49 + 2 * (eqBit (boxRowBundle ℓ₀) (rowBundle i)).1 + (eqBit k₀ k).1, by omega⟩ =
        (h : ℝ) * c ⟨49 + 2 * (eqBit (boxRowBundle ℓ₀) p).1 + (eqBit k₀ k).1, by omega⟩ := by
      rw [show ∑ i ∈ rowsInBundle h p,
          c ⟨49 + 2 * (eqBit (boxRowBundle ℓ₀) (rowBundle i)).1 + (eqBit k₀ k).1, by omega⟩ =
          ∑ _i ∈ rowsInBundle h p,
            c ⟨49 + 2 * (eqBit (boxRowBundle ℓ₀) p).1 + (eqBit k₀ k).1, by omega⟩ from
          Finset.sum_congr rfl fun i hi ↦
            c_eq_congr c _ _ (by rw [mem_rowsInBundle_iff.mp hi]),
        Finset.sum_const, card_rowsInBundle, nsmul_eq_mul]
    rw [sum_boxRel_inRowBundle hh ℓ₀ p (fun b ↦ c ⟨61 + 2 * b.1 + (eqBit k₀ k).1, by omega⟩),
      hsum]
    by_cases hp : boxRowBundle ℓ₀ = p <;> by_cases hk : k₀ = k
    · subst hk; simpa [hp, eqBit_self] using h5e 0 0
    · have hb2 := eqBit_eq_one hk; simpa [hp, hk, eqBit_self, hb2] using h5e 0 1
    · subst hk; have hb1 := eqBit_eq_one hp; simpa [hp, eqBit_self, hb1] using h5e 1 0
    · have hb1 := eqBit_eq_one hp; have hb2 := eqBit_eq_one hk
      simpa [hp, hk, hb1, hb2] using h5e 1 1

/-- Criterion for `relMat c *ᵥ kerVecColBundle q k = α • kerVecColBundle q k`. -/
lemma relMat_mulVec_kerVecColBundle {h w : ℕ} (hw : 1 ≤ w) (c : Fin 69 → ℝ) (α : ℝ)
    (h6a : (c 21 + ((w : ℝ) - 1) * c 22) - (c 37 + ((w : ℝ) - 1) * c 39) = 0)
    (h6b : (w : ℝ) * c 23 - (c 38 + ((w : ℝ) - 1) * c 40) = 0)
    (h6c : ∀ s : Fin 2, (w : ℝ) * c ⟨27 + s.1, by omega⟩ -
      (c ⟨45 + s.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨47 + s.1, by omega⟩) = 0)
    (h6d : ∀ v s : Fin 2,
      (if v = 0 then c ⟨31 + s.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨33 + s.1, by omega⟩
        else (w : ℝ) * c ⟨35 + s.1, by omega⟩) -
      (w : ℝ) * c ⟨53 + 2 * v.1 + s.1, by omega⟩ = if v = 0 ∧ s = 0 then α else 0)
    (h6e : ∀ v s : Fin 2, (w : ℝ) * c ⟨57 + 2 * v.1 + s.1, by omega⟩ -
      (if v = 0 then c ⟨61 + s.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨65 + s.1, by omega⟩
        else c ⟨63 + s.1, by omega⟩ + ((w : ℝ) - 1) * c ⟨67 + s.1, by omega⟩) =
      if v = 0 ∧ s = 0 then -α else 0)
    (q : Fin h) (k : Fin (h * w)) :
    relMat (h := h) (w := w) c *ᵥ kerVecColBundle q k = α • kerVecColBundle q k := by
  ext e; rw [Matrix.mulVec, dotProduct, sum_sudokuEdge, Pi.smul_apply, smul_eq_mul]
  simp only [relMat_apply, kerVecColBundle_rc, kerVecColBundle_rs,
    kerVecColBundle_cs, kerVecColBundle_bs, mul_zero, Finset.sum_const_zero, zero_add,
    add_zero, mul_ite, mul_one, mul_neg,
    sum_ite_neg (P := fun x y ↦ boxColBundle x = q ∧ y = k), sum_ite_and_snd,
    ← colsInBundle_def, ← sub_eq_add_neg]
  rcases e with ⟨i₀, j₀⟩ | ⟨i₀, k₀⟩ | ⟨j₀, k₀⟩ | ⟨ℓ₀, k₀⟩
  · simp only [edgeRelIdx_rc_cs, edgeRelIdx_rc_bs]
    rw [sum_colRel_inBundle hw j₀ q (fun b ↦ c ⟨21 + b.1, by omega⟩),
      sum_boxRel_inColBundle hw (sudokuBox i₀ j₀) q (fun b ↦ c ⟨37 + b.1, by omega⟩),
      boxColBundle_sudokuBox]
    by_cases hq : colBundle j₀ = q
    · simpa [hq] using h6a
    · simpa [hq] using h6b
  · simp only [edgeRelIdx_rs_cs, edgeRelIdx_rs_bs]
    rw [sum_boxes_inColBundle (w := w) q
      (fun u ↦ c ⟨45 + 2 * (eqBit (rowBundle i₀) u).1 + (eqBit k₀ k).1, by omega⟩)]
    simp only [Finset.sum_const, card_colsInBundle, nsmul_eq_mul]
    rw [sum_eqBit hw (rowBundle i₀) (fun u ↦ c ⟨45 + 2 * u.1 + (eqBit k₀ k).1, by omega⟩)]
    simpa using h6c (eqBit k₀ k)
  · simp only [edgeRelIdx_cs_cs, edgeRelIdx_cs_bs]
    have hsum : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q),
        c ⟨53 + 2 * (eqBit (colBundle j₀) (boxColBundle ℓ)).1 + (eqBit k₀ k).1, by omega⟩ =
        (w : ℝ) * c ⟨53 + 2 * (eqBit (colBundle j₀) q).1 + (eqBit k₀ k).1, by omega⟩ := by
      rw [show ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q),
          c ⟨53 + 2 * (eqBit (colBundle j₀) (boxColBundle ℓ)).1 + (eqBit k₀ k).1, by omega⟩ =
          ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin (h * w) ↦ boxColBundle ℓ = q),
            c ⟨53 + 2 * (eqBit (colBundle j₀) q).1 + (eqBit k₀ k).1, by omega⟩ from
          Finset.sum_congr rfl fun ℓ hℓ ↦
            c_eq_congr c _ _ (by rw [(Finset.mem_filter.mp hℓ).2]),
        Finset.sum_const, card_filter_boxColBundle, nsmul_eq_mul]
    rw [sum_colRel_inBundle hw j₀ q (fun b ↦ c ⟨31 + 2 * b.1 + (eqBit k₀ k).1, by omega⟩), hsum]
    by_cases hq : colBundle j₀ = q <;> by_cases hk : k₀ = k
    · subst hk; simpa [hq, eqBit_self] using h6d 0 0
    · have hb2 := eqBit_eq_one hk; simpa [hq, hk, eqBit_self, hb2] using h6d 0 1
    · subst hk; have hb1 := eqBit_eq_one hq; simpa [hq, eqBit_self, hb1] using h6d 1 0
    · have hb1 := eqBit_eq_one hq; have hb2 := eqBit_eq_one hk
      simpa [hq, hk, hb1, hb2] using h6d 1 1
  · simp only [edgeRelIdx_bs_cs, edgeRelIdx_bs_bs]
    have hsum : ∑ j ∈ colsInBundle w q,
        c ⟨57 + 2 * (eqBit (boxColBundle ℓ₀) (colBundle j)).1 + (eqBit k₀ k).1, by omega⟩ =
        (w : ℝ) * c ⟨57 + 2 * (eqBit (boxColBundle ℓ₀) q).1 + (eqBit k₀ k).1, by omega⟩ := by
      rw [show ∑ j ∈ colsInBundle w q,
          c ⟨57 + 2 * (eqBit (boxColBundle ℓ₀) (colBundle j)).1 + (eqBit k₀ k).1, by omega⟩ =
          ∑ _j ∈ colsInBundle w q,
            c ⟨57 + 2 * (eqBit (boxColBundle ℓ₀) q).1 + (eqBit k₀ k).1, by omega⟩ from
          Finset.sum_congr rfl fun j hj ↦
            c_eq_congr c _ _ (by rw [mem_colsInBundle_iff.mp hj]),
        Finset.sum_const, card_colsInBundle, nsmul_eq_mul]
    rw [sum_boxRel_inColBundle hw ℓ₀ q (fun b ↦ c ⟨61 + 2 * b.1 + (eqBit k₀ k).1, by omega⟩),
      hsum]
    by_cases hq : boxColBundle ℓ₀ = q <;> by_cases hk : k₀ = k
    · subst hk; simpa [hq, eqBit_self] using h6e 0 0
    · have hb2 := eqBit_eq_one hk; simpa [hq, hk, eqBit_self, hb2] using h6e 0 1
    · subst hk; have hb1 := eqBit_eq_one hq; simpa [hq, eqBit_self, hb1] using h6e 1 0
    · have hb1 := eqBit_eq_one hq; have hb2 := eqBit_eq_one hk
      simpa [hq, hk, hb1, hb2] using h6e 1 1

/-- Reduction of `relMat c *ᵥ v = α • v` on `ker (normalMatrix h w)` to the six generator
families. -/
theorem relMat_mulVec_of_gen {h w : ℕ} (c : Fin 69 → ℝ) (α : ℝ)
    (h1 : ∀ i, relMat (h := h) (w := w) c *ᵥ kerVecRow i = α • kerVecRow i)
    (h2 : ∀ j, relMat (h := h) (w := w) c *ᵥ kerVecCol j = α • kerVecCol j)
    (h3 : ∀ k, relMat (h := h) (w := w) c *ᵥ kerVecSym k = α • kerVecSym k)
    (h4 : ∀ ℓ, relMat (h := h) (w := w) c *ᵥ kerVecBox ℓ = α • kerVecBox ℓ)
    (h5 : ∀ p k, relMat (h := h) (w := w) c *ᵥ kerVecRowBundle p k = α • kerVecRowBundle p k)
    (h6 : ∀ q k, relMat (h := h) (w := w) c *ᵥ kerVecColBundle q k = α • kerVecColBundle q k) :
    ∀ v, normalMatrix h w *ᵥ v = 0 → relMat (h := h) (w := w) c *ᵥ v = α • v := by
  intro v hv
  have hgen : ∀ g ∈ kernelGenerators h w, relMat (h := h) (w := w) c *ᵥ g = α • g := by
    rw [kernelGenerators_def]
    rintro g (((((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨ℓ, rfl⟩) | hg) | hg)
    · exact h1 i
    · exact h2 j
    · exact h3 k
    · exact h4 ℓ
    · rcases Set.mem_iUnion.mp hg with ⟨p, k, rfl⟩; exact h5 p k
    · rcases Set.mem_iUnion.mp hg with ⟨q, k, rfl⟩; exact h6 q k
  have hmem : v ∈ Submodule.span ℝ (kernelGenerators h w) := by
    rw [span_kernelGenerators_eq_ker]; exact hv
  have hle : Submodule.span ℝ (kernelGenerators h w) ≤
      LinearMap.eqLocus (Matrix.toLin' (relMat (h := h) (w := w) c)) (α • LinearMap.id) :=
    Submodule.span_le.mpr fun g hg ↦ by simpa [Matrix.toLin'_apply] using hgen g hg
  simpa [Matrix.toLin'_apply] using hle hmem

/-! ### Exact 69-relation formula for `kernelProj h w` -/

private lemma kMat_mul_tileIncidenceMatrix (h w : ℕ) :
    relMat (h := h) (w := w) (kCoeff h w) * tileIncidenceMatrix h w = 0 := by
  ext e ⟨i, j, k⟩
  have hm : (relMat (h := h) (w := w) (kCoeff h w) * tileIncidenceMatrix h w) e (i, j, k) =
      kCoeff h w (edgeRelIdx e (.rc i j)) + kCoeff h w (edgeRelIdx e (.rs i k)) +
        kCoeff h w (edgeRelIdx e (.cs j k)) +
        kCoeff h w (edgeRelIdx e (.bs (sudokuBox i j) k)) := by
    rw [Matrix.mul_apply]
    simp_rw [show ∀ f : SudokuEdge h w,
        relMat (h := h) (w := w) (kCoeff h w) e f * tileIncidenceMatrix h w f (i, j, k) =
          if f ∈ tileEdges (i, j, k) then kCoeff h w (edgeRelIdx e f) else 0 from
      fun f ↦ by simp [tileIncidenceMatrix_apply], ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, tileEdges_def]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]; ring
  rw [hm, Matrix.zero_apply]
  rcases e with ⟨i₀, j₀⟩ | ⟨i₀, k₀⟩ | ⟨j₀, k₀⟩ | ⟨ℓ₀, k₀⟩
  · simp only [edgeRelIdx_rc_rc, edgeRelIdx_rc_rs, edgeRelIdx_rc_cs, edgeRelIdx_rc_bs,
      boxRel_eq_ite, boxRowBundle_sudokuBox, boxColBundle_sudokuBox]
    rcases rowRel_cases i₀ i with ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ <;>
      rcases colRel_cases j₀ j with ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ <;>
      simp only [hr, hc, hrb, hcb, ite_true, ite_false, fin3_val_zero, fin3_val_one, fin3_val_two,
        fin4_val_zero, fin4_val_one, fin4_val_two, fin4_val_three] <;>
      norm_num only <;> simp only [kCoeff_val_eq] <;> ring
  · simp only [edgeRelIdx_rs_rc, edgeRelIdx_rs_rs, edgeRelIdx_rs_cs, edgeRelIdx_rs_bs,
      boxRowBundle_sudokuBox]
    rcases rowRel_cases i₀ i with ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ | ⟨_, hrb, hr⟩ <;>
      by_cases hk : k₀ = k <;>
      [have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk;
       have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk;
       have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk] <;>
      (try simp_rw [eqBit_eq_one hrb]) <;>
      simp only [hr, hrb, hkb, eqBit_self, fin2_val_zero, fin2_val_one,
        fin3_val_zero, fin3_val_one, fin3_val_two] <;>
      norm_num only <;> simp only [kCoeff_val_eq] <;> ring
  · simp only [edgeRelIdx_cs_rc, edgeRelIdx_cs_rs, edgeRelIdx_cs_cs, edgeRelIdx_cs_bs,
      boxColBundle_sudokuBox]
    rcases colRel_cases j₀ j with ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ | ⟨_, hcb, hc⟩ <;>
      by_cases hk : k₀ = k <;>
      [have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk;
       have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk;
       have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk] <;>
      (try simp_rw [eqBit_eq_one hcb]) <;>
      simp only [hc, hcb, hkb, eqBit_self, fin2_val_zero, fin2_val_one,
        fin3_val_zero, fin3_val_one, fin3_val_two] <;>
      norm_num only <;> simp only [kCoeff_val_eq] <;> ring
  · simp only [edgeRelIdx_bs_rc, edgeRelIdx_bs_rs, edgeRelIdx_bs_cs, edgeRelIdx_bs_bs,
      boxRel_eq_ite, boxRowBundle_sudokuBox, boxColBundle_sudokuBox]
    by_cases hrb : boxRowBundle ℓ₀ = rowBundle i <;>
      by_cases hcb : boxColBundle ℓ₀ = colBundle j <;> by_cases hk : k₀ = k <;>
      [have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk;
       have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk;
       have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk;
       have hkb := eqBit_eq_zero hk; have hkb := eqBit_eq_one hk] <;>
      (try simp_rw [eqBit_eq_zero hrb]) <;> (try simp_rw [eqBit_eq_one hrb]) <;>
      (try simp_rw [eqBit_eq_zero hcb]) <;> (try simp_rw [eqBit_eq_one hcb]) <;>
      simp only [hrb, hcb, hkb, ite_true, ite_false, fin2_val_zero, fin2_val_one,
        fin4_val_zero, fin4_val_one, fin4_val_two, fin4_val_three] <;>
      norm_num only <;> simp only [kCoeff_val_eq] <;> ring

private def kAt (h w n : ℕ) : ℝ :=
  let hr : ℝ := h; let wr : ℝ := w
  match n with
  | 0 => 18 * hr * wr - 4 * hr - 4 * wr - 1
  | 1 | 3 => 12 * hr * wr - 4 * hr - 4 * wr - 1
  | 2 | 16 => 6 * hr * wr - 4 * wr - 1
  | 4 => 6 * hr * wr - 4 * hr - 4 * wr - 1
  | 5 | 18 => -4 * wr - 1
  | 6 | 32 => 6 * hr * wr - 4 * hr - 1
  | 7 | 34 => -4 * hr - 1
  | 8 | 20 | 36 | 40 | 44 | 48 | 52 | 56 | 60 => -1
  | 9 | 12 => -6 * hr * wr + 2 * wr + 1
  | 10 | 13 => 2 * wr + 1
  | 11 | 14 | 23 | 26 | 28 | 30 => 1
  | 15 => 6 * hr * wr ^ 2 + 8 * hr * wr - 4 * wr - 1
  | 17 => 6 * hr * wr ^ 2 + 2 * hr * wr - 4 * wr - 1
  | 19 | 35 | 47 | 51 | 55 | 59 => 2 * hr * wr - 1
  | 21 | 24 => -6 * hr * wr + 2 * hr + 1
  | 22 | 25 => 2 * hr + 1
  | 27 | 29 => -4 * hr * wr + 1
  | 31 => 6 * hr ^ 2 * wr + 8 * hr * wr - 4 * hr - 1
  | 33 => 6 * hr ^ 2 * wr + 2 * hr * wr - 4 * hr - 1
  | 37 | 41 => -6 * hr * wr + 2 * hr + 2 * wr - 1
  | 38 | 42 | 46 | 50 => 2 * wr - 1
  | 39 | 43 | 54 | 58 => 2 * hr - 1
  | 45 | 49 => -6 * hr * wr ^ 2 + 2 * hr * wr + 2 * wr - 1
  | 53 | 57 => -6 * hr ^ 2 * wr + 2 * hr * wr + 2 * hr - 1
  | 61 => 6 * hr ^ 2 * wr + 6 * hr * wr ^ 2 + 2 * hr * wr - 4 * hr - 4 * wr + 3
  | 62 => 6 * hr * wr - 4 * hr - 4 * wr + 3
  | 63 => 6 * hr * wr ^ 2 - 4 * hr * wr - 4 * wr + 3
  | 64 => 3 - 4 * wr
  | 65 => 6 * hr ^ 2 * wr - 4 * hr * wr - 4 * hr + 3
  | 66 => 3 - 4 * hr
  | 67 => -4 * hr * wr + 3
  | _ => 3

private lemma kCoeff_eq_kAt (h w : ℕ) (r : Fin 69) : kCoeff h w r = kAt h w r.1 := rfl

private lemma kAt_val_eq (h w : ℕ) :
    kAt h w 0 = 18 * (h : ℝ) * w - 4 * h - 4 * w - 1 ∧
    kAt h w 1 = 12 * (h : ℝ) * w - 4 * h - 4 * w - 1 ∧
    kAt h w 2 = 6 * (h : ℝ) * w - 4 * w - 1 ∧
    kAt h w 3 = 12 * (h : ℝ) * w - 4 * h - 4 * w - 1 ∧
    kAt h w 4 = 6 * (h : ℝ) * w - 4 * h - 4 * w - 1 ∧
    kAt h w 5 = -4 * (w : ℝ) - 1 ∧
    kAt h w 6 = 6 * (h : ℝ) * w - 4 * h - 1 ∧
    kAt h w 7 = -4 * (h : ℝ) - 1 ∧
    kAt h w 8 = -1 ∧
    kAt h w 9 = -6 * (h : ℝ) * w + 2 * w + 1 ∧
    kAt h w 10 = 2 * (w : ℝ) + 1 ∧
    kAt h w 11 = 1 ∧
    kAt h w 12 = -6 * (h : ℝ) * w + 2 * w + 1 ∧
    kAt h w 13 = 2 * (w : ℝ) + 1 ∧
    kAt h w 14 = 1 ∧
    kAt h w 15 = 6 * (h : ℝ) * (w : ℝ) ^ 2 + 8 * h * w - 4 * w - 1 ∧
    kAt h w 16 = 6 * (h : ℝ) * w - 4 * w - 1 ∧
    kAt h w 17 = 6 * (h : ℝ) * (w : ℝ) ^ 2 + 2 * h * w - 4 * w - 1 ∧
    kAt h w 18 = -4 * (w : ℝ) - 1 ∧
    kAt h w 19 = 2 * (h : ℝ) * w - 1 ∧
    kAt h w 20 = -1 ∧
    kAt h w 21 = -6 * (h : ℝ) * w + 2 * h + 1 ∧
    kAt h w 22 = 2 * (h : ℝ) + 1 ∧
    kAt h w 23 = 1 ∧
    kAt h w 24 = -6 * (h : ℝ) * w + 2 * h + 1 ∧
    kAt h w 25 = 2 * (h : ℝ) + 1 ∧
    kAt h w 26 = 1 ∧
    kAt h w 27 = -4 * (h : ℝ) * w + 1 ∧
    kAt h w 28 = 1 ∧
    kAt h w 29 = -4 * (h : ℝ) * w + 1 ∧
    kAt h w 30 = 1 ∧
    kAt h w 31 = 6 * (h : ℝ) ^ 2 * w + 8 * h * w - 4 * h - 1 ∧
    kAt h w 32 = 6 * (h : ℝ) * w - 4 * h - 1 ∧
    kAt h w 33 = 6 * (h : ℝ) ^ 2 * w + 2 * h * w - 4 * h - 1 ∧
    kAt h w 34 = -4 * (h : ℝ) - 1 ∧
    kAt h w 35 = 2 * (h : ℝ) * w - 1 ∧
    kAt h w 36 = -1 ∧
    kAt h w 37 = -6 * (h : ℝ) * w + 2 * h + 2 * w - 1 ∧
    kAt h w 38 = 2 * (w : ℝ) - 1 ∧
    kAt h w 39 = 2 * (h : ℝ) - 1 ∧
    kAt h w 40 = -1 ∧
    kAt h w 41 = -6 * (h : ℝ) * w + 2 * h + 2 * w - 1 ∧
    kAt h w 42 = 2 * (w : ℝ) - 1 ∧
    kAt h w 43 = 2 * (h : ℝ) - 1 ∧
    kAt h w 44 = -1 ∧
    kAt h w 45 = -6 * (h : ℝ) * (w : ℝ) ^ 2 + 2 * h * w + 2 * w - 1 ∧
    kAt h w 46 = 2 * (w : ℝ) - 1 ∧
    kAt h w 47 = 2 * (h : ℝ) * w - 1 ∧
    kAt h w 48 = -1 ∧
    kAt h w 49 = -6 * (h : ℝ) * (w : ℝ) ^ 2 + 2 * h * w + 2 * w - 1 ∧
    kAt h w 50 = 2 * (w : ℝ) - 1 ∧
    kAt h w 51 = 2 * (h : ℝ) * w - 1 ∧
    kAt h w 52 = -1 ∧
    kAt h w 53 = -6 * (h : ℝ) ^ 2 * w + 2 * h * w + 2 * h - 1 ∧
    kAt h w 54 = 2 * (h : ℝ) - 1 ∧
    kAt h w 55 = 2 * (h : ℝ) * w - 1 ∧
    kAt h w 56 = -1 ∧
    kAt h w 57 = -6 * (h : ℝ) ^ 2 * w + 2 * h * w + 2 * h - 1 ∧
    kAt h w 58 = 2 * (h : ℝ) - 1 ∧
    kAt h w 59 = 2 * (h : ℝ) * w - 1 ∧
    kAt h w 60 = -1 ∧
    kAt h w 61 = 6 * (h : ℝ) ^ 2 * w + 6 * h * (w : ℝ) ^ 2 + 2 * h * w - 4 * h - 4 * w + 3 ∧
    kAt h w 62 = 6 * (h : ℝ) * w - 4 * h - 4 * w + 3 ∧
    kAt h w 63 = 6 * (h : ℝ) * (w : ℝ) ^ 2 - 4 * h * w - 4 * w + 3 ∧
    kAt h w 64 = 3 - 4 * (w : ℝ) ∧
    kAt h w 65 = 6 * (h : ℝ) ^ 2 * w - 4 * h * w - 4 * h + 3 ∧
    kAt h w 66 = 3 - 4 * (h : ℝ) ∧
    kAt h w 67 = -4 * (h : ℝ) * w + 3 ∧
    kAt h w 68 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  Fin.forall_fin_two.mpr ⟨h0, h1⟩
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> [exact h0; exact h1; exact h2]
private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

private lemma fin2_one_ne : ((1 : Fin 2) = 0) = False := eq_false (by decide)
private lemma fin3_one_ne : ((1 : Fin 3) = 0) = False := eq_false (by decide)
private lemma fin3_two_ne : ((2 : Fin 3) = 0) = False := eq_false (by decide)
private lemma fin4_one_ne : ((1 : Fin 4) = 0) = False := eq_false (by decide)
private lemma fin4_two_ne : ((2 : Fin 4) = 0) = False := eq_false (by decide)
private lemma fin4_three_ne : ((3 : Fin 4) = 0) = False := eq_false (by decide)

private lemma kMat_mulVec_on_ker {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w) :
    ∀ v, normalMatrix h w *ᵥ v = 0 →
      relMat (h := h) (w := w) (kCoeff h w) *ᵥ v = (12 * (h * w : ℝ) ^ 2) • v := by
  refine relMat_mulVec_of_gen (kCoeff h w) (12 * (h * w : ℝ) ^ 2)
    (relMat_mulVec_kerVecRow hh hw _ _ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecCol hh hw _ _ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecSym hh hw _ _ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecBox hh hw _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecRowBundle hh _ _ ?_ ?_ ?_ ?_ ?_)
    (relMat_mulVec_kerVecColBundle hw _ _ ?_ ?_ ?_ ?_ ?_)
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin3 ?_ ?_ ?_
  all_goals try refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals (
    repeat (first
      | simp_rw [eq_self_iff_true] | simp_rw [fin2_one_ne]
      | simp_rw [fin3_one_ne] | simp_rw [fin3_two_ne]
      | simp_rw [fin4_one_ne] | simp_rw [fin4_two_ne] | simp_rw [fin4_three_ne]
      | simp_rw [and_true] | simp_rw [true_and] | simp_rw [and_false] | simp_rw [false_and]
      | simp_rw [ite_true] | simp_rw [ite_false]
      | simp_rw [fin2_val_zero] | simp_rw [fin2_val_one]
      | simp_rw [fin3_val_zero] | simp_rw [fin3_val_one] | simp_rw [fin3_val_two]
      | simp_rw [fin4_val_zero] | simp_rw [fin4_val_one]
      | simp_rw [fin4_val_two] | simp_rw [fin4_val_three])
    simp only [kCoeff_eq_kAt, Fin.coe_ofNat_eq_mod]; norm_num only; simp only [kAt_val_eq]; ring)

/-- Symmetry `(relMat (kCoeff h w))ᵀ = relMat (kCoeff h w)`. -/
theorem transpose_kMat (h w : ℕ) :
    (relMat (h := h) (w := w) (kCoeff h w))ᵀ = relMat (kCoeff h w) := by
  refine transpose_relMat_of_swap ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin2 ?_ ?_
  all_goals try refine forall_fin3 ?_ ?_ ?_
  all_goals try refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals (
    repeat (first
      | simp_rw [fin2_val_zero] | simp_rw [fin2_val_one]
      | simp_rw [fin3_val_zero] | simp_rw [fin3_val_one] | simp_rw [fin3_val_two]
      | simp_rw [fin4_val_zero] | simp_rw [fin4_val_one]
      | simp_rw [fin4_val_two] | simp_rw [fin4_val_three])
    simp only [kCoeff_eq_kAt]; norm_num only; simp only [kAt_val_eq])

/-- Exact expansion of the orthogonal kernel projector `K = kernelProj h w` in the 69-relation
basis of `sudokuAdjacencyAlgebra h w` for `h, w ≥ 2`. -/
theorem kernelProj_eq_sum_edgeRelAdj {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) :
    kernelProj h w =
      (1 / (12 * (h * w : ℝ) ^ 2)) • ∑ r : Fin 69, kCoeff h w r • edgeRelAdj h w r := by
  have hc0 : (12 * (h * w : ℝ) ^ 2) ≠ 0 := by positivity
  rw [← relMat_eq_sum_edgeRelAdj]; symm
  refine eq_kernelProj_of_mul_tileIncidence_zero_and_fixes_ker _ ?_ ?_
  · rw [Matrix.smul_mul, kMat_mul_tileIncidenceMatrix, smul_zero]
  · intro v hv
    rw [Matrix.smul_mulVec, kMat_mulVec_on_ker (by omega) (by omega) v hv, smul_smul,
      one_div_mul_cancel hc0, one_smul]

/-- Entrywise 69-relation formula for `kernelProj h w` for `h, w ≥ 2`. -/
theorem kernelProj_apply {h w : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w) (e f : SudokuEdge h w) :
    kernelProj h w e f = kCoeff h w (edgeRelIdx e f) / (12 * (h * w : ℝ) ^ 2) := by
  rw [kernelProj_eq_sum_edgeRelAdj hh hw, ← relMat_eq_sum_edgeRelAdj, Matrix.smul_apply,
    relMat_apply, smul_eq_mul, one_div, mul_comm, div_eq_mul_inv]

end Papers.arxiv_2310_15279
