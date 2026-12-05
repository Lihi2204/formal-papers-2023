module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Dmytryshyn, "Versal deformations: A
   tool of linear algebra", arXiv:2312.14910 (v1), https://arxiv.org/abs/2312.14910v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14910.BundleClosure

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Miniversal Deformation Specializations for `J_3(λ) ⊕ J_2(λ)`

Explicit `9`-parameter Arnold miniversal deformation of the `5 × 5` Jordan matrix
`J_3(λ) ⊕ J_2(λ)` and single-parameter coordinate perturbations realizing similarity orbits and
Jordan bundles of `J_5(λ)`, `J_4(λ) ⊕ J_1(λ)`, and `J_1(λ₁) ⊕ J_1(λ₂) ⊕ J_1(λ₃) ⊕ J_2(λ)` in
arbitrarily small neighborhoods of `J_3(λ) ⊕ J_2(λ)`.

## Main declarations

* `Papers.arxiv_2312_14910.example42JordanForm`, `toMatrix_example42JordanForm_apply`:
  canonical `5 × 5` Jordan form `J_3(λ) ⊕ J_2(λ)`.
* `example42DeformationMatrix`, `example42DeformationMatrix_def`,
  `example42DeformationMatrix_apply`, `example42DeformationMatrix_zero`,
  `example42Deformation`, `example42Deformation_apply`, `isMiniversal_example42Deformation`:
  `9`-parameter sparse Arnold deformation of `J_3(λ) ⊕ J_2(λ)` and proof of miniversality.
* `example42JordanFormFourOne`, `toMatrix_example42JordanFormFourOne_apply`,
  `example42JordanFormSplit`, `toMatrix_example42JordanFormSplit_apply`:
  target `5 × 5` Jordan forms `J_4(λ) ⊕ J_1(λ)` and `J_1(l₁) ⊕ J_1(l₂) ⊕ J_1(l₃) ⊕ J_2(λ)`.
* `example42_case_delta4`, `example42_case_delta5`, `example42_case_delta1`:
  explicit `GL (Fin 5) ℂ` similarity reductions and orbit/bundle closure inclusions for the three
  single-parameter perturbations of `J_3(λ) ⊕ J_2(λ)`.

## Source correspondence

In `MinDef_Andrii.tex` (`arXiv:2312.14910v1`):

* Section 4, Example 4.2 (`\label{per32}`, Figure 1 `\label{fig1}`, lines 981–1052):
  `example42JordanForm`, `toMatrix_example42JordanForm_apply`, `example42DeformationMatrix`,
  `example42Deformation`, `isMiniversal_example42Deformation`, `example42JordanFormFourOne`,
  `toMatrix_example42JordanFormFourOne_apply`, `example42JordanFormSplit`,
  `toMatrix_example42JordanFormSplit_apply`, `example42_case_delta4`, `example42_case_delta5`,
  `example42_case_delta1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_14910

/-! ### Miniversal Deformation of `J_3(λ) ⊕ J_2(λ)` and Coordinate Specializations -/

section Example42

/-- Canonical `5 × 5` Jordan form `J_3(lam) ⊕ J_2(lam)` with a single eigenvalue `lam` and block
sizes `(3, 2)`. -/
@[expose]
def example42JordanForm (lam : ℂ) : JordanForm ℂ 5 where
  r := 1
  eigenval := fun _ ↦ lam
  injective_eigenval := Function.injective_of_subsingleton _
  numBlocks := fun _ ↦ 2
  numBlocks_pos := fun _ ↦ by decide
  blockSize := fun _ ↦ ![3, 2]
  blockSize_pos i j := by fin_cases i; fin_cases j <;> decide
  antitone_blockSize i a b hab := by fin_cases i; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  sum_blockSize := by decide

private lemma example42JordanForm_idxEquiv (lam : ℂ) (p : (example42JordanForm lam).BlockIdx) :
    (example42JordanForm lam).idxEquiv p =
      ⟨(p.2.1 : ℕ) * 3 + (p.2.2 : ℕ), by
        rcases p with ⟨i₀, j₀, a₀⟩
        fin_cases j₀ <;> simp [example42JordanForm] at a₀ ⊢ <;> omega⟩ := by
  refine Fin.ext ?_
  rw [JordanForm.idxEquiv_def, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sigmaCongrRight_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  rcases p with ⟨i₀, j₀, a₀⟩
  have hi0 : (i₀ : ℕ) = 0 := by
    have := i₀.isLt; dsimp [example42JordanForm] at this; omega
  fin_cases j₀ <;> simp [example42JordanForm, hi0]

/-- Entrywise evaluation of `(example42JordanForm lam).toMatrix`. -/
@[simp, grind =] theorem toMatrix_example42JordanForm_apply (lam : ℂ) (i j : Fin 5) :
    (example42JordanForm lam).toMatrix i j =
      (![![lam, 1, 0, 0, 0],
         ![0, lam, 1, 0, 0],
         ![0, 0, lam, 0, 0],
         ![0, 0, 0, lam, 1],
         ![0, 0, 0, 0, lam]] : Fin 5 → Fin 5 → ℂ) i j := by
  let i0 : Fin (example42JordanForm lam).r := ⟨0, Nat.zero_lt_one⟩
  let b0 : Fin ((example42JordanForm lam).numBlocks i0) :=
    ⟨0, by dsimp [example42JordanForm]; decide⟩
  let b1 : Fin ((example42JordanForm lam).numBlocks i0) :=
    ⟨1, by dsimp [example42JordanForm]; decide⟩
  let p : Fin 5 → (example42JordanForm lam).BlockIdx := fun k ↦
    match k with
    | ⟨0, _⟩ => ⟨i0, b0, ⟨0, by dsimp [i0, b0, example42JordanForm]; decide⟩⟩
    | ⟨1, _⟩ => ⟨i0, b0, ⟨1, by dsimp [i0, b0, example42JordanForm]; decide⟩⟩
    | ⟨2, _⟩ => ⟨i0, b0, ⟨2, by dsimp [i0, b0, example42JordanForm]; decide⟩⟩
    | ⟨3, _⟩ => ⟨i0, b1, ⟨0, by dsimp [i0, b1, example42JordanForm]; decide⟩⟩
    | ⟨4, _⟩ => ⟨i0, b1, ⟨1, by dsimp [i0, b1, example42JordanForm]; decide⟩⟩
  have hp (k : Fin 5) : (example42JordanForm lam).idxEquiv (p k) = k := by
    fin_cases k <;> simp [example42JordanForm_idxEquiv, p, i0, b0, b1]
  have h1 := hp i; have h2 := hp j
  conv_lhs =>
    rw [← h1, ← h2, (example42JordanForm lam).toMatrix_idxEquiv_apply,
      JordanForm.toBlockMatrix_def, Matrix.of_apply]
  simp_rw [upperJordanBlock_apply]
  fin_cases i <;> fin_cases j <;> dsimp [p, i0, b0, b1, example42JordanForm] <;> simp

/-- `9`-parameter sparse Arnold deformation matrix of `J_3(lam) ⊕ J_2(lam)` (`δ 0..2` in row `2`
columns `0..2`, `δ 3..4` in row `2` columns `3..4`, `δ 5..6` in rows `3..4` column `0`, and
`δ 7..8` in row `4` columns `3..4`). -/
def example42DeformationMatrix (lam : ℂ) (δ : Fin 9 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of
    ![![lam, 1, 0, 0, 0],
      ![0, lam, 1, 0, 0],
      ![δ 0, δ 1, lam + δ 2, δ 3, δ 4],
      ![δ 5, 0, 0, lam, 1],
      ![δ 6, 0, 0, δ 7, lam + δ 8]]

/-- Definitional expansion of `example42DeformationMatrix`. -/
theorem example42DeformationMatrix_def (lam : ℂ) (δ : Fin 9 → ℂ) :
    example42DeformationMatrix lam δ =
      Matrix.of
        ![![lam, 1, 0, 0, 0],
          ![0, lam, 1, 0, 0],
          ![δ 0, δ 1, lam + δ 2, δ 3, δ 4],
          ![δ 5, 0, 0, lam, 1],
          ![δ 6, 0, 0, δ 7, lam + δ 8]] := by rfl

/-- Entrywise evaluation of `example42DeformationMatrix`. -/
@[simp, grind =] theorem example42DeformationMatrix_apply (lam : ℂ) (δ : Fin 9 → ℂ)
    (i j : Fin 5) :
    example42DeformationMatrix lam δ i j =
      (![![lam, 1, 0, 0, 0],
         ![0, lam, 1, 0, 0],
         ![δ 0, δ 1, lam + δ 2, δ 3, δ 4],
         ![δ 5, 0, 0, lam, 1],
         ![δ 6, 0, 0, δ 7, lam + δ 8]] : Fin 5 → Fin 5 → ℂ) i j := by rfl

/-- At `δ = 0`, `example42DeformationMatrix lam 0` coincides with
`(example42JordanForm lam).toMatrix`. -/
@[simp] theorem example42DeformationMatrix_zero (lam : ℂ) :
    example42DeformationMatrix lam 0 = (example42JordanForm lam).toMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private def example42DeformationLin (lam : ℂ) :
    (Fin 9 → ℂ) →ₗ[ℂ] Matrix (Fin 5) (Fin 5) ℂ where
  toFun δ := example42DeformationMatrix lam δ - (example42JordanForm lam).toMatrix
  map_add' δ₁ δ₂ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c δ := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `9`-parameter affine-linear Arnold deformation of `(example42JordanForm lam).toMatrix`. -/
def example42Deformation (lam : ℂ) : Deformation (example42JordanForm lam).toMatrix 9 :=
  Deformation.linear (example42JordanForm lam).toMatrix (example42DeformationLin lam)

/-- Applying `example42Deformation lam` to `δ` yields `example42DeformationMatrix lam δ`. -/
@[simp, grind =] theorem example42Deformation_apply (lam : ℂ) (δ : Fin 9 → ℂ) :
    example42Deformation lam δ = example42DeformationMatrix lam δ := by
  rw [example42Deformation, Deformation.linear_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [example42DeformationLin]

/-- The `9`-parameter Arnold deformation `example42Deformation lam` of `J_3(lam) ⊕ J_2(lam)` is
miniversal. -/
theorem isMiniversal_example42Deformation (lam : ℂ) :
    (example42Deformation lam).IsMiniversal := by
  let J := example42JordanForm lam
  have hmem (δ : Fin 9 → ℂ) :
      example42DeformationLin lam δ ∈ J.arnoldSubmodule := by
    rw [JordanForm.mem_arnoldSubmodule_iff]
    refine ⟨fun i₁ _ i₂ _ hne ↦ absurd (Fin.ext (by
        have h1 : (i₁ : ℕ) < 1 := i₁.isLt; have h2 : (i₂ : ℕ) < 1 := i₂.isLt; omega)) hne,
      fun i p q hpq ↦ ?_, fun i p q hqp ↦ ?_⟩
    · rw [mem_zeroDownSubmodule_iff]; intro a b ha
      dsimp only [J]
      rw [JordanForm.extractBlock_apply, example42JordanForm_idxEquiv,
        example42JordanForm_idxEquiv]
      have hp : (p : ℕ) < 2 := p.isLt
      have hq : (q : ℕ) < 2 := q.isLt
      have hpq' : (p : ℕ) ≤ (q : ℕ) := hpq
      rcases p with ⟨_ | ⟨_ | p'⟩, _⟩
      · have ha_lt : (a : ℕ) < 3 := a.isLt
        have ha_ne : (a : ℕ) + 1 ≠ 3 := ha
        have hrow : (0 * 3 + (a : ℕ)) = 0 ∨ (0 * 3 + (a : ℕ)) = 1 := by omega
        rcases hrow with hr0 | hr1
        · generalize_proofs pf1 pf2
          have hfin : (⟨0 * 3 + (a : ℕ), pf1⟩ : Fin 5) = 0 := Fin.ext hr0
          rw [hfin]; generalize (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = col
          fin_cases col <;> simp [example42DeformationLin]
        · generalize_proofs pf1 pf2
          have hfin : (⟨0 * 3 + (a : ℕ), pf1⟩ : Fin 5) = 1 := Fin.ext hr1
          rw [hfin]; generalize (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = col
          fin_cases col <;> simp [example42DeformationLin]
      · have hq1 : (q : ℕ) = 1 := by dsimp at hpq'; omega
        have ha_lt : (a : ℕ) < 2 := a.isLt
        have ha_ne : (a : ℕ) + 1 ≠ 2 := ha
        have hb_lt : (b : ℕ) < 2 := by
          have hb0 := b.isLt
          have hqe : q = ⟨1, by dsimp [J, example42JordanForm]; decide⟩ := Fin.ext hq1
          subst hqe; exact hb0
        have hr3 : 1 * 3 + (a : ℕ) = 3 := by omega
        have hcol : (q : ℕ) * 3 + (b : ℕ) = 3 ∨ (q : ℕ) * 3 + (b : ℕ) = 4 := by omega
        generalize_proofs pf1 pf2
        have hfin_r : (⟨1 * 3 + (a : ℕ), pf1⟩ : Fin 5) = 3 := Fin.ext hr3
        rcases hcol with hc3 | hc4
        · have hfin_c : (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = 3 := Fin.ext hc3
          rw [hfin_r, hfin_c]; simp [example42DeformationLin]
        · have hfin_c : (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = 4 := Fin.ext hc4
          rw [hfin_r, hfin_c]; simp [example42DeformationLin]
      · exfalso; dsimp at hp; omega
    · rw [mem_zeroLeftSubmodule_iff]; intro a b hb
      dsimp only [J]
      rw [JordanForm.extractBlock_apply, example42JordanForm_idxEquiv,
        example42JordanForm_idxEquiv]
      have hp : (p : ℕ) < 2 := p.isLt
      have hq : (q : ℕ) < 2 := q.isLt
      have hqp' : (q : ℕ) < (p : ℕ) := hqp
      have hp1 : (p : ℕ) = 1 := by omega
      have hq0 : (q : ℕ) = 0 := by omega
      have ha_lt : (a : ℕ) < 2 := by
        have ha0 := a.isLt
        have hpe : p = ⟨1, by dsimp [J, example42JordanForm]; decide⟩ := Fin.ext hp1
        subst hpe; exact ha0
      have hb_lt : (b : ℕ) < 3 := by
        have hb0 := b.isLt
        have hqe : q = ⟨0, by dsimp [J, example42JordanForm]; decide⟩ := Fin.ext hq0
        subst hqe; exact hb0
      have hb_ne : (b : ℕ) ≠ 0 := by simpa [Fin.ext_iff] using hb
      have hrow : (p : ℕ) * 3 + (a : ℕ) = 3 ∨ (p : ℕ) * 3 + (a : ℕ) = 4 := by omega
      have hcol : (q : ℕ) * 3 + (b : ℕ) = 1 ∨ (q : ℕ) * 3 + (b : ℕ) = 2 := by omega
      generalize_proofs pf1 pf2
      rcases hrow with hr3 | hr4 <;> rcases hcol with hc1 | hc2
      · rw [show (⟨(p : ℕ) * 3 + (a : ℕ), pf1⟩ : Fin 5) = 3 from Fin.ext hr3,
          show (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = 1 from Fin.ext hc1]
        simp [example42DeformationLin]
      · rw [show (⟨(p : ℕ) * 3 + (a : ℕ), pf1⟩ : Fin 5) = 3 from Fin.ext hr3,
          show (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = 2 from Fin.ext hc2]
        simp [example42DeformationLin]
      · rw [show (⟨(p : ℕ) * 3 + (a : ℕ), pf1⟩ : Fin 5) = 4 from Fin.ext hr4,
          show (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = 1 from Fin.ext hc1]
        simp [example42DeformationLin]
      · rw [show (⟨(p : ℕ) * 3 + (a : ℕ), pf1⟩ : Fin 5) = 4 from Fin.ext hr4,
          show (⟨(q : ℕ) * 3 + (b : ℕ), pf2⟩ : Fin 5) = 2 from Fin.ext hc2]
        simp [example42DeformationLin]
  let φ : (Fin 9 → ℂ) →ₗ[ℂ] J.arnoldSubmodule :=
    (example42DeformationLin lam).codRestrict J.arnoldSubmodule hmem
  have hinj : Function.Injective φ := by
    intro δ₁ δ₂ h
    have hm : example42DeformationMatrix lam δ₁ - (example42JordanForm lam).toMatrix =
        example42DeformationMatrix lam δ₂ - (example42JordanForm lam).toMatrix :=
      congrArg Subtype.val h
    have hm' (i j : Fin 5) :
        example42DeformationMatrix lam δ₁ i j - (example42JordanForm lam).toMatrix i j =
          example42DeformationMatrix lam δ₂ i j - (example42JordanForm lam).toMatrix i j := by
      have := congrFun (congrFun hm i) j
      simpa only [Matrix.sub_apply] using this
    ext k; fin_cases k
    · have h0 := hm' 2 0
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h0
    · have h1 := hm' 2 1
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h1
    · have h2 := hm' 2 2
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h2
    · have h3 := hm' 2 3
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h3
    · have h4 := hm' 2 4
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h4
    · have h5 := hm' 3 0
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h5
    · have h6 := hm' 4 0
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h6
    · have h7 := hm' 4 3
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h7
    · have h8 := hm' 4 4
      simpa [example42DeformationMatrix_apply, toMatrix_example42JordanForm_apply] using h8
  have hfin : Module.finrank ℂ (Fin 9 → ℂ) = Module.finrank ℂ J.arnoldSubmodule := by
    rw [Module.finrank_fin_fun, J.finrank_arnoldSubmodule]
    change 9 = ∑ _ : Fin 1, ∑ p : Fin 2, ∑ q : Fin 2, min ((![3, 2] : Fin 2 → ℕ) p) (![3, 2] q)
    decide
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hrr := φ.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrr
    exact hrr.trans hfin
  let e : (Fin 9 → ℂ) ≃ₗ[ℂ] J.arnoldSubmodule := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hdef : example42Deformation lam =
      Deformation.linear J.toMatrix (J.arnoldSubmodule.subtype.comp e.toLinearMap) := rfl
  rw [hdef, isMiniversal_linear_iff]
  have hrange :
      LinearMap.range (J.arnoldSubmodule.subtype.comp e.toLinearMap) = J.arnoldSubmodule := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  refine ⟨?_, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  rw [hrange]; exact isCompl_orbitTangentSpace_arnoldSubmodule J

/-- Canonical `5 × 5` Jordan form `J_4(lam) ⊕ J_1(lam)` with a single eigenvalue `lam` and block
sizes `(4, 1)`. -/
@[expose]
def example42JordanFormFourOne (lam : ℂ) : JordanForm ℂ 5 where
  r := 1
  eigenval := fun _ ↦ lam
  injective_eigenval := Function.injective_of_subsingleton _
  numBlocks := fun _ ↦ 2
  numBlocks_pos := fun _ ↦ by decide
  blockSize := fun _ ↦ ![4, 1]
  blockSize_pos i j := by fin_cases i; fin_cases j <;> decide
  antitone_blockSize i a b hab := by fin_cases i; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  sum_blockSize := by decide

/-- Entrywise evaluation of `(example42JordanFormFourOne lam).toMatrix`. -/
@[simp, grind =] theorem toMatrix_example42JordanFormFourOne_apply (lam : ℂ) (i j : Fin 5) :
    (example42JordanFormFourOne lam).toMatrix i j =
      (![![lam, 1, 0, 0, 0],
         ![0, lam, 1, 0, 0],
         ![0, 0, lam, 1, 0],
         ![0, 0, 0, lam, 0],
         ![0, 0, 0, 0, lam]] : Fin 5 → Fin 5 → ℂ) i j := by
  let i0 : Fin (example42JordanFormFourOne lam).r := ⟨0, Nat.zero_lt_one⟩
  let b0 : Fin ((example42JordanFormFourOne lam).numBlocks i0) :=
    ⟨0, by dsimp [example42JordanFormFourOne]; decide⟩
  let b1 : Fin ((example42JordanFormFourOne lam).numBlocks i0) :=
    ⟨1, by dsimp [example42JordanFormFourOne]; decide⟩
  let p : Fin 5 → (example42JordanFormFourOne lam).BlockIdx := fun k ↦
    match k with
    | ⟨0, _⟩ => ⟨i0, b0, ⟨0, by dsimp [i0, b0, example42JordanFormFourOne]; decide⟩⟩
    | ⟨1, _⟩ => ⟨i0, b0, ⟨1, by dsimp [i0, b0, example42JordanFormFourOne]; decide⟩⟩
    | ⟨2, _⟩ => ⟨i0, b0, ⟨2, by dsimp [i0, b0, example42JordanFormFourOne]; decide⟩⟩
    | ⟨3, _⟩ => ⟨i0, b0, ⟨3, by dsimp [i0, b0, example42JordanFormFourOne]; decide⟩⟩
    | ⟨4, _⟩ => ⟨i0, b1, ⟨0, by dsimp [i0, b1, example42JordanFormFourOne]; decide⟩⟩
  have hp (k : Fin 5) : (example42JordanFormFourOne lam).idxEquiv (p k) = k := by
    fin_cases k <;>
      exact Fin.ext (by
        rw [JordanForm.idxEquiv_def, Equiv.trans_apply, Equiv.trans_apply,
          Equiv.sigmaCongrRight_apply, finCongr_apply, Fin.val_cast,
          finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
        simp [p, i0, b0, b1, example42JordanFormFourOne])
  have h1 := hp i; have h2 := hp j
  conv_lhs =>
    rw [← h1, ← h2, (example42JordanFormFourOne lam).toMatrix_idxEquiv_apply,
      JordanForm.toBlockMatrix_def, Matrix.of_apply]
  simp_rw [upperJordanBlock_apply]
  fin_cases i <;> fin_cases j <;> dsimp [p, i0, b0, b1, example42JordanFormFourOne] <;> simp

/-- Canonical `5 × 5` Jordan form `J_1(l₁) ⊕ J_1(l₂) ⊕ J_1(l₃) ⊕ J_2(lam)` for pairwise distinct
eigenvalues `l₁, l₂, l₃, lam`. -/
@[expose]
def example42JordanFormSplit (lam l₁ l₂ l₃ : ℂ)
    (hinj : Function.Injective ![l₁, l₂, l₃, lam]) : JordanForm ℂ 5 where
  r := 4
  eigenval := ![l₁, l₂, l₃, lam]
  injective_eigenval := hinj
  numBlocks := fun _ ↦ 1
  numBlocks_pos _ := Nat.zero_lt_one
  blockSize i _ := if (i : ℕ) = 3 then 2 else 1
  blockSize_pos i _ := by split_ifs <;> decide
  antitone_blockSize _ a b _ := by fin_cases a; fin_cases b; exact le_rfl
  sum_blockSize := by decide

/-- Entrywise evaluation of `(example42JordanFormSplit lam l₁ l₂ l₃ hinj).toMatrix`. -/
@[simp, grind =] theorem toMatrix_example42JordanFormSplit_apply (lam l₁ l₂ l₃ : ℂ)
    (hinj : Function.Injective ![l₁, l₂, l₃, lam]) (i j : Fin 5) :
    (example42JordanFormSplit lam l₁ l₂ l₃ hinj).toMatrix i j =
      (![![l₁, 0, 0, 0, 0],
         ![0, l₂, 0, 0, 0],
         ![0, 0, l₃, 0, 0],
         ![0, 0, 0, lam, 1],
         ![0, 0, 0, 0, lam]] : Fin 5 → Fin 5 → ℂ) i j := by
  let J := example42JordanFormSplit lam l₁ l₂ l₃ hinj
  let i0 : Fin J.r := ⟨0, by dsimp [J, example42JordanFormSplit]; decide⟩
  let i1 : Fin J.r := ⟨1, by dsimp [J, example42JordanFormSplit]; decide⟩
  let i2 : Fin J.r := ⟨2, by dsimp [J, example42JordanFormSplit]; decide⟩
  let i3 : Fin J.r := ⟨3, by dsimp [J, example42JordanFormSplit]; decide⟩
  let b0 {idx : Fin J.r} : Fin (J.numBlocks idx) := ⟨0, Nat.zero_lt_one⟩
  let p : Fin 5 → J.BlockIdx := fun k ↦
    match k with
    | ⟨0, _⟩ => ⟨i0, b0, ⟨0, by dsimp [i0, b0, J, example42JordanFormSplit]; decide⟩⟩
    | ⟨1, _⟩ => ⟨i1, b0, ⟨0, by dsimp [i1, b0, J, example42JordanFormSplit]; decide⟩⟩
    | ⟨2, _⟩ => ⟨i2, b0, ⟨0, by dsimp [i2, b0, J, example42JordanFormSplit]; decide⟩⟩
    | ⟨3, _⟩ => ⟨i3, b0, ⟨0, by dsimp [i3, b0, J, example42JordanFormSplit]; decide⟩⟩
    | ⟨4, _⟩ => ⟨i3, b0, ⟨1, by dsimp [i3, b0, J, example42JordanFormSplit]; decide⟩⟩
  have hp (k : Fin 5) : J.idxEquiv (p k) = k := by
    fin_cases k <;> refine Fin.ext ?_
    all_goals
      rw [JordanForm.idxEquiv_def, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.sigmaCongrRight_apply, finCongr_apply, Fin.val_cast,
        finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
      simp [p, i0, i1, i2, i3, b0, J, example42JordanFormSplit,
        Fin.sum_univ_two, Fin.sum_univ_three]
    all_goals rfl
  have h1 := hp i; have h2 := hp j
  conv_lhs =>
    rw [← h1, ← h2, J.toMatrix_idxEquiv_apply, JordanForm.toBlockMatrix_def, Matrix.of_apply]
  simp_rw [upperJordanBlock_apply]
  fin_cases i <;> fin_cases j <;> dsimp [p, i0, i1, i2, i3, b0, J, example42JordanFormSplit] <;>
    simp

private lemma tendsto_example42DeformationMatrix_single (lam : ℂ) (k : Fin 9) :
    Tendsto (fun c : ℂ ↦ example42DeformationMatrix lam (Pi.single k c))
      (𝓝[≠] 0) (𝓝 (example42JordanForm lam).toMatrix) := by
  have hcont : Continuous (fun c : ℂ ↦ example42DeformationMatrix lam (Pi.single k c)) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [example42DeformationMatrix_apply, Pi.single_apply]
    all_goals
      fin_cases k <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          one_ne_zero, zero_ne_one, ↓reduceIte, add_zero, Matrix.cons_val', Matrix.cons_val,
          Matrix.cons_val_fin_one, Matrix.cons_val_one] <;>
        first | exact continuous_const | exact continuous_id |
          exact continuous_const.add continuous_id
  have h0 :
      example42DeformationMatrix lam (Pi.single k 0) = (example42JordanForm lam).toMatrix := by
    rw [Pi.single_zero, example42DeformationMatrix_zero]
  exact h0 ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma diagonal_mul_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] (d₁ d₂ : n → R) (M : Matrix n n R) (i j : n) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) i j = d₁ i * M i j * d₂ j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Perturbing only coordinate `3` (`δ = Pi.single 3 c` with `c ≠ 0`, entry `(2, 3)`) produces a
matrix conjugate via `diag(c, c, c, 1, 1)` to `upperJordanBlock 5 lam`, placing
`J_3(lam) ⊕ J_2(lam)` in the closure of both `similarityOrbit (upperJordanBlock 5 lam)` and
`jordanBundle (upperJordanBlock 5 lam)`. -/
theorem example42_case_delta4 (lam : ℂ) :
    (∀ {c : ℂ}, c ≠ 0 → ∃ S : GL (Fin 5) ℂ,
      (S⁻¹ : GL (Fin 5) ℂ) * example42DeformationMatrix lam (Pi.single 3 c) *
        (S : Matrix (Fin 5) (Fin 5) ℂ) = upperJordanBlock 5 lam) ∧
    (example42JordanForm lam).toMatrix ∈ closure (similarityOrbit (upperJordanBlock 5 lam)) ∧
    (example42JordanForm lam).toMatrix ∈ closure (jordanBundle (upperJordanBlock 5 lam)) := by
  have hconj {c : ℂ} (hc : c ≠ 0) :
      ∃ S : GL (Fin 5) ℂ,
        (S⁻¹ : GL (Fin 5) ℂ) * example42DeformationMatrix lam (Pi.single 3 c) *
          (S : Matrix (Fin 5) (Fin 5) ℂ) = upperJordanBlock 5 lam := by
    let S : GL (Fin 5) ℂ :=
      Units.mkOfMulEqOne (Matrix.diagonal ![c, c, c, 1, 1])
        (Matrix.diagonal ![c⁻¹, c⁻¹, c⁻¹, 1, 1])
        (by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [hc])
    have hS_inv : ((S⁻¹ : GL (Fin 5) ℂ) : Matrix (Fin 5) (Fin 5) ℂ) =
        Matrix.diagonal ![c⁻¹, c⁻¹, c⁻¹, 1, 1] := by
      apply Units.inv_eq_of_mul_eq_one_right
      change Matrix.diagonal ![c, c, c, 1, 1] * Matrix.diagonal ![c⁻¹, c⁻¹, c⁻¹, 1, 1] = 1
      rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [hc]
    refine ⟨S, ?_⟩
    rw [hS_inv]
    change Matrix.diagonal ![c⁻¹, c⁻¹, c⁻¹, 1, 1] *
      example42DeformationMatrix lam (Pi.single 3 c) *
      Matrix.diagonal ![c, c, c, 1, 1] = upperJordanBlock 5 lam
    ext i j
    rw [diagonal_mul_mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [example42DeformationMatrix_apply, upperJordanBlock_apply, hc]
    all_goals field_simp [hc]
  have horb : (example42JordanForm lam).toMatrix ∈
      closure (similarityOrbit (upperJordanBlock 5 lam)) := by
    refine mem_closure_of_tendsto (tendsto_example42DeformationMatrix_single lam 3) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨S, hS⟩ := hconj hc
    exact mem_similarityOrbit_iff.mpr ⟨S⁻¹, by simp [← hS, Matrix.mul_assoc]⟩
  have hbun : (example42JordanForm lam).toMatrix ∈
      closure (jordanBundle (upperJordanBlock 5 lam)) := by
    refine mem_closure_of_tendsto (tendsto_example42DeformationMatrix_single lam 3) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨S, hS⟩ := hconj hc
    rw [← conj_mem_jordanBundle_iff S, hS]
    exact self_mem_jordanBundle _
  exact ⟨hconj, horb, hbun⟩

/-- Perturbing only coordinate `4` (`δ = Pi.single 4 c` with `c ≠ 0`, entry `(2, 4)`) produces a
matrix conjugate to `(example42JordanFormFourOne lam).toMatrix`, placing `J_3(lam) ⊕ J_2(lam)` in
the closure of both the similarity orbit and the Jordan bundle of `J_4(lam) ⊕ J_1(lam)`. -/
theorem example42_case_delta5 (lam : ℂ) :
    (∀ {c : ℂ}, c ≠ 0 → ∃ S : GL (Fin 5) ℂ,
      (S⁻¹ : GL (Fin 5) ℂ) * example42DeformationMatrix lam (Pi.single 4 c) *
        (S : Matrix (Fin 5) (Fin 5) ℂ) = (example42JordanFormFourOne lam).toMatrix) ∧
    (example42JordanForm lam).toMatrix ∈
      closure (similarityOrbit (example42JordanFormFourOne lam).toMatrix) ∧
    (example42JordanForm lam).toMatrix ∈
      closure (jordanBundle (example42JordanFormFourOne lam).toMatrix) := by
  have hconj {c : ℂ} (hc : c ≠ 0) :
      ∃ S : GL (Fin 5) ℂ,
        (S⁻¹ : GL (Fin 5) ℂ) * example42DeformationMatrix lam (Pi.single 4 c) *
          (S : Matrix (Fin 5) (Fin 5) ℂ) = (example42JordanFormFourOne lam).toMatrix := by
    let Sm : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of
        ![![c, 0, 0, 0, 0],
          ![0, c, 0, 0, 0],
          ![0, 0, c, 0, 0],
          ![0, 0, 1, 0, 1],
          ![0, 0, 0, 1, 0]]
    let Sinv : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of
        ![![c⁻¹, 0, 0, 0, 0],
          ![0, c⁻¹, 0, 0, 0],
          ![0, 0, c⁻¹, 0, 0],
          ![0, 0, 0, 0, 1],
          ![0, 0, -c⁻¹, 1, 0]]
    have hmul : Sm * Sinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sm, Sinv, Matrix.mul_apply, Fin.sum_univ_five, hc]
    have hmul' : Sinv * Sm = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sm, Sinv, Matrix.mul_apply, Fin.sum_univ_five, hc]
    have hact : example42DeformationMatrix lam (Pi.single 4 c) * Sm =
        Sm * (example42JordanFormFourOne lam).toMatrix := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sm, example42DeformationMatrix_apply, toMatrix_example42JordanFormFourOne_apply,
          Matrix.mul_apply, Fin.sum_univ_five, mul_comm]
    let S : GL (Fin 5) ℂ := Units.mkOfMulEqOne Sm Sinv hmul
    have hS_inv : ((S⁻¹ : GL (Fin 5) ℂ) : Matrix (Fin 5) (Fin 5) ℂ) = Sinv :=
      Units.inv_eq_of_mul_eq_one_right hmul
    refine ⟨S, ?_⟩
    rw [hS_inv]
    change Sinv * example42DeformationMatrix lam (Pi.single 4 c) * Sm =
      (example42JordanFormFourOne lam).toMatrix
    rw [Matrix.mul_assoc, hact, ← Matrix.mul_assoc, hmul', Matrix.one_mul]
  have horb : (example42JordanForm lam).toMatrix ∈
      closure (similarityOrbit (example42JordanFormFourOne lam).toMatrix) := by
    refine mem_closure_of_tendsto (tendsto_example42DeformationMatrix_single lam 4) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨S, hS⟩ := hconj hc
    exact mem_similarityOrbit_iff.mpr ⟨S⁻¹, by simp [← hS, Matrix.mul_assoc]⟩
  have hbun : (example42JordanForm lam).toMatrix ∈
      closure (jordanBundle (example42JordanFormFourOne lam).toMatrix) := by
    refine mem_closure_of_tendsto (tendsto_example42DeformationMatrix_single lam 4) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    obtain ⟨S, hS⟩ := hconj hc
    rw [← conj_mem_jordanBundle_iff S, hS]
    exact self_mem_jordanBundle _
  exact ⟨hconj, horb, hbun⟩

/-- Perturbing only coordinate `0` (`δ = Pi.single 0 c` with `c ≠ 0`, entry `(2, 0)`) splits the
`3 × 3` Jordan block into three distinct eigenvalues `l₁ = lam + α, l₂ = lam + α ω,
l₃ = lam + α ω²` (`α³ = c`, `ω² + ω + 1 = 0`), producing a matrix conjugate to
`J_1(l₁) ⊕ J_1(l₂) ⊕ J_1(l₃) ⊕ J_2(lam)` and placing `J_3(lam) ⊕ J_2(lam)` in the closure of
`jordanBundle (example42JordanFormSplit lam μ₁ μ₂ μ₃ hinj).toMatrix` for every tuple of pairwise
distinct eigenvalues `μ₁, μ₂, μ₃, lam`. -/
theorem example42_case_delta1 (lam : ℂ) :
    (∀ {c : ℂ}, c ≠ 0 → ∃ (l₁ l₂ l₃ : ℂ) (hinj : Function.Injective ![l₁, l₂, l₃, lam])
      (S : GL (Fin 5) ℂ),
      (S⁻¹ : GL (Fin 5) ℂ) * example42DeformationMatrix lam (Pi.single 0 c) *
        (S : Matrix (Fin 5) (Fin 5) ℂ) = (example42JordanFormSplit lam l₁ l₂ l₃ hinj).toMatrix) ∧
    (∀ {μ₁ μ₂ μ₃ : ℂ} (hinj : Function.Injective ![μ₁, μ₂, μ₃, lam]),
      (example42JordanForm lam).toMatrix ∈
        closure (jordanBundle (example42JordanFormSplit lam μ₁ μ₂ μ₃ hinj).toMatrix)) := by
  obtain ⟨ω, hω_quad⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
    refine ⟨(-1 + Complex.I * Real.sqrt 3) / 2, ?_⟩
    have hsq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linear_combination (1 / 4 : ℂ) * hsq
  have hω_ne_one : ω ≠ 1 := fun h ↦ by rw [h] at hω_quad; norm_num at hω_quad
  have hω_ne_zero : ω ≠ 0 := fun h ↦ by rw [h] at hω_quad; norm_num at hω_quad
  have hω2_ne_one : ω ^ 2 ≠ 1 := fun h ↦ by
    have h3 : (-3 : ℂ) = 0 := by linear_combination (ω - 2) * hω_quad - (ω - 1) * h
    norm_num at h3
  have hω2_ne_ω : ω ^ 2 ≠ ω := fun h ↦ by
    have h2 : 2 * ω + 1 = 0 := by linear_combination hω_quad - h
    have h3 : (3 : ℂ) = 0 := by linear_combination 4 * hω_quad - (2 * ω + 1) * h2
    norm_num at h3
  have hconj {c : ℂ} (hc : c ≠ 0) :
      ∃ (l₁ l₂ l₃ : ℂ) (hinj : Function.Injective ![l₁, l₂, l₃, lam]) (S : GL (Fin 5) ℂ),
        (S⁻¹ : GL (Fin 5) ℂ) * example42DeformationMatrix lam (Pi.single 0 c) *
          (S : Matrix (Fin 5) (Fin 5) ℂ) =
            (example42JordanFormSplit lam l₁ l₂ l₃ hinj).toMatrix := by
    have hdeg : (Polynomial.X ^ 3 - Polynomial.C c : Polynomial ℂ).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 3) c]; decide
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C c) hdeg
    have hα3 : α ^ 3 = c := sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hα_root)
    have hα_ne : α ≠ 0 := fun h ↦ hc (by rw [← hα3, h]; norm_num)
    let l₁ : ℂ := lam + α
    let l₂ : ℂ := lam + α * ω
    let l₃ : ℂ := lam + α * ω ^ 2
    have hinj : Function.Injective ![l₁, l₂, l₃, lam] := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · change lam + α = lam + α * ω at hij
        exact False.elim (hω_ne_one (mul_left_cancel₀ hα_ne (by linear_combination -hij)))
      · change lam + α = lam + α * ω ^ 2 at hij
        exact False.elim (hω2_ne_one (mul_left_cancel₀ hα_ne (by linear_combination -hij)))
      · change lam + α = lam at hij
        exact False.elim (hα_ne (by linear_combination hij))
      · change lam + α * ω = lam + α at hij
        exact False.elim (hω_ne_one (mul_left_cancel₀ hα_ne (by linear_combination hij)))
      · rfl
      · change lam + α * ω = lam + α * ω ^ 2 at hij
        exact False.elim (hω2_ne_ω (mul_left_cancel₀ hα_ne (by linear_combination -hij)))
      · change lam + α * ω = lam at hij
        exact False.elim (mul_ne_zero hα_ne hω_ne_zero (by linear_combination hij))
      · change lam + α * ω ^ 2 = lam + α at hij
        exact False.elim (hω2_ne_one (mul_left_cancel₀ hα_ne (by linear_combination hij)))
      · change lam + α * ω ^ 2 = lam + α * ω at hij
        exact False.elim (hω2_ne_ω (mul_left_cancel₀ hα_ne (by linear_combination hij)))
      · rfl
      · change lam + α * ω ^ 2 = lam at hij
        exact False.elim (mul_ne_zero hα_ne (pow_ne_zero 2 hω_ne_zero) (by linear_combination hij))
      · change lam = lam + α at hij
        exact False.elim (hα_ne (by linear_combination -hij))
      · change lam = lam + α * ω at hij
        exact False.elim (mul_ne_zero hα_ne hω_ne_zero (by linear_combination -hij))
      · change lam = lam + α * ω ^ 2 at hij
        exact False.elim
          (mul_ne_zero hα_ne (pow_ne_zero 2 hω_ne_zero) (by linear_combination -hij))
      · rfl
    let Sm : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of
        ![![1, 1, 1, 0, 0],
          ![α, α * ω, α * ω ^ 2, 0, 0],
          ![α ^ 2, α ^ 2 * ω ^ 2, α ^ 2 * ω, 0, 0],
          ![0, 0, 0, 1, 0],
          ![0, 0, 0, 0, 1]]
    let Sinv : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of
        ![![1 / 3, α⁻¹ / 3, α⁻¹ ^ 2 / 3, 0, 0],
          ![1 / 3, α⁻¹ * ω ^ 2 / 3, α⁻¹ ^ 2 * ω / 3, 0, 0],
          ![1 / 3, α⁻¹ * ω / 3, α⁻¹ ^ 2 * ω ^ 2 / 3, 0, 0],
          ![0, 0, 0, 1, 0],
          ![0, 0, 0, 0, 1]]
    have hmul : Sm * Sinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sm, Sinv, Matrix.mul_apply, Fin.sum_univ_five]
      all_goals field_simp [hα_ne]
      · ring1
      · linear_combination hω_quad
      · linear_combination hω_quad
      · linear_combination α * hω_quad
      · linear_combination 2 * (ω - 1) * hω_quad
      · linear_combination (ω ^ 2 - ω + 1) * hω_quad
      · linear_combination α ^ 2 * hω_quad
      · linear_combination α * (ω ^ 2 - ω + 1) * hω_quad
      · linear_combination 2 * (ω - 1) * hω_quad
    have hmul' : Sinv * Sm = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sm, Sinv, Matrix.mul_apply, Fin.sum_univ_five]
      all_goals field_simp [hα_ne]
      · ring1
      · linear_combination hω_quad
      · linear_combination hω_quad
      · linear_combination hω_quad
      · linear_combination 2 * (ω - 1) * hω_quad
      · linear_combination (ω ^ 2 - ω + 1) * hω_quad
      · linear_combination hω_quad
      · linear_combination (ω ^ 2 - ω + 1) * hω_quad
      · linear_combination 2 * (ω - 1) * hω_quad
    have hact : example42DeformationMatrix lam (Pi.single 0 c) * Sm =
        Sm * (example42JordanFormSplit lam l₁ l₂ l₃ hinj).toMatrix := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Sm, example42DeformationMatrix_apply, toMatrix_example42JordanFormSplit_apply,
          Matrix.mul_apply, Fin.sum_univ_five, l₁, l₂, l₃, ← hα3]
      · ring1
      · ring1
      · linear_combination -α ^ 2 * ω * (ω - 1) * hω_quad
      · ring1
      · linear_combination -α ^ 3 * (ω - 1) * hω_quad
      · linear_combination -α ^ 3 * (ω - 1) * hω_quad
    let S : GL (Fin 5) ℂ := Units.mkOfMulEqOne Sm Sinv hmul
    have hS_inv : ((S⁻¹ : GL (Fin 5) ℂ) : Matrix (Fin 5) (Fin 5) ℂ) = Sinv :=
      Units.inv_eq_of_mul_eq_one_right hmul
    refine ⟨l₁, l₂, l₃, hinj, S, ?_⟩
    rw [hS_inv]
    change Sinv * example42DeformationMatrix lam (Pi.single 0 c) * Sm =
      (example42JordanFormSplit lam l₁ l₂ l₃ hinj).toMatrix
    rw [Matrix.mul_assoc, hact, ← Matrix.mul_assoc, hmul', Matrix.one_mul]
  refine ⟨hconj, fun {μ₁ μ₂ μ₃} hinj_μ ↦ ?_⟩
  refine mem_closure_of_tendsto (tendsto_example42DeformationMatrix_single lam 0) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨l₁, l₂, l₃, hinj_c, S, hS⟩ := hconj hc
  rw [← conj_mem_jordanBundle_iff S, hS]
  exact replaceEigenval_toMatrix_mem_jordanBundle
    (example42JordanFormSplit lam μ₁ μ₂ μ₃ hinj_μ) ![l₁, l₂, l₃, lam] hinj_c

end Example42

end Papers.arxiv_2312_14910
