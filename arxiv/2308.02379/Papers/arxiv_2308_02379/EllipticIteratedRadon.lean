module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meirav Amram, Michael Dettweiler, Stefan
   Reiter, "Monodromy of the Radon transform", arXiv:2308.02379,
   https://arxiv.org/abs/2308.02379. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02379.EllipticFibrationExample

import Mathlib.Tactic.LinearCombination

/-!
# Dual Braid Relations and Iterated Radon Splitting for the Elliptic Fibration Example

This module formalizes Section 5, Remark 5.2 (`\label{remstableP}`, Eq. (12) `\label{eqbraidmon5}`,
lines 1640--1655) of Meirav Amram, Michael Dettweiler, and Stefan Reiter, *Monodromy of the Radon
transform* (`arXiv:2308.02379v1`), over any field $k$ of characteristic $\neq 2$:

1. **Dual braid relations of Eq. (12)**: defines `dualBraidRel1`,
   `dualBraidRel2`, and `dualBraidRel3` in `TauCeti.BraidGroup 6` and proves Hurwitz invariance of
   `ellipticRadonTuple k` under all three relations (`ellipticRadonTuple_hurwitz_dualRels`).
2. **Iterated Radon transform and $1 \oplus 1$ splitting**: promotes `ellipticRadonTuple k` to
   `ellipticRadonGLTuple k`, computes the $2$-dimensional iterated parabolic quotient
   `ParabolicQuotient (ellipticRadonGLTuple k)` (`finrank_parabolicQuotient_ellipticRadonGLTuple`),
   constructs the iterated Radon monodromy tuple `iteratedEllipticRadonTuple k`, and proves that
   it is not simple (`not_isSimpleTuple_iteratedEllipticRadon`), decomposing as a $1 \oplus 1$
   direct sum of a $1$-dimensional trivial invariant subspace and a $1$-dimensional invariant
   subspace with quadratic monodromy $(-1, -1, -1, -1, 1, 1)$.

## Main declarations

* `Papers.arxiv_2308_02379.dualBraidRel1`,
  `Papers.arxiv_2308_02379.dualBraidRel2`,
  `Papers.arxiv_2308_02379.dualBraidRel3`: dual braid relations of Eq. (12).
* `Papers.arxiv_2308_02379.ellipticRadonTuple_hurwitz_dualRels`: Hurwitz invariance of the
  elliptic fibration Radon monodromy tuple under the dual braid relations.
* `Papers.arxiv_2308_02379.ellipticRadonGLTuple`,
  `Papers.arxiv_2308_02379.finrank_parabolicQuotient_ellipticRadonGLTuple`,
  `Papers.arxiv_2308_02379.iteratedEllipticRadonTuple`,
  `Papers.arxiv_2308_02379.not_isSimpleTuple_iteratedEllipticRadon`: rank-$2$ iterated Radon
  transform and its $1 \oplus 1$ splitting into trivial and quadratic summands.

## Source correspondence

- `main.tex` (`arXiv:2308.02379v1`), Section 5, Remark 5.2
  (`\label{remstableP}`, Eq. (12) `\label{eqbraidmon5}`, lines 1640--1655).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02379

open PaperLib.GroupTheory.Braid.HurwitzAction
open TauCeti (BraidGroup)
open TauCeti.BraidGroup

/-! ### 4. Remark 5.2: Dual Braid Relations and Iterated Radon Splitting -/

section Remark52

/-- First dual braid relation `(\beta_4 \beta_5 \beta_4)^2` of Eq. (12) in
`TauCeti.BraidGroup 6` (`arXiv:2308.02379v1`, Section 5, line 1644). -/
def dualBraidRel1 : BraidGroup 6 :=
  (sigma 3 * sigma 4 * sigma 3) ^ 2

/-- Definitional formula for `dualBraidRel1`. -/
theorem dualBraidRel1_def :
    dualBraidRel1 = (sigma 3 * sigma 4 * sigma 3) ^ 2 := rfl

/-- Second dual braid relation `\beta_3^2` of Eq. (12) in
`TauCeti.BraidGroup 6` (`arXiv:2308.02379v1`, Section 5, line 1644). -/
def dualBraidRel2 : BraidGroup 6 :=
  sigma 2 ^ 2

/-- Definitional formula for `dualBraidRel2`. -/
theorem dualBraidRel2_def :
    dualBraidRel2 = sigma 2 ^ 2 := rfl

/-- Third dual braid relation `\beta_3^{-1} (\beta_1 \beta_2 \beta_1)^2 \beta_3` of Eq. (12) in
`TauCeti.BraidGroup 6` (`arXiv:2308.02379v1`, Section 5, line 1644). -/
def dualBraidRel3 : BraidGroup 6 :=
  (sigma 2)⁻¹ * (sigma 0 * sigma 1 * sigma 0) ^ 2 * sigma 2

/-- Definitional formula for `dualBraidRel3`. -/
theorem dualBraidRel3_def :
    dualBraidRel3 = (sigma 2)⁻¹ * (sigma 0 * sigma 1 * sigma 0) ^ 2 * sigma 2 := rfl

/-- Inverse matrices of `ellipticRadonMat k`. -/
def ellipticRadonGLInv (k : Type*) [Field k] : Fin 6 → Matrix (Fin 2) (Fin 2) k
  | 0 => Matrix.of ![![1, 2], ![0, 1]]
  | 1 => Matrix.of ![![-1, 2], ![-2, 3]]
  | 2 => Matrix.of ![![1, 0], ![-2, 1]]
  | 3 => Matrix.of ![![1, 0], ![-2, 1]]
  | 4 => Matrix.of ![![3, 2], ![-2, -1]]
  | 5 => Matrix.of ![![1, 2], ![0, 1]]

private def ellipticIntMatInv : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![1, 2], ![0, 1]]
  | 1 => Matrix.of ![![-1, 2], ![-2, 3]]
  | 2 => Matrix.of ![![1, 0], ![-2, 1]]
  | 3 => Matrix.of ![![1, 0], ![-2, 1]]
  | 4 => Matrix.of ![![3, 2], ![-2, -1]]
  | 5 => Matrix.of ![![1, 2], ![0, 1]]

private lemma ellipticRadonGLInv_eq_cast (k : Type*) [Field k] (j : Fin 6) (r c : Fin 2) :
    ellipticRadonGLInv k j r c = ((ellipticIntMatInv j r c : ℤ) : k) := by
  fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [ellipticRadonGLInv, ellipticIntMatInv]

private lemma ellipticIntMat_mul_inv (j : Fin 6) :
    ellipticIntMat j * ellipticIntMatInv j = 1 := by
  revert j; decide

private lemma ellipticIntMat_inv_mul (j : Fin 6) :
    ellipticIntMatInv j * ellipticIntMat j = 1 := by
  revert j; decide

private lemma ellipticRadonMat_eq_map (k : Type*) [Field k] (j : Fin 6) :
    ellipticRadonMat k j = RingHom.mapMatrix (Int.castRingHom k) (ellipticIntMat j) := by
  ext r c; exact ellipticRadonMat_eq_cast k j r c

private lemma ellipticRadonGLInv_eq_map (k : Type*) [Field k] (j : Fin 6) :
    ellipticRadonGLInv k j = RingHom.mapMatrix (Int.castRingHom k) (ellipticIntMatInv j) := by
  ext r c; exact ellipticRadonGLInv_eq_cast k j r c

/-- Right-inverse identity `ellipticRadonMat k j * ellipticRadonGLInv k j = 1`. -/
theorem ellipticRadonMat_mul_inv (k : Type*) [Field k] (j : Fin 6) :
    ellipticRadonMat k j * ellipticRadonGLInv k j = 1 := by
  rw [ellipticRadonMat_eq_map, ellipticRadonGLInv_eq_map, ← map_mul, ellipticIntMat_mul_inv,
    map_one]

/-- Left-inverse identity `ellipticRadonGLInv k j * ellipticRadonMat k j = 1`. -/
theorem ellipticRadonGLInv_mul_mat (k : Type*) [Field k] (j : Fin 6) :
    ellipticRadonGLInv k j * ellipticRadonMat k j = 1 := by
  rw [ellipticRadonMat_eq_map, ellipticRadonGLInv_eq_map, ← map_mul, ellipticIntMat_inv_mul,
    map_one]

/-- Explicit `GL_2(k)` matrix realization of the six monodromy matrices `ellipticRadonMat k`. -/
def ellipticRadonGL (k : Type*) [Field k] (j : Fin 6) :
    Matrix.GeneralLinearGroup (Fin 2) k where
  val := ellipticRadonMat k j
  inv := ellipticRadonGLInv k j
  val_inv := ellipticRadonMat_mul_inv k j
  inv_val := ellipticRadonGLInv_mul_mat k j

/-- Definitional formula for `ellipticRadonGL`. -/
theorem ellipticRadonGL_def (k : Type*) [Field k] (j : Fin 6) :
    ellipticRadonGL k j =
      { val := ellipticRadonMat k j
        inv := ellipticRadonGLInv k j
        val_inv := ellipticRadonMat_mul_inv k j
        inv_val := ellipticRadonGLInv_mul_mat k j } := rfl

@[simp]
theorem ellipticRadonGL_val (k : Type*) [Field k] (j : Fin 6) :
    (ellipticRadonGL k j : Matrix (Fin 2) (Fin 2) k) = ellipticRadonMat k j := rfl

private def ellipticIntGL (j : Fin 6) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := ellipticIntMat j
  inv := ellipticIntMatInv j
  val_inv := ellipticIntMat_mul_inv j
  inv_val := ellipticIntMat_inv_mul j

private lemma ellipticRadonGL_eq_map_int (k : Type*) [Field k] :
    ellipticRadonGL k = Matrix.GeneralLinearGroup.map (Int.castRingHom k) ∘ ellipticIntGL := by
  ext j : 1
  apply Units.ext
  ext r c
  exact ellipticRadonMat_eq_cast k j r c

/-- Right-acting `GL_2(k)` tuple on `Fin 2 → k` realizing `ellipticRadonTuple k`. -/
def ellipticRadonGLTuple (k : Type*) [Field k] :
    Fin 6 → ((Fin 2 → k) ≃ₗ[k] (Fin 2 → k))ᵐᵒᵖ :=
  Matrix.GeneralLinearGroup.toRightGL ∘ ellipticRadonGL k

/-- Definitional formula for `ellipticRadonGLTuple`. -/
theorem ellipticRadonGLTuple_def (k : Type*) [Field k] :
    ellipticRadonGLTuple k = Matrix.GeneralLinearGroup.toRightGL ∘ ellipticRadonGL k := rfl

private def adj2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]

private def localEllipticIntMat : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![Matrix.of ![![1, -2], ![0, 1]],
    Matrix.of ![![3, -2], ![2, -1]],
    Matrix.of ![![1, 0], ![2, 1]],
    Matrix.of ![![1, 0], ![2, 1]],
    Matrix.of ![![-1, -2], ![2, 3]],
    Matrix.of ![![1, -2], ![0, 1]]]

private lemma ellipticIntMat_eq_local (j : Fin 6) :
    ellipticIntMat j = localEllipticIntMat j := by
  fin_cases j <;> rfl

private lemma ellipticIntMatInv_eq_adj2 (j : Fin 6) :
    ellipticIntMatInv j = adj2 (localEllipticIntMat j) := by
  fin_cases j <;> rfl

private def ellipticPrintedIntMatInv : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![1, 2], ![0, 1]]
  | 1 => Matrix.of ![![1, 0], ![2, 1]]
  | 2 => Matrix.of ![![3, 2], ![-2, -1]]
  | 3 => Matrix.of ![![3, 2], ![-2, -1]]
  | 4 => Matrix.of ![![5, 8], ![-2, -3]]
  | 5 => Matrix.of ![![1, 2], ![0, 1]]

private def localEllipticPrintedIntMat : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![Matrix.of ![![1, -2], ![0, 1]],
    Matrix.of ![![1, 0], ![-2, 1]],
    Matrix.of ![![-1, -2], ![2, 3]],
    Matrix.of ![![-1, -2], ![2, 3]],
    Matrix.of ![![-3, -8], ![2, 5]],
    Matrix.of ![![1, -2], ![0, 1]]]

private lemma ellipticPrintedIntMat_eq_local (j : Fin 6) :
    ellipticPrintedIntMat j = localEllipticPrintedIntMat j := by
  fin_cases j <;> rfl

private lemma ellipticPrintedIntMatInv_eq_adj2 (j : Fin 6) :
    ellipticPrintedIntMatInv j = adj2 (localEllipticPrintedIntMat j) := by
  fin_cases j <;> rfl

private def dualBraidWord1 : List (BraidLetter 6) :=
  [.pos 3, .pos 4, .pos 3, .pos 3, .pos 4, .pos 3]

private def dualBraidWord2 : List (BraidLetter 6) :=
  [.pos 2, .pos 2]

private def dualBraidWord3 : List (BraidLetter 6) :=
  [.neg 2, .pos 0, .pos 1, .pos 0, .pos 0, .pos 1, .pos 0, .pos 2]

private lemma evalBraidWord_dualBraidWords :
    evalBraidWord dualBraidWord1 = dualBraidRel1 ∧
      evalBraidWord dualBraidWord2 = dualBraidRel2 ∧
      evalBraidWord dualBraidWord3 = dualBraidRel3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dualBraidWord1, dualBraidRel1_def, sq, mul_assoc]
  · simp [dualBraidWord2, dualBraidRel2_def, sq]
  · simp [dualBraidWord3, dualBraidRel3_def, sq, mul_assoc]

private def intMatHurwitzLetter (M : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ) :
    BraidLetter 6 → (Fin 6 → Matrix (Fin 2) (Fin 2) ℤ)
  | .pos i, p =>
    let s : Fin 6 := ⟨i.1, by omega⟩
    let s' : Fin 6 := ⟨i.1 + 1, by omega⟩
    if p = s then M s'
    else if p = s' then adj2 (M s') * M s * M s'
    else M p
  | .neg i, p =>
    let s : Fin 6 := ⟨i.1, by omega⟩
    let s' : Fin 6 := ⟨i.1 + 1, by omega⟩
    if p = s then M s * M s' * adj2 (M s)
    else if p = s' then M s
    else M p

private def intMatHurwitzWord (M : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ) :
    List (BraidLetter 6) → (Fin 6 → Matrix (Fin 2) (Fin 2) ℤ)
  | [] => M
  | l :: ls => intMatHurwitzWord (intMatHurwitzLetter M l) ls

private lemma adj2_conj (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    adj2 (adj2 B * A * B) = adj2 B * adj2 A * B := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    (simp [adj2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring)

private lemma adj2_conj_neg (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    adj2 (A * B * adj2 A) = A * adj2 B * adj2 A := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [adj2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma strand6_eq (i : Fin 5) : strand (n := 6) i = ⟨i.1, by omega⟩ :=
  Fin.ext (val_strand (n := 6) i)

private lemma strandSucc6_eq (i : Fin 5) : strandSucc (n := 6) i = ⟨i.1 + 1, by omega⟩ :=
  Fin.ext (val_strandSucc (n := 6) i)

private lemma hurwitzRightAction_evalBraidLetter_eq_intMat
    (G : Fin 6 → Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hadj : ∀ p, ((G p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val = adj2 (G p).val)
    (l : BraidLetter 6) :
    (fun p ↦ (hurwitzRightAction G (evalBraidLetter l) p).val) =
      intMatHurwitzLetter (fun p ↦ (G p).val) l := by
  ext p
  cases l with
  | pos i =>
    by_cases h1 : p = strand i
    · subst h1
      simp only [evalBraidLetter_pos, hurwitzRightAction_sigma_strand]
      simp only [intMatHurwitzLetter, strand6_eq, strandSucc6_eq, ↓reduceIte]
    · by_cases h2 : p = strandSucc i
      · subst h2
        simp only [evalBraidLetter_pos, hurwitzRightAction_sigma_strandSucc, Units.val_mul, hadj]
        rw [strand6_eq, strandSucc6_eq] at h1
        simp only [intMatHurwitzLetter, strand6_eq, strandSucc6_eq, h1, ↓reduceIte]
      · simp only [evalBraidLetter_pos, hurwitzRightAction_sigma_of_ne i G h1 h2]
        rw [strand6_eq] at h1; rw [strandSucc6_eq] at h2
        simp only [intMatHurwitzLetter, h1, h2, ↓reduceIte]
  | neg i =>
    by_cases h1 : p = strand i
    · subst h1
      simp only [evalBraidLetter_neg, hurwitzRightAction_sigma_inv, hurwitzGenFun_strand,
        Units.val_mul, hadj]
      simp only [intMatHurwitzLetter, strand6_eq, strandSucc6_eq, ↓reduceIte]
    · by_cases h2 : p = strandSucc i
      · subst h2
        simp only [evalBraidLetter_neg, hurwitzRightAction_sigma_inv, hurwitzGenFun_strandSucc]
        rw [strand6_eq, strandSucc6_eq] at h1
        simp only [intMatHurwitzLetter, strand6_eq, strandSucc6_eq, h1, ↓reduceIte]
      · simp only [evalBraidLetter_neg, hurwitzRightAction_sigma_inv,
          hurwitzGenFun_of_ne i G h1 h2]
        rw [strand6_eq] at h1; rw [strandSucc6_eq] at h2
        simp only [intMatHurwitzLetter, h1, h2, ↓reduceIte]

private lemma hurwitzRightAction_evalBraidLetter_adj2
    (G : Fin 6 → Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hadj : ∀ p, ((G p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val = adj2 (G p).val)
    (l : BraidLetter 6) (p : Fin 6) :
    ((hurwitzRightAction G (evalBraidLetter l) p)⁻¹ :
      Matrix.GeneralLinearGroup (Fin 2) ℤ).val =
      adj2 (hurwitzRightAction G (evalBraidLetter l) p).val := by
  cases l with
  | pos i =>
    by_cases h1 : p = strand i
    · subst h1; simp [hadj]
    · by_cases h2 : p = strandSucc i
      · subst h2
        simp only [evalBraidLetter_pos, hurwitzRightAction_sigma_strandSucc, mul_inv_rev,
          inv_inv, Units.val_mul, hadj]
        rw [← mul_assoc]
        exact (adj2_conj _ _).symm
      · simp [hurwitzRightAction_sigma_of_ne i G h1 h2, hadj]
  | neg i =>
    by_cases h1 : p = strand i
    · subst h1
      simp only [evalBraidLetter_neg, hurwitzRightAction_sigma_inv, hurwitzGenFun_strand,
        mul_inv_rev, inv_inv, Units.val_mul, hadj]
      rw [← mul_assoc]
      exact (adj2_conj_neg _ _).symm
    · by_cases h2 : p = strandSucc i
      · subst h2
        simp [hurwitzRightAction_sigma_inv, hurwitzGenFun_strandSucc, hadj]
      · simp [hurwitzRightAction_sigma_inv, hurwitzGenFun_of_ne i G h1 h2, hadj]

private lemma hurwitzRightAction_evalBraidWord_eq_intMat :
    ∀ (w : List (BraidLetter 6)) (G : Fin 6 → Matrix.GeneralLinearGroup (Fin 2) ℤ),
      (∀ p, ((G p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val = adj2 (G p).val) →
      (fun p ↦ (hurwitzRightAction G (evalBraidWord w) p).val) =
        intMatHurwitzWord (fun p ↦ (G p).val) w
  | [], G, _ => by simp [intMatHurwitzWord]
  | l :: ls, G, hadj => by
    rw [evalBraidWord_cons, ← hurwitzRightAction_mul,
      hurwitzRightAction_evalBraidWord_eq_intMat ls _
        (hurwitzRightAction_evalBraidLetter_adj2 G hadj l),
      hurwitzRightAction_evalBraidLetter_eq_intMat G hadj l, intMatHurwitzWord]

private lemma intMatHurwitzWord_localEllipticIntMat_dualWords :
    intMatHurwitzWord localEllipticIntMat dualBraidWord1 = localEllipticIntMat ∧
      intMatHurwitzWord localEllipticIntMat dualBraidWord2 = localEllipticIntMat ∧
      intMatHurwitzWord localEllipticIntMat dualBraidWord3 = localEllipticIntMat := by
  decide

private lemma hurwitzRightAction_ellipticIntGL_dualRels :
    hurwitzRightAction ellipticIntGL dualBraidRel1 = ellipticIntGL ∧
      hurwitzRightAction ellipticIntGL dualBraidRel2 = ellipticIntGL ∧
      hurwitzRightAction ellipticIntGL dualBraidRel3 = ellipticIntGL := by
  rcases evalBraidWord_dualBraidWords with ⟨hw1, hw2, hw3⟩
  rcases intMatHurwitzWord_localEllipticIntMat_dualWords with ⟨h1, h2, h3⟩
  have hadj : ∀ p, ((ellipticIntGL p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val =
      adj2 (ellipticIntGL p).val := fun p ↦ by
    change ellipticIntMatInv p = adj2 (ellipticIntMat p)
    rw [ellipticIntMatInv_eq_adj2, ellipticIntMat_eq_local]
  have hval : (fun p ↦ (ellipticIntGL p).val) = localEllipticIntMat :=
    funext ellipticIntMat_eq_local
  refine ⟨?_, ?_, ?_⟩
  · ext p : 1; apply Units.ext
    have h :=
      congrFun (hurwitzRightAction_evalBraidWord_eq_intMat dualBraidWord1 ellipticIntGL hadj) p
    rw [hw1, hval, h1, ← ellipticIntMat_eq_local] at h
    exact h
  · ext p : 1; apply Units.ext
    have h :=
      congrFun (hurwitzRightAction_evalBraidWord_eq_intMat dualBraidWord2 ellipticIntGL hadj) p
    rw [hw2, hval, h2, ← ellipticIntMat_eq_local] at h
    exact h
  · ext p : 1; apply Units.ext
    have h :=
      congrFun (hurwitzRightAction_evalBraidWord_eq_intMat dualBraidWord3 ellipticIntGL hadj) p
    rw [hw3, hval, h3, ← ellipticIntMat_eq_local] at h
    exact h

/-- All three dual braid relations of Eq. (12) fix `ellipticRadonGL k` under
`hurwitzRightAction`. -/
theorem ellipticRadonGL_hurwitz_dualRels (k : Type*) [Field k] :
    hurwitzRightAction (ellipticRadonGL k) dualBraidRel1 = ellipticRadonGL k ∧
      hurwitzRightAction (ellipticRadonGL k) dualBraidRel2 = ellipticRadonGL k ∧
      hurwitzRightAction (ellipticRadonGL k) dualBraidRel3 = ellipticRadonGL k := by
  rcases hurwitzRightAction_ellipticIntGL_dualRels with ⟨h1, h2, h3⟩
  rw [ellipticRadonGL_eq_map_int k]
  refine ⟨?_, ?_, ?_⟩
  · rw [← comp_hurwitzRightAction, h1]
  · rw [← comp_hurwitzRightAction, h2]
  · rw [← comp_hurwitzRightAction, h3]

/-- All three dual braid relations of Eq. (12) fix `ellipticRadonGLTuple k` under
`hurwitzRightAction`. -/
theorem ellipticRadonGLTuple_hurwitz_dualRels (k : Type*) [Field k] :
    hurwitzRightAction (ellipticRadonGLTuple k) dualBraidRel1 = ellipticRadonGLTuple k ∧
      hurwitzRightAction (ellipticRadonGLTuple k) dualBraidRel2 = ellipticRadonGLTuple k ∧
      hurwitzRightAction (ellipticRadonGLTuple k) dualBraidRel3 = ellipticRadonGLTuple k := by
  rcases ellipticRadonGL_hurwitz_dualRels k with ⟨h1, h2, h3⟩
  rw [ellipticRadonGLTuple_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← comp_hurwitzRightAction, h1]
  · rw [← comp_hurwitzRightAction, h2]
  · rw [← comp_hurwitzRightAction, h3]

private noncomputable def ellipticBasisCoordEquiv (k : Type*) [Field k] [NeZero (2 : k)] :
    ParabolicQuotient (ellipticSeedTuple k) ≃ₗ[k] (Fin 2 → k) :=
  (ellipticQuotientBasis k).repr.trans (Finsupp.linearEquivFunOnFinite k k (Fin 2))

private noncomputable def ellipticBasisGLConj (k : Type*) [Field k] [NeZero (2 : k)] :
    Matrix.GeneralLinearGroup (Fin 2) k →*
      (ParabolicQuotient (ellipticSeedTuple k) ≃ₗ[k]
        ParabolicQuotient (ellipticSeedTuple k))ᵐᵒᵖ where
  toFun M :=
    MulOpposite.op
      ((ellipticBasisCoordEquiv k).trans
        (M.toRightGL.unop.trans (ellipticBasisCoordEquiv k).symm))
  map_one' := by
    apply MulOpposite.unop_injective
    ext x
    simp
  map_mul' M₁ M₂ := by
    apply MulOpposite.unop_injective
    ext x
    simp [MulOpposite.unop_mul]

private lemma ellipticRadonTuple_eq_conj_GL (k : Type*) [Field k] [NeZero (2 : k)] :
    ellipticRadonTuple k = ellipticBasisGLConj k ∘ ellipticRadonGL k := by
  ext j : 1
  apply MulOpposite.unop_injective
  refine LinearEquiv.ext fun x ↦ (ellipticQuotientBasis k).repr.injective ?_
  have hmat := ellipticRadonTuple_matrix k j x
  ext c
  have hc := congrFun hmat c
  simp only [Function.comp_apply, ellipticBasisGLConj, MonoidHom.coe_mk, OneHom.coe_mk,
    MulOpposite.unop_op, ellipticBasisCoordEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply,
    Matrix.GeneralLinearGroup.toRightGL_unop_apply, ellipticRadonGL_val]
  rw [rightAct_def] at hc
  exact hc

/-- **Remark 5.2(1)**: the Radon transform monodromy tuple
`ellipticRadonTuple k` is invariant under the right Hurwitz action of all three dual braid
relations `dualBraidRel1`, `dualBraidRel2`, and `dualBraidRel3` of Eq. (12). -/
theorem ellipticRadonTuple_hurwitz_dualRels (k : Type*) [Field k] [NeZero (2 : k)] :
    hurwitzRightAction (ellipticRadonTuple k) dualBraidRel1 = ellipticRadonTuple k ∧
      hurwitzRightAction (ellipticRadonTuple k) dualBraidRel2 = ellipticRadonTuple k ∧
      hurwitzRightAction (ellipticRadonTuple k) dualBraidRel3 = ellipticRadonTuple k := by
  rcases ellipticRadonGL_hurwitz_dualRels k with ⟨h1, h2, h3⟩
  rw [ellipticRadonTuple_eq_conj_GL k]
  refine ⟨?_, ?_, ?_⟩
  · rw [← comp_hurwitzRightAction, h1]
  · rw [← comp_hurwitzRightAction, h2]
  · rw [← comp_hurwitzRightAction, h3]

/-- Inverse matrices of the printed $6$-tuple `ellipticPrintedMat k`. -/
def ellipticPrintedMatInv (k : Type*) [Field k] : Fin 6 → Matrix (Fin 2) (Fin 2) k
  | 0 => Matrix.of ![![1, 2], ![0, 1]]
  | 1 => Matrix.of ![![1, 0], ![2, 1]]
  | 2 => Matrix.of ![![3, 2], ![-2, -1]]
  | 3 => Matrix.of ![![3, 2], ![-2, -1]]
  | 4 => Matrix.of ![![5, 8], ![-2, -3]]
  | 5 => Matrix.of ![![1, 2], ![0, 1]]

private lemma ellipticPrintedMatInv_eq_cast (k : Type*) [Field k] (j : Fin 6) (r c : Fin 2) :
    ellipticPrintedMatInv k j r c = ((ellipticPrintedIntMatInv j r c : ℤ) : k) := by
  fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [ellipticPrintedMatInv, ellipticPrintedIntMatInv]

private lemma ellipticPrintedIntMat_mul_inv (j : Fin 6) :
    ellipticPrintedIntMat j * ellipticPrintedIntMatInv j = 1 := by
  revert j; decide

private lemma ellipticPrintedIntMat_inv_mul (j : Fin 6) :
    ellipticPrintedIntMatInv j * ellipticPrintedIntMat j = 1 := by
  revert j; decide

private lemma ellipticPrintedMat_eq_map (k : Type*) [Field k] (j : Fin 6) :
    ellipticPrintedMat k j = RingHom.mapMatrix (Int.castRingHom k) (ellipticPrintedIntMat j) := by
  ext r c; exact ellipticPrintedMat_eq_cast k j r c

private lemma ellipticPrintedMatInv_eq_map (k : Type*) [Field k] (j : Fin 6) :
    ellipticPrintedMatInv k j =
      RingHom.mapMatrix (Int.castRingHom k) (ellipticPrintedIntMatInv j) := by
  ext r c; exact ellipticPrintedMatInv_eq_cast k j r c

/-- Right-inverse identity `ellipticPrintedMat k j * ellipticPrintedMatInv k j = 1`. -/
theorem ellipticPrintedMat_mul_inv (k : Type*) [Field k] (j : Fin 6) :
    ellipticPrintedMat k j * ellipticPrintedMatInv k j = 1 := by
  rw [ellipticPrintedMat_eq_map, ellipticPrintedMatInv_eq_map, ← map_mul,
    ellipticPrintedIntMat_mul_inv, map_one]

/-- Left-inverse identity `ellipticPrintedMatInv k j * ellipticPrintedMat k j = 1`. -/
theorem ellipticPrintedMatInv_mul_mat (k : Type*) [Field k] (j : Fin 6) :
    ellipticPrintedMatInv k j * ellipticPrintedMat k j = 1 := by
  rw [ellipticPrintedMat_eq_map, ellipticPrintedMatInv_eq_map, ← map_mul,
    ellipticPrintedIntMat_inv_mul, map_one]

/-- `GL_2(k)` matrix realization of the printed $6$-tuple `ellipticPrintedMat k` of Proposition
5.1. -/
def ellipticPrintedGLTuple (k : Type*) [Field k] (j : Fin 6) :
    Matrix.GeneralLinearGroup (Fin 2) k where
  val := ellipticPrintedMat k j
  inv := ellipticPrintedMatInv k j
  val_inv := ellipticPrintedMat_mul_inv k j
  inv_val := ellipticPrintedMatInv_mul_mat k j

private def ellipticPrintedIntGL (j : Fin 6) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := ellipticPrintedIntMat j
  inv := ellipticPrintedIntMatInv j
  val_inv := ellipticPrintedIntMat_mul_inv j
  inv_val := ellipticPrintedIntMat_inv_mul j

private lemma ellipticPrintedGLTuple_eq_map_int (k : Type*) [Field k] :
    ellipticPrintedGLTuple k =
      Matrix.GeneralLinearGroup.map (Int.castRingHom k) ∘ ellipticPrintedIntGL := by
  ext j : 1
  apply Units.ext
  ext r c
  exact ellipticPrintedMat_eq_cast k j r c

private lemma intMatHurwitzWord_localEllipticPrintedIntMat_rel3_zero :
    (intMatHurwitzWord localEllipticPrintedIntMat dualBraidWord3 0) 1 0 = 32 := by
  decide

private lemma hurwitzRightAction_ellipticPrintedIntGL_rel3_zero :
    (hurwitzRightAction ellipticPrintedIntGL dualBraidRel3 0).val 1 0 = 32 := by
  rcases evalBraidWord_dualBraidWords with ⟨_, _, hw3⟩
  have hadj : ∀ p, ((ellipticPrintedIntGL p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val =
      adj2 (ellipticPrintedIntGL p).val := fun p ↦ by
    change ellipticPrintedIntMatInv p = adj2 (ellipticPrintedIntMat p)
    rw [ellipticPrintedIntMatInv_eq_adj2, ellipticPrintedIntMat_eq_local]
  have hval : (fun p ↦ (ellipticPrintedIntGL p).val) = localEllipticPrintedIntMat :=
    funext ellipticPrintedIntMat_eq_local
  have h := congrFun
    (hurwitzRightAction_evalBraidWord_eq_intMat dualBraidWord3 ellipticPrintedIntGL hadj) 0
  rw [hw3, hval] at h
  rw [h, intMatHurwitzWord_localEllipticPrintedIntMat_rel3_zero]

/-- **Erratum counterexample (dual braid relation)**: when `NeZero (2 : k)`, the printed $6$-tuple
`ellipticPrintedGLTuple k` of Proposition 5.1 is not invariant under the third dual braid relation
`dualBraidRel3` of Eq. (12). -/
theorem ellipticPrintedMat_not_braid_rel3 (k : Type*) [Field k] [NeZero (2 : k)] :
    hurwitzRightAction (ellipticPrintedGLTuple k) dualBraidRel3 ≠ ellipticPrintedGLTuple k := by
  intro h
  have h010 := congrArg
    (fun t : Fin 6 → Matrix.GeneralLinearGroup (Fin 2) k ↦ (t 0).val 1 0) h
  have hcast :
      (hurwitzRightAction (ellipticPrintedGLTuple k) dualBraidRel3 0).val 1 0 =
        (((hurwitzRightAction ellipticPrintedIntGL dualBraidRel3 0).val 1 0 : ℤ) : k) := by
    rw [ellipticPrintedGLTuple_eq_map_int k, ← comp_hurwitzRightAction]
    rfl
  rw [hcast, hurwitzRightAction_ellipticPrintedIntGL_rel3_zero] at h010
  simp only [ellipticPrintedGLTuple, ellipticPrintedMat_apply, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h010
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have h32 : ((32 : ℤ) : k) ≠ 0 := by
    rw [show ((32 : ℤ) : k) = 2 * 2 * 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2) h2
  exact h32 h010

private lemma monodromyProd_ellipticIntGL : monodromyProd ellipticIntGL = 1 := by
  rw [monodromyProd_def]
  apply Units.ext
  decide

/-- The ordered monodromy product of `ellipticRadonGLTuple k` equals `1`. -/
theorem monodromyProd_ellipticRadonGLTuple (k : Type*) [Field k] :
    monodromyProd (ellipticRadonGLTuple k) = 1 := by
  let φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* ((Fin 2 → k) ≃ₗ[k] (Fin 2 → k))ᵐᵒᵖ :=
    Matrix.GeneralLinearGroup.toRightGL.comp
      (Matrix.GeneralLinearGroup.map (Int.castRingHom k))
  have hfn : ellipticRadonGLTuple k = φ ∘ ellipticIntGL := by
    rw [ellipticRadonGLTuple_def, ellipticRadonGL_eq_map_int k]
    rfl
  rw [hfn, ← map_monodromyProd φ, monodromyProd_ellipticIntGL, map_one]

/-- When `NeZero (2 : k)`, `ellipticRadonGLTuple k` acts irreducibly (`IsSimpleTuple`) on
`Fin 2 → k`. -/
theorem isSimpleTuple_ellipticRadonGLTuple (k : Type*) [Field k] [NeZero (2 : k)] :
    IsSimpleTuple (ellipticRadonGLTuple k) := by
  let e := ellipticBasisCoordEquiv k
  have hconj :
      ellipticRadonGLTuple k =
        fun j ↦ MulOpposite.op (e.symm.trans ((ellipticRadonTuple k j).unop.trans e)) := by
    ext j
    apply MulOpposite.unop_injective
    ext v c
    have hmat := ellipticRadonTuple_matrix k j (e.symm v)
    have hrepr :
        (ellipticQuotientBasis k).repr (e.symm v) =
          (Finsupp.linearEquivFunOnFinite k k (Fin 2)).symm v := by
      simp [e, ellipticBasisCoordEquiv]
    rw [hrepr] at hmat
    have hc := congrFun hmat c
    rw [rightAct_def] at hc
    exact hc.symm
  rcases isSimpleTuple_ellipticRadonTuple k with ⟨_, hsimple⟩
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  let W' : Submodule k (ParabolicQuotient (ellipticSeedTuple k)) := W.comap e.toLinearMap
  have hW' : ∀ j : Fin 6, ∀ u ∈ W', rightAct (ellipticRadonTuple k j) u ∈ W' := by
    intro j u hu
    rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hu ⊢
    have hj := hW j (e u) hu
    have heq :
        rightAct (ellipticRadonGLTuple k j) (e u) = e (rightAct (ellipticRadonTuple k j) u) := by
      rw [hconj]
      simp [rightAct_def]
    rwa [heq] at hj
  rcases hsimple W' hW' with hbot | htop
  · left
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro v hv
    have hev : e.symm v ∈ W' := by
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact hv
    exact e.symm.map_eq_zero_iff.mp (hbot (e.symm v) hev)
  · right
    rw [Submodule.eq_top_iff'] at htop ⊢
    intro v
    have hev := htop (e.symm v)
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hev
    exact hev

/-- When `NeZero (2 : k)`, every matrix in `ellipticRadonGLTuple k` has $1$-dimensional fixed
subspace (`Module.finrank k (fixedSubmodule (ellipticRadonGLTuple k j)) = 1`). -/
theorem fixedSubmodule_ellipticRadonGLTuple_finrank (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 6) :
    Module.finrank k (fixedSubmodule (ellipticRadonGLTuple k j)) = 1 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  let v₀ : Fin 2 → k :=
    match j with
    | 0 => ![0, 1] | 1 => ![1, -1] | 2 => ![1, 0]
    | 3 => ![1, 0] | 4 => ![1, 1] | 5 => ![0, 1]
  have hv₀_ne : v₀ ≠ 0 := by
    fin_cases j <;> intro h <;>
      first | exact one_ne_zero (congrFun h 0) | exact one_ne_zero (congrFun h 1)
  have heq : fixedSubmodule (ellipticRadonGLTuple k j) = Submodule.span k {v₀} := by
    apply le_antisymm
    · intro v hv
      rw [mem_fixedSubmodule, ellipticRadonGLTuple_def, Function.comp_apply, rightAct_toRightGL,
        ellipticRadonGL_val] at hv
      rw [Submodule.mem_span_singleton]
      fin_cases j
      · have h1 := congrFun hv 1
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        have hv0 : v 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -h1 : (2 : k) * v 0 = 0)).resolve_left h2
        exact ⟨v 1, by ext c; fin_cases c <;> simp [v₀, hv0]⟩
      · have h0 := congrFun hv 0
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        have hs : v 0 + v 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination h0 : (2 : k) * (v 0 + v 1) = 0)).resolve_left h2
        exact ⟨v 0, by ext c; fin_cases c <;> simp [v₀]; linear_combination -hs⟩
      · have h0 := congrFun hv 0
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        have hv1 : v 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination h0 : (2 : k) * v 1 = 0)).resolve_left h2
        exact ⟨v 0, by ext c; fin_cases c <;> simp [v₀, hv1]⟩
      · have h0 := congrFun hv 0
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        have hv1 : v 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination h0 : (2 : k) * v 1 = 0)).resolve_left h2
        exact ⟨v 0, by ext c; fin_cases c <;> simp [v₀, hv1]⟩
      · have h0 := congrFun hv 0
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        have hs : v 1 - v 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination h0 : (2 : k) * (v 1 - v 0) = 0)).resolve_left h2
        exact ⟨v 0, by ext c; fin_cases c <;> simp [v₀]; linear_combination -hs⟩
      · have h1 := congrFun hv 1
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        have hv0 : v 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -h1 : (2 : k) * v 0 = 0)).resolve_left h2
        exact ⟨v 1, by ext c; fin_cases c <;> simp [v₀, hv0]⟩
    · rw [Submodule.span_singleton_le_iff_mem, mem_fixedSubmodule, ellipticRadonGLTuple_def,
        Function.comp_apply, rightAct_toRightGL, ellipticRadonGL_val]
      fin_cases j <;> ext c <;> fin_cases c <;>
        simp [v₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply] <;> ring
  rw [heq]
  exact finrank_span_singleton hv₀_ne

private lemma ellipticRadonGLTuple_zero_ne_one (k : Type*) [Field k] [NeZero (2 : k)] :
    ellipticRadonGLTuple k 0 ≠ 1 := by
  intro h
  have h01 := congrArg (fun g : ((Fin 2 → k) ≃ₗ[k] (Fin 2 → k))ᵐᵒᵖ ↦ rightAct g ![1, 0] 1) h
  rw [ellipticRadonGLTuple_def, Function.comp_apply, rightAct_toRightGL,
    ellipticRadonGL_val] at h01
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
    rightAct_one] at h01
  exact NeZero.ne (2 : k) (by linear_combination -h01)

/-- **Remark 5.2(2) (iterated Radon stalk rank)**: by the Ogg--Shafarevich formula, the dual
Radon transform stalk `ParabolicQuotient (ellipticRadonGLTuple k)` has `k`-dimension
`2 * (6 - 2) - 6 * 1 = 2`. -/
theorem finrank_parabolicQuotient_ellipticRadonGLTuple (k : Type*) [Field k] [NeZero (2 : k)] :
    Module.finrank k (ParabolicQuotient (ellipticRadonGLTuple k)) = 2 := by
  have hstalk := finrank_radonStalk_of_isSimpleTuple
    (isSimpleTuple_ellipticRadonGLTuple k) (monodromyProd_ellipticRadonGLTuple k)
    ⟨0, ellipticRadonGLTuple_zero_ne_one k⟩
  have hsum :
      ∑ j : Fin 6, Module.finrank k (fixedSubmodule (ellipticRadonGLTuple k j)) = 6 := by
    simp only [fixedSubmodule_ellipticRadonGLTuple_finrank k, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_one]
  rw [hsum, Module.finrank_pi, Fintype.card_fin] at hstalk
  simpa using hstalk

/-- Explicit ambient cocycle basis vectors `f_0` and `f_1` in `Fin 6 → (Fin 2 → k)` for
`ParabolicQuotient (ellipticRadonGLTuple k)`. -/
def iteratedEllipticCocycleVec (k : Type*) [Ring k] : Fin 2 → Fin 6 → (Fin 2 → k)
  | 0 => ![![0, 0], ![0, 0], ![1, 0], ![-1, 0], ![0, 0], ![0, 0]]
  | 1 => ![![0, 0], ![1, -1], ![1, 0], ![0, 0], ![0, 0], ![0, -1]]

private def iteratedEllipticIntCocycleVec : Fin 2 → Fin 6 → Fin 2 → ℤ
  | 0, 2, 0 => 1
  | 0, 3, 0 => -1
  | 1, 1, 0 => 1
  | 1, 1, 1 => -1
  | 1, 2, 0 => 1
  | 1, 5, 1 => -1
  | _, _, _ => 0

private lemma iteratedEllipticCocycleVec_eq_cast (k : Type*) [Field k] (r : Fin 2)
    (j : Fin 6) (c : Fin 2) :
    iteratedEllipticCocycleVec k r j c = ((iteratedEllipticIntCocycleVec r j c : ℤ) : k) := by
  fin_cases r <;> fin_cases j <;> fin_cases c <;>
    simp [iteratedEllipticCocycleVec, iteratedEllipticIntCocycleVec]

/-- Each vector `iteratedEllipticCocycleVec k r` lies in
`parabolicHSubmodule (ellipticRadonGLTuple k)`. -/
theorem iteratedEllipticCocycleVec_mem_H (k : Type*) [Field k] [NeZero (2 : k)] (r : Fin 2) :
    iteratedEllipticCocycleVec k r ∈ parabolicHSubmodule (ellipticRadonGLTuple k) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rw [mem_parabolicHSubmodule]
  refine ⟨?_, ?_⟩
  · rw [mem_parabolicImageSubmodule]
    intro j
    let pre : Fin 2 → Fin 6 → Fin 2 → k
      | 0, 2, 1 => (2 : k)⁻¹
      | 0, 3, 1 => -(2 : k)⁻¹
      | 1, 1, 0 => (2 : k)⁻¹
      | 1, 2, 1 => (2 : k)⁻¹
      | 1, 5, 0 => (2 : k)⁻¹
      | _, _, _ => 0
    refine ⟨pre r j, ?_⟩
    ext c
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, ← rightAct_def,
      ellipticRadonGLTuple_def, Function.comp_apply, rightAct_toRightGL, ellipticRadonGL_val]
    fin_cases r <;> fin_cases j <;> fin_cases c <;>
      { simp only [ellipticRadonMat_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Fin.isValue,
          pre, iteratedEllipticCocycleVec_eq_cast, iteratedEllipticIntCocycleVec,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        ring_nf
        first | done | rw [inv_mul_cancel₀ h2] }
  · fin_cases r <;> ext c <;> fin_cases c <;>
      simp [iteratedEllipticCocycleVec, cocycleSum_def, suffixProd_def, Fin.sum_univ_six,
        List.ofFn_succ, ellipticRadonGLTuple_def, rightAct_toRightGL, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply] <;> ring

/-- Bundled cocycle vectors in `parabolicHSubmodule (ellipticRadonGLTuple k)`. -/
def iteratedEllipticCocycleSubmoduleVec (k : Type*) [Field k] [NeZero (2 : k)] (r : Fin 2) :
    parabolicHSubmodule (ellipticRadonGLTuple k) :=
  ⟨iteratedEllipticCocycleVec k r, iteratedEllipticCocycleVec_mem_H k r⟩

/-- The quotient classes of `iteratedEllipticCocycleSubmoduleVec k` are `k`-linearly independent
in `ParabolicQuotient (ellipticRadonGLTuple k)`. -/
theorem iteratedEllipticCocycle_quotient_linearIndependent (k : Type*) [Field k]
    [NeZero (2 : k)] :
    LinearIndependent k
      (fun r : Fin 2 ↦
        (Submodule.Quotient.mk (iteratedEllipticCocycleSubmoduleVec k r) :
          ParabolicQuotient (ellipticRadonGLTuple k))) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum :
      Submodule.Quotient.mk (∑ i : Fin 2, c i • iteratedEllipticCocycleSubmoduleVec k i) =
        (0 : ParabolicQuotient (ellipticRadonGLTuple k)) := by
    rw [Fin.sum_univ_two, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_smul]
    simpa [Fin.sum_univ_two] using hc
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_parabolicESubmodule] at hsum
  rcases hsum with ⟨w, hw⟩
  have hw_eval : ∀ (j : Fin 6) (d : Fin 2),
      (w 0 * ellipticRadonMat k j 0 d + w 1 * ellipticRadonMat k j 1 d) - w d =
        c 0 * iteratedEllipticCocycleVec k 0 j d + c 1 * iteratedEllipticCocycleVec k 1 j d := by
    intro j d
    have h := congrFun (hw j) d
    rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at h
    simp only [ellipticRadonGLTuple_def, Function.comp_apply, rightAct_toRightGL,
      ellipticRadonGL_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, iteratedEllipticCocycleSubmoduleVec] at h
    exact h
  have h01 : -(2 : k) * w 0 = 0 := by
    have h := hw_eval 0 1
    simp only [iteratedEllipticCocycleVec, ellipticRadonMat_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h
    linear_combination h
  have h10 : 2 * w 0 + 2 * w 1 = c 1 := by
    have h := hw_eval 1 0
    simp only [iteratedEllipticCocycleVec, ellipticRadonMat_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h
    linear_combination h
  have h20 : 2 * w 1 = c 0 + c 1 := by
    have h := hw_eval 2 0
    simp only [ellipticRadonMat_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] at h
    rw [show iteratedEllipticCocycleVec k 0 2 0 = 1 from rfl,
      show iteratedEllipticCocycleVec k 1 2 0 = 1 from rfl] at h
    linear_combination h
  have h30 : 2 * w 1 = -c 0 := by
    have h := hw_eval 3 0
    simp only [ellipticRadonMat_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] at h
    rw [show iteratedEllipticCocycleVec k 0 3 0 = -1 from rfl,
      show iteratedEllipticCocycleVec k 1 3 0 = 0 from rfl] at h
    linear_combination h
  have hw0 : w 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h01 : (2 : k) * w 0 = 0)).resolve_left h2
  have hc0 : c 0 = 0 := by linear_combination -h20 + h10 - 2 * hw0
  have hw1 : w 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination h30 - hc0 : (2 : k) * w 1 = 0)).resolve_left h2
  have hc1 : c 1 = 0 := by linear_combination -h10 + 2 * hw0 + 2 * hw1
  intro r; fin_cases r <;> assumption

/-- Explicit $2$-element $k$-basis of `ParabolicQuotient (ellipticRadonGLTuple k)`. -/
noncomputable def iteratedEllipticQuotientBasis (k : Type*) [Field k] [NeZero (2 : k)] :
    Module.Basis (Fin 2) k (ParabolicQuotient (ellipticRadonGLTuple k)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (iteratedEllipticCocycle_quotient_linearIndependent k)
    (by rw [Fintype.card_fin, finrank_parabolicQuotient_ellipticRadonGLTuple k])

@[simp]
theorem iteratedEllipticQuotientBasis_apply (k : Type*) [Field k] [NeZero (2 : k)] (r : Fin 2) :
    iteratedEllipticQuotientBasis k r =
      Submodule.Quotient.mk (iteratedEllipticCocycleSubmoduleVec k r) := by
  rw [iteratedEllipticQuotientBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Explicit coordinate formula for `iteratedEllipticQuotientBasis k` on any cocycle vector `v`. -/
theorem iteratedEllipticQuotientBasis_repr_mk (k : Type*) [Field k] [NeZero (2 : k)]
    (v : parabolicHSubmodule (ellipticRadonGLTuple k)) :
    (iteratedEllipticQuotientBasis k).repr (Submodule.Quotient.mk v) =
      ![v.1 2 0 - v.1 0 1 - v.1 1 0, 2 * v.1 0 1 + 2 * v.1 1 0 - v.1 2 0 - v.1 3 0] := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hrepr :
      (iteratedEllipticQuotientBasis k).repr (Submodule.Quotient.mk v) =
        Finsupp.equivFunOnFinite.symm
          ![v.1 2 0 - v.1 0 1 - v.1 1 0, 2 * v.1 0 1 + 2 * v.1 1 0 - v.1 2 0 - v.1 3 0] := by
    apply (iteratedEllipticQuotientBasis k).repr.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ (fun i a ↦ a • iteratedEllipticQuotientBasis k i)
        (fun _ ↦ zero_smul _ _)]
    simp only [iteratedEllipticQuotientBasis_apply, Fin.sum_univ_two, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
      mem_parabolicESubmodule]
    have himg := mem_parabolicImageSubmodule.mp (mem_parabolicHSubmodule.mp v.2).1
    rcases himg 0 with ⟨u0, hu0⟩; rcases himg 1 with ⟨u1, hu1⟩; rcases himg 2 with ⟨u2, hu2⟩
    rcases himg 3 with ⟨u3, hu3⟩; rcases himg 4 with ⟨u4, hu4⟩; rcases himg 5 with ⟨u5, hu5⟩
    have h00 := congrFun hu0 0; have h10 := congrFun hu1 0; have h11 := congrFun hu1 1
    have h21 := congrFun hu2 1; have h31 := congrFun hu3 1; have h40 := congrFun hu4 0
    have h41 := congrFun hu4 1; have h50 := congrFun hu5 0
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, ← rightAct_def,
      ellipticRadonGLTuple_def, Function.comp_apply, rightAct_toRightGL, ellipticRadonGL_val,
      Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h11 h21 h31 h40 h41 h50
    have hv00 : v.1 0 0 = 0 := by linear_combination -h00
    have hv11 : v.1 1 1 = -v.1 1 0 := by linear_combination -h10 - h11
    have hv21 : v.1 2 1 = 0 := by linear_combination -h21
    have hv31 : v.1 3 1 = 0 := by linear_combination -h31
    have hv41 : v.1 4 1 = v.1 4 0 := by linear_combination h40 - h41
    have hv50 : v.1 5 0 = 0 := by linear_combination -h50
    have hcoc := (mem_parabolicHSubmodule.mp v.2).2
    have hcoc0 := congrFun hcoc 0; have hcoc1 := congrFun hcoc 1
    simp only [cocycleSum_def, suffixProd_def, Fin.sum_univ_six, Fin.reduceSucc,
      List.ofFn_succ, List.ofFn_zero, List.drop, List.prod_cons, List.prod_nil, mul_one,
      rightAct_mul, rightAct_one, ellipticRadonGLTuple_def, Function.comp_apply,
      rightAct_toRightGL, ellipticRadonGL_val, Pi.add_apply, Pi.zero_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, ellipticRadonMat_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hcoc0 hcoc1
    simp only [hv00, hv11, hv21, hv31, hv41, hv50] at hcoc0 hcoc1
    ring_nf at hcoc0 hcoc1
    have hv01_half : (2 : k)⁻¹ * v.1 0 1 * 2 = v.1 0 1 := by
      linear_combination v.1 0 1 * inv_mul_cancel₀ h2
    have hv01_4 : (2 : k)⁻¹ * v.1 0 1 * 4 = 2 * v.1 0 1 := by
      linear_combination 2 * v.1 0 1 * inv_mul_cancel₀ h2
    have hv10_half : (2 : k)⁻¹ * v.1 1 0 * 2 = v.1 1 0 := by
      linear_combination v.1 1 0 * inv_mul_cancel₀ h2
    have hv20_half : (2 : k)⁻¹ * v.1 2 0 * 2 = v.1 2 0 := by
      linear_combination v.1 2 0 * inv_mul_cancel₀ h2
    have hv30_half : (2 : k)⁻¹ * v.1 3 0 * 2 = v.1 3 0 := by
      linear_combination v.1 3 0 * inv_mul_cancel₀ h2
    refine ⟨![-(2 : k)⁻¹ * v.1 0 1, (2 : k)⁻¹ * (v.1 2 0 + v.1 3 0 - v.1 0 1 - v.1 1 0)],
      fun j ↦ ?_⟩
    ext c
    fin_cases j <;> fin_cases c <;>
      { dsimp only
        simp only [ellipticRadonGLTuple_def, Function.comp_apply, rightAct_toRightGL,
          ellipticRadonGL_val, ellipticRadonMat_apply, iteratedEllipticCocycleSubmoduleVec,
          iteratedEllipticCocycleVec_eq_cast, iteratedEllipticIntCocycleVec,
          Int.cast_zero, Int.cast_one, Int.cast_neg, Finsupp.equivFunOnFinite_symm_apply_apply,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hv00, hv11, hv21, hv31,
          hv41, hv50]
        ring_nf
        (try rw [hv01_half]); (try rw [hv01_4]); (try rw [hv10_half])
        (try rw [hv20_half]); (try rw [hv30_half])
        first | done | ring | linear_combination -hcoc0 | linear_combination -(hcoc0 + hcoc1) }
  rw [hrepr]
  rfl

/-- Six-tuple of braids in `TauCeti.BraidGroup 6` generated by the dual braid relations of
Eq. (12) (`dualBraidRel1`, `dualBraidRel2`, `dualBraidRel3`), whose iterated Radon monodromy
splits into a trivial local system and `(-1, -1, -1, -1, 1, 1)`. -/
def ellipticDualBraidTuple : Fin 6 → BraidGroup 6
  | 0 => dualBraidRel1
  | 1 => dualBraidRel1
  | 2 => dualBraidRel3
  | 3 => dualBraidRel3
  | 4 => dualBraidRel2
  | 5 => (dualBraidRel1 * dualBraidRel1 * dualBraidRel3 * dualBraidRel3 * dualBraidRel2)⁻¹

/-- Every braid in `ellipticDualBraidTuple` stabilizes `ellipticRadonGLTuple k` under
`hurwitzRightAction`. -/
theorem hurwitzRightAction_ellipticRadonGLTuple_dualBraids (k : Type*) [Field k] (j : Fin 6) :
    hurwitzRightAction (ellipticRadonGLTuple k) (ellipticDualBraidTuple j) =
      ellipticRadonGLTuple k := by
  rcases ellipticRadonGLTuple_hurwitz_dualRels k with ⟨h1, h2, h3⟩
  fin_cases j
  · exact h1
  · exact h1
  · exact h3
  · exact h3
  · exact h2
  · dsimp [ellipticDualBraidTuple]
    have hprod :
        hurwitzRightAction (ellipticRadonGLTuple k)
            (dualBraidRel1 * dualBraidRel1 * dualBraidRel3 * dualBraidRel3 * dualBraidRel2) =
          ellipticRadonGLTuple k := by
      simp only [← hurwitzRightAction_mul, h1, h2, h3]
    calc
      hurwitzRightAction (ellipticRadonGLTuple k)
          (dualBraidRel1 * dualBraidRel1 * dualBraidRel3 * dualBraidRel3 * dualBraidRel2)⁻¹ =
        hurwitzRightAction
          (hurwitzRightAction (ellipticRadonGLTuple k)
            (dualBraidRel1 * dualBraidRel1 * dualBraidRel3 * dualBraidRel3 * dualBraidRel2))
          (dualBraidRel1 * dualBraidRel1 * dualBraidRel3 * dualBraidRel3 * dualBraidRel2)⁻¹ := by
          rw [hprod]
      _ = ellipticRadonGLTuple k := hurwitzRightAction_inv_cancel _ _

/-- Iterated Radon monodromy $6$-tuple on `ParabolicQuotient (ellipticRadonGLTuple k)` induced by
`ellipticDualBraidTuple`. -/
def iteratedEllipticRadonTuple (k : Type*) [Field k] :
    Fin 6 →
      (ParabolicQuotient (ellipticRadonGLTuple k) ≃ₗ[k]
        ParabolicQuotient (ellipticRadonGLTuple k))ᵐᵒᵖ :=
  radonMonodromyTuple (ellipticRadonGLTuple k) ellipticDualBraidTuple
    (hurwitzRightAction_ellipticRadonGLTuple_dualBraids k)

private lemma map_intGL_vecMul (k : Type*) [Field k]
    (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) (d : Fin 2) :
    Matrix.vecMul (fun c ↦ ((v c : ℤ) : k))
        (Matrix.GeneralLinearGroup.map (Int.castRingHom k) M : Matrix (Fin 2) (Fin 2) k) d =
      ((Matrix.vecMul v (M : Matrix (Fin 2) (Fin 2) ℤ) d : ℤ) : k) := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma map_intGL_vecMul_fun (k : Type*) [Field k]
    (M : Matrix.GeneralLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    Matrix.vecMul (fun c ↦ ((v c : ℤ) : k))
        (Matrix.GeneralLinearGroup.map (Int.castRingHom k) M : Matrix (Fin 2) (Fin 2) k) =
      fun d ↦ ((Matrix.vecMul v (M : Matrix (Fin 2) (Fin 2) ℤ) d : ℤ) : k) :=
  funext (map_intGL_vecMul k M v)

private def intMatLetterMap (M : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ) :
    BraidLetter 6 → (Fin 6 → (Fin 2 → ℤ)) → (Fin 6 → (Fin 2 → ℤ))
  | .pos i, v, p =>
    let s : Fin 6 := ⟨i.1, by omega⟩
    let s' : Fin 6 := ⟨i.1 + 1, by omega⟩
    if p = s then v s'
    else if p = s' then
      Matrix.vecMul (v s) (M s') + v s' -
        Matrix.vecMul (v s') (adj2 (M s') * M s * M s')
    else v p
  | .neg i, v, p =>
    let s : Fin 6 := ⟨i.1, by omega⟩
    let s' : Fin 6 := ⟨i.1 + 1, by omega⟩
    if p = s then
      Matrix.vecMul (v s' - v s + Matrix.vecMul (v s) (M s')) (adj2 (M s))
    else if p = s' then v s
    else v p

private def intMatWordMap (M : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ) :
    List (BraidLetter 6) → (Fin 6 → (Fin 2 → ℤ)) → (Fin 6 → (Fin 2 → ℤ))
  | [], v => v
  | l :: ls, v =>
    intMatWordMap (intMatHurwitzLetter M l) ls (intMatLetterMap M l v)

private lemma ambientBraidLetterMap_eq_intMat
    (G : Fin 6 → Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (hadj : ∀ p, ((G p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val = adj2 (G p).val)
    (l : BraidLetter 6) (v : Fin 6 → (Fin 2 → ℤ)) :
    ambientBraidLetterMap (Matrix.GeneralLinearGroup.toRightGL ∘ G) l v =
      intMatLetterMap (fun p ↦ (G p).val) l v := by
  ext p
  cases l with
  | pos i =>
    by_cases h1 : p = strand i
    · subst h1
      simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_strand]
      simp only [intMatLetterMap, strand6_eq, strandSucc6_eq, ↓reduceIte]
    · by_cases h2 : p = strandSucc i
      · subst h2
        simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_strandSucc, Function.comp_apply,
          ← map_inv, ← map_mul, rightAct_toRightGL, Units.val_mul, hadj]
        rw [strand6_eq, strandSucc6_eq] at h1
        simp only [intMatLetterMap, strand6_eq, strandSucc6_eq, h1, ↓reduceIte]
      · simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_of_ne _ _ _ h1 h2]
        rw [strand6_eq] at h1; rw [strandSucc6_eq] at h2
        simp only [intMatLetterMap, h1, h2, ↓reduceIte]
  | neg i =>
    by_cases h1 : p = strand i
    · subst h1
      simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strand, Function.comp_apply,
        ← map_inv, rightAct_toRightGL, hadj]
      simp only [intMatLetterMap, strand6_eq, strandSucc6_eq, ↓reduceIte]
    · by_cases h2 : p = strandSucc i
      · subst h2
        simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strandSucc]
        rw [strand6_eq, strandSucc6_eq] at h1
        simp only [intMatLetterMap, strand6_eq, strandSucc6_eq, h1, ↓reduceIte]
      · simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_of_ne _ _ _ h1 h2]
        rw [strand6_eq] at h1; rw [strandSucc6_eq] at h2
        simp only [intMatLetterMap, h1, h2, ↓reduceIte]

private lemma ambientBraidWordMap_eq_intMat :
    ∀ (w : List (BraidLetter 6)) (G : Fin 6 → Matrix.GeneralLinearGroup (Fin 2) ℤ)
      (v : Fin 6 → (Fin 2 → ℤ)),
      (∀ p, ((G p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val = adj2 (G p).val) →
      ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ G) w v =
        intMatWordMap (fun p ↦ (G p).val) w v
  | [], _, _, _ => rfl
  | l :: ls, G, v, hadj => by
    rw [ambientBraidWordMap_cons, LinearMap.comp_apply, ← comp_hurwitzRightAction,
      ambientBraidWordMap_eq_intMat ls _ _ (hurwitzRightAction_evalBraidLetter_adj2 G hadj l),
      hurwitzRightAction_evalBraidLetter_eq_intMat G hadj l,
      ambientBraidLetterMap_eq_intMat G hadj l, intMatWordMap]

private lemma ambientBraidWordMap_intGL_comm (k : Type*) [Field k] :
    ∀ (w : List (BraidLetter 6)) (G : Fin 6 → Matrix.GeneralLinearGroup (Fin 2) ℤ)
      (v : Fin 6 → (Fin 2 → ℤ)) (j : Fin 6) (c : Fin 2),
      ambientBraidWordMap
          (Matrix.GeneralLinearGroup.toRightGL ∘
            (Matrix.GeneralLinearGroup.map (Int.castRingHom k) ∘ G)) w
          (fun p d ↦ ((v p d : ℤ) : k)) j c =
        ((ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ G) w v j c : ℤ) : k)
  | [], _, _, _, _ => rfl
  | l :: ls, G, v, j, c => by
    let φ : Matrix.GeneralLinearGroup (Fin 2) ℤ →* ((Fin 2 → k) ≃ₗ[k] (Fin 2 → k))ᵐᵒᵖ :=
      Matrix.GeneralLinearGroup.toRightGL.comp
        (Matrix.GeneralLinearGroup.map (Int.castRingHom k))
    have hinv :
        hurwitzRightAction (φ ∘ G) (evalBraidLetter l) =
          φ ∘ hurwitzRightAction G (evalBraidLetter l) :=
      (comp_hurwitzRightAction φ G (evalBraidLetter l)).symm
    have hinv0 :
        hurwitzRightAction (Matrix.GeneralLinearGroup.toRightGL ∘ G) (evalBraidLetter l) =
          Matrix.GeneralLinearGroup.toRightGL ∘ hurwitzRightAction G (evalBraidLetter l) :=
      (comp_hurwitzRightAction Matrix.GeneralLinearGroup.toRightGL G (evalBraidLetter l)).symm
    have hsub_add : ∀ (a b c : Fin 2 → ℤ),
        ((fun d ↦ ((a d : ℤ) : k)) - (fun d ↦ ((b d : ℤ) : k))) + (fun d ↦ ((c d : ℤ) : k)) =
          fun d ↦ (((a - b + c) d : ℤ) : k) := fun a b c ↦ by
      ext d; simp
    have hstep :
        ambientBraidLetterMap (φ ∘ G) l (fun p d ↦ ((v p d : ℤ) : k)) =
          fun p d ↦
            ((ambientBraidLetterMap (Matrix.GeneralLinearGroup.toRightGL ∘ G) l v p d : ℤ) :
              k) := by
      ext p d
      cases l with
      | pos i =>
        by_cases h1 : p = strand i
        · subst h1; simp
        · by_cases h2 : p = strandSucc i
          · subst h2
            simp only [ambientBraidLetterMap_pos, ambientBraidGenMap_strandSucc, φ,
              MonoidHom.coe_comp, Function.comp_apply, rightAct_toRightGL, ← map_inv, ← map_mul,
              map_intGL_vecMul_fun, Pi.add_apply, Pi.sub_apply]
            push_cast
            rfl
          · simp [ambientBraidGenMap_of_ne _ _ _ h1 h2]
      | neg i =>
        by_cases h1 : p = strand i
        · subst h1
          simp only [ambientBraidLetterMap_neg, ambientBraidGenInvMap_strand, φ,
            MonoidHom.coe_comp, Function.comp_apply, ← map_inv, rightAct_toRightGL,
            map_intGL_vecMul_fun, hsub_add]
        · by_cases h2 : p = strandSucc i
          · subst h2; simp
          · simp [ambientBraidGenInvMap_of_ne _ _ _ h1 h2]
    have hφ :
        φ ∘ hurwitzRightAction G (evalBraidLetter l) =
          Matrix.GeneralLinearGroup.toRightGL ∘
            (Matrix.GeneralLinearGroup.map (Int.castRingHom k) ∘
              hurwitzRightAction G (evalBraidLetter l)) := rfl
    change ambientBraidWordMap (φ ∘ G) (l :: ls) (fun p d ↦ ((v p d : ℤ) : k)) j c = _
    rw [ambientBraidWordMap_cons, LinearMap.comp_apply, hinv, hφ, hstep, ambientBraidWordMap_cons,
      LinearMap.comp_apply, hinv0]
    exact ambientBraidWordMap_intGL_comm k ls (hurwitzRightAction G (evalBraidLetter l))
      (ambientBraidLetterMap (Matrix.GeneralLinearGroup.toRightGL ∘ G) l v) j c

private def dualRelIntMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![1, -2], ![0, -1]]
  | 1 => Matrix.of ![![1, 0], ![0, 1]]
  | 2 => Matrix.of ![![1, -2], ![0, -1]]

private def dualRelWord : Fin 3 → List (BraidLetter 6)
  | 0 => dualBraidWord1
  | 1 => dualBraidWord2
  | 2 => dualBraidWord3

private lemma dualRelIntMat_spec (m : Fin 3) (r c : Fin 2) :
    let v' := ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ ellipticIntGL)
      (dualRelWord m) (iteratedEllipticIntCocycleVec r)
    (![v' 2 0 - v' 0 1 - v' 1 0, 2 * v' 0 1 + 2 * v' 1 0 - v' 2 0 - v' 3 0] : Fin 2 → ℤ) c =
      dualRelIntMat m r c := by
  have hadj : ∀ p, ((ellipticIntGL p)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ).val =
      adj2 (ellipticIntGL p).val := fun p ↦ by
    change ellipticIntMatInv p = adj2 (ellipticIntMat p)
    rw [ellipticIntMatInv_eq_adj2, ellipticIntMat_eq_local]
  have hval : (fun p ↦ (ellipticIntGL p).val) = localEllipticIntMat :=
    funext ellipticIntMat_eq_local
  dsimp only
  rw [ambientBraidWordMap_eq_intMat _ _ _ hadj, hval]
  fin_cases m <;> fin_cases r <;> fin_cases c <;> decide

private lemma hurwitzRightAction_ellipticRadonGLTuple_dualRelWord (k : Type*) [Field k]
    (m : Fin 3) :
    hurwitzRightAction (ellipticRadonGLTuple k) (evalBraidWord (dualRelWord m)) =
      ellipticRadonGLTuple k := by
  rcases evalBraidWord_dualBraidWords with ⟨hw1, hw2, hw3⟩
  rcases ellipticRadonGLTuple_hurwitz_dualRels k with ⟨h1, h2, h3⟩
  fin_cases m
  · simp only [dualRelWord, hw1, h1]
  · simp only [dualRelWord, hw2, h2]
  · simp only [dualRelWord, hw3, h3]

private lemma iteratedElliptic_dualRel_action (k : Type*) [Field k] [NeZero (2 : k)]
    (m : Fin 3) (x : ParabolicQuotient (ellipticRadonGLTuple k)) :
    (iteratedEllipticQuotientBasis k).repr
        (parabolicQuotientCongr (hurwitzRightAction_ellipticRadonGLTuple_dualRelWord k m)
          (parabolicBraidEquiv (ellipticRadonGLTuple k) (evalBraidWord (dualRelWord m)) x)) =
      Matrix.vecMul ((iteratedEllipticQuotientBasis k).repr x)
        (RingHom.mapMatrix (Int.castRingHom k) (dualRelIntMat m)) := by
  let b := iteratedEllipticQuotientBasis k
  have hx : x = ∑ r : Fin 2, b.repr x r • b r := (b.sum_repr x).symm
  conv_lhs =>
    rw [hx, map_sum, map_sum, map_sum]
    simp only [map_smul]
  ext c
  change
    (Finsupp.applyAddHom c)
        (∑ r : Fin 2,
          b.repr x r •
            (iteratedEllipticQuotientBasis k).repr
              (parabolicQuotientCongr (hurwitzRightAction_ellipticRadonGLTuple_dualRelWord k m)
                (parabolicBraidEquiv (ellipticRadonGLTuple k) (evalBraidWord (dualRelWord m))
                  (b r)))) =
      Matrix.vecMul ((iteratedEllipticQuotientBasis k).repr x)
        (RingHom.mapMatrix (Int.castRingHom k) (dualRelIntMat m)) c
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [iteratedEllipticQuotientBasis_apply, ← parabolicBraidWordEquiv_def,
    parabolicBraidWordEquiv_mk, parabolicQuotientCongr_mk, iteratedEllipticQuotientBasis_repr_mk]
  have hvec :
      ambientBraidWordMap (ellipticRadonGLTuple k) (dualRelWord m)
          (iteratedEllipticCocycleSubmoduleVec k r).1 =
        fun j d ↦
          ((ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ ellipticIntGL)
            (dualRelWord m) (iteratedEllipticIntCocycleVec r) j d : ℤ) : k) := by
    ext j d
    have h0 :
        (iteratedEllipticCocycleSubmoduleVec k r).1 =
          fun p q ↦ ((iteratedEllipticIntCocycleVec r p q : ℤ) : k) := by
      ext p q
      exact iteratedEllipticCocycleVec_eq_cast k r p q
    rw [h0]
    have hfn :
        ellipticRadonGLTuple k =
          Matrix.GeneralLinearGroup.toRightGL ∘
            (Matrix.GeneralLinearGroup.map (Int.castRingHom k) ∘ ellipticIntGL) := by
      rw [ellipticRadonGLTuple_def, ellipticRadonGL_eq_map_int k]
    rw [hfn]
    exact ambientBraidWordMap_intGL_comm k (dualRelWord m) ellipticIntGL
      (iteratedEllipticIntCocycleVec r) j d
  have hspec := congrArg (Int.cast (R := k)) (dualRelIntMat_spec m r c)
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  dsimp only
  rw [← hspec]
  fin_cases c <;> simp [hvec]

/-- Exact $2 \times 2$ matrices representing `iteratedEllipticRadonTuple k j` in
`iteratedEllipticQuotientBasis k`. -/
def iteratedEllipticRadonMat (k : Type*) [Field k] : Fin 6 → Matrix (Fin 2) (Fin 2) k
  | 0 => Matrix.of ![![1, -2], ![0, -1]]
  | 1 => Matrix.of ![![1, -2], ![0, -1]]
  | 2 => Matrix.of ![![1, -2], ![0, -1]]
  | 3 => Matrix.of ![![1, -2], ![0, -1]]
  | 4 => Matrix.of ![![1, 0], ![0, 1]]
  | 5 => Matrix.of ![![1, 0], ![0, 1]]

private lemma iteratedEllipticRadonTuple_of_eq (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 6) (m : Fin 3) (hb : ellipticDualBraidTuple j = evalBraidWord (dualRelWord m))
    (x : ParabolicQuotient (ellipticRadonGLTuple k)) :
    (iteratedEllipticQuotientBasis k).repr (rightAct (iteratedEllipticRadonTuple k j) x) =
      Matrix.vecMul ((iteratedEllipticQuotientBasis k).repr x)
        (RingHom.mapMatrix (Int.castRingHom k) (dualRelIntMat m)) := by
  have h1 :
      rightAct (iteratedEllipticRadonTuple k j) x =
        parabolicQuotientCongr (hurwitzRightAction_ellipticRadonGLTuple_dualRelWord k m)
          (parabolicBraidEquiv (ellipticRadonGLTuple k) (evalBraidWord (dualRelWord m)) x) := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      simp only [iteratedEllipticRadonTuple, radonMonodromyTuple_def, rightAct_def,
        MulOpposite.unop_op, LinearEquiv.trans_apply, parabolicBraidEquiv_mk,
        parabolicQuotientCongr_mk, Submodule.Quotient.eq, Submodule.mem_comap,
        Submodule.coe_subtype, Submodule.coe_sub]
      rw [hb]
      simp only [sub_self, zero_mem]
  rw [h1]
  exact iteratedElliptic_dualRel_action k m x

private lemma iteratedEllipticRadonTuple_matrix_lt_five (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 5) (x : ParabolicQuotient (ellipticRadonGLTuple k)) :
    (iteratedEllipticQuotientBasis k).repr (rightAct (iteratedEllipticRadonTuple k j.castSucc) x) =
      Matrix.vecMul ((iteratedEllipticQuotientBasis k).repr x)
        (iteratedEllipticRadonMat k j.castSucc) := by
  rcases evalBraidWord_dualBraidWords with ⟨hw1, hw2, hw3⟩
  fin_cases j
  · rw [show ((fun i : Fin 5 ↦ i) ⟨0, by omega⟩).castSucc = 0 from rfl,
      iteratedEllipticRadonTuple_of_eq k 0 0 hw1.symm x]
    congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp [dualRelIntMat, iteratedEllipticRadonMat]
  · rw [show ((fun i : Fin 5 ↦ i) ⟨1, by omega⟩).castSucc = 1 from rfl,
      iteratedEllipticRadonTuple_of_eq k 1 0 hw1.symm x]
    congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp [dualRelIntMat, iteratedEllipticRadonMat]
  · rw [show ((fun i : Fin 5 ↦ i) ⟨2, by omega⟩).castSucc = 2 from rfl,
      iteratedEllipticRadonTuple_of_eq k 2 2 hw3.symm x]
    congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp [dualRelIntMat, iteratedEllipticRadonMat]
  · rw [show ((fun i : Fin 5 ↦ i) ⟨3, by omega⟩).castSucc = 3 from rfl,
      iteratedEllipticRadonTuple_of_eq k 3 2 hw3.symm x]
    congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp [dualRelIntMat, iteratedEllipticRadonMat]
  · rw [show ((fun i : Fin 5 ↦ i) ⟨4, by omega⟩).castSucc = 4 from rfl,
      iteratedEllipticRadonTuple_of_eq k 4 1 hw2.symm x]
    congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp [dualRelIntMat, iteratedEllipticRadonMat]

private lemma iteratedEllipticRadonTuple_matrix_of_lt (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 6) (hj : j.1 < 5) (x : ParabolicQuotient (ellipticRadonGLTuple k)) :
    (iteratedEllipticQuotientBasis k).repr (rightAct (iteratedEllipticRadonTuple k j) x) =
      Matrix.vecMul ((iteratedEllipticQuotientBasis k).repr x) (iteratedEllipticRadonMat k j) :=
  iteratedEllipticRadonTuple_matrix_lt_five k ⟨j.1, hj⟩ x

/-- Matrix representation of `iteratedEllipticRadonTuple k j` in
`iteratedEllipticQuotientBasis k`. -/
theorem iteratedEllipticRadonTuple_matrix (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 6) (x : ParabolicQuotient (ellipticRadonGLTuple k)) :
    (iteratedEllipticQuotientBasis k).repr (rightAct (iteratedEllipticRadonTuple k j) x) =
      Matrix.vecMul ((iteratedEllipticQuotientBasis k).repr x) (iteratedEllipticRadonMat k j) := by
  fin_cases j
  · exact iteratedEllipticRadonTuple_matrix_lt_five k 0 x
  · exact iteratedEllipticRadonTuple_matrix_lt_five k 1 x
  · exact iteratedEllipticRadonTuple_matrix_lt_five k 2 x
  · exact iteratedEllipticRadonTuple_matrix_lt_five k 3 x
  · exact iteratedEllipticRadonTuple_matrix_lt_five k 4 x
  · change (iteratedEllipticQuotientBasis k).repr (rightAct (iteratedEllipticRadonTuple k 5) x) =
      Matrix.vecMul ((iteratedEllipticQuotientBasis k).repr x) (iteratedEllipticRadonMat k 5)
    have hprod : monodromyProd (iteratedEllipticRadonTuple k) = 1 := by
      refine monodromyProd_radonMonodromyTuple (ellipticRadonGLTuple k) ellipticDualBraidTuple
        (hurwitzRightAction_ellipticRadonGLTuple_dualBraids k) ?_
      simp [ellipticDualBraidTuple, mul_assoc]
    have hx5 :
        rightAct (iteratedEllipticRadonTuple k 5)
            (rightAct (iteratedEllipticRadonTuple k 0 * iteratedEllipticRadonTuple k 1 *
              iteratedEllipticRadonTuple k 2 * iteratedEllipticRadonTuple k 3 *
              iteratedEllipticRadonTuple k 4) x) = x := by
      rw [← rightAct_mul, show
        iteratedEllipticRadonTuple k 0 * iteratedEllipticRadonTuple k 1 *
          iteratedEllipticRadonTuple k 2 * iteratedEllipticRadonTuple k 3 *
          iteratedEllipticRadonTuple k 4 * iteratedEllipticRadonTuple k 5 =
        monodromyProd (iteratedEllipticRadonTuple k) by simp [mul_assoc], hprod, rightAct_one]
    have h01234 :
        rightAct (iteratedEllipticRadonTuple k 0 * iteratedEllipticRadonTuple k 1 *
          iteratedEllipticRadonTuple k 2 * iteratedEllipticRadonTuple k 3 *
          iteratedEllipticRadonTuple k 4) x = x := by
      apply (iteratedEllipticQuotientBasis k).repr.injective
      ext c
      rw [rightAct_mul, rightAct_mul, rightAct_mul, rightAct_mul,
        congrFun (iteratedEllipticRadonTuple_matrix_of_lt k 4 (by omega) _) c,
        iteratedEllipticRadonTuple_matrix_of_lt k 3 (by omega) _,
        iteratedEllipticRadonTuple_matrix_of_lt k 2 (by omega) _,
        iteratedEllipticRadonTuple_matrix_of_lt k 1 (by omega) _,
        iteratedEllipticRadonTuple_matrix_of_lt k 0 (by omega) _]
      fin_cases c <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, iteratedEllipticRadonMat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> ring
    rw [h01234] at hx5
    rw [hx5]
    ext c
    fin_cases c <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, iteratedEllipticRadonMat]

/-- Generator `f_0 - f_1` of the $1$-dimensional trivial invariant subspace of the iterated
Radon transform. -/
noncomputable def iteratedEllipticTrivVec (k : Type*) [Field k] [NeZero (2 : k)] :
    ParabolicQuotient (ellipticRadonGLTuple k) :=
  iteratedEllipticQuotientBasis k 0 - iteratedEllipticQuotientBasis k 1

/-- The $1$-dimensional trivial invariant subspace `Span(f_0 - f_1)` of
`ParabolicQuotient (ellipticRadonGLTuple k)`. -/
noncomputable def iteratedEllipticTrivSummand (k : Type*) [Field k] [NeZero (2 : k)] :
    Submodule k (ParabolicQuotient (ellipticRadonGLTuple k)) :=
  Submodule.span k {iteratedEllipticTrivVec k}

/-- Generator `f_1` of the $1$-dimensional invariant subspace carrying the monodromy tuple
`(-1, -1, -1, -1, 1, 1)`. -/
noncomputable def iteratedEllipticSignVec (k : Type*) [Field k] [NeZero (2 : k)] :
    ParabolicQuotient (ellipticRadonGLTuple k) :=
  iteratedEllipticQuotientBasis k 1

/-- The $1$-dimensional invariant subspace `Span(f_1)` of
`ParabolicQuotient (ellipticRadonGLTuple k)` with monodromy `(-1, -1, -1, -1, 1, 1)`. -/
noncomputable def iteratedEllipticSignSummand (k : Type*) [Field k] [NeZero (2 : k)] :
    Submodule k (ParabolicQuotient (ellipticRadonGLTuple k)) :=
  Submodule.span k {iteratedEllipticSignVec k}

/-- Every generator of `iteratedEllipticRadonTuple k` acts trivially (`+1`) on
`iteratedEllipticTrivVec k`. -/
theorem rightAct_iteratedEllipticTrivVec (k : Type*) [Field k] [NeZero (2 : k)] (j : Fin 6) :
    rightAct (iteratedEllipticRadonTuple k j) (iteratedEllipticTrivVec k) =
      iteratedEllipticTrivVec k := by
  apply (iteratedEllipticQuotientBasis k).repr.injective
  ext c
  rw [congrFun (iteratedEllipticRadonTuple_matrix k j (iteratedEllipticTrivVec k)) c]
  fin_cases j <;> fin_cases c <;>
    simp [-iteratedEllipticQuotientBasis_apply, iteratedEllipticTrivVec, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, iteratedEllipticRadonMat] <;>
    norm_num

/-- Every generator of `iteratedEllipticRadonTuple k` acts on `iteratedEllipticSignVec k` by
the quadratic tuple `(-1, -1, -1, -1, 1, 1)`. -/
theorem rightAct_iteratedEllipticSignVec (k : Type*) [Field k] [NeZero (2 : k)] (j : Fin 6) :
    rightAct (iteratedEllipticRadonTuple k j) (iteratedEllipticSignVec k) =
      (![(-1 : k), -1, -1, -1, 1, 1] j) • iteratedEllipticSignVec k := by
  apply (iteratedEllipticQuotientBasis k).repr.injective
  ext c
  rw [congrFun (iteratedEllipticRadonTuple_matrix k j (iteratedEllipticSignVec k)) c]
  fin_cases j <;> fin_cases c <;>
    simp [-iteratedEllipticQuotientBasis_apply, iteratedEllipticSignVec, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, iteratedEllipticRadonMat]

/-- `iteratedEllipticTrivSummand k` is invariant under `iteratedEllipticRadonTuple k`. -/
theorem rightAct_mem_iteratedEllipticTrivSummand (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 6) {x : ParabolicQuotient (ellipticRadonGLTuple k)}
    (hx : x ∈ iteratedEllipticTrivSummand k) :
    rightAct (iteratedEllipticRadonTuple k j) x ∈ iteratedEllipticTrivSummand k := by
  rw [iteratedEllipticTrivSummand, Submodule.mem_span_singleton] at hx ⊢
  rcases hx with ⟨c, rfl⟩
  exact ⟨c, by rw [rightAct_smul, rightAct_iteratedEllipticTrivVec]⟩

/-- `iteratedEllipticSignSummand k` is invariant under `iteratedEllipticRadonTuple k`. -/
theorem rightAct_mem_iteratedEllipticSignSummand (k : Type*) [Field k] [NeZero (2 : k)]
    (j : Fin 6) {x : ParabolicQuotient (ellipticRadonGLTuple k)}
    (hx : x ∈ iteratedEllipticSignSummand k) :
    rightAct (iteratedEllipticRadonTuple k j) x ∈ iteratedEllipticSignSummand k := by
  rw [iteratedEllipticSignSummand, Submodule.mem_span_singleton] at hx ⊢
  rcases hx with ⟨c, rfl⟩
  exact ⟨c * ![(-1 : k), -1, -1, -1, 1, 1] j, by
    rw [rightAct_smul, rightAct_iteratedEllipticSignVec, smul_smul]⟩

/-- `iteratedEllipticTrivSummand k` has dimension `1`. -/
theorem finrank_iteratedEllipticTrivSummand (k : Type*) [Field k] [NeZero (2 : k)] :
    Module.finrank k (iteratedEllipticTrivSummand k) = 1 := by
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congrArg (fun x ↦ (iteratedEllipticQuotientBasis k).repr x 0) h
  simp only [iteratedEllipticTrivVec, map_sub, Module.Basis.repr_self, Finsupp.coe_sub,
    Pi.sub_apply, Finsupp.single_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  norm_num at h0

/-- `iteratedEllipticSignSummand k` has dimension `1`. -/
theorem finrank_iteratedEllipticSignSummand (k : Type*) [Field k] [NeZero (2 : k)] :
    Module.finrank k (iteratedEllipticSignSummand k) = 1 := by
  refine finrank_span_singleton fun h ↦ ?_
  have h1 := congrArg (fun x ↦ (iteratedEllipticQuotientBasis k).repr x 1) h
  simp only [iteratedEllipticSignVec, Module.Basis.repr_self, Finsupp.single_eq_same,
    map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- The trivial summand `iteratedEllipticTrivSummand k` and quadratic summand
`iteratedEllipticSignSummand k` intersect trivially (`⊥`). -/
theorem iteratedElliptic_summands_inf_eq_bot (k : Type*) [Field k] [NeZero (2 : k)] :
    iteratedEllipticTrivSummand k ⊓ iteratedEllipticSignSummand k = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨htriv, hsign⟩
  rw [iteratedEllipticTrivSummand, Submodule.mem_span_singleton] at htriv
  rw [iteratedEllipticSignSummand, Submodule.mem_span_singleton] at hsign
  rcases htriv with ⟨a, rfl⟩
  rcases hsign with ⟨b, hb⟩
  have h0 := congrArg (fun z ↦ (iteratedEllipticQuotientBasis k).repr z 0) hb
  simp only [iteratedEllipticTrivVec, iteratedEllipticSignVec, map_smul, map_sub,
    Module.Basis.repr_self, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
    Finsupp.single_apply, smul_eq_mul] at h0
  norm_num at h0
  rw [← h0, zero_smul]

/-- The trivial summand `iteratedEllipticTrivSummand k` and quadratic summand
`iteratedEllipticSignSummand k` span the entire $2$-dimensional iterated Radon stalk (`⊤`). -/
theorem iteratedElliptic_summands_sup_eq_top (k : Type*) [Field k] [NeZero (2 : k)] :
    iteratedEllipticTrivSummand k ⊔ iteratedEllipticSignSummand k = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  let b := iteratedEllipticQuotientBasis k
  have hx : x = b.repr x 0 • iteratedEllipticTrivVec k +
      (b.repr x 0 + b.repr x 1) • iteratedEllipticSignVec k := by
    apply b.repr.injective
    dsimp only [b]
    ext c
    fin_cases c <;>
      simp [-iteratedEllipticQuotientBasis_apply, iteratedEllipticTrivVec,
        iteratedEllipticSignVec]
  rw [hx]
  exact Submodule.add_mem_sup
    (Submodule.mem_span_singleton.mpr ⟨b.repr x 0, rfl⟩)
    (Submodule.mem_span_singleton.mpr ⟨b.repr x 0 + b.repr x 1, rfl⟩)

/-- **Remark 5.2(2)**: the iterated Radon monodromy tuple
`iteratedEllipticRadonTuple k` is not simple (`¬ IsSimpleTuple`), as `iteratedEllipticTrivSummand k`
is a proper $1$-dimensional invariant subspace of the $2$-dimensional stalk. -/
theorem not_isSimpleTuple_iteratedEllipticRadon (k : Type*) [Field k] [NeZero (2 : k)] :
    ¬ IsSimpleTuple (iteratedEllipticRadonTuple k) := by
  rintro ⟨_, hsimple⟩
  rcases hsimple (iteratedEllipticTrivSummand k)
    (fun j _ hx ↦ rightAct_mem_iteratedEllipticTrivSummand k j hx) with hbot | htop
  · have hdim := congrArg (fun S : Submodule k _ ↦ Module.finrank k S) hbot
    rw [finrank_iteratedEllipticTrivSummand, finrank_bot] at hdim
    omega
  · have hdim := congrArg (fun S : Submodule k _ ↦ Module.finrank k S) htop
    rw [finrank_iteratedEllipticTrivSummand, finrank_top,
      finrank_parabolicQuotient_ellipticRadonGLTuple k] at hdim
    omega

end Remark52

end Papers.arxiv_2308_02379

