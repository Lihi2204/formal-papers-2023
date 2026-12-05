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

public import PaperLib.GroupTheory.Braid.ParabolicCocycle.Defs
public import PaperLib.GroupTheory.Braid.ParabolicCocycle.CocycleAction
public import PaperLib.GroupTheory.Braid.ParabolicCocycle.GroupCohomology
public import PaperLib.GroupTheory.Braid.ParabolicCocycle.OggShafarevich

/-!
# Monodromy of the Radon Transform via Braid Cocycles

This module formalizes Sections 2, 3, and 4 of Meirav Amram, Michael Dettweiler, and Stefan Reiter,
*Monodromy of the Radon transform* (`arXiv:2308.02379v1`), on the canonical Dettweiler--Wewers
parabolic cocycle carriers in `TauCeti.BraidGroup`:

1. **Braid words and sequential cocycle operators (Proposition 3.1)**:
   defines elementary braid letters `BraidLetter r` (`\beta_i^{\pm 1}`), word evaluation
   `evalBraidWord`, the sequential ambient linear word operator `ambientBraidWordMap`, and the
   sequential block-matrix product `blockBraidWordMatrix`, proving that `ambientBraidEquiv` on a
   word agrees with `ambientBraidWordMap` (`ambientBraidEquiv_evalBraidWord`), matches block
   row-vector multiplication (`vecMul_blockBraidWordMatrix`, `blockVecMul_blockBraidWordMatrix`),
   and induces `parabolicBraidWordEquiv : ParabolicQuotient g ≃ₗ[k] ParabolicQuotient g^\omega`.
2. **Stalk rank formula and vanishing criterion (Proposition 4.1, and
   Remark 4.3)**: establishes
   `Module.finrank k (ParabolicQuotient g) =`
   `Module.finrank k V * (r - 2) - ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i))`
   for irreducible non-constant monodromy tuples (`finrank_radonStalk_of_isSimpleTuple`) and
   deduces subsingleton vanishing when the bound equals zero
   (`subsingleton_parabolicQuotient_of_finrank_eq`).
3. **Parabolic cohomology evaluation and Radon monodromy theorem (Lemmas 4.4–4.5,
   and Theorem 4.6)**: identifies `H^1_{\mathrm{par}}(\Pi_r, V)` with
   `ParabolicQuotient g` (`radonEvalIso`), forms the variation operator `variationBraidConjEquiv`,
   constructs the Radon transform monodromy tuple `radonMonodromyTuple` and pencil representation
   `radonPencilRepresentation` on `PuncturedSphereGroup s` when the `\infty`-section monodromy is
   trivial (`h = 1`), proves uniqueness on peripheral generators
   (`radonPencilRepresentation_unique`), and proves the algorithmic word-action formula
   `radonMonodromyTuple_apply_mk_of_word`.
4. **Concrete rational witness**: instantiates the Radon monodromy tuple on `ratThreeTuple`
   with `\omega = ![sigma 1]`.

## Main declarations

* `Papers.arxiv_2308_02379.BraidLetter`, `Papers.arxiv_2308_02379.evalBraidLetter`,
  `Papers.arxiv_2308_02379.evalBraidWord`: braid word alphabet and evaluation in
  `TauCeti.BraidGroup r`.
* `Papers.arxiv_2308_02379.ambientBraidLetterMap`,
  `Papers.arxiv_2308_02379.ambientBraidWordMap`,
  `Papers.arxiv_2308_02379.ambientBraidEquiv_evalBraidWord`,
  `Papers.arxiv_2308_02379.blockBraidWordMatrix`,
  `Papers.arxiv_2308_02379.blockVecMul_blockBraidWordMatrix`,
  `Papers.arxiv_2308_02379.parabolicBraidWordEquiv`: Proposition 3.1.
* `Papers.arxiv_2308_02379.finrank_radonStalk_of_isSimpleTuple`,
  `Papers.arxiv_2308_02379.subsingleton_parabolicQuotient_of_finrank_eq`: Proposition 4.1 and
  Remark 4.3.
* `Papers.arxiv_2308_02379.radonEvalIso`, `Papers.arxiv_2308_02379.variationBraidConjEquiv`,
  `Papers.arxiv_2308_02379.radonMonodromyTuple`,
  `Papers.arxiv_2308_02379.monodromyProd_radonMonodromyTuple`,
  `Papers.arxiv_2308_02379.radonPencilRepresentation`,
  `Papers.arxiv_2308_02379.radonPencilRepresentation_unique`,
  `Papers.arxiv_2308_02379.radonMonodromyTuple_apply_mk_of_word`: Lemmas 4.4–4.5 and Theorem 4.6.

## Source correspondence

- `main.tex` (`arXiv:2308.02379v1`):
  - Section 3, `\label{rembraids}` (Proposition 3.1): `BraidLetter`, `evalBraidWord`,
    `ambientBraidWordMap`, `ambientBraidEquiv_evalBraidWord`, `blockBraidWordMatrix`,
    `blockVecMul_blockBraidWordMatrix`, `parabolicBraidWordEquiv`.
  - Section 4, `\label{prp}` (Proposition 4.1) & Remark 4.3:
    `finrank_radonStalk_of_isSimpleTuple`, `subsingleton_parabolicQuotient_of_finrank_eq`.
  - Section 4, Lemma 4.4 & `\label{lemH1}` (Lemma 4.5): `radonEvalIso`,
    `radonPencilRepresentation_unique`.
  - Section 4, `\label{etalem}` (Theorem 4.6): `variationBraidConjEquiv`,
    `radonMonodromyTuple`, `radonMonodromyTuple_eq_variation_one`,
    `monodromyProd_radonMonodromyTuple`, `radonPencilRepresentation`,
    `radonMonodromyTuple_apply_mk_of_word`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02379

open PaperLib.GroupTheory.Braid.HurwitzAction
open TauCeti (BraidGroup)
open TauCeti.BraidGroup

/-! ### 1. Braid Words and Sequential Cocycle Operators (Proposition 3.1) -/

section BraidWords

/-- Elementary letter in the standard Artin generators `\beta_i^{\pm 1}` (`0 \le i < r - 1`) of
the `r`-strand braid group `BraidGroup r`. -/
inductive BraidLetter (r : ℕ) : Type
  | pos (i : Fin (r - 1))
  | neg (i : Fin (r - 1))
  deriving DecidableEq

/-- Evaluate a single `BraidLetter r` in `BraidGroup r`, sending `pos i ↦ sigma i` and
`neg i ↦ (sigma i)⁻¹`. -/
def evalBraidLetter {r : ℕ} : BraidLetter r → BraidGroup r
  | .pos i => sigma i
  | .neg i => (sigma i)⁻¹

/-- Definitional characterization of `evalBraidLetter`. -/
theorem evalBraidLetter_def {r : ℕ} (l : BraidLetter r) :
    evalBraidLetter l = match l with | .pos i => sigma i | .neg i => (sigma i)⁻¹ := by
  cases l <;> rfl

/-- Evaluating `BraidLetter.pos i` yields `sigma i`. -/
@[simp]
theorem evalBraidLetter_pos {r : ℕ} (i : Fin (r - 1)) :
    evalBraidLetter (BraidLetter.pos i) = sigma i := rfl

/-- Evaluating `BraidLetter.neg i` yields `(sigma i)⁻¹`. -/
@[simp]
theorem evalBraidLetter_neg {r : ℕ} (i : Fin (r - 1)) :
    evalBraidLetter (BraidLetter.neg i) = (sigma i)⁻¹ := rfl

/-- Evaluate a word `w : List (BraidLetter r)` as a product in `BraidGroup r`. -/
def evalBraidWord {r : ℕ} : List (BraidLetter r) → BraidGroup r
  | [] => 1
  | l :: ls => evalBraidLetter l * evalBraidWord ls

/-- Definitional characterization of `evalBraidWord`. -/
theorem evalBraidWord_def {r : ℕ} (w : List (BraidLetter r)) :
    evalBraidWord w =
      match w with | [] => 1 | l :: ls => evalBraidLetter l * evalBraidWord ls := by
  cases w <;> rfl

/-- The empty braid word evaluates to `1`. -/
@[simp]
theorem evalBraidWord_nil {r : ℕ} : evalBraidWord ([] : List (BraidLetter r)) = 1 := rfl

/-- Evaluating a cons word `l :: ls` multiplies `evalBraidLetter l` by `evalBraidWord ls`. -/
@[simp]
theorem evalBraidWord_cons {r : ℕ} (l : BraidLetter r) (ls : List (BraidLetter r)) :
    evalBraidWord (l :: ls) = evalBraidLetter l * evalBraidWord ls := rfl

/-- Evaluating a concatenated braid word `w₁ ++ w₂` multiplies `evalBraidWord w₁` and
`evalBraidWord w₂`. -/
@[simp]
theorem evalBraidWord_append {r : ℕ} (w₁ w₂ : List (BraidLetter r)) :
    evalBraidWord (w₁ ++ w₂) = evalBraidWord w₁ * evalBraidWord w₂ := by
  induction w₁ with
  | nil => simp
  | cons l ls ih => simp [ih, mul_assoc]

section LinearWordOperators

variable {r : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Elementary ambient linear operator `M(g, \beta_i^{\pm 1})` on `Fin r → V` attached to a
single `BraidLetter r`. -/
def ambientBraidLetterMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    BraidLetter r → (Fin r → V) →ₗ[k] (Fin r → V)
  | .pos i => ambientBraidGenMap g i
  | .neg i => ambientBraidGenInvMap g i

/-- Definitional characterization of `ambientBraidLetterMap`. -/
theorem ambientBraidLetterMap_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (l : BraidLetter r) :
    ambientBraidLetterMap g l =
      match l with | .pos i => ambientBraidGenMap g i | .neg i => ambientBraidGenInvMap g i := by
  cases l <;> rfl

/-- Evaluating `ambientBraidLetterMap g` on `BraidLetter.pos i` gives `ambientBraidGenMap g i`. -/
@[simp]
theorem ambientBraidLetterMap_pos (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1)) :
    ambientBraidLetterMap g (BraidLetter.pos i) = ambientBraidGenMap g i := rfl

/-- Evaluating `ambientBraidLetterMap g` on `BraidLetter.neg i` gives
`ambientBraidGenInvMap g i`. -/
@[simp]
theorem ambientBraidLetterMap_neg (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1)) :
    ambientBraidLetterMap g (BraidLetter.neg i) = ambientBraidGenInvMap g i := rfl

/-- `ambientBraidEquiv g (evalBraidLetter l)` agrees as a linear map with
`ambientBraidLetterMap g l`. -/
theorem ambientBraidEquiv_evalBraidLetter (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (l : BraidLetter r) :
    (ambientBraidEquiv g (evalBraidLetter l)).toLinearMap = ambientBraidLetterMap g l := by
  cases l with
  | pos i =>
    ext v q
    simp
  | neg i =>
    ext v q
    simp

/-- Sequential ambient linear operator
`M(g, \omega) = M(g, \beta_{i_1}^{\epsilon_1}) \cdots M(g^{\dots}, \beta_{i_k}^{\epsilon_k})`
acting on `Fin r → V` along a braid word `w`. -/
def ambientBraidWordMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    List (BraidLetter r) → (Fin r → V) →ₗ[k] (Fin r → V)
  | [] => LinearMap.id
  | l :: ls =>
    (ambientBraidWordMap (hurwitzRightAction g (evalBraidLetter l)) ls).comp
      (ambientBraidLetterMap g l)

/-- Definitional characterization of `ambientBraidWordMap`. -/
theorem ambientBraidWordMap_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : List (BraidLetter r)) :
    ambientBraidWordMap g w =
      match w with
      | [] => LinearMap.id
      | l :: ls =>
        (ambientBraidWordMap (hurwitzRightAction g (evalBraidLetter l)) ls).comp
          (ambientBraidLetterMap g l) := by
  cases w <;> rfl

/-- `ambientBraidWordMap g` on the empty word is `LinearMap.id`. -/
@[simp]
theorem ambientBraidWordMap_nil (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    ambientBraidWordMap g [] = LinearMap.id := rfl

/-- `ambientBraidWordMap g` on `l :: ls` composes `ambientBraidLetterMap g l` followed by
`ambientBraidWordMap (hurwitzRightAction g (evalBraidLetter l)) ls`. -/
@[simp]
theorem ambientBraidWordMap_cons (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (l : BraidLetter r)
    (ls : List (BraidLetter r)) :
    ambientBraidWordMap g (l :: ls) =
      (ambientBraidWordMap (hurwitzRightAction g (evalBraidLetter l)) ls).comp
        (ambientBraidLetterMap g l) := rfl

/-- **Proposition 3.1(1)**: for any braid word `w`, the ambient cocycle equivalence
`ambientBraidEquiv g (evalBraidWord w)` has underlying linear map `ambientBraidWordMap g w`. -/
theorem ambientBraidEquiv_evalBraidWord (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : List (BraidLetter r)) :
    (ambientBraidEquiv g (evalBraidWord w)).toLinearMap = ambientBraidWordMap g w := by
  induction w generalizing g with
  | nil =>
    ext v q
    simp
  | cons l ls ih =>
    apply LinearMap.ext
    intro v
    simp only [evalBraidWord_cons, ambientBraidEquiv_mul, LinearEquiv.coe_coe,
      LinearEquiv.trans_apply, ambientBraidWordMap_cons, LinearMap.comp_apply]
    have h1 : ambientBraidEquiv g (evalBraidLetter l) v = ambientBraidLetterMap g l v :=
      DFunLike.congr_fun (ambientBraidEquiv_evalBraidLetter g l) v
    have h2 :
        ambientBraidEquiv (hurwitzRightAction g (evalBraidLetter l)) (evalBraidWord ls)
          (ambientBraidLetterMap g l v) =
          ambientBraidWordMap (hurwitzRightAction g (evalBraidLetter l)) ls
            (ambientBraidLetterMap g l v) :=
      DFunLike.congr_fun (ih (hurwitzRightAction g (evalBraidLetter l))) _
    rw [h1, h2]

/-- Pointwise evaluation of `ambientBraidEquiv g (evalBraidWord w)` via
`ambientBraidWordMap g w`. -/
theorem ambientBraidEquiv_evalBraidWord_apply (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (w : List (BraidLetter r)) (v : Fin r → V) :
    ambientBraidEquiv g (evalBraidWord w) v = ambientBraidWordMap g w v :=
  DFunLike.congr_fun (ambientBraidEquiv_evalBraidWord g w) v

/-- `ambientBraidWordMap g w` preserves membership in `parabolicHSubmodule` when `evalBraidWord w`
stabilizes `g` under `hurwitzRightAction`. -/
theorem ambientBraidWordMap_mem_parabolicHSubmodule {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (w : List (BraidLetter r)) (hw : hurwitzRightAction g (evalBraidWord w) = g)
    {v : Fin r → V} (hv : v ∈ parabolicHSubmodule g) :
    ambientBraidWordMap g w v ∈ parabolicHSubmodule g := by
  have hmem := (ambientBraidEquiv_mem_parabolicHSubmodule_iff g (evalBraidWord w) v).mpr hv
  rwa [hw, ambientBraidEquiv_evalBraidWord_apply] at hmem

/-- **Proposition 3.1(2)**: the braid word cocycle isomorphism
`\bar{\Phi}(g, \omega) : ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (hurwitzRightAction g \omega)`
for `\omega = evalBraidWord w`, induced by `ambientBraidWordMap g w` on `H_g / E_g`. -/
def parabolicBraidWordEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : List (BraidLetter r)) :
    ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (hurwitzRightAction g (evalBraidWord w)) :=
  parabolicBraidEquiv g (evalBraidWord w)

/-- Definitional characterization of `parabolicBraidWordEquiv`. -/
theorem parabolicBraidWordEquiv_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : List (BraidLetter r)) :
    parabolicBraidWordEquiv g w = parabolicBraidEquiv g (evalBraidWord w) := rfl

/-- Applying `parabolicBraidWordEquiv g w` to `[v] \in H_g / E_g` evaluates
`ambientBraidWordMap g w` on `v.1`. -/
@[simp]
theorem parabolicBraidWordEquiv_mk (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (w : List (BraidLetter r))
    (v : parabolicHSubmodule g) :
    parabolicBraidWordEquiv g w (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        ⟨ambientBraidWordMap g w v.1, by
          rw [← ambientBraidEquiv_evalBraidWord_apply]
          have hmem :=
            (ambientBraidEquiv_mem_parabolicHSubmodule_iff g (evalBraidWord w) v.1).mpr v.2
          exact hmem⟩ := by
  rw [parabolicBraidWordEquiv_def, parabolicBraidEquiv_mk, Submodule.Quotient.eq]
  have hval :
      (parabolicHSubmoduleBraidEquiv g (evalBraidWord w) v).1 = ambientBraidWordMap g w v.1 :=
    ambientBraidEquiv_evalBraidWord_apply g w v.1
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hval, sub_self]
  exact zero_mem _

end LinearWordOperators

section BlockMatrixWordOperators

variable {r : ℕ} {m k : Type*} [Fintype m] [DecidableEq m] [Ring k]

/-- Flattened `(r \cdot |m|) \times (r \cdot |m|)` block matrix for a single `BraidLetter r`. -/
def blockBraidLetterMatrix (g : Fin r → Matrix.GeneralLinearGroup m k) :
    BraidLetter r → Matrix (Fin r × m) (Fin r × m) k
  | .pos i => flattenBlockMatrix (blockBraidGenMatrix g i)
  | .neg i => flattenBlockMatrix (blockBraidGenInvMatrix g i)

/-- Definitional characterization of `blockBraidLetterMatrix`. -/
theorem blockBraidLetterMatrix_def (g : Fin r → Matrix.GeneralLinearGroup m k)
    (l : BraidLetter r) :
    blockBraidLetterMatrix g l =
      match l with
      | .pos i => flattenBlockMatrix (blockBraidGenMatrix g i)
      | .neg i => flattenBlockMatrix (blockBraidGenInvMatrix g i) := by
  cases l <;> rfl

/-- Evaluating `blockBraidLetterMatrix g` on `BraidLetter.pos i` flattens
`blockBraidGenMatrix g i`. -/
@[simp]
theorem blockBraidLetterMatrix_pos (g : Fin r → Matrix.GeneralLinearGroup m k)
    (i : Fin (r - 1)) :
    blockBraidLetterMatrix g (BraidLetter.pos i) =
      flattenBlockMatrix (blockBraidGenMatrix g i) := rfl

/-- Evaluating `blockBraidLetterMatrix g` on `BraidLetter.neg i` flattens
`blockBraidGenInvMatrix g i`. -/
@[simp]
theorem blockBraidLetterMatrix_neg (g : Fin r → Matrix.GeneralLinearGroup m k)
    (i : Fin (r - 1)) :
    blockBraidLetterMatrix g (BraidLetter.neg i) =
      flattenBlockMatrix (blockBraidGenInvMatrix g i) := rfl

/-- Sequential block-matrix product along a braid word `w : List (BraidLetter r)` in
`Matrix (Fin r × m) (Fin r × m) k`. -/
def blockBraidWordMatrix (g : Fin r → Matrix.GeneralLinearGroup m k) :
    List (BraidLetter r) → Matrix (Fin r × m) (Fin r × m) k
  | [] => 1
  | l :: ls =>
    blockBraidLetterMatrix g l *
      blockBraidWordMatrix (hurwitzRightAction g (evalBraidLetter l)) ls

/-- Definitional characterization of `blockBraidWordMatrix`. -/
theorem blockBraidWordMatrix_def (g : Fin r → Matrix.GeneralLinearGroup m k)
    (w : List (BraidLetter r)) :
    blockBraidWordMatrix g w =
      match w with
      | [] => 1
      | l :: ls =>
        blockBraidLetterMatrix g l *
          blockBraidWordMatrix (hurwitzRightAction g (evalBraidLetter l)) ls := by
  cases w <;> rfl

/-- `blockBraidWordMatrix g` on the empty word is the identity matrix `1`. -/
@[simp]
theorem blockBraidWordMatrix_nil (g : Fin r → Matrix.GeneralLinearGroup m k) :
    blockBraidWordMatrix g [] = 1 := rfl

/-- `blockBraidWordMatrix g` on `l :: ls` multiplies `blockBraidLetterMatrix g l` by
`blockBraidWordMatrix (hurwitzRightAction g (evalBraidLetter l)) ls`. -/
@[simp]
theorem blockBraidWordMatrix_cons (g : Fin r → Matrix.GeneralLinearGroup m k)
    (l : BraidLetter r) (ls : List (BraidLetter r)) :
    blockBraidWordMatrix g (l :: ls) =
      blockBraidLetterMatrix g l *
        blockBraidWordMatrix (hurwitzRightAction g (evalBraidLetter l)) ls := rfl

/-- Flattened row-vector multiplication by `blockBraidLetterMatrix g l` computes
`ambientBraidLetterMap (Matrix.GeneralLinearGroup.toRightGL ∘ g) l`. -/
theorem vecMul_blockBraidLetterMatrix (g : Fin r → Matrix.GeneralLinearGroup m k)
    (l : BraidLetter r) (v : Fin r → (m → k)) :
    Matrix.vecMul (Function.uncurry v) (blockBraidLetterMatrix g l) =
      Function.uncurry (ambientBraidLetterMap (Matrix.GeneralLinearGroup.toRightGL ∘ g) l v) := by
  cases l with
  | pos i =>
    rw [blockBraidLetterMatrix_pos, ambientBraidLetterMap_pos, vecMul_flattenBlockMatrix,
      ambientBraidGenMap_toRightGL]
  | neg i =>
    rw [blockBraidLetterMatrix_neg, ambientBraidLetterMap_neg, vecMul_flattenBlockMatrix,
      ambientBraidGenInvMap_toRightGL]

/-- Flattened row-vector multiplication by `blockBraidWordMatrix g w` computes
`ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ g) w`. -/
theorem vecMul_blockBraidWordMatrix (g : Fin r → Matrix.GeneralLinearGroup m k)
    (w : List (BraidLetter r)) (v : Fin r → (m → k)) :
    Matrix.vecMul (Function.uncurry v) (blockBraidWordMatrix g w) =
      Function.uncurry (ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ g) w v) := by
  induction w generalizing g v with
  | nil => simp
  | cons l ls ih =>
    rw [blockBraidWordMatrix_cons, ← Matrix.vecMul_vecMul, vecMul_blockBraidLetterMatrix, ih,
      comp_hurwitzRightAction, ambientBraidWordMap_cons, LinearMap.comp_apply]

/-- Curried block row-vector multiplication by `blockBraidWordMatrix g w` coincides with
`ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ g) w v`. -/
theorem blockVecMul_blockBraidWordMatrix (g : Fin r → Matrix.GeneralLinearGroup m k)
    (w : List (BraidLetter r)) (v : Fin r → (m → k)) :
    Function.curry (Matrix.vecMul (Function.uncurry v) (blockBraidWordMatrix g w)) =
      ambientBraidWordMap (Matrix.GeneralLinearGroup.toRightGL ∘ g) w v := by
  rw [vecMul_blockBraidWordMatrix, Function.curry_uncurry]

end BlockMatrixWordOperators

end BraidWords

/-! ### 2. Stalk Rank Formula and Vanishing Criterion (Proposition 4.1 & Remark 4.3) -/

section StalkRank

/-- **Proposition 4.1 (stalk rank formula)**: for an irreducible non-constant monodromy tuple
`g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ` with `monodromyProd g = 1`, the Radon transform stalk
`ParabolicQuotient g` has `k`-dimension
`Module.finrank k V * (r - 2) - ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i))`. -/
theorem finrank_radonStalk_of_isSimpleTuple {r : ℕ} {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hg : monodromyProd g = 1) (hne : ∃ i : Fin r, g i ≠ 1) :
    Module.finrank k (ParabolicQuotient g) =
      Module.finrank k V * (r - 2) - ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i)) :=
  finrank_parabolicQuotient_eq_of_isSimpleTuple_nat hs hg hne

/-- **Remark 4.3 (vanishing criterion)**: when the stalk dimension bound vanishes,
`Module.finrank k V * (r - 2) = ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i))`, the
parabolic stalk `ParabolicQuotient g` is subsingleton (zero-dimensional). -/
theorem subsingleton_parabolicQuotient_of_finrank_eq {r : ℕ} {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ}
    (hs : IsSimpleTuple g) (hg : monodromyProd g = 1) (hne : ∃ i : Fin r, g i ≠ 1)
    (hzero :
      Module.finrank k V * (r - 2) = ∑ i : Fin r, Module.finrank k (fixedSubmodule (g i))) :
    Subsingleton (ParabolicQuotient g) := by
  rw [← Module.finrank_zero_iff (R := k), finrank_radonStalk_of_isSimpleTuple hs hg hne, hzero,
    Nat.sub_self]

end StalkRank

/-! ### 3. Parabolic Evaluation and Radon Monodromy Theorem (Lemmas 4.4–4.5 & Theorem 4.6) -/

section RadonMonodromy

variable {r s : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- **Lemma 4.5 (parabolic evaluation isomorphism)**: identifies the first parabolic cohomology
`H^1_{\mathrm{par}}(\Pi_r, V)` of the `r`-punctured sphere fundamental group with the cocycle
quotient `ParabolicQuotient g = H_g / E_g` via evaluation on the peripheral generators
`\gamma_0, \ldots, \gamma_{r-1}`. -/
def radonEvalIso {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1) :
    RightParabolicH1 (PuncturedSphereGroup.lift g hg)
        (Set.range (PuncturedSphereGroup.gen (r := r))) ≃ₗ[k]
      ParabolicQuotient g :=
  rightParabolicH1EquivParabolicQuotient hg

/-- Definitional characterization of `radonEvalIso`. -/
theorem radonEvalIso_def {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1) :
    radonEvalIso hg = rightParabolicH1EquivParabolicQuotient hg := rfl

/-- Evaluating `radonEvalIso hg` on a parabolic cohomology class `[δ]` yields the class of
`fun i ↦ δ (gen i)` in `ParabolicQuotient g`. -/
@[simp]
theorem radonEvalIso_mk {g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ} (hg : monodromyProd g = 1)
    (δ : RightParabolicCocycles₁ (PuncturedSphereGroup.lift g hg)
      (Set.range (PuncturedSphereGroup.gen (r := r)))) :
    radonEvalIso hg (Submodule.Quotient.mk δ) =
      Submodule.Quotient.mk (rightParabolicCocycles₁EquivParabolicHSubmodule hg δ) := rfl

/-- General Dettweiler--Wewers variation monodromy operator
`\bar{\Phi}(g, \omega) \cdot \bar{\Psi}(g^\omega, h)` mapping `ParabolicQuotient g` linearly
and isomorphically onto `ParabolicQuotient (conjTuple h (hurwitzRightAction g \omega))`. -/
def variationBraidConjEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : BraidGroup r)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (conjTuple h (hurwitzRightAction g ω)) :=
  (parabolicBraidEquiv g ω).trans (parabolicPsiEquiv (hurwitzRightAction g ω) h)

/-- Definitional characterization of `variationBraidConjEquiv`. -/
theorem variationBraidConjEquiv_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : BraidGroup r)
    (h : (V ≃ₗ[k] V)ᵐᵒᵖ) :
    variationBraidConjEquiv g ω h =
      (parabolicBraidEquiv g ω).trans (parabolicPsiEquiv (hurwitzRightAction g ω) h) := rfl

/-- When the `\infty`-section monodromy is trivial (`h = 1`), `variationBraidConjEquiv g ω 1`
reduces to `parabolicBraidEquiv g ω` up to `conjTuple_one`. -/
theorem variationBraidConjEquiv_one_right (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : BraidGroup r) :
    (variationBraidConjEquiv g ω 1).trans
        (parabolicQuotientCongr (conjTuple_one (hurwitzRightAction g ω))) =
      parabolicBraidEquiv g ω := by
  rw [variationBraidConjEquiv_def, LinearEquiv.trans_assoc, parabolicPsiEquiv_one,
    LinearEquiv.trans_refl]

/-- **Theorem 4.6 (Radon transform monodromy tuple)**: given a monodromy tuple
`g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ` and braid monodromy `ω : Fin s → BraidGroup r` satisfying the
van Kampen invariance `hurwitzRightAction g (ω j) = g`, the monodromy tuple
`\tilde{g} = (\tilde{g}_0, \ldots, \tilde{g}_{s-1})` of the Radon transform `\mathcal{R}(L)`
on `W_g = ParabolicQuotient g` sends `j` to the right-acting automorphism induced by
`\bar{\Phi}(g, \omega_j)`. -/
def radonMonodromyTuple (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : Fin s → BraidGroup r)
    (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) :
    Fin s → (ParabolicQuotient g ≃ₗ[k] ParabolicQuotient g)ᵐᵒᵖ :=
  fun j ↦ MulOpposite.op ((parabolicBraidEquiv g (ω j)).trans (parabolicQuotientCongr (hω j)))

/-- Definitional characterization of `radonMonodromyTuple`. -/
theorem radonMonodromyTuple_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : Fin s → BraidGroup r)
    (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (j : Fin s) :
    radonMonodromyTuple g ω hω j =
      MulOpposite.op ((parabolicBraidEquiv g (ω j)).trans (parabolicQuotientCongr (hω j))) := rfl

/-- Each entry of `radonMonodromyTuple g ω hω` agrees with the Dettweiler--Wewers variation
operator `variationBraidConjEquiv g (ω j) 1` at trivial `\infty`-section monodromy `h = 1`. -/
theorem radonMonodromyTuple_eq_variation_one (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (ω : Fin s → BraidGroup r) (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (j : Fin s) :
    (radonMonodromyTuple g ω hω j).unop =
      (variationBraidConjEquiv g (ω j) 1).trans
        (parabolicQuotientCongr ((conjTuple_one (hurwitzRightAction g (ω j))).trans (hω j))) := by
  rw [← parabolicQuotientCongr_trans (conjTuple_one (hurwitzRightAction g (ω j))) (hω j),
    ← LinearEquiv.trans_assoc, variationBraidConjEquiv_one_right]
  rfl

private lemma hurwitzRightAction_map_prod_eq (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (ω : Fin s → BraidGroup r) (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g)
    (js : List (Fin s)) :
    hurwitzRightAction g (js.map ω).prod = g := by
  induction js with
  | nil => simp
  | cons j js' ih =>
    rw [List.map_cons, List.prod_cons, ← hurwitzRightAction_mul, hω j, ih]

private lemma list_map_prod_radonMonodromy (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (ω : Fin s → BraidGroup r) (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g)
    (js : List (Fin s)) :
    (js.map (radonMonodromyTuple g ω hω)).prod =
      MulOpposite.op
        ((parabolicBraidEquiv g (js.map ω).prod).trans
          (parabolicQuotientCongr (hurwitzRightAction_map_prod_eq g ω hω js))) := by
  induction js with
  | nil =>
    apply MulOpposite.unop_injective
    exact (parabolicBraidEquiv_one g).symm
  | cons j js' ih =>
    rw [List.map_cons, List.prod_cons, ih, radonMonodromyTuple_def]
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, LinearEquiv.mul_eq_trans]
    refine LinearEquiv.ext fun x ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [LinearEquiv.trans_apply, parabolicBraidEquiv_mk, parabolicQuotientCongr_mk,
      Submodule.Quotient.eq]
    have hmem0 : (parabolicHSubmoduleBraidEquiv g (ω j) v).1 ∈ parabolicHSubmodule g := by
      have hm := (ambientBraidEquiv_mem_parabolicHSubmodule_iff g (ω j) v.1).mpr v.2
      rwa [hω j] at hm
    have hval :
        (parabolicHSubmoduleBraidEquiv g (js'.map ω).prod
          ⟨(parabolicHSubmoduleBraidEquiv g (ω j) v).1, hmem0⟩).1 =
          (parabolicHSubmoduleBraidEquiv g (ω j * (js'.map ω).prod) v).1 := by
      simp only [parabolicHSubmoduleBraidEquiv_apply_val, ambientBraidEquiv_mul,
        LinearEquiv.trans_apply, hω j]
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
    change (parabolicHSubmoduleBraidEquiv g (js'.map ω).prod
      ⟨(parabolicHSubmoduleBraidEquiv g (ω j) v).1, hmem0⟩).1 -
      (parabolicHSubmoduleBraidEquiv g (ω j * (js'.map ω).prod) v).1 ∈ parabolicESubmodule g
    rw [hval, sub_self]
    exact zero_mem _

/-- If the braid monodromy tuple satisfies `monodromyProd ω = 1`, then the induced Radon
monodromy tuple satisfies `monodromyProd (radonMonodromyTuple g ω hω) = 1`. -/
theorem monodromyProd_radonMonodromyTuple (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : Fin s → BraidGroup r)
    (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (hω_prod : monodromyProd ω = 1) :
    monodromyProd (radonMonodromyTuple g ω hω) = 1 := by
  rw [monodromyProd_def, List.ofFn_eq_map, list_map_prod_radonMonodromy g ω hω]
  have hprod : ((List.finRange s).map ω).prod = 1 := by
    rw [← List.ofFn_eq_map, ← monodromyProd_def]
    exact hω_prod
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_op, MulOpposite.unop_one]
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearEquiv.trans_apply, parabolicBraidEquiv_mk, parabolicQuotientCongr_mk,
    FunLike.coe_one_eq_id, id_eq, Submodule.Quotient.eq]
  have hval : (parabolicHSubmoduleBraidEquiv g ((List.finRange s).map ω).prod v).1 = v.1 := by
    rw [parabolicHSubmoduleBraidEquiv_apply_val, hprod, ambientBraidEquiv_one,
      LinearEquiv.refl_apply]
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hval, sub_self]
  exact zero_mem _

/-- **Lemma 4.4 / Theorem 4.6 (pencil monodromy representation)**: the monodromy representation
`\pi_1(S, \tilde{p}_0) \to \mathrm{GL}(W_g)^{\mathrm{op}}` of the Radon transform restricted to
the punctured dual line `S = \tilde{L}_{p_0} \setminus \{\tilde{y}_1, \ldots, \tilde{y}_s\}`,
lifted from `radonMonodromyTuple g ω hω` along `monodromyProd ω = 1`. -/
def radonPencilRepresentation (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : Fin s → BraidGroup r)
    (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (hω_prod : monodromyProd ω = 1) :
    PuncturedSphereGroup s →* (ParabolicQuotient g ≃ₗ[k] ParabolicQuotient g)ᵐᵒᵖ :=
  PuncturedSphereGroup.lift (radonMonodromyTuple g ω hω)
    (monodromyProd_radonMonodromyTuple g ω hω hω_prod)

/-- Definitional characterization of `radonPencilRepresentation`. -/
theorem radonPencilRepresentation_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : Fin s → BraidGroup r)
    (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (hω_prod : monodromyProd ω = 1) :
    radonPencilRepresentation g ω hω hω_prod =
      PuncturedSphereGroup.lift (radonMonodromyTuple g ω hω)
        (monodromyProd_radonMonodromyTuple g ω hω hω_prod) := rfl

/-- Evaluating `radonPencilRepresentation` on the `j`-th peripheral loop generator
`PuncturedSphereGroup.gen j` recovers `radonMonodromyTuple g ω hω j`. -/
@[simp]
theorem radonPencilRepresentation_gen (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : Fin s → BraidGroup r)
    (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (hω_prod : monodromyProd ω = 1)
    (j : Fin s) :
    radonPencilRepresentation g ω hω hω_prod (PuncturedSphereGroup.gen j) =
      radonMonodromyTuple g ω hω j :=
  PuncturedSphereGroup.lift_gen _ _ j

/-- **Lemma 4.4 (uniqueness of the pencil monodromy representation)**: any representation
`\rho : PuncturedSphereGroup s →* (ParabolicQuotient g ≃ₗ[k] ParabolicQuotient g)ᵐᵒᵖ`
assigning `radonMonodromyTuple g ω hω j` to each peripheral loop generator `gen j` coincides
with `radonPencilRepresentation g ω hω hω_prod`. -/
theorem radonPencilRepresentation_unique (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (ω : Fin s → BraidGroup r)
    (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (hω_prod : monodromyProd ω = 1)
    (ρ : PuncturedSphereGroup s →* (ParabolicQuotient g ≃ₗ[k] ParabolicQuotient g)ᵐᵒᵖ)
    (hρ : ∀ j : Fin s, ρ (PuncturedSphereGroup.gen j) = radonMonodromyTuple g ω hω j) :
    ρ = radonPencilRepresentation g ω hω hω_prod := by
  apply PuncturedSphereGroup.hom_ext
  intro j
  rw [hρ j, radonPencilRepresentation_gen]

/-- **Theorem 4.6 (algorithmic action on cocycle classes)**: when `\omega_j` is expressed as a
braid word `evalBraidWord w`, the right monodromy action of `radonMonodromyTuple g ω hω j` on a
parabolic cohomology class `[v] \in H_g / E_g` is represented by the sequential ambient word
operator `ambientBraidWordMap g w v.1`. -/
theorem radonMonodromyTuple_apply_mk_of_word (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (ω : Fin s → BraidGroup r) (hω : ∀ j : Fin s, hurwitzRightAction g (ω j) = g) (j : Fin s)
    (w : List (BraidLetter r)) (hw : ω j = evalBraidWord w) (v : parabolicHSubmodule g) :
    rightAct (radonMonodromyTuple g ω hω j) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        ⟨ambientBraidWordMap g w v.1,
          ambientBraidWordMap_mem_parabolicHSubmodule w (hw ▸ hω j) v.2⟩ := by
  rw [rightAct_def, radonMonodromyTuple_def, MulOpposite.unop_op, LinearEquiv.trans_apply,
    parabolicBraidEquiv_mk, parabolicQuotientCongr_mk, Submodule.Quotient.eq]
  have hv : (parabolicHSubmoduleBraidEquiv g (ω j) v).1 = ambientBraidWordMap g w v.1 := by
    rw [parabolicHSubmoduleBraidEquiv_apply_val, hw, ambientBraidEquiv_evalBraidWord_apply]
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hv, sub_self]
  exact zero_mem _

end RadonMonodromy

/-! ### 4. Concrete Non-Vacuity Witness on `ratThreeTuple` -/

section ConcreteWitness

/-- `1`-tuple of stabilizer braids `![sigma 1]` acting on `ratThreeTuple`. -/
def ratThreeBraidTuple : Fin 1 → BraidGroup 3 :=
  ![sigma 1]

/-- Definitional characterization of `ratThreeBraidTuple`. -/
theorem ratThreeBraidTuple_def : ratThreeBraidTuple = ![sigma 1] := rfl

/-- `ratThreeBraidTuple` stabilizes `ratThreeTuple` under `hurwitzRightAction`. -/
theorem ratThreeBraidTuple_invariant (j : Fin 1) :
    hurwitzRightAction ratThreeTuple (ratThreeBraidTuple j) = ratThreeTuple := by
  fin_cases j
  exact ratThreeWitness_hurwitzRightAction_sigma_one_eq

/-- Concrete Radon monodromy tuple instantiated on `ratThreeTuple` with `ω = ![sigma 1]`. -/
def ratThreeRadonMonodromyTuple :
    Fin 1 → (ParabolicQuotient ratThreeTuple ≃ₗ[ℚ] ParabolicQuotient ratThreeTuple)ᵐᵒᵖ :=
  radonMonodromyTuple ratThreeTuple ratThreeBraidTuple ratThreeBraidTuple_invariant

/-- Definitional characterization of `ratThreeRadonMonodromyTuple`. -/
theorem ratThreeRadonMonodromyTuple_def :
    ratThreeRadonMonodromyTuple =
      radonMonodromyTuple ratThreeTuple ratThreeBraidTuple ratThreeBraidTuple_invariant := rfl

/-- The Radon monodromy automorphism `ratThreeRadonMonodromyTuple 0` on the `2`-dimensional
stalk `ParabolicQuotient ratThreeTuple` is nontrivial (`≠ 1`). -/
theorem ratThreeRadonMonodromyTuple_zero_ne_one : ratThreeRadonMonodromyTuple 0 ≠ 1 := by
  intro h
  exact ratThreeWitness_parabolicBraidEquiv_ne_refl (congrArg MulOpposite.unop h)

/-- Stalk dimension check on `ratThreeTuple` via `finrank_radonStalk_of_isSimpleTuple`. -/
theorem finrank_ratThreeRadonStalk :
    Module.finrank ℚ (ParabolicQuotient ratThreeTuple) = 2 := by
  have hne : ∃ i : Fin 3, ratThreeTuple i ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton (ParabolicQuotient ratThreeTuple) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hzero : ∀ z : parabolicHSubmodule ratThreeTuple, z = 0 := fun z ↦ by
        apply Subtype.ext
        funext i
        rcases (mem_parabolicImageSubmodule.mp (mem_parabolicHSubmodule.mp z.2).1) i with ⟨w, hw⟩
        rw [h i] at hw
        simpa using hw.symm
      rw [hzero u, hzero v]
    exact @false_of_nontrivial_of_subsingleton _ ratThreeWitness_parabolicQuotient_nontrivial hsub
  have hstalk := finrank_radonStalk_of_isSimpleTuple
    isSimpleTuple_ratThreeTuple ratThreeTuple_monodromyProd_eq_one hne
  have hsum : ∑ i : Fin 3, Module.finrank ℚ (fixedSubmodule (ratThreeTuple i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [fixedSubmodule_ratThreeTuple_eq_bot i, finrank_bot]
  rw [hsum] at hstalk
  simpa using hstalk

/-- Concrete word-action evaluation of `ratThreeRadonMonodromyTuple 0` on a cocycle class using
`radonMonodromyTuple_apply_mk_of_word` with `[BraidLetter.pos 1]`. -/
theorem ratThreeRadonMonodromyTuple_apply_mk (v : parabolicHSubmodule ratThreeTuple) :
    rightAct (ratThreeRadonMonodromyTuple 0) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        ⟨ambientBraidWordMap ratThreeTuple [BraidLetter.pos 1] v.1,
          ambientBraidWordMap_mem_parabolicHSubmodule [BraidLetter.pos 1]
            (by simpa using ratThreeWitness_hurwitzRightAction_sigma_one_eq) v.2⟩ :=
  radonMonodromyTuple_apply_mk_of_word ratThreeTuple ratThreeBraidTuple
    ratThreeBraidTuple_invariant 0 [BraidLetter.pos 1] (by simp [ratThreeBraidTuple_def]) v

end ConcreteWitness

end Papers.arxiv_2308_02379
