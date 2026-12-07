module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dafa Li, "Simplifying the axiomatization
   for the ordered affine geometry via a theorem prover", arXiv:2301.11206,
   https://arxiv.org/abs/2301.11206v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Affine.OrderedAffine.Basic
public import PaperLib.Geometry.Affine.OrderedAffine.AxiomIndependence

/-!
# Constructive Simplification of Directed-Line Axioms in Ordered Affine Geometry

This module formalizes Dafa Li's constructive simplification of the directed-line axioms `I.5`–`I.8`
of Jan von Plato's ordered affine geometry (`arXiv:2301.11206v2`), built directly on the canonical
carriers `OrderedAffineGeometry.{Con, Dir, Opp, Inopp, AxiomI5, AxiomI6, AxiomI7, AxiomI8,
IsVonPlatoDirected, comapUndir, comapRev, orientedSlopeRev}` from
`PaperLib.Geometry.OrderedAffine.{Basic, AxiomIndependence}`.

All core axiomatic decompositions, constructive derivations (Lemmas 1–3, Theorems 1–3, sharpened
`AxiomI8`-free derivations), direct convergence laws, and constructive finite witnesses use zero
axioms in Lean's kernel; equivalence transfer, the generic oriented-slope model, and reused finite
separation witnesses depend only on standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2301.11206v2`)

- Section 2, eqs. (1)–(4): `OrderedAffineGeometry.{AxiomI5, AxiomI6, AxiomI7, AxiomI8}`,
  `axiomI6_iff_forall₃`
- Section 2, eq. (5): `OrderedAffineGeometry.Con`, `axiomI7_iff_forall_con`
- Section 2, eqs. (6)–(9) (`\label{W-1}`–`\label{W-4}`): `FormulaW1`–`FormulaW4`,
  `axiomI7_iff_formulaW`
- Section 3, eq. (10): `AxiomSym`, `IsSimplifiedDirectedAxioms`
- Section 3.1, lines 158–159: `formulaW1_of_axiomI6`, `formulaW4_of_axiomI6`
- Section 3.1.1, Lemma 1: `formulaW2_of_axiomI5_axiomI6_axiomSym`
- Section 3.1.2, Lemma 2: `formulaW3_of_axiomI5_axiomI6_axiomSym`
- Section 3.1, Theorem 1: `axiomI7_of_axiomI5_axiomI6_axiomSym`
- Section 3.2, Lemma 3: `axiomSym_of_axiomI5_axiomI6_axiomI8_formulaW2`
- Section 3.2, Theorem 2: `axiomSym_of_axiomI5_axiomI6_axiomI7_axiomI8`
- Section 3.2, Theorem 3: `isSimplifiedDirectedAxioms_iff_isVonPlatoDirected`,
  `axiomI7_iff_axiomSym_of_axiomI5_axiomI6_axiomI8`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11206

open PaperLib.OrderedAffineGeometry

section Definitions

variable {L : Type*}

/-- First conjunctive component of `AxiomI7`: if `l` is convergent with `m`, then for any `n`,
either `Undir l n` or `Undir m n`. -/
def FormulaW1 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l n ∨ Undir m n
theorem formulaW1_def (Undir : L → L → Prop) (rev : L → L) :
    FormulaW1 Undir rev = (∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l n ∨ Undir m n) := (rfl)
@[simp, grind =] theorem formulaW1_iff {Undir : L → L → Prop} {rev : L → L} :
    FormulaW1 Undir rev ↔ ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l n ∨ Undir m n := Iff.rfl

/-- Second conjunctive component of `AxiomI7`: if `l` is convergent with `m`, then for any `n`,
either `Undir l n` or `Undir m (rev n)`. -/
def FormulaW2 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l n ∨ Undir m (rev n)
theorem formulaW2_def (Undir : L → L → Prop) (rev : L → L) :
    FormulaW2 Undir rev =
      (∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l n ∨ Undir m (rev n)) := (rfl)
@[simp, grind =] theorem formulaW2_iff {Undir : L → L → Prop} {rev : L → L} :
    FormulaW2 Undir rev ↔
      ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l n ∨ Undir m (rev n) := Iff.rfl

/-- Third conjunctive component of `AxiomI7`: if `l` is convergent with `m`, then for any `n`,
either `Undir l (rev n)` or `Undir m n`. -/
def FormulaW3 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l (rev n) ∨ Undir m n
theorem formulaW3_def (Undir : L → L → Prop) (rev : L → L) :
    FormulaW3 Undir rev =
      (∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l (rev n) ∨ Undir m n) := (rfl)
@[simp, grind =] theorem formulaW3_iff {Undir : L → L → Prop} {rev : L → L} :
    FormulaW3 Undir rev ↔
      ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l (rev n) ∨ Undir m n := Iff.rfl

/-- Fourth conjunctive component of `AxiomI7`: if `l` is convergent with `m`, then for any `n`,
either `Undir l (rev n)` or `Undir m (rev n)`. -/
def FormulaW4 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l (rev n) ∨ Undir m (rev n)
theorem formulaW4_def (Undir : L → L → Prop) (rev : L → L) :
    FormulaW4 Undir rev =
      (∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l (rev n) ∨ Undir m (rev n)) := (rfl)
@[simp, grind =] theorem formulaW4_iff {Undir : L → L → Prop} {rev : L → L} :
    FormulaW4 Undir rev ↔
      ∀ l m n, Undir l m ∧ Undir l (rev m) → Undir l (rev n) ∨ Undir m (rev n) := Iff.rfl

/-- Symmetry of unequal direction with respect to line reversal: if `l` and `rev m` are unequally
directed, then `m` and `rev l` are unequally directed. -/
def AxiomSym (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ l m, Undir l (rev m) → Undir m (rev l)
theorem axiomSym_def (Undir : L → L → Prop) (rev : L → L) :
    AxiomSym Undir rev = (∀ l m, Undir l (rev m) → Undir m (rev l)) := (rfl)
@[simp, grind =] theorem axiomSym_iff {Undir : L → L → Prop} {rev : L → L} :
    AxiomSym Undir rev ↔ ∀ l m, Undir l (rev m) → Undir m (rev l) := Iff.rfl

/-- Conjunction of the simplified directed-line axiom set `AxiomI5`, `AxiomI6`, `AxiomI8`, and
`AxiomSym`, replacing `AxiomI7` with `AxiomSym`. -/
def IsSimplifiedDirectedAxioms (Undir : L → L → Prop) (rev : L → L) : Prop :=
  AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI8 Undir rev ∧ AxiomSym Undir rev
theorem isSimplifiedDirectedAxioms_def (Undir : L → L → Prop) (rev : L → L) :
    IsSimplifiedDirectedAxioms Undir rev =
      (AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI8 Undir rev ∧ AxiomSym Undir rev) := (rfl)
@[simp, grind =] theorem isSimplifiedDirectedAxioms_iff {Undir : L → L → Prop} {rev : L → L} :
    IsSimplifiedDirectedAxioms Undir rev ↔
      AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI8 Undir rev ∧ AxiomSym Undir rev := Iff.rfl

end Definitions

section DecompositionAndRecalls

variable {L : Type*}

/-- Prenex three-quantifier formulation of `AxiomI6`. -/
theorem axiomI6_iff_forall₃ {Undir : L → L → Prop} :
    AxiomI6 Undir ↔ ∀ l m n, Undir l m → Undir l n ∨ Undir m n :=
  ⟨fun hI6 l m n hlm ↦ axiomI6_iff.mp hI6 l m hlm n,
    fun h ↦ axiomI6_iff.mpr (fun l m hlm n ↦ h l m n hlm)⟩

/-- Reformulation of `AxiomI7` as cotransitivity of the convergence relation `Con`. -/
theorem axiomI7_iff_forall_con {Undir : L → L → Prop} {rev : L → L} :
    AxiomI7 Undir rev ↔
      ∀ l m n, Con Undir rev l m → Con Undir rev l n ∨ Con Undir rev m n :=
  PaperLib.OrderedAffineGeometry.axiomI7_iff_con

/-- Constructive projection of `FormulaW1` from `AxiomI7`. -/
theorem formulaW1_of_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI7 : AxiomI7 Undir rev) : FormulaW1 Undir rev :=
  formulaW1_iff.mpr fun l m n h ↦
    (axiomI7_iff.mp hI7 l m n h).elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1)

/-- Constructive projection of `FormulaW2` from `AxiomI7`. -/
theorem formulaW2_of_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI7 : AxiomI7 Undir rev) : FormulaW2 Undir rev :=
  formulaW2_iff.mpr fun l m n h ↦
    (axiomI7_iff.mp hI7 l m n h).elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.2)

/-- Constructive projection of `FormulaW3` from `AxiomI7`. -/
theorem formulaW3_of_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI7 : AxiomI7 Undir rev) : FormulaW3 Undir rev :=
  formulaW3_iff.mpr fun l m n h ↦
    (axiomI7_iff.mp hI7 l m n h).elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.1)

/-- Constructive projection of `FormulaW4` from `AxiomI7`. -/
theorem formulaW4_of_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI7 : AxiomI7 Undir rev) : FormulaW4 Undir rev :=
  formulaW4_iff.mpr fun l m n h ↦
    (axiomI7_iff.mp hI7 l m n h).elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.2)

/-- Constructive recombination of `AxiomI7` from `FormulaW1`, `FormulaW2`, `FormulaW3`, and
`FormulaW4`. -/
theorem axiomI7_of_formulaW {Undir : L → L → Prop} {rev : L → L}
    (hW1 : FormulaW1 Undir rev) (hW2 : FormulaW2 Undir rev)
    (hW3 : FormulaW3 Undir rev) (hW4 : FormulaW4 Undir rev) :
    AxiomI7 Undir rev := by
  refine axiomI7_iff.mpr fun l m n h ↦ ?_
  rcases formulaW1_iff.mp hW1 l m n h with hln | hmn
  · rcases formulaW3_iff.mp hW3 l m n h with hlrn | hmn
    · exact Or.inl ⟨hln, hlrn⟩
    · exact (formulaW4_iff.mp hW4 l m n h).elim
        (fun hlrn ↦ Or.inl ⟨hln, hlrn⟩) (fun hmrn ↦ Or.inr ⟨hmn, hmrn⟩)
  · rcases formulaW2_iff.mp hW2 l m n h with hln | hmrn
    · exact (formulaW4_iff.mp hW4 l m n h).elim
        (fun hlrn ↦ Or.inl ⟨hln, hlrn⟩) (fun hmrn ↦ Or.inr ⟨hmn, hmrn⟩)
    · exact Or.inr ⟨hmn, hmrn⟩

/-- Constructive equivalence between `AxiomI7` and `FormulaW1 ∧ FormulaW2 ∧ FormulaW3 ∧
FormulaW4`. -/
theorem axiomI7_iff_formulaW {Undir : L → L → Prop} {rev : L → L} :
    AxiomI7 Undir rev ↔
      FormulaW1 Undir rev ∧ FormulaW2 Undir rev ∧
        FormulaW3 Undir rev ∧ FormulaW4 Undir rev :=
  ⟨fun hI7 ↦ ⟨formulaW1_of_axiomI7 hI7, formulaW2_of_axiomI7 hI7,
      formulaW3_of_axiomI7 hI7, formulaW4_of_axiomI7 hI7⟩,
    fun ⟨hW1, hW2, hW3, hW4⟩ ↦ axiomI7_of_formulaW hW1 hW2 hW3 hW4⟩

end DecompositionAndRecalls

section ConstructiveEquivalence

variable {L : Type*}

/-- Constructive derivation of `FormulaW1` as an immediate weakening of `AxiomI6`. -/
theorem formulaW1_of_axiomI6 {Undir : L → L → Prop} (rev : L → L)
    (hI6 : AxiomI6 Undir) : FormulaW1 Undir rev :=
  formulaW1_iff.mpr fun l m n ⟨hlm, _⟩ ↦ axiomI6_iff.mp hI6 l m hlm n

/-- Constructive derivation of `FormulaW4` as an immediate weakening of `AxiomI6` instantiated at
`rev n`. -/
theorem formulaW4_of_axiomI6 {Undir : L → L → Prop} (rev : L → L)
    (hI6 : AxiomI6 Undir) : FormulaW4 Undir rev :=
  formulaW4_iff.mpr fun l m n ⟨hlm, _⟩ ↦ axiomI6_iff.mp hI6 l m hlm (rev n)

/-- Constructive derivation of `FormulaW2` from `AxiomI5`, `AxiomI6`, and `AxiomSym`. -/
theorem formulaW2_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) :
    FormulaW2 Undir rev := by
  refine formulaW2_iff.mpr fun l m n ⟨_, hlrm⟩ ↦ ?_
  rcases axiomI6_iff.mp hI6 l (rev m) hlrm n with hln | hrmn
  · exact Or.inl hln
  · exact Or.inr (axiomSym_iff.mp hSym n m (undir_symm_of_axiomI5_axiomI6 hI5 hI6 hrmn))

/-- Constructive derivation of `FormulaW3` from `AxiomI5`, `AxiomI6`, and `AxiomSym`. -/
theorem formulaW3_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) :
    FormulaW3 Undir rev := by
  refine formulaW3_iff.mpr fun l m n ⟨_, hlrm⟩ ↦ ?_
  have hmrl : Undir m (rev l) := axiomSym_iff.mp hSym l m hlrm
  rcases axiomI6_iff.mp hI6 m (rev l) hmrl n with hmn | hrln
  · exact Or.inr hmn
  · exact Or.inl (axiomSym_iff.mp hSym n l (undir_symm_of_axiomI5_axiomI6 hI5 hI6 hrln))

/-- Constructive derivation of `AxiomI7` from `AxiomI5`, `AxiomI6`, and `AxiomSym`. -/
theorem axiomI7_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) :
    AxiomI7 Undir rev :=
  axiomI7_of_formulaW (formulaW1_of_axiomI6 rev hI6)
    (formulaW2_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym)
    (formulaW3_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym)
    (formulaW4_of_axiomI6 rev hI6)

/-- Constructive derivation of `AxiomSym` from `AxiomI5`, `AxiomI6`, `AxiomI8`, and `FormulaW2`. -/
theorem axiomSym_of_axiomI5_axiomI6_axiomI8_formulaW2 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI8 : AxiomI8 Undir rev)
    (hW2 : FormulaW2 Undir rev) : AxiomSym Undir rev := by
  refine axiomSym_iff.mpr fun l m hlrm ↦ ?_
  rcases axiomI8_iff.mp hI8 m l with hml | hmrl
  · have hlm : Undir l m := undir_symm_of_axiomI5_axiomI6 hI5 hI6 hml
    exact (formulaW2_iff.mp hW2 l m l ⟨hlm, hlrm⟩).elim
      (fun hll ↦ absurd hll (axiomI5_iff.mp hI5 l)) id
  · exact hmrl

/-- Constructive derivation of `AxiomSym` from von Plato's four axioms `AxiomI5`–`AxiomI8`. -/
theorem axiomSym_of_axiomI5_axiomI6_axiomI7_axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev)
    (hI8 : AxiomI8 Undir rev) : AxiomSym Undir rev :=
  axiomSym_of_axiomI5_axiomI6_axiomI8_formulaW2 hI5 hI6 hI8 (formulaW2_of_axiomI7 hI7)

/-- Constructive equivalence between `IsSimplifiedDirectedAxioms` and `IsVonPlatoDirected`. -/
theorem isSimplifiedDirectedAxioms_iff_isVonPlatoDirected
    {Undir : L → L → Prop} {rev : L → L} :
    IsSimplifiedDirectedAxioms Undir rev ↔ IsVonPlatoDirected Undir rev :=
  ⟨fun h ↦ by
      rcases isSimplifiedDirectedAxioms_iff.mp h with ⟨hI5, hI6, hI8, hSym⟩
      exact isVonPlatoDirected_iff.mpr
        ⟨hI5, hI6, axiomI7_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym, hI8⟩,
    fun h ↦ by
      rcases isVonPlatoDirected_iff.mp h with ⟨hI5, hI6, hI7, hI8⟩
      exact isSimplifiedDirectedAxioms_iff.mpr
        ⟨hI5, hI6, hI8, axiomSym_of_axiomI5_axiomI6_axiomI7_axiomI8 hI5 hI6 hI7 hI8⟩⟩

/-- Relative constructive equivalence between `AxiomI7` and `AxiomSym` in the presence of
`AxiomI5`, `AxiomI6`, and `AxiomI8`. -/
theorem axiomI7_iff_axiomSym_of_axiomI5_axiomI6_axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI8 : AxiomI8 Undir rev) :
    AxiomI7 Undir rev ↔ AxiomSym Undir rev :=
  ⟨fun hI7 ↦ axiomSym_of_axiomI5_axiomI6_axiomI7_axiomI8 hI5 hI6 hI7 hI8,
    axiomI7_of_axiomI5_axiomI6_axiomSym hI5 hI6⟩

/-- Sharpened `AxiomI8`-free constructive derivation: `AxiomI5`, `AxiomI6`, `FormulaW2`, and
`FormulaW3` already imply `AxiomSym`. -/
theorem axiomSym_of_axiomI5_axiomI6_formulaW2_formulaW3 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir)
    (hW2 : FormulaW2 Undir rev) (hW3 : FormulaW3 Undir rev) :
    AxiomSym Undir rev := by
  refine axiomSym_iff.mpr fun l m hlrm ↦ ?_
  have step : Undir l m → Undir m (rev l) := fun hlm ↦
    (formulaW2_iff.mp hW2 l m l ⟨hlm, hlrm⟩).elim
      (fun hll ↦ absurd hll (axiomI5_iff.mp hI5 l)) id
  rcases axiomI6_iff.mp hI6 l (rev m) hlrm m with hlm | hrm_m
  · exact step hlm
  · rcases axiomI6_iff.mp hI6 (rev m) m hrm_m (rev l) with hrm_rl | hmrl
    · have hrm_l : Undir (rev m) l := undir_symm_of_axiomI5_axiomI6 hI5 hI6 hlrm
      exact (formulaW3_iff.mp hW3 (rev m) l m ⟨hrm_l, hrm_rl⟩).elim
        (fun hrm_rm ↦ absurd hrm_rm (axiomI5_iff.mp hI5 (rev m))) step
    · exact hmrl

/-- Sharpened `AxiomI8`-free constructive derivation of `AxiomSym` from `AxiomI5`, `AxiomI6`, and
`AxiomI7`. -/
theorem axiomSym_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev) :
    AxiomSym Undir rev :=
  axiomSym_of_axiomI5_axiomI6_formulaW2_formulaW3 hI5 hI6
    (formulaW2_of_axiomI7 hI7) (formulaW3_of_axiomI7 hI7)

/-- Sharpened relative constructive equivalence between `AxiomI7` and `AxiomSym` assuming only
`AxiomI5` and `AxiomI6` (without `AxiomI8`). -/
theorem axiomI7_iff_axiomSym_of_axiomI5_axiomI6 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) :
    AxiomI7 Undir rev ↔ AxiomSym Undir rev :=
  ⟨axiomSym_of_axiomI5_axiomI6_axiomI7 hI5 hI6,
    axiomI7_of_axiomI5_axiomI6_axiomSym hI5 hI6⟩

end ConstructiveEquivalence

section DerivedLawsAndTransfer

variable {L L₁ L₂ : Type*}

/-- Under `AxiomI5` and `AxiomSym`, every line `l` is equally directed with its double reverse
`rev (rev l)` without assuming involutivity of `rev`. -/
theorem not_undir_rev_rev_self_of_axiomI5_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hSym : AxiomSym Undir rev) (l : L) :
    ¬ Undir l (rev (rev l)) :=
  fun h ↦ axiomI5_iff.mp hI5 (rev l) (axiomSym_iff.mp hSym l (rev l) h)

/-- Under `AxiomI5`, `AxiomI6`, and `AxiomSym`, replacing the second argument by its double reverse
preserves `Undir`. -/
theorem undir_rev_rev_right_iff_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) {l m : L} :
    Undir l (rev (rev m)) ↔ Undir l m :=
  ⟨fun h ↦ (axiomI6_iff.mp hI6 l (rev (rev m)) h m).elim id
      (fun hrrm_m ↦ absurd (undir_symm_of_axiomI5_axiomI6 hI5 hI6 hrrm_m)
        (not_undir_rev_rev_self_of_axiomI5_axiomSym hI5 hSym m)),
    fun h ↦ (axiomI6_iff.mp hI6 l m h (rev (rev m))).elim id
      (fun hm_rrm ↦ absurd hm_rrm (not_undir_rev_rev_self_of_axiomI5_axiomSym hI5 hSym m))⟩

/-- Under `AxiomI5`, `AxiomI6`, and `AxiomSym`, line convergence `Con` is symmetric. -/
theorem con_symm_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) {l m : L}
    (h : Con Undir rev l m) : Con Undir rev m l :=
  con_iff.mpr ⟨undir_symm_of_axiomI5_axiomI6 hI5 hI6 (con_iff.mp h).1,
    axiomSym_iff.mp hSym l m (con_iff.mp h).2⟩

/-- Under `AxiomI5`, `AxiomI6`, and `AxiomSym`, convergence is preserved under reversing the right
argument. -/
theorem con_rev_right_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) {l m : L}
    (h : Con Undir rev l m) : Con Undir rev l (rev m) :=
  con_iff.mpr ⟨(con_iff.mp h).2,
    (undir_rev_rev_right_iff_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym).mpr (con_iff.mp h).1⟩

/-- Under `AxiomI5`, `AxiomI6`, and `AxiomSym`, convergence is preserved under reversing the left
argument. -/
theorem con_rev_left_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) {l m : L}
    (h : Con Undir rev l m) : Con Undir rev (rev l) m :=
  con_symm_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym
    (con_rev_right_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym
      (con_symm_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym h))

/-- Under `AxiomI5`, `AxiomI6`, and `AxiomSym`, non-convergence `fun l m ↦ ¬ Con Undir rev l m` is
an equivalence relation on lines. -/
theorem equivalence_not_con_of_axiomI5_axiomI6_axiomSym {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hSym : AxiomSym Undir rev) :
    Equivalence (fun l m ↦ ¬ Con Undir rev l m) where
  refl := not_con_self_of_axiomI5 hI5
  symm h hml := h (con_symm_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym hml)
  trans {l m n} hlm hmn hln :=
    (axiomI7_iff_con.mp (axiomI7_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym) l n m hln).elim
      hlm (fun hnm ↦ hmn (con_symm_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym hnm))

/-- Equivalence invariance of `AxiomSym` under `comapUndir` and `comapRev`. -/
theorem axiomSym_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} :
    AxiomSym (comapUndir e Undir) (comapRev e rev) ↔ AxiomSym Undir rev := by
  refine ⟨fun h ↦ axiomSym_iff.mpr fun l m hlrm ↦ ?_,
    fun h ↦ axiomSym_iff.mpr fun l m hlrm ↦ ?_⟩
  · have h1 : comapUndir e Undir (e.symm l) (comapRev e rev (e.symm m)) := by
      rw [comapUndir_iff, apply_comapRev, e.apply_symm_apply, e.apply_symm_apply]
      exact hlrm
    have h2 := axiomSym_iff.mp h (e.symm l) (e.symm m) h1
    rw [comapUndir_iff, apply_comapRev, e.apply_symm_apply, e.apply_symm_apply] at h2
    exact h2
  · rw [comapUndir_iff, apply_comapRev] at hlrm ⊢
    exact axiomSym_iff.mp h (e l) (e m) hlrm

/-- Equivalence invariance of `IsSimplifiedDirectedAxioms` under `comapUndir` and `comapRev`. -/
theorem isSimplifiedDirectedAxioms_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop}
    {rev : L₂ → L₂} :
    IsSimplifiedDirectedAxioms (comapUndir e Undir) (comapRev e rev) ↔
      IsSimplifiedDirectedAxioms Undir rev := by
  simp only [isSimplifiedDirectedAxioms_iff, axiomI5_comap_iff, axiomI6_comap_iff,
    axiomI8_comap_iff, axiomSym_comap_iff]

end DerivedLawsAndTransfer

section IndependenceAndNonVacuity

/-- The canonical oriented-slope model `(Bool × α, (· ≠ ·), orientedSlopeRev)` satisfies
`IsSimplifiedDirectedAxioms` for every type `α`. -/
theorem isSimplifiedDirectedAxioms_orientedSlope (α : Type*) :
    IsSimplifiedDirectedAxioms (L := Bool × α) (· ≠ ·) orientedSlopeRev :=
  isSimplifiedDirectedAxioms_iff_isVonPlatoDirected.mpr (isVonPlatoDirected_orientedSlope α)

/-- Non-degenerate convergence witness on the oriented-slope model `Bool × Bool`: `(false, false)`
and `(false, true)` are convergent, whereas `(false, false)` and `(true, false)` are opposite and
non-convergent. -/
theorem con_orientedSlope_bool_witness :
    Con (L := Bool × Bool) (· ≠ ·) orientedSlopeRev (false, false) (false, true) ∧
      ¬ Con (L := Bool × Bool) (· ≠ ·) orientedSlopeRev (false, false) (true, false) :=
  ⟨con_orientedSlope_iff.mpr (fun h ↦ nomatch h), fun h ↦ con_orientedSlope_iff.mp h rfl⟩

private lemma axiomI5_ne (α : Type*) : AxiomI5 (fun x y : α ↦ x ≠ y) :=
  axiomI5_iff.mpr fun _ h ↦ h rfl

private lemma axiomI6_ne_bool : AxiomI6 (fun x y : Bool ↦ x ≠ y) := by
  refine axiomI6_iff.mpr fun l m hlm n ↦ ?_
  cases decEq l n with
  | isFalse hln => exact Or.inl hln
  | isTrue hln => exact Or.inr fun hmn ↦ hlm (hln.trans hmn.symm)

/-- On `Bool` with `(· ≠ ·)` and constant reversal `fun _ ↦ false`, `AxiomI5`, `AxiomI6`,
`FormulaW1`, `FormulaW3`, and `FormulaW4` hold while `FormulaW2`, `AxiomI7`, `AxiomI8`, and
`AxiomSym` fail. -/
theorem separation_formulaW2_bool :
    AxiomI5 (L := Bool) (· ≠ ·) ∧ AxiomI6 (L := Bool) (· ≠ ·) ∧
      FormulaW1 (L := Bool) (· ≠ ·) (fun _ ↦ false) ∧
      FormulaW3 (L := Bool) (· ≠ ·) (fun _ ↦ false) ∧
      FormulaW4 (L := Bool) (· ≠ ·) (fun _ ↦ false) ∧
      ¬ FormulaW2 (L := Bool) (· ≠ ·) (fun _ ↦ false) ∧
      ¬ AxiomI7 (L := Bool) (· ≠ ·) (fun _ ↦ false) ∧
      ¬ AxiomI8 (L := Bool) (· ≠ ·) (fun _ ↦ false) ∧
      ¬ AxiomSym (L := Bool) (· ≠ ·) (fun _ ↦ false) := by
  have htf : true ≠ false := fun h ↦ nomatch h
  exact ⟨axiomI5_ne Bool, axiomI6_ne_bool,
    formulaW1_of_axiomI6 (fun _ ↦ false) axiomI6_ne_bool,
    formulaW3_iff.mpr (fun _ _ _ ⟨_, hlf⟩ ↦ Or.inl hlf),
    formulaW4_of_axiomI6 (fun _ ↦ false) axiomI6_ne_bool,
    fun hW2 ↦ (formulaW2_iff.mp hW2 true false true ⟨htf, htf⟩).elim (· rfl) (· rfl),
    fun hI7 ↦ (formulaW2_iff.mp (formulaW2_of_axiomI7 hI7) true false true ⟨htf, htf⟩).elim
      (· rfl) (· rfl),
    fun hI8 ↦ (axiomI8_iff.mp hI8 false false).elim (· rfl) (· rfl),
    fun hSym ↦ axiomSym_iff.mp hSym true false htf rfl⟩

/-- Sharp independence of `AxiomSym`, `AxiomI7`, and `FormulaW2` from
`AxiomI5 ∧ AxiomI6 ∧ AxiomI8 ∧ FormulaW1 ∧ FormulaW3 ∧ FormulaW4` on the canonical three-element
model `(Fin 3, (· ≠ ·), fin3SepI7Rev)`. -/
theorem independence_axiomSym_fin3 :
    AxiomI5 (L := Fin 3) (· ≠ ·) ∧ AxiomI6 (L := Fin 3) (· ≠ ·) ∧
      AxiomI8 (L := Fin 3) (· ≠ ·) fin3SepI7Rev ∧
      FormulaW1 (L := Fin 3) (· ≠ ·) fin3SepI7Rev ∧
      FormulaW3 (L := Fin 3) (· ≠ ·) fin3SepI7Rev ∧
      FormulaW4 (L := Fin 3) (· ≠ ·) fin3SepI7Rev ∧
      ¬ AxiomSym (L := Fin 3) (· ≠ ·) fin3SepI7Rev ∧
      ¬ AxiomI7 (L := Fin 3) (· ≠ ·) fin3SepI7Rev ∧
      ¬ FormulaW2 (L := Fin 3) (· ≠ ·) fin3SepI7Rev := by
  rcases fin3SepI7_separates_axiomI7 with ⟨hI5, hI6, hNotI7, hI8⟩
  have hW3 : FormulaW3 (L := Fin 3) (· ≠ ·) fin3SepI7Rev := by
    refine formulaW3_iff.mpr fun l m n ⟨_, hlrm⟩ ↦ ?_
    cases decEq m n with
    | isFalse hmn => exact Or.inr hmn
    | isTrue hmn => exact Or.inl (Eq.subst (motive := fun x ↦ l ≠ fin3SepI7Rev x) hmn hlrm)
  have hNotSym : ¬ AxiomSym (L := Fin 3) (· ≠ ·) fin3SepI7Rev :=
    fun hSym ↦ hNotI7 (axiomI7_of_axiomI5_axiomI6_axiomSym hI5 hI6 hSym)
  exact ⟨hI5, hI6, hI8,
    formulaW1_of_axiomI6 fin3SepI7Rev hI6, hW3,
    formulaW4_of_axiomI6 fin3SepI7Rev hI6, hNotSym, hNotI7,
    fun hW2 ↦ hNotSym (axiomSym_of_axiomI5_axiomI6_axiomI8_formulaW2 hI5 hI6 hI8 hW2)⟩

/-- Independence of `AxiomI5` from `AxiomI6 ∧ AxiomI7 ∧ AxiomI8 ∧ AxiomSym` on the canonical
one-element model `(Unit, unitTrueUndir, id)`. -/
theorem independence_axiomI5_unit :
    ¬ AxiomI5 unitTrueUndir ∧ AxiomI6 unitTrueUndir ∧ AxiomI7 unitTrueUndir id ∧
      AxiomI8 unitTrueUndir id ∧ AxiomSym unitTrueUndir id := by
  rcases unitTrueUndir_separates_axiomI5 with ⟨hNotI5, hI6, hI7, hI8⟩
  exact ⟨hNotI5, hI6, hI7, hI8, axiomSym_iff.mpr fun _ _ _ ↦ unitTrueUndir_iff.mpr rfl⟩

/-- Independence of `AxiomI8` from `AxiomI5 ∧ AxiomI6 ∧ AxiomI7 ∧ AxiomSym` on the canonical
one-element model `(Unit, unitFalseUndir, id)`. -/
theorem independence_axiomI8_unit :
    AxiomI5 unitFalseUndir ∧ AxiomI6 unitFalseUndir ∧ AxiomI7 unitFalseUndir id ∧
      AxiomSym unitFalseUndir id ∧ ¬ AxiomI8 unitFalseUndir id := by
  rcases unitFalseUndir_separates_axiomI8 with ⟨hI5, hI6, hI7, hNotI8⟩
  exact ⟨hI5, hI6, hI7,
    axiomSym_iff.mpr fun _ _ h ↦ unitFalseUndir_iff.mpr (unitFalseUndir_iff.mp h).symm, hNotI8⟩

/-- The four-element `AxiomI6`-separator `(fin4SepI6Undir, fin4SepI6Rev)` does not satisfy
`AxiomSym`, illustrating that without `AxiomI6`, `AxiomI7` does not entail `AxiomSym`. -/
theorem not_axiomSym_fin4SepI6 : ¬ AxiomSym fin4SepI6Undir fin4SepI6Rev := by
  intro hSym
  have h02 : fin4SepI6Undir 0 (fin4SepI6Rev 3) := by
    rw [fin4SepI6Rev_apply]
    exact fin4SepI6Undir_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have h31 := axiomSym_iff.mp hSym 0 3 h02
  rw [fin4SepI6Rev_apply] at h31
  rcases fin4SepI6Undir_iff.mp h31 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h | h⟩ <;> exact nomatch h

/-- Reversal map on `Option Bool × Bool` flipping the second coordinate. -/
def flipSecondRev (p : Option Bool × Bool) : Option Bool × Bool := (p.1, !p.2)
theorem flipSecondRev_def (p : Option Bool × Bool) : flipSecondRev p = (p.1, !p.2) := (rfl)
@[simp, grind =] theorem flipSecondRev_apply (p : Option Bool × Bool) :
    flipSecondRev p = (p.1, !p.2) := (rfl)

/-- Non-cotransitive binary relation on `Option Bool × Bool` separating `AxiomI6` from
`AxiomI5 ∧ AxiomI7 ∧ AxiomI8 ∧ AxiomSym`. -/
def nonCotransUndir (p q : Option Bool × Bool) : Prop :=
  (p.2 == q.2) = ((p.1 == none && q.1 == some true) || (p.1 == some true && q.1 == none))
theorem nonCotransUndir_def (p q : Option Bool × Bool) :
    nonCotransUndir p q =
      ((p.2 == q.2) =
        ((p.1 == none && q.1 == some true) || (p.1 == some true && q.1 == none))) := (rfl)
@[simp, grind =] theorem nonCotransUndir_iff {p q : Option Bool × Bool} :
    nonCotransUndir p q ↔
      (p.2 == q.2) =
        ((p.1 == none && q.1 == some true) || (p.1 == some true && q.1 == none)) := Iff.rfl

/-- Sharp independence of `AxiomI6` from `AxiomI5 ∧ AxiomI7 ∧ AxiomI8 ∧ AxiomSym`: on the
six-element model `(Option Bool × Bool, nonCotransUndir, flipSecondRev)`, `AxiomI5`, `AxiomI7`,
`AxiomI8`, and `AxiomSym` hold constructively while `AxiomI6` fails. -/
theorem independence_axiomI6_nonCotransUndir :
    AxiomI5 nonCotransUndir ∧ ¬ AxiomI6 nonCotransUndir ∧
      AxiomI7 nonCotransUndir flipSecondRev ∧ AxiomI8 nonCotransUndir flipSecondRev ∧
      AxiomSym nonCotransUndir flipSecondRev := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine axiomI5_iff.mpr fun ⟨i, b⟩ h ↦ ?_
    have h' := nonCotransUndir_iff.mp h
    rcases i with _ | _ | _ <;> cases b <;> exact nomatch h'
  · intro hI6
    have hlm : nonCotransUndir (none, false) (some true, false) := nonCotransUndir_iff.mpr rfl
    rcases axiomI6_iff.mp hI6 (none, false) (some true, false) hlm (some false, false) with
      h | h <;> exact nomatch nonCotransUndir_iff.mp h
  · refine axiomI7_iff.mpr fun ⟨_, b₁⟩ ⟨_, b₂⟩ _ ⟨h1, h2⟩ ↦ False.elim ?_
    have hne : (b₁ == b₂) = (b₁ == !b₂) :=
      (nonCotransUndir_iff.mp h1).trans (nonCotransUndir_iff.mp h2).symm
    cases b₁ <;> cases b₂ <;> exact nomatch hne
  · refine axiomI8_iff.mpr fun ⟨i, b₁⟩ ⟨j, b₂⟩ ↦ ?_
    rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> cases b₁ <;> cases b₂ <;>
      first | exact Or.inl (nonCotransUndir_iff.mpr rfl) |
        exact Or.inr (nonCotransUndir_iff.mpr rfl)
  · refine axiomSym_iff.mpr fun ⟨i, b₁⟩ ⟨j, b₂⟩ h ↦ ?_
    have h' := nonCotransUndir_iff.mp h
    rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> cases b₁ <;> cases b₂ <;>
      first | exact nonCotransUndir_iff.mpr rfl | exact nomatch h'

end IndependenceAndNonVacuity

end Papers.arxiv_2301_11206
