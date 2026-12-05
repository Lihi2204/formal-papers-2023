module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.DeltaIndex
public import Papers.arxiv_2303_00862.RankOneModels

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# Canonical Rank-One Types and the Linear Order `≥_*`

Formalization of the canonical rank-one isomorphism tags (`O_n`, `E_n`, `I_n`), the linear order
`≥_*` (`rankOneTypeGE`), the disproof of antisymmetry for the literal `dim ≥ dim'` disjunction in
Section 1.2, and the canonical rank-one type map `\overline{A}` on finite-dimensional evolution
algebras from Calderón Martín, Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution
algebras* (`arXiv:2303.00862v1`), proved under standard Lean axioms.

## Main declarations

- **Canonical rank-one tags and validity**: `CanonicalRankOneType`, `CanonicalRankOneType.dim`,
  `CanonicalRankOneType.kindRank`, `CanonicalRankOneType.IsValid`,
  `CanonicalRankOneType.toMatrix`, `CanonicalRankOneType.toAlg`
- **The order `≥_*` and literal erratum**: `rankOneTypeGE`, `instLinearOrderCanonicalRankOneType`,
  `rankOneTypeGE_iff_ge`, `literalL504GE`, `literalL504GE_not_antisymm`
- **Canonical tag `\overline{A}`**: `canonicalRankOneType`, `canonicalRankOneType_def`,
  `canonicalRankOneType_eq_O`, `canonicalRankOneType_eq_E`, `canonicalRankOneType_eq_I`,
  `canonicalRankOneType_dim`, `algRankOneGE`, `canonicalRankOneType_congr`,
  `canonicalRankOneType_matZeroAlg`, `canonicalRankOneType_matEAlg`,
  `canonicalRankOneType_matIAlg`, `canonicalRankOneType_toAlg`,
  `equiv_toAlg_canonicalRankOneType`, `isValid_canonicalRankOneType_assocAlg`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 1.2, lines 496–531):
  - Definition of `≥_*` (lines 496–517): `CanonicalRankOneType`, `rankOneTypeGE`, `algRankOneGE`.
  - Notation `\overline{A}` (lines 520–531): `canonicalRankOneType`,
    `equiv_toAlg_canonicalRankOneType`, `isValid_canonicalRankOneType_assocAlg`.

## Formalization Notes

- In `arXiv:2303.00862v1`, Definition (line 504) writes the first disjunct of `A ≥_* A'` as
  `dim(A) ≥ dim(A')` instead of `dim(A) > dim(A')`. Under the literal disjunction
  (`literalL504GE`), every pair of equal-dimensional models such as `O₂` and `I₂` satisfies both
  `O₂ ≥_* I₂` and `I₂ ≥_* O₂`, breaking antisymmetry (`literalL504GE_not_antisymm`) and making
  the same-dimension tie-breaking clauses (i)–(iii) redundant. The intended linear order (`dim >`
  or `dim =` with `O > E > I`) is formalized as `rankOneTypeGE`.
-/

public section

namespace Papers.arxiv_2303_00862

/-! ### 1. Canonical rank-one tags and the linear order `≥_*` -/

section RankOneOrder

/-- Canonical isomorphism tags for `n`-dimensional evolution algebras with `dim(A²) ≤ 1`:
the zero-product algebra `O_n`, the non-nilpotent rank-one model `E_n`, and the nilpotent
rank-one model `I_n` (`2 ≤ n`). -/
inductive CanonicalRankOneType : Type
  | O (n : ℕ)
  | E (n : ℕ)
  | I (n : ℕ)
  deriving DecidableEq, Repr

/-- Underlying dimension `n` of a canonical rank-one tag. -/
@[expose] def CanonicalRankOneType.dim : CanonicalRankOneType → ℕ
  | .O n => n | .E n => n | .I n => n

@[simp, grind =] theorem CanonicalRankOneType.dim_O (n : ℕ) : (CanonicalRankOneType.O n).dim = n :=
  rfl
@[simp, grind =] theorem CanonicalRankOneType.dim_E (n : ℕ) : (CanonicalRankOneType.E n).dim = n :=
  rfl
@[simp, grind =] theorem CanonicalRankOneType.dim_I (n : ℕ) : (CanonicalRankOneType.I n).dim = n :=
  rfl

/-- Tie-breaking rank within a fixed dimension: `O > E > I` (`2 > 1 > 0`). -/
@[expose] def CanonicalRankOneType.kindRank : CanonicalRankOneType → ℕ
  | .O _ => 2 | .E _ => 1 | .I _ => 0

@[simp, grind =] theorem CanonicalRankOneType.kindRank_O (n : ℕ) :
    (CanonicalRankOneType.O n).kindRank = 2 := rfl
@[simp, grind =] theorem CanonicalRankOneType.kindRank_E (n : ℕ) :
    (CanonicalRankOneType.E n).kindRank = 1 := rfl
@[simp, grind =] theorem CanonicalRankOneType.kindRank_I (n : ℕ) :
    (CanonicalRankOneType.I n).kindRank = 0 := rfl

/-- Validity of a canonical rank-one tag occurring in a `Δ`-trace: `n ≥ 1` for `O_n` and `E_n`,
and `n ≥ 2` for `I_n`. -/
def CanonicalRankOneType.IsValid : CanonicalRankOneType → Prop
  | .O n => 0 < n | .E n => 0 < n | .I n => 2 ≤ n

@[simp, grind =] theorem CanonicalRankOneType.isValid_O (n : ℕ) :
    (CanonicalRankOneType.O n).IsValid ↔ 0 < n := Iff.rfl
@[simp, grind =] theorem CanonicalRankOneType.isValid_E (n : ℕ) :
    (CanonicalRankOneType.E n).IsValid ↔ 0 < n := Iff.rfl
@[simp, grind =] theorem CanonicalRankOneType.isValid_I (n : ℕ) :
    (CanonicalRankOneType.I n).IsValid ↔ 2 ≤ n := Iff.rfl

theorem CanonicalRankOneType.IsValid.dim_pos {t : CanonicalRankOneType} (ht : t.IsValid) :
    0 < t.dim := by cases t <;> simp only [isValid_O, isValid_E, isValid_I, dim] at ht ⊢ <;> omega

/-- Canonical column-convention structure matrix attached to a rank-one tag `t`, using a root
`iRoot` of `X² + 1 = 0` for the `I_n` case. -/
@[expose] def CanonicalRankOneType.toMatrix (t : CanonicalRankOneType) (R : Type*)
    [Zero R] [One R] (iRoot : R) : Matrix (Fin t.dim) (Fin t.dim) R :=
  match t with
  | .O n => zeroAlgMatrix R n
  | .E n => eAlgMatrix R n
  | .I n => iAlgMatrix R n iRoot

@[simp, grind =] theorem CanonicalRankOneType.toMatrix_O (n : ℕ) (R : Type*) [Zero R] [One R]
    (iRoot : R) : (CanonicalRankOneType.O n).toMatrix R iRoot = zeroAlgMatrix R n := rfl
@[simp, grind =] theorem CanonicalRankOneType.toMatrix_E (n : ℕ) (R : Type*) [Zero R] [One R]
    (iRoot : R) : (CanonicalRankOneType.E n).toMatrix R iRoot = eAlgMatrix R n := rfl
@[simp, grind =] theorem CanonicalRankOneType.toMatrix_I (n : ℕ) (R : Type*) [Zero R] [One R]
    (iRoot : R) : (CanonicalRankOneType.I n).toMatrix R iRoot = iAlgMatrix R n iRoot := rfl

/-- Canonical evolution algebra model `colOfMatrix (t.toMatrix R iRoot)` attached to `t`. -/
abbrev CanonicalRankOneType.toAlg (t : CanonicalRankOneType) (R : Type*) [Zero R] [One R]
    (iRoot : R) : Type _ :=
  colOfMatrix (t.toMatrix R iRoot)

/-- The intended linear order `t₁ ≥_* t₂` on canonical rank-one types: either `t₁.dim > t₂.dim`,
or `t₁.dim = t₂.dim` with `O > E > I`. -/
def rankOneTypeGE (t₁ t₂ : CanonicalRankOneType) : Prop :=
  t₁.dim > t₂.dim ∨ (t₁.dim = t₂.dim ∧ t₁.kindRank ≥ t₂.kindRank)

theorem rankOneTypeGE_def (t₁ t₂ : CanonicalRankOneType) :
    rankOneTypeGE t₁ t₂ = (t₁.dim > t₂.dim ∨ (t₁.dim = t₂.dim ∧ t₁.kindRank ≥ t₂.kindRank)) :=
  (rfl)

@[simp, grind =] theorem rankOneTypeGE_iff {t₁ t₂ : CanonicalRankOneType} :
    rankOneTypeGE t₁ t₂ ↔ t₁.dim > t₂.dim ∨ (t₁.dim = t₂.dim ∧ t₁.kindRank ≥ t₂.kindRank) :=
  Iff.rfl

instance instDecidableRelRankOneTypeGE : DecidableRel rankOneTypeGE :=
  fun _ _ ↦ decidable_of_iff _ rankOneTypeGE_iff.symm

private theorem canonicalRankOneType_ext {t₁ t₂ : CanonicalRankOneType}
    (hd : t₁.dim = t₂.dim) (hk : t₁.kindRank = t₂.kindRank) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> simp_all [CanonicalRankOneType.dim, CanonicalRankOneType.kindRank]

instance instLinearOrderCanonicalRankOneType : LinearOrder CanonicalRankOneType :=
  LinearOrder.lift' (fun t : CanonicalRankOneType ↦ toLex (t.dim, t.kindRank)) fun t₁ t₂ h ↦ by
    have h' := congrArg ofLex h
    exact canonicalRankOneType_ext (congrArg Prod.fst h') (congrArg Prod.snd h')

theorem rankOneTypeGE_iff_ge (t₁ t₂ : CanonicalRankOneType) :
    rankOneTypeGE t₁ t₂ ↔ t₁ ≥ t₂ := by
  rw [rankOneTypeGE_def]
  change (t₁.dim > t₂.dim ∨ (t₁.dim = t₂.dim ∧ t₁.kindRank ≥ t₂.kindRank)) ↔
    toLex (t₂.dim, t₂.kindRank) ≤ toLex (t₁.dim, t₁.kindRank)
  rw [Prod.Lex.le_iff]; constructor
  · rintro (h | ⟨hd, hk⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hd.symm, hk⟩
  · rintro (h | ⟨hd, hk⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hd.symm, hk⟩

instance instIsTransRankOneTypeGE : IsTrans CanonicalRankOneType rankOneTypeGE :=
  ⟨fun _ _ _ h₁ h₂ ↦ (rankOneTypeGE_iff_ge _ _).mpr <|
    le_trans ((rankOneTypeGE_iff_ge _ _).mp h₂) ((rankOneTypeGE_iff_ge _ _).mp h₁)⟩

instance instIsAntisymmRankOneTypeGE : Std.Antisymm rankOneTypeGE :=
  ⟨fun _ _ h₁ h₂ ↦ le_antisymm ((rankOneTypeGE_iff_ge _ _).mp h₂)
    ((rankOneTypeGE_iff_ge _ _).mp h₁)⟩

instance instIsTotalRankOneTypeGE : Std.Total rankOneTypeGE :=
  ⟨fun a b ↦ by
    rcases le_total a b with h | h
    · exact Or.inr ((rankOneTypeGE_iff_ge _ _).mpr h)
    · exact Or.inl ((rankOneTypeGE_iff_ge _ _).mpr h)⟩

/-- The literal disjunction written in the source definition (using `dim ≥ dim'` rather than
`dim > dim'` in the first clause). -/
def literalL504GE (t₁ t₂ : CanonicalRankOneType) : Prop :=
  t₁.dim ≥ t₂.dim ∨ (t₁.dim = t₂.dim ∧ t₁.kindRank ≥ t₂.kindRank)

theorem literalL504GE_def (t₁ t₂ : CanonicalRankOneType) :
    literalL504GE t₁ t₂ =
      (t₁.dim ≥ t₂.dim ∨ (t₁.dim = t₂.dim ∧ t₁.kindRank ≥ t₂.kindRank)) := (rfl)

/-- Counterexample showing the literal `dim ≥ dim'` disjunction fails antisymmetry on the
non-isomorphic `2`-dimensional models `O₂` and `I₂`. -/
theorem literalL504GE_not_antisymm {F : Type*} [Field F] (iRoot : F) :
    literalL504GE (.O 2) (.I 2) ∧ literalL504GE (.I 2) (.O 2) ∧
      CanonicalRankOneType.O 2 ≠ .I 2 ∧
      IsEmpty (matZeroAlg F 2 ≃ₙₐ[F] matIAlg F 2 iRoot) :=
  ⟨Or.inl le_rfl, Or.inl le_rfl, by decide, isEmpty_algEquiv_matZeroAlg_matIAlg (by decide) iRoot⟩

/-! ### 2. Canonical rank-one type `\overline{A}` of an evolution algebra -/

/-- Canonical rank-one type `\overline{A}` of an `F`-algebra `A`: `O_n` when `A² = ⊥`, `E_n` when
`A² ≠ ⊥` and `(A²)² ≠ ⊥`, and `I_n` when `A² ≠ ⊥` and `(A²)² = ⊥`, where `n = finrank F A`. -/
noncomputable def canonicalRankOneType (F A : Type*) [Field F] [NonUnitalNonAssocRing A]
    [Module F A] : CanonicalRankOneType :=
  @ite _ (NonAssocAlgebra.squareSubmodule F A = ⊥) (Classical.propDecidable _)
    (.O (Module.finrank F A))
    (@ite _ (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
        (NonAssocAlgebra.squareSubmodule F A) ≠ ⊥) (Classical.propDecidable _)
      (.E (Module.finrank F A)) (.I (Module.finrank F A)))

theorem canonicalRankOneType_def (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A] :
    canonicalRankOneType F A =
      @ite _ (NonAssocAlgebra.squareSubmodule F A = ⊥) (Classical.propDecidable _)
        (.O (Module.finrank F A))
        (@ite _ (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
            (NonAssocAlgebra.squareSubmodule F A) ≠ ⊥) (Classical.propDecidable _)
          (.E (Module.finrank F A)) (.I (Module.finrank F A))) := (rfl)

theorem canonicalRankOneType_eq_O {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    (hbot : NonAssocAlgebra.squareSubmodule F A = ⊥) :
    canonicalRankOneType F A = .O (Module.finrank F A) := by
  classical rw [canonicalRankOneType_def]; split_ifs; rfl

theorem canonicalRankOneType_eq_E {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    (hne : NonAssocAlgebra.squareSubmodule F A ≠ ⊥)
    (hne2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
      (NonAssocAlgebra.squareSubmodule F A) ≠ ⊥) :
    canonicalRankOneType F A = .E (Module.finrank F A) := by
  classical rw [canonicalRankOneType_def]
  split_ifs <;> first | rfl | exact absurd ‹_› hne

theorem canonicalRankOneType_eq_I {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    (hne : NonAssocAlgebra.squareSubmodule F A ≠ ⊥)
    (hbot2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
      (NonAssocAlgebra.squareSubmodule F A) = ⊥) :
    canonicalRankOneType F A = .I (Module.finrank F A) := by
  classical rw [canonicalRankOneType_def]; split_ifs <;> first | rfl | exact absurd hbot2 ‹_› |
    exact absurd ‹_› hne

@[simp, grind =] theorem canonicalRankOneType_dim (F A : Type*) [Field F]
    [NonUnitalNonAssocRing A] [Module F A] :
    (canonicalRankOneType F A).dim = Module.finrank F A := by
  classical rw [canonicalRankOneType_def]; split_ifs <;> rfl

/-- The order `A ≥_* A'` on algebras induced by `canonicalRankOneType`. -/
def algRankOneGE (F A A' : Type*) [Field F] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing A']
    [Module F A] [Module F A'] : Prop :=
  rankOneTypeGE (canonicalRankOneType F A) (canonicalRankOneType F A')

theorem algRankOneGE_def (F A A' : Type*) [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing A'] [Module F A] [Module F A'] :
    algRankOneGE F A A' =
      rankOneTypeGE (canonicalRankOneType F A) (canonicalRankOneType F A') := (rfl)

/-- Isomorphic algebras have the same canonical rank-one tag `\overline{A}`. -/
theorem canonicalRankOneType_congr {F A B : Type*} [Field F] [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [Module F A] [Module F B] (φ : A ≃ₙₐ[F] B) :
    canonicalRankOneType F A = canonicalRankOneType F B := by
  have hdim : Module.finrank F A = Module.finrank F B :=
    (NonAssocAlgebra.toLinearEquiv φ).finrank_eq
  have hsq : NonAssocAlgebra.squareSubmodule F A = ⊥ ↔
      NonAssocAlgebra.squareSubmodule F B = ⊥ := by
    rw [← NonAssocAlgebra.squareSubmodule_map φ]
    exact (Submodule.map_eq_bot_iff (e := NonAssocAlgebra.toLinearEquiv φ)).symm
  have hsq2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
      (NonAssocAlgebra.squareSubmodule F A) = ⊥ ↔
      NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F B)
        (NonAssocAlgebra.squareSubmodule F B) = ⊥ := by
    rw [← NonAssocAlgebra.squareSubmodule_map φ, ← NonAssocAlgebra.mulSubmodule_map φ]
    exact (Submodule.map_eq_bot_iff (e := NonAssocAlgebra.toLinearEquiv φ)).symm
  by_cases h1 : NonAssocAlgebra.squareSubmodule F A = ⊥
  · rw [canonicalRankOneType_eq_O h1, canonicalRankOneType_eq_O (hsq.mp h1), hdim]
  · have h1B : NonAssocAlgebra.squareSubmodule F B ≠ ⊥ := fun hb ↦ h1 (hsq.mpr hb)
    by_cases h2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
        (NonAssocAlgebra.squareSubmodule F A) = ⊥
    · rw [canonicalRankOneType_eq_I h1 h2, canonicalRankOneType_eq_I h1B (hsq2.mp h2), hdim]
    · have h2B : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F B)
          (NonAssocAlgebra.squareSubmodule F B) ≠ ⊥ := fun hb ↦ h2 (hsq2.mpr hb)
      rw [canonicalRankOneType_eq_E h1 h2, canonicalRankOneType_eq_E h1B h2B, hdim]

/-- The canonical rank-one tag of `matZeroAlg F n` is `O_n`. -/
@[simp] theorem canonicalRankOneType_matZeroAlg (F : Type*) [Field F] (n : ℕ) :
    canonicalRankOneType F (matZeroAlg F n) = .O n := by
  have hbot : NonAssocAlgebra.squareSubmodule F (matZeroAlg F n) = ⊥ := by
    rw [NonAssocAlgebra.squareSubmodule_def, le_bot_iff.mp (NonAssocAlgebra.mulSubmodule_le_iff.mpr
      fun x _ y _ ↦ by rw [mul_eq_zero_matZeroAlg]; exact Submodule.zero_mem _)]
  rw [canonicalRankOneType_eq_O hbot, finrank_colOfMatrix, Fintype.card_fin]

/-- The canonical rank-one tag of `matEAlg F n` (`0 < n`) is `E_n`. -/
@[simp] theorem canonicalRankOneType_matEAlg (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    canonicalRankOneType F (matEAlg F n) = .E n := by
  let e0 : matEAlg F n := colStdBasis (eAlgMatrix F n) ⟨0, hn⟩
  have he0 : e0 * e0 = e0 := colStdBasis_mul_self_matEAlg hn ⟨0, hn⟩
  have he0_mem : e0 ∈ NonAssocAlgebra.squareSubmodule F (matEAlg F n) :=
    he0 ▸ NonAssocAlgebra.mul_mem_squareSubmodule e0 e0
  have hne : NonAssocAlgebra.squareSubmodule F (matEAlg F n) ≠ ⊥ := fun h ↦
    (colStdBasis (eAlgMatrix F n)).ne_zero ⟨0, hn⟩ ((Submodule.mem_bot F).mp (h ▸ he0_mem))
  have hne2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F (matEAlg F n))
      (NonAssocAlgebra.squareSubmodule F (matEAlg F n)) ≠ ⊥ := fun h ↦ by
    have hmem := NonAssocAlgebra.mul_mem_mulSubmodule he0_mem he0_mem
    rw [he0, h, Submodule.mem_bot] at hmem
    exact (colStdBasis (eAlgMatrix F n)).ne_zero ⟨0, hn⟩ hmem
  rw [canonicalRankOneType_eq_E hne hne2, finrank_colOfMatrix, Fintype.card_fin]

/-- The canonical rank-one tag of `matIAlg F n iRoot` (`2 ≤ n`, `iRoot² = -1`) is `I_n`. -/
theorem canonicalRankOneType_matIAlg (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    canonicalRankOneType F (matIAlg F n iRoot) = .I n := by
  let e0 : matIAlg F n iRoot := colStdBasis (iAlgMatrix F n iRoot) ⟨0, by omega⟩
  let e1 : matIAlg F n iRoot := colStdBasis (iAlgMatrix F n iRoot) ⟨1, by omega⟩
  let v : matIAlg F n iRoot := e0 + iRoot • e1
  have hv_sq (j : Fin n) : colStdBasis (iAlgMatrix F n iRoot) j *
      colStdBasis (iAlgMatrix F n iRoot) j = v := colStdBasis_mul_self_matIAlg hn iRoot j
  have hv_nz : v ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ⟨0, by omega⟩
    simp [v, e0, e1, colStdBasis_apply] at h
  have hspan : NonAssocAlgebra.squareSubmodule F (matIAlg F n iRoot) = Submodule.span F {v} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (hv_sq ⟨0, by omega⟩ ▸ NonAssocAlgebra.mul_mem_squareSubmodule e0 e0)))
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]; intro x _ y _
    rw [(isNaturalBasis_colStdBasis _).mul_eq_sum_repr]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [hv_sq j]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hne : NonAssocAlgebra.squareSubmodule F (matIAlg F n iRoot) ≠ ⊥ := fun h ↦
    hv_nz ((Submodule.mem_bot F).mp (h ▸ (hspan ▸ Submodule.mem_span_singleton_self v)))
  have hvv : v * v = 0 := by
    have he01 : e0 * e1 = 0 := isNaturalBasis_colStdBasis _ _ _ (by simp [Fin.ext_iff])
    have he10 : e1 * e0 = 0 := isNaturalBasis_colStdBasis _ _ _ (by simp [Fin.ext_iff])
    calc v * v = e0 * e0 + iRoot • (e0 * e1) + iRoot • (e1 * e0) + (iRoot * iRoot) • (e1 * e1) := by
          simp only [v, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]; abel
      _ = (1 + iRoot ^ 2) • v := by
          rw [hv_sq, hv_sq, he01, he10, smul_zero, add_zero, add_zero, ← sq, add_smul, one_smul]
      _ = 0 := by rw [hi, add_neg_cancel, zero_smul]
  have hsq2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F (matIAlg F n iRoot))
      (NonAssocAlgebra.squareSubmodule F (matIAlg F n iRoot)) = ⊥ := by
    rw [le_bot_iff.mp (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)]
    obtain ⟨rx, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx)
    obtain ⟨ry, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hy)
    rw [smul_mul_assoc, mul_smul_comm, hvv, smul_zero, smul_zero]; exact Submodule.zero_mem _
  rw [canonicalRankOneType_eq_I hne hsq2, finrank_colOfMatrix, Fintype.card_fin]

/-- Canonical model tag of `t.toAlg F iRoot` recovers `t` for every valid tag `t`. -/
theorem canonicalRankOneType_toAlg {F : Type*} [Field F] {iRoot : F} (hi : iRoot ^ 2 = -1)
    {t : CanonicalRankOneType} (ht : t.IsValid) :
    canonicalRankOneType F (t.toAlg F iRoot) = t := by
  cases t with
  | O n => exact canonicalRankOneType_matZeroAlg F n
  | E n => exact canonicalRankOneType_matEAlg F ht
  | I n => exact canonicalRankOneType_matIAlg F ht hi

/-- Over an algebraically closed field of characteristic `≠ 2`, any finite-dimensional evolution
algebra `A` that is either zero-product or non-degenerate with `dim(A²) = 1` is isomorphic to
`(canonicalRankOneType F A).toAlg F iRoot`. -/
theorem equiv_toAlg_canonicalRankOneType {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hchar : ringChar F ≠ 2) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hcase : NonAssocAlgebra.squareSubmodule F A = ⊥ ∨
      (NonAssocAlgebra.IsNonDegenerate F A ∧
        Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1)) :
    Nonempty (A ≃ₙₐ[F] (canonicalRankOneType F A).toAlg F iRoot) := by
  rcases hcase with hbot | ⟨hnd, hsq⟩
  · have hmul0 : ∀ x y : A, x * y = 0 := fun x y ↦
      (Submodule.mem_bot F).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule (R := F) x y)
    let eLin : A ≃ₗ[F] matZeroAlg F (Module.finrank F A) :=
      (Module.finBasis F A).equivFun.trans
        (EvolutionAlgebra.ofMatrixEquiv (zeroAlgMatrix F (Module.finrank F A)).transpose).symm
    let φ0 : A ≃ₙₐ[F] matZeroAlg F (Module.finrank F A) :=
      { eLin with map_mul' := fun x y ↦ by simp [hmul0 x y] }
    rw [canonicalRankOneType_eq_O hbot]
    exact ⟨φ0⟩
  · have hne : NonAssocAlgebra.squareSubmodule F A ≠ ⊥ := fun h0 ↦ by
      rw [h0, finrank_bot] at hsq; omega
    have hpos : 0 < Module.finrank F A := Nat.pos_of_ne_zero fun h0 ↦ by
      have htop : (⊤ : Submodule F A) = ⊥ := Submodule.finrank_eq_zero.mp (by rw [finrank_top, h0])
      exact hne (le_bot_iff.mp (htop ▸ le_top))
    by_cases hsq2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
        (NonAssocAlgebra.squareSubmodule F A) = ⊥
    · rw [canonicalRankOneType_eq_I hne hsq2]
      by_cases hn1 : Module.finrank F A = 1
      · obtain ⟨φ⟩ := clasifd1_dim_one hEvo hnd hn1
        have htag := canonicalRankOneType_congr φ
        rw [canonicalRankOneType_matEAlg F (by decide), canonicalRankOneType_eq_I hne hsq2] at htag
        exact nomatch htag
      · exact clasifd1_dim_ge_two_of_eq_bot hchar hEvo hnd (by omega) rfl hsq hsq2 hi
    · rw [canonicalRankOneType_eq_E hne hsq2]
      exact clasifd1_dim_ge_two_of_ne_bot hchar hEvo hnd hpos rfl hsq hsq2

/-- Every associated algebra of a standard decomposition of a finite-dimensional non-degenerate
evolution algebra has a valid canonical rank-one tag. -/
theorem isValid_canonicalRankOneType_assocAlg {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {r : ℕ} {E : Fin r → Submodule F A}
    (hE : IsStandardDecomp F A E) (k : Fin r) :
    (canonicalRankOneType F (AssocAlg hE.isInternal k)).IsValid := by
  have hpos : 0 < Module.finrank F (AssocAlg hE.isInternal k) := by
    rw [finrank_assocAlg]
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      have hbot : E k = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hsq := hE.conditions.finrank_sq_eq_one k
      rw [hbot, NonAssocAlgebra.mulSubmodule_def] at hsq
      have hsp : Submodule.span F {z : A | ∃ x ∈ (⊥ : Submodule F A),
          ∃ y ∈ (⊥ : Submodule F A), z = x * y} = ⊥ :=
        Submodule.span_eq_bot.mpr fun _ ⟨x, hx, _, _, hz⟩ ↦ by
          rw [hz, (Submodule.mem_bot F).mp hx, zero_mul]
      rw [hsp, finrank_bot] at hsq; omega
  by_cases hbot : NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal k) = ⊥
  · rw [canonicalRankOneType_eq_O hbot]; exact hpos
  · by_cases hsq2 : NonAssocAlgebra.mulSubmodule F
        (NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal k))
        (NonAssocAlgebra.squareSubmodule F (AssocAlg hE.isInternal k)) = ⊥
    · rw [canonicalRankOneType_eq_I hbot hsq2]
      change 2 ≤ Module.finrank F (AssocAlg hE.isInternal k)
      by_contra hlt; have h1 : Module.finrank F (AssocAlg hE.isInternal k) = 1 := by omega
      rcases assocAlg_zero_or_isNonDegenerate hnd hE k with h0 | ⟨hnd_k, _⟩
      · obtain ⟨φ⟩ := h0
        have htag := canonicalRankOneType_congr φ
        rw [canonicalRankOneType_matZeroAlg, canonicalRankOneType_eq_I hbot hsq2] at htag
        exact nomatch htag
      · obtain ⟨φ⟩ := clasifd1_dim_one (isEvolutionAlgebra_assocAlg hE k) hnd_k h1
        have htag := canonicalRankOneType_congr φ
        rw [canonicalRankOneType_matEAlg F (by decide),
          canonicalRankOneType_eq_I hbot hsq2] at htag
        exact nomatch htag
    · rw [canonicalRankOneType_eq_E hbot hsq2]; exact hpos

end RankOneOrder

end Papers.arxiv_2303_00862
