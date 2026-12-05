module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Düntsch, Rafał Gruszczyński, Paula
   Menchón, "Betweenness algebras", arXiv:2309.00159 (v1), https://arxiv.org/abs/2309.00159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00159.Defs

/-!
# Complex Algebras of Betweenness Frames and Independence Counterexamples

This module formalizes Section 5 and Sections 6.1–6.6 of Ivo Düntsch, Rafał Gruszczyński, and
Paula Menchón, *Betweenness algebras* (`arXiv:2309.00159v1`), establishing the correspondence
between relational axioms on 3-frames and algebraic postulates on their full PS-complex algebras,
the sufficiency-union reconstruction of ternary relations, the independence of `(wMIA)` and of
`(ABT1_f)` vs. `(ABT1_g)`, the counterexample to the literal strong betweenness algebra
implication without `(ABT1_g)`, and the characterization of full complex betweenness, weak
betweenness, and strong betweenness algebras under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_00159.BT0c`, `Papers.arxiv_2309_00159.BT1cf`,
  `Papers.arxiv_2309_00159.BT1cg`, `Papers.arxiv_2309_00159.BT2c`,
  `Papers.arxiv_2309_00159.BT3c`, `Papers.arxiv_2309_00159.BTWc`,
  `Papers.arxiv_2309_00159.BT2sc`: set-theoretic complex-algebra postulates for a 3-frame.
- `Papers.arxiv_2309_00159.bt0_iff_bt0c`, `Papers.arxiv_2309_00159.bt1_iff_bt1cf`,
  `Papers.arxiv_2309_00159.bt1_iff_bt1cg`, `Papers.arxiv_2309_00159.bt2_iff_bt2c`,
  `Papers.arxiv_2309_00159.bt3_iff_bt3c`, `Papers.arxiv_2309_00159.btw_iff_btwc`,
  `Papers.arxiv_2309_00159.bt2s_iff_bt2sc`, `Papers.arxiv_2309_00159.th_BTi_iff_BTic`:
  individual and indexed frame–complex correspondence theorems.
- `Papers.arxiv_2309_00159.lem_g2f2Cm`, `Papers.arxiv_2309_00159.wMIA_fullComplexPS`,
  `Papers.arxiv_2309_00159.rel_eq_iUnion_suffBetw`,
  `Papers.arxiv_2309_00159.prop_B_eq_iUnion_suff`: `(wMIA)` on full complex algebras and
  recovery of a ternary relation from its sufficiency operator.
- `Papers.arxiv_2309_00159.wMIACounterAlgebra`,
  `Papers.arxiv_2309_00159.exists_abt0_to_abt3_not_wMIA`: independence of `(wMIA)` from
  `(ABT0)`–`(ABT3)`.
- `Papers.arxiv_2309_00159.ex62Algebra1`, `Papers.arxiv_2309_00159.ex62Algebra2`,
  `Papers.arxiv_2309_00159.ex_ABT1_indep`,
  `Papers.arxiv_2309_00159.erratum1_literalStrong_not_isBetweennessAlgebra`: four-element
  PS-algebras separating `(ABT1_f)` and `(ABT1_g)` and refuting literal strong-to-betweenness
  implication without `(ABT1_g)`.
- `Papers.arxiv_2309_00159.isBetweennessAlgebra_fullComplexPS_iff`,
  `Papers.arxiv_2309_00159.isWeakBetweennessAlgebra_fullComplexPS_iff`,
  `Papers.arxiv_2309_00159.isStrongBetweennessAlgebra_fullComplexPS_iff`,
  `Papers.arxiv_2309_00159.th_full_complex_is_BTA`,
  `Papers.arxiv_2309_00159.th_full_complex_is_weak_BTA`,
  `Papers.arxiv_2309_00159.th_full_complex_is_strong_BTA`: full complex algebras of
  (weak, strong) betweenness frames.

## Source correspondence

- `part_1.tex` (`arXiv:2309.00159v1`):
  - Section 5 (lines 543–695): complex-algebra postulates `(BT0^c)`–`(BT2s^c)`
    (`BT0c`–`BT2sc`), Theorem 5.1 (`bt0_iff_bt0c`–`bt2s_iff_bt2sc`,
    `th_BTi_iff_BTic`), Lemma 5.2 (`lem_g2f2Cm`, `wMIA_fullComplexPS`),
    Proposition 5.3 (`rel_eq_iUnion_suffBetw`, `prop_B_eq_iUnion_suff`).
  - Section 6.1–6.6 (lines 697–795): independence of `(wMIA)` at
    line 721 (`exists_abt0_to_abt3_not_wMIA`), Example 6.2 at lines 732–751 (`ex62Algebra1`,
    `ex62Algebra2`, `ex_ABT1_indep`), Theorem 6.6
    (`th_full_complex_is_BTA`, `th_full_complex_is_weak_BTA`, `th_full_complex_is_strong_BTA`,
    and exact `iff` characterizations).
-/

public section

namespace Papers.arxiv_2309_00159

universe u

/-! ### Section 5: Complex algebras of 3-frames and b-frames -/

section ComplexPostulates

variable {U : Type*}

/-- Complex-algebra reflexivity postulate `(BT0^c)`: `∀ X, X ⊆ possBetw B X X`. -/
def BT0c (B : U → U → U → Prop) : Prop := ∀ X : Set U, X ⊆ possBetw B X X
lemma bt0c_def (B : U → U → U → Prop) :
    BT0c B = (∀ X : Set U, X ⊆ possBetw B X X) := Eq.refl _
@[simp, grind =] theorem bt0c_iff {B : U → U → U → Prop} :
    BT0c B ↔ ∀ X : Set U, X ⊆ possBetw B X X := Iff.rfl

/-- Complex-algebra possibility symmetry postulate `(BT1^c_f)`:
`∀ X Y, possBetw B X Y ⊆ possBetw B Y X`. -/
def BT1cf (B : U → U → U → Prop) : Prop := ∀ X Y : Set U, possBetw B X Y ⊆ possBetw B Y X
lemma bt1cf_def (B : U → U → U → Prop) :
    BT1cf B = (∀ X Y : Set U, possBetw B X Y ⊆ possBetw B Y X) := Eq.refl _
@[simp, grind =] theorem bt1cf_iff {B : U → U → U → Prop} :
    BT1cf B ↔ ∀ X Y : Set U, possBetw B X Y ⊆ possBetw B Y X := Iff.rfl

/-- Complex-algebra sufficiency symmetry postulate `(BT1^c_g)`:
`∀ X Y, suffBetw B X Y ⊆ suffBetw B Y X`. -/
def BT1cg (B : U → U → U → Prop) : Prop := ∀ X Y : Set U, suffBetw B X Y ⊆ suffBetw B Y X
lemma bt1cg_def (B : U → U → U → Prop) :
    BT1cg B = (∀ X Y : Set U, suffBetw B X Y ⊆ suffBetw B Y X) := Eq.refl _
@[simp, grind =] theorem bt1cg_iff {B : U → U → U → Prop} :
    BT1cg B ↔ ∀ X Y : Set U, suffBetw B X Y ⊆ suffBetw B Y X := Iff.rfl

/-- Complex-algebra left-degeneracy postulate `(BT2^c)`:
`∀ X Y Z, Y ∩ possBetw B X Z ⊆ possBetw B (X ∩ possBetw B X Y) Z`. -/
def BT2c (B : U → U → U → Prop) : Prop :=
  ∀ X Y Z : Set U, Y ∩ possBetw B X Z ⊆ possBetw B (X ∩ possBetw B X Y) Z
lemma bt2c_def (B : U → U → U → Prop) :
    BT2c B = (∀ X Y Z : Set U, Y ∩ possBetw B X Z ⊆ possBetw B (X ∩ possBetw B X Y) Z) :=
  Eq.refl _
@[simp, grind =] theorem bt2c_iff {B : U → U → U → Prop} :
    BT2c B ↔ ∀ X Y Z : Set U, Y ∩ possBetw B X Z ⊆ possBetw B (X ∩ possBetw B X Y) Z :=
  Iff.rfl

/-- Complex-algebra antisymmetry postulate `(BT3^c)`:
`∀ X Y, possBetw B X (suffBetw B X Yᶜ ∩ Y) ⊆ Y`. -/
def BT3c (B : U → U → U → Prop) : Prop :=
  ∀ X Y : Set U, possBetw B X (suffBetw B X Yᶜ ∩ Y) ⊆ Y
lemma bt3c_def (B : U → U → U → Prop) :
    BT3c B = (∀ X Y : Set U, possBetw B X (suffBetw B X Yᶜ ∩ Y) ⊆ Y) := Eq.refl _
@[simp, grind =] theorem bt3c_iff {B : U → U → U → Prop} :
    BT3c B ↔ ∀ X Y : Set U, possBetw B X (suffBetw B X Yᶜ ∩ Y) ⊆ Y := Iff.rfl

/-- Complex-algebra weak identity postulate `(BTW^c)`:
`∀ X, X.Nonempty → suffBetw B X X ⊆ X`. -/
def BTWc (B : U → U → U → Prop) : Prop :=
  ∀ X : Set U, X.Nonempty → suffBetw B X X ⊆ X
lemma btwc_def (B : U → U → U → Prop) :
    BTWc B = (∀ X : Set U, X.Nonempty → suffBetw B X X ⊆ X) := Eq.refl _
@[simp, grind =] theorem btwc_iff {B : U → U → U → Prop} :
    BTWc B ↔ ∀ X : Set U, X.Nonempty → suffBetw B X X ⊆ X := Iff.rfl

/-- Complex-algebra strong left-reflexivity postulate `(BT2s^c)`:
`∀ X Y, Y.Nonempty → X ⊆ possBetw B X Y`. -/
def BT2sc (B : U → U → U → Prop) : Prop :=
  ∀ X Y : Set U, Y.Nonempty → X ⊆ possBetw B X Y
lemma bt2sc_def (B : U → U → U → Prop) :
    BT2sc B = (∀ X Y : Set U, Y.Nonempty → X ⊆ possBetw B X Y) := Eq.refl _
@[simp, grind =] theorem bt2sc_iff {B : U → U → U → Prop} :
    BT2sc B ↔ ∀ X Y : Set U, Y.Nonempty → X ⊆ possBetw B X Y := Iff.rfl

/-- `ABT0` on `fullComplexPS B` is equivalent to `BT0c B`. -/
theorem abt0_fullComplexPS_iff (B : U → U → U → Prop) : ABT0 (fullComplexPS B) ↔ BT0c B := by simp

/-- `ABT1f` on `fullComplexPS B` is equivalent to `BT1cf B`. -/
theorem abt1f_fullComplexPS_iff (B : U → U → U → Prop) :
    ABT1f (fullComplexPS B) ↔ BT1cf B := by simp

/-- `ABT1g` on `fullComplexPS B` is equivalent to `BT1cg B`. -/
theorem abt1g_fullComplexPS_iff (B : U → U → U → Prop) :
    ABT1g (fullComplexPS B) ↔ BT1cg B := by simp

/-- `ABT2` on `fullComplexPS B` is equivalent to `BT2c B`. -/
theorem abt2_fullComplexPS_iff (B : U → U → U → Prop) : ABT2 (fullComplexPS B) ↔ BT2c B := by simp

/-- `ABT3` on `fullComplexPS B` is equivalent to `BT3c B`. -/
theorem abt3_fullComplexPS_iff (B : U → U → U → Prop) : ABT3 (fullComplexPS B) ↔ BT3c B := by simp

/-- `ABTW` on `fullComplexPS B` is equivalent to `BTWc B`. -/
theorem abtw_fullComplexPS_iff (B : U → U → U → Prop) :
    ABTW (fullComplexPS B) ↔ BTWc B := by simp [Set.nonempty_iff_ne_empty]

/-- `ABT2s` on `fullComplexPS B` is equivalent to `BT2sc B`. -/
theorem abt2s_fullComplexPS_iff (B : U → U → U → Prop) :
    ABT2s (fullComplexPS B) ↔ BT2sc B := by simp [Set.nonempty_iff_ne_empty]

/-! #### Frame–complex correspondence -/

/-- A 3-frame `(U, B)` satisfies `(BT0)` if and only if its full complex algebra satisfies
`(BT0^c)`. -/
theorem bt0_iff_bt0c (B : U → U → U → Prop) : BT0 B ↔ BT0c B := by
  rw [bt0_iff, bt0c_iff]
  refine ⟨fun h X x hx ↦ mem_possBetw_iff.mpr ⟨x, hx, x, hx, h x⟩, fun h x ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hB⟩ := mem_possBetw_iff.mp (h {x} (Set.mem_singleton x))
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] at hB
  exact hB

/-- A 3-frame `(U, B)` satisfies `(BT1)` if and only if its full complex algebra satisfies
`(BT1^c_f)`. -/
theorem bt1_iff_bt1cf (B : U → U → U → Prop) : BT1 B ↔ BT1cf B := by
  rw [bt1_iff, bt1cf_iff]
  refine ⟨fun h X Y u hu ↦ ?_, fun h x y z hxyz ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hB⟩ := mem_possBetw_iff.mp hu
    exact mem_possBetw_iff.mpr ⟨y, hy, x, hx, h x u y hB⟩
  · have hy : y ∈ possBetw B {x} {z} :=
      mem_possBetw_iff.mpr ⟨x, Set.mem_singleton x, z, Set.mem_singleton z, hxyz⟩
    obtain ⟨z', hz', x', hx', hB⟩ := mem_possBetw_iff.mp (h {x} {z} hy)
    rwa [Set.mem_singleton_iff.mp hz', Set.mem_singleton_iff.mp hx'] at hB

/-- A 3-frame `(U, B)` satisfies `(BT1)` if and only if its full complex algebra satisfies
`(BT1^c_g)`. -/
theorem bt1_iff_bt1cg (B : U → U → U → Prop) : BT1 B ↔ BT1cg B := by
  rw [bt1_iff, bt1cg_iff]
  refine ⟨fun h X Y z hz ↦ mem_suffBetw_iff.mpr fun y hy x hx ↦
    h x z y (mem_suffBetw_iff.mp hz x hx y hy), fun h x z y hxzy ↦ ?_⟩
  have hz : z ∈ suffBetw B {x} {y} := mem_suffBetw_iff.mpr fun x' hx' y' hy' ↦ by
    rwa [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']
  exact mem_suffBetw_iff.mp (h {x} {y} hz) y (Set.mem_singleton y) x (Set.mem_singleton x)

/-- A 3-frame `(U, B)` satisfies `(BT2)` if and only if its full complex algebra satisfies
`(BT2^c)`. -/
theorem bt2_iff_bt2c (B : U → U → U → Prop) : BT2 B ↔ BT2c B := by
  rw [bt2_iff, bt2c_iff]
  refine ⟨fun h X Y Z y ⟨hy, hyP⟩ ↦ ?_, fun h x y z hxyz ↦ ?_⟩
  · obtain ⟨x, hx, z, hz, hxyz⟩ := mem_possBetw_iff.mp hyP
    have hxP : x ∈ possBetw B X Y := mem_possBetw_iff.mpr ⟨x, hx, y, hy, h x y z hxyz⟩
    exact mem_possBetw_iff.mpr ⟨x, ⟨hx, hxP⟩, z, hz, hxyz⟩
  · have hy : y ∈ ({y} : Set U) ∩ possBetw B {x} {z} :=
      ⟨Set.mem_singleton y,
        mem_possBetw_iff.mpr ⟨x, Set.mem_singleton x, z, Set.mem_singleton z, hxyz⟩⟩
    obtain ⟨x', ⟨hx', hx'P⟩, _, _, _⟩ := mem_possBetw_iff.mp (h {x} {y} {z} hy)
    rw [Set.mem_singleton_iff.mp hx'] at hx'P
    obtain ⟨x'', hx'', y', hy', hB⟩ := mem_possBetw_iff.mp hx'P
    rwa [Set.mem_singleton_iff.mp hx'', Set.mem_singleton_iff.mp hy'] at hB

/-- A 3-frame `(U, B)` satisfies `(BT3)` if and only if its full complex algebra satisfies
`(BT3^c)`. -/
theorem bt3_iff_bt3c (B : U → U → U → Prop) : BT3 B ↔ BT3c B := by
  rw [bt3_iff, bt3c_iff]
  refine ⟨fun h X Y z hz ↦ ?_, fun h x y a hxya hxay ↦ ?_⟩
  · obtain ⟨x, hx, a, ⟨haS, haY⟩, hxza⟩ := mem_possBetw_iff.mp hz
    by_cases hzY : z ∈ Y
    · exact hzY
    · have hxaz : B x a z := mem_suffBetw_iff.mp haS x hx z hzY
      exact h x z a hxza hxaz ▸ haY
  · by_contra hne
    have hyS : y ∈ suffBetw B {x} (({a} : Set U)ᶜ)ᶜ ∩ ({a} : Set U)ᶜ := by
      refine ⟨mem_suffBetw_iff.mpr fun x' hx' b hb ↦ ?_, hne⟩
      rw [compl_compl] at hb
      rwa [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hb]
    have haP : a ∈ possBetw B {x} (suffBetw B {x} (({a} : Set U)ᶜ)ᶜ ∩ ({a} : Set U)ᶜ) :=
      mem_possBetw_iff.mpr ⟨x, Set.mem_singleton x, y, hyS, hxay⟩
    exact h {x} ({a} : Set U)ᶜ haP (Set.mem_singleton a)

/-- A 3-frame `(U, B)` satisfies `(BTW)` if and only if its full complex algebra satisfies
`(BTW^c)`. -/
theorem btw_iff_btwc (B : U → U → U → Prop) : BTW B ↔ BTWc B := by
  rw [btw_iff, btwc_iff]
  refine ⟨fun h X ⟨x, hx⟩ y hy ↦ ?_, fun h x y hxyx ↦ ?_⟩
  · exact h x y (mem_suffBetw_iff.mp hy x hx x hx) ▸ hx
  · have hy : y ∈ suffBetw B {x} {x} := mem_suffBetw_iff.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
      rwa [Set.mem_singleton_iff.mp hx₁, Set.mem_singleton_iff.mp hx₂]
    exact (Set.mem_singleton_iff.mp (h {x} ⟨x, Set.mem_singleton x⟩ hy)).symm

/-- A 3-frame `(U, B)` satisfies `(BT2s)` if and only if its full complex algebra satisfies
`(BT2s^c)`. -/
theorem bt2s_iff_bt2sc (B : U → U → U → Prop) : BT2s B ↔ BT2sc B := by
  rw [bt2s_iff, bt2sc_iff]
  refine ⟨fun h X Y ⟨y, hy⟩ x hx ↦ mem_possBetw_iff.mpr ⟨x, hx, y, hy, h x y⟩,
    fun h x y ↦ ?_⟩
  obtain ⟨x', hx', y', hy', hB⟩ :=
    mem_possBetw_iff.mp (h {x} {y} ⟨y, Set.mem_singleton y⟩ (Set.mem_singleton x))
  rwa [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy'] at hB

/-- Index type `{0, 1_f, 1_g, 2, 3, W, 2s}` for the seven frame–complex betweenness
correspondences. -/
inductive ComplexCorrespondenceIdx : Type
  /-- Reflexivity index `0`. -/
  | bt0
  /-- Possibility symmetry index `1_f`. -/
  | bt1f
  /-- Sufficiency symmetry index `1_g`. -/
  | bt1g
  /-- Left-degeneracy index `2`. -/
  | bt2
  /-- Antisymmetry index `3`. -/
  | bt3
  /-- Weak identity index `W`. -/
  | btw
  /-- Strong left-reflexivity index `2s`. -/
  | bt2s

/-- Relational frame property `(BTi)` indexed by `ComplexCorrespondenceIdx`. -/
def frameSatisfiesIdx (B : U → U → U → Prop) : ComplexCorrespondenceIdx → Prop
  | .bt0 => BT0 B | .bt1f => BT1 B | .bt1g => BT1 B | .bt2 => BT2 B
  | .bt3 => BT3 B | .btw => BTW B | .bt2s => BT2s B

lemma frameSatisfiesIdx_def (B : U → U → U → Prop) (i : ComplexCorrespondenceIdx) :
    frameSatisfiesIdx B i =
      match i with
      | .bt0 => BT0 B | .bt1f => BT1 B | .bt1g => BT1 B | .bt2 => BT2 B
      | .bt3 => BT3 B | .btw => BTW B | .bt2s => BT2s B := Eq.refl _

@[simp, grind =] theorem frameSatisfiesIdx_bt0 (B : U → U → U → Prop) :
    frameSatisfiesIdx B .bt0 ↔ BT0 B := Iff.rfl
@[simp, grind =] theorem frameSatisfiesIdx_bt1f (B : U → U → U → Prop) :
    frameSatisfiesIdx B .bt1f ↔ BT1 B := Iff.rfl
@[simp, grind =] theorem frameSatisfiesIdx_bt1g (B : U → U → U → Prop) :
    frameSatisfiesIdx B .bt1g ↔ BT1 B := Iff.rfl
@[simp, grind =] theorem frameSatisfiesIdx_bt2 (B : U → U → U → Prop) :
    frameSatisfiesIdx B .bt2 ↔ BT2 B := Iff.rfl
@[simp, grind =] theorem frameSatisfiesIdx_bt3 (B : U → U → U → Prop) :
    frameSatisfiesIdx B .bt3 ↔ BT3 B := Iff.rfl
@[simp, grind =] theorem frameSatisfiesIdx_btw (B : U → U → U → Prop) :
    frameSatisfiesIdx B .btw ↔ BTW B := Iff.rfl
@[simp, grind =] theorem frameSatisfiesIdx_bt2s (B : U → U → U → Prop) :
    frameSatisfiesIdx B .bt2s ↔ BT2s B := Iff.rfl

/-- Complex-algebra postulate `(BTi^c)` indexed by `ComplexCorrespondenceIdx`. -/
def complexSatisfiesIdx (B : U → U → U → Prop) : ComplexCorrespondenceIdx → Prop
  | .bt0 => BT0c B | .bt1f => BT1cf B | .bt1g => BT1cg B | .bt2 => BT2c B
  | .bt3 => BT3c B | .btw => BTWc B | .bt2s => BT2sc B

lemma complexSatisfiesIdx_def (B : U → U → U → Prop) (i : ComplexCorrespondenceIdx) :
    complexSatisfiesIdx B i =
      match i with
      | .bt0 => BT0c B | .bt1f => BT1cf B | .bt1g => BT1cg B | .bt2 => BT2c B
      | .bt3 => BT3c B | .btw => BTWc B | .bt2s => BT2sc B := Eq.refl _

@[simp, grind =] theorem complexSatisfiesIdx_bt0 (B : U → U → U → Prop) :
    complexSatisfiesIdx B .bt0 ↔ BT0c B := Iff.rfl
@[simp, grind =] theorem complexSatisfiesIdx_bt1f (B : U → U → U → Prop) :
    complexSatisfiesIdx B .bt1f ↔ BT1cf B := Iff.rfl
@[simp, grind =] theorem complexSatisfiesIdx_bt1g (B : U → U → U → Prop) :
    complexSatisfiesIdx B .bt1g ↔ BT1cg B := Iff.rfl
@[simp, grind =] theorem complexSatisfiesIdx_bt2 (B : U → U → U → Prop) :
    complexSatisfiesIdx B .bt2 ↔ BT2c B := Iff.rfl
@[simp, grind =] theorem complexSatisfiesIdx_bt3 (B : U → U → U → Prop) :
    complexSatisfiesIdx B .bt3 ↔ BT3c B := Iff.rfl
@[simp, grind =] theorem complexSatisfiesIdx_btw (B : U → U → U → Prop) :
    complexSatisfiesIdx B .btw ↔ BTWc B := Iff.rfl
@[simp, grind =] theorem complexSatisfiesIdx_bt2s (B : U → U → U → Prop) :
    complexSatisfiesIdx B .bt2s ↔ BT2sc B := Iff.rfl

/-- Unified correspondence between relational frame axioms `(BTi)` and complex-algebra
postulates `(BTi^c)` across `i ∈ {0, 1_f, 1_g, 2, 3, W, 2s}`. -/
theorem th_BTi_iff_BTic (B : U → U → U → Prop) (i : ComplexCorrespondenceIdx) :
    frameSatisfiesIdx B i ↔ complexSatisfiesIdx B i := by
  cases i with
  | bt0 => exact bt0_iff_bt0c B | bt1f => exact bt1_iff_bt1cf B | bt1g => exact bt1_iff_bt1cg B
  | bt2 => exact bt2_iff_bt2c B | bt3 => exact bt3_iff_bt3c B | btw => exact btw_iff_btwc B
  | bt2s => exact bt2s_iff_bt2sc B

/-! #### Weak mixed algebra inclusion and sufficiency reconstruction -/

/-- For nonempty subsets `X, Y ⊆ U` of any 3-frame `(U, B)`, the sufficiency set is contained in
the possibility set: `suffBetw B X Y ⊆ possBetw B X Y`. -/
theorem lem_g2f2Cm (B : U → U → U → Prop) {X Y : Set U}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    suffBetw B X Y ⊆ possBetw B X Y := fun u hu ↦ by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  exact mem_possBetw_iff.mpr ⟨x, hx, y, hy, mem_suffBetw_iff.mp hu x hx y hy⟩

/-- Every full PS-complex algebra `fullComplexPS B` satisfies `(wMIA)`. -/
theorem wMIA_fullComplexPS (B : U → U → U → Prop) : wMIA (fullComplexPS B) := by
  rw [wMIA_iff]
  intro X Y hX hY
  rw [fullComplexPS_suff, fullComplexPS_poss]
  exact lem_g2f2Cm B (Set.nonempty_iff_ne_empty.mpr hX) (Set.nonempty_iff_ne_empty.mpr hY)

/-- Pointwise characterization of any ternary relation `B` via its sufficiency complex operator:
`B x y z` holds iff `(x, y, z) ∈ X × suffBetw B X Y × Y` for some `X, Y ⊆ U`. -/
theorem rel_iff_exists_suffBetw (B : U → U → U → Prop) (x y z : U) :
    B x y z ↔ ∃ X Y : Set U, x ∈ X ∧ y ∈ suffBetw B X Y ∧ z ∈ Y := by
  refine ⟨fun h ↦ ⟨{x}, {z}, Set.mem_singleton x, ?_, Set.mem_singleton z⟩,
    fun ⟨X, Y, hx, hy, hz⟩ ↦ mem_suffBetw_iff.mp hy x hx z hz⟩
  exact mem_suffBetw_iff.mpr fun x' hx' z' hz' ↦ by
    rwa [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hz']

/-- Set-theoretic reconstruction of any ternary relation `B` as the union of
`X ×ˢ (suffBetw B X Y ×ˢ Y)` over all pairs `(X, Y) ∈ Set U × Set U`. -/
theorem rel_eq_iUnion_suffBetw (B : U → U → U → Prop) :
    {t : U × U × U | B t.1 t.2.1 t.2.2} =
      ⋃ p : Set U × Set U, p.1 ×ˢ (suffBetw B p.1 p.2 ×ˢ p.2) := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Prod.exists]
  exact rel_iff_exists_suffBetw B x y z

end ComplexPostulates

/-- For a nonempty betweenness frame `(U, B)`, `fullComplexPS B` is its full complex betweenness
algebra and `B` equals the union of `X ×ˢ ((fullComplexPS B).suff X Y ×ˢ Y)` over all
`(X, Y) ∈ Set U × Set U`. -/
theorem prop_B_eq_iUnion_suff {U : Type u} [hU : Nonempty U] {B : U → U → U → Prop}
    (hB : IsBetweennessRel B) :
    IsFullComplexBetweennessAlgebra (fullComplexPS B) ∧
      {t : U × U × U | B t.1 t.2.1 t.2.2} =
        ⋃ p : Set U × Set U, p.1 ×ˢ ((fullComplexPS B).suff p.1 p.2 ×ˢ p.2) := by
  obtain ⟨h0, h1, h2, h3⟩ := isBetweennessRel_iff.mp hB
  have hbAlg : IsBetweennessAlgebra (fullComplexPS B) := by
    rw [isBetweennessAlgebra_iff, abt0_fullComplexPS_iff, abt1f_fullComplexPS_iff,
      abt1g_fullComplexPS_iff, abt2_fullComplexPS_iff, abt3_fullComplexPS_iff]
    exact ⟨(bt0_iff_bt0c B).mp h0, (bt1_iff_bt1cf B).mp h1, (bt1_iff_bt1cg B).mp h1,
      (bt2_iff_bt2c B).mp h2, (bt3_iff_bt3c B).mp h3, wMIA_fullComplexPS B⟩
  refine ⟨isFullComplexBetweennessAlgebra_iff.mpr
    ⟨hbAlg, U, hU, B, hB, ⟨PSEquiv.refl (fullComplexPS B)⟩⟩, ?_⟩
  simpa only [fullComplexPS_suff] using rel_eq_iUnion_suffBetw B

/-! ### Section 6.1–6.6: Independence witnesses, erratum counterexample, and complex BTA -/

section IndependenceAndComplexBTA

/-! #### Independence of `(wMIA)` from `(ABT0)`–`(ABT3)` -/

/-- Concrete PS-algebra on `Set (Fin 3)` satisfying `(ABT0)`–`(ABT3)` while failing `(wMIA)`. -/
def wMIACounterAlgebra : PSAlgebra (Set (Fin 3)) :=
  twoRelComplexPS (fun x u y ↦ x = u ∧ u = y)
    (fun x u y ↦ (x = 1 ∧ u = 0 ∧ y = 2) ∨ (x = 2 ∧ u = 0 ∧ y = 1))

lemma wMIACounterAlgebra_def :
    wMIACounterAlgebra =
      twoRelComplexPS (fun x u y ↦ x = u ∧ u = y)
        (fun x u y ↦ (x = 1 ∧ u = 0 ∧ y = 2) ∨ (x = 2 ∧ u = 0 ∧ y = 1)) := Eq.refl _

@[simp, grind =] theorem wMIACounterAlgebra_poss_apply (X Y : Set (Fin 3)) :
    wMIACounterAlgebra.poss X Y = X ∩ Y := by
  ext u
  simp only [wMIACounterAlgebra_def, twoRelComplexPS_poss, mem_possBetw_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨_, hx, _, hy, rfl, rfl⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨u, hx, u, hy, rfl, rfl⟩⟩

@[simp, grind =] theorem wMIACounterAlgebra_suff :
    wMIACounterAlgebra.suff =
      suffBetw (fun x u y ↦ (x = 1 ∧ u = 0 ∧ y = 2) ∨ (x = 2 ∧ u = 0 ∧ y = 1)) := by
  rw [wMIACounterAlgebra_def, twoRelComplexPS_suff]

/-- `(wMIA)` is independent of `(ABT0)`, `(ABT1_f)`, `(ABT1_g)`, `(ABT2)`, and `(ABT3)` on
nontrivial Boolean PS-algebras. -/
theorem exists_abt0_to_abt3_not_wMIA :
    ∃ (A : Type) (_ : BooleanAlgebra A) (_ : Nontrivial A) (𝔄 : PSAlgebra A),
      ABT0 𝔄 ∧ ABT1f 𝔄 ∧ ABT1g 𝔄 ∧ ABT2 𝔄 ∧ ABT3 𝔄 ∧ ¬ wMIA 𝔄 := by
  refine ⟨Set (Fin 3), inferInstance, inferInstance, wMIACounterAlgebra, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abt0_iff]; intro X; simp
  · rw [abt1f_iff]; intro X Y; simp [Set.inter_comm]
  · rw [abt1g_iff]
    intro X Y
    rw [wMIACounterAlgebra_suff]
    refine (bt1_iff_bt1cg _).mp (bt1_iff.mpr ?_) X Y
    rintro x u y (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [abt2_iff]
    intro X Y Z u hu
    simp only [wMIACounterAlgebra_poss_apply, Set.mem_inter_iff] at hu ⊢
    exact ⟨⟨hu.2.1, hu.2.1, hu.1⟩, hu.2.2⟩
  · rw [abt3_iff]
    intro X Y u hu
    rw [wMIACounterAlgebra_poss_apply] at hu
    exact hu.2.2
  · rw [wMIA_iff]
    intro hw
    have hle := hw {1} {2} (Set.singleton_ne_empty 1) (Set.singleton_ne_empty 2)
    have h0S : (0 : Fin 3) ∈ wMIACounterAlgebra.suff {1} {2} := by
      rw [wMIACounterAlgebra_suff, mem_suffBetw_iff]
      intro x hx y hy
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
      exact Or.inl ⟨rfl, rfl, rfl⟩
    have h0P : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) ∩ {2} := by
      rw [← wMIACounterAlgebra_poss_apply]; exact hle h0S
    exact absurd (Set.mem_singleton_iff.mp h0P.1) (by decide)

/-! #### Mutual independence of `(ABT1_f)` and `(ABT1_g)` and Erratum #1 counterexample -/

/-- First four-element PS-algebra on `Set Bool` (`a = {false}`, `b = {true}`), satisfying
`(ABT0)`, `(ABT1_f)`, `(ABT2)`, `(ABT2^s)`, `(ABT3)`, and `(wMIA)` while failing `(ABT1_g)`. -/
def ex62Algebra1 : PSAlgebra (Set Bool) :=
  twoRelComplexPS (fun _ _ _ ↦ True) (fun _ u y ↦ u = true ∧ y = true)
lemma ex62Algebra1_def :
    ex62Algebra1 = twoRelComplexPS (fun _ _ _ ↦ True) (fun _ u y ↦ u = true ∧ y = true) :=
  Eq.refl _
@[simp, grind =] theorem ex62Algebra1_poss :
    ex62Algebra1.poss = possBetw (fun _ _ _ ↦ True) := by
  rw [ex62Algebra1_def, twoRelComplexPS_poss]
@[simp, grind =] theorem ex62Algebra1_suff :
    ex62Algebra1.suff = suffBetw (fun _ u y ↦ u = true ∧ y = true) := by
  rw [ex62Algebra1_def, twoRelComplexPS_suff]

/-- Verification of all sixteen entries of the `4 × 4` operator table for `ex62Algebra1.poss`
on `∅`, `{false}`, `{true}`, and `Set.univ`. -/
theorem ex62Algebra1_poss_table :
    (∀ Y : Set Bool, ex62Algebra1.poss ∅ Y = ∅) ∧
      (∀ X : Set Bool, ex62Algebra1.poss X ∅ = ∅) ∧
      ex62Algebra1.poss {false} {false} = Set.univ ∧
      ex62Algebra1.poss {false} {true} = Set.univ ∧
      ex62Algebra1.poss {false} Set.univ = Set.univ ∧
      ex62Algebra1.poss {true} {false} = Set.univ ∧
      ex62Algebra1.poss {true} {true} = Set.univ ∧
      ex62Algebra1.poss {true} Set.univ = Set.univ ∧
      ex62Algebra1.poss Set.univ {false} = Set.univ ∧
      ex62Algebra1.poss Set.univ {true} = Set.univ ∧
      ex62Algebra1.poss Set.univ Set.univ = Set.univ := by
  refine ⟨ex62Algebra1.poss_bot_left, ex62Algebra1.poss_bot_right, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext u <;> simp

/-- Verification of all sixteen entries of the `4 × 4` operator table for `ex62Algebra1.suff`
on `∅`, `{false}`, `{true}`, and `Set.univ`. -/
theorem ex62Algebra1_suff_table :
    (∀ Y : Set Bool, ex62Algebra1.suff ∅ Y = Set.univ) ∧
      (∀ X : Set Bool, ex62Algebra1.suff X ∅ = Set.univ) ∧
      ex62Algebra1.suff {false} {false} = ∅ ∧
      ex62Algebra1.suff {false} {true} = {true} ∧
      ex62Algebra1.suff {false} Set.univ = ∅ ∧
      ex62Algebra1.suff {true} {false} = ∅ ∧
      ex62Algebra1.suff {true} {true} = {true} ∧
      ex62Algebra1.suff {true} Set.univ = ∅ ∧
      ex62Algebra1.suff Set.univ {false} = ∅ ∧
      ex62Algebra1.suff Set.univ {true} = {true} ∧
      ex62Algebra1.suff Set.univ Set.univ = ∅ := by
  refine ⟨ex62Algebra1.suff_bot_left, ex62Algebra1.suff_bot_right,
    by ext u; simp, by ext u; simp, by ext u; simp [Bool.forall_bool],
    by ext u; simp, by ext u; simp, by ext u; simp [Bool.forall_bool],
    by ext u; simp, by ext u; simp, by ext u; simp [Bool.forall_bool]⟩

/-- `ex62Algebra1.poss` is commutative. -/
theorem ex62Algebra1_poss_comm (X Y : Set Bool) :
    ex62Algebra1.poss X Y = ex62Algebra1.poss Y X := by
  ext u
  simp only [ex62Algebra1_poss, mem_possBetw_iff]
  exact ⟨fun ⟨x, hx, y, hy, _⟩ ↦ ⟨y, hy, x, hx, trivial⟩,
    fun ⟨y, hy, x, hx, _⟩ ↦ ⟨x, hx, y, hy, trivial⟩⟩

/-- `ex62Algebra1` satisfies `(ABT1_f)`. -/
theorem ex62Algebra1_abt1f : ABT1f ex62Algebra1 :=
  abt1f_iff.mpr fun X Y ↦ (ex62Algebra1_poss_comm X Y).le

/-- `ex62Algebra1` satisfies `(ABT2^s)`. -/
theorem ex62Algebra1_abt2s : ABT2s ex62Algebra1 := by
  rw [abt2s_iff]; intro X Y hY x hx; rw [ex62Algebra1_poss]
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hY
  exact mem_possBetw_iff.mpr ⟨x, hx, y, hy, trivial⟩

/-- `ex62Algebra1` satisfies `(ABT0)`. -/
theorem ex62Algebra1_abt0 : ABT0 ex62Algebra1 := ABT2s_imp_ABT0 ex62Algebra1_abt2s

/-- `ex62Algebra1` satisfies `(ABT2)`. -/
theorem ex62Algebra1_abt2 : ABT2 ex62Algebra1 := ABT2s_imp_ABT2 ex62Algebra1_abt2s

/-- `ex62Algebra1` satisfies `(ABT3)`. -/
theorem ex62Algebra1_abt3 : ABT3 ex62Algebra1 := by
  rw [abt3_iff]; intro X Y v hv; rw [ex62Algebra1_poss, ex62Algebra1_suff] at hv
  obtain ⟨x, hx, u, ⟨huS, huY⟩, _⟩ := mem_possBetw_iff.mp hv
  by_cases hvY : v ∈ Y
  · exact hvY
  · obtain ⟨hu_eq, hv_eq⟩ := mem_suffBetw_iff.mp huS x hx v hvY
    exact hv_eq.symm ▸ hu_eq ▸ huY

/-- `ex62Algebra1` satisfies `(wMIA)`. -/
theorem ex62Algebra1_wMIA : wMIA ex62Algebra1 := by
  rw [wMIA_iff]; intro X Y hX hY u _; rw [ex62Algebra1_poss]
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hX
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hY
  exact mem_possBetw_iff.mpr ⟨x, hx, y, hy, trivial⟩

/-- `ex62Algebra1` satisfies `IsLiteralStrongBetweennessAlgebra`. -/
theorem ex62Algebra1_isLiteralStrongBetweennessAlgebra :
    IsLiteralStrongBetweennessAlgebra ex62Algebra1 :=
  isLiteralStrongBetweennessAlgebra_iff.mpr
    ⟨ex62Algebra1_abt1f, ex62Algebra1_abt2s, ex62Algebra1_abt3, ex62Algebra1_wMIA⟩

/-- On atoms `a = {false}` and `b = {true}`, `ex62Algebra1.suff {false} {true} = {true}`. -/
theorem ex62Algebra1_suff_false_true :
    ex62Algebra1.suff {false} {true} = {true} := ex62Algebra1_suff_table.2.2.2.1

/-- On atoms `b = {true}` and `a = {false}`, `ex62Algebra1.suff {true} {false} = ∅`. -/
theorem ex62Algebra1_suff_true_false :
    ex62Algebra1.suff {true} {false} = ∅ := ex62Algebra1_suff_table.2.2.2.2.2.1

/-- `ex62Algebra1.suff {false} {true} ≠ ex62Algebra1.suff {true} {false}`. -/
theorem ex62Algebra1_suff_ne :
    ex62Algebra1.suff {false} {true} ≠ ex62Algebra1.suff {true} {false} := by
  rw [ex62Algebra1_suff_false_true, ex62Algebra1_suff_true_false]
  exact Set.singleton_ne_empty true

/-- `ex62Algebra1` fails `(ABT1_g)`. -/
theorem ex62Algebra1_not_abt1g : ¬ ABT1g ex62Algebra1 := by
  rw [abt1g_iff]; intro h
  have hft := h {false} {true}
  rw [ex62Algebra1_suff_false_true, ex62Algebra1_suff_true_false] at hft
  exact hft (Set.mem_singleton true)

/-- `ex62Algebra1` is not a betweenness algebra. -/
theorem ex62Algebra1_not_isBetweennessAlgebra : ¬ IsBetweennessAlgebra ex62Algebra1 :=
  fun h ↦ ex62Algebra1_not_abt1g (isBetweennessAlgebra_iff.mp h).2.2.1

/-- Counterexample showing that a literal strong betweenness algebra (omitting `ABT1g`) need not
satisfy `ABT1g` and hence need not be a betweenness algebra. -/
theorem erratum1_literalStrong_not_isBetweennessAlgebra :
    ∃ (A : Type) (_ : BooleanAlgebra A) (_ : Nontrivial A) (𝔄 : PSAlgebra A),
      IsLiteralStrongBetweennessAlgebra 𝔄 ∧ ¬ ABT1g 𝔄 ∧ ¬ IsBetweennessAlgebra 𝔄 :=
  ⟨Set Bool, inferInstance, inferInstance, ex62Algebra1,
    ex62Algebra1_isLiteralStrongBetweennessAlgebra,
    ex62Algebra1_not_abt1g, ex62Algebra1_not_isBetweennessAlgebra⟩

/-- Second four-element PS-algebra on `Set Bool` (`a = {false}`, `b = {true}`), satisfying
`(ABT0)`, `(ABT1_g)`, `(ABT2)`, `(ABT2^s)`, `(ABT3)`, and `(wMIA)` while failing `(ABT1_f)`. -/
def ex62Algebra2 : PSAlgebra (Set Bool) :=
  twoRelComplexPS (fun x u _ ↦ x = true ∨ (x = false ∧ u = false)) (fun _ _ _ ↦ False)
lemma ex62Algebra2_def :
    ex62Algebra2 =
      twoRelComplexPS (fun x u _ ↦ x = true ∨ (x = false ∧ u = false)) (fun _ _ _ ↦ False) :=
  Eq.refl _
@[simp, grind =] theorem ex62Algebra2_poss :
    ex62Algebra2.poss = possBetw (fun x u _ ↦ x = true ∨ (x = false ∧ u = false)) := by
  rw [ex62Algebra2_def, twoRelComplexPS_poss]
@[simp, grind =] theorem ex62Algebra2_suff :
    ex62Algebra2.suff = suffBetw (fun _ _ _ ↦ False) := by
  rw [ex62Algebra2_def, twoRelComplexPS_suff]

/-- Verification of all sixteen entries of the `4 × 4` operator table for `ex62Algebra2.poss`
on `∅`, `{false}`, `{true}`, and `Set.univ`. -/
theorem ex62Algebra2_poss_table :
    (∀ Y : Set Bool, ex62Algebra2.poss ∅ Y = ∅) ∧
      (∀ X : Set Bool, ex62Algebra2.poss X ∅ = ∅) ∧
      ex62Algebra2.poss {false} {false} = {false} ∧
      ex62Algebra2.poss {false} {true} = {false} ∧
      ex62Algebra2.poss {false} Set.univ = {false} ∧
      ex62Algebra2.poss {true} {false} = Set.univ ∧
      ex62Algebra2.poss {true} {true} = Set.univ ∧
      ex62Algebra2.poss {true} Set.univ = Set.univ ∧
      ex62Algebra2.poss Set.univ {false} = Set.univ ∧
      ex62Algebra2.poss Set.univ {true} = Set.univ ∧
      ex62Algebra2.poss Set.univ Set.univ = Set.univ := by
  refine ⟨ex62Algebra2.poss_bot_left, ex62Algebra2.poss_bot_right, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext u <;> simp

/-- Verification of all sixteen entries of the `4 × 4` operator table for `ex62Algebra2.suff`
on `∅`, `{false}`, `{true}`, and `Set.univ`. -/
theorem ex62Algebra2_suff_table :
    (∀ Y : Set Bool, ex62Algebra2.suff ∅ Y = Set.univ) ∧
      (∀ X : Set Bool, ex62Algebra2.suff X ∅ = Set.univ) ∧
      ex62Algebra2.suff {false} {false} = ∅ ∧
      ex62Algebra2.suff {false} {true} = ∅ ∧
      ex62Algebra2.suff {false} Set.univ = ∅ ∧
      ex62Algebra2.suff {true} {false} = ∅ ∧
      ex62Algebra2.suff {true} {true} = ∅ ∧
      ex62Algebra2.suff {true} Set.univ = ∅ ∧
      ex62Algebra2.suff Set.univ {false} = ∅ ∧
      ex62Algebra2.suff Set.univ {true} = ∅ ∧
      ex62Algebra2.suff Set.univ Set.univ = ∅ := by
  refine ⟨ex62Algebra2.suff_bot_left, ex62Algebra2.suff_bot_right, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext u <;> simp

/-- `ex62Algebra2.suff` is commutative. -/
theorem ex62Algebra2_suff_comm (X Y : Set Bool) :
    ex62Algebra2.suff X Y = ex62Algebra2.suff Y X := by
  ext u
  simp only [ex62Algebra2_suff, mem_suffBetw_iff]
  exact ⟨fun h y hy x hx ↦ h x hx y hy, fun h x hx y hy ↦ h y hy x hx⟩

/-- `ex62Algebra2` satisfies `(ABT1_g)`. -/
theorem ex62Algebra2_abt1g : ABT1g ex62Algebra2 :=
  abt1g_iff.mpr fun X Y ↦ (ex62Algebra2_suff_comm X Y).le

/-- `ex62Algebra2` satisfies `(ABT2^s)`. -/
theorem ex62Algebra2_abt2s : ABT2s ex62Algebra2 := by
  rw [abt2s_iff]
  intro X Y hY x hx
  rw [ex62Algebra2_poss]
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hY
  refine mem_possBetw_iff.mpr ⟨x, hx, y, hy, ?_⟩
  cases x <;> simp

/-- `ex62Algebra2` satisfies `(ABT0)`. -/
theorem ex62Algebra2_abt0 : ABT0 ex62Algebra2 := ABT2s_imp_ABT0 ex62Algebra2_abt2s

/-- `ex62Algebra2` satisfies `(ABT2)`. -/
theorem ex62Algebra2_abt2 : ABT2 ex62Algebra2 := ABT2s_imp_ABT2 ex62Algebra2_abt2s

/-- `ex62Algebra2` satisfies `(ABT3)`. -/
theorem ex62Algebra2_abt3 : ABT3 ex62Algebra2 := by
  rw [abt3_iff]
  intro X Y v hv
  rw [ex62Algebra2_poss, ex62Algebra2_suff] at hv
  obtain ⟨x, hx, u, ⟨huS, _⟩, _⟩ := mem_possBetw_iff.mp hv
  by_cases hvY : v ∈ Y
  · exact hvY
  · exact False.elim (mem_suffBetw_iff.mp huS x hx v hvY)

/-- `ex62Algebra2` satisfies `(wMIA)`. -/
theorem ex62Algebra2_wMIA : wMIA ex62Algebra2 := by
  rw [wMIA_iff]
  intro X Y hX hY u huS
  rw [ex62Algebra2_suff] at huS
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hX
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hY
  exact False.elim (mem_suffBetw_iff.mp huS x hx y hy)

/-- On atoms `a = {false}` and `b = {true}`, `ex62Algebra2.poss {false} {true} = {false}`. -/
theorem ex62Algebra2_poss_false_true :
    ex62Algebra2.poss {false} {true} = {false} := ex62Algebra2_poss_table.2.2.2.1

/-- On atoms `b = {true}` and `a = {false}`, `ex62Algebra2.poss {true} {false} = Set.univ`. -/
theorem ex62Algebra2_poss_true_false :
    ex62Algebra2.poss {true} {false} = Set.univ := ex62Algebra2_poss_table.2.2.2.2.2.1

/-- `ex62Algebra2.poss {false} {true} ≠ ex62Algebra2.poss {true} {false}`. -/
theorem ex62Algebra2_poss_ne :
    ex62Algebra2.poss {false} {true} ≠ ex62Algebra2.poss {true} {false} := by
  rw [ex62Algebra2_poss_false_true, ex62Algebra2_poss_true_false]
  intro h
  have hmem : true ∈ ({false} : Set Bool) := h.symm ▸ Set.mem_univ true
  exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)

/-- `ex62Algebra2` fails `(ABT1_f)`. -/
theorem ex62Algebra2_not_abt1f : ¬ ABT1f ex62Algebra2 := by
  rw [abt1f_iff]
  intro h
  have hsub : (Set.univ : Set Bool) ⊆ {false} := by
    have htf := h {true} {false}
    rwa [ex62Algebra2_poss_true_false, ex62Algebra2_poss_false_true] at htf
  exact absurd (Set.mem_singleton_iff.mp (hsub (Set.mem_univ true))) (by decide)

/-- `ex62Algebra2` is not a betweenness algebra. -/
theorem ex62Algebra2_not_isBetweennessAlgebra : ¬ IsBetweennessAlgebra ex62Algebra2 :=
  fun h ↦ ex62Algebra2_not_abt1f (isBetweennessAlgebra_iff.mp h).2.1

/-- Mutual independence of `(ABT1_f)` and `(ABT1_g)` in the presence of `(ABT0)`, `(ABT2)`,
`(ABT2^s)`, `(ABT3)`, and `(wMIA)`, witnessed by `ex62Algebra1` and `ex62Algebra2` on
`Set Bool`. -/
theorem ex_ABT1_indep :
    (ABT0 ex62Algebra1 ∧ ABT1f ex62Algebra1 ∧ ¬ ABT1g ex62Algebra1 ∧
      ABT2 ex62Algebra1 ∧ ABT2s ex62Algebra1 ∧ ABT3 ex62Algebra1 ∧ wMIA ex62Algebra1) ∧
    (ABT0 ex62Algebra2 ∧ ¬ ABT1f ex62Algebra2 ∧ ABT1g ex62Algebra2 ∧
      ABT2 ex62Algebra2 ∧ ABT2s ex62Algebra2 ∧ ABT3 ex62Algebra2 ∧ wMIA ex62Algebra2) :=
  ⟨⟨ex62Algebra1_abt0, ex62Algebra1_abt1f, ex62Algebra1_not_abt1g, ex62Algebra1_abt2,
      ex62Algebra1_abt2s, ex62Algebra1_abt3, ex62Algebra1_wMIA⟩,
   ⟨ex62Algebra2_abt0, ex62Algebra2_not_abt1f, ex62Algebra2_abt1g, ex62Algebra2_abt2,
      ex62Algebra2_abt2s, ex62Algebra2_abt3, ex62Algebra2_wMIA⟩⟩

/-! #### Full complex algebras of betweenness, weak betweenness, and strong betweenness frames -/

/-- `fullComplexPS B` is a betweenness algebra if and only if `B` is a betweenness relation. -/
theorem isBetweennessAlgebra_fullComplexPS_iff {U : Type*} (B : U → U → U → Prop) :
    IsBetweennessAlgebra (fullComplexPS B) ↔ IsBetweennessRel B := by
  rw [isBetweennessAlgebra_iff, isBetweennessRel_iff,
    abt0_fullComplexPS_iff, abt1f_fullComplexPS_iff, abt1g_fullComplexPS_iff,
    abt2_fullComplexPS_iff, abt3_fullComplexPS_iff,
    ← bt0_iff_bt0c, ← bt1_iff_bt1cf, ← bt1_iff_bt1cg, ← bt2_iff_bt2c, ← bt3_iff_bt3c]
  exact ⟨fun ⟨h0, h1, _, h2, h3, _⟩ ↦ ⟨h0, h1, h2, h3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, h1, h2, h3, wMIA_fullComplexPS B⟩⟩

/-- `fullComplexPS B` is a weak betweenness algebra if and only if `B` is a weak betweenness
relation. -/
theorem isWeakBetweennessAlgebra_fullComplexPS_iff {U : Type*} (B : U → U → U → Prop) :
    IsWeakBetweennessAlgebra (fullComplexPS B) ↔ IsWeakBetweennessRel B := by
  rw [isWeakBetweennessAlgebra_iff, isWeakBetweennessRel_iff,
    abt0_fullComplexPS_iff, abt1f_fullComplexPS_iff, abt1g_fullComplexPS_iff,
    abt2_fullComplexPS_iff, abtw_fullComplexPS_iff,
    ← bt0_iff_bt0c, ← bt1_iff_bt1cf, ← bt1_iff_bt1cg, ← bt2_iff_bt2c, ← btw_iff_btwc]
  exact ⟨fun ⟨h0, h1, _, h2, hw⟩ ↦ ⟨h0, h1, h2, hw⟩,
    fun ⟨h0, h1, h2, hw⟩ ↦ ⟨h0, h1, h1, h2, hw⟩⟩

/-- `fullComplexPS B` is a strong betweenness algebra if and only if `B` is a strong betweenness
relation. -/
theorem isStrongBetweennessAlgebra_fullComplexPS_iff {U : Type*} (B : U → U → U → Prop) :
    IsStrongBetweennessAlgebra (fullComplexPS B) ↔ IsStrongBetweennessRel B := by
  rw [isStrongBetweennessAlgebra_iff, isStrongBetweennessRel_iff,
    abt1f_fullComplexPS_iff, abt1g_fullComplexPS_iff, abt2s_fullComplexPS_iff,
    abt3_fullComplexPS_iff, ← bt1_iff_bt1cf, ← bt1_iff_bt1cg, ← bt2s_iff_bt2sc, ← bt3_iff_bt3c]
  exact ⟨fun ⟨h1, _, h2s, h3, _⟩ ↦ ⟨h2s.bt0, h1, h2s, h3⟩,
    fun ⟨_, h1, h2s, h3⟩ ↦ ⟨h1, h1, h2s, h3, wMIA_fullComplexPS B⟩⟩

/-- On single-relation full complex algebras `fullComplexPS B`, literal strong betweenness
coincides with strong betweenness of `B` since `(BT1^c_f)` already entails `(BT1)`. -/
theorem isLiteralStrongBetweennessAlgebra_fullComplexPS_iff {U : Type*}
    (B : U → U → U → Prop) :
    IsLiteralStrongBetweennessAlgebra (fullComplexPS B) ↔ IsStrongBetweennessRel B := by
  rw [isLiteralStrongBetweennessAlgebra_iff, isStrongBetweennessRel_iff,
    abt1f_fullComplexPS_iff, abt2s_fullComplexPS_iff, abt3_fullComplexPS_iff,
    ← bt1_iff_bt1cf, ← bt2s_iff_bt2sc, ← bt3_iff_bt3c]
  exact ⟨fun ⟨h1, h2s, h3, _⟩ ↦ ⟨h2s.bt0, h1, h2s, h3⟩,
    fun ⟨_, h1, h2s, h3⟩ ↦ ⟨h1, h2s, h3, wMIA_fullComplexPS B⟩⟩

/-- If `(U, B)` is a betweenness frame, then `fullComplexPS B` is a betweenness algebra. -/
theorem th_full_complex_is_BTA {U : Type*} {B : U → U → U → Prop} (hB : IsBetweennessRel B) :
    IsBetweennessAlgebra (fullComplexPS B) :=
  (isBetweennessAlgebra_fullComplexPS_iff B).mpr hB

/-- If `(U, B)` is a weak betweenness frame, then `fullComplexPS B` is a weak betweenness
algebra. -/
theorem th_full_complex_is_weak_BTA {U : Type*} {B : U → U → U → Prop}
    (hB : IsWeakBetweennessRel B) :
    IsWeakBetweennessAlgebra (fullComplexPS B) :=
  (isWeakBetweennessAlgebra_fullComplexPS_iff B).mpr hB

/-- If `(U, B)` is a strong betweenness frame, then `fullComplexPS B` is a strong betweenness
algebra. -/
theorem th_full_complex_is_strong_BTA {U : Type*} {B : U → U → U → Prop}
    (hB : IsStrongBetweennessRel B) :
    IsStrongBetweennessAlgebra (fullComplexPS B) :=
  (isStrongBetweennessAlgebra_fullComplexPS_iff B).mpr hB

end IndependenceAndComplexBTA

end Papers.arxiv_2309_00159
