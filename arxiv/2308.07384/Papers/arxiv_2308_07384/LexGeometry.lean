module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kira Adaricheva, Arav Agarwal, and Na'ama Nevo, "Representation of convex geometries of convex
dimension 3 by spheres", arXiv:2308.07384, https://arxiv.org/abs/2308.07384. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07384.Preliminaries

import PaperLib.Order.Dimension.Containment.FelsnerFishburnTrotter

/-!
# Lexicographic Convex Geometries and Non-Representability by Spheres (`arXiv:2308.07384`, §3)

This module formalizes Section 3 of Kira Adaricheva, Arav Agarwal, and
Na'ama Nevo, *Representation of convex geometries of convex dimension 3 by spheres*
(`arXiv:2308.07384`, `main.tex`), constructing the cyclic
lexicographic convex geometry `(X, F)` on `Fin n × Fin n × Fin n` and proving **Theorem 3.1**:
there exists a finite convex geometry of exact convex dimension `3` that is not
representable by spheres in any Euclidean space `ℝ^t`.

## Main declarations

- **Cyclic lexicographic linear orders & display-formula note**:
  `Papers.arxiv_2308_07384.lex123LE`, `Papers.arxiv_2308_07384.lex231LE`,
  `Papers.arxiv_2308_07384.lex312LE`, `Papers.arxiv_2308_07384.lex123LinearOrder`,
  `Papers.arxiv_2308_07384.lex231LinearOrder`, `Papers.arxiv_2308_07384.lex312LinearOrder`,
  `Papers.arxiv_2308_07384.lexLinearOrders`, `Papers.arxiv_2308_07384.literalDisplayedLex123`,
  `Papers.arxiv_2308_07384.not_antisymm_literalDisplayedLex123`.
- **Linear geometries `F₁, F₂, F₃`, join `F`, and closure operator `φ`**:
  `Papers.arxiv_2308_07384.lexLinearGeometries`, `Papers.arxiv_2308_07384.lexJoinFamily`,
  `Papers.arxiv_2308_07384.isConvexGeometryFamily_lexJoinFamily`,
  `Papers.arxiv_2308_07384.lexClosureOperator`,
  `Papers.arxiv_2308_07384.isConvexGeometry_lexClosureOperator`,
  `Papers.arxiv_2308_07384.hasConvexDimAtMost_three_lexClosureOperator`.
- **Join-irreducible generators `J(x)` and order isomorphism `Ji(F) ≃o n³`**:
  `Papers.arxiv_2308_07384.lexSingletonClosure`,
  `Papers.arxiv_2308_07384.lexSingletonClosure_eq_iInter`,
  `Papers.arxiv_2308_07384.lexSingletonClosure_mono`,
  `Papers.arxiv_2308_07384.lexSingletonClosure_incomparable`,
  `Papers.arxiv_2308_07384.lexSingletonClosure_subset_iff`,
  `Papers.arxiv_2308_07384.lexSupIrredOrderIso`.
- **Exact convex dimension `cdim = 3` and Theorem 3.1**:
  `Papers.arxiv_2308_07384.convexDim_lexClosureOperator`,
  `Papers.arxiv_2308_07384.isSphereOrder_supIrred_lexClosureOperator_two`,
  `Papers.arxiv_2308_07384.exists_not_representedBySpheres_lexClosureOperator`,
  `Papers.arxiv_2308_07384.exists_convexGeometry_convexDim_three_not_representedBySpheres`,
  `Papers.arxiv_2308_07384.not_polymathPlaneCircleQuestion`.

## Source correspondence

Source: `main.tex` (`arXiv:2308.07384`), Section 3:
- `\label{main}` (`lines 400–402`, proof `lines 510–516`):
  `Papers.arxiv_2308_07384.exists_not_representedBySpheres_lexClosureOperator`,
  `Papers.arxiv_2308_07384.exists_convexGeometry_convexDim_three_not_representedBySpheres`,
  `Papers.arxiv_2308_07384.not_polymathPlaneCircleQuestion`.
- `123`-, `231`-, and `312`-lex-ordering definitions (`lines 412–442`) and `2³` chain diagram
  (`lines 444–474`): `Papers.arxiv_2308_07384.lex123LE`, `Papers.arxiv_2308_07384.lex231LE`,
  `Papers.arxiv_2308_07384.lex312LE`, `Papers.arxiv_2308_07384.lex123LinearOrder`,
  `Papers.arxiv_2308_07384.lex231LinearOrder`, `Papers.arxiv_2308_07384.lex312LinearOrder`,
  `Papers.arxiv_2308_07384.lex123_fin_two_chain`.
- Linear geometries `(X, F₁), (X, F₂), (X, F₃)` and join `(X, F)` (`lines 476–486`):
  `Papers.arxiv_2308_07384.lexLinearGeometries`, `Papers.arxiv_2308_07384.lexJoinFamily`,
  `Papers.arxiv_2308_07384.lexClosureOperator`,
  `Papers.arxiv_2308_07384.lexSingletonClosure_eq_iInter`.
- `\label{prop:isom1}` (`lines 488–495`): `Papers.arxiv_2308_07384.lexSingletonClosure_mono`.
- `\label{prop:isom2}` (`lines 497–506`):
  `Papers.arxiv_2308_07384.lexSingletonClosure_incomparable`,
  `Papers.arxiv_2308_07384.lexSingletonClosure_subset_iff`,
  `Papers.arxiv_2308_07384.lexSupIrredOrderIso`.

## Formalization notes

In `arXiv:2308.07384`, the displayed formulas in the `123`-, `231`-, and `312`-lexicographic
order definitions (`lines 415–417`, `427–429`, `437–439`) write weak inequalities `\leq` in the
first two disjuncts (e.g. `x₁ ≤ y₁ OR x₁ = y₁, x₂ ≤ y₂ OR ...`) instead of strict `<`, whereas the
immediately following prose (`lines 419`, `444–473`) and proof of Proposition 3.7 (`line 503`)
specify standard lexicographic tie-breaking. Taking `\leq` literally violates antisymmetry on
`Fin 2 × Fin 2 × Fin 2` (`Papers.arxiv_2308_07384.not_antisymm_literalDisplayedLex123`); see
`Papers/arxiv_2308_07384/README.md` (`## Formalization Notes`).
-/

public section

open Function Set PaperLib

namespace Papers.arxiv_2308_07384

/-! ### Cyclic Lexicographic Orders on `Fin n × Fin n × Fin n` -/

section LexOrders

/-- Abbreviation for the base set `X = Fin n × Fin n × Fin n` (`{0, ..., n - 1}³`) equipped with
its canonical coordinatewise partial order. -/
abbrev CubePoset (n : ℕ) : Type :=
  Fin n × Fin n × Fin n

/-- The `123`-lexicographic relation `x ≼₁ y` on `Fin n × Fin n × Fin n`, comparing coordinate `1`,
then `2`, then `3`. -/
def lex123LE {n : ℕ} (x y : CubePoset n) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1) ∨ (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≤ y.2.2)

/-- The `231`-lexicographic relation `x ≼₂ y` on `Fin n × Fin n × Fin n`, comparing coordinate `2`,
then `3`, then `1`. -/
def lex231LE {n : ℕ} (x y : CubePoset n) : Prop :=
  x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2) ∨
    (x.2.1 = y.2.1 ∧ x.2.2 = y.2.2 ∧ x.1 ≤ y.1)

/-- The `312`-lexicographic relation `x ≼₃ y` on `Fin n × Fin n × Fin n`, comparing coordinate `3`,
then `1`, then `2`. -/
def lex312LE {n : ℕ} (x y : CubePoset n) : Prop :=
  x.2.2 < y.2.2 ∨ (x.2.2 = y.2.2 ∧ x.1 < y.1) ∨
    (x.2.2 = y.2.2 ∧ x.1 = y.1 ∧ x.2.1 ≤ y.2.1)

/-- Literal displayed candidate relation for `123`-lexicographic comparison in which weak
inequalities `≤` appear in the first two tie-breaking clauses in place of strict `<`. -/
def literalDisplayedLex123 {n : ℕ} (x y : CubePoset n) : Prop :=
  x.1 ≤ y.1 ∨ (x.1 = y.1 ∧ x.2.1 ≤ y.2.1) ∨ (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≤ y.2.2)

/-- Counterexample on `Fin 2 × Fin 2 × Fin 2` (`(0, 1, 0)` vs `(0, 0, 1)`) showing that
`Papers.arxiv_2308_07384.literalDisplayedLex123` is not antisymmetric and therefore does not
define a partial order. -/
theorem not_antisymm_literalDisplayedLex123 :
    ¬ ∀ x y : CubePoset 2, literalDisplayedLex123 x y → literalDisplayedLex123 y x → x = y := by
  intro hanti
  let x : CubePoset 2 := (0, 1, 0)
  let y : CubePoset 2 := (0, 0, 1)
  have hxy : literalDisplayedLex123 x y := Or.inl (by decide)
  have hyx : literalDisplayedLex123 y x := Or.inl (by decide)
  have hEq : x = y := hanti x y hxy hyx
  have hne : x ≠ y := by decide
  exact hne hEq

private def cubeKey123 {n : ℕ} (x : CubePoset n) : ℕ :=
  (x.1 : ℕ) * (n * n) + (x.2.1 : ℕ) * n + (x.2.2 : ℕ)

private def cubeKey231 {n : ℕ} (x : CubePoset n) : ℕ :=
  (x.2.1 : ℕ) * (n * n) + (x.2.2 : ℕ) * n + (x.1 : ℕ)

private def cubeKey312 {n : ℕ} (x : CubePoset n) : ℕ :=
  (x.2.2 : ℕ) * (n * n) + (x.1 : ℕ) * n + (x.2.1 : ℕ)

private theorem lex_triple_iff_nat_key {n a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (ha₂ : a₂ < n) (ha₃ : a₃ < n) (hb₂ : b₂ < n) (hb₃ : b₃ < n) :
    (a₁ < b₁ ∨ (a₁ = b₁ ∧ a₂ < b₂) ∨ (a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ ≤ b₃)) ↔
      a₁ * (n * n) + a₂ * n + a₃ ≤ b₁ * (n * n) + b₂ * n + b₃ := by
  constructor
  · rintro (h1 | ⟨rfl, h2⟩ | ⟨rfl, rfl, h3⟩)
    · have hstep1 : (a₁ + 1) * (n * n) ≤ b₁ * (n * n) :=
        Nat.mul_le_mul_right (n * n) h1
      have hstep2 : a₂ * n + a₃ < n * n := by
        have hle2 : a₂ + 1 ≤ n := ha₂
        nlinarith
      nlinarith
    · have hstep2 : (a₂ + 1) * n ≤ b₂ * n := Nat.mul_le_mul_right n h2
      nlinarith
    · omega
  · intro hle
    rcases lt_trichotomy a₁ b₁ with h1 | rfl | h1
    · exact Or.inl h1
    · rcases lt_trichotomy a₂ b₂ with h2 | rfl | h2
      · exact Or.inr (Or.inl ⟨rfl, h2⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)
      · exfalso
        have hstep2 : (b₂ + 1) * n ≤ a₂ * n := Nat.mul_le_mul_right n h2
        nlinarith
    · exfalso
      have hstep1 : (b₁ + 1) * (n * n) ≤ a₁ * (n * n) := Nat.mul_le_mul_right (n * n) h1
      have hstep2 : b₂ * n + b₃ < n * n := by
        have hle2 : b₂ + 1 ≤ n := hb₂
        nlinarith
      nlinarith

private theorem lex123LE_iff_cubeKey123 {n : ℕ} (x y : CubePoset n) :
    lex123LE x y ↔ cubeKey123 x ≤ cubeKey123 y := by
  dsimp only [lex123LE, cubeKey123]
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
  exact lex_triple_iff_nat_key x.2.1.isLt x.2.2.isLt y.2.1.isLt y.2.2.isLt

private theorem lex231LE_iff_cubeKey231 {n : ℕ} (x y : CubePoset n) :
    lex231LE x y ↔ cubeKey231 x ≤ cubeKey231 y := by
  dsimp only [lex231LE, cubeKey231]
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
  exact lex_triple_iff_nat_key x.2.2.isLt x.1.isLt y.2.2.isLt y.1.isLt

private theorem lex312LE_iff_cubeKey312 {n : ℕ} (x y : CubePoset n) :
    lex312LE x y ↔ cubeKey312 x ≤ cubeKey312 y := by
  dsimp only [lex312LE, cubeKey312]
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
  exact lex_triple_iff_nat_key x.1.isLt x.2.1.isLt y.1.isLt y.2.1.isLt

private theorem cubeKey123_injective (n : ℕ) : Injective (cubeKey123 (n := n)) := by
  intro x y hEq
  have hxy : lex123LE x y := (lex123LE_iff_cubeKey123 x y).mpr hEq.le
  have hyx : lex123LE y x := (lex123LE_iff_cubeKey123 y x).mpr hEq.ge
  rcases hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exfalso
    rcases hyx with g1 | ⟨g1, _⟩ | ⟨g1, _, _⟩
    · exact lt_asymm h1 g1
    · exact h1.ne g1.symm
    · exact h1.ne g1.symm
  · exfalso
    rcases hyx with g1 | ⟨_, g2⟩ | ⟨_, g2, _⟩
    · exact g1.ne h1.symm
    · exact lt_asymm h2 g2
    · exact h2.ne g2.symm
  · rcases hyx with g1 | ⟨_, g2⟩ | ⟨_, _, g3⟩
    · exact False.elim (g1.ne h1.symm)
    · exact False.elim (g2.ne h2.symm)
    · exact Prod.ext h1 (Prod.ext h2 (le_antisymm h3 g3))

private theorem cubeKey231_injective (n : ℕ) : Injective (cubeKey231 (n := n)) := by
  intro x y hEq
  let rot (z : CubePoset n) : CubePoset n := (z.2.1, z.2.2, z.1)
  have hkey : cubeKey123 (rot x) = cubeKey123 (rot y) := hEq
  have hrot := cubeKey123_injective n hkey
  rcases x with ⟨x₁, x₂, x₃⟩
  rcases y with ⟨y₁, y₂, y₃⟩
  dsimp [rot] at hrot
  injection hrot with h2 hrest
  injection hrest with h3 h1
  exact Prod.ext h1 (Prod.ext h2 h3)

private theorem cubeKey312_injective (n : ℕ) : Injective (cubeKey312 (n := n)) := by
  intro x y hEq
  let rot (z : CubePoset n) : CubePoset n := (z.2.2, z.1, z.2.1)
  have hkey : cubeKey123 (rot x) = cubeKey123 (rot y) := hEq
  have hrot := cubeKey123_injective n hkey
  rcases x with ⟨x₁, x₂, x₃⟩
  rcases y with ⟨y₁, y₂, y₃⟩
  dsimp [rot] at hrot
  injection hrot with h3 hrest
  injection hrest with h1 h2
  exact Prod.ext h1 (Prod.ext h2 h3)

@[instance_reducible]
private noncomputable def mkCubeLinearOrder {n : ℕ} (rel : CubePoset n → CubePoset n → Prop)
    (hrefl : ∀ x, rel x x) (htrans : ∀ x y z, rel x y → rel y z → rel x z)
    (hanti : ∀ x y, rel x y → rel y x → x = y)
    (htot : ∀ x y, rel x y ∨ rel y x) : LinearOrder (CubePoset n) :=
  let decLE : DecidableRel rel := fun x y ↦ Classical.propDecidable (rel x y)
  let ltRel : CubePoset n → CubePoset n → Prop := fun x y ↦ rel x y ∧ ¬ rel y x
  let decLT : DecidableRel ltRel := fun x y ↦ Classical.propDecidable (ltRel x y)
  let decEq : DecidableEq (CubePoset n) := inferInstance
  { le := rel
    lt := ltRel
    le_refl := hrefl
    le_trans := htrans
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
    le_antisymm := hanti
    le_total := htot
    toDecidableLE := decLE
    toDecidableEq := decEq
    toDecidableLT := decLT
    min := fun a b ↦ @ite _ (rel a b) (decLE a b) a b
    max := fun a b ↦ @ite _ (rel a b) (decLE a b) b a
    min_def := fun _ _ ↦ rfl
    max_def := fun _ _ ↦ rfl
    compare := fun a b ↦
      @ite _ (ltRel a b) (decLT a b) Ordering.lt
        (@ite _ (a = b) (decEq a b) Ordering.eq Ordering.gt)
    compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

/-- The `123`-lexicographic `LinearOrder` on `Fin n × Fin n × Fin n`. -/
@[instance_reducible]
noncomputable def lex123LinearOrder (n : ℕ) : LinearOrder (CubePoset n) :=
  mkCubeLinearOrder lex123LE
    (fun x ↦ (lex123LE_iff_cubeKey123 x x).mpr le_rfl)
    (fun x y z hxy hyz ↦
      (lex123LE_iff_cubeKey123 x z).mpr
        (((lex123LE_iff_cubeKey123 x y).mp hxy).trans ((lex123LE_iff_cubeKey123 y z).mp hyz)))
    (fun x y hxy hyx ↦
      cubeKey123_injective n
        (le_antisymm ((lex123LE_iff_cubeKey123 x y).mp hxy)
          ((lex123LE_iff_cubeKey123 y x).mp hyx)))
    (fun x y ↦
      (le_total (cubeKey123 x) (cubeKey123 y)).imp (lex123LE_iff_cubeKey123 x y).mpr
        (lex123LE_iff_cubeKey123 y x).mpr)

@[simp]
theorem lex123LinearOrder_le_iff {n : ℕ} {x y : CubePoset n} :
    @LE.le (CubePoset n) (lex123LinearOrder n).toLE x y ↔ lex123LE x y := by
  rfl

theorem lex123LinearOrder_lt_iff {n : ℕ} {x y : CubePoset n} :
    @LT.lt (CubePoset n) (lex123LinearOrder n).toLT x y ↔ lex123LE x y ∧ ¬ lex123LE y x := by
  rfl

/-- The `231`-lexicographic `LinearOrder` on `Fin n × Fin n × Fin n`. -/
@[instance_reducible]
noncomputable def lex231LinearOrder (n : ℕ) : LinearOrder (CubePoset n) :=
  mkCubeLinearOrder lex231LE
    (fun x ↦ (lex231LE_iff_cubeKey231 x x).mpr le_rfl)
    (fun x y z hxy hyz ↦
      (lex231LE_iff_cubeKey231 x z).mpr
        (((lex231LE_iff_cubeKey231 x y).mp hxy).trans ((lex231LE_iff_cubeKey231 y z).mp hyz)))
    (fun x y hxy hyx ↦
      cubeKey231_injective n
        (le_antisymm ((lex231LE_iff_cubeKey231 x y).mp hxy)
          ((lex231LE_iff_cubeKey231 y x).mp hyx)))
    (fun x y ↦
      (le_total (cubeKey231 x) (cubeKey231 y)).imp (lex231LE_iff_cubeKey231 x y).mpr
        (lex231LE_iff_cubeKey231 y x).mpr)

@[simp]
theorem lex231LinearOrder_le_iff {n : ℕ} {x y : CubePoset n} :
    @LE.le (CubePoset n) (lex231LinearOrder n).toLE x y ↔ lex231LE x y := by
  rfl

/-- The `312`-lexicographic `LinearOrder` on `Fin n × Fin n × Fin n`. -/
@[instance_reducible]
noncomputable def lex312LinearOrder (n : ℕ) : LinearOrder (CubePoset n) :=
  mkCubeLinearOrder lex312LE
    (fun x ↦ (lex312LE_iff_cubeKey312 x x).mpr le_rfl)
    (fun x y z hxy hyz ↦
      (lex312LE_iff_cubeKey312 x z).mpr
        (((lex312LE_iff_cubeKey312 x y).mp hxy).trans ((lex312LE_iff_cubeKey312 y z).mp hyz)))
    (fun x y hxy hyx ↦
      cubeKey312_injective n
        (le_antisymm ((lex312LE_iff_cubeKey312 x y).mp hxy)
          ((lex312LE_iff_cubeKey312 y x).mp hyx)))
    (fun x y ↦
      (le_total (cubeKey312 x) (cubeKey312 y)).imp (lex312LE_iff_cubeKey312 x y).mpr
        (lex312LE_iff_cubeKey312 y x).mpr)

@[simp]
theorem lex312LinearOrder_le_iff {n : ℕ} {x y : CubePoset n} :
    @LE.le (CubePoset n) (lex312LinearOrder n).toLE x y ↔ lex312LE x y := by
  rfl

/-- Verification of the explicit 8-element `123`-lexicographic chain on `CubePoset 2`:
`(0,0,0) ≺₁ (0,0,1) ≺₁ (0,1,0) ≺₁ (0,1,1) ≺₁ (1,0,0) ≺₁ (1,0,1) ≺₁ (1,1,0) ≺₁ (1,1,1)`. -/
theorem lex123_fin_two_chain :
    @LT.lt (CubePoset 2) (lex123LinearOrder 2).toLT (0, 0, 0) (0, 0, 1) ∧
      @LT.lt (CubePoset 2) (lex123LinearOrder 2).toLT (0, 0, 1) (0, 1, 0) ∧
      @LT.lt (CubePoset 2) (lex123LinearOrder 2).toLT (0, 1, 0) (0, 1, 1) ∧
      @LT.lt (CubePoset 2) (lex123LinearOrder 2).toLT (0, 1, 1) (1, 0, 0) ∧
      @LT.lt (CubePoset 2) (lex123LinearOrder 2).toLT (1, 0, 0) (1, 0, 1) ∧
      @LT.lt (CubePoset 2) (lex123LinearOrder 2).toLT (1, 0, 1) (1, 1, 0) ∧
      @LT.lt (CubePoset 2) (lex123LinearOrder 2).toLT (1, 1, 0) (1, 1, 1) := by
  simp only [lex123LinearOrder_lt_iff, lex123LE_iff_cubeKey123]
  decide

/-- The `Fin 3`-indexed triple `(≼₁, ≼₂, ≼₃)` of cyclic lexicographic linear orders on
`Fin n × Fin n × Fin n`. -/
@[instance_reducible]
noncomputable def lexLinearOrders (n : ℕ) : Fin 3 → LinearOrder (CubePoset n) := fun i ↦
  if (i : ℕ) = 0 then lex123LinearOrder n
  else if (i : ℕ) = 1 then lex231LinearOrder n
  else lex312LinearOrder n

@[simp]
theorem lexLinearOrders_zero (n : ℕ) : lexLinearOrders n 0 = lex123LinearOrder n := by
  rfl

@[simp]
theorem lexLinearOrders_one (n : ℕ) : lexLinearOrders n 1 = lex231LinearOrder n := by
  rfl

@[simp]
theorem lexLinearOrders_two (n : ℕ) : lexLinearOrders n 2 = lex312LinearOrder n := by
  rfl

/-- Each of `≼₁, ≼₂, ≼₃` is a linear extension of the coordinatewise order on `CubePoset n`, and
their intersection recovers the coordinatewise order (`x ≤ y ↔ ∀ i, x ≼_i y`). -/
theorem cubePoset_le_iff_forall_lexLinearOrders {n : ℕ} {x y : CubePoset n} :
    x ≤ y ↔ ∀ i : Fin 3, @LE.le (CubePoset n) (lexLinearOrders n i).toLE x y := by
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    match i with
    | 0 =>
      rw [lexLinearOrders_zero, lex123LinearOrder_le_iff]
      rcases lt_or_eq_of_le h1 with h1lt | h1eq
      · exact Or.inl h1lt
      · rcases lt_or_eq_of_le h2 with h2lt | h2eq
        · exact Or.inr (Or.inl ⟨h1eq, h2lt⟩)
        · exact Or.inr (Or.inr ⟨h1eq, h2eq, h3⟩)
    | 1 =>
      rw [lexLinearOrders_one, lex231LinearOrder_le_iff]
      rcases lt_or_eq_of_le h2 with h2lt | h2eq
      · exact Or.inl h2lt
      · rcases lt_or_eq_of_le h3 with h3lt | h3eq
        · exact Or.inr (Or.inl ⟨h2eq, h3lt⟩)
        · exact Or.inr (Or.inr ⟨h2eq, h3eq, h1⟩)
    | 2 =>
      rw [lexLinearOrders_two, lex312LinearOrder_le_iff]
      rcases lt_or_eq_of_le h3 with h3lt | h3eq
      · exact Or.inl h3lt
      · rcases lt_or_eq_of_le h1 with h1lt | h1eq
        · exact Or.inr (Or.inl ⟨h3eq, h1lt⟩)
        · exact Or.inr (Or.inr ⟨h3eq, h1eq, h2⟩)
  · intro hall
    have h0 : lex123LE x y := by simpa using hall 0
    have h1 : lex231LE x y := by simpa using hall 1
    have h2 : lex312LE x y := by simpa using hall 2
    have hx1 : x.1 ≤ y.1 := by
      rcases h0 with h | ⟨h, _⟩ | ⟨h, _, _⟩
      · exact h.le
      · exact h.le
      · exact h.le
    have hx2 : x.2.1 ≤ y.2.1 := by
      rcases h1 with h | ⟨h, _⟩ | ⟨h, _, _⟩
      · exact h.le
      · exact h.le
      · exact h.le
    have hx3 : x.2.2 ≤ y.2.2 := by
      rcases h2 with h | ⟨h, _⟩ | ⟨h, _, _⟩
      · exact h.le
      · exact h.le
      · exact h.le
    exact ⟨hx1, hx2, hx3⟩

end LexOrders

/-! ### Linear Geometries `F₁, F₂, F₃`, Join Geometry `F`, and Singleton Closures `J(x)` -/

section LexConvexGeometry

/-- The three generating monotone (linear) convex geometries `F₁, F₂, F₃` on `CubePoset n` induced
by `≼₁, ≼₂, ≼₃`. -/
noncomputable def lexLinearGeometries (n : ℕ) (i : Fin 3) : Set (Set (CubePoset n)) :=
  Set.linearOrderLowerSetFamily (lexLinearOrders n i)

/-- Each `lexLinearGeometries n i` is a monotone convex geometry on `CubePoset n`. -/
theorem isMonotoneConvexGeometry_lexLinearGeometries (n : ℕ) (i : Fin 3) :
    Set.IsMonotoneConvexGeometry (lexLinearGeometries n i) :=
  Set.isMonotoneConvexGeometry_linearOrderLowerSetFamily (lexLinearOrders n i)

/-- The join closure space `F = F₁ ∨ F₂ ∨ F₃` on `CubePoset n`. -/
noncomputable def lexJoinFamily (n : ℕ) : Set (Set (CubePoset n)) :=
  Set.closureJoinFam (lexLinearGeometries n)

/-- `lexJoinFamily n` is a closure space on `CubePoset n`. -/
theorem isClosureSpace_lexJoinFamily (n : ℕ) : Set.IsClosureSpace (lexJoinFamily n) :=
  Set.isClosureSpace_closureJoinFam fun i ↦
    (isMonotoneConvexGeometry_lexLinearGeometries n i).isMonotoneClosureSpace.1

/-- `lexJoinFamily n` is a convex geometry on `CubePoset n`. -/
theorem isConvexGeometryFamily_lexJoinFamily (n : ℕ) :
    Set.IsConvexGeometryFamily (lexJoinFamily n) :=
  Set.IsConvexGeometryFamily.closureJoinFam fun i ↦
    (isMonotoneConvexGeometry_lexLinearGeometries n i).1

/-- The bundled `ClosureOperator` associated to `(CubePoset n, lexJoinFamily n)`. -/
noncomputable def lexClosureOperator (n : ℕ) : ClosureOperator (Set (CubePoset n)) :=
  (isClosureSpace_lexJoinFamily n).closureOperator

@[simp]
theorem closedSetFamily_lexClosureOperator (n : ℕ) :
    (lexClosureOperator n).closedSetFamily = lexJoinFamily n :=
  ClosureOperator.closedSetFamily_closureOperator (isClosureSpace_lexJoinFamily n)

/-- `lexClosureOperator n` is an anti-exchange convex geometry operator on `CubePoset n`. -/
theorem isConvexGeometry_lexClosureOperator (n : ℕ) :
    (lexClosureOperator n).IsConvexGeometry := by
  rw [ClosureOperator.isConvexGeometry_iff_isConvexGeometryFamily,
    closedSetFamily_lexClosureOperator]
  exact isConvexGeometryFamily_lexJoinFamily n

/-- By construction as a join of three linear geometries, `lexClosureOperator n` has convex
dimension at most `3` (`cdim ≤ 3`). -/
theorem hasConvexDimAtMost_three_lexClosureOperator (n : ℕ) :
    (lexClosureOperator n).HasConvexDimAtMost 3 :=
  ⟨lexLinearGeometries n, isMonotoneConvexGeometry_lexLinearGeometries n,
    closedSetFamily_lexClosureOperator n⟩

/-- Upper bound `(lexClosureOperator n).convexDim ≤ 3`. -/
theorem convexDim_lexClosureOperator_le_three (n : ℕ) :
    (lexClosureOperator n).convexDim ≤ 3 :=
  ((isConvexGeometry_lexClosureOperator n).convexDim_le_iff).mpr
    (hasConvexDimAtMost_three_lexClosureOperator n)

/-- Explicit action of `lexClosureOperator n`: for every `Y : Set (CubePoset n)`,
`lexClosureOperator n Y = ⋂ i : Fin 3, {z | ∃ y ∈ Y, z ≼_i y}`. -/
theorem lexClosureOperator_apply (n : ℕ) (Y : Set (CubePoset n)) :
    lexClosureOperator n Y =
      ⋂ i : Fin 3,
        {z : CubePoset n | ∃ y ∈ Y, @LE.le (CubePoset n) (lexLinearOrders n i).toLE z y} := by
  dsimp only [lexClosureOperator]
  rw [Set.IsClosureSpace.coe_closureOperator, lexJoinFamily,
    Set.convexityHull_closureJoinFam fun i ↦
      (isMonotoneConvexGeometry_lexLinearGeometries n i).isMonotoneClosureSpace.1]
  refine iInter_congr fun i ↦ ?_
  rw [lexLinearGeometries]
  exact Set.convexityHull_linearOrderLowerSetFamily (lexLinearOrders n i) Y

/-- The join-irreducible convex set `J(x) = lexClosureOperator n {x}` generated by
`x ∈ CubePoset n`. -/
noncomputable def lexSingletonClosure {n : ℕ} (x : CubePoset n) : Set (CubePoset n) :=
  lexClosureOperator n {x}

/-- **Intersection Formula for `J(x)`**: `J(x)` equals the intersection over `i ∈ {1, 2, 3}` of the
minimal convex sets `{y ∈ X | y ≼_i x}` containing `x` in each of the three generating linear
geometries. -/
theorem lexSingletonClosure_eq_iInter {n : ℕ} (x : CubePoset n) :
    lexSingletonClosure x =
      ⋂ i : Fin 3,
        Set.convexityHull (lexLinearGeometries n i) {x} ∧
    (∀ i : Fin 3,
      Set.convexityHull (lexLinearGeometries n i) {x} =
        {y : CubePoset n | @LE.le (CubePoset n) (lexLinearOrders n i).toLE y x}) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · dsimp only [lexSingletonClosure, lexClosureOperator]
    rw [Set.IsClosureSpace.coe_closureOperator, lexJoinFamily]
    exact Set.convexityHull_closureJoinFam
      (fun i ↦ (isMonotoneConvexGeometry_lexLinearGeometries n i).isMonotoneClosureSpace.1) {x}
  · rw [lexLinearGeometries, Set.convexityHull_linearOrderLowerSetFamily]
    ext y
    simp

/-- Membership in `J(x)` coincides with the coordinatewise order `y ≤ x` on `CubePoset n`:
`y ∈ J(x) ↔ y ≤ x`. -/
@[simp]
theorem mem_lexSingletonClosure_iff {n : ℕ} {x y : CubePoset n} :
    y ∈ lexSingletonClosure x ↔ y ≤ x := by
  rw [lexSingletonClosure, lexClosureOperator_apply, mem_iInter]
  simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
  exact cubePoset_le_iff_forall_lexLinearOrders.symm

/-- **Order Preservation of `J`**: if `x ≤ y` in `CubePoset n`, then `J(x) ⊆ J(y)`. -/
theorem lexSingletonClosure_mono {n : ℕ} {x y : CubePoset n} (hxy : x ≤ y) :
    lexSingletonClosure x ⊆ lexSingletonClosure y := by
  intro z hz
  rw [mem_lexSingletonClosure_iff] at hz ⊢
  exact hz.trans hxy

/-- **Incomparability Preservation of `J`**: if `x` and `y` are incomparable in `CubePoset n`
(`¬ x ≤ y` and `¬ y ≤ x`), then `J(x)` and `J(y)` are incomparable under set inclusion
(`¬ J(x) ⊆ J(y)` and `¬ J(y) ⊆ J(x)`). -/
theorem lexSingletonClosure_incomparable {n : ℕ} {x y : CubePoset n}
    (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    ¬ lexSingletonClosure x ⊆ lexSingletonClosure y ∧
      ¬ lexSingletonClosure y ⊆ lexSingletonClosure x := by
  have hx_mem : x ∈ lexSingletonClosure x := mem_lexSingletonClosure_iff.mpr le_rfl
  have hy_mem : y ∈ lexSingletonClosure y := mem_lexSingletonClosure_iff.mpr le_rfl
  exact ⟨fun hsub ↦ hxy (mem_lexSingletonClosure_iff.mp (hsub hx_mem)),
    fun hsub ↦ hyx (mem_lexSingletonClosure_iff.mp (hsub hy_mem))⟩

/-- Two-sided order reflection of `J`: `J(x) ⊆ J(y) ↔ x ≤ y`. -/
@[simp]
theorem lexSingletonClosure_subset_iff {n : ℕ} {x y : CubePoset n} :
    lexSingletonClosure x ⊆ lexSingletonClosure y ↔ x ≤ y := by
  refine ⟨fun hsub ↦ ?_, lexSingletonClosure_mono⟩
  exact mem_lexSingletonClosure_iff.mp (hsub (mem_lexSingletonClosure_iff.mpr le_rfl))

/-- **Poset Isomorphism `n³ ≃o Ji(F)`**: the map `x ↦ (lexClosureOperator n).toCloseds {x}` is an
order isomorphism between `CubePoset n` (`Fin n × Fin n × Fin n`) and the poset
`{S : (lexClosureOperator n).Closeds // SupIrred S}` of join-irreducible closed sets of `F`. -/
noncomputable def lexSupIrredOrderIso (n : ℕ) :
    CubePoset n ≃o {S : (lexClosureOperator n).Closeds // SupIrred S} :=
  OrderIso.ofRelIsoLT
    { toEquiv := (isConvexGeometry_lexClosureOperator n).equivSupIrredCloseds
      map_rel_iff' := @fun x y ↦ by
        have hle : ∀ a b : CubePoset n,
            (isConvexGeometry_lexClosureOperator n).equivSupIrredCloseds a ≤
              (isConvexGeometry_lexClosureOperator n).equivSupIrredCloseds b ↔ a ≤ b := by
          intro a b
          change ((isConvexGeometry_lexClosureOperator n).equivSupIrredCloseds a :
            (lexClosureOperator n).Closeds) ≤
              ((isConvexGeometry_lexClosureOperator n).equivSupIrredCloseds b :
                (lexClosureOperator n).Closeds) ↔ a ≤ b
          rw [ClosureOperator.IsConvexGeometry.coe_equivSupIrredCloseds_apply,
            ClosureOperator.IsConvexGeometry.coe_equivSupIrredCloseds_apply,
            ClosureOperator.toCloseds_singleton_le_iff]
          exact mem_lexSingletonClosure_iff
        rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle x y, hle y x] }

/-- For every `n ≥ 2`, the cyclic lexicographic convex geometry `lexClosureOperator n` has **exact
convex dimension `3`** (`(lexClosureOperator n).convexDim = 3`), proved unconditionally under
standard Lean axioms via `3 = posetDim(n³) = posetDim(Ji(F)) ≤ cdim(F) ≤ 3`. -/
theorem convexDim_lexClosureOperator {n : ℕ} (hn : 2 ≤ n) :
    (lexClosureOperator n).convexDim = 3 := by
  have hle3 : (lexClosureOperator n).convexDim ≤ 3 := convexDim_lexClosureOperator_le_three n
  have hge3 : 3 ≤ (lexClosureOperator n).convexDim := by
    have hdim_cube : Order.posetDim (CubePoset n) = 3 := Order.posetDim_fin_prod_three hn
    have hdim_ji :
        Order.posetDim {S : (lexClosureOperator n).Closeds // SupIrred S} = 3 := by
      rw [← (lexSupIrredOrderIso n).posetDim_eq, hdim_cube]
    rw [← hdim_ji]
    exact (isConvexGeometry_lexClosureOperator n).posetDim_supIrred_le_convexDim
  omega

/-- For `n = 2`, the join-irreducible poset `Ji(F)` of the 8-element geometry
`lexClosureOperator 2` (`cdim = 3`) is a sphere order in `ℝ³`, demonstrating that failure of the
sphere-order property on `Ji(F)` occurs only for `n ≥ 3`. -/
theorem isSphereOrder_supIrred_lexClosureOperator_two :
    Order.IsSphereOrderIn 3 {S : (lexClosureOperator 2).Closeds // SupIrred S} :=
  (PaperLib.OrderIso.isSphereOrderIn_iff (lexSupIrredOrderIso 2)).mp
    Order.isSphereOrderIn_three_fin_two_prod

/-- **Non-Representability of Large Lexicographic Convex Geometries by Spheres**: there exists an
integer `n₀ ≥ 3` such that for every `n ≥ n₀`, the finite convex geometry
`(CubePoset n, lexClosureOperator n)` has exact convex dimension `3` and is not representable by
spheres in any Euclidean space `ℝ^t` (`t ≥ 1`). -/
theorem exists_not_representedBySpheres_lexClosureOperator :
    ∃ n₀ ≥ 3, ∀ n ≥ n₀,
      (lexClosureOperator n).IsConvexGeometry ∧
      (lexClosureOperator n).convexDim = 3 ∧
      ¬ (lexClosureOperator n).IsRepresentedBySpheres := by
  obtain ⟨n₀, hn₀3, hn₀⟩ := Order.exists_three_le_not_isSphereOrder_fin_prod_three
  refine ⟨n₀, hn₀3, fun n hn ↦ ⟨isConvexGeometry_lexClosureOperator n,
    convexDim_lexClosureOperator (by omega), fun hrep ↦ ?_⟩⟩
  have hji : Order.IsSphereOrder {S : (lexClosureOperator n).Closeds // SupIrred S} :=
    (isConvexGeometry_lexClosureOperator n).isSphereOrder_supIrred_of_spheres hrep
  have hcube : Order.IsSphereOrder (CubePoset n) :=
    (PaperLib.OrderIso.isSphereOrder_iff (lexSupIrredOrderIso n)).mpr hji
  exact hn₀ n hn hcube

/-- **Existence of a Convex Geometry of Convex Dimension `3` Not Representable by Spheres**
(Adaricheva, Agarwal, and Nevo, 2023): there exists a finite convex geometry `(X, φ)` with exact
convex dimension `cdim = 3` that is not representable by spheres in any Euclidean space `ℝ^t`
(`∀ t, ¬ φ.IsRepresentedBySpheresIn t`). -/
theorem exists_convexGeometry_convexDim_three_not_representedBySpheres :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (φ : ClosureOperator (Set X)),
      φ.IsConvexGeometry ∧ φ.convexDim = 3 ∧
      ¬ φ.IsRepresentedBySpheres ∧ ∀ t : ℕ, ¬ φ.IsRepresentedBySpheresIn t := by
  obtain ⟨n₀, hn₀3, hn₀⟩ := exists_not_representedBySpheres_lexClosureOperator
  obtain ⟨hCG, hcdim, hnot⟩ := hn₀ n₀ le_rfl
  have hne : Nonempty (CubePoset n₀) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hnt : Nontrivial (CubePoset n₀) :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩),
      (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩),
      fun h ↦ by
        have h1 : (0 : ℕ) = 1 := congrArg (fun p : CubePoset n₀ ↦ (p.1 : ℕ)) h
        omega⟩
  refine ⟨CubePoset n₀, inferInstance, hne, lexClosureOperator n₀, hCG, hcdim, hnot, fun t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact ClosureOperator.not_isRepresentedBySpheresIn_zero (lexClosureOperator n₀) ht
  · exact hnot ⟨t, ht_pos, ht⟩

/-- **Negative Resolution of the Polymath REU-2020 Question**: not every finite convex geometry of
convex dimension `3` is representable by circles in the plane `ℝ²`. -/
theorem not_polymathPlaneCircleQuestion : ¬ PolymathPlaneCircleQuestion := by
  intro hQ
  obtain ⟨X, hFin, _, φ, hCG, hcdim, _, hnotAll⟩ :=
    exists_convexGeometry_convexDim_three_not_representedBySpheres
  exact hnotAll 2 (hQ X hFin φ hCG hcdim)

end LexConvexGeometry

end Papers.arxiv_2308_07384
