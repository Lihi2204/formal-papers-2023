module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Paula Catarino, "Constructive semigroups with apartness -- a state of the art",
   arXiv:2304.07290, https://arxiv.org/abs/2304.07290v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07290.ClassicalSemigroups
public import Papers.arxiv_2304_07290.CoorderedSemigroups

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Examples, Intended-Domain Instantiations, and Errata Counterexamples

This module formalizes Examples 1–6 from Mitrović, Hounkonnou, and Catarino,
*Constructive semigroups with apartness -- a state of the art* (`arXiv:2304.07290`), verifies
joint non-vacuity of the main constructive co-ordered semigroup structures and quotients on
non-degenerate models, and supplies compiling counterexamples on genuine structures for each
repaired source discrepancy documented in `Papers/arxiv_2304_07290/README.md`
(`## Formalization Notes`).

## Main declarations

* `ex1Order`, `ex1Setoid`, `ex1_quotient_not_antisymm`: Example 1 (`ch-msa-213`, Kehayopulu and
  Tsingelis 1995), a partial order on `Fin 5` whose existential quotient loses antisymmetry.
* `ex2Apart`, `ex2Subset`, `ex2_apartCompl_ssubset_compl`: Example 2 (`ch-msa-312`), a finite
  non-tight apartness with strict inclusion `~Y ⊊ ¬Y`.
* `ex3Rel`, `ex3_apartCompl_ssubset_compl`: Example 3 (`ch-msa-313`), a binary relation with strict
  inclusion `~α ⊊ ¬α`.
* `ex4Apart`, `ex4Mul`, `ex4_isApartSemigroup`, `ex4_not_tight`: Example 4 (`ch-msa-321`), a
  non-tight finite semigroup with apartness on `Fin 5`.
* `ex5Apart`, `ex5F`, `ex5G`, `ex5_seMap_not_tight`: Example 5 (`ch-msa-321`), showing that
  `SEMap` over a finite set with apartness need not have tight apartness.
* `ex6Rel`, `ex6_isCoquasiorder`: Example 6 (`ch-msa-322`), a co-quasiorder on the Example 4
  semigroup (which is not co-compatible).
* `fin2MinMul`, `finNeApart`, `fin2LtRel`, `fin3ZeroMul`, `fin3ZeroRel`, `fin3ToFin2Hom`:
  non-degenerate finite intended-domain models instantiating `IsCoorderedSemigroup`,
  `lemma_ch_msa_cb2`, `thm_ch_msa_cp12_repaired`, and `thm_ch_msa_cqo_semigroup_eq_repaired`.
* `fin4HalfSetoid`, `fin4HalfApart`, `fin4HalfMul`, `fin4HalfCoorder`,
  `intended_domain_nondiscrete_setoid_nonvacuous`: non-discrete Bishop setoid on `Fin 4`
  (`0 ≈ 1`, `0 ≠ 1`) with non-tight apartness, instantiating `IsApartSemigroup`,
  `IsCoorderedSemigroup`, and `thm_ch_msa_cmrth22`.
* `erratum_*`: compiling counterexamples on genuine structures satisfying all hypotheses of the
  unrepaired source statements (`rel-structure`, `d-msart-112`, `d-msart-3-111`, `ch-msa-pl2`
  under `coCompExists`, `ch-msa-basicfactor` (iii), `ch-msa-cqo12`, `ch-msa-basicfactor1`,
  `ch-msa-cp12`, and the final theorem of Section 3.2.4).
-/

@[expose] public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

/-! ### Paper Examples 1–6 -/

section Examples

/-- Ordering `α` from Example 1 (`Fin 5`, encoding `{a, b, c, d, e} ↔ {0, 1, 2, 3, 4}`). -/
def ex1Order : SetRel (Fin 5) (Fin 5) :=
  {p | p.1 = p.2 ∨ (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 2 ∧ p.2 = 4)}

private theorem mem_ex1Order_iff (x y : Fin 5) :
    (x, y) ∈ ex1Order ↔ x = y ∨ (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = 4) := Iff.rfl

/-- Equivalence relation `ε` from Example 1 partitioning `Fin 5` into `{0, 4}`, `{2, 3}`, `{1}`. -/
@[instance_reducible]
def ex1Setoid : Setoid (Fin 5) where
  r x y := x = y ∨ (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {_ _} h ↦ by revert h; decide +revert
      trans := fun {_ _ _} h₁ h₂ ↦ by revert h₁ h₂; decide +revert }

/-- Example 1: `ex1Order` is a partial order on `Fin 5`. -/
theorem ex1Order_isOrder : SetRelOrder ex1Order := by
  refine
    { refl := fun _ ↦ Or.inl rfl
      trans := fun x y z h₁ h₂ ↦ by
        simp only [mem_ex1Order_iff] at h₁ h₂ ⊢
        revert h₁ h₂; decide +revert
      antisymm := fun x y h₁ h₂ ↦ by
        simp only [mem_ex1Order_iff] at h₁ h₂
        revert h₁ h₂; decide +revert }

/-- Example 1 (`ch-msa-213`): `quotientRelExist ex1Setoid ex1Order` fails antisymmetry (`⟦0⟧ ≠ ⟦2⟧`
while both `(⟦0⟧, ⟦2⟧)` and `(⟦2⟧, ⟦0⟧)` belong to the quotient relation). -/
theorem ex1_quotient_not_antisymm :
    ¬ SetRelAntisymm (quotientRelExist ex1Setoid ex1Order) := by
  intro hanti
  have h02 : (Quotient.mk ex1Setoid 0, Quotient.mk ex1Setoid 2) ∈
      quotientRelExist ex1Setoid ex1Order :=
    ⟨0, 3, Quotient.sound (Or.inl rfl),
      Quotient.sound (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have h20 : (Quotient.mk ex1Setoid 2, Quotient.mk ex1Setoid 0) ∈
      quotientRelExist ex1Setoid ex1Order :=
    ⟨2, 4, Quotient.sound (Or.inl rfl),
      Quotient.sound (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have heq : Quotient.mk ex1Setoid 0 = Quotient.mk ex1Setoid 2 := hanti.antisymm _ _ h02 h20
  have hr : ex1Setoid.r 0 2 := Quotient.exact heq
  change (0 : Fin 5) = 2 ∨ ((0 : Fin 5) = 0 ∧ (2 : Fin 5) = 4) ∨
    ((0 : Fin 5) = 4 ∧ (2 : Fin 5) = 0) ∨ ((0 : Fin 5) = 2 ∧ (2 : Fin 5) = 3) ∨
    ((0 : Fin 5) = 3 ∧ (2 : Fin 5) = 2) at hr
  revert hr; decide

/-- Apartness relation from Example 2 on `Fin 3` (`{a, b, c} ↔ {0, 1, 2}`): `2` is apart from `0`
and `1`, while `0` and `1` are not apart. -/
@[constructive_zf]
def ex2Apart : SetRel (Fin 3) (Fin 3) :=
  {p | (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) ∨
       (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1)}

@[constructive_zf]
private theorem mem_ex2Apart_iff (x y : Fin 3) :
    (x, y) ∈ ex2Apart ↔
      (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := Iff.rfl

/-- Subset `Y = {0}` from Example 2. -/
@[constructive_zf]
def ex2Subset : Set (Fin 3) := {0}

@[constructive_zf]
private theorem fin3_apart_irrefl (x : Fin 3) (h : (x, x) ∈ ex2Apart) : False := by
  rw [mem_ex2Apart_iff] at h
  revert x h; decide

@[constructive_zf]
private theorem fin3_apart_symm ⦃x y : Fin 3⦄ (h : (x, y) ∈ ex2Apart) : (y, x) ∈ ex2Apart := by
  simp only [mem_ex2Apart_iff] at h ⊢
  revert h; decide +revert

@[constructive_zf]
private theorem fin3_apart_cotrans ⦃x y z : Fin 3⦄ (h : (x, z) ∈ ex2Apart) :
    (x, y) ∈ ex2Apart ∨ (y, z) ∈ ex2Apart := by
  simp only [mem_ex2Apart_iff] at h ⊢
  revert h; decide +revert

/-- Example 2: `(Fin 3, eqSetoid (Fin 3), ex2Apart)` is a non-tight set with apartness. -/
@[constructive_zf]
theorem ex2Apart_isApartness : @IsApartness (Fin 3) (eqSetoid (Fin 3)) ex2Apart :=
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  ⟨fin3_apart_irrefl, fin3_apart_symm, fin3_apart_cotrans,
   fun _ _ _ hxy hyz ↦ (eqSetoid_iff.mp hyz) ▸ hxy⟩

@[constructive_zf]
theorem ex2Apart_not_tight : ¬ @IsTightApartness (Fin 3) (eqSetoid (Fin 3)) ex2Apart := by
  intro ht
  have hnot : ((0 : Fin 3), (1 : Fin 3)) ∉ ex2Apart := by
    rw [mem_ex2Apart_iff]; decide
  exact absurd (eqSetoid_iff.mp (ht.tight hnot)) (by decide)

/-- Example 2 (`ch-msa-312`): `~{0} = {2}` is a proper subset of `¬{0}`. -/
@[constructive_zf]
theorem ex2_apartCompl_ssubset_compl :
    apartCompl ex2Apart ex2Subset = ({2} : Set (Fin 3)) ∧
      apartCompl ex2Apart ex2Subset ⊆ ex2Subsetᶜ ∧
      ¬ (ex2Subsetᶜ ⊆ apartCompl ex2Apart ex2Subset) := by
  refine ⟨?_, @apartCompl_subset_compl (Fin 3) (eqSetoid _) ex2Apart ex2Apart_isApartness _, ?_⟩
  · ext x
    simp only [mem_apartCompl_iff, ex2Subset, Set.mem_singleton_iff, forall_eq, mem_ex2Apart_iff]
    decide +revert
  · intro hsub
    have h1 : (1 : Fin 3) ∈ apartCompl ex2Apart ex2Subset :=
      hsub (by simp only [Set.mem_compl_iff, ex2Subset, Set.mem_singleton_iff]; decide)
    have h10 : ((1 : Fin 3), (0 : Fin 3)) ∈ ex2Apart := h1 0 rfl
    rw [mem_ex2Apart_iff] at h10
    exact absurd h10 (by decide)

/-- Binary relation `α = {(0, 2), (2, 0)}` from Example 3 on `Fin 3`. -/
@[constructive_zf]
def ex3Rel : SetRel (Fin 3) (Fin 3) :=
  {p | (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0)}

@[constructive_zf]
private theorem mem_ex3Rel_iff (x y : Fin 3) :
    (x, y) ∈ ex3Rel ↔ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := Iff.rfl

/-- Example 3 (`ch-msa-313`): `~ex3Rel` coincides with `{(0,0), (1,1), (2,2), (0,1), (1,0)}` and is
a proper subset of `ex3Relᶜ` (`(1, 2) ∈ ex3Relᶜ \ ~ex3Rel`). -/
@[constructive_zf]
theorem ex3_apartCompl_ssubset_compl :
    apartCompl (prodApart ex2Apart ex2Apart) ex3Rel =
        {p : Fin 3 × Fin 3 | p = (0, 0) ∨ p = (1, 1) ∨ p = (2, 2) ∨ p = (0, 1) ∨ p = (1, 0)} ∧
      apartCompl (prodApart ex2Apart ex2Apart) ex3Rel ⊆ ex3Relᶜ ∧
      ¬ (ex3Relᶜ ⊆ apartCompl (prodApart ex2Apart ex2Apart) ex3Rel) := by
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  let _ : IsApartness ex2Apart := ex2Apart_isApartness
  refine ⟨?_, @apartCompl_subset_compl (Fin 3 × Fin 3) (Setoid.prod (eqSetoid _) (eqSetoid _))
      (prodApart ex2Apart ex2Apart) (instIsApartnessProd ex2Apart ex2Apart) _, ?_⟩
  · ext ⟨x, y⟩
    simp only [mem_apartCompl_iff, mem_prodApart_iff, mem_ex2Apart_iff, Prod.forall,
      mem_ex3Rel_iff]
    change (∀ a b : Fin 3, (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) →
        ((x = 0 ∧ a = 2) ∨ (x = 2 ∧ a = 0) ∨ (x = 1 ∧ a = 2) ∨ (x = 2 ∧ a = 1)) ∨
        ((y = 0 ∧ b = 2) ∨ (y = 2 ∧ b = 0) ∨ (y = 1 ∧ b = 2) ∨ (y = 2 ∧ b = 1))) ↔
      ((x, y) = (0, 0) ∨ (x, y) = (1, 1) ∨ (x, y) = (2, 2) ∨ (x, y) = (0, 1) ∨ (x, y) = (1, 0))
    decide +revert
  · intro hsub
    have h12c : ((1 : Fin 3), (2 : Fin 3)) ∈ ex3Relᶜ := by
      rw [Set.mem_compl_iff, mem_ex3Rel_iff]; decide
    have h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ apartCompl (prodApart ex2Apart ex2Apart) ex3Rel :=
      hsub h12c
    have hmem := h12 (0, 2) (Or.inl ⟨rfl, rfl⟩)
    rw [mem_prodApart_iff, mem_ex2Apart_iff, mem_ex2Apart_iff] at hmem
    exact absurd hmem (by decide)

/-- Apartness relation from Example 4 on `Fin 5` (`{a, b, c, d, e} ↔ {0, 1, 2, 3, 4}`):
all non-diagonal pairs except `(0, 1)` and `(1, 0)`. -/
@[constructive_zf]
def ex4Apart : SetRel (Fin 5) (Fin 5) :=
  {p | p.1 ≠ p.2 ∧ ¬ (p.1 = 0 ∧ p.2 = 1 ∨ p.1 = 1 ∧ p.2 = 0)}

@[constructive_zf]
private theorem mem_ex4Apart_iff (x y : Fin 5) :
    (x, y) ∈ ex4Apart ↔ x ≠ y ∧ ¬ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) := Iff.rfl

/-- Multiplication on `Fin 5` from Example 4 matching the Cayley table in `ch-msa-321`. -/
@[constructive_zf, instance_reducible]
def ex4Mul : Mul (Fin 5) where
  mul x y :=
    match x.1, y.1 with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => 1
    | 2, 2 | 2, 4 | 4, 2 | 4, 4 => 2
    | _, _ => 3

/-- Example 4 (`ch-msa-321`): `(Fin 5, eqSetoid _, ex4Mul, ex4Apart)` is a non-tight semigroup with
apartness. -/
@[constructive_zf]
theorem ex4_isApartSemigroup :
    @IsApartSemigroup (Fin 5) (eqSetoid (Fin 5)) ex4Mul ex4Apart := by
  let _ : Setoid (Fin 5) := eqSetoid (Fin 5)
  let _ : Mul (Fin 5) := ex4Mul
  refine
    { toIsApartness :=
        ⟨fun x h ↦ by rw [mem_ex4Apart_iff] at h; revert x h; decide,
         fun x y h ↦ by simp only [mem_ex4Apart_iff] at h ⊢; revert h; decide +revert,
         fun x y z h ↦ by simp only [mem_ex4Apart_iff] at h ⊢; revert h; decide +revert,
         fun _ _ _ hxy hyz ↦ (eqSetoid_iff.mp hyz) ▸ hxy⟩
      mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
      mul_assoc := fun a b c ↦ by simp only [eqSetoid_iff]; decide +revert
      mul_se := fun a b x y h ↦ by
        simp only [mem_ex4Apart_iff] at h ⊢
        revert h; decide +revert }

@[constructive_zf]
theorem ex4_not_tight : ¬ @IsTightApartness (Fin 5) (eqSetoid (Fin 5)) ex4Apart := by
  intro ht
  have hnot : ((0 : Fin 5), (1 : Fin 5)) ∉ ex4Apart := by
    rw [mem_ex4Apart_iff]; decide
  exact absurd (eqSetoid_iff.mp (ht.tight hnot)) (by decide)

/-- Apartness relation on `Fin 3` from Example 5 (`K = Δ ∪ {(1, 2), (2, 1)}`). -/
@[constructive_zf]
def ex5Apart : SetRel (Fin 3) (Fin 3) :=
  {p | p.1 ≠ p.2 ∧ ¬ (p.1 = 1 ∧ p.2 = 2 ∨ p.1 = 2 ∧ p.2 = 1)}

@[constructive_zf]
private theorem mem_ex5Apart_iff (x y : Fin 3) :
    (x, y) ∈ ex5Apart ↔ x ≠ y ∧ ¬ (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) := Iff.rfl

/-- Map `f` from Example 5 (`0 ↦ 1, 1 ↦ 1, 2 ↦ 2`). -/
@[constructive_zf]
def ex5F (x : Fin 3) : Fin 3 :=
  match x.1 with
  | 0 => 1
  | 1 => 1
  | _ => 2

/-- Map `g` from Example 5 (`0 ↦ 2, 1 ↦ 1, 2 ↦ 2`). -/
@[constructive_zf]
def ex5G (x : Fin 3) : Fin 3 :=
  match x.1 with
  | 0 => 2
  | 1 => 1
  | _ => 2

@[constructive_zf]
theorem ex5Apart_isApartness : @IsApartness (Fin 3) (eqSetoid (Fin 3)) ex5Apart :=
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  ⟨fun x h ↦ by rw [mem_ex5Apart_iff] at h; revert x h; decide,
   fun x y h ↦ by simp only [mem_ex5Apart_iff] at h ⊢; revert h; decide +revert,
   fun x y z h ↦ by simp only [mem_ex5Apart_iff] at h ⊢; revert h; decide +revert,
   fun _ _ _ hxy hyz ↦ (eqSetoid_iff.mp hyz) ▸ hxy⟩

/-- Example 5 (`ch-msa-321`): `ex5F` and `ex5G` are distinct strongly extensional self-maps on
`(Fin 3, ex5Apart)` that are not apart in `seMapApart`, proving non-tightness of `SEMap`. -/
@[constructive_zf]
theorem ex5_seMap_not_tight :
    let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
    let _ : IsApartness ex5Apart := ex5Apart_isApartness
    let fSE : SEMap (Fin 3) (Fin 3) ex5Apart ex5Apart :=
      { toFun := ex5F, ext' := fun _ _ h ↦ congrArg ex5F h,
        se' := fun x y h ↦ by simp only [mem_ex5Apart_iff] at h ⊢; revert h; decide +revert }
    let gSE : SEMap (Fin 3) (Fin 3) ex5Apart ex5Apart :=
      { toFun := ex5G, ext' := fun _ _ h ↦ congrArg ex5G h,
        se' := fun x y h ↦ by simp only [mem_ex5Apart_iff] at h ⊢; revert h; decide +revert }
    (fSE, gSE) ∉ seMapApart (Fin 3) ex5Apart ∧ ¬ (seMapSetoid (Fin 3) ex5Apart).r fSE gSE := by
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  let _ : IsApartness ex5Apart := ex5Apart_isApartness
  let fSE : SEMap (Fin 3) (Fin 3) ex5Apart ex5Apart :=
    { toFun := ex5F, ext' := fun _ _ h ↦ congrArg ex5F h,
      se' := fun x y h ↦ by simp only [mem_ex5Apart_iff] at h ⊢; revert h; decide +revert }
  let gSE : SEMap (Fin 3) (Fin 3) ex5Apart ex5Apart :=
    { toFun := ex5G, ext' := fun _ _ h ↦ congrArg ex5G h,
      se' := fun x y h ↦ by simp only [mem_ex5Apart_iff] at h ⊢; revert h; decide +revert }
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · change (ex5F x, ex5G x) ∈ ex5Apart at hx
    rw [mem_ex5Apart_iff] at hx
    revert x hx; decide
  · exact absurd (eqSetoid_iff.mp (hEq 0)) (by decide)

/-- Co-quasiorder `τ` from Example 6 on the Example 4 semigroup (`Fin 5`,
`{(2,0),(2,1),(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3)}`). -/
@[constructive_zf]
def ex6Rel : SetRel (Fin 5) (Fin 5) :=
  {p | p.2 < p.1 ∧ ¬ (p.1 = 1 ∧ p.2 = 0)}

@[constructive_zf]
private theorem mem_ex6Rel_iff (x y : Fin 5) :
    (x, y) ∈ ex6Rel ↔ y < x ∧ ¬ (x = 1 ∧ y = 0) := Iff.rfl

/-- Example 6 (`ch-msa-322`): `ex6Rel` is a co-quasiorder on `(Fin 5, ex4Apart)`, though it is not
co-compatible with `ex4Mul` (`(0 * 2, 2 * 2) = (3, 2) ∈ ex6Rel`). -/
@[constructive_zf]
theorem ex6_isCoquasiorder :
    IsCoquasiorder ex4Apart ex6Rel ∧ ¬ @IsCoCompat (Fin 5) ex4Mul ex6Rel := by
  refine ⟨⟨fun ⟨x, y⟩ hp ↦ ?_, fun x y z h ↦ ?_⟩, fun hc ↦ ?_⟩
  · rw [mem_ex6Rel_iff] at hp
    rw [mem_ex4Apart_iff]
    revert x y hp; decide
  · simp only [mem_ex6Rel_iff] at h ⊢
    revert h; decide +revert
  · have h32 : (ex4Mul.mul 0 2, ex4Mul.mul 2 2) ∈ ex6Rel := by
      rw [mem_ex6Rel_iff]; decide
    rcases hc h32 with h02 | h22
    · rw [mem_ex6Rel_iff] at h02; exact absurd h02 (by decide)
    · rw [mem_ex6Rel_iff] at h22; exact absurd h22 (by decide)

end Examples

/-! ### Non-Degenerate Intended-Domain Instantiations -/

section NonVacuity

/-- Discrete tight apartness `x ≠ y` on `Fin n`. -/
@[constructive_zf]
def finNeApart (n : ℕ) : SetRel (Fin n) (Fin n) :=
  {p | p.1 ≠ p.2}

@[constructive_zf]
private theorem mem_finNeApart_iff {n : ℕ} (x y : Fin n) :
    (x, y) ∈ finNeApart n ↔ x ≠ y := Iff.rfl

@[constructive_zf]
theorem finNeApart_isTightApartness (n : ℕ) :
    @IsTightApartness (Fin n) (eqSetoid (Fin n)) (finNeApart n) :=
  let _ : Setoid (Fin n) := eqSetoid (Fin n)
  { toIsApartness :=
      ⟨fun _ h ↦ h rfl, fun _ _ h ↦ h.symm, fun x y z hxz ↦ by
        by_cases hxy : x = y
        · exact Or.inr (hxy ▸ hxz)
        · exact Or.inl hxy,
       fun _ _ _ hxy hyz ↦ (eqSetoid_iff.mp hyz) ▸ hxy⟩
    tight := fun x y h ↦ by
      change x = y
      exact Decidable.byContradiction h }

/-- Multiplication `min` on `Fin 2` (choice-free via `Nat.le`). -/
@[constructive_zf, instance_reducible]
def fin2MinMul : Mul (Fin 2) where
  mul x y := if x.1 ≤ y.1 then x else y

/-- Strict co-order `{(0, 1)}` on `Fin 2`. -/
@[constructive_zf]
def fin2LtRel : SetRel (Fin 2) (Fin 2) :=
  {p | p.1 < p.2}

@[constructive_zf]
private theorem mem_fin2LtRel_iff (x y : Fin 2) :
    (x, y) ∈ fin2LtRel ↔ x < y := Iff.rfl

/-- `(Fin 2, eqSetoid _, fin2MinMul, finNeApart 2, fin2LtRel)` is a tight co-ordered semigroup. -/
@[constructive_zf]
theorem fin2_isCoorderedSemigroup :
    @IsCoorderedSemigroup (Fin 2) (eqSetoid (Fin 2)) fin2MinMul (finNeApart 2) fin2LtRel := by
  let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
  let _ : Mul (Fin 2) := fin2MinMul
  let _ : IsApartness (finNeApart 2) := (finNeApart_isTightApartness 2).toIsApartness
  refine
    ⟨{ toIsApartness := ‹_›
       mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
       mul_assoc := fun a b c ↦ by simp only [eqSetoid_iff]; decide +revert
       mul_se := fun a b x y h ↦ by
         simp only [mem_finNeApart_iff] at h ⊢
         revert h; decide +revert },
     ⟨⟨fun ⟨x, y⟩ h ↦ by rw [mem_fin2LtRel_iff] at h; rw [mem_finNeApart_iff]; exact Fin.ne_of_lt h,
       fun x y z h ↦ by simp only [mem_fin2LtRel_iff] at h ⊢; revert h; decide +revert⟩,
      fun ⟨x, y⟩ h ↦ by
        rw [mem_finNeApart_iff] at h
        change (x, y) ∈ fin2LtRel ∨ (y, x) ∈ fin2LtRel
        simp only [mem_fin2LtRel_iff]
        revert x y h; decide⟩,
     fun x y z t h ↦ by simp only [mem_fin2LtRel_iff] at h ⊢; revert h; decide +revert⟩

/-- Non-tight semigroup multiplication on `Fin 3` making `2` an absorbing element and `min` on
`{0, 1}`, compatible with the non-tight apartness `ex2Apart`. -/
@[constructive_zf, instance_reducible]
def fin3ZeroMul : Mul (Fin 3) where
  mul x y := if x = 2 ∨ y = 2 then 2 else if x.1 ≤ y.1 then x else y

/-- Co-compatible co-quasiorder `{(2, 0), (2, 1)}` on `(Fin 3, ex2Apart, fin3ZeroMul)`. -/
@[constructive_zf]
def fin3ZeroRel : SetRel (Fin 3) (Fin 3) :=
  {p | p.1 = 2 ∧ p.2 ≠ 2}

@[constructive_zf]
private theorem mem_fin3ZeroRel_iff (x y : Fin 3) :
    (x, y) ∈ fin3ZeroRel ↔ x = 2 ∧ y ≠ 2 := Iff.rfl

/-- `(Fin 3, eqSetoid _, fin3ZeroMul, ex2Apart, fin3ZeroRel)` is a non-tight co-quasiordered
semigroup. -/
@[constructive_zf]
theorem fin3_isCoquasiorderedSemigroup :
    @IsCoquasiorderedSemigroup (Fin 3) (eqSetoid (Fin 3)) fin3ZeroMul ex2Apart fin3ZeroRel := by
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  let _ : Mul (Fin 3) := fin3ZeroMul
  let _ : IsApartness ex2Apart := ex2Apart_isApartness
  refine
    ⟨{ toIsApartness := ‹_›
       mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
       mul_assoc := fun a b c ↦ by simp only [eqSetoid_iff]; decide +revert
       mul_se := fun a b x y h ↦ by
         simp only [mem_ex2Apart_iff] at h ⊢
         revert h; decide +revert },
     ⟨fun ⟨x, y⟩ h ↦ by
        rw [mem_fin3ZeroRel_iff] at h
        rw [mem_ex2Apart_iff]
        revert x y h; decide,
      fun x y z h ↦ by
        simp only [mem_fin3ZeroRel_iff] at h ⊢
        revert h; decide +revert⟩,
     fun x y z t h ↦ by
       simp only [mem_fin3ZeroRel_iff] at h ⊢
       revert h; decide +revert⟩

/-- Homomorphism `Fin 3 → Fin 2` collapsing `{0, 1} ↦ 1` and sending `2 ↦ 0`, respecting both
multiplications `fin3ZeroMul` and `fin2MinMul` and pulling back `fin2LtRel` to `fin3ZeroRel`. -/
@[constructive_zf]
def fin3ToFin2Hom (x : Fin 3) : Fin 2 :=
  if x = 2 then 0 else 1

/-- `fin3ToFin2Hom` is an se-homomorphism from `(Fin 3, fin3ZeroMul, ex2Apart)` to
`(Fin 2, fin2MinMul, finNeApart 2)`. -/
@[constructive_zf]
theorem fin3ToFin2Hom_isSEHom :
    @IsSEHom (Fin 3) (Fin 2) (eqSetoid (Fin 3)) (eqSetoid (Fin 2)) fin3ZeroMul fin2MinMul
      ex2Apart (finNeApart 2) fin3ToFin2Hom := by
  refine ⟨⟨fun _ _ h ↦ congrArg fin3ToFin2Hom h, fun x y h ↦ ?_⟩, fun x y ↦ ?_⟩
  · rw [mem_finNeApart_iff] at h; rw [mem_ex2Apart_iff]; revert x y h; decide
  · change fin3ToFin2Hom (fin3ZeroMul.mul x y) = fin2MinMul.mul (fin3ToFin2Hom x) (fin3ToFin2Hom y)
    decide +revert

/-- The pullback of `fin2LtRel` along `fin3ToFin2Hom` is contained in `fin3ZeroRel`. -/
@[constructive_zf]
theorem fin3ToFin2Hom_pullback_subset :
    pullbackRel fin2LtRel fin3ToFin2Hom ⊆ fin3ZeroRel := by
  intro ⟨x, y⟩ h
  rw [mem_pullbackRel_iff, mem_fin2LtRel_iff] at h
  rw [mem_fin3ZeroRel_iff]
  revert x y h; decide

/-- Birkhoff quotient setoid of `(Fin 3, ex2Apart, fin3ZeroRel)`. -/
@[constructive_zf]
def fin3CblSetoid : Setoid (Fin 3) :=
  @cblSetoid (Fin 3) (eqSetoid (Fin 3)) ex2Apart
    fin3_isCoquasiorderedSemigroup.1.toIsApartness fin3ZeroRel fin3_isCoquasiorderedSemigroup.2.1

/-- Joint intended-domain non-vacuity check: `fin3ToFin2Hom` instantiates `lemma_ch_msa_cb2`,
`thm_ch_msa_cp12_repaired`, and `thm_ch_msa_cqo_semigroup_eq_repaired` with nontrivial collapse
`⟦0⟧ = ⟦1⟧ ≠ ⟦2⟧` on the Birkhoff quotient. -/
@[constructive_zf]
theorem intended_domain_birkhoff_and_factorization_nonvacuous :
    Quotient.mk fin3CblSetoid 0 = Quotient.mk fin3CblSetoid 1 ∧
      Quotient.mk fin3CblSetoid 0 ≠ Quotient.mk fin3CblSetoid 2 ∧
      Function.Surjective (Quotient.mk fin3CblSetoid) ∧
      @IsCoorderedSemigroup (Quotient fin3CblSetoid) (eqSetoid _)
        (@cblQuotMul (Fin 3) (eqSetoid (Fin 3)) fin3ZeroMul ex2Apart fin3ZeroRel
          fin3_isCoquasiorderedSemigroup)
        (@cblApart (Fin 3) (eqSetoid (Fin 3)) ex2Apart
          fin3_isCoquasiorderedSemigroup.1.toIsApartness fin3ZeroRel
          fin3_isCoquasiorderedSemigroup.2.1)
        (@cblCoorder (Fin 3) (eqSetoid (Fin 3)) ex2Apart
          fin3_isCoquasiorderedSemigroup.1.toIsApartness fin3ZeroRel
          fin3_isCoquasiorderedSemigroup.2.1) ∧
      @IsCoquasiorderedSemigroup (Fin 3) (eqSetoid (Fin 3)) fin3ZeroMul ex2Apart
        (pullbackRel fin2LtRel fin3ToFin2Hom) ∧
      @IsSEHom (Fin 3) (Fin 2) (eqSetoid (Fin 3)) (eqSetoid (Fin 2)) fin3ZeroMul fin2MinMul
        ex2Apart (finNeApart 2) fin3ToFin2Hom := by
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  let _ : Mul (Fin 3) := fin3ZeroMul
  let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
  let _ : Mul (Fin 2) := fin2MinMul
  let _ : IsApartness ex2Apart := fin3_isCoquasiorderedSemigroup.1.toIsApartness
  let _ : IsApartness (finNeApart 2) := (finNeApart_isTightApartness 2).toIsApartness
  have hCb2 := @lemma_ch_msa_cb2 (Fin 3) (eqSetoid (Fin 3)) fin3ZeroMul ex2Apart fin3ZeroRel
    fin3_isCoquasiorderedSemigroup
  have hCp12 := @thm_ch_msa_cp12_repaired (Fin 3) (Fin 2) (eqSetoid (Fin 3)) (eqSetoid (Fin 2))
    fin3ZeroMul fin2MinMul ex2Apart (finNeApart 2) fin2LtRel
    fin3_isCoquasiorderedSemigroup.1 fin2_isCoorderedSemigroup.isCoquasiorderedSemigroup
    fin3ToFin2Hom fin3ToFin2Hom_isSEHom
  have hCqo := @thm_ch_msa_cqo_semigroup_eq_repaired (Fin 3) (Fin 2) (eqSetoid (Fin 3))
    fin3ZeroMul fin2MinMul ex2Apart (finNeApart 2) fin3ZeroRel fin3_isCoquasiorderedSemigroup
    (finNeApart_isTightApartness 2) fin2LtRel fin2_isCoorderedSemigroup fin3ToFin2Hom
    fin3ToFin2Hom_isSEHom.2 fin3ToFin2Hom_pullback_subset
  refine ⟨Quotient.sound ?_, fun h02 ↦ ?_, hCb2.2.2.2.2.1, hCb2.2.2.1.1, hCp12.1, hCqo.1⟩
  · change ¬ (((0 : Fin 3), (1 : Fin 3)) ∈ fin3ZeroRel ∨
      ((1 : Fin 3), (0 : Fin 3)) ∈ fin3ZeroRel)
    rintro (h | h) <;> rw [mem_fin3ZeroRel_iff] at h <;> exact absurd h (by decide)
  · have hr : ¬ (((0 : Fin 3), (2 : Fin 3)) ∈ fin3ZeroRel ∨
        ((2 : Fin 3), (0 : Fin 3)) ∈ fin3ZeroRel) := Quotient.exact h02
    exact hr (Or.inr (by rw [mem_fin3ZeroRel_iff]; decide))

/-- Non-discrete Bishop setoid on `Fin 4` identifying `{0, 1}` and separating `2` and `3`. -/
@[constructive_zf, instance_reducible]
def fin4HalfSetoid : Setoid (Fin 4) where
  r x y := x = y ∨ (x.1 < 2 ∧ y.1 < 2)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {_ _} h ↦ by revert h; decide +revert
      trans := fun {_ _ _} h₁ h₂ ↦ by revert h₁ h₂; decide +revert }

@[constructive_zf]
private theorem fin4HalfSetoid_r_iff (x y : Fin 4) :
    fin4HalfSetoid.r x y ↔ x = y ∨ (x.1 < 2 ∧ y.1 < 2) := Iff.rfl

/-- Non-tight apartness on `(Fin 4, fin4HalfSetoid)` separating `{0, 1, 2}` from `3`. -/
@[constructive_zf]
def fin4HalfApart : SetRel (Fin 4) (Fin 4) :=
  {p | (p.1.1 < 3 ∧ p.2.1 = 3) ∨ (p.1.1 = 3 ∧ p.2.1 < 3)}

@[constructive_zf]
private theorem mem_fin4HalfApart_iff (x y : Fin 4) :
    (x, y) ∈ fin4HalfApart ↔ (x.1 < 3 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 < 3) := Iff.rfl

/-- Semigroup multiplication on `(Fin 4, fin4HalfSetoid)` sending pairs involving `3` to `3` and
all other pairs to `0` (respecting `0 ≈ 1`). -/
@[constructive_zf, instance_reducible]
def fin4HalfMul : Mul (Fin 4) where
  mul x y := if x.1 = 3 ∨ y.1 = 3 then 3 else 0

/-- Co-compatible co-order `{(3, 0), (3, 1), (3, 2)}` on `(Fin 4, fin4HalfSetoid, fin4HalfMul,
fin4HalfApart)`. -/
@[constructive_zf]
def fin4HalfCoorder : SetRel (Fin 4) (Fin 4) :=
  {p | p.1.1 = 3 ∧ p.2.1 < 3}

@[constructive_zf]
private theorem mem_fin4HalfCoorder_iff (x y : Fin 4) :
    (x, y) ∈ fin4HalfCoorder ↔ x.1 = 3 ∧ y.1 < 3 := Iff.rfl

/-- `fin4HalfApart` is an apartness relation on `(Fin 4, fin4HalfSetoid)`. -/
@[constructive_zf]
theorem fin4HalfApart_isApartness : @IsApartness (Fin 4) fin4HalfSetoid fin4HalfApart :=
  let _ : Setoid (Fin 4) := fin4HalfSetoid
  { irrefl := fun x h ↦ by rw [mem_fin4HalfApart_iff] at h; revert x h; decide
    symm := fun x y h ↦ by simp only [mem_fin4HalfApart_iff] at h ⊢; revert h; decide +revert
    cotrans := fun x y z h ↦ by simp only [mem_fin4HalfApart_iff] at h ⊢; revert h; decide +revert
    ext_right := fun x y z hxy hyz ↦ by
      simp only [mem_fin4HalfApart_iff] at hxy ⊢
      change y = z ∨ (y.1 < 2 ∧ z.1 < 2) at hyz
      revert hxy hyz; decide +revert }

/-- `fin4HalfApart` is non-tight on `(Fin 4, fin4HalfSetoid)` (`(0, 2) ∉ fin4HalfApart` and
`¬ fin4HalfSetoid.r 0 2`). -/
@[constructive_zf]
theorem fin4HalfApart_not_tight : ¬ @IsTightApartness (Fin 4) fin4HalfSetoid fin4HalfApart := by
  intro ht
  have hnot : ((0 : Fin 4), (2 : Fin 4)) ∉ fin4HalfApart := by
    rw [mem_fin4HalfApart_iff]; decide
  have hr : fin4HalfSetoid.r 0 2 := ht.tight hnot
  rw [fin4HalfSetoid_r_iff] at hr
  exact absurd hr (by decide)

/-- `(Fin 4, fin4HalfSetoid, fin4HalfMul, fin4HalfApart)` is a non-tight semigroup with
apartness. -/
@[constructive_zf]
theorem fin4Half_isApartSemigroup :
    @IsApartSemigroup (Fin 4) fin4HalfSetoid fin4HalfMul fin4HalfApart := by
  let _ : Setoid (Fin 4) := fin4HalfSetoid
  let _ : Mul (Fin 4) := fin4HalfMul
  refine
    { toIsApartness := fin4HalfApart_isApartness
      mul_ext := fun a a' b b' ha hb ↦ by
        simp only [fin4HalfSetoid_r_iff] at ha hb ⊢
        revert ha hb; decide +revert
      mul_assoc := fun a b c ↦ by
        simp only [fin4HalfSetoid_r_iff]
        decide +revert
      mul_se := fun a b x y h ↦ by
        simp only [mem_fin4HalfApart_iff] at h ⊢
        revert h; decide +revert }

/-- `(Fin 4, fin4HalfSetoid, fin4HalfMul, fin4HalfApart, fin4HalfCoorder)` is a non-tight
co-ordered semigroup with non-discrete equality. -/
@[constructive_zf]
theorem fin4Half_isCoorderedSemigroup :
    @IsCoorderedSemigroup (Fin 4) fin4HalfSetoid fin4HalfMul fin4HalfApart fin4HalfCoorder := by
  let _ : Setoid (Fin 4) := fin4HalfSetoid
  let _ : Mul (Fin 4) := fin4HalfMul
  let _ : IsApartness fin4HalfApart := fin4HalfApart_isApartness
  refine
    ⟨fin4Half_isApartSemigroup,
     ⟨⟨fun ⟨x, y⟩ h ↦ by
        rw [mem_fin4HalfCoorder_iff] at h
        rw [mem_fin4HalfApart_iff]
        revert x y h; decide,
      fun x y z h ↦ by
        simp only [mem_fin4HalfCoorder_iff] at h ⊢
        revert h; decide +revert⟩,
      fun ⟨x, y⟩ h ↦ by
        rw [mem_fin4HalfApart_iff] at h
        change (x, y) ∈ fin4HalfCoorder ∨ (y, x) ∈ fin4HalfCoorder
        simp only [mem_fin4HalfCoorder_iff]
        revert x y h; decide⟩,
     fun x y z t h ↦ by
       simp only [mem_fin4HalfCoorder_iff] at h ⊢
       revert h; decide +revert⟩

/-- Joint intended-domain non-vacuity check on a non-discrete Bishop setoid:
`(Fin 4, fin4HalfSetoid, fin4HalfMul, fin4HalfApart, fin4HalfCoorder)` has nontrivial Bishop
equality `0 ≈ 1` with `0 ≠ 1`, non-tight apartness, satisfies `IsApartSemigroup` and
`IsCoorderedSemigroup`, and instantiates `thm_ch_msa_cmrth22` on `id : Fin 4 → Fin 4`. -/
@[constructive_zf]
theorem intended_domain_nondiscrete_setoid_nonvacuous :
    (fin4HalfSetoid.r 0 1 ∧ (0 : Fin 4) ≠ 1) ∧
      ¬ @IsTightApartness (Fin 4) fin4HalfSetoid fin4HalfApart ∧
      @IsApartSemigroup (Fin 4) fin4HalfSetoid fin4HalfMul fin4HalfApart ∧
      @IsCoorderedSemigroup (Fin 4) fin4HalfSetoid fin4HalfMul fin4HalfApart fin4HalfCoorder ∧
      (let _ : Setoid (Fin 4) := fin4HalfSetoid
       let _ : Mul (Fin 4) := fin4HalfMul
       let _ : IsApartSemigroup (Fin 4) fin4HalfApart := fin4Half_isApartSemigroup
       @IsApartIso (Quotient (@setoidKer (Fin 4) (Fin 4) fin4HalfSetoid id))
         (Quotient fin4HalfSetoid) (eqSetoid _) (eqSetoid _)
         (@setoidKerMul (Fin 4) (Fin 4) fin4HalfSetoid fin4HalfMul fin4HalfMul
           (IsApartSemigroup.mul_ext fin4HalfApart) id (fun _ _ ↦ Setoid.refl _))
         (@setoidQuotMul (Fin 4) fin4HalfSetoid fin4HalfMul
           (IsApartSemigroup.mul_ext fin4HalfApart))
         (@cokerQuotApart (Fin 4) (Fin 4) fin4HalfSetoid fin4HalfApart
           fin4Half_isApartSemigroup.toIsApartness id)
         (@setoidQuotApart (Fin 4) fin4HalfSetoid fin4HalfApart
           fin4Half_isApartSemigroup.toIsApartness)
         (@cmrth2Lift (Fin 4) (Fin 4) fin4HalfSetoid id)) := by
  let _ : Setoid (Fin 4) := fin4HalfSetoid
  let _ : Mul (Fin 4) := fin4HalfMul
  let _ : IsApartSemigroup (Fin 4) fin4HalfApart := fin4Half_isApartSemigroup
  have hidSE : IsSEHom fin4HalfApart fin4HalfApart (id : Fin 4 → Fin 4) :=
    ⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ ↦ Setoid.refl _⟩
  have hCmrth22 := @thm_ch_msa_cmrth22 (Fin 4) (Fin 4) fin4HalfSetoid fin4HalfSetoid fin4HalfMul
    fin4HalfMul fin4HalfApart fin4HalfApart fin4Half_isApartSemigroup fin4Half_isApartSemigroup
    id hidSE
  refine ⟨⟨Or.inr ⟨by decide, by decide⟩, by decide⟩, fin4HalfApart_not_tight,
    fin4Half_isApartSemigroup, fin4Half_isCoorderedSemigroup,
    hCmrth22.2.2.2.2 (fun y ↦ ⟨y, Setoid.refl y⟩)⟩

end NonVacuity

/-! ### Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Erratum 1 (`\ref{rel-structure}`, antisymmetry): demonstrated by `ex1_quotient_not_antisymm`
on a genuine `SetRelOrder`. -/
theorem erratum_rel_structure_not_antisymm :
    SetRelOrder ex1Order ∧ ¬ SetRelAntisymm (quotientRelExist ex1Setoid ex1Order) :=
  ⟨ex1Order_isOrder, ex1_quotient_not_antisymm⟩

/-- Partial order `{(x, y) | x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)}` on `Fin 4`. -/
def errRelTransOrder : SetRel (Fin 4) (Fin 4) :=
  {p | p.1 = p.2 ∨ (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 3)}

private theorem mem_errRelTransOrder_iff (x y : Fin 4) :
    (x, y) ∈ errRelTransOrder ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) := Iff.rfl

/-- Equivalence identifying `{1, 2}` on `Fin 4`. -/
@[instance_reducible]
def errRelTransSetoid : Setoid (Fin 4) where
  r x y := x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {_ _} h ↦ by revert h; decide +revert
      trans := fun {_ _ _} h₁ h₂ ↦ by revert h₁ h₂; decide +revert }

/-- Erratum 1 (`\ref{rel-structure}`, transitivity):
`quotientRelExist errRelTransSetoid errRelTransOrder` is not transitive even though
`errRelTransOrder` is a partial order. -/
theorem erratum_rel_structure_not_trans :
    SetRelOrder errRelTransOrder ∧
      ¬ SetRel.IsTrans (quotientRelExist errRelTransSetoid errRelTransOrder) := by
  refine ⟨{ refl := fun _ ↦ Or.inl rfl
            trans := fun x y z h₁ h₂ ↦ by
              simp only [mem_errRelTransOrder_iff] at h₁ h₂ ⊢
              revert h₁ h₂; decide +revert
            antisymm := fun x y h₁ h₂ ↦ by
              simp only [mem_errRelTransOrder_iff] at h₁ h₂
              revert h₁ h₂; decide +revert }, fun htr ↦ ?_⟩
  have h01 : (Quotient.mk errRelTransSetoid 0, Quotient.mk errRelTransSetoid 1) ∈
      quotientRelExist errRelTransSetoid errRelTransOrder :=
    ⟨0, 1, Quotient.sound (Or.inl rfl), Quotient.sound (Or.inl rfl), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have h13 : (Quotient.mk errRelTransSetoid 1, Quotient.mk errRelTransSetoid 3) ∈
      quotientRelExist errRelTransSetoid errRelTransOrder :=
    ⟨2, 3, Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩)), Quotient.sound (Or.inl rfl),
      Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rcases htr.trans _ _ _ h01 h13 with ⟨a, b, ha, hb, hab⟩
  have ha' : errRelTransSetoid.r a 0 := Quotient.exact ha
  have hb' : errRelTransSetoid.r b 3 := Quotient.exact hb
  clear ha hb
  rw [mem_errRelTransOrder_iff] at hab
  change (a = 0 ∨ (a = 1 ∧ (0 : Fin 4) = 2) ∨ (a = 2 ∧ (0 : Fin 4) = 1)) at ha'
  change (b = 3 ∨ (b = 1 ∧ (3 : Fin 4) = 2) ∨ (b = 2 ∧ (3 : Fin 4) = 1)) at hb'
  revert a b ha' hb' hab; decide

/-- Constant multiplication on `Fin 1`. -/
@[instance_reducible]
def fin1ConstMul : Mul (Fin 1) where
  mul _ _ := 0

/-- `Semigroup` instance on `Fin 2` with `min` multiplication. -/
@[instance_reducible]
def fin2MinSemigroup : Semigroup (Fin 2) where
  mul := fin2MinMul.mul
  mul_assoc a b c := by decide +revert

/-- `Semigroup` instance on `Fin 1` with constant multiplication. -/
@[instance_reducible]
def fin1ConstSemigroup : Semigroup (Fin 1) where
  mul := fin1ConstMul.mul
  mul_assoc _ _ _ := rfl

/-- Erratum 2 (`\ref{d-msart-112}` (ii) and `\ref{d-msart-3-111}` (ii)): for the ordered semigroups
`(Fin 2, min, =)` and `(Fin 1, *, =)` and the surjective homomorphism `f _ = 0`, `ρ ⊆ etaRel σ f`
holds yet the lifted map `S / ε_ρ → T` is not injective. -/
theorem erratum_d_msart_112_and_3_111_not_inj :
    let _ : Mul (Fin 2) := fin2MinMul
    let _ : Semigroup (Fin 2) := fin2MinSemigroup
    let _ : Mul (Fin 1) := fin1ConstMul
    let _ : Semigroup (Fin 1) := fin1ConstSemigroup
    let ρ : SetRel (Fin 2) (Fin 2) := SetRel.id
    let σ : SetRel (Fin 1) (Fin 1) := SetRel.id
    let f : Fin 2 →ₙ* Fin 1 := ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩
    let hPre : IsPreorder (Fin 2) (· ~[ρ] ·) :=
      { refl := fun _ ↦ rfl, trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂ }
    let hOrdS : IsOrderedSemigroup ρ :=
      ⟨{ refl := hPre.refl, trans := hPre.trans, antisymm := fun _ _ h _ ↦ h },
       fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb⟩
    let c := @birkhoffCon (Fin 2) fin2MinMul ρ hPre hOrdS.2
    (ρ ⊆ etaRel σ f) ∧
      @IsOrderedSemigroup (Fin 1) fin1ConstSemigroup σ ∧
      (∀ φ : Quotient (birkhoffSetoid ρ) → Fin 1,
        φ ∘ Quotient.mk (birkhoffSetoid ρ) = f → ¬ Function.Injective φ) ∧
      (∀ φ : Quotient c.toSetoid → Fin 1,
        φ ∘ Quotient.mk c.toSetoid = f → ¬ Function.Injective φ) := by
  dsimp only
  let _ : Mul (Fin 2) := fin2MinMul
  let _ : Semigroup (Fin 2) := fin2MinSemigroup
  let _ : Mul (Fin 1) := fin1ConstMul
  let _ : Semigroup (Fin 1) := fin1ConstSemigroup
  let ρ : SetRel (Fin 2) (Fin 2) := SetRel.id
  let σ : SetRel (Fin 1) (Fin 1) := SetRel.id
  let f : Fin 2 →ₙ* Fin 1 := ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩
  let hPre : IsPreorder (Fin 2) (· ~[ρ] ·) :=
    { refl := fun _ ↦ rfl, trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂ }
  let hOrdS : IsOrderedSemigroup ρ :=
    ⟨{ refl := hPre.refl, trans := hPre.trans, antisymm := fun _ _ h _ ↦ h },
     fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb⟩
  let c := @birkhoffCon (Fin 2) fin2MinMul ρ hPre hOrdS.2
  refine ⟨fun ⟨x, y⟩ h ↦ ?_,
    ⟨{ refl := fun _ ↦ SetRel.mem_id.mpr rfl
       trans := fun _ _ _ h₁ h₂ ↦
         SetRel.mem_id.mpr ((SetRel.mem_id.mp h₁).trans (SetRel.mem_id.mp h₂))
       antisymm := fun _ _ h _ ↦ SetRel.mem_id.mp h },
     fun _ _ _ _ _ _ ↦ SetRel.mem_id.mpr rfl⟩,
    fun φ hcomp hinj ↦ ?_, fun φ hcomp hinj ↦ ?_⟩
  · change x = y at h
    change f x = f y
    exact congrArg f h
  · have hq01 : φ (Quotient.mk (birkhoffSetoid ρ) 0) = φ (Quotient.mk (birkhoffSetoid ρ) 1) :=
      (congrFun hcomp 0).trans (congrFun hcomp 1).symm
    have h01 : (0 : Fin 2) = 1 := (Quotient.exact (hinj hq01)).1
    exact absurd h01 (by decide)
  · have hq01 : φ (Quotient.mk c.toSetoid 0) = φ (Quotient.mk c.toSetoid 1) :=
      (congrFun hcomp 0).trans (congrFun hcomp 1).symm
    have h01 : (0 : Fin 2) = 1 := (Quotient.exact (hinj hq01)).1
    exact absurd h01 (by decide)

/-- Erratum 3 (`\ref{ch-msa-313}` vs `\ref{ch-msa-pl2}`): the literal existential `coCompExists`
refutes both `ch-msa-pl2` (i) and `ch-msa-pl2` (ii) on `(Fin 2, eqSetoid _, finNeApart 2)`. -/
@[constructive_zf]
theorem erratum_coCompExists_refutes_pl2 :
    let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
    let _ : IsTightApartness (finNeApart 2) := finNeApart_isTightApartness 2
    let α : SetRel (Fin 2) (Fin 2) := {p | p.1 = 0 ∧ p.2 = 1}
    let β : SetRel (Fin 2) (Fin 2) := {p | p.1 = 1 ∧ p.2 = 0}
    IsStronglyIrrefl (finNeApart 2) α ∧
      IsStronglyIrrefl (finNeApart 2) β ∧
      ¬ (coCompExists α (∅ : SetRel (Fin 2) (Fin 2)) ⊆ ∅) ∧
      ¬ (coCompExists (∅ : SetRel (Fin 2) (Fin 2)) β ⊆ ∅) ∧
      ¬ IsStronglyIrrefl (finNeApart 2) (coCompExists α α) := by
  dsimp only
  refine ⟨fun ⟨x, y⟩ h ↦ ?_, fun ⟨x, y⟩ h ↦ ?_, ?_, ?_, ?_⟩
  · change x = 0 ∧ y = 1 at h
    rw [mem_finNeApart_iff]; revert x y h; decide
  · change x = 1 ∧ y = 0 at h
    rw [mem_finNeApart_iff]; revert x y h; decide
  · intro hsub
    exact @hsub (0, 0) ⟨(1 : Fin 2), Or.inl ⟨rfl, rfl⟩⟩
  · intro hsub
    exact @hsub (0, 0) ⟨(1 : Fin 2), Or.inr ⟨rfl, rfl⟩⟩
  · intro hstr
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ finNeApart 2 :=
      hstr (a := (0, 0)) ⟨(1 : Fin 2), Or.inl ⟨rfl, rfl⟩⟩
    exact h00 rfl

@[constructive_zf]
theorem fin2_neApart_cotrans : IsCotrans (finNeApart 2) :=
  fun x y z h ↦
    @IsApartness.cotrans (Fin 2) (eqSetoid (Fin 2)) (finNeApart 2)
      (finNeApart_isTightApartness 2).toIsApartness x z y h

/-- Erratum 4 (`\ref{ch-msa-basicfactor}` (iii)): `basicfactorLiftEq id` fails `IsSEMap` even with
tight apartness on both `S` and `T` when `κ = ∅`, and fails `IsAInjective` on a non-tight
apartness target `(Fin 2, ∅)` when `κ = finNeApart 2`. -/
@[constructive_zf]
theorem erratum_basicfactor_iii :
    let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
    let kerId := setoidKer (sT := eqSetoid (Fin 2)) (id : Fin 2 → Fin 2)
    let hDisjEmpty : ∀ ⦃x y : Fin 2⦄, id x = id y → (x, y) ∉ (∅ : SetRel (Fin 2) (Fin 2)) :=
      fun _ _ _ h ↦ h
    let hDisjNe : ∀ ⦃x y : Fin 2⦄, id x = id y → (x, y) ∉ finNeApart 2 :=
      fun _ _ hxy hne ↦ hne hxy
    @IsApartness (Fin 2) (eqSetoid (Fin 2)) (∅ : SetRel (Fin 2) (Fin 2)) ∧
      (¬ @IsSEMap (Quotient kerId) (Fin 2) (eqSetoid _) (eqSetoid _)
        (bhmApart kerId ∅ (fun _ _ _ h ↦ False.elim h) hDisjEmpty)
        (finNeApart 2) (basicfactorLiftEq id)) ∧
      (¬ @IsAInjective (Quotient kerId) (Fin 2)
        (bhmApart kerId (finNeApart 2) fin2_neApart_cotrans hDisjNe)
        (∅ : SetRel (Fin 2) (Fin 2)) (basicfactorLiftEq id)) := by
  dsimp only
  let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
  refine ⟨⟨fun _ h ↦ h, fun _ _ h ↦ h, fun _ _ _ h ↦ False.elim h, fun _ _ _ h _ ↦ h⟩,
    fun hse ↦ ?_, fun hainj ↦ ?_⟩
  · have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ (∅ : SetRel (Fin 2) (Fin 2)) :=
      hse.2 (x := Quotient.mk _ 0) (y := Quotient.mk _ 1) (by rw [mem_finNeApart_iff]; decide)
    exact h01
  · have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ (∅ : SetRel (Fin 2) (Fin 2)) :=
      hainj (x := Quotient.mk _ 0) (y := Quotient.mk _ 1) (by change (0 : Fin 2) ≠ 1; decide)
    exact h01

/-- Additive `Mul` instance on `Fin n`. -/
@[constructive_zf, instance_reducible]
def finAddMul (n : ℕ) : Mul (Fin n) where
  mul := (· + ·)

@[constructive_zf]
theorem fin_add_isApartSemigroup (n : ℕ) :
    @IsApartSemigroup (Fin n) (eqSetoid (Fin n)) (finAddMul n) (finNeApart n) := by
  let _ : Setoid (Fin n) := eqSetoid (Fin n)
  let _ : Mul (Fin n) := finAddMul n
  refine
    { toIsApartness := (finNeApart_isTightApartness n).toIsApartness
      mul_ext := fun _ _ _ _ ha hb ↦ congrArg₂ (· * ·) ha hb
      mul_assoc := fun a b c ↦ by
        change (a + b) + c = a + (b + c)
        exact Fin.ext (by simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
      mul_se := fun a b x y h ↦ ?_ }
  rw [mem_finNeApart_iff] at h ⊢
  by_cases hab : a = b
  · refine Or.inr fun hxy ↦ h ?_
    exact congrArg₂ (· * ·) hab hxy
  · exact Or.inl hab

/-- Erratum 5 (`\ref{ch-msa-cqo12}` and final theorem of §3.2.4): with `S = T = (Fin 2, +,
finNeApart 2)` and co-quasiorder `τ = σ = ∅`, `id` is an `se`-homomorphism with `μ_id ⊆ τ`, yet no
map `φ : S / κ_τᶜ → T` can satisfy `φ ∘ π_τ = id`. -/
@[constructive_zf]
theorem erratum_cqo12_and_semigroup_final_not_wellDefined :
    let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
    let _ : Mul (Fin 2) := finAddMul 2
    let hSemi := fin_add_isApartSemigroup 2
    let hEmptyCq : IsCoquasiorder (finNeApart 2) (∅ : SetRel (Fin 2) (Fin 2)) :=
      ⟨fun _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩
    @IsSEHom (Fin 2) (Fin 2) (eqSetoid (Fin 2)) (eqSetoid (Fin 2)) (finAddMul 2) (finAddMul 2)
        (finNeApart 2) (finNeApart 2) id ∧
      pullbackRel (∅ : SetRel (Fin 2) (Fin 2)) id ⊆ ∅ ∧
      @IsCoquasiorderedSemigroup (Fin 2) (eqSetoid (Fin 2)) (finAddMul 2) (finNeApart 2)
        (∅ : SetRel (Fin 2) (Fin 2)) ∧
      ¬ ∃ φ : Quotient (@cblSetoid (Fin 2) (eqSetoid (Fin 2)) (finNeApart 2)
          hSemi.toIsApartness (∅ : SetRel (Fin 2) (Fin 2)) hEmptyCq) → Fin 2,
        φ ∘ Quotient.mk (@cblSetoid (Fin 2) (eqSetoid (Fin 2)) (finNeApart 2)
          hSemi.toIsApartness (∅ : SetRel (Fin 2) (Fin 2)) hEmptyCq) = id := by
  dsimp only
  let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
  let _ : Mul (Fin 2) := finAddMul 2
  let hSemi := fin_add_isApartSemigroup 2
  let hEmptyCq : IsCoquasiorder (finNeApart 2) (∅ : SetRel (Fin 2) (Fin 2)) :=
    ⟨fun _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩
  refine ⟨⟨⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩, fun _ _ ↦ rfl⟩, fun ⟨_, _⟩ h ↦ h,
    ⟨hSemi, hEmptyCq, fun _ _ _ _ h ↦ False.elim h⟩, ?_⟩
  rintro ⟨φ, hcomp⟩
  have hq : Quotient.mk (@cblSetoid (Fin 2) (eqSetoid (Fin 2)) (finNeApart 2)
      hSemi.toIsApartness (∅ : SetRel (Fin 2) (Fin 2)) hEmptyCq) 0 =
      Quotient.mk (@cblSetoid (Fin 2) (eqSetoid (Fin 2)) (finNeApart 2)
      hSemi.toIsApartness (∅ : SetRel (Fin 2) (Fin 2)) hEmptyCq) 1 := by
    let _ : IsApartness (finNeApart 2) := hSemi.toIsApartness
    refine Quotient.sound ((cblSetoid_r_iff (finNeApart 2) hEmptyCq).mpr ⟨fun h ↦ h, fun h ↦ h⟩)
  have h01 : (0 : Fin 2) = 1 :=
    (congrFun hcomp 0).symm.trans ((congrArg φ hq).trans (congrFun hcomp 1))
  exact absurd h01 (by decide)

/-- Erratum 6 (`\ref{ch-msa-basicfactor1}` (i)–(ii)):
`(i)` on `S = (Fin 3, +, finNeApart 3)` with co-congruence `κ = ∅` and se-mapping
`f = ![0, 0, 1]`, `κ ∩ ker f = ∅` holds yet `setoidKer f` is not multiplicatively compatible;
`(ii)` on `S = T = (Fin 2, +, finNeApart 2)` with `κ = ∅` and `f = id`, `f` is an se-homomorphism
yet `basicfactorLiftEq id` is not an se-homomorphism. -/
@[constructive_zf]
theorem erratum_basicfactor1_i_and_ii :
    let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
    let _ : Mul (Fin 3) := finAddMul 3
    let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
    let _ : Mul (Fin 2) := finAddMul 2
    let f3 : Fin 3 → Fin 2 := fun x ↦ if x = 2 then 1 else 0
    let hDisj2 : ∀ ⦃x y : Fin 2⦄, id x = id y → (x, y) ∉ (∅ : SetRel (Fin 2) (Fin 2)) :=
      fun _ _ _ h ↦ h
    @IsApartSemigroup (Fin 3) (eqSetoid (Fin 3)) (finAddMul 3) (finNeApart 3) ∧
      @IsCocongruence (Fin 3) (finAddMul 3) (finNeApart 3) ∅ ∧
      @IsSEMap (Fin 3) (Fin 2) (eqSetoid (Fin 3)) (eqSetoid (Fin 2))
        (finNeApart 3) (finNeApart 2) f3 ∧
      (∀ ⦃x y : Fin 3⦄, (setoidKer (sT := eqSetoid (Fin 2)) f3).r x y →
        (x, y) ∉ (∅ : SetRel (Fin 3) (Fin 3))) ∧
      ¬ (∀ ⦃w x y z : Fin 3⦄,
          (setoidKer (sT := eqSetoid (Fin 2)) f3).r w x →
          (setoidKer (sT := eqSetoid (Fin 2)) f3).r y z →
          (setoidKer (sT := eqSetoid (Fin 2)) f3).r (w + y) (x + z)) ∧
      ¬ @IsSEHom (Quotient (setoidKer (sT := eqSetoid (Fin 2)) (id : Fin 2 → Fin 2))) (Fin 2)
          (eqSetoid _) (eqSetoid (Fin 2))
          (setoidKerMulEq id fun _ _ ↦ rfl) (finAddMul 2)
          (bhmApart (setoidKer (sT := eqSetoid (Fin 2)) id) ∅
            (fun _ _ _ h ↦ False.elim h) hDisj2)
          (finNeApart 2) (basicfactorLiftEq id) := by
  dsimp only
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  let _ : Mul (Fin 3) := finAddMul 3
  let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
  let _ : Mul (Fin 2) := finAddMul 2
  let f3 : Fin 3 → Fin 2 := fun x ↦ if x = 2 then 1 else 0
  refine ⟨fin_add_isApartSemigroup 3,
    ⟨⟨⟨fun _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩, ⟨fun _ _ h ↦ False.elim h⟩⟩,
     fun _ _ _ _ h ↦ False.elim h⟩,
    ⟨fun _ _ h ↦ congrArg f3 h, fun x y h ↦ by
      rw [mem_finNeApart_iff] at h ⊢
      revert h; decide +revert⟩,
    fun _ _ _ h ↦ h, fun hmul ↦ ?_, fun hse ↦ ?_⟩
  · have h01 : (setoidKer (sT := eqSetoid (Fin 2)) f3).r 0 1 := rfl
    have h11 : (setoidKer (sT := eqSetoid (Fin 2)) f3).r 1 1 := rfl
    have hne := hmul h01 h11
    change f3 (0 + 1) = f3 (1 + 1) at hne
    exact absurd hne (by decide)
  · have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ (∅ : SetRel (Fin 2) (Fin 2)) :=
      hse.1.2 (x := Quotient.mk _ 0) (y := Quotient.mk _ 1) (by rw [mem_finNeApart_iff]; decide)
    exact h01

/-- Counterexample map `![1, 0, 0] : Fin 3 → Fin 2` for Erratum 7 (`\ref{ch-msa-cp12}`). -/
@[constructive_zf]
def errCp12Map (x : Fin 3) : Fin 2 :=
  if x = 0 then 1 else 0

@[constructive_zf]
theorem errCp12Map_isSEMap :
    @IsSEMap (Fin 3) (Fin 2) (eqSetoid (Fin 3)) (eqSetoid (Fin 2))
      (finNeApart 3) (finNeApart 2) errCp12Map := by
  refine ⟨fun _ _ h ↦ congrArg errCp12Map h, fun x y h ↦ ?_⟩
  rw [mem_finNeApart_iff] at h ⊢
  revert x y h; decide

/-- Erratum 7 (`\ref{ch-msa-cp12}`): with `S = (Fin 3, +, finNeApart 3)`, `T = (Fin 2, min,
finNeApart 2, fin2LtRel)`, and `f = ![1, 0, 0]`, `f` is an `IsSEMap` yet `pullbackRel fin2LtRel f`
fails co-compatibility (`(i)`), its symmetrization fails co-congruence (`(ii)`), and `cp11Lift`
fails multiplication preservation (`(v)`). -/
@[constructive_zf]
theorem erratum_cp12_not_coCompat_and_not_hom :
    let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
    let _ : Mul (Fin 3) := finAddMul 3
    let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
    let _ : Mul (Fin 2) := fin2MinMul
    let hS := fin_add_isApartSemigroup 3
    let hT := fin2_isCoorderedSemigroup.isCoquasiorderedSemigroup
    let hμS := @cp11_pullbackRel_isCoquasiorder (Fin 3) (Fin 2) (eqSetoid _) (eqSetoid _)
      (finNeApart 3) (finNeApart 2) fin2LtRel hT.2.1 errCp12Map errCp12Map_isSEMap
    let ψ := @cp11Lift (Fin 3) (Fin 2) (eqSetoid _) (eqSetoid _) (finNeApart 3) (finNeApart 2)
      hS.toIsApartness hT.1.toIsApartness fin2LtRel hT.2.1 errCp12Map hμS
    ¬ @IsCoCompat (Fin 3) (finAddMul 3) (pullbackRel fin2LtRel errCp12Map) ∧
      ¬ @IsCocongruence (Fin 3) (finAddMul 3) (finNeApart 3)
          (pullbackRel fin2LtRel errCp12Map ∪ (pullbackRel fin2LtRel errCp12Map).inv) ∧
      (ψ (Quotient.mk (@cblSetoid (Fin 3) (eqSetoid _) (finNeApart 3)
          hS.toIsApartness (pullbackRel fin2LtRel errCp12Map) hμS) ((1 : Fin 3) + 2)) ≠
        (cblQuotMul hT).mul
          (ψ (Quotient.mk (@cblSetoid (Fin 3) (eqSetoid _) (finNeApart 3)
            hS.toIsApartness (pullbackRel fin2LtRel errCp12Map) hμS) 1))
          (ψ (Quotient.mk (@cblSetoid (Fin 3) (eqSetoid _) (finNeApart 3)
            hS.toIsApartness (pullbackRel fin2LtRel errCp12Map) hμS) 2))) := by
  dsimp only
  let _ : Setoid (Fin 3) := eqSetoid (Fin 3)
  let _ : Mul (Fin 3) := finAddMul 3
  let _ : Setoid (Fin 2) := eqSetoid (Fin 2)
  let _ : Mul (Fin 2) := fin2MinMul
  let hS := fin_add_isApartSemigroup 3
  let hT := fin2_isCoorderedSemigroup.isCoquasiorderedSemigroup
  let _ : IsApartness (finNeApart 3) := hS.toIsApartness
  let _ : IsApartness (finNeApart 2) := hT.1.toIsApartness
  refine ⟨fun hc ↦ ?_, fun hcc ↦ ?_, fun hEq ↦ ?_⟩
  · have hmem : ((1 : Fin 3) + 1, (1 : Fin 3) + 2) ∈ pullbackRel fin2LtRel errCp12Map := by
      rw [mem_pullbackRel_iff, mem_fin2LtRel_iff]; decide
    rcases hc hmem with h1 | h2
    · rw [mem_pullbackRel_iff, mem_fin2LtRel_iff] at h1; exact absurd h1 (by decide)
    · rw [mem_pullbackRel_iff, mem_fin2LtRel_iff] at h2; exact absurd h2 (by decide)
  · have hmem : ((1 : Fin 3) + 1, (1 : Fin 3) + 2) ∈
        pullbackRel fin2LtRel errCp12Map ∪ (pullbackRel fin2LtRel errCp12Map).inv := by
      left; rw [mem_pullbackRel_iff, mem_fin2LtRel_iff]; decide
    rcases hcc.2 hmem with (h1 | h1) | (h2 | h2)
    · rw [mem_pullbackRel_iff, mem_fin2LtRel_iff] at h1; exact absurd h1 (by decide)
    · rw [SetRel.mem_inv, mem_pullbackRel_iff, mem_fin2LtRel_iff] at h1
      exact absurd h1 (by decide)
    · rw [mem_pullbackRel_iff, mem_fin2LtRel_iff] at h2; exact absurd h2 (by decide)
    · rw [SetRel.mem_inv, mem_pullbackRel_iff, mem_fin2LtRel_iff] at h2
      exact absurd h2 (by decide)
  · have hr := (cblSetoid_r_iff (finNeApart 2) hT.2.1).mp (Quotient.exact hEq)
    exact hr.2 (by rw [mem_fin2LtRel_iff]; decide)

end ErrataCounterexamples

end Papers.arxiv_2304_07290
