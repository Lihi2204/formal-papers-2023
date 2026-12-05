module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Freddie Manners, Terence Tao,
   "Sumsets and entropy revisited", arXiv:2306.13403, https://arxiv.org/abs/2306.13403, DOI:
   https://doi.org/10.1002/rsa.21252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PFRConjecture

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Affine Coordinate Spaces and Skew Dimension

This module formalizes affine coordinate spaces, the inductive skew-dimension (query complexity)
predicates, the comparison `skewDim A ≤ realAffineDim A`, and separating witnesses from
Section 1.2 of Green–Manners–Tao, *Sumsets and entropy revisited* (`arXiv:2306.13403`).

## Main declarations

- `Papers.arxiv_2306_13403.AffineCoordSpace`,
  `Papers.arxiv_2306_13403.instSetLikeAffineCoordSpace`,
  `Papers.arxiv_2306_13403.mem_affineCoordSpace_iff`,
  `Papers.arxiv_2306_13403.AffineCoordSpace.univ`,
  `Papers.arxiv_2306_13403.AffineCoordSpace.fixCoord`,
  `Papers.arxiv_2306_13403.exampleAffineCoordSpace`: affine coordinate spaces in `Fin D → ℤ`
  obtained by fixing a subset of coordinates.
- `Papers.arxiv_2306_13403.HasSkewDimLe`, `Papers.arxiv_2306_13403.HasSkewDimLeIn`,
  `Papers.arxiv_2306_13403.hasSkewDimLeIn_iff_hasSkewDimLe`: inductive skew-dimension predicates,
  shown invariant under restricting to unfixed coordinates of any ambient `AffineCoordSpace D`.
- `Papers.arxiv_2306_13403.skewDim`, `Papers.arxiv_2306_13403.skewDim_def`,
  `Papers.arxiv_2306_13403.skewDim_le_iff`, `Papers.arxiv_2306_13403.skewDim_eq_zero_iff`,
  `Papers.arxiv_2306_13403.skewDim_mono`, `Papers.arxiv_2306_13403.skewDim_vadd`,
  `Papers.arxiv_2306_13403.skewDim_neg`, `Papers.arxiv_2306_13403.skewDim_le_succ_iff`,
  `Papers.arxiv_2306_13403.skewDim_le_succ_iff_unfixed`: skew-dimension API.
- `Papers.arxiv_2306_13403.skewDim_le_realAffineDim`, `Papers.arxiv_2306_13403.skewDim_le_dim`,
  `Papers.arxiv_2306_13403.skewDim_lt_realAffineDim_witness`,
  `Papers.arxiv_2306_13403.skewDim_stdBasis_fin_two`,
  `Papers.arxiv_2306_13403.not_hasSkewDimLeIn_of_not_subset_witness`: comparison
  `dim_* A ≤ dim A` and separating witnesses.

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Section 1.2 (lines 275–281, 301): `AffineCoordSpace`, `HasSkewDimLe`, `HasSkewDimLeIn`,
  `skewDim`, `skewDim_le_realAffineDim`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise
open Finset

namespace Papers.arxiv_2306_13403

section AffineCoordSpaces

/-- An *affine coordinate space* in `Fin D → ℤ`, obtained by fixing the values of a (possibly
empty) set of coordinates. Represented canonically by `coords : Fin D → Option ℤ`, where
`coords i = some c` fixes coordinate `i` to `c` and `coords i = none` leaves it free. -/
@[ext]
structure AffineCoordSpace (D : ℕ) where
  /-- Prescribed fixed value (`some c`) or free coordinate (`none`) at each index. -/
  coords : Fin D → Option ℤ

/-- Membership instance viewing an `AffineCoordSpace D` as a set of vectors in `Fin D → ℤ`. -/
instance instSetLikeAffineCoordSpace {D : ℕ} : SetLike (AffineCoordSpace D) (Fin D → ℤ) where
  coe V := { x : Fin D → ℤ | ∀ i c, V.coords i = some c → x i = c }
  coe_injective V₁ V₂ h := by
    ext i
    have hmem : ∀ x : Fin D → ℤ,
        (∀ j c, V₁.coords j = some c → x j = c) ↔
          (∀ j c, V₂.coords j = some c → x j = c) := fun x ↦ by
      have hx := Set.ext_iff.mp h x
      simpa only [Set.mem_ofPred_eq] using hx
    let base₁ : Fin D → ℤ := fun j ↦ (V₁.coords j).getD 0
    let base₂ : Fin D → ℤ := fun j ↦ (V₂.coords j).getD 0
    have hb₁ : ∀ j c, V₁.coords j = some c → base₁ j = c := fun j c hj ↦ by
      simp [base₁, hj]
    have hb₂ : ∀ j c, V₂.coords j = some c → base₂ j = c := fun j c hj ↦ by
      simp [base₂, hj]
    cases h₁ : V₁.coords i with
    | none =>
      cases h₂ : V₂.coords i with
      | none => rfl
      | some c₂ =>
        let y : Fin D → ℤ := Function.update base₁ i (c₂ + 1)
        have hy₁ : ∀ j c, V₁.coords j = some c → y j = c := fun j c hj ↦ by
          by_cases hji : j = i
          · subst hji; rw [hj] at h₁; cases h₁
          · simp [y, hji, hb₁ j c hj]
        have hy₂ := (hmem y).mp hy₁ i c₂ h₂
        have hyi : y i = c₂ + 1 := Function.update_self i (c₂ + 1) base₁
        omega
    | some c₁ =>
      cases h₂ : V₂.coords i with
      | none =>
        let y : Fin D → ℤ := Function.update base₂ i (c₁ + 1)
        have hy₂ : ∀ j c, V₂.coords j = some c → y j = c := fun j c hj ↦ by
          by_cases hji : j = i
          · subst hji; rw [hj] at h₂; cases h₂
          · simp [y, hji, hb₂ j c hj]
        have hy₁ := (hmem y).mpr hy₂ i c₁ h₁
        have hyi : y i = c₁ + 1 := Function.update_self i (c₁ + 1) base₂
        omega
      | some c₂ =>
        have h12 := (hmem base₁).mp hb₁ i c₂ h₂
        have hb1i : base₁ i = c₁ := hb₁ i c₁ h₁
        rw [hb1i] at h12
        rw [h12]

/-- Membership characterization for an `AffineCoordSpace`. -/
@[grind =]
theorem mem_affineCoordSpace_iff {D : ℕ} {V : AffineCoordSpace D} {x : Fin D → ℤ} :
    x ∈ V ↔ ∀ i c, V.coords i = some c → x i = c :=
  Iff.rfl

/-- The full space `ℤ^D` viewed as an affine coordinate space with no fixed coordinates. -/
def AffineCoordSpace.univ (D : ℕ) : AffineCoordSpace D := ⟨fun _ ↦ none⟩

/-- Every vector in `Fin D → ℤ` belongs to `AffineCoordSpace.univ D`. -/
@[simp]
theorem AffineCoordSpace.mem_univ {D : ℕ} (x : Fin D → ℤ) : x ∈ AffineCoordSpace.univ D :=
  fun _ _ h ↦ by cases h

/-- Restricting an affine coordinate space `V` by fixing coordinate `i` to `n`. -/
def AffineCoordSpace.fixCoord {D : ℕ} (V : AffineCoordSpace D) (i : Fin D) (n : ℤ) :
    AffineCoordSpace D :=
  ⟨Function.update V.coords i (some n)⟩

/-- Membership characterization after fixing an additional coordinate in `AffineCoordSpace`. -/
@[simp]
theorem AffineCoordSpace.mem_fixCoord_iff {D : ℕ} {V : AffineCoordSpace D} {i : Fin D} {n : ℤ}
    {x : Fin D → ℤ} :
    x ∈ V.fixCoord i n ↔ x i = n ∧ ∀ j ≠ i, ∀ c, V.coords j = some c → x j = c := by
  simp only [mem_affineCoordSpace_iff, AffineCoordSpace.fixCoord]
  constructor
  · intro h
    refine ⟨h i n (Function.update_self i (some n) V.coords), fun j hji c hj ↦ ?_⟩
    exact h j c (by rw [Function.update_of_ne hji, hj])
  · rintro ⟨hxi, hrest⟩ j c hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      injection hj with hcn
      rw [hxi, hcn]
    · rw [Function.update_of_ne hji] at hj
      exact hrest j hji c hj

/-- Example affine coordinate space `{(2, -1, x₃) : x₃ ∈ ℤ} ⊆ ℤ³`. -/
def exampleAffineCoordSpace : AffineCoordSpace 3 :=
  ⟨![some 2, some (-1), none]⟩

/-- Membership characterization for `exampleAffineCoordSpace`. -/
@[simp]
theorem mem_exampleAffineCoordSpace_iff (x : Fin 3 → ℤ) :
    x ∈ exampleAffineCoordSpace ↔ x 0 = 2 ∧ x 1 = -1 := by
  simp only [mem_affineCoordSpace_iff, exampleAffineCoordSpace]
  constructor
  · intro h
    exact ⟨h 0 2 rfl, h 1 (-1) rfl⟩
  · rintro ⟨h0, h1⟩ i c hic
    fin_cases i <;> simp_all

end AffineCoordSpaces

section SkewDimension

/-- Inductive predicate `HasSkewDimLe r A` meaning that the skew-dimension (query complexity) of
`A : Finset (Fin D → ℤ)` is at most `r`: either `A.card ≤ 1` (empty or singleton), or `r = r' + 1`
and there is a coordinate `i : Fin D` such that every fiber `A.filter (fun x ↦ x i = n)` satisfies
`HasSkewDimLe r'`. -/
inductive HasSkewDimLe {D : ℕ} : ℕ → Finset (Fin D → ℤ) → Prop
  | subsingleton (r : ℕ) {A : Finset (Fin D → ℤ)} (hA : A.card ≤ 1) : HasSkewDimLe r A
  | step {r : ℕ} {A : Finset (Fin D → ℤ)} (i : Fin D)
      (hi : ∀ n : ℤ, HasSkewDimLe r (A.filter fun x ↦ x i = n)) : HasSkewDimLe (r + 1) A

/-- Ambient-space-relative inductive skew-dimension predicate `HasSkewDimLeIn V r A`, permitting
only coordinate maps `x ↦ x i` along coordinates unfixed in `V` (`V.coords i = none`). -/
inductive HasSkewDimLeIn {D : ℕ} (V : AffineCoordSpace D) : ℕ → Finset (Fin D → ℤ) → Prop
  | subsingleton (r : ℕ) {A : Finset (Fin D → ℤ)} (hA : A.card ≤ 1) : HasSkewDimLeIn V r A
  | step {r : ℕ} {A : Finset (Fin D → ℤ)} (i : Fin D) (hiV : V.coords i = none)
      (hi : ∀ n : ℤ, HasSkewDimLeIn V r (A.filter fun x ↦ x i = n)) :
      HasSkewDimLeIn V (r + 1) A

/-- Base case of `HasSkewDimLe`: `HasSkewDimLe 0 A ↔ A.card ≤ 1`. -/
@[simp]
theorem hasSkewDimLe_zero_iff {D : ℕ} {A : Finset (Fin D → ℤ)} :
    HasSkewDimLe 0 A ↔ A.card ≤ 1 := by
  constructor
  · intro h; cases h with | subsingleton _ hA => exact hA
  · exact HasSkewDimLe.subsingleton 0

/-- Step characterization of `HasSkewDimLe`. -/
theorem hasSkewDimLe_succ_iff {D : ℕ} {r : ℕ} {A : Finset (Fin D → ℤ)} :
    HasSkewDimLe (r + 1) A ↔
      A.card ≤ 1 ∨ ∃ i : Fin D, ∀ n : ℤ, HasSkewDimLe r (A.filter fun x ↦ x i = n) := by
  constructor
  · intro h
    cases h with
    | subsingleton _ hA => exact Or.inl hA
    | step i hi => exact Or.inr ⟨i, hi⟩
  · rintro (hA | ⟨i, hi⟩)
    · exact HasSkewDimLe.subsingleton (r + 1) hA
    · exact HasSkewDimLe.step i hi

/-- Base case of `HasSkewDimLeIn`: `HasSkewDimLeIn V 0 A ↔ A.card ≤ 1`. -/
@[simp]
theorem hasSkewDimLeIn_zero_iff {D : ℕ} {V : AffineCoordSpace D} {A : Finset (Fin D → ℤ)} :
    HasSkewDimLeIn V 0 A ↔ A.card ≤ 1 := by
  constructor
  · intro h; cases h with | subsingleton _ hA => exact hA
  · exact HasSkewDimLeIn.subsingleton 0

/-- Step characterization of `HasSkewDimLeIn`. -/
theorem hasSkewDimLeIn_succ_iff {D : ℕ} {V : AffineCoordSpace D} {r : ℕ}
    {A : Finset (Fin D → ℤ)} :
    HasSkewDimLeIn V (r + 1) A ↔
      A.card ≤ 1 ∨ ∃ i : Fin D, V.coords i = none ∧
        ∀ n : ℤ, HasSkewDimLeIn V r (A.filter fun x ↦ x i = n) := by
  constructor
  · intro h
    cases h with
    | subsingleton _ hA => exact Or.inl hA
    | step i hiV hi => exact Or.inr ⟨i, hiV, hi⟩
  · rintro (hA | ⟨i, hiV, hi⟩)
    · exact HasSkewDimLeIn.subsingleton (r + 1) hA
    · exact HasSkewDimLeIn.step i hiV hi

private lemma hasSkewDimLe_succ_of_hasSkewDimLe {D : ℕ} {r : ℕ} {A : Finset (Fin D → ℤ)}
    (h : HasSkewDimLe r A) : HasSkewDimLe (r + 1) A := by
  induction h with
  | subsingleton r hA => exact HasSkewDimLe.subsingleton (r + 1) hA
  | step i _ ih => exact HasSkewDimLe.step i ih

/-- `HasSkewDimLe` is monotone in the dimension bound `r`. -/
theorem HasSkewDimLe.mono_right {D : ℕ} {r s : ℕ} {A : Finset (Fin D → ℤ)}
    (hrs : r ≤ s) (h : HasSkewDimLe r A) : HasSkewDimLe s A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  induction k with
  | zero => simpa using h
  | succ k ih => exact hasSkewDimLe_succ_of_hasSkewDimLe (ih (by omega))

/-- `HasSkewDimLe` is monotone with respect to subset inclusion. -/
theorem HasSkewDimLe.mono_left {D : ℕ} {r : ℕ} {A B : Finset (Fin D → ℤ)}
    (hAB : A ⊆ B) (hB : HasSkewDimLe r B) : HasSkewDimLe r A := by
  induction hB generalizing A with
  | subsingleton r hcard =>
    exact HasSkewDimLe.subsingleton r ((Finset.card_le_card hAB).trans hcard)
  | step i _ ih =>
    exact HasSkewDimLe.step i fun n ↦ ih n (Finset.filter_subset_filter _ hAB)

private lemma hasSkewDimLeIn_succ_of_hasSkewDimLeIn {D : ℕ} {V : AffineCoordSpace D} {r : ℕ}
    {A : Finset (Fin D → ℤ)} (h : HasSkewDimLeIn V r A) : HasSkewDimLeIn V (r + 1) A := by
  induction h with
  | subsingleton r hA => exact HasSkewDimLeIn.subsingleton (r + 1) hA
  | step i hiV _ ih => exact HasSkewDimLeIn.step i hiV ih

/-- `HasSkewDimLeIn` is monotone in the dimension bound `r`. -/
theorem HasSkewDimLeIn.mono_right {D : ℕ} {V : AffineCoordSpace D} {r s : ℕ}
    {A : Finset (Fin D → ℤ)} (hrs : r ≤ s) (h : HasSkewDimLeIn V r A) :
    HasSkewDimLeIn V s A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  induction k with
  | zero => simpa using h
  | succ k ih => exact hasSkewDimLeIn_succ_of_hasSkewDimLeIn (ih (by omega))

/-- `HasSkewDimLeIn` is monotone with respect to subset inclusion. -/
theorem HasSkewDimLeIn.mono_left {D : ℕ} {V : AffineCoordSpace D} {r : ℕ}
    {A B : Finset (Fin D → ℤ)} (hAB : A ⊆ B) (hB : HasSkewDimLeIn V r B) :
    HasSkewDimLeIn V r A := by
  induction hB generalizing A with
  | subsingleton r hcard =>
    exact HasSkewDimLeIn.subsingleton r ((Finset.card_le_card hAB).trans hcard)
  | step i hiV _ ih =>
    exact HasSkewDimLeIn.step i hiV fun n ↦ ih n (Finset.filter_subset_filter _ hAB)

/-- Any `HasSkewDimLeIn V r A` witness yields `HasSkewDimLe r A`. -/
theorem HasSkewDimLeIn.toHasSkewDimLe {D : ℕ} {V : AffineCoordSpace D} {r : ℕ}
    {A : Finset (Fin D → ℤ)} (h : HasSkewDimLeIn V r A) : HasSkewDimLe r A := by
  induction h with
  | subsingleton r hA => exact HasSkewDimLe.subsingleton r hA
  | step i _ _ ih => exact HasSkewDimLe.step i ih

/-- For any finite subset `A` of an affine coordinate space `V`, `HasSkewDimLeIn V r A` coincides
with `HasSkewDimLe r A`. -/
theorem hasSkewDimLeIn_iff_hasSkewDimLe {D : ℕ} {V : AffineCoordSpace D}
    {A : Finset (Fin D → ℤ)} (hAV : (A : Set (Fin D → ℤ)) ⊆ V) {r : ℕ} :
    HasSkewDimLeIn V r A ↔ HasSkewDimLe r A := by
  refine ⟨HasSkewDimLeIn.toHasSkewDimLe, fun h ↦ ?_⟩
  induction r generalizing A with
  | zero =>
    rw [hasSkewDimLeIn_zero_iff]
    exact hasSkewDimLe_zero_iff.mp h
  | succ r ih =>
    rcases le_or_gt A.card 1 with hA1 | hA2
    · exact HasSkewDimLeIn.subsingleton (r + 1) hA1
    · obtain ⟨i, hi⟩ := (hasSkewDimLe_succ_iff.mp h).resolve_left (not_le_of_gt hA2)
      cases hVi : V.coords i with
      | none =>
        refine HasSkewDimLeIn.step i hVi fun n ↦ ih ?_ (hi n)
        exact (Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hAV
      | some c =>
        have hfil : A.filter (fun x ↦ x i = c) = A := by
          ext x
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hx
          exact (mem_affineCoordSpace_iff.mp (hAV hx)) i c hVi
        have hr : HasSkewDimLe r A := hfil ▸ hi c
        exact hasSkewDimLeIn_succ_of_hasSkewDimLeIn (ih hAV hr)

private lemma hasSkewDimLe_of_constant_outside {D : ℕ} (coords : Finset (Fin D))
    (A : Finset (Fin D → ℤ))
    (hconst : ∀ a ∈ A, ∀ b ∈ A, ∀ i, i ∉ coords → a i = b i) :
    HasSkewDimLe coords.card A := by
  induction hn : coords.card using Nat.strongRecOn generalizing coords A with
  | ind n ih =>
    rcases le_or_gt A.card 1 with hA1 | hA2
    · exact HasSkewDimLe.subsingleton n hA1
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hA2
      have hex : ∃ i : Fin D, a i ≠ b i := by
        by_contra hforall
        push Not at hforall
        exact hab (funext hforall)
      obtain ⟨i, hi⟩ := hex
      have hi_mem : i ∈ coords := by
        by_contra hnot
        exact hi (hconst a ha b hb i hnot)
      have hcard_erase : (coords.erase i).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hi_mem
      have hpn : n = (coords.erase i).card + 1 := by
        rw [← hn, Finset.card_erase_add_one hi_mem]
      rw [hpn]
      refine HasSkewDimLe.step i fun m ↦ ih (coords.erase i).card hcard_erase (coords.erase i)
        (A.filter fun x ↦ x i = m) ?_ rfl
      intro u hu v hv j hj
      rw [Finset.mem_filter] at hu hv
      rw [Finset.mem_erase, not_and_or] at hj
      rcases hj with hj_eq | hj_not
      · have hji : j = i := not_ne_iff.mp hj_eq
        subst hji
        rw [hu.2, hv.2]
      · exact hconst u hu.1 v hv.1 j hj_not

private lemma exists_hasSkewDimLe {D : ℕ} (A : Finset (Fin D → ℤ)) :
    ∃ r : ℕ, HasSkewDimLe r A := by
  refine ⟨(Finset.univ : Finset (Fin D)).card, hasSkewDimLe_of_constant_outside Finset.univ A ?_⟩
  intro _ _ _ _ i hi
  exact (hi (Finset.mem_univ i)).elim

/-- The *skew-dimension* (query complexity) $\dim_*(A)$ of a finite subset `A ⊆ Fin D → ℤ`,
defined as the least `r : ℕ` such that `HasSkewDimLe r A`. -/
noncomputable def skewDim {D : ℕ} (A : Finset (Fin D → ℤ)) : ℕ :=
  sInf { r : ℕ | HasSkewDimLe r A }

/-- Definitional unfolding of `Finset.skewDim`. -/
theorem skewDim_def {D : ℕ} (A : Finset (Fin D → ℤ)) :
    skewDim A = sInf { r : ℕ | HasSkewDimLe r A } :=
  rfl

/-- `skewDim A` satisfies `HasSkewDimLe (skewDim A) A`. -/
theorem hasSkewDimLe_skewDim {D : ℕ} (A : Finset (Fin D → ℤ)) :
    HasSkewDimLe (skewDim A) A :=
  Nat.sInf_mem (s := { r : ℕ | HasSkewDimLe r A }) (exists_hasSkewDimLe A)

/-- Characterization `skewDim A ≤ r ↔ HasSkewDimLe r A`. -/
theorem skewDim_le_iff {D : ℕ} {A : Finset (Fin D → ℤ)} {r : ℕ} :
    skewDim A ≤ r ↔ HasSkewDimLe r A :=
  ⟨fun h ↦ (hasSkewDimLe_skewDim A).mono_right h, fun h ↦ Nat.sInf_le h⟩

/-- `skewDim A = 0` if and only if `A` is empty or a singleton. -/
@[simp, grind =]
theorem skewDim_eq_zero_iff {D : ℕ} {A : Finset (Fin D → ℤ)} :
    skewDim A = 0 ↔ A.card ≤ 1 := by
  rw [← Nat.le_zero, skewDim_le_iff, hasSkewDimLe_zero_iff]

/-- Skew-dimension of the empty set is `0`. -/
@[simp, grind =]
theorem skewDim_empty {D : ℕ} : skewDim (∅ : Finset (Fin D → ℤ)) = 0 := by
  simp

/-- Skew-dimension of a singleton is `0`. -/
@[simp, grind =]
theorem skewDim_singleton {D : ℕ} (a : Fin D → ℤ) :
    skewDim ({a} : Finset (Fin D → ℤ)) = 0 := by
  simp

/-- Skew-dimension is monotone with respect to subset inclusion. -/
theorem skewDim_mono {D : ℕ} {A B : Finset (Fin D → ℤ)} (hAB : A ⊆ B) :
    skewDim A ≤ skewDim B :=
  skewDim_le_iff.mpr ((hasSkewDimLe_skewDim B).mono_left hAB)

/-- Inductive step characterization for `skewDim A ≤ r + 1`. -/
theorem skewDim_le_succ_iff {D : ℕ} {A : Finset (Fin D → ℤ)} {r : ℕ} :
    skewDim A ≤ r + 1 ↔
      A.card ≤ 1 ∨ ∃ i : Fin D, ∀ n : ℤ, skewDim (A.filter fun x ↦ x i = n) ≤ r := by
  simp only [skewDim_le_iff]
  exact hasSkewDimLe_succ_iff

/-- Unfixed-coordinate characterization of `skewDim A ≤ r + 1` relative to any ambient
`AffineCoordSpace` containing `A`. -/
theorem skewDim_le_succ_iff_unfixed {D : ℕ} {V : AffineCoordSpace D}
    {A : Finset (Fin D → ℤ)} (hAV : (A : Set (Fin D → ℤ)) ⊆ V) {r : ℕ} :
    skewDim A ≤ r + 1 ↔
      A.card ≤ 1 ∨ ∃ i : Fin D, V.coords i = none ∧
        ∀ n : ℤ, skewDim (A.filter fun x ↦ x i = n) ≤ r := by
  rw [skewDim_le_iff, ← hasSkewDimLeIn_iff_hasSkewDimLe hAV, hasSkewDimLeIn_succ_iff]
  constructor
  · rintro (hA1 | ⟨i, hiV, hi⟩)
    · exact Or.inl hA1
    · refine Or.inr ⟨i, hiV, fun n ↦ skewDim_le_iff.mpr ?_⟩
      exact (hasSkewDimLeIn_iff_hasSkewDimLe
        ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hAV)).mp (hi n)
  · rintro (hA1 | ⟨i, hiV, hi⟩)
    · exact Or.inl hA1
    · refine Or.inr ⟨i, hiV, fun n ↦ ?_⟩
      exact (hasSkewDimLeIn_iff_hasSkewDimLe
        ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hAV)).mpr
        (skewDim_le_iff.mp (hi n))

private lemma filter_vadd_coord {D : ℕ} (x : Fin D → ℤ) (A : Finset (Fin D → ℤ)) (i : Fin D)
    (n : ℤ) :
    (x +ᵥ A).filter (fun y ↦ y i = n) = x +ᵥ (A.filter fun y ↦ y i = n - x i) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hyi⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    change x i + a i = n at hyi
    linarith
  · rintro ⟨a, ⟨ha, hai⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    change x i + a i = n
    linarith

private lemma hasSkewDimLe_vadd {D : ℕ} {r : ℕ} (x : Fin D → ℤ) (A : Finset (Fin D → ℤ))
    (hA : HasSkewDimLe r A) : HasSkewDimLe r (x +ᵥ A) := by
  induction hA generalizing x with
  | subsingleton r hcard =>
    exact HasSkewDimLe.subsingleton r (by simpa [Finset.card_vadd_finset] using hcard)
  | step i _ ih =>
    refine HasSkewDimLe.step i fun n ↦ ?_
    rw [filter_vadd_coord]
    exact ih (n - x i) x

/-- Skew-dimension is invariant under translation. -/
@[simp, grind =]
theorem skewDim_vadd {D : ℕ} (x : Fin D → ℤ) (A : Finset (Fin D → ℤ)) :
    skewDim (x +ᵥ A) = skewDim A := by
  refine le_antisymm ?_ ?_
  · exact skewDim_le_iff.mpr (hasSkewDimLe_vadd x A (hasSkewDimLe_skewDim A))
  · have hback : -x +ᵥ (x +ᵥ A) = A := by simp
    have h := hasSkewDimLe_vadd (-x) (x +ᵥ A) (hasSkewDimLe_skewDim (x +ᵥ A))
    rw [hback] at h
    exact skewDim_le_iff.mpr h

private lemma filter_neg_coord {D : ℕ} (A : Finset (Fin D → ℤ)) (i : Fin D) (n : ℤ) :
    (-A).filter (fun y ↦ y i = n) = -(A.filter fun y ↦ y i = -n) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_neg]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hyi⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    change -(a i) = n at hyi
    linarith
  · rintro ⟨a, ⟨ha, hai⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    change -(a i) = n
    linarith

private lemma hasSkewDimLe_neg {D : ℕ} {r : ℕ} (A : Finset (Fin D → ℤ))
    (hA : HasSkewDimLe r A) : HasSkewDimLe r (-A) := by
  induction hA with
  | subsingleton r hcard =>
    exact HasSkewDimLe.subsingleton r (by simpa [Finset.card_neg] using hcard)
  | step i _ ih =>
    refine HasSkewDimLe.step i fun n ↦ ?_
    rw [filter_neg_coord]
    exact ih (-n)

/-- Skew-dimension is invariant under negation. -/
@[simp, grind =]
theorem skewDim_neg {D : ℕ} (A : Finset (Fin D → ℤ)) :
    skewDim (-A) = skewDim A := by
  refine le_antisymm ?_ ?_
  · exact skewDim_le_iff.mpr (hasSkewDimLe_neg A (hasSkewDimLe_skewDim A))
  · have h := hasSkewDimLe_neg (-A) (hasSkewDimLe_skewDim (-A))
    rw [neg_neg] at h
    exact skewDim_le_iff.mpr h

end SkewDimension

section RealAffineDimComparison

/-- For every finite subset `A ⊆ Fin D → ℤ`, the skew-dimension is at most the real affine
dimension: `dim_* A ≤ dim A`. -/
theorem skewDim_le_realAffineDim {D : ℕ} (A : Finset (Fin D → ℤ)) :
    skewDim A ≤ realAffineDim A := by
  induction hd : realAffineDim A using Nat.strongRecOn generalizing A with
  | ind d ih =>
    rcases le_or_gt A.card 1 with hA1 | hA2
    · exact (skewDim_eq_zero_iff.mpr hA1).trans_le (Nat.zero_le d)
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hA2
      have hex : ∃ i : Fin D, a i ≠ b i := by
        by_contra hforall
        push Not at hforall
        exact hab (funext hforall)
      obtain ⟨i, hi⟩ := hex
      let ι : (Fin D → ℤ) → (Fin D → ℝ) := fun x j ↦ (x j : ℝ)
      let W : Submodule ℝ (Fin D → ℝ) := vectorSpan ℝ (ι '' (A : Set (Fin D → ℤ)))
      have hW_dim : Module.finrank ℝ W = d := by
        simpa [realAffineDim_def, ι, W] using hd
      have hmem_ab : ι a -ᵥ ι b ∈ W :=
        vsub_mem_vectorSpan ℝ ⟨a, Finset.mem_coe.mpr ha, rfl⟩ ⟨b, Finset.mem_coe.mpr hb, rfl⟩
      have hdiff_ne : (ι a -ᵥ ι b) i ≠ 0 := by
        change (a i : ℝ) - (b i : ℝ) ≠ 0
        exact sub_ne_zero.mpr (Int.cast_injective.ne hi)
      have hd_pos : 0 < d := by
        have hbot_lt : (⊥ : Submodule ℝ (Fin D → ℝ)) < W :=
          bot_lt_iff_ne_bot.mpr fun hbot ↦ by
            have h0 : ι a -ᵥ ι b = 0 := by
              have hm : ι a -ᵥ ι b ∈ (⊥ : Submodule ℝ (Fin D → ℝ)) := hbot ▸ hmem_ab
              simpa using hm
            exact hdiff_ne (congrFun h0 i)
        have hlt := Submodule.finrank_lt_finrank_of_lt hbot_lt
        rw [finrank_bot, hW_dim] at hlt
        exact hlt
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
      rw [hd_eq, skewDim_le_succ_iff]
      refine Or.inr ⟨i, fun n ↦ ?_⟩
      let An := A.filter (fun x ↦ x i = n)
      let Wn : Submodule ℝ (Fin D → ℝ) := vectorSpan ℝ (ι '' (An : Set (Fin D → ℤ)))
      have hWn_le : Wn ≤ W :=
        vectorSpan_mono ℝ (Set.image_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      have hWn_ker : Wn ≤ LinearMap.ker (LinearMap.proj i : (Fin D → ℝ) →ₗ[ℝ] ℝ) := by
        dsimp only [Wn]
        rw [vectorSpan_def, Submodule.span_le]
        rintro v ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        have hu_mem : u ∈ An := Finset.mem_coe.mp hu
        have hw_mem : w ∈ An := Finset.mem_coe.mp hw
        have hui : u i = n := (Finset.mem_filter.mp hu_mem).2
        have hwi : w i = n := (Finset.mem_filter.mp hw_mem).2
        change (u i : ℝ) - (w i : ℝ) = 0
        rw [hui, hwi, sub_self]
      have hWn_lt : Wn < W := by
        refine lt_of_le_of_ne hWn_le fun heq ↦ ?_
        have hmem_Wn : ι a -ᵥ ι b ∈ Wn := heq ▸ hmem_ab
        have hzero : (ι a -ᵥ ι b) i = 0 := by
          simpa [LinearMap.mem_ker, LinearMap.proj_apply] using hWn_ker hmem_Wn
        exact hdiff_ne hzero
      have hAn_lt : realAffineDim An < d := by
        have hfin_lt := Submodule.finrank_lt_finrank_of_lt hWn_lt
        have hAn_eq : realAffineDim An = Module.finrank ℝ Wn := realAffineDim_def An
        linarith
      exact (ih (realAffineDim An) hAn_lt An rfl).trans (Nat.le_pred_of_lt hAn_lt)

/-- For every finite subset `A ⊆ Fin D → ℤ`, `skewDim A ≤ D`. -/
theorem skewDim_le_dim {D : ℕ} (A : Finset (Fin D → ℤ)) : skewDim A ≤ D :=
  (skewDim_le_realAffineDim A).trans (realAffineDim_le_dim A)

/-- Concrete separating witness in `ℤ²`: `{0, (1, 0), (2, 1)}` has `skewDim = 1` while
`realAffineDim = 2`. -/
theorem skewDim_lt_realAffineDim_witness :
    let A : Finset (Fin 2 → ℤ) := {0, ![1, 0], ![2, 1]}
    skewDim A = 1 ∧ realAffineDim A = 2 := by
  intro A
  have hskew_le : skewDim A ≤ 1 := by
    rw [skewDim_le_succ_iff]
    refine Or.inr ⟨0, fun n ↦ ?_⟩
    rw [Nat.le_zero, skewDim_eq_zero_iff, Finset.card_le_one]
    intro x hx y hy
    simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx.1 with rfl | rfl | rfl <;> rcases hy.1 with rfl | rfl | rfl <;>
      first | rfl | (exfalso; have hx2 := hx.2; have hy2 := hy.2; simp at hx2 hy2; omega)
  have hcard : 1 < A.card := by decide
  have hskew_ne0 : skewDim A ≠ 0 := by
    intro h0
    rw [skewDim_eq_zero_iff] at h0
    omega
  have hskew_eq : skewDim A = 1 := by omega
  let ι : (Fin 2 → ℤ) → (Fin 2 → ℝ) := fun x i ↦ (x i : ℝ)
  have htop : vectorSpan ℝ (ι '' (A : Set (Fin 2 → ℤ))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 : ι 0 ∈ ι '' (A : Set (Fin 2 → ℤ)) := ⟨0, by simp [A], rfl⟩
    have h1 : ι ![1, 0] ∈ ι '' (A : Set (Fin 2 → ℤ)) := ⟨![1, 0], by simp [A], rfl⟩
    have h2 : ι ![2, 1] ∈ ι '' (A : Set (Fin 2 → ℤ)) := ⟨![2, 1], by simp [A], rfl⟩
    have hv : v = (v 0 - 2 * v 1) • (ι ![1, 0] -ᵥ ι 0) + v 1 • (ι ![2, 1] -ᵥ ι 0) := by
      ext i
      fin_cases i
      · simp [ι, vsub_eq_sub]; ring
      · simp [ι, vsub_eq_sub]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h1 h0))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h2 h0))
  have hdim_eq : realAffineDim A = 2 := by
    rw [realAffineDim_def]
    change Module.finrank ℝ (vectorSpan ℝ (ι '' (A : Set (Fin 2 → ℤ)))) = 2
    rw [htop, finrank_top, Module.finrank_fin_fun]
  exact ⟨hskew_eq, hdim_eq⟩

/-- Concrete witness in `ℤ²`: `{0, (1, 0), (0, 1)}` has `skewDim = 2`. -/
theorem skewDim_stdBasis_fin_two :
    skewDim ({0, ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)) = 2 := by
  let A : Finset (Fin 2 → ℤ) := {0, ![1, 0], ![0, 1]}
  have hle : skewDim A ≤ 2 := skewDim_le_dim A
  have hnot1 : ¬ skewDim A ≤ 1 := by
    rw [skewDim_le_succ_iff, not_or]
    refine ⟨by decide, fun ⟨i, hi⟩ ↦ ?_⟩
    have h0 := hi 0
    rw [Nat.le_zero, skewDim_eq_zero_iff] at h0
    fin_cases i
    · change (A.filter fun x ↦ x 0 = 0).card ≤ 1 at h0
      have hc : 1 < (A.filter fun x ↦ x 0 = 0).card := by decide
      omega
    · change (A.filter fun x ↦ x 1 = 0).card ≤ 1 at h0
      have hc : 1 < (A.filter fun x ↦ x 1 = 0).card := by decide
      omega
  dsimp only [A] at hle hnot1
  omega

/-- Negative boundary check for `HasSkewDimLeIn`: if `V` fixes the unique coordinate of `ℤ¹` to `0`,
then `A = {0, 1}` is not a subset of `V` and satisfies `HasSkewDimLe 1 A` yet not
`HasSkewDimLeIn V 1 A`. -/
theorem not_hasSkewDimLeIn_of_not_subset_witness :
    let V : AffineCoordSpace 1 := ⟨![some 0]⟩
    let A : Finset (Fin 1 → ℤ) := {0, ![1]}
    HasSkewDimLe 1 A ∧ ¬ HasSkewDimLeIn V 1 A := by
  intro V A
  refine ⟨?_, ?_⟩
  · refine HasSkewDimLe.step 0 fun n ↦ ?_
    rw [hasSkewDimLe_zero_iff, Finset.card_le_one]
    intro x hx y hy
    simp only [A, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl <;>
      first | rfl | (exfalso; have hx2 := hx.2; have hy2 := hy.2; simp at hx2 hy2; omega)
  · rw [hasSkewDimLeIn_succ_iff, not_or]
    refine ⟨by decide, fun ⟨i, hiV, _⟩ ↦ ?_⟩
    fin_cases i
    simp [V] at hiV

end RealAffineDimComparison

end Papers.arxiv_2306_13403

end
